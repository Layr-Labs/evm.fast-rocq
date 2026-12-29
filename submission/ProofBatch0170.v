From Candidate Require Import ProofBatch0000 ProofBatch0003 ProofBatch0004 ProofBatch0005 ProofBatch0002 ProofBatch0001 ProofBatch0169 ProofBatch0006 ProofBatch0159 ProofBatch0155 ProofBatch0154 ProofBatch0162 ProofBatch0010 ProofBatch0041 ProofBatch0007 ProofBatch0014 ProofBatch0024 ProofBatch0020 ProofBatch0019 ProofBatch0156 ProofBatch0013 ProofBatch0044 ProofBatch0034 ProofBatch0039 ProofBatch0119 ProofBatch0009 ProofBatch0027 ProofBatch0011 ProofBatch0028 ProofBatch0012 ProofBatch0026 ProofBatch0043 ProofBatch0008 ProofBatch0042 ProofBatch0030 ProofBatch0029 ProofBatch0120 ProofBatch0059 ProofBatch0017 ProofBatch0018 ProofBatch0068 ProofBatch0032 ProofBatch0052 ProofBatch0023 ProofBatch0038 ProofBatch0021 ProofBatch0025 ProofBatch0031 ProofBatch0033 ProofBatch0060 ProofBatch0061 ProofBatch0056 ProofBatch0045 ProofBatch0091 ProofBatch0035 ProofBatch0054 ProofBatch0058 ProofBatch0036 ProofBatch0095 ProofBatch0080 ProofBatch0066 ProofBatch0022 ProofBatch0037 ProofBatch0067 ProofBatch0065 ProofBatch0053 ProofBatch0063 ProofBatch0046 ProofBatch0158 ProofBatch0160 ProofBatch0064 ProofBatch0076 ProofBatch0161 ProofBatch0040 ProofBatch0070 ProofBatch0047 ProofBatch0073 ProofBatch0015 ProofBatch0152 ProofBatch0153 ProofBatch0150 ProofBatch0164 ProofBatch0104 ProofBatch0069 ProofBatch0125 ProofBatch0055 ProofBatch0049 ProofBatch0050 ProofBatch0051 ProofBatch0057 ProofBatch0062 ProofBatch0074 ProofBatch0071 ProofBatch0075 ProofBatch0085 ProofBatch0093 ProofBatch0090 ProofBatch0089 ProofBatch0126 ProofBatch0078 ProofBatch0118 ProofBatch0129 ProofBatch0115 ProofBatch0114 ProofBatch0105 ProofBatch0130 ProofBatch0127 ProofBatch0131 ProofBatch0077 ProofBatch0124 ProofBatch0087 ProofBatch0132 ProofBatch0123 ProofBatch0092 ProofBatch0099 ProofBatch0081 ProofBatch0084 ProofBatch0082 ProofBatch0072 ProofBatch0083 ProofBatch0088 ProofBatch0100 ProofBatch0101 ProofBatch0098 ProofBatch0106 ProofBatch0122 ProofBatch0121 ProofBatch0086 ProofBatch0097 ProofBatch0138 ProofBatch0116 ProofBatch0117 ProofBatch0128 ProofBatch0136 ProofBatch0134 ProofBatch0111 ProofBatch0113 ProofBatch0139 ProofBatch0137 ProofBatch0079 ProofBatch0142 ProofBatch0141 ProofBatch0048 ProofBatch0148 ProofBatch0151 ProofBatch0157 ProofBatch0147 ProofBatch0165.
From Galette Require Base Classical.
From Galette.HOL.src.n_bit Require words alignment.
From Galette.HOL.src.finite_maps Require finite_map alist.
From Galette.HOL.src.string Require string.
From Galette.cakeml.basis.pure Require mlstring.
From Galette.cakeml.pancake Require panLang.
From Galette.cakeml.pancake.semantics Require panSem panProps pan_commonProps.
From Galette.cakeml.compiler.encoders.asm Require asm.
From InitE.Guest Require Ast HostMemory GasLimit Basic.
From InitE.InitE Require Parameters SourceSemantics Challenge NatE SubmissionModel Observations SourceAllocation.
From Galette.HOL.src.n_bit.words Require lemmas fcp_defs.
From Galette.HOL.src.list.src.list Require extra.
From Galette.HOL.src.list.src Require list rich_list.
From Galette.cakeml.compiler.backend Require wordLang.
From Galette.cakeml.semantics.ffi Require ffi.
From Galette.HOL.src.coretypes Require option.
From Galette.cakeml.compiler.backend.proofs Require stack_removeProof.
From Stdlib Require ZArith Lia List Relations FunctionalExtensionality Arith Classical.
From InitE.Baseline Require Submission.
From Galette.cakeml.pancake.proofs Require pan_globalsProof.
From Stdlib.Logic Require Classical_Prop FunctionalExtensionality PropExtensionality.
From Galette.cakeml.semantics Require ast.
From Stdlib.Sorting Require Permutation.

Module Qdnv.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import QN QU QQ Qav Qae Qaw Qa0x Qo9 Qay QKJ QrC Qa13 Qa14.
Open Scope N_scope.
Local Opaque Yi evaluate.

Import asm.
Import QT Qa15 Qak QZ QaK QaG Q7v Qa16 Q8i.
Import Ast.
Import Parameters.
Import QaZ Qa1B Qa1A Qa0b Qa19 Qa1C Qa0Z QfR Qa0X QaD Qa0 QbL Qa18 Qa0n QaP Qa6 Qa1D Qdnu Qdnt.
Definition residual(hp:word 64):N:=(2952790016-w2n hp).
Definition tally bytes fs mode:=48*bytes+439*chain_work fs+pending mode+221.
Lemma funded_frame(hp next:word 64)f fs fp sp:YbI next fp sp ->
w2n hp+(match f with ExtensionFrame=>32|BranchFrame _=>448 end)<=w2n next ->
tally(residual next) (f::fs)2+875<=tally(residual hp)fs 1.
Proof.
intros(_&H&_)Fund;change(w2n next<=2952790016)in H.
unfold tally,residual;change(pending 2)with 1096;change(pending 1)with 875;destruct f;cbn[chain_work Ya9x];lia.
Qed.
Theorem paid_iteration_decreases {F} (s t:state 64 F)hp fp sp root fs:
mapped s ->YaL s hp fp sp ->YbI hp fp sp ->
Ya s YbJ root ->Ya s Ygv(n2w 1) ->
witness_chain(memory s) (w2n sp)scratchEnd root fs ->branch_owners(memory s)root fs(w2n hp) ->
evaluate(snd Ylq,s)=(None,t) ->
exists hp' sp' root' fs' mode,w2n hp<=w2n hp' /\
YaL t hp' fp sp' /\ YbI hp' fp sp' /\ Ya t YbJ root' /\
Ya t Ygv(n2w mode) /\ witness_chain(memory t) (w2n sp')scratchEnd root' fs' /\
branch_owners(memory t)root' fs' (w2n hp') /\
((mode=2/\ fs'<>[]) \/YaHD t mode hp') /\
tally(residual hp')fs' mode+875<=tally(residual hp)fs 1.
Proof.
intros M Ptr O Top Mode Chain Owners E;rewrite(YaHe s Mode)in E.
destruct(Yhk _ _ _ _ _ _ _ E)as(args&pc&ls&rt&val&z&u&Args&L&Run&Tail& ->).
rewrite(proj1 M)in L.
destruct(paid_step_call _ _ _ _(dec_clock s)z hp fp sp root fs val L M Ptr O Chain Owners Run)as(next&Rise&Post).
set(entry:=set_var(strlit "d")val(set_locals(locals s)z))in*.
assert(D:FLOOKUP(locals entry) (strlit "d")=Some val)by(unfold entry;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity).
assert(T:Ya entry YbJ root)by(unfold entry,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact Top).
match goal with|- ?goal=>assert(Child:forall child,val=panSem.RStruct[ValWord(n2w 0);ValWord child] ->w2n child+32<=w2n next ->
YaL z next fp sp ->YbI next fp sp ->
witness_chain(memory z) (w2n sp)scratchEnd root fs ->branch_owners(memory z)root fs(w2n next) ->goal)end.
{ intros child Val Bound Pt Ot Ch Own;rewrite Val in D.
pose proof(YaHf entry u child D Tail)as ->.
exists next,sp,root,fs,0;split;[exact Rise|split;[exact Pt|split;[exact Ot|]]].
assert(Done:forall k w,strlit "d"<>k ->Ya(set_var Ygv(ValWord(n2w 0)) (set_var(strlit "result") (ValWord child)entry))k w ->
Ya(YcQ s(set_var Ygv(ValWord(n2w 0)) (set_var(strlit "result") (ValWord child)entry)) (strlit "d"))k w)
by(intros;apply YcJ;assumption).
split;[apply Done;[discriminate|unfold Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;exact T]|].
split;[apply Done;[discriminate|unfold Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity]|split;[exact Ch|split;[exact Own|split]]].
- right;left;split;[reflexivity|exists child;split;[apply Done;[discriminate|unfold Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;reflexivity]|exact Bound]].
- unfold tally,residual;change(pending 0)with 0;change(pending 1)with 875;lia. }
destruct Post as[(Val&Pt&Ot&Ch&Own)|[(child&Val&Room&Pt&Ot&Ch&Own)|(f&Fund&New&q0&V0&Owner&Own)]].
- apply(Child(n2w 0)Val);try assumption;change(32<=w2n next);destruct Ot as(Floor&_);change(2701131776<=w2n next)in Floor;lia.
- apply(Child child Val);try assumption;lia.
- destruct New as(q&Val&NZ&Floor&Room&Pt&Ot&Fields&Ch).
rewrite Val in V0;injection V0 as<-;rewrite Val in D.
pose proof(YaHg entry u q D Tail)as Install.
assert(Lim:w2n sp<=scratchEnd)by(destruct O as(_&_&_&_&B&_);exact B).
destruct(YaAH entry u(ValWord(n2w 1))q root(w2n fp) (w2n sp)scratchEnd fs f D T NZ Floor Room Lim ltac:(vm_compute;discriminate)Fields Ch Install)
as(Live&Top' &Mode' &Slot&G&Rank).
pose proof(YaHK entry u(ValWord(n2w 1))q root(w2n sp)scratchEnd fs f(w2n next)D T NZ Room Lim ltac:(vm_compute;discriminate)Fields Owner Ch Own Install)as Owners'.
exists next,q,q,(f::fs),2;split;[exact Rise|split;[change(YaL u next fp q);unfold YaL;rewrite G;exact Pt|split;[exact Ot|]]].
split;[apply YcJ;[discriminate|exact Top']|split;[apply YcJ;[discriminate|exact Mode']|split;[exact Live|split;[exact Owners'|split;[left;split;[reflexivity|discriminate]|exact(funded_frame _ _ _ _ _ _ Ot Fund)]]]]].
Qed.
End Qdnv.

Module Qdnw.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import QN QU QQ Qav Qae Qaw Qa0x Qo9 Qay QKJ QrC Qa13 Qa14.
Open Scope N_scope.
Local Opaque Yi evaluate.

Import asm.
Import QT Qa15 Qak QZ QaK QaG Q7v Qa16 Q8i.
Import Ast.
Import Parameters.
Import QaZ Qa1B Qa1A Qa0b Qa10 QbL Qa1D Qa1I Qa1E Qa18 QfR Qa0Z Qa0X Qa19 QnN Qa0Y Qa0 QfU Qa1J Qdnv Qdnt.
 
Definition funded {F} (s:state 64 F)rank:=
((exists hp fp sp,YaL s hp fp sp/\ rank=48*residual hp) /\ Ya s go_key(n2w 0)) \/
exists hp fp sp root fs mode,Yzl s hp fp sp root fs mode/\
rank=tally(residual hp)fs mode.

Lemma funded_branch {F} (s t:state 64 F)hp fp sp root rv slot fs:
Yzl s hp fp sp root(BranchFrame slot::fs)0 ->
Ya s(strlit "result")rv ->w2n rv+32<=w2n hp ->
evaluate(snd Ylq,s)=(None,t) ->
exists rank,rank+221<=tally(residual hp) (BranchFrame slot::fs)0/\ funded t rank.
Proof.
intros(M&P&O&Top&Md&Ch&Own&_)Child Bound Run.
destruct(proj1 Own)as(br&Br&Room).
assert(Space:w2n hp<=w2n sp)by(destruct O as(_&H&L&R&_);lia).
assert(Cap:scratchEnd<=dimword 64)by(vm_compute;discriminate).
destruct(YaFw s t hp fp sp scratchEnd br root rv slot fs(residual hp)
M P O Top Child Md Br ltac:(lia)ltac:(lia)Cap Ch Run)as(newtop&frames&mode&T&Mode&Pt&Live&Rank&Cases).
destruct(YaHu s t hp fp sp scratchEnd br root rv slot fs M P O Top Child Md Br ltac:(lia)ltac:(lia)Cap Ch Own Run)as(owner&H&Kept).
unfold Ya in H;rewrite T in H;injection H as<-.
exists(tally(residual hp)frames mode);split;[|right;exists hp,fp,sp,newtop,frames,mode;split;[|reflexivity]].
{ destruct Cases as[(Lt&_& -> & ->)|(_&_& -> & ->)];unfold tally;cbn[chain_work Ya9x];change(pending 0)with 0;try change(pending 2)with 1096;lia. }
split;[exact(YQ _ _ _ _ Run M)|split;[exact Pt|split;[exact O|split;[exact T|split;[exact Mode|split;[exact Live|]]]]]].
unfold YaHq in Kept;destruct Cases as[(Lt&_& -> & ->)|(-> &Result& -> & ->)].
- rewrite(proj2(N.ltb_lt _ _)Lt)in Kept;split;[exact Kept|left;split;[reflexivity|discriminate]].
- split;[exact Kept|right;left;split;[reflexivity|exists br;split;[exact Result|lia]]].
Qed.

Lemma funded_progress {F} (s t:state 64 F)hp fp sp root fs mode:
Yzl s hp fp sp root fs mode ->evaluate(snd Ylq,s)=(None,t) ->
exists rank,rank+due mode<=tally(residual hp)fs mode/\ funded t rank.
Proof.
intros Config Run;pose proof Config as(M&P&O&Top&Md&Ch&Own&Kind).
assert(Mt:mapped t)by exact(YQ _ _ _ _ Run M).
assert(Cap:scratchEnd<=dimword 64)by(vm_compute;discriminate).
destruct Kind as[(-> &Nonempty)|[(-> &child&Res&Room)| ->]].
- destruct fs as[|f fs];[contradiction|].
destruct(YaHI s t hp fp sp scratchEnd root f fs(residual hp)M P O Top Md Cap Ch Own Run)
as(next&mode&Rise&Pt&Ot&T&Mode&Ct&Ow&Pending&Rank).
exists(tally(residual next) (f::fs)mode);split;[unfold Yon in Rank;assert(D:mode=0 \/mode=1)by lia;destruct D as[->| ->];unfold tally,residual;change(due 2)with 221;change(pending 2)with 1096;try change(pending 1)with 875;try change(pending 0)with 0;lia|right;exists next,fp,sp,root,(f::fs),mode;split;[|reflexivity]].
unfold Yzl;repeat first[assumption|split];right;exact Pending.
- destruct fs as[|f fs].
+change(root=n2w 0)in Ch;subst root;rewrite(YaAA s Md Top)in Run.
destruct(YcX _ _ _ _ Run)as(w& [= <-] & ->).
exists(48*residual hp);split;[unfold tally;change(due 0)with 221;lia|left;split;[exists hp,fp,sp;split;[exact P|reflexivity]|unfold Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity]].
+destruct f as[|slot];[|exact(funded_branch s t hp fp sp root child slot fs Config Res Room Run)].
assert(Safe:w2n child+32<=w2n sp)by(destruct O as(_&H&L&R&_);lia).
destruct(YaG4 s t hp fp sp scratchEnd root child fs(residual hp)
M P O Top Res Md Safe Cap Ch Run)as(prev&T&R&Mode&Pt&Ot&Size&Ct&Rank).
pose proof(YaHk s t hp fp sp scratchEnd root child fs M P O Top Res Md Safe Cap Ch Own Run prev T)as Kept.
exists(tally(residual(Yab hp(n2w 56)))fs 0);split;[unfold tally,residual;cbn[chain_work Ya9x];change(due 0)with 221;lia|right;exists(Yab hp(n2w 56)),fp,sp,prev,fs,0;split;[|reflexivity]].
unfold Yzl;repeat first[assumption|split];right;left;split;[reflexivity|exists hp;split;[exact R|lia]].
- destruct(paid_iteration_decreases s t hp fp sp root fs M P O Top Md Ch Own Run)
as(next&sp' &top&fs' &mode&_&Pt&Ot&T&Mode&Ct&Ow&Next&Rank).
eexists;split;[exact Rank|right;exists next,fp,sp',top,fs',mode;split;[|reflexivity]].
unfold Yzl;repeat first[assumption|split].
Qed.
End Qdnw.

Module Qdnx.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import QN QU QQ Qav Qae Qaw Qa0x Qo9 Qay QKJ QrC Qa13 Qa14.
Open Scope N_scope.
Local Opaque Yi evaluate.

Import asm.
Import QT Qa15 Qak QZ QaK QaG Q7v Qa16 Q8i.
Import Ast.
Import Parameters.
Import QaZ Qa1B Qa1A Qa0b Qa10 QbL Qa1D Qa1I Qa1E Qa18 QfR Qa0Z Qa0X Qa19 QnN Qa0Y Qa0 QfU Qa1J QbW Qat QaE QoW QbS QcV QdUH QdUG QdUI Qfp Qgk QdZU.

Import Qdnt Qdnv Qdnw QdLE QdZS QdZT Qc7.
Lemma Ylh5 {F} res(s t:state 64 F)j w:
Ya s Ygv w ->w<>n2w 1 ->mapped s ->
evaluate(snd Ylq,s)=(res,t) ->res<>Some TimeOut ->
source_work YI(snd Ylq)s=Some j ->j<=22000000000000.
Proof.
intros M Diff Map E Good W.
assert(G:eval s(Cmp Equal(Var Local Ygv)(panLang.Const(n2w 1)))=Some(ValWord(n2w 0))).
{ rewrite(branch_guard _ _ _ _ M);destruct(bool_decide(w=n2w 1))eqn:D;[apply(proj1(bool_decide_spec _))in D;contradiction|reflexivity]. }
assert(A:evaluate(snd Ylq,s)=evaluate(other,s))by(apply YnV;exact G).
rewrite A in E.
destruct(YaN YI other s)as[k K].
assert(B:@Ycm F YI other YlHk)by exact(Ye6 _(capped_prices_sound F)_ _ YlHl).
pose proof(B s res t k Map E Good K)as L.
change(source_work YI(If(Cmp Equal(Var Local Ygv)(panLang.Const(n2w 1)))YaHd other)s=Some j)in W.
rewrite Ybb in W;cbn[work_layer]in W;rewrite G in W;cbn[negb]in W.
rewrite Ybb in K;rewrite K in W;change(Some(4+k)=Some j)in W.
assert(J:j=4+k)by congruence;rewrite J;apply N.le_trans with(4+YlHk);[apply N.add_le_mono_l;exact L|vm_compute;discriminate].
Qed.


Import Qdnt Qdnv Qdnw.
Lemma scan_floor:floor_ok(snd Ylq)=true.
Proof. vm_compute;reflexivity. Qed.
Section Funding.
Context {F:Type}.
Variable C price:N.
Hypothesis Paid:@Ycm F YI(snd Ylq)price.
Hypothesis Fits:price<=87400000000000/\ 4800000000000<=C.
Hypothesis Positive:0<C.
Definition bank(n:N):=C*(n+48)/48.
Definition funded_inv(s:state 64 F)n:=has_heap s/\ exists d,funded s d/\ n=bank d.
Lemma bank_room s n:funded_inv s n ->C*room s<=n.
Proof.
intros((lo&hp&H&B) &d&E& ->).
apply N.le_trans with(bank d);[|lia];unfold bank.
rewrite(YDg s hp H(proj2 B));apply N.div_le_lower_bound;[discriminate|].
change(w2n Yz)with 2952790016.
destruct E as[((p&fp&sp& (P&_) & ->) &_)|(p&fp&sp&root&fs&mode& (_& (P&_) &_) & ->)];
rewrite P in H;injection H as<-;unfold tally,residual;nia.
Qed.
Lemma funded_cost s n r t k:funded_inv s n ->evaluate(witness_scan,s)=(r,t) ->r<>Some TimeOut ->
source_work YI witness_scan s=Some k ->
k+owed C r t<=YI witness_scan+0+n.
Proof.
intros Start E Nt W.
refine(Yl6E C _ _ funded_inv 0 bank_room _ n s r t Start E Nt _ W).
intros z m v res u I Guard NZ Clock Body Good j J.
pose proof(bank_room z m I)as Bound.
destruct I as(H&d&I& ->).
destruct I as[(_&Stopped)|(hp&fp&sp&root&frames&mode&Config& ->)].
- change(eval z(Cmp NotEqual(Var Local go_key) (panLang.Const(n2w 0)))=Some(ValWord v))in Guard.
cbn[eval]in Guard;rewrite Stopped in Guard;injection Guard as<-;contradiction.
- pose proof(Paid(dec_clock z)res u j(proj1 Config)Body Good J)as Cost.
pose proof(YhK _(dec_clock z)_ _ scan_floor(proj1 Config)H Body)as Room.
change(resumes res=true ->room u<=room z/\ has_heap u)in Room.
destruct Fits as(Max&High).
assert(Bill:j+YI witness_scan<=100000000000*due mode).
{ assert(S:YI witness_scan<=100)by(vm_compute;discriminate).
unfold due;destruct(mode=?1)eqn:Test;[lia|].
apply N.eqb_neq in Test.
destruct Config as(Map&_&_&_&Md&_&_&Kind).
assert(D:n2w mode<>(n2w 1:word 64)).
{ destruct Kind as[(-> &_)|[(-> &_)| ->]];try contradiction;intro Eq;vm_compute in Eq;discriminate. }
pose proof(Ylh5 res(dec_clock z)u j _ Md D Map Body Good J);lia. }
assert(Extra:j+C*room z<=bank(tally(residual hp)frames mode)).
{ pose proof Config as(_&Ptr&Ord&_).
rewrite(YDg z hp(proj1 Ptr) (proj1(proj2 Ord))).
change(w2n Yz)with 2952790016.
unfold bank;apply N.div_le_lower_bound;[discriminate|].
assert(Due:due mode<=pending mode+221)by(unfold due,pending;destruct(mode=?1);lia).
pose proof(N.mul_le_mono_r _ _(due mode)High).
pose proof(N.mul_le_mono_l _ _ C Due).
unfold tally,residual;nia. }
assert(Exit:j+owed C res u<=bank(tally(residual hp)frames mode)+0).
{ unfold owed;destruct(resumes res)eqn:R;[destruct(Room eq_refl)as(L&_);pose proof(N.mul_le_mono_l _ _ C L);lia|lia]. }
destruct res as[exit|].
+destruct exit;try exact Exit;exfalso;exact(YaHw _ _ Body).
+destruct(funded_progress(dec_clock z)u hp fp sp root frames mode Config Body)as(d&Lt&Next).
assert(S:0<YI witness_scan)by(vm_compute;reflexivity).
assert(Spend:bank d+(j+YI witness_scan)<=bank(tally(residual hp)frames mode)).
{ unfold bank;apply N.div_le_lower_bound;[discriminate|].
pose proof(N.mul_div_le(C*(d+48))48 ltac:(discriminate)).
pose proof(N.mul_le_mono_l _ _ C Lt).
pose proof(N.mul_le_mono_r _ _(due mode)High);nia. }
exists(bank d);fold witness_scan;split;[lia|split].
*split;[exact(proj2(Room eq_refl))|exists d;auto].
*lia.
Qed.
End Funding.
End Qdnx.

Module Qdny.
Import Base Classical.
Import words alignment.
Import lemmas.
Import finite_map alist.
Import extra.
Import list.
Import string.
Import mlstring.
Import asm.

Import panLang.
Import panSem panProps.
Import SourceSemantics.
Import Ast.
Import Qa4 Qg1 QaE Qat Qc2 QT QN Qit Qp1 QhI QmH QaFJ QaFI QpD QtP QMG QaFK QaFN QaFL Qa6E QxA Qzh QAp QnU QbS QbW QGm QdLH QGy QJ Qvl QU QaP QaFO QaFP Qa6F QaF7 Qi0 Qc7 Qc9 QQ QdLI QxB QdO0.
Open Scope N_scope.
Local Opaque evaluate Yi source_work Yvq.
Local Abbreviation spec_ok F:=(@QhI.spec_ok F).

Import Qae.
Definition Ylh6(vs:list(panSem.v 64))(v:panSem.v 64):Prop:=
match vs,v with[panSem.Val(Word n)],panSem.Val(Word p)=>w2n(Yab p n)<=w2n Yz|_,_=>False end.
Lemma Ylh7 F:spec_ok F(strlit "alloc") (priced(fun _=>100)Ylh6).
Proof.
intros ps body sh D s w vs kx kr M W L Sh[Hx Hr]r t k E Nt K.
assert(Le:k<=100).
{ pose proof(Y0w F ps body sh D s w vs(fun k=>k<=100) (fun _ _ k=>k<=100)M W L Sh(conj(fun k H=>H) (fun _ _ k H _=>H))r t k E Nt K)as Out.
destruct r as[[]|];try exact Out;destruct Out as(? &_&H);exact H. }
destruct r as[[]|];try exact(Hx k Le).
pose proof D as D2;vm_compute in D2;injection D2 as Eps Eb _;subst ps;change(Yh guestFn_alloc=body)in Eb;subst body.
destruct vs as[|[[n]|?|? ?] [|? ?]];try discriminate Sh.
assert(N0:Ya s(strlit "n")n).
{ unfold Ya;rewrite L,FLOOKUP_FUPDATE_LIST;reflexivity. }
destruct(YdT s t n _(proj1 M)N0 E)as(p&_&_&Bound& -> &_).
exists {|wm:=memory t;wg:=FLOOKUP(globals t)|};split;[apply YLY|apply Hr;[exact Le|exact Bound]].
Qed.
Lemma Ylh8(p n e:word 64):
w2n(Yab p(n*e)%w)<=w2n Yz ->
inside p(w2n n*w2n e) ->w2n n*w2n e<=251658240.
Proof.
intros Bound[Z|(L&U)];[lia|].
unfold YPc,YcP in*.
change(w2n Yz)with 2952790016 in Bound;unfold Yab in Bound;rewrite w2n_align in Bound.
assert(E:w2n(n*e)%w=w2n n*w2n e).
{ rewrite<-(n2w_w2n n),<-(n2w_w2n e),word_mul_n2w,!w2n_n2w,!(N.mod_small _ _(w2n_lt _));apply N.mod_small;change(dimword 64)with 18446744073709551616;lia. }
unfold word_add in Bound;rewrite !w2n_n2w,E in Bound;change(w2n(n2w 7:word 64))with 7 in Bound;change(dimword 64)with 18446744073709551616 in Bound.
rewrite !N.mod_small in Bound by lia;change(2^3)with 8 in Bound;pose proof(N.div_mod(w2n p+(w2n n*w2n e+7))8 ltac:(discriminate));pose proof(N.mod_lt(w2n p+(w2n n*w2n e+7))8 ltac:(discriminate));lia.
Qed.
End Qdny.

Module Qdnz.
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
Import Qc9 Qa4 Qg1 QU QaE Qc7 Qat Qc2 QT QN QQ QbW Qit Qp1 QhI QmH QoW Qwf QcV QbS QxA QdLB QdZM QdZP.
Open Scope N_scope.
Local Opaque evaluate Yi source_work affine_prices.

 
Import QdZR Qae Qdny.
Lemma Ylh9(p n e:word 64):
w2n(Yab p(n*e)%w)<=w2n Yz ->
ordinaryDomain p ->w2n n<=Yi7 ->w2n e=16 ->w2n n*w2n e<=251658240.
Proof.
intros Bound D N E16;destruct(YkPK _ D)as[L U];unfold Yi7 in N.
unfold YPc,YcP in*.
change(w2n Yz)with 2952790016 in Bound;unfold Yab in Bound;rewrite w2n_align in Bound.
assert(E:w2n(n*e)%w=w2n n*w2n e).
{ rewrite<-(n2w_w2n n),<-(n2w_w2n e),word_mul_n2w,!w2n_n2w,!(N.mod_small _ _(w2n_lt _));apply N.mod_small;change(dimword 64)with 18446744073709551616;lia. }
unfold word_add in Bound;rewrite !w2n_n2w,E in Bound;change(w2n(n2w 7:word 64))with 7 in Bound;change(dimword 64)with 18446744073709551616 in Bound.
rewrite !N.mod_small in Bound by lia;change(2^3)with 8 in Bound;pose proof(N.div_mod(w2n p+(w2n n*w2n e+7))8 ltac:(discriminate));pose proof(N.mod_lt(w2n p+(w2n n*w2n e+7))8 ltac:(discriminate));lia.
Qed.

Section Items.
Variable F:Type.
Local Abbreviation spec_ok:=(@spec_ok F).
Definition list_table:specs:=[(strlit "rlp_list_count",count_spec);(strlit "rlp_read_length",short_read);(strlit "rlp_fail",fails 10);(strlit "alloc",priced(fun _=>100)Ylh6);(strlit "rlp_item_total_unchecked",slot_spec)].
Lemma list_table_ok:@specs_ok F list_table.
Proof. repeat(apply specs_cons;[first[exact(count_ok F)|exact(read_ok F)|exact(fail_ok F)|exact(Ylh7 F)|exact(slot_ok F)]|]);apply specs_nil. Qed.
Ltac look:=repeat first[progress visit|progress unfold count_spec,slot_spec,Ygo,priced].
Definition slices_cost:N:=1000+count_steps Yi7+540*15728640.
Definition slicing(count:word 64) (l:env) (_:world) (a:N):Prop:=exists o i arr p len,
l=[(strlit "off",ValWord o);(strlit "i",ValWord i);(strlit "arr",ValWord arr);(strlit "count",ValWord count);(strlit "p",ValWord p);(strlit "len",ValWord len)] /\
(w2n count<=15728640 \/ (w2n i=0/\ w2n(Yab arr(count*n2w 16)%w)<=w2n Yz)) /\
w2n i<=w2n count/\a<=500+count_steps Yi7+540*w2n i.
Theorem slices_price:@Ycm F YI(Yh guestFn_rlp_list_to_slices)slices_cost.
Proof.
refine(Ytw F list_table 60 _[strlit "p";strlit "len"]_ list_table_ok _).
intros vs w L;destruct vs as[|a[|b[|? ?]]];try discriminate L;clear L.
destruct a as[[a]|?|? ?];[destruct b as[[b]|?|? ?]| |].
all:unfold guestFn_rlp_list_to_slices;open_step;unfold list_table;look;unfold after,room_cost,slices_cost in*;
try match goal with K:_<=count_steps _|- _=>apply count_all in K end;try solve[unfold count_steps,count_base in*;lia].
all:unfold Ylh6 in*;try match goal with H:match ?x with _=>_ end|- _=>destruct x as[[p0]|?|? ?];try contradiction end.
all:match goal with Sz:w2n ?n<=Ypl _ _ _|- goes _ _(While _ _)_ _ _ _ _ _ _=>
assert(Bn:w2n n<=Yi7)by(eapply N.le_trans;[exact Sz|apply YkRM;[apply Ymu|apply N.lt_le_incl,Ymu]]);apply(Yfk(slicing n))end.
{ eexists _,_,_,_,_;split;[reflexivity|];change(w2n(n2w 0:word 64))with 0;split;[right;split;[reflexivity|assumption]|];split;[lia|unfold count_steps,count_base in*;lia]. }
intros l u c(o&i&arr&p&len& -> &Fit&Li&Lc);assert(I:w2n i<=15728640)by lia;reduce;look;unfold after,slot_cost in*;tests;try solve[lia].
all:assert(E:w2n(i+n2w 1)%w=w2n i+1)by(apply YkRW;pose proof(Ymu n);lia).
all:eexists _,_,_,_,_;split;[reflexivity|rewrite E;split;[left|split;lia]].
all:destruct Fit as[Fit|[Z Bound]];[exact Fit|].
all:assert(Ei:i=n2w 0)by(rewrite<-(n2w_w2n i),Z;reflexivity);subst i.
all:assert(D:ordinaryDomain arr)by(match goal with H:ordinaryDomain(?a+n2w 0*n2w 16)%w|- _=>change(ordinaryDomain(a+n2w 0)%w)in H;rewrite(proj1 WORD_ADD_0)in H;exact H end).
all:pose proof(Ylh9 arr n(n2w 16)Bound D Bn eq_refl)as A;change(w2n n*16<=251658240)in A;lia.
Qed.
End Items.
End Qdnz.

Module Qdo0.
Import Base Classical.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import QcV Qa5W Qa5Y QBB Qa3I Qa5Z Qa5X QbS Qa0Y Qc9 Qav QT QN QQ Qat QfU Qa1Y Qa0X QbW Qom QJ QdLE.
Open Scope N_scope.
Local Opaque Yi evaluate.

Import Qqt QdZM QdZP QdLB QxA.

Definition quick_read:=QdLE.capped_prices
|+ (strlit "rlp_item",QdZR.item_cost)
|+ (strlit "rlp_list_count",count_steps Yi7)
|+ (strlit "rlp_list_to_slices",Qdnz.slices_cost)
|+ (strlit "rlp_decode_fully",QdZQ.decode_cost).
Definition capped_prices:=List.fold_left YkRa YkRb quick_read.
Lemma capped_prices_sound F:@Yds F(YaX capped_prices).
Proof.
unfold capped_prices;apply YkRe;unfold quick_read.
refine(YmM _ _ _ _ _ _ _ _(QdZQ.decode_price F)).
refine(YmM _ _ _ _ _ _ _ _(Qdnz.slices_price F)).
refine(YmM _ _ _ _ _ _ _ _(QdZQ.count_price F)).
refine(YmM _ _ _ _ _ _(QdLE.capped_prices_sound F)_(QdZR.item_price F)).
all:vm_compute;reflexivity.
Qed.
 
Definition decoder_row:N:=Eval vm_compute in match YdJ(YaX capped_prices) (snd Ylq)with Some k=>k|None=>0 end.
Print decoder_row.
Example decoder_row_checked:YdJ(YaX capped_prices) (snd Ylq)=Some decoder_row.
Proof. vm_compute;reflexivity. Qed.
Definition capped_decoder_price:N:=Eval vm_compute in match YasY(YaX capped_prices) (YasU(decoder_from_row decoder_row))with Some k=>k|None=>0 end.
Print capped_decoder_price.
Example capped_decoder_checked:YasY(YaX capped_prices) (YasU(decoder_from_row decoder_row))=Some capped_decoder_price.
Proof. vm_compute;reflexivity. Qed.
Local Opaque capped_prices YaX decoder_from_row YasU decoder_row capped_decoder_price.
Theorem capped_decoder {F}:@Y3m F(Yh guestFn_decode_witness_to_mpt)capped_decoder_price.
Proof.
assert(Row:@Ycm F YI(snd Ylq)decoder_row)by exact(Ye6 _(capped_prices_sound F)_ _ decoder_row_checked).
assert(Node:@Y9Y F(strlit "_decode_witness_node") (YasU(decoder_from_row decoder_row))).
{ apply(YasX _(Yh guestFn__decode_witness_node));[vm_compute;reflexivity|].
exact(@YasV F(decoder_from_row decoder_row) (fun s hp fp sp=>decoder_from_row_sound decoder_row s hp fp sp Row)). }
exact(Yaf7 _ _ _(capped_prices_sound F) (YafF _ _ _(capped_prices_sound F)Node)Yaez _ _ _ capped_decoder_checked).
Qed.
 
Theorem reached_decoder {F} root(start:state 64 F):
(forall s,reached root start(Yh guestFn_decode_witness_to_mpt)s ->mapped s ->Y8 s) ->
Yb2 root start(Yh guestFn_decode_witness_to_mpt)capped_decoder_price.
Proof. intros A s r t k At M;exact(capped_decoder s M(A s At M)r t k). Qed.
End Qdo0.

Module Qdo1.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import QN QU QQ Qav Qae Qaw Qa0x Qo9 Qay QKJ QrC Qa13 Qa14.
Open Scope N_scope.
Local Opaque Yi evaluate.

Import asm.
Import QT Qa15 Qak QZ QaK QaG Q7v Qa16 Q8i.
Import Ast.
Import Parameters.
Import QaZ Qa1B Qa1A Qa0b Qa10 QbL Qa1D Qa1I Qa1E Qa18 QfR Qa0Z Qa0X Qa19 QnN Qa0Y Qa0 QfU Qa1J QbW Qat QaE QoW QbS QcV QdUH QdUG QdUI Qfp Qgk.
Import panProps.
Import Qdnt Qdnv Qdnw Qdnx QdZU Qc7.
Section Entry.
Context {F:Type}.
Variable C:N.
Lemma here_dec(s:state 64 F)key sh e q n:
(forall v,eval s e=Some v ->Yfx C(set_var key v s)q n) ->
Yfx C s(Dec key sh e q) (YI(Dec key sh e q)+n).
Proof.
intros Q r t k E Nt W;rewrite Ybb in W;cbn[work_layer]in W.
rewrite evaluate_eqn in E;cbn[evaluate_body]in E.
destruct(eval s e)as[v|]eqn:V;[|injection W as<-;injection E as<- <-;split;[cbn[owed resumes];lia|discriminate]].
destruct(bool_decide _)eqn:Bs;[|injection W as<-;injection E as<- <-;split;[cbn[owed resumes];lia|discriminate]].
assert(Shp:sh=shape_of v)by(apply bool_decide_spec in Bs;congruence).
rewrite<-?Ybb in W.
change(set_locals(locals s|+ (key,v))s)with(set_var key v s)in*.
destruct(evaluate(q,set_var key v s))as[o z]eqn:B;injection E as<- <-.
destruct(YaN YI q(set_var key v s))as[j J];rewrite J in W;injection W as<-.
destruct(Q v eq_refl o z j B Nt J)as(P&G).
change(room(set_var key v s))with(room s)in P.
split;[change(YI(Dec key sh e q)+j+owed C o z<=YI(Dec key sh e q)+n+C*room s);lia|exact G].
Qed.

Lemma scan_return(s:state 64 F)p e a:
Yfx C s p a ->Yfx C s(Seq p(panLang.Return e)) (1+(a+YI(panLang.Return e:prog 64))).
Proof.
intros Ps r t k E Nt W;rewrite Ybb in W;cbn[work_layer]in W.
rewrite evaluate_eqn in E;cbn[evaluate_body]in E;rewrite fix_clock_evaluate in E.
destruct(evaluate(p,s))as[[z|]u]eqn:L;rewrite<-?Ybb in W;
destruct(YaN YI p s)as[j J];rewrite J in W.
- injection E as<- <-;destruct(Ps _ _ _ L Nt J)as(X&Y);injection W as<-;split;[change(1+j+owed C(Some z)u<=1+(a+YI(panLang.Return e:prog 64))+C*room s);lia|exact Y].
- destruct(Ps _ _ _ L ltac:(discriminate)J)as(X&Y);cbn[owed resumes]in X.
injection W as<-.
rewrite evaluate_eqn in E;cbn[evaluate_body]in E.
destruct(eval u e)as[v|];[destruct(_<=?_)|];injection E as<- <-;split;
try solve[intros;exact(Y eq_refl)].
all:cbn[owed resumes]in*;change(room(empty_locals u))with(room u)in*;change(YI(Seq p(panLang.Return e)))with 1 in*;match goal with|- _+ ?x<= ?y=>change(1+(j+(YI(panLang.Return e:prog 64)+0))+x<=y)end;lia.
Qed.
End Entry.

Import QB5 QdLE Qdo0.
Definition witness_rate:N:=4800000000000.
Definition body_allowance C:=YI witness_scan+23*C.
Lemma witness_funded {F} C(s:state 64 F)hp fp sp:
witness_rate<=C ->mapped s ->has_heap s ->YaL s hp fp sp ->YbI hp fp sp ->
Yfx C s(Yh guestFn__decode_witness_node_body) (body_allowance C+100).
Proof.
intros Big M H P O.
assert(Paid:@Ycm F YI(snd Ylq)decoder_row)by exact(Ye6 _(capped_prices_sound F)_ _ decoder_row_checked).
assert(Fits:(decoder_row<=87400000000000/\ 4800000000000<=C) /\ 0<C).
{ unfold witness_rate in Big;split;[split;[vm_compute;discriminate|assumption]|lia]. }
assert(Goal:forall b,Yfx C s(Yh guestFn__decode_witness_node_body)b ->b<=body_allowance C+100 ->
Yfx C s(Yh guestFn__decode_witness_node_body) (body_allowance C+100)).
{ intros b Q L r t k E Nt W;destruct(Q r t k E Nt W);split;[lia|assumption]. }
eapply Goal.
unfold Yh;cbn[guestFn__decode_witness_node_body body].
eapply here_dec;intros top[= <-];eapply here_dec;intros result[= <-];
eapply here_dec;intros curp Pval;eapply here_dec;intros curn Nval;
eapply here_dec;intros mode[= <-];eapply here_dec;intros slot[= <-];eapply here_dec;intros go[= <-].
eapply scan_return with(a:=body_allowance C).
match goal with|- Yfx _ ?st _ _=>set(entry:=st)end.
assert(Rank:funded entry(tally(residual hp) []1)).
{ right;exists hp,fp,sp,(n2w 0),[],1;split;[|reflexivity].
unfold Yzl;split;[exact M|split;[exact P|split;[exact O|]]].
assert(Keys:Ya entry YbJ(n2w 0) /\ Ya entry Ygv(n2w 1)).
{ unfold Ya,entry;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;split;reflexivity. }
split;[exact(proj1 Keys)|split;[exact(proj2 Keys)|split;[reflexivity|split;[exact I|right;right;reflexivity]]]]. }

intros r t k E Nt W.
assert(I:funded_inv C entry(bank C(tally(residual hp) []1)))by(split;[exact H|eexists;split;[exact Rank|reflexivity]]).
split.
- pose proof(funded_cost C decoder_row Paid(proj1 Fits) (proj2 Fits)_ _ _ _ _ I E Nt W)as L.
change(room entry)with(room s).
rewrite(YDg s hp(proj1 P) (proj1(proj2 O))).
change(w2n Yz)with 2952790016.
unfold body_allowance;unfold bank,tally,residual in L;cbn[chain_work]in L;change(pending 1)with 875 in L;nia.
- exact(fun R=>proj2(YhK witness_scan entry t r ltac:(vm_compute;reflexivity)M H E R)).
- repeat match goal with|- context[YI ?p] =>let x:=eval vm_compute in(YI p)in change(YI p)with x end;lia.
Qed.
End Qdo1.

Module Qdo2.
Import words alignment.
Import lemmas.
Import extra.
Import asm.
Import Base Classical.
Import string.
Import Qde Qau Qcn.
Import finite_map.
Import mlstring.
Import panLang.
Import panSem panProps.
Import ffi.
Import Challenge SourceSemantics NatE SubmissionModel Observations.
Import Ast GasLimit HostMemory.
Import QG QT QN QQ Qaa Qcz Qav Qfp Qdo1 QeM QeO Qfm.
Open Scope N_scope. Open Scope hol_string_scope.
Local Opaque evaluate Yi guestAst panSem.evaluate evaluate_decls.
Definition funded_body:=Yh guestFn__decode_witness_node_body.
Definition scan_mark(p:prog 64):bool:=match p with Dec v _ _(Dec t _ _(Dec n _ _(Dec h _ _ _)))=>
bool_decide(v=strlit "top")&&bool_decide(t=strlit "result")&&bool_decide(n=strlit "cur_p")&&bool_decide(h=strlit "cur_n")|_=>false end.
Theorem body_paid C:witness_rate<=C ->covered_starts(fun _ _ s0 k=>
Yb7 C QG.entry_call(set_clock k s0)funded_body(body_allowance C+100)).
Proof.
intro Big;refine(YbZ _ _ _(YaA _ _ Yhr Yc3)).
intros input ctxt s0 k(D&Facts).
unfold start_setup in D;unfold Yf2 in Facts;cbv zeta in Facts;destruct Facts as(M&Sites&_).
pose proof(Yae _ _ _ D)as B.
destruct(YgW(set_clock k s0)M B(YgY _(proj1 M)Sites))as(U&P).
intros u Site Mu H;set(start:=set_clock k s0)in*.

assert(A:Y8 u).
{ refine(YkR scan_mark start u funded_body 0 _ _ eq_refl eq_refl _ _ _ M B U P eq_refl Site(N.le_0_l _)).
- vm_compute;reflexivity.
- vm_compute;reflexivity.
- vm_compute;reflexivity.
- destruct tag;reflexivity.
- intros tag tail;destruct tag;vm_compute;reflexivity. }
destruct A as(h&fp&sp&Ptr&O).
exact(witness_funded C u h fp sp Big Mu H Ptr O).
Qed.
End Qdo2.

Module Qdo3.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import QN QU QQ Qav Qae Qaw Qa0x Qo9 Qay QKJ QrC Qa13 Qa14.
Open Scope N_scope.
Local Opaque Yi evaluate.

Import asm.
Import QT Qa15 Qak QZ QaK QaG Q7v Qa16 Q8i.
Import Ast.
Import Parameters.
Import QaZ Qa1B Qa1A Qa0b Qa10 QbL Qa1D Qa1I Qa1E Qa18 QfR Qa0Z Qa0X Qa19 QnN Qa0Y Qa0 QfU Qa1J QbW Qat QaE QoW QbS QcV QdUH QdUG QdUI Qfp Qgk.
Import panProps.
Import QdUJ Qc7 Qld QdLE Qdo1.
Definition core_name:=strlit "_decode_witness_node_body".
Definition chain_names:=List.map strlit["_decode_witness_node_mpt";"_decode_witness_node";"decode_witness_to_mpt";"mpt_from_witness"].
Definition decoder_table:=paid_table(YaX capped_prices) [(core_name,body_allowance witness_rate+100)]chain_names.
Import Qdo2 QeM QeO QJ QG.
Definition YlhA:N:=Eval vm_compute in body_allowance witness_rate+100.
Definition from_base:N:=Eval vm_compute in(YlhA+6170446031349).
Definition decode_base:N:=(YlhA+6170446031243).
Definition funded_prices:=[(strlit "mpt_from_witness",from_base);(strlit "decode_witness_to_mpt",decode_base);
(strlit "_decode_witness_node",(YlhA+54));(strlit "_decode_witness_node_mpt",(YlhA+21));
(core_name,(YlhA+0))].
Lemma core_lookup:FLOOKUP Yi core_name=Some([(strlit "db",One);(strlit "p",One);(strlit "n",One)],(funded_body,One)).
Proof. vm_compute;reflexivity. Qed.
Lemma funded_reflection:decoder_table=Some funded_prices.
Proof. vm_compute;reflexivity. Qed.
Theorem funded_environment:covered_starts(fun _ _ s0 k=>
Yeh witness_rate QG.entry_call(set_clock k s0) (Ycq funded_prices)).
Proof.
refine(YbZ _ _ _(body_paid witness_rate(N.le_refl _))).
intros input ctxt s0 k B.
refine(Ykgl witness_rate _ _ _ chain_names _ _ _ _ funded_reflection).
- intros f ps p sh m L Q;apply Yfi;exact(capped_prices_sound _ f ps p sh m L Q).
- apply YHV.
+intros f ps p sh m L Q;discriminate Q.
+intros ps p sh L;rewrite core_lookup in L;injection L as _<- _;exact B.
Qed.
End Qdo3.

Module Qdo4.
Import words alignment.
Import lemmas.
Import extra.
Import asm.
Import Base Classical.
Import string.
Import Qde Qau Qcn.
Import finite_map.
Import mlstring.
Import panLang.
Import panSem panProps.
Import ffi.
Import Challenge SourceSemantics NatE SubmissionModel Observations.
Import Ast GasLimit HostMemory.
Import QG QT QN QQ Qaa Qcz Qav Qfp Qdo1 QeM QeO Qfm.
Open Scope N_scope. Open Scope hol_string_scope.
Local Opaque evaluate Yi guestAst panSem.evaluate evaluate_decls.
Import Qdo3 Qld Qgk QL5 QJ.
Definition mpt_mark(p:prog 64):bool:=match p with DecCall _ _ f _ _=>bool_decide(f=strlit "decode_witness_to_mpt")|_=>false end.
Definition mpt_in:=Yh guestFn_mpt_from_witness.
Theorem funded_mpt C:witness_rate<=C ->covered_starts(fun _ _ s0 k=>
forall s,reached QG.entry_call(set_clock k s0)mpt_in s ->mapped s ->Yfx C s mpt_in from_base).
Proof.
intro Big;refine(YbZ _ _ _(YaA _ _ Yhr(YaA _ _ Yc3 funded_environment))).
intros input ctxt s0 k(D&Facts&Prices).
unfold start_setup in D;unfold Yf2 in Facts;cbv zeta in Facts;destruct Facts as(M&Sites&_).
pose proof(Yae _ _ _ D)as B.
destruct(YgW(set_clock k s0)M B(YgY _(proj1 M)Sites))as(U&P).
intros u Site Mu;set(start:=set_clock k s0)in*.

assert(A:Y8 u).
{ refine(YkR mpt_mark start u mpt_in 0 _ _ eq_refl eq_refl _ _ _ M B U P eq_refl Site(N.le_0_l _)).
- vm_compute;reflexivity.
- vm_compute;reflexivity.
- vm_compute;reflexivity.
- destruct tag;reflexivity.
- intros tag tail;destruct tag;vm_compute;reflexivity. }

destruct A as(h&fp&sp& (Ph&_) & (Low&High&_)).
assert(H:has_heap u)by(exists(w2n h);exists h;split;[exact Ph|split;[lia|exact High]]).
pose proof(Prices _ _ _ _ from_base witness_decl eq_refl u Site Mu H)as Pay.
intros r t j E Nt W;destruct(Pay _ _ _ E Nt W)as(L&G).
split;[|exact G].
unfold owed in*;destruct(resumes r)eqn:R;[|nia].
pose proof(proj1(YhK mpt_in u t r ltac:(vm_compute;reflexivity)Mu H E R));nia.
Qed.
End Qdo4.

Module Qdo5.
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
Import QT QU QaK QaZ QN QbL Qbc Qt6 QqA Qdl Qa0 QZ Qay.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import Qgv Qaw Qhq Qav QcK Qa7Q QiZ QdI QQ Qfw Qa7R QfR QaG Qo9 QiS Q7v Qae QKJ.
Import alist.
Import Qk7 Qa7S Qa7T QZ Qo9 Qaw QaD QGk QJ QU Qdl QaP QbL Qa0 QE2 Qnb Qag QcD QY Qip Qa7V Qa7W Qfu QHv Qaf Qh1 Qk9 Qei QbW QnN QnC Qli Qa6E QQ Qat Qc2 QlY Qhm Qe5 QaK QaE QiQ QaDf QaDe Qlo QaDd QaJE QaJC QhL QGz Qc9 Qc7 QaJG QaJz Qnj Qi0 QcV QbS Qa6S QAQ QbK QkJ Qvl Qj9 QG QaF9 Qa7z Qa6R QaFl QaG4 Qa7q QaJF QaDg QIj Qab QaK0 QaK6 QeM QeO Qoq Qlh QdLb QdLZ QdLd QEA QdLi QdLj QmB QaeX QEM QkL Qqt Qau Qaj Qfm.
Open Scope N_scope.

Import QFB.

Definition Ykwr:=walk_table|+ (strlit "memcpy",QdYD.copy).
Lemma YlhB F:@Yds F(YaX Ykwr).
Proof.
intros f ps p sh n Decl Lookup.
unfold Ykwr,YaX in Lookup;rewrite FLOOKUP_UPDATE in Lookup.
destruct(decide _)as[A|Z].
- subst f;injection Lookup as<-;exact(QdYD.YkRu F ps p sh Decl).
- exact(YkXt F _ _ _ _ _ Decl Lookup).
Qed.
Definition YlhC:N:=Eval vm_compute in match cell_body Ykwr(Yh guestFn_node_write_ref)with Some n=>n|None=>0 end.
Print YlhC.
Definition short_table:=Ykwr|+ (strlit "node_write_ref",YlhC).
Lemma YlhD:FLOOKUP Yi(strlit "node_write_ref")=Some([(strlit "child",One);(strlit "dst",One)],(Yh guestFn_node_write_ref,One)).
Proof. vm_compute;reflexivity. Qed.
Lemma YlhE:cell_body Ykwr(Yh guestFn_node_write_ref)=Some YlhC.
Proof. vm_compute;reflexivity. Qed.
Lemma YlhF F:@Yds F(YaX short_table).
Proof.
exact(YmM _ _ _ _ _ _(YlhB F)YlhD(YkXn F _ _ _(YlhB F)YlhE)).
Qed.
Definition finish_price:N:=Eval vm_compute in match cell_body short_table(Yh guestFn__node_rlp_finish)with Some n=>n|None=>0 end.
Definition walk_row:N:=Eval vm_compute in match cell_body(short_table|+ (strlit "_node_rlp_finish",finish_price))Ykp with Some n=>n|None=>0 end.
Print finish_price.
Print walk_row.
Lemma walk_checked:cell_body short_table(Yh guestFn__node_rlp_finish)=Some finish_price/\cell_body(short_table|+ (strlit "_node_rlp_finish",finish_price))Ykp=Some walk_row.
Proof. vm_compute;split;reflexivity. Qed.

Local Opaque short_table sharp_rows.

Theorem walk_row_work F:@Ycm F YI Ykp walk_row.
Proof.
destruct walk_checked as(A&B);refine(YkXn F _ _ _ _ B).
exact(YmM _ _ _ _ _ _(YlhF F)finish_decl(YkXn F _ _ _(YlhF F)A)).
Qed.
Definition fill_loop_price:=4+(4+walk_row)*YbFg.
Theorem sharp_walk_work {F} root(start:state 64 F):YbFk root start ->Yb2 root start(While Ykk Ykp)fill_loop_price.
Proof.
intros(Entry&Step)s r t k Site M Run Good Work;destruct(Entry s Site M)as(sp&frames&Layout).
set(inv:=fun st:state 64 F=>fun j:N=>reached root start(While Ykk Ykp)st/\mapped st/\
((~Yb0M Ykk st/\j=0) \/exists ptr chain,YmR st ptr chain/\j=walk_rank ptr chain)).
eapply N.le_trans with(m:=4+(4+walk_row)*walk_rank sp frames);
[|unfold fill_loop_price;pose proof(YbFh _ _ _ Layout);nia].
eapply(Ynt YI Ykk Ykp inv walk_row);
[|split;[exact Site|split;[exact M|right;exists sp,frames;auto]]|exact Run|exact Good|exact Work].
intros st j w res u(Here&Map&View)Guard NZ Clock Body NT.
assert(On:Yb0M Ykk st)by(exists w;auto).
destruct View as[(Off&_)|(ptr&chain&Stack& ->)];[contradiction|].
split;[intros h H;exact(walk_row_work F(dec_clock st)res u h Map Body NT H)|].
pose proof(YbFh _ _ _ Stack)as B;destruct res as[exit|];[destruct exit|];try lia.
- exfalso;exact(Yb1F Ykp eq_refl F _ _ Body).
- assert(Next:reached root start(While Ykk Ykp)u)by(eapply reached_child;[exact Here|eapply while_next_run;[exact Guard|exact NZ|lia|exact Body|auto]]).
pose proof(YQ _ _ _ _ Body Map)as Mu;destruct(classical_dec(Yb0M Ykk u))as[Active|Off].
+destruct(Step st u ptr chain Here Map Stack On ltac:(lia)Body Active)as(next&after&Packed&Move).
exists(walk_rank next after);split;[apply YbFj;[exact(proj1(proj2 Packed))|exact Move]|].
split;[exact Next|split;[exact Mu|right;exists next,after;auto]].
+exists 0;split;[lia|split;[exact Next|split;[exact Mu|left;auto]]].
Qed.
Definition fill_price:N:=Eval vm_compute in match normal_quote_using(fun _ _=>Some((4+walk_row)*YbFg))(over[])(Yh guestFn__node_rlp_fill)with Some n=>n|None=>0 end.
Lemma fill_checked:normal_quote_using(fun _ _=>Some((4+walk_row)*YbFg))(over[])(Yh guestFn__node_rlp_fill)=Some fill_price.
Proof. vm_compute;reflexivity. Qed.
Local Opaque over walk_row YbFg.
Theorem fill_covered:YjF(Yh guestFn__node_rlp_fill)fill_price.
Proof.
refine(YbZ _ _ _(YaA _ _ YkXp YkXo));intros input ctxt s0 k(Env&Size).
refine(YWx _ _ _ _ Env _ _ _ fill_checked).
cbn[Yh guestFn__node_rlp_fill body reached_loops];repeat split;try exact I.
intros e P;apply(f_equal(fun x:option N=>match x with Some n=>n|None=>0 end))in P;cbn beta iota in P;subst e.
exact(sharp_walk_work _ _ Size).
Qed.
End Qdo5.

Module Qdo6.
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
Import Qa1 QU QT QbS QtP Qc9 Qat QQ QN Qc2 QcV Qmk Qyo QxH QbW Qmg Qk2 QBO Qdl Qnn Qc7 QaE.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import extra.
Import SourceSemantics.
Import QO9 QMG QNr QBr QOZ Qp1 QeX QpD Qgq QNY QfG QoW QpB QN9.
Import list.

Import Qei QtC Qe5 Qgq QJ QsO QDg QkJ QzQ Qt3 Qqb QbK Qob QOq Qyz QmV QQY Qi6 Qvl Qja QEM QRQ Qvx QvA QdY QY QnM QyJ QtR Qof Qod Qn0 Qom QGz Qc9.
Local Opaque root_lookup.

Import QsD QeS Qdo QaS Qcq QbN Qcs Qax Qft QfO QJ Qaa Qg1 Qat QbK Qav QaP Qiw Qa4 QbJ Qgh Qvx QAQ Qae Qaw Qh6 QvA QyJ.
Local Opaque root_lookup.
 
Definition depth:N:=8000000.
 
 
Definition lift(c:N):N:=c+(if w2n Yz<?c then 100 else 0).
Lemma lift_mono a b:a<=b ->lift a<=lift b.
Proof. intro H;unfold lift;destruct(N.ltb_spec(w2n Yz)a),(N.ltb_spec(w2n Yz)b);lia. Qed.
Section Paid.
Context {F:Type}.
Variable C:N.
Definition room(s:state 64 F):=1+depth+lift(Ysq(globals s)).
Definition left(r:option(panSem.result 64)) (t:state 64 F):=match r with None|Some panSem.Break|Some panSem.Continue|Some(panSem.Return _)=>C*room t|_=>0 end.
Definition pays(s:state 64 F)p a:=forall r t k,evaluate(p,s)=(r,t) ->r<>Some TimeOut ->source_work YI p s=Some k ->k+left r t<=a+C*room s.
Lemma pays_work s p a:pays s p a ->YbL s p(a+C*room s).
Proof. intros P r t k E Nt W;pose proof(P r t k E Nt W);lia. Qed.
Lemma pays_more s p a b:pays s p a ->a<=b ->pays s p b.
Proof. intros P L r t k E Nt W;pose proof(P r t k E Nt W);lia. Qed.
Definition fits n gs:=Ysq gs<=n.
Lemma fits_other n gs key v:YaD5 Global key=true ->fits n gs ->fits n(gs|+ (key,v)).
Proof.
intros K;apply bool_decide_spec in K;unfold fits,Ysq;rewrite FLOOKUP_UPDATE;destruct(decide _);[|auto].
subst;intuition congruence.
Qed.
Lemma pays_flat allow(s:state 64 F)p b:(forall n,@Yso(fits n)F allow) ->arena_check allow p=true ->mapped s ->YbL s p b ->pays s p b.
Proof.
intros Env Chk M W r t k E Nt K;pose proof(W r t k E Nt K)as Le.
assert(G:successful r ->room t<=room s).
{ intro Ok;apply N.add_le_mono_l,lift_mono;exact(YpB(fits(Ysq(globals s))) (fits_other _)allow(Env _)p Chk s t r M(N.le_refl _)E Ok). }
destruct r as[[]|];unfold left;try lia.
all:specialize(G I);nia.
Qed.
Lemma pays_dec(s:state 64 F)key sh e q n:(forall v,eval s e=Some v ->sh=shape_of v ->pays(set_var key v s)q n) ->pays s(Dec key sh e q) (YI(Dec key sh e q)+n).
Proof.
intros Q r t k E Nt W;rewrite Ybb in W;cbn[work_layer]in W.
rewrite evaluate_eqn in E;cbn[evaluate_body]in E.
destruct(eval s e)as[v|];[|injection W as<-;injection E as<- <-;unfold left;lia].
destruct(bool_decide _)eqn:Bs;[|injection W as<-;injection E as<- <-;unfold left;lia].
assert(Shp:sh=shape_of v)by(apply bool_decide_spec in Bs;congruence).
rewrite<-?Ybb in W.
change(set_locals(locals s|+ (key,v))s)with(set_var key v s)in*.
destruct(evaluate(q,set_var key v s))as[o z]eqn:B;injection E as<- <-.
destruct(YaN YI q(set_var key v s))as[j J];rewrite J in W;injection W as<-.
pose proof(Q v eq_refl Shp o z j B Nt J)as P;change(room(set_var key v s))with(room s)in P.
match goal with|-context[left o ?u]=>assert(Lf:left o u=left o z)by(destruct o as[[]|];reflexivity);rewrite Lf end;lia.
Qed.
Lemma pays_seq(s:state 64 F)p q a b:pays s p a ->(forall u,evaluate(p,s)=(None,u) ->pays u q b) ->pays s(Seq p q) (1+(a+b)).
Proof.
intros P Q r t k E Nt W;rewrite Ybb in W;cbn[work_layer]in W.
rewrite evaluate_eqn in E;cbn[evaluate_body]in E;rewrite fix_clock_evaluate in E.
destruct(evaluate(p,s))as[[z|]u]eqn:L;rewrite<-?Ybb in W;
destruct(YaN YI p s)as[j J];rewrite J in W.
- injection E as<- <-;pose proof(P _ _ _ L Nt J);injection W as<-;change(1+j+left(Some z)u<=1+(a+b)+C*room s);lia.
- destruct(YaN YI q u)as[h H];rewrite H in W.
pose proof(P _ _ _ L ltac:(discriminate)J)as X;pose proof(Q _ eq_refl _ _ _ E Nt H);cbn[left]in X.
injection W as<-;change(1+(j+h)+left r t<=1+(a+b)+C*room s);lia.
Qed.
Lemma pays_if(s:state 64 F)e p q a b:(forall w,eval s e=Some(ValWord w) ->w<>n2w 0 ->pays s p a) ->(eval s e=Some(ValWord(n2w 0)) ->pays s q b) ->
pays s(If e p q) (YI(If e p q)+N.max a b).
Proof.
intros P Q r t k E Nt W;rewrite Ybb in W;cbn[work_layer]in W.
rewrite evaluate_eqn in E;cbn[evaluate_body]in E.
destruct(eval s e)as[[[w]| |]|]eqn:G;try solve[injection W as<-;injection E as<- <-;unfold left;lia].
rewrite<-?Ybb in W.
destruct(bool_decide(w=n2w 0))eqn:Z;cbn[negb]in*.
- apply bool_decide_spec in Z;subst w;destruct(YaN YI q s)as[j J];rewrite J in W;injection W as<-.
pose proof(Q eq_refl _ _ _ E Nt J);lia.
- assert(w<>n2w 0)by(intro e0;apply(proj2(bool_decide_spec _))in e0;congruence).
destruct(YaN YI p s)as[j J];rewrite J in W;injection W as<-.
pose proof(P w eq_refl ltac:(assumption)_ _ _ E Nt J);lia.
Qed.
 
Definition takes(s:state 64 F)f args d:=forall body ls rt v z,QJ.entry_call s f args body ls rt ->evaluate(body,set_locals ls(dec_clock s))=(Some(panSem.Return v),z) ->room z+d<=room s.
Lemma pays_bind key sh f args q(s:state 64 F)a b d:
(forall body ls rt,QJ.entry_call s f args body ls rt ->YbL(set_locals ls(dec_clock s))body a) ->takes s f args d ->
(forall(u z:state 64 F)v,u=set_var key v(set_locals(locals s)z) ->child_run(DecCall key sh f args q)s q u ->mapped z ->pays u q b) ->
mapped s ->pays s(DecCall key sh f args q) (YI(DecCall key sh f args q)+(a+(b-C*d))).
Proof.
intros Cost Grow Cont M r t k E good W.
rewrite Ybb in W;cbn[work_layer]in W;unfold Yih in W.
rewrite evaluate_eqn in E;cbn[evaluate_body]in E.
destruct(extra.OPT_MMAP _ _)as[vs|]eqn:Args;[|injection W as<-;injection E as<- <-;cbn[left];lia].
destruct(lookup_code _ _ _)as[[body[ls rt]]|]eqn:L;[|injection W as<-;injection E as<- <-;cbn[left];lia].
destruct(clock s=?0)eqn:Z;[injection W as<-;injection E as<- <-;contradiction|]. rewrite ?fix_clock_evaluate in E.
apply N.eqb_neq in Z.
assert(En:QJ.entry_call s f args body ls rt)by(exists vs;auto).
destruct(evaluate(body,set_locals ls(dec_clock s)))as[o z]eqn:B.
assert(Good:o<>Some TimeOut)by(intros ->;injection E as<- _;contradiction).
destruct(YaN YI body(set_locals ls(dec_clock s)))as[j J];rewrite J in W.
pose proof(Cost _ _ _ En _ _ _ B Good J)as Paid.
assert(Mz:mapped z)by exact(YQ _ _ _ _ B M).
destruct o as[res|];[destruct res|];cbn beta iota in W;try solve[injection W as<-;injection E as<- <-;cbn[left];lia].
pose proof(Grow _ _ _ _ _ En B)as Up.
destruct(andb _ _)eqn:Sh;[|injection W as<-;injection E as<- <-;cbn[left];lia].
apply Bool.andb_true_iff in Sh as[S1 S2];apply bool_decide_spec in S1;apply bool_decide_spec in S2.
lazymatch type of W with context[source_work _ q ?entry] =>
destruct(YaN YI q entry)as[h H];rewrite H in W;
destruct(evaluate(q,entry))as[o2 y]eqn:Q;
pose proof(Cont entry z _ eq_refl ltac:(eapply continuation_run;eassumption)Mz o2 y h Q)as P;change(room entry)with(room z)in P end.
injection E as<- <-;specialize(P good H).
match goal with|-context[left ?o ?u]=>assert(Lf:left o u=left o y)by(destruct o as[[]|];reflexivity);rewrite Lf end.
injection W as<-;nia.
Qed.
Lemma pays_call f args(s:state 64 F)a d:
(forall body ls rt,QJ.entry_call s f args body ls rt ->YbL(set_locals ls(dec_clock s))body a) ->takes s f args d ->d<=1+depth ->
pays s(panLang.Call(Some(None,None))f args) (YI(panLang.Call(Some(None,None))f args)+(a-C*d)).
Proof.
intros Cost Grow Small r t k E good W.
rewrite Ybb in W;cbn[work_layer]in W;unfold Yih in W.
rewrite evaluate_eqn in E;cbn[evaluate_body]in E.
destruct(extra.OPT_MMAP _ _)as[vs|]eqn:Args;[|injection W as<-;injection E as<- <-;cbn[left];lia].
destruct(lookup_code _ _ _)as[[body[ls rt]]|]eqn:L;[|injection W as<-;injection E as<- <-;cbn[left];lia].
destruct(clock s=?0)eqn:Z;[injection W as<-;injection E as<- <-;contradiction|]. rewrite ?fix_clock_evaluate in E.
assert(En:QJ.entry_call s f args body ls rt)by(exists vs;split;[exact Args|split;[exact L|apply N.eqb_neq,Z]]).
destruct(evaluate(body,set_locals ls(dec_clock s)))as[o z]eqn:B.
assert(Good:o<>Some TimeOut)by(intros ->;injection E as<- _;contradiction).
destruct(YaN YI body(set_locals ls(dec_clock s)))as[j J];rewrite J in W.
pose proof(Cost _ _ _ En _ _ _ B Good J)as Paid.
destruct o as[res|];[destruct res|];cbn beta iota in W,E;try solve[injection W as<-;injection E as<- <-;cbn[left];assert(1+depth<=room s)by(unfold room;lia);nia].
pose proof(Grow _ _ _ _ _ En B)as Up;injection W as<-.
repeat match type of E with(if ?b then _ else _)=_=>destruct b|match ?b with _=>_ end=_=>destruct b end;injection E as<- <-;cbn[left];
repeat match goal with|-context[room(set_locals ?l ?u)]=>change(room(set_locals l u))with(room u)end;nia.
Qed.
Lemma pays_body_call f args(s:state 64 F)a:
(forall body ls rt,QJ.entry_call s f args body ls rt ->pays(set_locals ls(dec_clock s))body a) ->
pays s(panLang.Call(Some(None,None))f args) (YI(panLang.Call(Some(None,None))f args)+a).
Proof.
intros Cost r t k E good W.
rewrite Ybb in W;cbn[work_layer]in W;unfold Yih in W.
rewrite evaluate_eqn in E;cbn[evaluate_body]in E.
destruct(extra.OPT_MMAP _ _)as[vs|]eqn:Args;[|injection W as<-;injection E as<- <-;cbn[left];lia].
destruct(lookup_code _ _ _)as[[body[ls rt]]|]eqn:L;[|injection W as<-;injection E as<- <-;cbn[left];lia].
destruct(clock s=?0)eqn:Z;[injection W as<-;injection E as<- <-;contradiction|]. rewrite ?fix_clock_evaluate in E.
assert(En:QJ.entry_call s f args body ls rt)by(exists vs;split;[exact Args|split;[exact L|apply N.eqb_neq,Z]]).
destruct(evaluate(body,set_locals ls(dec_clock s)))as[o z]eqn:B.
assert(Good:o<>Some TimeOut)by(intros ->;injection E as<- _;contradiction).
destruct(YaN YI body(set_locals ls(dec_clock s)))as[j J];rewrite J in W.
pose proof(Cost _ _ _ En _ _ _ B Good J)as Paid;change(room(set_locals ls(dec_clock s)))with(room s)in Paid.
destruct o as[res|];[destruct res|];cbn beta iota in W,E;try solve[injection W as<-;injection E as<- <-;cbn[left]in*;nia].
injection W as<-.
repeat match type of E with(if ?b then _ else _)=_=>destruct b|match ?b with _=>_ end=_=>destruct b end;injection E as<- <-;cbn[left]in*;
repeat match goal with|-context[room(set_locals ?l ?u)]=>change(room(set_locals l u))with(room u)end;nia.
Qed.
Lemma pays_body_bind key sh f args q(s:state 64 F)a b:
(forall body ls rt,QJ.entry_call s f args body ls rt ->pays(set_locals ls(dec_clock s))body a) ->
(forall(u z:state 64 F)v,u=set_var key v(set_locals(locals s)z) ->child_run(DecCall key sh f args q)s q u ->mapped z ->pays u q b) ->
mapped s ->pays s(DecCall key sh f args q) (YI(DecCall key sh f args q)+(a+b)).
Proof.
intros Cost Cont M r t k E good W.
rewrite Ybb in W;cbn[work_layer]in W;unfold Yih in W.
rewrite evaluate_eqn in E;cbn[evaluate_body]in E.
destruct(extra.OPT_MMAP _ _)as[vs|]eqn:Args;[|injection W as<-;injection E as<- <-;cbn[left]in*;lia].
destruct(lookup_code _ _ _)as[[body[ls rt]]|]eqn:L;[|injection W as<-;injection E as<- <-;cbn[left]in*;lia].
destruct(clock s=?0)eqn:Z;[injection W as<-;injection E as<- <-;contradiction|]. rewrite ?fix_clock_evaluate in E.
apply N.eqb_neq in Z.
assert(En:QJ.entry_call s f args body ls rt)by(exists vs;auto).
destruct(evaluate(body,set_locals ls(dec_clock s)))as[o z]eqn:B.
assert(Good:o<>Some TimeOut)by(intros ->;injection E as<- _;contradiction).
destruct(YaN YI body(set_locals ls(dec_clock s)))as[j J];rewrite J in W.
pose proof(Cost _ _ _ En _ _ _ B Good J)as Paid;change(room(set_locals ls(dec_clock s)))with(room s)in Paid.
assert(Mz:mapped z)by exact(YQ _ _ _ _ B M).
destruct o as[res|];[destruct res|];cbn beta iota in W;try solve[injection W as<-;injection E as<- <-;cbn[left]in*;lia].
cbn[left]in Paid.
destruct(andb _ _)eqn:Sh;[|injection W as<-;injection E as<- <-;cbn[left]in*;lia].
apply Bool.andb_true_iff in Sh as[S1 S2];apply bool_decide_spec in S1;apply bool_decide_spec in S2.
lazymatch type of W with context[source_work _ q ?entry] =>
destruct(YaN YI q entry)as[h H];rewrite H in W;
destruct(evaluate(q,entry))as[o2 y]eqn:Q;
pose proof(Cont entry z _ eq_refl ltac:(eapply continuation_run;eassumption)Mz o2 y h Q)as P;change(room entry)with(room z)in P end.
injection E as<- <-;specialize(P good H).
match goal with|-context[left ?o ?u]=>assert(Lf:left o u=left o y)by(destruct o as[[]|];reflexivity);rewrite Lf end.
injection W as<-;nia.
Qed.
 
Theorem pays_rounds g body(inv:state 64 F ->N ->Prop)price
(step:forall s n v r u,inv s n ->eval s g=Some(ValWord v) ->v<>n2w 0 ->0<clock s ->evaluate(body,dec_clock s)=(r,u) ->r<>Some TimeOut ->
pays(dec_clock s)body price/\ match r with None|Some panSem.Continue=>exists m,m<n/\inv u m|_=>0<n end):
forall n s,inv s n ->pays s(While g body) (YI(While g body)+(YI(While g body)+price)*n).
Proof.
induction n as[n IH]using(well_founded_induction N.lt_wf_0).
intros s I r t k E good W.
rewrite Ybb in W;cbn[work_layer]in W;unfold Yao in W.
rewrite evaluate_eqn in E;cbn[evaluate_body]in E;rewrite fix_clock_evaluate in E.
destruct(eval s g)as[[[v]|fs|nm fs]|]eqn:G;try solve[injection W as<-;injection E as<- <-;cbn[left];lia].
destruct(bool_decide(v=n2w 0))eqn:Z;cbn[negb andb]in E,W;[injection W as<-;injection E as<- <-;cbn[left];lia|].
destruct(clock s=?0)eqn:K;[injection E as<- <-;contradiction|apply N.eqb_neq in K].
cbn[negb andb]in W;destruct(evaluate(body,dec_clock s))as[res u]eqn:B.
assert(nt:res<>Some TimeOut)by(intros ->;injection E as<- _;contradiction).
destruct(step _ _ _ _ _ I G ltac:(intro e;apply(proj2(bool_decide_spec _))in e;congruence)ltac:(lia)B nt)as[bound next].
destruct(YaN YI body(dec_clock s))as[j J];pose proof(bound _ _ _ B nt J)as Pd;change(room(dec_clock s))with(room s)in Pd.
rewrite<-Ybb,J in W.
destruct res as[res|];[destruct res|];cbn[Yli]in W;cbn[left]in Pd;
try solve[injection W as<-;injection E as<- <-;cbn[left];nia].
all:destruct next as(m&smaller&next);
destruct(YaN YI(While g body)u)as[h H];
pose proof(IH _ smaller u next _ _ _ E good H);rewrite H in W;injection W as<-;nia.
Qed.
End Paid.

 
Definition growing:list mlstring:=List.map strlit["htab_item";"htab_has";"htab_set";"ws_storage_root_of";"mpt_from_witness";"u256_is_zero";"u256_to_be_min";"rlp_encode_bytes";"memcpy";"mpt_set";"mpt_root";"alloc";
"keccak256";"key_to_nibbles";"mpt_nibble_key";"_mpt_delete_node";"_mpt_insert_node";
"rlp_list_header_len";"rlp_encode_list_header";"rlp_value_encoded_len";"node_ref_len";"node_write_ref";"_node_rlp_begin";"_node_needs_rlp";"_node_rlp_finish";"_node_rlp_fill";"node_rlp";"node_hash";
"scratch_alloc";"scratch_mark";"scratch_release";"mpt_fail"].
Definition grows f:=existsb(fun g=>bool_decide(f=g))growing.
Definition heap_checked f:=match FLOOKUP Yi f with None=>false|Some(_,(p,_))=>orb(bool_decide(f=strlit "alloc"))(andb(YjS[]p)(andb(YhI p)(excludes_site YlQ Yl2 p)))end.
Lemma growing_checked:List.forallb heap_checked growing=true.
Proof. vm_compute;reflexivity. Qed.
Lemma body_fits {F} n p(s t:state 64 F)v:YjS[]p=true ->YhI p=true ->excludes_site YlQ Yl2 p=true ->
mapped s ->fits n(globals s) ->evaluate(p,s)=(Some(panSem.Return v),t) ->fits n(globals t).
Proof.
intros A B D M Fit E;unfold fits in*.
assert(Q:(exists hp,FLOOKUP(globals s)(strlit "heap_ptr")=Some(ValWord hp) /\w2n hp<=w2n Yz) \/Ysq(globals s)=1+w2n Yz).
{ unfold Ysq;destruct(FLOOKUP(globals s)(strlit "heap_ptr"))as[[[hp]|?|? ?]|]eqn:H;try(right;reflexivity).
destruct(N.leb_spec(w2n hp)(w2n Yz));[left;exists hp;split;[reflexivity|assumption]|right;reflexivity]. }
destruct Q as[(hp&H&Le)|Full].
- destruct(Yho p s t(w2n hp)v(proj1 M)A B D(ex_intro _ hp(conj H(conj(N.le_refl _)Le)))E)as(hq&Hq&Lo&Hi).
unfold Ysq in*;rewrite H in Fit;rewrite Hq;cbn[ValWord]in*.
destruct(N.leb_spec(w2n hp)(w2n Yz));[|lia];destruct(N.leb_spec(w2n hq)(w2n Yz));lia.
- pose proof(Yb6S(globals t))as Cap;rewrite Full in Fit;change(w2n Yz)with 2952790016 in Fit;lia.
Qed.
Theorem growing_env {F} n:@Yso(fits n)F grows.
Proof.
intros f Ok vs p ls sh L s t v M Fit E;unfold grows in Ok;apply existsb_exists in Ok as(g&In&Eq);apply bool_decide_spec in Eq;subst g.
pose proof(proj1(List.forallb_forall _ _)growing_checked f In)as Q;unfold heap_checked in Q.
pose proof L as L0;unfold lookup_code in L0;destruct(FLOOKUP Yi f)as[[ps[q rt]]|]eqn:D;[|discriminate Q].
destruct(andb _ _)in L0;[injection L0 as -> <- <-|discriminate L0].
apply orb_true_iff in Q as[Q|Q].
- apply bool_decide_spec in Q;subst f;destruct(Yd1 _ _ _ _ _ _ _ _ Yew L)as(w& -> &_).
exact(N.le_trans _ _ _(proj1(Yb6T _ _ _ _ s t v(proj1 M)L E))Fit).
- apply andb_true_iff in Q as[A Q];apply andb_true_iff in Q as[B X].
match type of E with evaluate(_,?u)=_=>exact(body_fits n p u t v A B X M Fit E)end.
Qed.
 
Definition below_heap {F} (s t:state 64 F):=Ysq(globals t)<=Ysq(globals s).
Lemma flat_grows {F} p(s t:state 64 F)r:arena_check grows p=true ->mapped s ->evaluate(p,s)=(r,t) ->successful r ->below_heap s t.
Proof. intros Chk M E Ok;exact(YpB(fits(Ysq(globals s)))(fits_other _)grows(growing_env _)p Chk s t r M(N.le_refl _)E Ok). Qed.
Lemma bound_return {F} key sh f args q(s t:state 64 F)v:evaluate(DecCall key sh f args q,s)=(Some(panSem.Return v),t) ->
exists body ls rt rv z y,QJ.entry_call s f args body ls rt/\evaluate(body,set_locals ls(dec_clock s))=(Some(panSem.Return rv),z) /\
evaluate(q,set_var key rv(set_locals(locals s)z))=(Some(panSem.Return v),y) /\globals t=globals y.
Proof.
intro E;rewrite evaluate_eqn in E;cbn[evaluate_body]in E.
destruct(extra.OPT_MMAP _ _)as[vs|]eqn:Args;[|discriminate E].
destruct(lookup_code _ _ _)as[[body[ls rt]]|]eqn:L;[|discriminate E].
destruct(clock s=?0)eqn:Z;[discriminate E|];rewrite ?fix_clock_evaluate in E;apply N.eqb_neq in Z.
destruct(evaluate(body,_))as[o z]eqn:B;destruct o as[[]|];try discriminate E.
destruct(andb _ _);[|discriminate E].
match type of E with context[evaluate(q,?en)]=>destruct(evaluate(q,en))as[o y]eqn:Q;injection E as -> <- end.
eexists body,ls,rt,_,z,y;split;[exists vs;auto|split;[exact B|split;[exact Q|reflexivity]]].
Qed.
Lemma bound_none {F} key sh f args q(s t:state 64 F):evaluate(DecCall key sh f args q,s)=(None,t) ->exists(st y:state 64 F),evaluate(q,st)=(None,y).
Proof.
intro E;rewrite evaluate_eqn in E;cbn[evaluate_body]in E.
destruct(extra.OPT_MMAP _ _)as[vs|]eqn:Args;[|discriminate E].
destruct(lookup_code _ _ _)as[[body[ls rt]]|]eqn:L;[|discriminate E].
destruct(clock s=?0)eqn:Z;[discriminate E|];rewrite ?fix_clock_evaluate in E.
destruct(evaluate(body,_))as[o z]eqn:B;destruct o as[[]|];try discriminate E.
destruct(andb _ _);[|discriminate E].
match type of E with context[evaluate(q,?en)]=>destruct(evaluate(q,en))as[o y]eqn:Q;injection E as -> <- end;eauto.
Qed.
Lemma alloc_room {F} n pc ls rt(s t:state 64 F)v:code s=Yi ->lookup_code Yi(strlit "alloc")[ValWord n]=Some(pc,(ls,rt)) ->
evaluate(pc,set_locals ls s)=(Some(panSem.Return v),t) ->room t+N.min(w2n n)100<=room s.
Proof.
intros C0 L E;unfold lookup_code in L;rewrite Yew in L;destruct(_&&_)%bool;[injection L as<- <- <-|discriminate L].
apply(YdT _ _ n v)in E;[|exact C0|reflexivity];destruct E as(p&Old&Room&Cap&_&_&Writes).
unfold room,lift,Ysq;cbn[globals set_locals]in Old,Writes;rewrite Writes,FLOOKUP_UPDATE,Old.
destruct(decide(strlit "heap_ptr"=strlit "heap_ptr"));[|congruence]. cbn[ValWord].
destruct(N.leb_spec(w2n(Yab p n))(w2n Yz));[|lia].
destruct(N.ltb_spec(w2n Yz)(w2n Yz-w2n(Yab p n)));[lia|].
destruct(N.leb_spec(w2n p)(w2n Yz))as[Within|Outside];[specialize(Room Within);destruct(N.ltb_spec(w2n Yz)(w2n Yz-w2n p));lia|].
destruct(N.ltb_spec(w2n Yz)(1+w2n Yz));lia.
Qed.
Lemma alloc_takes {F} key sh e q(s t:state 64 F)v n:arena_check grows q=true ->mapped s ->eval s e=Some(ValWord n) ->
evaluate(DecCall key sh(strlit "alloc") [e]q,s)=(Some(panSem.Return v),t) ->room t+N.min(w2n n)100<=room s.
Proof.
intros Chk M Ev E;destruct(bound_return _ _ _ _ _ _ _ _ E)as(body&ls&rt&rv&z&y& (vs&Args&L&Ck) &B&Q&G).
cbn[extra.OPT_MMAP]in Args;rewrite Ev in Args;injection Args as<-;rewrite(proj1 M)in L.
pose proof(alloc_room _ _ _ _(dec_clock s)z rv(proj1 M)L B)as Drop;change(room(dec_clock s))with(room s)in Drop.
assert(Mz:mapped z)by exact(YQ _ _ _ _ B M).
pose proof(flat_grows q _ y _ Chk(Mz:mapped(set_var key rv(set_locals(locals s)z)))Q I)as Le;unfold below_heap in Le;cbn[set_var set_locals globals]in Le.
apply lift_mono in Le;unfold room in*;rewrite G;lia.
Qed.
Definition key_short:=match Yh guestFn_mpt_nibble_key with Seq a _=>a|_=>panLang.Skip end.
Definition key_long:=match Yh guestFn_mpt_nibble_key with Seq _ b=>b|_=>panLang.Skip end.
Lemma nibble_takes {F}(s t:state 64 F)v:mapped s ->Ya s(strlit "klen")(n2w 32) ->evaluate(Yh guestFn_mpt_nibble_key,s)=(Some(panSem.Return v),t) ->
room t+64<=room s.
Proof.
intros M K E;change(evaluate(Seq key_short key_long,s)=(Some(panSem.Return v),t))in E.
rewrite evaluate_eqn in E;cbn[evaluate_body]in E;rewrite fix_clock_evaluate in E.
destruct(evaluate(key_short,s))as[r u]eqn:A;unfold key_short in A;cbn[Yh guestFn_mpt_nibble_key body]in A.
rewrite evaluate_eqn in A;cbn[evaluate_body]in A.
match type of A with context[match ?x with _=>_ end]=>destruct x as[[[w]| |]|]end;try(injection A as<- <-;discriminate E).
destruct(bool_decide _);cbn[negb]in A.
- rewrite evaluate_eqn in A;cbn[evaluate_body]in A;injection A as<- <-.
unfold key_long in E;cbn[Yh guestFn_mpt_nibble_key body]in E.
refine(alloc_takes _ _ _ _ s t v(n2w 64)_ M _ E);[vm_compute;reflexivity|].
cbn[eval extra.OPT_MMAP];unfold Ya in K;rewrite K;vm_compute;reflexivity.
- rewrite evaluate_eqn in A;cbn[evaluate_body]in A;rewrite fix_clock_evaluate in A.
match type of A with context[evaluate(?c,s)]=>destruct(evaluate(c,s))as[r1 u1]eqn:C1 end.
assert(L1:successful r1 ->below_heap s u1)by(intro Ok;refine(flat_grows _ s u1 r1 _ M C1 Ok);vm_compute;reflexivity).
pose proof(YQ _ _ _ _ C1 M)as M1.
destruct r1 as[x|].
+injection A as<- <-;injection E as -> <-.
exfalso;rewrite evaluate_eqn in C1;cbn[evaluate_body]in C1.
repeat match type of C1 with match ?x with _=>_ end=_=>destruct x|(if ?x then _ else _)=_=>destruct x end;discriminate C1.
+pose proof(L1 I)as Le;unfold below_heap in Le.
destruct r as[x|].
*injection E as -> <-.
assert(Lt:room u+64<=room u1).
{ refine(alloc_takes _ _ _ _ u1 u v(n2w 64)_ M1 _ A);[vm_compute;reflexivity|reflexivity]. }
apply lift_mono in Le;unfold room in*;lia.
*exfalso;destruct(bound_none _ _ _ _ _ _ _ A)as(st&y&Q).
destruct(YpG _ _ _ _ Q)as(z&_&R).
rewrite evaluate_eqn in R;cbn[evaluate_body]in R.
repeat match type of R with match ?x with _=>_ end=_=>destruct x|(if ?x then _ else _)=_=>destruct x end;discriminate R.
Qed.


Definition set_rest:=match Yh guestFn_mpt_set with DecCall _ _ _ _ q=>q|_=>panLang.Skip end.
Lemma set_takes {F}(s:state 64 F)a b c d:mapped s ->takes s(strlit "mpt_set")[a;b;panLang.Const(n2w 32);c;d]64.
Proof.
intros M body ls rt v z(vs&Args&L&Ck)B.
rewrite(proj1 M)in L;unfold lookup_code in L.
assert(D:FLOOKUP Yi(strlit "mpt_set")=Some([(strlit "m",One);(strlit "key",One);(strlit "klen",One);(strlit "vptr",One);(strlit "vlen",One)],(Yh guestFn_mpt_set,One)))by(vm_compute;reflexivity).
rewrite D in L;destruct(andb _ _)in L;[injection L as<- <- <-|discriminate L].
cbn[extra.OPT_MMAP]in Args.
destruct(eval s a)as[va|];[|discriminate Args];destruct(eval s b)as[vb|];[|discriminate Args];
destruct(eval s c)as[vc|];[|discriminate Args];destruct(eval s d)as[vd|];[|discriminate Args];injection Args as<-.
set(en:=set_locals _(dec_clock s))in B.
assert(Me:mapped en)by exact M.
assert(K:eval en(Var Local(strlit "klen"))=Some(ValWord(n2w 32)))by(vm_compute;reflexivity).
change(evaluate(DecCall(strlit "nk")(Comb[One;One])(strlit "mpt_nibble_key")[Var Local(strlit "m");Var Local(strlit "key");Var Local(strlit "klen")]set_rest,en)=(Some(panSem.Return v),z))in B.
destruct(bound_return _ _ _ _ _ _ _ _ B)as(body2&l2&rt2&rv&u&y& (vs2&Args2&L2&Ck2) &B2&Q&G).
rewrite(proj1 Me)in L2;unfold lookup_code in L2.
assert(D2:FLOOKUP Yi(strlit "mpt_nibble_key")=Some([(strlit "m",One);(strlit "key",One);(strlit "klen",One)],(Yh guestFn_mpt_nibble_key,Comb[One;One])))by(vm_compute;reflexivity).
rewrite D2 in L2;destruct(andb _ _)in L2;[injection L2 as<- <- <-|discriminate L2].
cbn[extra.OPT_MMAP]in Args2;rewrite K in Args2.
destruct(eval en(Var Local(strlit "m")))as[v1|];[|discriminate Args2];destruct(eval en(Var Local(strlit "key")))as[v2|];[|discriminate Args2];injection Args2 as<-.
match type of B2 with evaluate(_,?e2)=_=>assert(Lt:room u+64<=room e2)by(refine(nibble_takes e2 u rv Me _ B2);vm_compute;reflexivity);change(room e2)with(room s)in Lt end.
assert(Mu:mapped u)by exact(YQ _ _ _ _ B2 Me).
assert(Ck3:arena_check grows set_rest=true)by(vm_compute;reflexivity).
pose proof(flat_grows set_rest _ y _ Ck3(Mu:mapped(set_var(strlit "nk")rv(set_locals(locals en)u)))Q I)as Le.
unfold below_heap in Le;cbn[set_var set_locals globals]in Le;apply lift_mono in Le;unfold room in*;rewrite G;lia.
Qed.
Lemma grows_takes {F}(s:state 64 F)f args:mapped s ->grows f=true ->takes s f args 0.
Proof.
intros M Ok body ls rt v z(vs&Args&L&Ck)B;rewrite(proj1 M)in L.
pose proof(growing_env(Ysq(globals s))f Ok vs body ls rt L(dec_clock s)z v M(N.le_refl _)B)as Le;unfold fits in Le;apply lift_mono in Le;unfold room;change(globals(dec_clock s))with(globals s)in Le;lia.
Qed.

 
Section Quote.
Context {F:Type}.
Variable C:N.
Variable root:prog 64.
Variable start:state 64 F.
Variable callee:mlstring ->option N.
Hypothesis Env:YiY root start callee.
Variable marks:prog 64 ->option N.
Variable bodies:mlstring ->option N.
Hypothesis bodies_ok:forall f ps p sh n s,FLOOKUP Yi f=Some(ps,(p,sh)) ->bodies f=Some n ->reached root start p s ->mapped s ->pays C s p n.
Definition alloc_bytes f(args:list(exp 64)):N:=match args with[panLang.Const w]=>if bool_decide(f=strlit "alloc")then N.min(w2n w)100 else 0|_=>0 end.
Definition paid_name f:=orb(bool_decide(f=strlit "mpt_set"))(match bodies f with Some _=>true|None=>false end).
Fixpoint has_set(p:prog 64):bool:=match p with
|Dec _ _ _ b=>has_set b|DecCall _ _ f _ b=>orb(orb(bool_decide(f=strlit "alloc"))(paid_name f))(has_set b)
|Seq a b|If _ a b=>orb(has_set a)(has_set b)|While _ b=>has_set b
|panLang.Call _ f _=>paid_name f|_=>false end.
Definition flat_quote p:=if has_set p then None else if arena_check grows p then region_quote no_marks no_loops callee p else None.
Definition set_call f(args:list(exp 64)):=match args with[_;_;panLang.Const k;_;_]=>andb(bool_decide(f=strlit "mpt_set"))(w2n k=?32)|_=>false end.
Fixpoint heap_quote p:option N:=match marks p with Some n=>Some n|None=>match flat_quote p with Some n=>Some n|None=>match p with
|Dec _ _ _ b=>YjB(YI p)(heap_quote b)
|DecCall _ _ f args b=>match bodies f with Some u=>YjB(YI p)(Yp7(Some u)(heap_quote b))|None=>if grows f then YjB(YI p)(Yp7(callee f)(option_map(fun k=>k-C*alloc_bytes f args)(heap_quote b)))else None end
|Seq a b=>YjB 1(Yp7(heap_quote a)(heap_quote b))
|If _ a b=>YjB(YI p)(YAz N.max(heap_quote a)(heap_quote b))
|panLang.Call(Some(None,None))f args=>if set_call f args then match callee f with Some u=>if u<=?64*C then Some(YI p)else None|None=>None end else match bodies f with Some u=>Some(YI p+u)|None=>None end
|_=>None end end end.
Definition paid p a:=forall s,reached root start p s ->mapped s ->pays C s p a.
Lemma call_cost p f args(s:state 64 F)u body ls rt:reached root start p s ->mapped s ->callee f=Some u ->
child_run p s body(set_locals ls(dec_clock s)) ->QJ.entry_call s f args body ls rt ->YbL(set_locals ls(dec_clock s))body u.
Proof.
intros R M Cu Step(vs&_&L&_);rewrite(proj1 M)in L;unfold lookup_code in L.
destruct(FLOOKUP Yi f)as[[ps[q sh]]|]eqn:D;[|discriminate L];destruct(andb _ _)in L;[injection L as -> <- <-|discriminate L].
intros r t k;exact(Env f ps body sh u D Cu _ r t k(reached_child _ _ _ _ _ _ R Step)M).
Qed.
Lemma args_take(s:state 64 F)f args:mapped s ->grows f=true ->takes s f args(alloc_bytes f args).
Proof.
intros M Gr;pose proof(grows_takes s f args M Gr)as Zero;unfold alloc_bytes.
destruct args as[|a[|? ?]];try exact Zero;destruct a;try exact Zero.
destruct(bool_decide(f=strlit "alloc"))eqn:Fe;[|exact Zero];apply bool_decide_spec in Fe;subst f.
intros body ls rt v z(vs&Args&L&Ck)B;cbn[extra.OPT_MMAP eval]in Args;injection Args as<-;rewrite(proj1 M)in L.
exact(alloc_room _ _ _ _(dec_clock s)z v(proj1 M)L B).
Qed.
Lemma quote_marks p n:(forall q m,List.In(q,m)(marked_regions marks p) ->paid q m) ->heap_quote p=Some n ->paid p n.
Proof.
revert p n;fix rec 1;intros p n Mk Q s R M.
assert(Holes:match marks p with Some m=>paid p m|None=>True end).
{ destruct(marks p)eqn:E;[|exact I];apply Mk;destruct p;cbn[marked_regions];rewrite E;left;reflexivity. }
destruct p;cbn[heap_quote]in Q;destruct(marks _)as[mk0|]eqn:Em;try(injection Q as<-;exact(Holes s R M)).
all:destruct(flat_quote _)as[k|]eqn:Fl;try(injection Q as<-;unfold flat_quote in Fl;destruct(has_set _);[discriminate Fl|];destruct(arena_check _ _)eqn:Chk;[|discriminate Fl];
refine(pays_flat C grows s _ k(fun j=>growing_env j)Chk M _);intros r t j;exact(YQZ root start no_marks callee _ k Env(unmarked _ _)Fl s r t j R M)).
all:try discriminate Q;clear Fl Holes;cbn[marked_regions]in Mk;rewrite Em in Mk.
- destruct(heap_quote p)as[k|]eqn:B;[|discriminate Q];injection Q as<-.
apply pays_dec;intros v V Sh;refine(rec p k Mk B _ _ _).
+exact(reached_child _ _ _ _ _ _ R(dec_run _ _ _ _ _ _ V Sh)).
+exact M.
- destruct(heap_quote p1)as[k1|]eqn:B1;[|discriminate Q];destruct(heap_quote p2)as[k2|]eqn:B2;[|discriminate Q];injection Q as<-.
apply pays_seq.
+exact(rec p1 k1(fun q m In=>Mk q m(List.in_or_app _ _ _(or_introl In)))B1 s(reached_child _ _ _ _ _ _ R(seq_left_run _ _ _))M).
+intros u Run;exact(rec p2 k2(fun q m In=>Mk q m(List.in_or_app _ _ _(or_intror In)))B2 u(reached_child _ _ _ _ _ _ R(seq_right_run _ _ _ _ Run))(YQ _ _ _ _ Run M)).
- destruct(heap_quote p1)as[k1|]eqn:B1;[|discriminate Q];destruct(heap_quote p2)as[k2|]eqn:B2;[|discriminate Q];injection Q as<-.
apply pays_if.
+intros w W Nz;refine(rec p1 k1(fun q m In=>Mk q m(List.in_or_app _ _ _(or_introl In)))B1 s _ M).
pose proof(branch_run e p1 p2 s w W)as Step;destruct(bool_decide(w=n2w 0))eqn:Z in Step;[exfalso;apply Nz,(proj1(bool_decide_spec _)Z)|];cbn[negb]in Step;exact(reached_child _ _ _ _ _ _ R Step).
+intros W;refine(rec p2 k2(fun q m In=>Mk q m(List.in_or_app _ _ _(or_intror In)))B2 s _ M).
pose proof(branch_run e p1 p2 s _ W)as Step;destruct(bool_decide(_=n2w 0))eqn:Z in Step;[|exfalso;pose proof(proj2(bool_decide_spec _)(eq_refl(n2w 0:word 64)))as Z';congruence];cbn[negb]in Step;exact(reached_child _ _ _ _ _ _ R Step).
- destruct o as[[[dst|] [h|]]|];try discriminate Q.
destruct(set_call _ _)eqn:Sc;
[|destruct(bodies _)as[u|]eqn:Bu;[|discriminate Q];injection Q as<-;apply pays_body_call;intros body ls rt Enter;pose proof Enter as(vs&_&L0&_);
pose proof(reached_child _ _ _ _ _ _ R(called_run _ _ _ _ _ _ _ Enter))as Rb;unfold lookup_code in L0;rewrite(proj1 M)in L0;
match type of L0 with context[FLOOKUP Yi ?g]=>destruct(FLOOKUP Yi g)as[[ps0[p0 sh0]]|]eqn:D0;[|discriminate L0]end;
destruct(_&&_)%bool in L0;[injection L0 as -> <- <-|discriminate L0];exact(bodies_ok _ _ _ _ _ _ D0 Bu Rb M)].
destruct(callee _)as[u|]eqn:Cu;[|discriminate Q];destruct(N.leb_spec u(64*C));[|discriminate Q];injection Q as<-.
unfold set_call in Sc.
repeat match type of Sc with match ?y with _=>_ end=_=>is_var y;destruct y;try discriminate Sc end.
apply andb_true_iff in Sc as[Sf Sk];apply bool_decide_spec in Sf;apply N.eqb_eq in Sk;subst.
match type of Sk with w2n ?k=_=>assert(k=n2w 32)as->by(rewrite<-(n2w_w2n k),Sk;reflexivity)end.
eapply pays_more;[refine(pays_call C _ _ s u 64 _(set_takes s _ _ _ _ M)ltac:(vm_compute;discriminate))|lia].
intros body ls rt Enter;exact(call_cost _ _ _ s u body ls rt R M Cu(called_run _ _ _ _ _ _ _ Enter)Enter).
- destruct(bodies _)as[u|]eqn:Bu.
+destruct(heap_quote p)as[k|]eqn:B;[|discriminate Q];injection Q as<-.
eapply pays_more;[refine(pays_body_bind C _ _ _ _ p s u k _ _ M)|apply N.le_refl].
*intros body ls rt Enter;pose proof Enter as(vs&_&L0&_);
pose proof(reached_child _ _ _ _ _ _ R(bound_run _ _ _ _ _ _ _ _ _ Enter))as Rb;unfold lookup_code in L0;rewrite(proj1 M)in L0.
match type of L0 with context[FLOOKUP Yi ?g]=>destruct(FLOOKUP Yi g)as[[ps0[p0 sh0]]|]eqn:D0;[|discriminate L0]end.
destruct(_&&_)%bool in L0;[injection L0 as -> <- <-|discriminate L0];exact(bodies_ok _ _ _ _ _ _ D0 Bu Rb M).
*intros u' z v Eq Step Mz;refine(rec p k Mk B u'(reached_child _ _ _ _ _ _ R Step)_);rewrite Eq;exact Mz.
+destruct(grows _)eqn:Gr;[|discriminate Q];destruct(callee _)as[u|]eqn:Cu;[|discriminate Q];destruct(heap_quote p)as[k|]eqn:B;[|discriminate Q];injection Q as<-.
eapply pays_more;[refine(pays_bind C _ _ _ _ p s u k _ _(args_take s _ _ M Gr)_ M)|apply N.le_refl].
*intros body ls rt Enter;exact(call_cost _ _ _ s u body ls rt R M Cu(bound_run _ _ _ _ _ _ _ _ _ Enter)Enter).
*intros u' z v Eq Step Mz;refine(rec p k Mk B u'(reached_child _ _ _ _ _ _ R Step)_);rewrite Eq;exact Mz.
Qed.
End Quote.

 
Lemma counted_pays {F} C root(start s:state 64 F)i e b pos row L:
framed_stride i b=Some 1 ->L<2^63 ->
(forall st u:state 64 F,eval st e=Some(ValWord pos) ->evaluate(b,st)=(None,u) ->eval u e=Some(ValWord pos)) ->
(forall st:state 64 F,eval st e=Some(ValWord pos) ->eval(dec_clock st)e=Some(ValWord pos)) ->
framed_stride i b=Some 1 ->paid C root start b row ->
reached root start(While(below i e)b)s ->mapped s ->Ya s i(n2w 0) ->eval s e=Some(ValWord pos) ->w2n pos<=L ->
pays C s(While(below i e)b) (scan_cost(below i e)b row L).
Proof.
intros Step Small Keep Tick _ Body Site M Zero Upper Fit.
set(inv:=fun(st:state 64 F)(n:N)=>exists v,Ya st i(n2w v) /\v<=w2n pos/\reached root start(While(below i e)b)st/\mapped st/\eval st e=Some(ValWord pos) /\n=L+1-v).
refine(pays_rounds C(below i e)b inv row _(L+1)s _).
2:{ exists 0;split;[exact Zero|split;[lia|split;[exact Site|split;[exact M|split;[exact Upper|lia]]]]]. }
intros st n w r u(v&Idx&Le&Here&Map&Up& ->)G Nz Ck Run Ok.
pose proof(YkOM st i e v pos w Idx Up ltac:(lia)ltac:(lia)G Nz)as Lt.
pose proof(reached_child _ _ _ _ _ _ Here(while_body_run _ _ _ _ G Nz ltac:(lia)))as Inside.
split;[exact(Body(dec_clock st)Inside Map)|].
pose proof(Yary _ _ _ Step(dec_clock st)(n2w v)Idx)as Next;rewrite Run in Next.
destruct r as[r|];[destruct r|];try lia;try contradiction.
exists(L+1-(v+1));split;[lia|];exists(v+1);split;[rewrite<-word_add_n2w;exact Next|split;[lia|]].
split;[eapply reached_child;[exact Here|eapply while_next_run;[exact G|exact Nz|lia|exact Run|auto]]|].
split;[exact(YQ _ _ _ _ Run Map)|split;[exact(Keep(dec_clock st)u(Tick st Up)Run)|reflexivity]].
Qed.
End Qdo6.

Module Qdo7.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem.
Import Qae Qaw QN QU.
Import panLang.
Import QeS QnF QaZ Qim QbJ Qdo QbK QQ QT Qgh QaD QlM Qh6 Qj9 Qna QiQ QJ Qnj Qh1 QnC QlY Qk9 Qli Qei Qat QbW Qip Qay QeJ.
Import Ast.
Import Qa7q QnD Qm3 Qa83.
Import lemmas.
Import alist.
Import extra.
Import option.
Import panSem panProps.

Import Qak QN QT Qaa QdU QLj Qhu QaZ QU QaN Qam Qa7 Qc5 QJ QzE QaD QbL Qa0 QaB Qa7Z Qa7a Qit Qa7Y QZ QQ Qe6 Qag QcD Qe5 Qqg QbK Qbi QcX Qhm QY QcK.
Import Parameters SourceSemantics.

Import Qip Q8K QX9 QdY Qae Qaw QcS Qg7 Qa3 ProtectedGlobal QbK.
Import Qa7c Qa7e Q2N Qa6 QaK QaG Qa7f Qgs Qhq Qwl Q3M QfU Qav QU5 QTv Qay QKJ Qa7g Q8y QrC QbD QmJ Qa7h Qa7i Qa7k Q71 Qa7l Q6s Qa3K Qy5 Qbr Qbv QmP Qb0 QkH QFu Qa7m Qbc QdR Ql8 Qfo Qmo Qa2t Qa28 Qo0 QdI QPr Qa86 QaP Qa8C Qa8B Qa88 Qa89 Qa8A Q6M Qa8E Qa8D Qa8F Qa8G Qa8H Qa7q.
Import alignment.

Import Qa8J Qa8L Qa8K Qfo Qa8M Qa8Y Qa84 QnD Qa88 QoE QfI Qa8Z Qp9 Qn3 Qp4 Qex Qa1 Qpc QfE QaO QbJ Qa8j Qmd Qoj Qa8k Qa8l Qa8m Qa8n Q4Z Qa8o Qa8N QnG Qav Qa8p Qa8H Qa8I Qa8F QU Qa8q Qa0 Qk7 QaS Qa8r.
Import SourceSemantics.
Import Qws Qa8s Qa8u Qh6 Qa8v Qa8w Qa97 Qa98 Qa99 Qa9A Qa9B Qa9C Qa8y Qa8z Qa90 Qa91 Qa92 Qa93 Qa94 Qn3 Qp9 QfI QnD.

Import Qa8x QmB Qpi Qh1 Qfw.

Import Qa84 Qa8a Qa9D Qa95 Qa8c Qa9E Qa9H Qaef Qa8f Qa8b Qa8A Qm3 Qa83 Qa7q Qaw QeS Qdo6.
Open Scope N_scope.
Local Opaque evaluate Yi.
 
Lemma grown {F} p(s t:state 64 F)r:arena_check grows p=true ->mapped s ->evaluate(p,s)=(r,t) ->Qiw.successful r ->room t<=room s.
Proof. intros C M E Ok;pose proof(flat_grows p s t r C M E Ok)as Le;apply lift_mono in Le;unfold room;lia. Qed.
Lemma tail_grows:arena_check grows buffer_tail=true.
Proof. vm_compute;reflexivity. Qed.
Local Opaque buffer_tail YbEx.
Lemma header_drops {F} (s t:state 64 F)n v:Ya s(strlit "payload")n ->w2n n+9<dimword 64 ->1<=w2n n ->mapped s ->
evaluate(YbGY,s)=(Some(panSem.Return v),t) ->room t+2<=room s.
Proof.
intros P Room One0 M E;destruct(Ya8 _ _ _ _ _ _ _ _ E)
as(vs&pc&ls&rt&val&z&u&A&L&Call&Run& ->).
cbn[extra.OPT_MMAP eval]in A;unfold Yxp in A;rewrite P in A;injection A as<-;rewrite(proj1 M)in L.
assert(D:FLOOKUP Yi(strlit "rlp_list_header_len")=Some([(strlit "payload_len",One)],(Yh guestFn_rlp_list_header_len,One)))by(vm_compute;reflexivity).
destruct(Yd1 _ _ _ _ _ _ _ _ D L)as(w& [= <-] &Arg& ->).
destruct(YbEj(set_locals ls(dec_clock s))z _ val(proj1 M)Arg Call)as(h&H& ->).
assert(Low:room z<=room s).
{ pose proof(growing_env(Ysq(globals s))(strlit "rlp_list_header_len")ltac:(vm_compute;reflexivity)_ _ _ _ L(dec_clock s)z _ M(N.le_refl _)Call)as Le;
unfold fits in Le;apply lift_mono in Le;unfold room;change(globals(dec_clock s))with(globals s)in Le;lia. }
pose proof(YQ _ _ _ _ Call M)as Mz.
lazymatch type of Run with evaluate(_,?st)=_=>set(entry:=st)in*end.
assert(Args:Ya entry(strlit "hl")(n2w h) /\Ya entry(strlit "payload")n).
{ unfold entry,Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;auto. }
destruct Args as[Hl Pay].
unfold YbEy in Run;pose proof(alloc_takes(strlit "buf")One YbEx buffer_tail entry u v(n2w h+n)%w tail_grows Mz(YbGX entry _ _ Hl Pay)Run)as Drop.
change(room entry)with(room z)in Drop;change(room(YcQ s u(strlit "hl")))with(room u).
assert(W:w2n(n2w h+n)%w=h+w2n n).
{ unfold word_add;rewrite w2n_n2w,w2n_n2w;change(dimword 64)with 18446744073709551616 in*;rewrite(N.mod_small h)by lia;apply N.mod_small;lia. }
rewrite W in Drop;lia.
Qed.
Lemma width_pos n f:1<=YoG n f.
Proof. unfold YoG;destruct(YbH6 n f)eqn:B;[lia|]. pose proof(YbH5 n);lia. Qed.
Lemma leaf_drops {F} (s t:state 64 F)fr node hp payload compact clen cf value vlen vf ret:
mapped s ->FLOOKUP(globals s)(strlit "heap_ptr")=Some(ValWord hp) ->w2n hp<=w2n Yz ->
Ya s(strlit "node")node ->Ya s(strlit "fr")fr ->memory s node=panSem.Word(n2w 1) ->
memory s(fr+n2w 40)%w=panSem.Word payload ->memory s(fr+n2w 24)%w=panSem.Word compact ->
memory s(fr+n2w 32)%w=panSem.Word clen ->
YpK s compact clen cf ->YpK s value vlen vf ->
eval s(Ykg 48)=Some(ValWord value) ->eval s(Ykg 56)=Some(ValWord vlen) ->
(forall a,YbHY node compact value clen vlen a ->w2n a+8<=w2n hp) ->w2n node+24<=w2n hp ->
w2n clen+9<dimword 64 ->w2n vlen+9<dimword 64 ->w2n payload+9<dimword 64 ->
w2n payload=YoG clen cf+YoG vlen vf ->
evaluate(Yh guestFn__node_rlp_finish,s)=(Some(panSem.Return ret),t) ->
room t+2<=room s.
Proof.
intros Map Hp Fit Node Fr Tag Payload Compact Length CF VF Ptr Size Sep Before CS VS PS Sum Run.
destruct(returned_decl _ _ _ _ _ _ _ Run)as(k&u&Read&A& ->).
assert(Ek:k=ValWord(n2w 1))by(apply(YFa s _ node 0 _ _ Node);[rewrite(proj1 WORD_ADD_0);exact Tag|exact Read]);subst k.
destruct(returned_decl _ _ _ _ _ _ _ A)as(pay&v&Rp&B& ->).
destruct(returned_decl _ _ _ _ _ _ _ B)as(buf&w&Rc&D& ->).
destruct(returned_decl _ _ _ _ _ _ _ D)as(len&last&Rl&E& ->).
assert(Vp:pay=ValWord payload).
{ lazymatch type of Rp with eval ?st _=_=>eapply(YFa st(strlit "fr")fr 40 payload pay);[|exact Payload|exact Rp]end.
unfold Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;exact Fr. }
subst pay.
assert(Vb:buf=ValWord compact).
{ lazymatch type of Rc with eval ?st _=_=>eapply(YFa st(strlit "fr")fr 24 compact buf);[|exact Compact|exact Rc]end.
unfold Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;exact Fr. }
subst buf.
assert(Vl:len=ValWord clen).
{ lazymatch type of Rl with eval ?st _=_=>eapply(YFa st(strlit "fr")fr 32 clen len);[|exact Length|exact Rl]end.
unfold Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;exact Fr. }
subst len;lazymatch type of E with evaluate(_,?st)=_=>set(entry:=st)in E end.
change(evaluate(Seq(YCg 2 YUy)(Seq(YCg 3 YUc)YbGY),entry)=(Some(panSem.Return ret),last))in E.
destruct(Ydq _ _ _ _ _(fun a b v R=>YuI(YCg 2 YUy)eq_refl a b(Some(panSem.Return v))R)E)as(mid&Ext&Later).
assert(Keys:Ya entry(strlit "node")node/\Ya entry(strlit "k")(n2w 1) /\Ya entry(strlit "payload")payload/\
Ya entry(strlit "cbuf")compact/\Ya entry(strlit "clen")clen).
{ unfold entry,Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;auto 8. }
destruct Keys as(Ne&K&Pa&Co&Cl).
pose proof(YbHu _ _ _ _(or_introl eq_refl)K Ext)as ->.
destruct(Ydq _ _ _ _ _(fun a b v R=>YuI(YCg 3 YUc)eq_refl a b(Some(panSem.Return v))R)Later)as(mid&Branch&Header).
pose proof(YbHu _ _ _ _(or_intror eq_refl)K Branch)as ->.
refine(header_drops entry last payload ret Pa PS _ Map Header).
rewrite Sum;pose proof(width_pos clen cf);pose proof(width_pos vlen vf);lia.
Qed.
Lemma extension_drops {F} (s t:state 64 F)frame fr node hp fp sp st pad compact clen cf child tag len ret:
mapped s ->YaL s hp fp sp ->YbI hp fp sp ->holds frame(memory s) ->
FLOOKUP(globals s)(strlit "keccak_st")=Some(ValWord st) ->FLOOKUP(globals s)(strlit "keccak_pad")=Some(ValWord pad) ->
Ya s(strlit "node")node ->Ya s(strlit "fr")fr ->memory s node=panSem.Word(n2w 2) ->memory s(fr+n2w 40)%w=panSem.Word(n2w(YoG clen cf)) ->
memory s(fr+n2w 24)%w=panSem.Word compact ->memory s(fr+n2w 32)%w=panSem.Word clen ->
YpK s compact clen cf ->((n2w 0<+clen)%w=true ->w2n(byte_align compact)+8<=w2n hp) ->
eval s(Ykg 48)=Some(ValWord child) ->
(forall m,holds frame m ->m(node+n2w 48)%w=memory s(node+n2w 48)%w/\m child=panSem.Word tag/\m(child+n2w 16)%w=panSem.Word len) ->
Y7K frame hp ->aligned 3 st ->aligned 3 pad ->w2n st+200<=dimword 64 ->w2n pad+136<=dimword 64 ->
Yij(cells frame)(Yny(w2n st)200) ->Yij(cells frame)(Yny(w2n pad)136) ->
(YWm child tag len ->ordinaryDomain(child+n2w 16)%w/\w2n len+136<dimword 64/\~cells frame(child+n2w 24)%w) ->
let count:=YoG clen cf+w2n(Y3F child tag len)in count+9<dimword 64 ->w2n clen+9<dimword 64 ->
~cells frame(node+n2w 8)%w ->~cells frame(node+n2w 16)%w ->evaluate(Yh guestFn__node_rlp_finish,s)=(Some(panSem.Return ret),t) ->
room t+2<=room s.
Proof.
intros M P Ord Own StG Pg Node Fr Tag Initial Compact Length First Low Ptr Sources Out As Ap Rs Rpad St Pad Digest count Small CS C8 C16 Run.
destruct(returned_decl _ _ _ _ _ _ _ Run)as(k&u&Read&A& ->).
assert(Ek:k=ValWord(n2w 2))by(apply(YFa s _ node 0 _ _ Node);[rewrite(proj1 WORD_ADD_0);exact Tag|exact Read]);subst k.
destruct(returned_decl _ _ _ _ _ _ _ A)as(pay&v&Rp&B& ->).
destruct(returned_decl _ _ _ _ _ _ _ B)as(buf&w&Rc&D& ->).
destruct(returned_decl _ _ _ _ _ _ _ D)as(clvalue&last&Rl&E& ->).
assert(Vp:pay=ValWord(n2w(YoG clen cf))).
{ lazymatch type of Rp with eval ?st _=_=>eapply(YFa st(strlit "fr")fr 40(n2w(YoG clen cf))pay);[|exact Initial|exact Rp]end.
unfold Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;exact Fr. }
subst pay.
assert(Vb:buf=ValWord compact).
{ lazymatch type of Rc with eval ?st _=_=>eapply(YFa st(strlit "fr")fr 24 compact buf);[|exact Compact|exact Rc]end.
unfold Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;exact Fr. }
subst buf.
assert(Vl:clvalue=ValWord clen).
{ lazymatch type of Rl with eval ?st _=_=>eapply(YFa st(strlit "fr")fr 32 clen clvalue);[|exact Length|exact Rl]end.
unfold Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;exact Fr. }
subst clvalue;lazymatch type of E with evaluate(_,?st)=_=>set(entry:=st)in E end.
change(evaluate(Seq(YCg 2 YUy)(Seq(YCg 3 YUc)YbGY),entry)=(Some(panSem.Return ret),last))in E.
destruct(Ydq _ _ _ _ _(fun a b v R=>YuI(YCg 2 YUy)eq_refl a b(Some(panSem.Return v))R)E)as(mid&Ext&Later).
assert(Keys:Ya entry(strlit "node")node/\Ya entry(strlit "k")(n2w 2) /\Ya entry(strlit "payload")(n2w(YoG clen cf)) /\
Ya entry(strlit "cbuf")compact/\Ya entry(strlit "clen")clen).
{ unfold entry,Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;auto 8. }
destruct Keys as(Ne&K&Pa&Co&Cl).
rewrite evaluate_eqn in Ext;cbn[YCg evaluate_body eval]in Ext;rewrite K in Ext;change(evaluate(YUy,entry)=(None,mid))in Ext.
assert(Fe:eval entry(Ykg 48)=eval s(Ykg 48))by(apply(YXw s entry node 48 Node Ne);reflexivity).
destruct(YbJx entry mid(YoG clen cf)child(proj1 M)Pa(eq_trans Fe Ptr)Ext)as(Measured&Data).
destruct(Sources _ Own)as(_&Tg&Le0).
assert(W:Y5V entry child=Y3F child tag len)by(unfold Y5V,YbJ6,child_length;change(memory entry)with(memory s);rewrite Tg,Le0;reflexivity).
rewrite W in Measured.
pose proof(f_equal fst Data)as Mem;pose proof(f_equal snd Data)as G;change(memory mid=memory s)in Mem;change(globals mid=globals s)in G.
pose proof(evaluate_invariants _ _ _ _ Ext)as(D0&_&BE&_).
assert(Keep:forall key w,Ya entry key w ->framed key YUy=true ->Ya mid key w).
{ intros key word Prev Check;unfold Ya;rewrite(Ybk key YUy Check _ _ _ Ext Logic.I);exact Prev. }
assert(Km:Ya mid(strlit "k")(n2w 2))by(exact(Keep _ _ K eq_refl)).
assert(Nm:Ya mid(strlit "node")node)by(exact(Keep _ _ Ne eq_refl)).
destruct(Ydq _ _ _ _ _(fun a b v R=>YuI(YCg 3 YUc)eq_refl a b(Some(panSem.Return v))R)Later)as(after&Skip&Header).
rewrite evaluate_eqn in Skip;cbn[YCg evaluate_body eval]in Skip;rewrite Km in Skip;change(evaluate(panLang.Skip,mid)=(None,after))in Skip;rewrite evaluate_eqn in Skip;injection Skip as<-.
assert(C:w2n(n2w count:word64)=count)by(rewrite w2n_n2w,N.mod_small;[reflexivity|lia]).
pose proof(header_drops mid last(n2w count)ret Measured ltac:(rewrite C;exact Small)ltac:(rewrite C;unfold count;pose proof(width_pos clen cf);lia) (YQ _ _ _ _ Ext M)Header)as Drop.
unfold room in*;rewrite G in Drop;exact Drop.
Qed.
Lemma branch_drops {F} (s t:state 64 F)frame fr node hp fp sp st pad child tag len value vlen vf ret:
let width:=YbJJ child tag len in let sz:=YbJL width 0 16 in
mapped s ->YaL s hp fp sp ->YbI hp fp sp ->
FLOOKUP(globals s)(strlit "keccak_st")=Some(ValWord st) ->FLOOKUP(globals s)(strlit "keccak_pad")=Some(ValWord pad) ->
Ya s(strlit "node")node ->Ya s(strlit "fr")fr ->memory s node=panSem.Word(n2w 3) ->
memory s(fr+n2w 40)%w=panSem.Word(n2w 0) ->
sz+YoG vlen vf+9<dimword 64 ->
eval s(Ykg 160)=Some(ValWord value) ->eval s(Ykg 168)=Some(ValWord vlen) ->YpK s value vlen vf ->
(forall m,holds frame m ->forall a,YbJW node value vlen a ->m a=memory s a) ->
Y7K frame hp ->holds frame(memory s) ->w2n vlen+9<dimword 64 ->
~cells frame(node+n2w 8)%w ->~cells frame(node+n2w 16)%w ->
(forall i,i<16 ->ordinaryDomain(slot_address node i)) ->
YbJN frame node child tag len ->
aligned 3 st ->aligned 3 pad ->w2n st+200<=dimword 64 ->w2n pad+136<=dimword 64 ->
Yij(cells frame)(Yny(w2n st)200) ->Yij(cells frame)(Yny(w2n pad)136) ->
(forall i,i<16 ->YWm(child i)(tag i)(len i) ->
ordinaryDomain(child i+n2w 16)%w/\w2n(len i)+136<dimword 64/\~cells frame(child i+n2w 24)%w) ->
evaluate(Yh guestFn__node_rlp_finish,s)=(Some(panSem.Return ret),t) ->
room t+2<=room s.
Proof.
intros width sz M Ptrs Ord StG Pg Node Fr Tag Initial Small V L First Sources Outside Own Len C8 C16 Table Reads As Ap Rs Rp St Pad Hash Run;set(count:=sz+YoG vlen vf).
destruct(returned_decl _ _ _ _ _ _ _ Run)as(k&u&Read&A& ->).
assert(Ek:k=ValWord(n2w 3))by(apply(YFa s _ node 0 _ _ Node);[rewrite(proj1 WORD_ADD_0);exact Tag|exact Read]);subst k.
destruct(returned_decl _ _ _ _ _ _ _ A)as(pay&v&Rp0&B& ->).
assert(Vp:pay=ValWord(n2w 0)).
{ lazymatch type of Rp0 with eval ?st _=_=>eapply(YFa st(strlit "fr")fr 40(n2w 0)pay);[|exact Initial|exact Rp0]end.
unfold Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;exact Fr. }
subst pay;destruct(returned_decl _ _ _ _ _ _ _ B)as(cbuf&w&Rc&D0& ->).
destruct(returned_decl _ _ _ _ _ _ _ D0)as(clen&last&Rl&E& ->).
lazymatch type of E with evaluate(_,?st)=_=>set(entry:=st)in E end.
change(evaluate(Seq(YCg 2 YUy)(Seq(YCg 3 YUc)YbGY),entry)=(Some(panSem.Return ret),last))in E.
destruct(Ydq _ _ _ _ _(fun a b v R=>YuI(YCg 2 YUy)eq_refl a b(Some(panSem.Return v))R)E)as(mid&Ext&Later).
assert(Keys:Ya entry(strlit "node")node/\Ya entry(strlit "k")(n2w 3) /\Ya entry Yxp(n2w 0)).
{ unfold entry,Ya,Yxp;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;auto. }
destruct Keys as(Ne&Ke&Pe).
rewrite evaluate_eqn in Ext;cbn[YCg evaluate_body eval]in Ext;rewrite Ke in Ext;change(evaluate(panLang.Skip,entry)=(None,mid))in Ext;rewrite evaluate_eqn in Ext;injection Ext as<-.
destruct(Ydq _ _ _ _ _(fun a b v R=>YuI(YCg 3 YUc)eq_refl a b(Some(panSem.Return v))R)Later)as(mid&Scan&Header).
rewrite evaluate_eqn in Scan;cbn[YCg evaluate_body eval]in Scan;rewrite Ke in Scan;change(evaluate(YUc,entry)=(None,mid))in Scan.
assert(Fe:forall i,eval entry(Ykg i)=eval s(Ykg i))by(intro;apply(YXw s entry node i Node Ne);reflexivity).
pose proof(YbJm entry mid frame node child tag len value vlen vf 0 Reads Table M Own Ne Pe(eq_trans(Fe 160)V)(eq_trans(Fe 168)L)First Scan)as Measured.
pose proof(YbJn entry mid(proj1 M)Scan)as Data.
pose proof(f_equal fst Data)as Mem;pose proof(f_equal snd Data)as G;change(memory mid=memory s)in Mem;change(globals mid=globals s)in G.
pose proof(evaluate_invariants _ _ _ _ Scan)as(D&_&BE&_).
assert(Nm:Ya mid(strlit "node")node)by(unfold Ya;rewrite(Ybk(strlit "node")YUc eq_refl entry mid None Scan Logic.I);exact Ne).
assert(Km:Ya mid(strlit "k")(n2w 3))by(unfold Ya;rewrite(Ybk(strlit "k")YUc eq_refl entry mid None Scan Logic.I);exact Ke).
assert(Fm:forall i,eval mid(Ykg i)=eval s(Ykg i))by(intro;apply(YXw s mid node _ Node Nm D);rewrite Mem;reflexivity).
assert(Fir:YpK mid value vlen vf)by(apply(Y45 s mid _ _ _ D BE);[rewrite Mem;reflexivity|exact First]).
assert(C:w2n(n2w count:word64)=count)by(rewrite w2n_n2w,N.mod_small;[reflexivity|unfold count;lia]).
pose proof(header_drops mid last(n2w count)ret Measured ltac:(rewrite C;exact Small)ltac:(rewrite C;unfold count,sz;pose proof(width_pos vlen vf);lia) (YQ _ _ _ _ Scan M)Header)as Drop.
unfold room in*;rewrite G in Drop;exact Drop.
Qed.
Lemma leaf_call_drops {F} (s t:state 64 F)sp fr rest node:mapped s ->
YmR s sp(fr::rest) ->Ya s(strlit "nd")node ->YbHz s fr node ->
evaluate(YEJ,s)=(None,t) ->room t+2<=room s.
Proof.
intros Map(_&Low&Top&Links)Nd(hp&payload&compact&clen&cf&value&vlen&vf&Hp&Fit&Tag&Pay&Comp&Cl&
CF&VF&Ptr&Len&Pm&Lm&Sep&Before&CS&VS&PS&Sum)Call.
destruct(YbC _ _ _ _ _ Call Logic.I)as(vs&pc&ls&rt&ret&z&Args&L&Run&_& ->).
change(extra.OPT_MMAP(eval s)[Var Local(strlit "top");Var Local(strlit "nd")]=Some vs)in Args.
cbn[extra.OPT_MMAP eval]in Args;rewrite Top,Nd in Args;injection Args as<-.
change(lookup_code(code s)(strlit "_node_rlp_finish")[ValWord fr;ValWord node]=Some(pc,(ls,rt)))in L.
unfold lookup_code in L;rewrite(proj1 Map),YbGd in L;destruct(_&&_)%bool in L;[injection L as<- <- <-|discriminate].
lazymatch type of Run with evaluate(_,?st)=_=>set(entry:=st)in Run end.
assert(Keys:Ya entry(strlit "fr")fr/\Ya entry(strlit "node")node)by(split;reflexivity).
assert(Field:forall i w,memory s(node+n2w i)%w=panSem.Word w ->memaddrs s(node+n2w i)%w ->
eval entry(Ykg i)=Some(ValWord w)).
{ intros i w Cell Dom;unfold Ykg;cbn[eval];rewrite(Ybd entry _ _ _(proj2 Keys)).
cbn[ValWord mem_load mem_load_f];change(memaddrs entry)with(memaddrs s);change(memory entry)with(memory s);
destruct(classical_dec _)as[Yes|No];[rewrite Cell;reflexivity|contradiction]. }
change(room z+2<=room entry);exact(leaf_drops entry z fr node hp payload compact clen cf value vlen vf ret Map Hp Fit(proj2 Keys) (proj1 Keys)
Tag Pay Comp Cl CF VF(Field 48 value Ptr Pm) (Field 56 vlen Len Lm)Sep Before CS VS PS Sum Run).
Qed.
Lemma extension_call_drops {F} (s t:state 64 F)sp fr rest node:mapped s ->
YmR s sp(fr::rest) ->Ya s(strlit "nd")node ->YbK1 s fr node ->
evaluate(YEJ,s)=(None,t) ->room t+2<=room s.
Proof.
intros Map(_&Low&Top&Links)Nd(hp&fp&scratch&st&pad&compact&clen&cf&child&tag&len&
P&Ord&StG&Pg&Kind&Pay&Comp&Len&First&Before&Ptr&Pm&Tag&Length&Outside&
As&Ap&Rs&Rp&St&Pad&Digest&Small&Size&C8&C16)Call.
destruct(YbC _ _ _ _ _ Call Logic.I)as(vs&pc&ls&rt&ret&z&Args&L&Run&_& ->).
change(extra.OPT_MMAP(eval s)[Var Local(strlit "top");Var Local(strlit "nd")]=Some vs)in Args.
cbn[extra.OPT_MMAP eval]in Args;rewrite Top,Nd in Args;injection Args as<-.
change(lookup_code(code s)(strlit "_node_rlp_finish")[ValWord fr;ValWord node]=Some(pc,(ls,rt)))in L.
rewrite(proj1 Map)in L;destruct(YbHa _ _ _ _ _ _ _ _ _ _ YbGd L)as[-> [-> ->]].
lazymatch type of Run with evaluate(_,?st)=_=>set(entry:=st)in Run end.
assert(Keys:Ya entry(strlit "fr")fr/\Ya entry(strlit "node")node)by(split;reflexivity).
assert(Field:forall i w,memory s(node+n2w i)%w=panSem.Word w ->memaddrs s(node+n2w i)%w ->
eval entry(Ykg i)=Some(ValWord w)).
{ intros i w Cell Dom;unfold Ykg;cbn[eval];rewrite(Ybd entry _ _ _(proj2 Keys)).
cbn[ValWord mem_load mem_load_f];change(memaddrs entry)with(memaddrs s);change(memory entry)with(memory s);
destruct(classical_dec _)as[Yes|No];[rewrite Cell;reflexivity|contradiction]. }
set(frame:=YbK0(memory s)node child).
assert(Obs:forall m,holds frame m ->m(node+n2w 48)%w=memory s(node+n2w 48)%w/\m child=panSem.Word tag/\m(child+n2w 16)%w=panSem.Word len).
{ intros m H;rewrite<-Tag,<-Length;repeat split;apply H;left;unfold YbJz;cbn;auto. }
change(room z+2<=room entry);exact(extension_drops entry z frame fr node hp fp scratch st pad compact clen cf child tag len ret
Map P Ord ltac:(intros a _;reflexivity)StG Pg(proj2 Keys)(proj1 Keys)Kind Pay Comp Len First Before(Field 48 child Ptr Pm)
Obs Outside As Ap Rs Rp St Pad Digest Small Size C8 C16 Run).
Qed.
Lemma branch_call_drops {F} (s t:state 64 F)sp fr rest node:mapped s ->
YmR s sp(fr::rest) ->Ya s(strlit "nd")node ->YbK8 s fr node ->
evaluate(YEJ,s)=(None,t) ->room t+2<=room s.
Proof.
intros Map(_&Low&Top&Links)Nd(hp&fp&scratch&st&pad&child&tag&len&value&vlen&vf&
P&Ord&StG&Pg&Tag&Initial&Small&Ptr&Len&Pm&Lm&First&Below&Size&C8&C16&
Table&Reads&As&Ap&Rs&Rp&St&Pad&Hash)Call.
destruct(YbC _ _ _ _ _ Call Logic.I)as(vs&pc&ls&rt&ret&z&Args&L&Run&_& ->).
change(extra.OPT_MMAP(eval s)[Var Local(strlit "top");Var Local(strlit "nd")]=Some vs)in Args.
cbn[extra.OPT_MMAP eval]in Args;rewrite Top,Nd in Args;injection Args as<-.
change(lookup_code(code s)(strlit "_node_rlp_finish")[ValWord fr;ValWord node]=Some(pc,(ls,rt)))in L.
rewrite(proj1 Map)in L;destruct(YbHa _ _ _ _ _ _ _ _ _ _ YbGd L)as[-> [-> ->]].
lazymatch type of Run with evaluate(_,?st)=_=>set(entry:=st)in Run end.
assert(Keys:Ya entry(strlit "fr")fr/\Ya entry(strlit "node")node)by(split;reflexivity).
assert(Field:forall i w,memory s(node+n2w i)%w=panSem.Word w ->memaddrs s(node+n2w i)%w ->
eval entry(Ykg i)=Some(ValWord w)).
{ intros i w Cell Dom;unfold Ykg;cbn[eval];rewrite(Ybd entry _ _ _(proj2 Keys)).
cbn[ValWord mem_load mem_load_f];change(memaddrs entry)with(memaddrs s);change(memory entry)with(memory s);
destruct(classical_dec _)as[Yes|No];[rewrite Cell;reflexivity|contradiction]. }
set(frame:=YbJa(memory s)node child tag value vlen).
change(room z+2<=room entry);exact(branch_drops entry z frame fr node hp fp scratch st pad child tag len value vlen vf ret
Map P Ord StG Pg(proj2 Keys)(proj1 Keys)Tag Initial Small(Field 160 value Ptr Pm)(Field 168 vlen Len Lm)First
ltac:(intros m H a Source;apply H;right;left;exact Source)
(YbJc _ _ _ _ _ _ _ Below)ltac:(intros a _;reflexivity)Size C8 C16 Table
(YbJb _ _ _ _ _ _ _ Reads)As Ap Rs Rp St Pad Hash Run).
Qed.
Theorem finish_call_drops {F} root(start u t:state 64 F)sp fr rest:YdQA root start ->mapped u ->reached root start Y6t u ->YmR u sp(fr::rest) ->
evaluate(YEJ,u)=(None,t) ->room t+2<=room u.
Proof.
intros Sites Map At P Call;destruct(Sites _ _ _ _ At P _ Call)as(node&Nd& [Leaf|[Ext|Branch]]);
[exact(leaf_call_drops u t sp fr rest node Map P Nd Leaf Call)|exact(extension_call_drops u t sp fr rest node Map P Nd Ext Call)|exact(branch_call_drops u t sp fr rest node Map P Nd Branch Call)].
Qed.
End Qdo7.

Module Qdo8.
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
Import QT QU QaK QaZ QN QbL Qbc Qt6 QqA Qdl Qa0 QZ Qay Qgv Qaw Qhq Qav QcK Qa7Q QiZ QdI QQ Qfw Qa7R QfR QaG Qo9 QiS Q7v Qae QKJ.
Import alist.
Import Qk7 Qa7S Qa7T QZ Qo9 Qaw QaD QGk QJ QU Qdl QaP QbL Qa0 QE2 Qnb Qag QcD QY Qip Qa7V Qa7W Qfu QHv Qaf Qh1 Qk9 Qei QbW QnN QnC Qli Qa6E QQ Qat Qc2 QlY Qhm Qe5 QaK QaE QiQ QaDf QaDe Qlo QaDd QaJE QaJC QhL QGz Qc9 Qc7 QaJG QaJz Qnj Qi0 QcV QbS Qa6S QAQ QbK QkJ Qvl Qj9 QG QaF9 Qa7z Qa6R QaFl QaG4 Qa7q QaJF QaDg QIj Qab QaK0 QaK6 QeM QeO Qoq Qlh QdLb QdLZ QdLd QEA QdLi QdLj QmB QaeX QEM QkL Qqt Qau Qaj Qfm.
Import panSem.
Import Qae Qaw QN QU QeS QnF QaZ Qim QbJ Qdo QbK QQ QT Qgh QaD QlM Qh6 Qj9 Qna QiQ QJ Qnj Qh1 QnC QlY Qk9 Qli Qei Qat QbW Qip Qay QeJ Qa7r Qa7z QG Qa7q Qa80 Qaf Qa81 QaN Qrl.

Import Qaed Qaec Qaea QmB Qa8f Qo1 Qav Qab QnG QdU Qhu Qm3 QaP.
Import panProps.
Import QbL Qk7 QoE Qnb QaK QfR Qdl QnD Qak QaG Qap Qbc QpE Qp9 QfI Qa0 Qa1 Qj9 QdY QcX Ql8 Qag Qjm Qa6 QZ Qfu Qo5 QoZ Qn3.
Import Parameters.
Import Qoj QpY QpX QqI Qp0 Qp6 Qpr Qp2 QjG Qqq.
Import Qpg ProtectedGlobal QmB Qfw Qa3.
Import Qpi Qjr Qav QFB Qdo5 QdLi Qa8f Qa8b Qp5 Qa8e Qaee Qaec QnG Qa85 Qna QGz Qaef Qo1 QaJH QpD Qdo6 Qdo7.
Open Scope N_scope.
Local Opaque evaluate Yi source_work.
 
Definition nd_e:exp 64:=match Ykp with Dec _ _ e _=>e|_=>panLang.Const(n2w 0)end.
Definition kind_e:exp 64:=match Ykp with Dec _ _ _(Dec _ _ e _)=>e|_=>panLang.Const(n2w 0)end.
Lemma walk_shape:Ykp=Dec(strlit "nd")One nd_e(Dec(strlit "k")One kind_e(Dec(strlit "child")One(panLang.Const(n2w 0))(Dec(strlit "found")One(panLang.Const(n2w 0))(Seq YwP Y6t)))).
Proof. vm_compute;reflexivity. Qed.
Definition scan_price:N:=Eval vm_compute in match cell_body walk_table YwP with Some n=>n|None=>0 end.
Definition push_price:N:=Eval vm_compute in match cell_body walk_table YY0 with Some n=>n|None=>0 end.
Lemma arms_checked:cell_body walk_table YwP=Some scan_price/\cell_body walk_table YY0=Some push_price/\
arena_check grows YwP=true/\arena_check grows YY0=true/\arena_check grows Yc9x=true.
Proof. vm_compute;repeat split;reflexivity. Qed.
Definition push_row:N:=(1+operand_steps nd_e)+((1+operand_steps kind_e)+((1+operand_steps(panLang.Const(n2w 0):exp 64))+((1+operand_steps(panLang.Const(n2w 0):exp 64))+(1+(scan_price+(YI Y6t+push_price)))))).
Eval vm_compute in(scan_price,push_price,push_row).
Lemma walk_grows:arena_check grows Ykp=true.
Proof. vm_compute;reflexivity. Qed.
Local Opaque walk_table scan_price push_price Ykp YwP nd_e kind_e.
Lemma dec_at {F} k sh e q(s:state 64 F)n:(forall v,eval s e=Some v ->YbL(set_var k v s)q n) ->YbL s(Dec k sh e q) ((1+operand_steps e)+n).
Proof. intros H r t j E Nt W;exact(YqP k sh e q s t r j n(fun v V u o h=>H v V o u h)E Nt W). Qed.
Lemma taken_if {F} e p q(s t:state 64 F)w b:eval s e=Some(ValWord w) ->w<>n2w 0 ->YbL s p b ->YbL s(If e p q)(YI(If e p q)+b).
Proof.
intros G Nz W r u k E Nt K;rewrite Ybb in K;cbn[work_layer]in K;rewrite G in K.
rewrite evaluate_eqn in E;cbn[evaluate_body]in E;rewrite G in E;rewrite<-?Ybb in K;unfold ValWord in E,K;cbv beta iota in E,K.
destruct(bool_decide(w=n2w 0))eqn:Z;[exfalso;exact(Nz(proj1(bool_decide_spec _)Z))|];cbn[negb]in E,K.
destruct(YaN YI p s)as[j J];rewrite J in K;cbv beta iota in K.
unfold YjB in K;cbn[option_map]in K;assert(Eq:k=YI(If e p q)+j)by congruence.
rewrite Eq;pose proof(W r u j E Nt J);lia.
Qed.
Section Step.
Context {F:Type}(root:prog 64)(start:state 64 F).
Hypothesis Protect:YbI5 root start.
Hypothesis Sites:YdQA root start.
Theorem walk_step(s t:state 64 F)sp q rest k:reached root start Ykp s ->mapped s ->Y8 s ->YmR s sp(q::rest) ->
evaluate(Ykp,s)=(None,t) ->source_work YI Ykp s=Some k ->
exists next after,YmR t next after/\((exists new,after=new::q::rest) /\k<=push_row/\room t<=room s \/after=rest/\k<=walk_row/\room t+2<=room s).
Proof.
intros Here M(hp&fp&ptr& (Hp&Fp&Sp) &Ordered)Packed Run Work;pose proof(proj1 M)as C.
pose proof(walk_row_work F s None t k M Run ltac:(discriminate)Work)as Any.
pose proof(grown Ykp s t None walk_grows M Run Logic.I)as Mono.
pose proof Run as Run0;pose proof Here as Here0.
destruct Packed as(G&Low&Top&Links);rewrite G in Sp;injection Sp as<-.
rewrite walk_shape in Run,Here.
destruct(YdU _ _ _ _ _ _ Run)as(nd&a&Read&A& ->).
destruct(Yg0 _ _ _ Read)as(node& ->).
destruct(YdU _ _ _ _ _ _ A)as(kind&b&Tag&B& ->).
destruct(Yg0 _ _ _ Tag)as(kd& ->).
destruct(YdU _ _ _ _ _ _ B)as(child&c& [= <-] &D& ->).
destruct(YdU _ _ _ _ _ _ D)as(found&last& [= <-] &E& ->).
destruct(Ya4 _ _ _ _ E)as(mid&Scan&Choice).
lazymatch type of Scan with evaluate(_,?st)=_=>set(entry:=st)in*end.
assert(K:Ya entry YbJ q/\Ya entry(strlit "child")(n2w 0)).
{ unfold entry,YbJ,Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;auto. }
assert(Initial:YmR entry sp(q::rest))by(exact(conj G(conj Low(conj(proj1 K)Links)))).
pose proof(reached_child _ _ _ _ _ _ Here(dec_run _ _ _ _ _ _ Read eq_refl))as H1.
pose proof(reached_child _ _ _ _ _ _ H1(dec_run _ _ _ _ _ _ Tag eq_refl))as H2.
pose proof(reached_child _ _ _ _ _ _ H2(dec_run(strlit "child")One(panLang.Const(n2w 0))_ _(ValWord(n2w 0))eq_refl eq_refl))as H3.
pose proof(reached_child _ _ _ _ _ _ H3(dec_run(strlit "found")One(panLang.Const(n2w 0))_ _(ValWord(n2w 0))eq_refl eq_refl))as H4.
assert(Site:reached root start Y6t mid)by exact(reached_child _ _ _ _ _ _ H4(seq_right_run _ _ _ _ Scan)).
pose proof(YbI3 entry mid sp q rest C Initial Scan)as Mid.
destruct arms_checked as(Q1&Q2&G1&G2&G3).
assert(Me:mapped entry)by exact M;pose proof(YQ _ _ _ _ Scan Me)as Mm.
pose proof(grown YwP entry mid None G1 Me Scan Logic.I)as Gs;change(room entry)with(room s)in Gs.
change(room(YcQ s _ _))with(room last)in Mono|-*.
destruct(YbI4 entry mid last hp fp sp q rest C(conj Hp(conj Fp G))Ordered Initial(proj2 K)Scan(Protect mid sp q rest Site Mid)Choice)as(next0&after0&Final0&_).
pose proof Choice as Choice0;unfold Y6t in Choice;rewrite evaluate_eqn in Choice;cbn[evaluate_body]in Choice.
destruct(eval mid Yb6a)as[[[w]|?|? ?]|]eqn:Dec0;try discriminate Choice.
destruct(bool_decide(w=n2w 0))eqn:Z;cbn[negb]in Choice.
-  
pose proof(YbHx mid last sp q rest(proj1 Mm)Mid(Protect mid sp q rest Site Mid)Choice)as(Final&Pop).
exists sp,rest;split;[repeat(apply YbI6;[discriminate|]);exact Final|right].
split;[reflexivity|split;[exact Any|]].
rewrite pop_code in Choice;destruct(Ya4 _ _ _ _ Choice)as(fin&Call&Tail).
pose proof(finish_call_drops root start mid fin sp q rest Sites Mm Site Mid Call)as Drop.
pose proof(grown Yc9x fin last None G3(YQ _ _ _ _ Call Mm)Tail Logic.I)as Gt.
lia.
-  
assert(Nz:w<>n2w 0)by(intro e;rewrite(proj2(bool_decide_spec _)e)in Z;discriminate Z).
assert(Moved:exists new next,YmR last next(new::q::rest)).
{ destruct(YbFa entry mid YwP _ _ eq_refl(proj2 K)Scan)as(nod&Child).
assert(Keep:forall key,In key[strlit "heap_ptr";strlit "frame_mem_ptr";strlit "scratch_ptr"] ->FLOOKUP(globals mid)key=FLOOKUP(globals entry)key).
{ intros key Kk;exact(YbG _ _(Ybx _ 4)YwP(scan_preserves_pointer key Kk)entry mid None C Scan). }
destruct Ordered as(_&Fit&Low1&Order&High&_).
destruct Mid as(Su&_&TopM&LinksM).
destruct(YbFn mid last sp fp hp nod(q::rest) (proj1 Mm)Su ltac:(rewrite Keep by(cbn;auto);exact Fp)
ltac:(unfold scratchStart in Low1;lia)TopM LinksM Child ltac:(rewrite Keep by(cbn;auto);exact Hp)Fit Low1 Choice)
as(new&_&_&_&New&_).
exists new,new;exact New. }
destruct Moved as(new&next&Final).
exists next,(new::q::rest);split;[repeat(apply YbI6;[discriminate|]);exact Final|left].
split;[exists new;reflexivity|split;[|exact Mono]].
assert(At:YbL s Ykp push_row);[|exact(At None _ k Run0 ltac:(discriminate)Work)].
clear Run0 Work Any;rewrite walk_shape;unfold push_row.
apply dec_at;intros v V;rewrite V in Read;injection Read as ->.
apply dec_at;intros v V1;rewrite V1 in Tag;injection Tag as ->.
apply dec_at;intros v V2;injection V2 as<-.
apply dec_at;intros v V3;injection V3 as<-.
apply Yzh;[exact(fun r1 t1 k1 E1 N1 W1=>YkXn F _ _ _(YkXt F)Q1 entry r1 t1 k1 Me E1 N1 W1)|].
intros m2 Scan2;change(evaluate(YwP,entry)=(None,m2))in Scan2;rewrite Scan in Scan2;injection Scan2 as<-.
unfold Y6t;apply(taken_if _ _ _ mid last w _ Dec0 Nz).
exact(fun r1 t1 k1 E1 N1 W1=>YkXn F _ _ _(YkXt F)Q2 mid r1 t1 k1 Mm E1 N1 W1).
Qed.
End Step.
End Qdo8.

Module Qdo9.
Import QmB Qaee.


Import QahR Qq3 QGh.

Import Q8X QahL QahM Qagv Qagk QafH QafL.

Import Qaey Q2m QjC QqN QjJ Qis Qof Qod QYa Qnh Q19 Qn0 Q9P QafG Qaez Qaem Qaeu Qaev QBy Qaex Qaei Qaeq Qaer Qaef Qao Qa2 QT QU Qac QQ Qau Qaj Qde Qcn QXw QZL QAR QwL Qcy QeM QJm QeO QsB QcIA QbB Qce QaY QgC Qw6 QlB Qpj Qix QkB Qai QbI QaM QEX Qro Qaa Qbe Qcm Qa4 QbH Qcx QbC QG QN Qap QaF QaL QJ Qaf.
Import SourceAllocation.
Import Classical.
Import ZArith.
Import option.
Import words alignment.
Import finite_map alist.
Import Base.
Import list.

Import extra.
Import alignment.
Import SourceSemantics.
Import Lia.
Import QOR QjQ Qagv Qxv Qro QAC.

Import QaqM QjS QsH QeA Qb5 Q8X Q9P QAR QhA QbY Qep QWo Qakf Qh9 Qju QqN Qba QyA Qai Qof Qaa QaL.

Import QT QN QaMv QQ Q2m Qod Qn0 Qaj Qau Qde Qcn Qcz Qav Qbe QaM0 QqC Qrh QaKk QFK QF3 QaKa Q19 QaMt QbI QJ QG QjJ QjC Qis QiW QnV QBK QYa QaJS Qnh Q3w.
Import Submission.
Import Ast GasLimit.
Import Challenge SourceSemantics NatE SubmissionModel Observations.
Import ffi.
Import QPW QBK QarF.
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
Import QT QU QaK QaZ QN QbL Qbc Qt6 QqA Qdl Qa0 QZ Qay Qgv Qaw Qhq Qav QcK Qa7Q QiZ QdI QQ Qfw Qa7R QfR QaG Qo9 QiS Q7v Qae QKJ.
Import alist.
Import Qk7 Qa7S Qa7T QZ Qo9 Qaw QaD QGk QJ QU Qdl QaP QbL Qa0 QE2 Qnb Qag QcD QY Qip Qa7V Qa7W Qfu QHv Qaf Qh1 Qk9 Qei QbW QnN QnC Qli Qa6E QQ Qat Qc2 QlY Qhm Qe5 QaK QaE QiQ QaDf QaDe Qlo QaDd QaJE QaJC QhL QGz Qc9 Qc7 QaJG QaJz Qnj Qi0 QcV QbS Qa6S QAQ QbK QkJ Qvl Qj9 QG QaF9 Qa7z Qa6R QaFl QaG4 Qa7q QaJF QaDg QIj Qab QaK0 QaK6 QeM QeO Qoq Qlh QdLb QdLZ QdLd QEA QdLi QdLj QmB QaeX QEM QkL Qqt Qau Qaj Qfm.
Import panSem.
Import Qae Qaw QN QU QeS QnF QaZ Qim QbJ Qdo QbK QQ QT Qgh QaD QlM Qh6 Qj9 Qna QiQ QJ Qnj Qh1 QnC QlY Qk9 Qli Qei Qat QbW Qip Qay QeJ Qa7r Qa7z QG Qa7q Qa80 Qaf Qa81 QaN Qrl.

Import Qaed Qaec Qaea QmB Qa8f Qo1 Qav Qab QnG QdU Qhu Qm3 QaP.
Import panProps.
Import QbL Qk7 QoE Qnb QaK QfR Qdl QnD Qak QaG Qap Qbc QpE Qp9 QfI Qa0 Qa1 Qj9 QdY QcX Ql8 Qag Qjm Qa6 QZ Qfu Qo5 QoZ Qn3.
Import Parameters.
Import Qoj QpY QpX QqI Qp0 Qp6 Qpr Qp2 QjG Qqq.
Import Qpg ProtectedGlobal QmB Qfw Qa3.
Import Qpi Qjr Qav QFB Qdo5 QdLi Qa8f Qa8b Qp5 Qa8e Qaee Qaec QnG Qa85 Qna QGz Qaef Qo1 QaJH QpD Qdo7 Qdo8 Qa6S QcH QfU QcK QvA QAg Qdo6.
Open Scope N_scope.
Local Opaque evaluate Yi source_work.
 
Definition rate:N:=10000000000000.
Local Opaque walk_table Ykp.
Fixpoint straight(p:prog 64) :bool:=
match p with Dec _ _ _ q|DecCall _ _ _ _ q=>straight q
|Seq x y|If _ x y=>straight x&&straight y
|panLang.Call(Some(_,None))_ _|panLang.Skip=>true
|While _ b=>straight b
|_=>ordinary_code p end.
Lemma straight_sound {F} p:straight p=true ->forall(s t:state 64 F)r,
evaluate(p,s)=(r,t) ->YaBc r.
Proof.
induction p;cbn[straight];intros H st t r E;try solve[exact(YaBd _ H _ _ _ E)|discriminate H].
all:rewrite evaluate_eqn in E;cbn[evaluate_body]in E;rewrite ?fix_clock_evaluate in E.
- injection E as<- _;exact I.
- destruct(eval st e);[destruct(bool_decide _)|];try solve[injection E as<- _;exact I].
destruct(evaluate(p,_))as[o u]eqn:R;injection E as<- _;exact(IHp H _ _ _ R).
- apply Bool.andb_true_iff in H as[A B];destruct(evaluate(p1,st))as[[o|]u]eqn:L;[injection E as<- <-;exact(IHp1 A _ _ _ L)|exact(IHp2 B _ _ _ E)].
- apply Bool.andb_true_iff in H as[A B];destruct(eval st e)as[[[w]| | ]|];try solve[injection E as<- _;exact I].
destruct(negb _);[exact(IHp1 A _ _ _ E)|exact(IHp2 B _ _ _ E)].
- remember(clock st)as n eqn:C;revert st C E;induction n as[n IHn]using(well_founded_induction N.lt_wf_0);intros st ->E.
destruct(eval st e)as[[[w]|fs|nm fs]|];try solve[injection E as<- _;exact I].
destruct(negb _);[|injection E as<- _;exact I];destruct(clock st=?0)eqn:Zero;[injection E as<- _;exact I|].
destruct(evaluate(p,dec_clock st))as[out u]eqn:B;pose proof(IHp H _ _ _ B)as Ok;destruct out as[out|].
+destruct out;try contradiction;injection E as<- _;exact I.
+pose proof(evaluate_clock _ _ _ _ B)as Bound;cbn[clock dec_clock set_clock]in Bound;apply N.eqb_neq in Zero.
rewrite evaluate_eqn in E;cbn[evaluate_body]in E;rewrite fix_clock_evaluate in E.
exact(IHn(clock u)ltac:(lia)u eq_refl E).
- destruct o as[[dst[[tag[key h]]|]]|];try discriminate H.
destruct(extra.OPT_MMAP _ _);[|injection E as<- _;exact I];destruct(lookup_code _ _ _)as[[pc[ls rt]]|];[|injection E as<- _;exact I].
destruct(clock st=?0);[injection E as<- _;exact I|];rewrite fix_clock_evaluate in E.
destruct(evaluate(pc,_))as[[res|]u];[destruct res|];try solve[injection E as<- _;exact I].
destruct(negb _);[injection E as<- _;exact I|];destruct dst as[[kind key]|];[destruct(is_valid_value _ _ _ _)|];injection E as<- _;exact I.
- destruct(extra.OPT_MMAP _ _);[|injection E as<- _;exact I];destruct(lookup_code _ _ _)as[[pc[ls rt]]|];[|injection E as<- _;exact I].
destruct(clock st=?0);[injection E as<- _;exact I|];rewrite fix_clock_evaluate in E.
destruct(evaluate(pc,_))as[[res|]u];[destruct res|];try solve[injection E as<- _;exact I].
destruct(_&&_)%bool;[|injection E as<- _;exact I];destruct(evaluate(p,_))as[o z]eqn:B;injection E as<- _;exact(IHp H _ _ _ B).
Qed.
Lemma walk_plain:straight Ykp=true/\straight(While Ykk Ykp)=true.
Proof. Local Transparent Ykp. vm_compute;repeat split;reflexivity. Qed.
Local Opaque Ykp.
 
Lemma YlhG {F} (s u:state 64 F):Y8 s ->Y8 u ->
room u+2<=room s ->room u+8<=room s.
Proof.
intros(p&f&g&(P&_)&_&L&_&_&_&A&_) (q&h&i&(Q&_)&_&U&_&_&_&B&_).
apply aligned_iff in A;apply aligned_iff in B.
change(w2n p mod 8=0)in A;change(w2n q mod 8=0)in B.
change(w2n p<=w2n Yz)in L;change(w2n q<=w2n Yz)in U.
unfold room,lift,Ysq;rewrite P,Q;cbn[ValWord].
rewrite(proj2(N.leb_le _ _)L),(proj2(N.leb_le _ _)U).
rewrite(proj2(N.ltb_ge _ _) (N.le_sub_l(w2n Yz) (w2n p))), (proj2(N.ltb_ge _ _) (N.le_sub_l(w2n Yz) (w2n q))).
pose proof(N.div_mod(w2n p)8 ltac:(discriminate)).
pose proof(N.div_mod(w2n q)8 ltac:(discriminate));lia.
Qed.
Lemma rate_checked:walk_row+push_row+8<=8*rate/\fill_loop_price<=rate*depth/\fill_price<=rate*depth.
Proof. vm_compute;repeat split;discriminate. Qed.
Lemma loop_steps:YI(While Ykk Ykp)=4.
Proof. vm_compute;reflexivity. Qed.
Local Opaque walk_row push_row rate fill_loop_price fill_price depth Ykk.
Section Loop.
Context {F:Type}(root:prog 64)(start:state 64 F).
Hypothesis Protect:YbI5 root start.
Hypothesis Sites:YdQA root start.
Hypothesis Size:YbFk root start.
Definition A:N:=4+push_row.
Lemma guard_off(s:state 64 F)sp frames:YmR s sp frames ->eval s Ykk=Some(ValWord(n2w 0)) ->frames=[].
Proof.
Local Transparent Ykk.
intros(_&_&Top&Links)G;destruct frames as[|q rest];[reflexivity|exfalso].
destruct Links as(_&NZ&_).
change(FLOOKUP(locals s)(strlit "top")=Some(ValWord q))in Top;cbn[Ykk Yx8 eval]in G;rewrite Top in G.
cbn -[bool_decide w2n n2w]in G;injection G as G.
unfold asm.word_cmp in G;cbn -[bool_decide w2n n2w]in G;rewrite ?(proj2(bool_decide_spec _)NZ)in G;repeat match type of G with context[bool_decide ?b]=>destruct(bool_decide b)eqn:?;cbn in G end;try discriminate G;
repeat match goal with H:bool_decide _=true|-_=>apply bool_decide_spec in H end;try contradiction.
Qed.
Lemma guard_empty(s:state 64 F)sp v:YmR s sp[] ->eval s Ykk=Some(ValWord v) ->v=n2w 0.
Proof.
intros(_&_&Top&_)G;change(FLOOKUP(locals s)(strlit "top")=Some(ValWord(n2w 0)))in Top;cbn[Ykk Yx8 eval]in G;rewrite Top in G.
change(Some(ValWord(n2w 0))=Some(ValWord v))in G;injection G as<-;reflexivity.
Qed.
Local Opaque Ykk.
Lemma walk_total:forall c(s t:state 64 F)sp frames k,clock s=c ->reached root start(While Ykk Ykp)s ->mapped s ->Y8 s ->YmR s sp frames ->
evaluate(While Ykk Ykp,s)=(None,t) ->source_work YI(While Ykk Ykp)s=Some k ->
k+rate*room t+A*N.of_nat(List.length frames)<=4+rate*room s.
Proof.
pose proof rate_checked as(Rt&_&_).
induction c as[c IH]using(well_founded_induction N.lt_wf_0).
intros s t sp frames k Ck Here M Ar Packed E W.
rewrite Ybb in W;cbn[work_layer]in W;unfold Yao in W;rewrite loop_steps in W.
rewrite evaluate_eqn in E;cbn[evaluate_body]in E;rewrite fix_clock_evaluate in E.
destruct(eval s Ykk)as[[[v]|fs|nm fs]|]eqn:G;try discriminate E.
destruct(bool_decide(v=n2w 0))eqn:Z;cbn[negb andb]in E,W.
{ apply bool_decide_spec in Z;subst v;rewrite(guard_off s sp frames Packed G);injection W as<-;injection E as<-;cbn;lia. }
destruct(clock s=?0)eqn:K;[discriminate E|apply N.eqb_neq in K].
cbn[negb andb]in W;destruct(evaluate(Ykp,dec_clock s))as[res u]eqn:B.
assert(Nz:v<>n2w 0)by(intro e;apply(proj2(bool_decide_spec _))in e;congruence).
destruct(YaN YI Ykp(dec_clock s))as[j J].
rewrite<-?Ybb,J in W.
destruct frames as[|q rest].
{ exfalso;exact(Nz(guard_empty s sp v Packed G)). }
pose proof(proj1 walk_plain)as P3.
destruct res as[res|].
{ exfalso;pose proof(straight_sound Ykp P3 _ _ _ B)as Bad;destruct res;try discriminate E;exact Bad. }
pose proof(reached_child _ _ _ _ _ _ Here(while_body_run _ _ _ _ G Nz K))as Inside.
destruct(walk_step root start Protect Sites(dec_clock s)u sp q rest j Inside M Ar Packed B J)as(next&after&New&Move).
cbn[Yli]in W;destruct(YaN YI(While Ykk Ykp)u)as[h H];rewrite H in W.
assert(Next:reached root start(While Ykk Ykp)u)by(eapply reached_child;[exact Here|eapply while_next_run;[exact G|exact Nz|exact K|exact B|auto]]).
assert(Lt:clock u<c). { pose proof(run_clock _ _ _ _ B)as Le;change(clock(dec_clock s))with(clock s-1)in Le;rewrite<-Ck;lia. }
pose proof(IH _ Lt u t next after h eq_refl Next(YQ _ _ _ _ B M) (YbGk(dec_clock s)u None M Ar B Logic.I)New E H)as Rest.
assert(Stride:room u+2<=room s ->room u+8<=room s).
{ apply YlhG;[exact Ar|exact(YbGk(dec_clock s)u None M Ar B Logic.I)]. }
change(room(dec_clock s))with(room s)in Move.
assert(Kq:k=4+(j+h))by(cbn[option_map YjB Yp7 YAz]in W;congruence);rewrite Kq.
unfold A in*;destruct Move as[((new& ->) &J1&R1)|(-> &J1&R1)];cbn[List.length]in*;rewrite ?Nat2N.inj_succ in*;[nia|specialize(Stride R1);nia].
Qed.
Theorem walk_pays(s:state 64 F)q:reached root start(While Ykk Ykp)s ->mapped s ->Y8 s ->YmR s q[q] ->
pays rate s(While Ykk Ykp)4.
Proof.
intros Here M Ar Packed r t k E Nt W;pose proof rate_checked as(_&Lp&_).
pose proof(sharp_walk_work root start Size s r t k Here M E Nt W)as Any.
destruct r as[r|];[|unfold left;pose proof(walk_total _ s t q[q]k eq_refl Here M Ar Packed E W);lia].
assert(depth<=room s)by(unfold room;lia).
destruct r;cbn[left];try nia.
all:exfalso;exact(straight_sound _(proj2 walk_plain)_ _ _ E).
Qed.
End Loop.
End Qdo9.

Module QdoA.
Import QmB Qaee.


Import QahR Qq3 QGh.

Import Q8X QahL QahM Qagv Qagk QafH QafL.

Import Qaey Q2m QjC QqN QjJ Qis Qof Qod QYa Qnh Q19 Qn0 Q9P QafG Qaez Qaem Qaeu Qaev QBy Qaex Qaei Qaeq Qaer Qaef Qao Qa2 QT QU Qac QQ Qau Qaj Qde Qcn QXw QZL QAR QwL Qcy QeM QJm QeO QsB QcIA QbB Qce QaY QgC Qw6 QlB Qpj Qix QkB Qai QbI QaM QEX Qro Qaa Qbe Qcm Qa4 QbH Qcx QbC QG QN Qap QaF QaL QJ Qaf.
Import SourceAllocation.
Import Classical.
Import ZArith.
Import option.
Import words alignment.
Import finite_map alist.
Import Base.
Import list.

Import extra.
Import alignment.
Import SourceSemantics.
Import Lia.
Import QOR QjQ Qagv Qxv Qro QAC.

Import QaqM QjS QsH QeA Qb5 Q8X Q9P QAR QhA QbY Qep QWo Qakf Qh9 Qju QqN Qba QyA Qai Qof Qaa QaL.

Import QT QN QaMv QQ Q2m Qod Qn0 Qaj Qau Qde Qcn Qcz Qav Qbe QaM0 QqC Qrh QaKk QFK QF3 QaKa Q19 QaMt QbI QJ QG QjJ QjC Qis QiW QnV QBK QYa QaJS Qnh Q3w.
Import Submission.
Import Ast GasLimit.
Import Challenge SourceSemantics NatE SubmissionModel Observations.
Import ffi.
Import QPW QBK QarF.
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
Import QT QU QaK QaZ QN QbL Qbc Qt6 QqA Qdl Qa0 QZ Qay Qgv Qaw Qhq Qav QcK Qa7Q QiZ QdI QQ Qfw Qa7R QfR QaG Qo9 QiS Q7v Qae QKJ.
Import alist.
Import Qk7 Qa7S Qa7T QZ Qo9 Qaw QaD QGk QJ QU Qdl QaP QbL Qa0 QE2 Qnb Qag QcD QY Qip Qa7V Qa7W Qfu QHv Qaf Qh1 Qk9 Qei QbW QnN QnC Qli Qa6E QQ Qat Qc2 QlY Qhm Qe5 QaK QaE QiQ QaDf QaDe Qlo QaDd QaJE QaJC QhL QGz Qc9 Qc7 QaJG QaJz Qnj Qi0 QcV QbS Qa6S QAQ QbK QkJ Qvl Qj9 QG QaF9 Qa7z Qa6R QaFl QaG4 Qa7q QaJF QaDg QIj Qab QaK0 QaK6 QeM QeO Qoq Qlh QdLb QdLZ QdLd QEA QdLi QdLj QmB QaeX QEM QkL Qqt Qau Qaj Qfm.
Import panSem.
Import Qae Qaw QN QU QeS QnF QaZ Qim QbJ Qdo QbK QQ QT Qgh QaD QlM Qh6 Qj9 Qna QiQ QJ Qnj Qh1 QnC QlY Qk9 Qli Qei Qat QbW Qip Qay QeJ Qa7r Qa7z QG Qa7q Qa80 Qaf Qa81 QaN Qrl.

Import Qaed Qaec Qaea QmB Qa8f Qo1 Qav Qab QnG QdU Qhu Qm3 QaP.
Import panProps.
Import QbL Qk7 QoE Qnb QaK QfR Qdl QnD Qak QaG Qap Qbc QpE Qp9 QfI Qa0 Qa1 Qj9 QdY QcX Ql8 Qag Qjm Qa6 QZ Qfu Qo5 QoZ Qn3.
Import Parameters.
Import Qoj QpY QpX QqI Qp0 Qp6 Qpr Qp2 QjG Qqq.
Import Qpg ProtectedGlobal QmB Qfw Qa3.
Import Qpi Qjr Qav QFB Qdo5 QdLi Qa8f Qa8b Qp5 Qa8e Qaee Qaec QnG Qa85 Qna QGz Qaef Qo1 QaJH QpD Qdo7 Qdo8 Qa6S QcH QfU QcK QvA QAg.

Import QsD Qvx Qdo9 Qdo6.
Open Scope N_scope.
Local Opaque evaluate.
 
Definition walk_facts {F}(start:state 64 F):Prop:=mapped start/\(forall st,reached QG.entry_call start(Yh guestFn__node_rlp_fill)st ->Y8 st) /\
YdQA QG.entry_call start/\YbI5 QG.entry_call start/\YbFk QG.entry_call start.
Theorem covered_walk_facts:covered_starts(fun _ _ s0 k=>walk_facts(set_clock k s0)).
Proof.
refine(YbZ _ _ _(YaA _ _ Yhr YkOC)).
intros input ctxt s0 k(D&Funds&Output&Next&Steps&Writers&Arrays&Withdrawals&Layout).
unfold start_setup in D;cbv zeta.
set(start:=set_clock k s0)in*.
assert(Roots:YdZv start)by(intros lower U P h T At;destruct(Funds lower U P h T At)as(n&Pot&_);exists n;exact Pot).
pose proof(Ye0i input ctxt s0 k D Roots Next)as Records.
destruct(YhtT input ctxt s0 k D Output Layout Records)as(Sites&Zero).
destruct(Ydz5 input ctxt s0 k D Sites Writers)as(Setters&Pools).
assert(P:YdRi(set_clock k s0)).
{ intros node h en q caller args At Path Here Case Cell NZ _ _ _.
exact(Pools node h en q caller args At Path Here Case Cell NZ). }
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YR guestAst _ s0 D)).
pose proof(Yae _ _ _ D)as B;change(base_addr start=n2w 2701131776)in B.
assert(Entries:YdSU start).
{ apply(YdY3 input ctxt s0 k D Sites(Arrays Sites)).
exact(Withdrawals Sites). }
pose proof(YdSX input ctxt s0 k D Sites(YdSf input ctxt s0 k D)Entries P)as Measured.
pose proof(YdRf start M B Sites)as Fill;pose proof(YdQB QG.entry_call start M Measured)as Pres.
split;[exact M|split;[exact Fill|split;[exact Measured|split;[exact Pres|exact(YdQ9 start M Fill Pres)]]]].
Qed.
Local Opaque Yi source_work.
Definition full:=over(trie_tops++trie_layers).
Definition paid_everywhere p n:Prop:=covered_starts(fun _ _ s0 k=>paid rate QG.entry_call(set_clock k s0)p n).
Definition tail_after:prog 64:=match YLs with Seq _ b=>b|_=>panLang.Skip end.
Lemma tail_shape:YLs=Seq(While Ykk Ykp)tail_after.
Proof. vm_compute;reflexivity. Qed.
Definition no_bodies(_:mlstring):option N:=None.
Definition tail_price:N:=Eval vm_compute in match heap_quote rate full no_marks no_bodies tail_after with Some n=>1+(4+n)|None=>0 end.
Definition fill_marks(p:prog 64):option N:=match p with Seq(While _ _)_=>Some tail_price|_=>None end.
Definition fill_paid:N:=Eval vm_compute in match heap_quote rate full fill_marks no_bodies(Yh guestFn__node_rlp_fill)with Some n=>n|None=>0 end.
Definition fill_only(f:mlstring):option N:=if bool_decide(f=strlit "_node_rlp_fill")then Some fill_paid else None.
Definition rlp_paid:N:=Eval vm_compute in match heap_quote rate full no_marks fill_only(Yh guestFn_node_rlp)with Some n=>n|None=>0 end.
Definition rlp_only(f:mlstring):option N:=if bool_decide(f=strlit "node_rlp")then Some rlp_paid else None.
Definition hash_paid:N:=Eval vm_compute in match heap_quote rate full no_marks rlp_only(Yh guestFn_node_hash)with Some n=>n|None=>0 end.
Definition hash_only(f:mlstring):option N:=if bool_decide(f=strlit "node_hash")then Some hash_paid else None.
Definition root_paid:N:=Eval vm_compute in match heap_quote rate full no_marks hash_only(Yh guestFn_mpt_root)with Some n=>n|None=>0 end.
Eval vm_compute in(tail_price,fill_paid,rlp_paid,hash_paid,root_paid).
Lemma quotes_checked:heap_quote rate full no_marks no_bodies tail_after=Some(tail_price-5) /\heap_quote rate full fill_marks no_bodies(Yh guestFn__node_rlp_fill)=Some fill_paid/\
heap_quote rate full no_marks fill_only(Yh guestFn_node_rlp)=Some rlp_paid/\heap_quote rate full no_marks rlp_only(Yh guestFn_node_hash)=Some hash_paid/\
heap_quote rate full no_marks hash_only(Yh guestFn_mpt_root)=Some root_paid/\tail_price=1+(4+(tail_price-5)) /\0<fill_paid/\0<rlp_paid/\0<hash_paid/\0<root_paid.
Proof. vm_compute;repeat split;reflexivity. Qed.
Lemma fill_regions:marked_regions fill_marks(Yh guestFn__node_rlp_fill)=[(YLs,tail_price)].
Proof. vm_compute;reflexivity. Qed.
Lemma no_regions p:marked_regions no_marks p=[].
Proof.
assert(N0:forall p q m,List.In(q,m)(marked_regions no_marks p) ->False).
{ fix rec 1;intros p0 q m In;destruct p0;cbn[marked_regions no_marks]in In;try exact In;try exact(rec _ _ _ In);
try(apply in_app_or in In as[In|In];exact(rec _ _ _ In)).
destruct o as[[dst[[tag[key h]]|]]|];try exact In;exact(rec _ _ _ In). }
destruct(marked_regions no_marks p)as[|[q m]l]eqn:E;[reflexivity|destruct(N0 p q m);rewrite E;left;reflexivity].
Qed.
Lemma bodies_named:FLOOKUP Yi(strlit "node_rlp")=Some([(strlit "node",One)],(Yh guestFn_node_rlp,Comb[One;One])) /\
FLOOKUP Yi(strlit "node_hash")=Some([(strlit "node",One)],(Yh guestFn_node_hash,One)).
Proof. vm_compute;split;reflexivity. Qed.
Local Opaque full rate heap_quote fill_paid rlp_paid hash_paid root_paid tail_price.
Lemma one_body {F} root(start:state 64 F)g args q sh u:FLOOKUP Yi g=Some(args,(q,sh)) ->paid rate root start q u ->
forall f ps p sh n s,FLOOKUP Yi f=Some(ps,(p,sh)) ->(if bool_decide(f=g)then Some u else None)=Some n ->reached root start p s ->mapped s ->pays rate s p n.
Proof.
intros D P f ps p sh' n s Df B R M;destruct(bool_decide(f=g))eqn:E;[|discriminate B];apply bool_decide_spec in E;subst f;injection B as<-.
rewrite D in Df;injection Df as _ ->_;exact(P s R M).
Qed.
Theorem root_heap_paid:paid_everywhere(Yh guestFn_mpt_root)root_paid.
Proof.
refine(YbZ _ _ _(YaA _ _ trie_env_covered covered_walk_facts)).
intros input ctxt s0 k(Env&Map&Arena&Sites&Protect&Size);change(over(trie_tops++trie_layers))with full in Env.
set(start:=set_clock k s0)in*.
destruct quotes_checked as(Q0&Q1&Q2&Q3&Q4&Tp&_);destruct bodies_named as(D1&D2).
assert(None0:forall f ps p sh n s,FLOOKUP Yi f=Some(ps,(p,sh)) ->no_bodies f=Some n ->reached QG.entry_call start p s ->mapped s ->pays rate s p n)by(intros;discriminate).
assert(P0:paid rate QG.entry_call start YLs tail_price).
{ intros s R M;destruct(YdPr start s Map Arena R)as(Ar&q&Packed);rewrite tail_shape in R|- *;rewrite Tp.
apply pays_seq;[exact(walk_pays QG.entry_call start Protect Sites Size s q(reached_child _ _ _ _ _ _ R(seq_left_run _ _ _))M Ar Packed)|].
intros u E;refine(quote_marks rate QG.entry_call start full Env no_marks no_bodies None0 tail_after _ _ Q0 u(reached_child _ _ _ _ _ _ R(seq_right_run _ _ _ _ E))(YQ _ _ _ _ E M)).
intros q0 m I0;rewrite no_regions in I0;destruct I0. }
assert(P1:paid rate QG.entry_call start(Yh guestFn__node_rlp_fill)fill_paid).
{ refine(quote_marks rate QG.entry_call start full Env fill_marks no_bodies None0 _ _ _ Q1).
intros q0 m I0;rewrite fill_regions in I0;destruct I0 as[I0|[]];injection I0 as<- <-;exact P0. }
assert(P2:paid rate QG.entry_call start(Yh guestFn_node_rlp)rlp_paid).
{ refine(quote_marks rate QG.entry_call start full Env no_marks fill_only(one_body _ _ _ _ _ _ _ Yb1a P1)_ _ _ Q2);intros q0 m I0;rewrite no_regions in I0;destruct I0. }
assert(P3:paid rate QG.entry_call start(Yh guestFn_node_hash)hash_paid).
{ refine(quote_marks rate QG.entry_call start full Env no_marks rlp_only(one_body _ _ _ _ _ _ _ D1 P2)_ _ _ Q3);intros q0 m I0;rewrite no_regions in I0;destruct I0. }
refine(quote_marks rate QG.entry_call start full Env no_marks hash_only(one_body _ _ _ _ _ _ _ D2 P3)_ _ _ Q4);intros q0 m I0;rewrite no_regions in I0;destruct I0.
Qed.
End QdoA.

Module QdoB.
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
Import Qa1 QU QT QbS QtP Qc9 Qat QQ QN Qc2 QcV Qmk Qyo QxH QbW Qmg Qk2 QBO Qdl Qnn Qc7 QaE.
Import extra.
Import SourceSemantics.
Import QO9 QMG QNr QBr QOZ Qp1 QeX QpD Qgq QNY QfG QoW QpB QN9.
Import list.
Import Qei QtC Qe5 Qgq QsO QDg QkJ QzQ Qt3 Qqb Qob QOq Qyz QmV QQY Qi6 Qvl Qja QEM QRQ QdY QY QnM QtR Qof Qod Qn0 Qom QGz Qc9 QsD QeS Qdo QaS Qcq QbN Qcs Qax Qft QfO QJ Qaa Qg1 Qat QbK Qav QaP Qiw Qa4 QbJ Qgh Qvx QAQ Qae Qaw Qh6 QvA QyJ Qdo6 Qa6S.












Open Scope N_scope.
Local Opaque evaluate Yi.



















Local Opaque root_lookup.
Local Abbreviation replay:=(Yh guestFn_compute_state_root).
 
Lemma work_more {F}(s:state 64 F)p a b:YbL s p a ->a<=b ->YbL s p b.
Proof. intros W L r t k E Nt K;pose proof(W r t k E Nt K);lia. Qed.
Definition heap_cap_cost r1 r3 r4 w e L c:=YVQ(count_word "sw") (YVQ zero
(1+((scan_cost(below(strlit "i") (var "cap"))YuO r1 L+c*(2952790118+depth))+tail_cost r3 r4 w e L))).
Lemma room_cap {F}(s:state 64 F):room s<=2952790118+depth.
Proof. unfold room,lift;pose proof(Yb6S(globals s))as H;destruct(_<? _);lia. Qed.
Definition paying z(f:mlstring):option N:=if bool_decide(f=strlit "mpt_root")then Some z else None.
Lemma root_body_pays {F} root(start:state 64 F)C z:paid C root start(Yh guestFn_mpt_root)z ->
forall f ps p sh n s,FLOOKUP Yi f=Some(ps,(p,sh)) ->paying z f=Some n ->reached root start p s ->mapped s ->pays C s p n.
Proof.
intros P f ps p sh n s Df B R M;unfold paying in B;destruct(bool_decide(f=strlit "mpt_root"))eqn:E;[|discriminate B];apply bool_decide_spec in E;subst f;injection B as<-.
pose proof Yb1c as D0;revert D0 P;generalize(Yh guestFn_mpt_root);intros q D0 P;rewrite D0 in Df;injection Df as _<- _;exact(P s R M).
Qed.
Definition heap_root_calc L c za callee w:=
bind(heap_quote c callee no_marks(paying za)slot_row) (fun r=>bind(heap_quote c callee no_marks(paying za)YkOX) (fun t=>
bind(heap_quote c callee(mark_at "pass" (pass_cost r L t)) (paying za)YuO) (fun r1=>
bind(region_quote no_marks no_loops callee YGp) (fun r3=>bind(region_quote no_marks no_loops callee account_row) (fun r4=>bind(region_quote no_marks no_loops callee YSU) (fun e=>
region_quote(mark_at "cap" (heap_cap_cost r1 r3 r4 w e L c))no_loops callee replay)))))).
Section Composition.
Context {F:Type}.
Variable root:prog 64.
Variable start:state 64 F.
Variables L C w za:N.
Variable callee:mlstring ->option N.
Hypothesis small:L<2^63.
Hypothesis Counts:Y53 root start L.
Hypothesis Env:YiY root start callee.
Hypothesis Wit:Yb2 root start(Yh guestFn_mpt_from_witness)w.
Hypothesis Rootp:paid C root start(Yh guestFn_mpt_root)za.
Let Paying:=root_body_pays root start C za Rootp.
Local Opaque slot_row YuO YGp account_row YkOX YkOa YSU scan_cost.
Lemma heap_pass_row r:paid C root start slot_row r ->paid C root start YkOW(YkOe r L).
Proof.
intros Row s R M.
destruct phrases as(_&_&_&_&_&_&_&_&_&_&E1&E2&E3).
rewrite E1 in R|-*;unfold YkOe;apply pays_dec;intros z Z Sh.
pose proof(reached_child _ _ _ _ _ _ R(dec_run _ _ _ _ _ _ Z Sh))as R1;cbn[zero eval]in Z;injection Z as<-.
pose proof(proj1(proj2 Counts)_ R1 M)as(tab&pos&Tab&Slot&Fit).
rewrite E2 in R1|-*;apply pays_dec;intros v V Sh2.
pose proof(reached_child _ _ _ _ _ _ R1(dec_run _ _ _ _ _ _ V Sh2))as R2.
pose proof(YOJ _ _ _ _ _ Tab Slot V)as ->.
rewrite E3 in R2|-*;apply pays_seq.
- refine(counted_pays C root start _(strlit "j")(var "icount")slot_row pos r L _ small _ _ _ Row _ _ _ _ Fit).
+exact(f_equal(fun x=>fst(fst(fst(fst(fst(fst(fst(fst x)))))))) (proj1 root_strides)).
+intros st y;exact(Y0l "icount" slot_row pos st y(f_equal(fun x=>snd(fst(fst(fst(fst(fst(fst(fst x)))))))) (proj1 root_strides))).
+intros st H;exact H.
+exact(f_equal(fun x=>fst(fst(fst(fst(fst(fst(fst(fst x)))))))) (proj1 root_strides)).
+exact(reached_child _ _ _ _ _ _ R2(seq_left_run _ _ _)).
+exact M.
+apply YN6;[discriminate|apply YBT].
+exact(YBT _(strlit "icount")pos).
- intros u Run;refine(pays_flat C grows u _ _(fun j=>growing_env j)_(YQ _ _ _ _ Run M)(YkOd u)).
vm_compute;reflexivity.
Qed.
Lemma heap_pass r t:paid C root start slot_row r ->paid C root start YkOX t ->paid C root start YXP(pass_cost r L t).
Proof.
intros Row Rest s R M.
destruct phrases as(_&_&_&_&_&_&_&_&E1&E2&_).
rewrite E1 in R|-*;unfold pass_cost;apply pays_dec;intros z Z Sh.
pose proof(reached_child _ _ _ _ _ _ R(dec_run _ _ _ _ _ _ Z Sh))as R1;cbn[zero eval]in Z;injection Z as<-.
rewrite E2 in R1|-*;apply pays_seq.
- refine(counted_pays C root start _(strlit "pass")(panLang.Const(n2w 2))YkOW(n2w 2)_ 2 _ _ _ _ _(heap_pass_row r Row)_ _ _ eq_refl _).
+exact(f_equal(fun x=>snd(fst(fst(fst(fst(fst(fst x))))))) (proj1 root_strides)).
+vm_compute;reflexivity.
+intros st v _ _;reflexivity.
+intros st _;reflexivity.
+exact(f_equal(fun x=>snd(fst(fst(fst(fst(fst(fst x))))))) (proj1 root_strides)).
+exact(reached_child _ _ _ _ _ _ R1(seq_left_run _ _ _)).
+exact M.
+apply YBT.
+vm_compute;discriminate.
- intros u Run;exact(Rest u(reached_child _ _ _ _ _ _ R1(seq_right_run _ _ _ _ Run))(YQ _ _ _ _ Run M)).
Qed.
Lemma heap_cap_paid r1 r3 r4 e:paid C root start YuO r1 ->Yb2 root start YGp r3 ->
Yb2 root start account_row r4 ->Yb2 root start YSU e ->
Yb2 root start YI7(heap_cap_cost r1 r3 r4 w e L C).
Proof.
intros Row1 Row3 Row4 End s x y k R M;revert x y k;change(YbL s YI7(heap_cap_cost r1 r3 r4 w e L C)).
pose proof(proj1 Counts s R M)as(tab&pos&Tab&Slot&Fit).
destruct phrases as(E1&E2&E3&E4&E5&E6&E7&E8&_).
destruct root_strides as(St&Keep).
rewrite E1 in R|-*;unfold heap_cap_cost;apply(YSP root start);[exact R|];intros v V R1.
pose proof(YOJ _ _ _ _ _ Tab Slot V)as ->.
apply(YSP root start);[exact R1|];intros z Z R2;cbn[zero eval]in Z;injection Z as<-.
set(s2:=set_var(strlit "i")_ _)in*.
assert(Cap:Ya s2(strlit "cap")pos)by(apply YN6;[discriminate|apply YBT]).
rewrite E2 in R2|-*.
apply Yzh.
{ refine(work_more _ _ _ _(pays_work C _ _ _(counted_pays C root start s2(strlit "i")(var "cap")YuO pos r1 L _ small _ _ _ Row1 _ M(YBT _ _ _)Cap Fit))_).
- exact(f_equal(fun x=>snd(fst(fst(fst(fst(fst x))))))St).
- intros st y;exact(Y0l "cap" YuO pos st y(f_equal(fun x=>snd(fst(fst(fst(fst x)))))St)).
- intros st H;exact H.
- exact(f_equal(fun x=>snd(fst(fst(fst(fst(fst x))))))St).
- exact(reached_child _ _ _ _ _ _ R2(seq_left_run _ _ _)).
- apply N.add_le_mono_l,N.mul_le_mono_l;exact(room_cap s2). }
intros s3 Run.
pose proof(reached_child _ _ _ _ _ _ R2(seq_right_run _ _ _ _ Run))as R3;pose proof(YQ _ _ _ _ Run M)as M3.
pose proof(YkON(strlit "cap")_ s2 s3 pos Keep Cap Run)as Cap3.
rewrite E3 in R3|-*;unfold tail_cost;rewrite E3 at 1.
apply YkOO;[| |exact M3].
{ intros body ls rt Enter a b c.
pose proof(reached_child _ _ _ _ _ _ R3(bound_run _ _ _ _ _ _ _ _ _ Enter))as Rb.
destruct Enter as(vs&_&Look&_).
assert(body=Yh guestFn_mpt_from_witness)as ->.
{ unfold lookup_code in Look;rewrite(proj1 M3)in Look.
assert(D:FLOOKUP Yi(strlit "mpt_from_witness")=Some([(strlit "db",One);(strlit "root_hash",One);(strlit "secured",One)],(Yh guestFn_mpt_from_witness,One)))by(vm_compute;reflexivity).
rewrite D in Look;destruct(andb _ _)in Look;[injection Look;congruence|discriminate Look]. }
exact(Wit _ a b c Rb M3). }
intros s4 z4 v4 Eq4 Step4 M4z.
pose proof(reached_child _ _ _ _ _ _ R3 Step4)as R4.
assert(M4:mapped s4)by(rewrite Eq4;exact M4z).
assert(Cap4:Ya s4(strlit "cap")pos)by(rewrite Eq4;apply YN6;[discriminate|exact Cap3]).
clear Eq4 Step4 M4z. rewrite E4 in R4|-*.
apply Yc2D;intros z Z Run4;cbn[zero eval]in Z;injection Z as<-.
pose proof(reached_child _ _ _ _ _ _ R4(seq_right_run _ _ _ _ Run4))as R5.
rewrite E5 in R5|-*.
apply(counted_seq root start _(strlit "i") (var "cap")YGp YkOT pos r3 _ L);
[exact(f_equal(fun x=>snd(fst(fst(fst x))))St)|exact small
|intros st y;exact(Y0l "cap" YGp pos st y(f_equal(fun x=>snd(fst(fst x)))St))
|intros st H;exact H|exact Row3|exact R5|exact M4|apply YBT|apply YN6;[discriminate|exact Cap4]|exact Fit|].
intros s6 _ R6 M6.
pose proof(proj2(proj2 Counts)s6 R6 M6)as(atab&apos&Atab&Aslot&Afit).
rewrite E6 in R6|-*;apply(YSP root start);[exact R6|];intros av AV R7.
pose proof(YOJ _ _ _ _ _ Atab Aslot AV)as ->.
rewrite E7 in R7|-*.
apply Yc2D;intros z Z Run7;cbn[zero eval]in Z;injection Z as<-.
pose proof(reached_child _ _ _ _ _ _ R7(seq_right_run _ _ _ _ Run7))as R8.
rewrite E8 in R8|-*.
apply(counted_seq root start _(strlit "i") (var "acap")account_row YSU apos r4 e L);
[exact(f_equal(fun x=>snd(fst x))St)|exact small
|intros st y;exact(Y0l "acap" account_row apos st y(f_equal snd St))
|intros st H;exact H|exact Row4|exact R8|exact M6|apply YBT|apply YN6;[discriminate|apply YBT]|exact Afit|].
intros s9 _ R9 M9 a b c;exact(End s9 a b c R9 M9).
Qed.

Local Opaque region_quote heap_quote YI7 YXP mark_at pass_cost heap_cap_cost.
Lemma heap_root_marks a b:
marked_regions(mark_at "pass" a)YuO=[(YXP,a)] /\ marked_regions(mark_at "cap" b)replay=[(YI7,b)].
Proof. exact(root_marks a b). Qed.
Lemma heap_root_paid n:heap_root_calc L C za callee w=Some n ->Yb2 root start replay n.
Proof.
intros Q;unfold heap_root_calc in Q.
pose proof(fun p m=>YQZ root start no_marks callee p m Env(unmarked _ p))as Plain.
assert(None1:forall p q m,List.In(q,m)(marked_regions no_marks p) ->False).
{ fix rec 1;intros p q m In;destruct p;cbn[marked_regions no_marks]in In;try exact In;try exact(rec _ _ _ In);
try(apply in_app_or in In as[In|In];exact(rec _ _ _ In)).
destruct o as[[dst[[tag[key h]]|]]|];try exact In;exact(rec _ _ _ In). }
apply bind_some in Q as(r&Q0&Q);apply bind_some in Q as(t&Qt&Q);apply bind_some in Q as(r1&Q1&Q).
apply bind_some in Q as(r3&Q3&Q);apply bind_some in Q as(r4&Q4&Q);apply bind_some in Q as(e&Qe&Q).
assert(Pass:paid C root start YXP(pass_cost r L t)).
{ refine(heap_pass r t _ _);[exact(quote_marks C root start callee Env no_marks(paying za)Paying _ _(fun q m In=>False_ind _(None1 _ _ _ In))Q0)|exact(quote_marks C root start callee Env no_marks(paying za)Paying _ _(fun q m In=>False_ind _(None1 _ _ _ In))Qt)]. }
assert(Row1:paid C root start YuO r1).
{ refine(quote_marks C root start callee Env _(paying za)Paying _ _ _ Q1);intros q m In.
rewrite(proj1(heap_root_marks(pass_cost r L t)0))in In;destruct In as[[= <- <-]|[]];exact Pass. }
pose proof(heap_cap_paid r1 r3 r4 e Row1(Plain _ _ Q3) (Plain _ _ Q4) (Plain _ _ Qe))as Cap.
refine(YQZ root start _ _ replay n Env _ Q);apply YUJ;intros q m In.
rewrite(proj2(heap_root_marks 0(heap_cap_cost r1 r3 r4 w e L C)))in In;destruct In as[[= <- <-]|[]].
intros s x y k R M;exact(Cap s x y k R M).
Qed.
End Composition.
End QdoB.

Module QdoC.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map.
Import list rich_list.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import asm.
Import Ast.
Import panProps.
Import Qa1 QU QT QbS QtP Qc9 Qat QQ QN Qc2 QcV Qmk Qyo QxH QbW Qmg Qk2 QBO Qdl Qnn Qc7 QaE.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import extra.
Import SourceSemantics.
Import QO9 QMG QNr QBr QOZ Qp1 QeX QpD Qgq QNY QfG QoW QpB QN9.
Import list.

Import Qei QtC Qe5 Qgq QsO QDg QkJ QzQ Qt3 Qqb Qob QOq Qyz QmV QQY Qi6 Qvl Qja QEM QRQ QdY QY QnM QtR Qof Qod Qn0 Qom QGz Qc9 QsD QeS Qdo QaS Qcq QbN Qcs Qax Qft QfO QJ Qaa Qg1 Qat QbK Qav QaP Qiw Qa4 QbJ Qgh Qvx QAQ Qae Qaw Qh6 QvA QyJ Qgk.
Local Opaque root_lookup.
Local Abbreviation replay:=(Yh guestFn_compute_state_root).
Import QdUL QNb Qfp QMr QNn QL5 QWD QdUM QMZ QLi QMl QJ0 QFB QB5 QdY2 Qci.

Import QhI QmH QAp QxB QaE.
Import finite_map.
Lemma YlhH {F} f cost P(s:state 64 F)vs body ls sh k r t:
@spec_ok F f(QmH.priced cost P) ->mapped s ->lookup_code Yi f vs=Some(body,(ls,sh)) ->
evaluate(body,set_locals ls(dec_clock s))=(r,t) ->r<>Some TimeOut ->source_work YI body(set_locals ls(dec_clock s))=Some k ->
k<=cost vs/\ match r with Some(panSem.Return v)=>P vs v|_=>True end.
Proof.
intros Tp M L Run Nt K.
unfold lookup_code in L;destruct(FLOOKUP Yi f)as[[ps[b ret]]|]eqn:D;[|discriminate L].
destruct(andb _ _)eqn:Ok;[|discriminate L];injection L as<- <- <-.
apply Bool.andb_true_iff in Ok as[_ Sh];apply bool_decide_spec in Sh.
assert(Shapes:List.map snd ps=List.map(shape_of(a:=64))vs).
{ clear -Sh;revert vs Sh;induction ps as[|p ps IH];intros vs Sh;inversion Sh;subst;[reflexivity|cbn[map];f_equal;[assumption|apply IH;assumption]]. }
specialize(Tp ps b ret D(set_locals(FEMPTY|++ZIP(map fst ps,vs)) (dec_clock s)) {|wm:=memory s;wg:=fun x=>FLOOKUP(globals s)x|} vs(fun n=>n<=cost vs) (fun v _ n=>n<=cost vs/\P vs v)M(conj eq_refl(fun x=>eq_refl))eq_refl Shapes(conj(fun _ H=>H) (fun _ _ _ H A=>conj H A))r t k Run Nt K).
destruct r as[[]|];try solve[split;auto].
destruct Tp as(w&_&T);exact T.
Qed.
End QdoC.

Module QdoD.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map.
Import list rich_list.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import asm.
Import Ast.
Import panProps.
Import QN QQ Qat QJ Qc9.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QhI QmH QAp QxB QaE.
Import finite_map.

Import QdoC QU QT QN.
Import List.
Import extra.
Import ListNotations.
Lemma YlhI {F} (s:state 64 F)args body ls rt v z j:
mapped s ->QJ.entry_call s(strlit "u256_to_be_min")args body ls rt ->
evaluate(body,set_locals ls(dec_clock s))=(Some(panSem.Return v),z) ->
source_work YI body(set_locals ls(dec_clock s))=Some j ->YGY 0 32 v.
Proof.
intros M(vs&_&L&_)E W;rewrite(proj1 M)in L.
exact(proj2(YlhH _ _ _ _ _ _ _ _ _ _ _(YkS6 F)M L E ltac:(discriminate)W)).
Qed.
Lemma YlhJ {F} (s:state 64 F)x y name body ls rt n:
mapped s ->Ya s name n ->w2n n<=32 ->
QJ.entry_call s(strlit "rlp_encode_bytes") [x;y;Var Local name]body ls rt ->
Qc9.YbL(set_locals ls(dec_clock s))body 1440.
Proof.
intros M N B(vs&A&L&_)r t k E Nt W;rewrite(proj1 M)in L.
cbn[extra.OPT_MMAP eval]in A;unfold Ya in N;rewrite N in A.
assert(Shape:exists a b,vs=[a;b;ValWord n]).
{ revert A;generalize(eval s x),(eval s y);intros[a|][b|]Q;try discriminate Q;injection Q as<-;eauto. }
destruct Shape as(a&b& ->).
pose proof(proj1(YlhH _ _ _ _ _ _ _ _ _ _ _(YkRx F)M L E Nt W))as H.
change(k<=YsC(w2n n))in H;unfold YsC in H;lia.
Qed.
End QdoD.

Module QdoE.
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
Import Qa1 QU QT QbS QtP Qc9 Qat QQ QN Qc2 QcV Qmk Qyo QxH QbW Qmg Qk2 QBO Qdl Qnn Qc7 QaE.
Import extra.
Import SourceSemantics.
Import QO9 QMG QNr QBr QOZ Qp1 QeX QpD Qgq QNY QfG QoW QpB QN9.
Import list.
Import Qei QtC Qe5 Qgq QsO QDg QkJ QzQ Qt3 Qqb Qob QOq Qyz QmV QQY Qi6 Qvl Qja QEM QRQ QdY QY QnM QtR Qof Qod Qn0 Qom QGz Qc9 QsD Qdo QaS Qcq QbN Qcs Qax Qft QfO QJ Qaa Qg1 Qat QbK Qav QaP Qiw Qa4 QbJ Qgh Qvx QAQ Qae Qaw Qh6 QvA QyJ QdoC QxB Qdo6 QdUL QdoB Qfp QMr QNn QL5 QWD QdoD QAp QeS.











Open Scope N_scope.
Local Opaque evaluate Yi.

















Local Opaque root_lookup.


Local Opaque root_lookup.
 


Section WithPost.
Context {F:Type}.
Variable C:N.
Lemma pays_post(PostV:panSem.v 64->Prop)key sh f args q(s:state 64 F)a b d:
(forall body ls rt,QJ.entry_call s f args body ls rt ->YbL(set_locals ls(dec_clock s))body a) ->takes s f args d ->
(forall body ls rt v z j,QJ.entry_call s f args body ls rt ->
evaluate(body,set_locals ls(dec_clock s))=(Some(panSem.Return v),z) ->
source_work YI body(set_locals ls(dec_clock s))=Some j ->PostV v) ->
(forall(u z:state 64 F)v,u=set_var key v(set_locals(locals s)z) ->child_run(DecCall key sh f args q)s q u ->mapped z ->PostV v ->pays C u q b) ->
mapped s ->pays C s(DecCall key sh f args q) (YI(DecCall key sh f args q)+(a+(b-C*d))).
Proof.
intros Cost Grow Post Cont M r t k E good W.
rewrite Ybb in W;cbn[work_layer]in W;unfold Yih in W.
rewrite evaluate_eqn in E;cbn[evaluate_body]in E.
destruct(extra.OPT_MMAP _ _)as[vs|]eqn:Args;[|injection W as<-;injection E as<- <-;cbn[left];lia].
destruct(lookup_code _ _ _)as[[body[ls rt]]|]eqn:L;[|injection W as<-;injection E as<- <-;cbn[left];lia].
destruct(clock s=?0)eqn:Z;[injection W as<-;injection E as<- <-;contradiction|]. rewrite ?fix_clock_evaluate in E.
apply N.eqb_neq in Z.
assert(En:QJ.entry_call s f args body ls rt)by(exists vs;auto).
destruct(evaluate(body,set_locals ls(dec_clock s)))as[o z]eqn:B.
assert(Good:o<>Some TimeOut)by(intros ->;injection E as<- _;contradiction).
destruct(YaN YI body(set_locals ls(dec_clock s)))as[j J];rewrite J in W.
pose proof(Cost _ _ _ En _ _ _ B Good J)as Paid.
assert(Mz:mapped z)by exact(YQ _ _ _ _ B M).
destruct o as[res|];[destruct res|];cbn beta iota in W;try solve[injection W as<-;injection E as<- <-;cbn[left];lia].
pose proof(Grow _ _ _ _ _ En B)as Up.
destruct(andb _ _)eqn:Sh;[|injection W as<-;injection E as<- <-;cbn[left];lia].
apply Bool.andb_true_iff in Sh as[S1 S2];apply bool_decide_spec in S1;apply bool_decide_spec in S2.
lazymatch type of W with context[source_work _ q ?entry] =>
destruct(YaN YI q entry)as[h H];rewrite H in W;
destruct(evaluate(q,entry))as[o2 y]eqn:Q;
pose proof(Cont entry z _ eq_refl ltac:(eapply continuation_run;eassumption)Mz(Post _ _ _ _ _ _ En B J)o2 y h Q)as P;change(room entry)with(room z)in P end.
injection E as<- <-;specialize(P good H).
match goal with|-context[left _ ?o ?u]=>assert(Lf:left C o u=left C o y)by(destruct o as[[]|];reflexivity);rewrite Lf end.
injection W as<-;nia.
Qed.

End WithPost.













Open Scope N_scope.
Local Opaque evaluate Yi.



















Local Opaque root_lookup.
Local Abbreviation replay:=(Yh guestFn_compute_state_root).



Definition mslot n(p:prog 64):option N:=match p with DecCall _ _ f _ _=>if decide(f=strlit "u256_to_be_min")then Some n else None|_=>None end.
Definition hot_slot:=fst(List.hd(panLang.Skip,0) (marked_regions(mslot 0)slot_row)).
Definition enc_slot:=YkOQ 1 hot_slot.
Definition make_slot:=YkOQ 1 enc_slot.
Definition copy_slot:=YkOQ 1 make_slot.
Definition min_args:=match hot_slot with DecCall _ _ _ a _=>a|_=>[]end.
Definition enc_target:=match enc_slot with DecCall _ _ _(a::_)_=>a|_=>panLang.Const(n2w 0)end.
Definition enc_source:=match enc_slot with DecCall _ _ _(_::a::_)_=>a|_=>panLang.Const(n2w 0)end.
Lemma slot_shapes:hot_slot=DecCall(strlit "n")One(strlit "u256_to_be_min")min_args enc_slot/\
enc_slot=DecCall(strlit "w")One(strlit "rlp_encode_bytes") [enc_target;enc_source;Var Local(strlit "n")]make_slot/\
make_slot=DecCall(strlit "enc")One(strlit "alloc") [panLang.Const(n2w 40)]copy_slot.
Proof. vm_compute;repeat split;reflexivity. Qed.
Lemma slot_marks n:marked_regions(mslot n)slot_row=[(hot_slot,n)].
Proof. vm_compute;reflexivity. Qed.
Local Opaque hot_slot enc_slot make_slot copy_slot min_args enc_target enc_source.
Definition make_fee C b:=YI make_slot+(84+(b-C*40)).
Definition enc_fee C b:=YI enc_slot+(1440+(make_fee C b-C*0)).
Definition slot_fee C b:=YI hot_slot+(10000+(enc_fee C b-C*0)).
Section Cost.
Context {F:Type}(root:prog 64)(start:state 64 F)(C:N)(callee:mlstring->option N).
Hypothesis Env:YiY root start callee.
Hypothesis Alloc:callee(strlit "alloc")=Some 84.
Hypothesis Min:callee(strlit "u256_to_be_min")=Some 10000.
Lemma slot_paid b:paid C root start copy_slot b ->paid C root start hot_slot(slot_fee C b).
Proof.
intros Copy s R M;destruct slot_shapes as(E1&E2&E3).
unfold slot_fee;rewrite E1 in R|-*.
refine(pays_post C(YGY 0 32) (strlit "n")One(strlit "u256_to_be_min")min_args enc_slot s 10000(enc_fee C b)0 _(grows_takes s(strlit "u256_to_be_min")min_args M eq_refl)_ _ M).
- intros body ls rt En;exact(call_cost root start callee Env _ _ _ _ _ _ _ _ R M Min(bound_run _ _ _ _ _ _ _ _ _ En)En).
- intros body ls rt v z j;exact(YlhI s _ body ls rt v z j M).
- intros u z v Eq Step Mz Post.
assert(Mu:mapped u)by(rewrite Eq;exact Mz).
pose proof(reached_child _ _ _ _ _ _ R Step)as R1.
destruct v;try contradiction;match goal with a:panSem.word_lab 64|-_=>destruct a as[n]end.
unfold enc_fee;rewrite E2 in R1|-*.
refine(pays_bind C(strlit "w")One(strlit "rlp_encode_bytes") [enc_target;enc_source;Var Local(strlit "n")]make_slot u 1440(make_fee C b)0 _(grows_takes u(strlit "rlp_encode_bytes") [enc_target;enc_source;Var Local(strlit "n")]Mu eq_refl)_ Mu).
+intros body ls rt En;exact(YlhJ u enc_target enc_source(strlit "n")_ _ _ n Mu ltac:(rewrite Eq;apply YBT) (proj2 Post)En).
+intros m y v Emy Step2 My.
assert(Mm:mapped m)by(rewrite Emy;exact My).
pose proof(reached_child _ _ _ _ _ _ R1 Step2)as R2.
unfold make_fee;rewrite E3 in R2|-*.
refine(pays_bind C(strlit "enc")One(strlit "alloc") [panLang.Const(n2w 40)]copy_slot m 84 b 40 _(args_take m(strlit "alloc") [panLang.Const(n2w 40)]Mm eq_refl)_ Mm).
*intros body ls rt En;exact(call_cost root start callee Env _ _ _ _ _ _ _ _ R2 Mm Alloc(bound_run _ _ _ _ _ _ _ _ _ En)En).
*intros last t val ->Step3 Mt;exact(Copy _(reached_child _ _ _ _ _ _ R2 Step3)Mt).
Qed.
End Cost.
End QdoE.

Module QdoF.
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
Import Qa1 QU QT QbS QtP Qc9 Qat QQ QN Qc2 QcV Qmk Qyo QxH QbW Qmg Qk2 QBO Qdl Qnn Qc7 QaE.
Import extra.
Import SourceSemantics.
Import QO9 QMG QNr QBr QOZ Qp1 QeX QpD Qgq QNY QfG QoW QpB QN9.
Import list.
Import Qei QtC Qe5 Qgq QsO QDg QkJ QzQ Qt3 Qqb Qob QOq Qyz QmV QQY Qi6 Qvl Qja QEM QRQ QdY QY QnM QtR Qof Qod Qn0 Qom QGz Qc9 QsD QeS Qdo QaS Qcq QbN Qcs Qax Qft QfO QJ Qaa Qg1 Qat QbK Qav QaP Qiw Qa4 QbJ Qgh Qvx QAQ Qae Qaw Qh6 QvA QyJ Qdo6 QdoB Qfp QMr QNn QL5 QWD QdoE.











Open Scope N_scope.
Local Opaque evaluate Yi.



















Local Opaque root_lookup.
Local Abbreviation replay:=(Yh guestFn_compute_state_root).

Lemma mpt_code:Y0I "mpt_from_witness" mpt_in.
Proof. unfold Y0I;rewrite witness_decl;reflexivity. Qed.
Definition at_mpt n(p:prog 64):option N:=match p with DecCall _ _ f _ _=>if decide(f=strlit "mpt_from_witness")then Some n else None|_=>None end.
Definition funding_site:=fst(List.hd(panLang.Skip,0) (marked_regions(at_mpt 0)YuO)).
Definition funding_tail:=YkOQ 1 funding_site.
Definition funding_args:=match funding_site with DecCall _ _ _ a _=>a|_=>[]end.
Lemma funding_shape:funding_site=DecCall(strlit "mpt")One(strlit "mpt_from_witness")funding_args funding_tail.
Proof. vm_compute;reflexivity. Qed.
Lemma funding_marks n:marked_regions(at_mpt n)YuO=[(funding_site,n)] /\ marked_regions(mark_at "pass" n)funding_tail=[(YXP,n)].
Proof. vm_compute;split;reflexivity. Qed.
Local Opaque funding_tail funding_args funding_site.
Definition fee b:=YI funding_site+(from_base+b).
Section Composition.
Context {F:Type}.
Variable root:prog 64.
Variable start:state 64 F.
Variables L C w:N.
Variable callee:mlstring ->option N.
Hypothesis small:L<2^63.
Hypothesis Counts:Y53 root start L.
Hypothesis Env:YiY root start callee.
Hypothesis Wit:Yb2 root start(Yh guestFn_mpt_from_witness)w.
Hypothesis Fund:forall s,reached root start mpt_in s ->mapped s ->pays C s mpt_in from_base.
Lemma funded_site b:paid C root start funding_tail b ->paid C root start funding_site(fee b).
Proof.
intros Tail s R M;unfold fee;rewrite funding_shape in R|-*.
refine(pays_body_bind C _ _ _ _ _ s from_base b _ _ M).
- intros body ls rt En.
pose proof(bound_run(strlit "mpt")One _ _ funding_tail _ _ _ _ En)as Run.
pose proof(YKt _ _ _ _ _ _ _ M En mpt_code)as ->.
exact(Fund _(reached_child _ _ _ _ _ _ R Run)M).
- intros u z v ->Step Mz;exact(Tail _(reached_child _ _ _ _ _ _ R Step)Mz).
Qed.
End Composition.












Open Scope N_scope.
Local Opaque evaluate Yi.



















Local Opaque root_lookup.




Definition low_root_calc L c za callee w:=
bind(heap_quote c callee no_marks(paying za)copy_slot) (fun d=>bind(heap_quote c callee(mslot(slot_fee c d)) (paying za)slot_row) (fun r=>bind(heap_quote c callee no_marks(paying za)YkOX) (fun t=>
bind(heap_quote c callee(mark_at "pass" (pass_cost r L t)) (paying za)funding_tail) (fun b=>
bind(heap_quote c callee(at_mpt(fee b)) (paying za)YuO) (fun r1=>
bind(region_quote no_marks no_loops callee YGp) (fun r3=>bind(region_quote no_marks no_loops callee account_row) (fun r4=>bind(region_quote no_marks no_loops callee YSU) (fun e=>
region_quote(mark_at "cap" (heap_cap_cost r1 r3 r4 w e L c))no_loops callee replay)))))))).
Section Composition.
Context {F:Type}.
Variable root:prog 64.
Variable start:state 64 F.
Variables L C w za:N.
Variable callee:mlstring ->option N.
Hypothesis small:L<2^63.
Hypothesis Counts:Y53 root start L.
Hypothesis Env:YiY root start callee.
Hypothesis Alloc:callee(strlit "alloc")=Some 84.
Hypothesis Min:callee(strlit "u256_to_be_min")=Some 10000.
Hypothesis Wit:Yb2 root start(Yh guestFn_mpt_from_witness)w.
Hypothesis Rootp:paid C root start(Yh guestFn_mpt_root)za.
Let Paying:=root_body_pays root start C za Rootp.
Hypothesis Fund:forall s,reached root start mpt_in s ->mapped s ->pays C s mpt_in from_base.
Lemma funded_root_paid n:low_root_calc L C za callee w=Some n ->Yb2 root start replay n.
Proof.
intros Q;unfold low_root_calc in Q.
pose proof(fun p m=>YQZ root start no_marks callee p m Env(unmarked _ p))as Plain.
assert(None1:forall p q m,List.In(q,m)(marked_regions no_marks p) ->False).
{ fix rec 1;intros p q m In;destruct p;cbn[marked_regions no_marks]in In;try exact In;try exact(rec _ _ _ In);
try(apply in_app_or in In as[In|In];exact(rec _ _ _ In)).
destruct o as[[dst[[tag[key h]]|]]|];try exact In;exact(rec _ _ _ In). }
apply bind_some in Q as(d&Qd&Q);apply bind_some in Q as(r&Q0&Q);apply bind_some in Q as(t&Qt&Q);apply bind_some in Q as(b&Qb&Q);apply bind_some in Q as(r1&Q1&Q).
apply bind_some in Q as(r3&Q3&Q);apply bind_some in Q as(r4&Q4&Q);apply bind_some in Q as(e&Qe&Q).
assert(Copy:paid C root start copy_slot d)by exact(quote_marks C root start callee Env no_marks(paying za)Paying _ _(fun q m In=>False_ind _(None1 _ _ _ In))Qd).
assert(Slot:paid C root start slot_row r).
{ refine(quote_marks C root start callee Env _(paying za)Paying _ _ _ Q0);intros q m In.
rewrite slot_marks in In;destruct In as[[= <- <-]|[]];exact(slot_paid root start C callee Env Alloc Min d Copy). }
assert(Pass:paid C root start YXP(pass_cost r L t)).
{ refine(heap_pass root start L C small Counts r t _ _);[exact Slot|exact(quote_marks C root start callee Env no_marks(paying za)Paying _ _(fun q m In=>False_ind _(None1 _ _ _ In))Qt)]. }
assert(Tail:paid C root start funding_tail b).
{ refine(quote_marks C root start callee Env _(paying za)Paying _ _ _ Qb);intros q m In.
rewrite(proj2(funding_marks(pass_cost r L t)))in In;destruct In as[[= <- <-]|[]];exact Pass. }
assert(Row1:paid C root start YuO r1).
{ refine(quote_marks C root start callee Env _(paying za)Paying _ _ _ Q1);intros q m In.
rewrite(proj1(funding_marks(fee b)))in In;destruct In as[[= <- <-]|[]];exact(funded_site root start C Fund b Tail). }
pose proof(heap_cap_paid root start L C w small Counts Wit r1 r3 r4 e Row1(Plain _ _ Q3) (Plain _ _ Q4) (Plain _ _ Qe))as Cap.
refine(YQZ root start _ _ replay n Env _ Q);apply YUJ;intros q m In.
rewrite(proj2(heap_root_marks 0(heap_cap_cost r1 r3 r4 w e L C)))in In;destruct In as[[= <- <-]|[]].
intros s x y k R M;exact(Cap s x y k R M).
Qed.
End Composition.
End QdoF.

Module QdoG.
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
Import Qa1 QU QT QbS QtP Qc9 Qat QQ QN Qc2 QcV Qmk Qyo QxH QbW Qmg Qk2 QBO Qdl Qnn Qc7 QaE.
Import extra.
Import SourceSemantics.
Import QO9 QMG QNr QBr QOZ Qp1 QeX QpD Qgq QNY QfG QoW QpB QN9.
Import list.
Import Qei QtC Qe5 Qgq QsO QDg QkJ QzQ Qt3 Qqb Qob QOq Qyz QmV QQY Qi6 Qvl Qja QEM QRQ QdY QY QnM QtR Qof Qod Qn0 Qom QGz Qc9 QsD QeS Qdo QaS Qft QJ Qaa Qg1 Qat QbK Qav QaP Qiw Qa4 QbJ Qgh Qvx QAQ Qae Qaw Qh6 QvA QyJ Qah Qgk Qqe Qcq Qcv Qcs QbN Qax QfO.
Import Classical.
Import Qfp Qvx Qae QbJ QXP QWD.
Import List.
Import Qfp QYl Qdo6.
Open Scope N_scope.
Lemma shifted {F} C(s:state 64 F)p b:Yfx C s p b ->pays C s p b.
Proof.
intros P r t k E Nt W;destruct(P r t k E Nt W)as(Le&Heap).
assert(Up:Qgk.room s+depth<=room s)by(unfold Qgk.room,room,lift;lia).
unfold owed in Le.
assert(Any:k<=b+C*room s)by nia.
assert(Low:resumes r=true ->room t=Qgk.room t+depth).
{ intro Ok;destruct(Heap Ok)as(low&H);destruct(YkgM low t H)as(hp& (hq&Hq&Lo&Hi) &R).
pose proof(YDg t hq Hq Hi)as Eq;unfold Qgk.room,room,lift in*;destruct(N.ltb_spec(w2n Yz)(Ysq(globals t)));lia. }
destruct r as[[]|];cbn[left];try lia;cbn[resumes]in*;rewrite(Low eq_refl);nia.
Qed.
End QdoG.

Module QdoH.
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
Import QN QT QU QaD Qaw QQ QaP QaO Qae QaG QZ Qad QvH QJ Qaf Qaa QG QaS QcC Qdj QdM QY Qec QaH QgP Qej Qv6 Qbo QbQ QaQ QLq QaB Qak Qd2 QfV Qub QcF QkH QaW Qcs Qqh QaM Qor QqD Qao QbN Qla Qlm Qax Qbl QjX QmN QcT Qaj Qau QiY Qcv QfQ QfM Qcq Qb0 Qam Qn1 Qab QaK Qcz QfO Qav QaV Qcn Qde Qfl QdLo QaF5 QgT QbW Qbi QaE Qat Qac Qhq Qai QbH Qi0 Qag.
Open Scope N_scope.
Local Definition sourceBase:N:=2701131776.
Local Opaque evaluate Yi guestAst.
Import QsD Qdo6 Qae QeS.
Definition cap_mark(p:prog 64):=match p with Dec f _ _(Dec i _ _ _)=>bool_decide(f=strlit "cap") &&bool_decide(i=strlit "i")|_=>false end.
Theorem cap_arenas {F}(start u:state 64 F)lower:mapped start ->base_addr start=n2w sourceBase ->
YD QG.entry_call start lower ->YC QG.entry_call start lower ->lower<=clock u ->
reached QG.entry_call start YI7 u ->Y8 u.
Proof.
intros M B U P Time Site.
refine(YkR cap_mark start u YI7 lower _ _ eq_refl eq_refl _ _ _ M B U P eq_refl Site Time).
- vm_compute;reflexivity.
- vm_compute;reflexivity.
- vm_compute;reflexivity.
- destruct tag;reflexivity.
- intros tag tail;destruct tag;reflexivity.
Qed.


Lemma cap_space {F}(s:state 64 F):Y8 s ->Qdo6.room s<=251658241+depth.
Proof.
intros(hp&fp&sp& (Ph&_) &Low&High&_).
change(2701131776<=w2n hp)in Low;change(w2n hp<=2952790016)in High.
unfold Qdo6.room,lift,Ysq;rewrite Ph;cbn[ValWord];change(w2n Yz)with 2952790016.
rewrite(proj2(N.leb_le _ _)High). destruct(2952790016<? 2952790016-w2n hp)eqn:Q;[apply N.ltb_lt in Q|];lia.
Qed.
End QdoH.

Module QdoI.
Import Base Classical.
Import words.
Import finite_map.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import QaE Qc7 Qat Qc2 QT QN QQ QbW Qnn.
Open Scope N_scope.

Import Qav Qc9 QbS QBr.
Import Ast.
Import QxH QbK QoW QcV QBB Qa0Y QpD.
Local Opaque Yi.
Import Qa3I QAq Qa3L QCf QJ Qdo6.
Lemma YlhK C available {F} p q(s:state 64 F)a b:
room s<=available ->pays C s p a -> (forall u,evaluate(p,s)=(None,u) ->YbL u q(b+C*room u)) ->
YbL s(Seq p q) (1+((a+C*available)+b)).
Proof.
intros Init left right r t k E good W;pose proof(N.mul_le_mono_l _ _ C Init)as Room;rewrite Ybb in W;cbn[work_layer]in W.
rewrite evaluate_eqn in E;cbn[evaluate_body]in E;rewrite fix_clock_evaluate in E.
destruct(evaluate(p,s))as[[z|]u]eqn:L;rewrite<-?Ybb in W;
destruct(YaN YI p s)as[j J];rewrite J in W.
- injection E as<- <-;pose proof(left _ _ _ L good J);injection W as<-;change(1+j<=1+((a+C*available)+b));lia.
- destruct(YaN YI q u)as[h H];rewrite H in W.
pose proof(left _ _ _ L ltac:(discriminate)J)as Cost;cbn[Qdo6.left]in Cost;pose proof(right _ eq_refl _ _ _ E good H).
injection W as<-;change(1+(j+h)<=1+((a+C*available)+b));lia.
Qed.
End QdoI.

Module QdoJ.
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
Import Qa1 QU QT QbS QtP Qc9 Qat QQ QN Qc2 QcV Qmk Qyo QxH QbW Qmg Qk2 QBO Qdl Qnn Qc7 QaE.
Import extra.
Import SourceSemantics.
Import QO9 QMG QNr QBr QOZ Qp1 QeX QpD Qgq QNY QfG QoW QpB QN9.
Import list.
Import Qei QtC Qe5 Qgq QsO QDg QkJ QzQ Qt3 Qqb Qob QOq Qyz QmV QQY Qi6 Qvl Qja QEM QRQ QdY QY QnM QtR Qof Qod Qn0 Qom QGz Qc9 QsD QeS Qdo QaS Qcq QbN Qcs Qax Qft QfO QJ Qaa Qg1 Qat QbK Qav QaP Qiw Qa4 QbJ Qgh Qvx QAQ Qae Qaw Qh6 QvA QyJ Qdo6 QdoI Qa6S.












Open Scope N_scope.
Local Opaque evaluate Yi.



















Import QdoB.
Local Opaque root_lookup.
Local Abbreviation replay:=(Yh guestFn_compute_state_root).
Definition heap_cap_cost available r1 r3 r4 w e L c:=YVQ(count_word "sw") (YVQ zero
(1+((scan_cost(below(strlit "i") (var "cap"))YuO r1 L+c*(available))+tail_cost r3 r4 w e L))).
Section Composition.
Context {F:Type}.
Variable root:prog 64.
Variable start:state 64 F.
Variables L C w za available:N.
Variable callee:mlstring ->option N.
Hypothesis small:L<2^63.
Hypothesis Counts:Y53 root start L.
Hypothesis Env:YiY root start callee.
Hypothesis Wit:paid C root start(Yh guestFn_mpt_from_witness)w.
Hypothesis Rootp:paid C root start(Yh guestFn_mpt_root)za.
Hypothesis Space:forall s,reached root start YI7 s ->room s<=available.
Lemma heap_cap_paid r1 r3 r4 e:paid C root start YuO r1 ->Yb2 root start YGp r3 ->
Yb2 root start account_row r4 ->Yb2 root start YSU e ->
Yb2 root start YI7(heap_cap_cost available r1 r3 r4 w e L C).
Proof.
intros Row1 Row3 Row4 End s x y k R M;revert x y k;change(YbL s YI7(heap_cap_cost available r1 r3 r4 w e L C)).
pose proof(Space _ R)as Initial.
pose proof(proj1 Counts s R M)as(tab&pos&Tab&Slot&Fit).
destruct phrases as(E1&E2&E3&E4&E5&E6&E7&E8&_).
destruct root_strides as(St&Keep).
rewrite E1 in R|-*;unfold heap_cap_cost;apply(YSP root start);[exact R|];intros v V R1.
pose proof(YOJ _ _ _ _ _ Tab Slot V)as ->.
apply(YSP root start);[exact R1|];intros z Z R2;cbn[zero eval]in Z;injection Z as<-.
set(s2:=set_var(strlit "i")_ _)in*.
assert(Cap:Ya s2(strlit "cap")pos)by(apply YN6;[discriminate|apply YBT]).
rewrite E2 in R2|-*.
apply(YlhK C available);[exact Initial| |].
{ refine(counted_pays C root start s2(strlit "i")(var "cap")YuO pos r1 L _ small _ _ _ Row1 _ M(YBT _ _ _)Cap Fit).
- exact(f_equal(fun x=>snd(fst(fst(fst(fst(fst x))))))St).
- intros st y;exact(Y0l "cap" YuO pos st y(f_equal(fun x=>snd(fst(fst(fst(fst x)))))St)).
- intros st H;exact H.
- exact(f_equal(fun x=>snd(fst(fst(fst(fst(fst x))))))St).
- exact(reached_child _ _ _ _ _ _ R2(seq_left_run _ _ _)).
}
intros s3 Run.
pose proof(reached_child _ _ _ _ _ _ R2(seq_right_run _ _ _ _ Run))as R3;pose proof(YQ _ _ _ _ Run M)as M3.
pose proof(YkON(strlit "cap")_ s2 s3 pos Keep Cap Run)as Cap3.
rewrite E3 in R3|-*;unfold tail_cost;rewrite E3 at 1.
match goal with|- YbL _ _(?d+(w+?h)+C*room s3) =>replace(d+(w+h)+C*room s3)with(d+((w+C*room s3)+h))by lia end.
apply YkOO;[| |exact M3].
{ intros body ls rt Enter a b c.
pose proof(reached_child _ _ _ _ _ _ R3(bound_run _ _ _ _ _ _ _ _ _ Enter))as Rb.
destruct Enter as(vs&_&Look&_).
assert(body=Yh guestFn_mpt_from_witness)as ->.
{ unfold lookup_code in Look;rewrite(proj1 M3)in Look.
assert(D:FLOOKUP Yi(strlit "mpt_from_witness")=Some([(strlit "db",One);(strlit "root_hash",One);(strlit "secured",One)],(Yh guestFn_mpt_from_witness,One)))by(vm_compute;reflexivity).
rewrite D in Look;destruct(andb _ _)in Look;[injection Look;congruence|discriminate Look]. }
exact(pays_work C _ _ _(Wit _ Rb M3)a b c). }
intros s4 z4 v4 Eq4 Step4 M4z.
pose proof(reached_child _ _ _ _ _ _ R3 Step4)as R4.
assert(M4:mapped s4)by(rewrite Eq4;exact M4z).
assert(Cap4:Ya s4(strlit "cap")pos)by(rewrite Eq4;apply YN6;[discriminate|exact Cap3]).
clear Eq4 Step4 M4z. rewrite E4 in R4|-*.
apply Yc2D;intros z Z Run4;cbn[zero eval]in Z;injection Z as<-.
pose proof(reached_child _ _ _ _ _ _ R4(seq_right_run _ _ _ _ Run4))as R5.
rewrite E5 in R5|-*.
apply(counted_seq root start _(strlit "i") (var "cap")YGp YkOT pos r3 _ L);
[exact(f_equal(fun x=>snd(fst(fst(fst x))))St)|exact small
|intros st y;exact(Y0l "cap" YGp pos st y(f_equal(fun x=>snd(fst(fst x)))St))
|intros st H;exact H|exact Row3|exact R5|exact M4|apply YBT|apply YN6;[discriminate|exact Cap4]|exact Fit|].
intros s6 _ R6 M6.
pose proof(proj2(proj2 Counts)s6 R6 M6)as(atab&apos&Atab&Aslot&Afit).
rewrite E6 in R6|-*;apply(YSP root start);[exact R6|];intros av AV R7.
pose proof(YOJ _ _ _ _ _ Atab Aslot AV)as ->.
rewrite E7 in R7|-*.
apply Yc2D;intros z Z Run7;cbn[zero eval]in Z;injection Z as<-.
pose proof(reached_child _ _ _ _ _ _ R7(seq_right_run _ _ _ _ Run7))as R8.
rewrite E8 in R8|-*.
apply(counted_seq root start _(strlit "i") (var "acap")account_row YSU apos r4 e L);
[exact(f_equal(fun x=>snd(fst x))St)|exact small
|intros st y;exact(Y0l "acap" account_row apos st y(f_equal snd St))
|intros st H;exact H|exact Row4|exact R8|exact M6|apply YBT|apply YN6;[discriminate|apply YBT]|exact Afit|].
intros s9 _ R9 M9 a b c;exact(End s9 a b c R9 M9).
Qed.
End Composition.
End QdoJ.

Module QdoK.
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
Import Qa1 QU QT QbS QtP Qc9 Qat QQ QN Qc2 QcV Qmk Qyo QxH QbW Qmg Qk2 QBO Qdl Qnn Qc7 QaE.
Import extra.
Import SourceSemantics.
Import QO9 QMG QNr QBr QOZ Qp1 QeX QpD Qgq QNY QfG QoW QpB QN9.
Import list.
Import Qei QtC Qe5 Qgq QsO QDg QkJ QzQ Qt3 Qqb Qob QOq Qyz QmV QQY Qi6 Qvl Qja QEM QRQ QdY QY QnM QtR Qof Qod Qn0 Qom QGz Qc9 QsD QeS Qdo QaS Qcq QbN Qcs Qax Qft QfO QJ Qaa Qg1 Qat QbK Qav QaP Qiw Qa4 QbJ Qgh Qvx QAQ Qae Qaw Qh6 QvA QyJ Qdo6 QdoB Qfp Qdo4 Qdo3 QL5 QWD QdoE.











Open Scope N_scope.
Local Opaque evaluate Yi.



















Local Opaque root_lookup.
Local Abbreviation replay:=(Yh guestFn_compute_state_root).
Import QdoF QdoJ.
Definition fee b:=YI funding_site+(from_base+b).
Section Composition.
Context {F:Type}.
Variable root:prog 64.
Variable start:state 64 F.
Variables L C w:N.
Variable callee:mlstring ->option N.
Hypothesis small:L<2^63.
Hypothesis Counts:Y53 root start L.
Hypothesis Env:YiY root start callee.
Hypothesis Fund:forall s,reached root start mpt_in s ->mapped s ->pays C s mpt_in from_base.
Lemma funded_site b:paid C root start funding_tail b ->paid C root start funding_site(fee b).
Proof.
intros Tail s R M;unfold fee;rewrite funding_shape in R|-*.
refine(pays_body_bind C _ _ _ _ _ s from_base b _ _ M).
- intros body ls rt En.
pose proof(bound_run(strlit "mpt")One _ _ funding_tail _ _ _ _ En)as Run.
pose proof(YKt _ _ _ _ _ _ _ M En mpt_code)as ->.
exact(Fund _(reached_child _ _ _ _ _ _ R Run)M).
- intros u z v ->Step Mz;exact(Tail _(reached_child _ _ _ _ _ _ R Step)Mz).
Qed.
End Composition.
Definition low_root_calc available L c za callee w:=
bind(heap_quote c callee no_marks(paying za)copy_slot) (fun d=>bind(heap_quote c callee(mslot(slot_fee c d)) (paying za)slot_row) (fun r=>bind(heap_quote c callee no_marks(paying za)YkOX) (fun t=>
bind(heap_quote c callee(mark_at "pass" (pass_cost r L t)) (paying za)funding_tail) (fun b=>
bind(heap_quote c callee(at_mpt(fee b)) (paying za)YuO) (fun r1=>
bind(region_quote no_marks no_loops callee YGp) (fun r3=>bind(region_quote no_marks no_loops callee account_row) (fun r4=>bind(region_quote no_marks no_loops callee YSU) (fun e=>
region_quote(mark_at "cap" (heap_cap_cost available r1 r3 r4 w e L c))no_loops callee replay)))))))).
Section Composition.
Context {F:Type}.
Variable root:prog 64.
Variable start:state 64 F.
Variables L C w za available:N.
Variable callee:mlstring ->option N.
Hypothesis small:L<2^63.
Hypothesis Counts:Y53 root start L.
Hypothesis Env:YiY root start callee.
Hypothesis Alloc:callee(strlit "alloc")=Some 84.
Hypothesis Min:callee(strlit "u256_to_be_min")=Some 10000.
Hypothesis Rootp:paid C root start(Yh guestFn_mpt_root)za.
Let Paying:=root_body_pays root start C za Rootp.
Hypothesis Fund:forall s,reached root start mpt_in s ->mapped s ->pays C s mpt_in from_base.
Hypothesis Space:forall s,reached root start YI7 s ->room s<=available.
Lemma funded_root_paid n:low_root_calc available L C za callee from_base=Some n ->Yb2 root start replay n.
Proof.
intros Q;unfold low_root_calc in Q.
pose proof(fun p m=>YQZ root start no_marks callee p m Env(unmarked _ p))as Plain.
assert(None1:forall p q m,List.In(q,m)(marked_regions no_marks p) ->False).
{ fix rec 1;intros p q m In;destruct p;cbn[marked_regions no_marks]in In;try exact In;try exact(rec _ _ _ In);
try(apply in_app_or in In as[In|In];exact(rec _ _ _ In)).
destruct o as[[dst[[tag[key h]]|]]|];try exact In;exact(rec _ _ _ In). }
apply bind_some in Q as(d&Qd&Q);apply bind_some in Q as(r&Q0&Q);apply bind_some in Q as(t&Qt&Q);apply bind_some in Q as(b&Qb&Q);apply bind_some in Q as(r1&Q1&Q).
apply bind_some in Q as(r3&Q3&Q);apply bind_some in Q as(r4&Q4&Q);apply bind_some in Q as(e&Qe&Q).
assert(Copy:paid C root start copy_slot d)by exact(quote_marks C root start callee Env no_marks(paying za)Paying _ _(fun q m In=>False_ind _(None1 _ _ _ In))Qd).
assert(Slot:paid C root start slot_row r).
{ refine(quote_marks C root start callee Env _(paying za)Paying _ _ _ Q0);intros q m In.
rewrite slot_marks in In;destruct In as[[= <- <-]|[]];exact(slot_paid root start C callee Env Alloc Min d Copy). }
assert(Pass:paid C root start YXP(pass_cost r L t)).
{ refine(heap_pass root start L C small Counts r t _ _);[exact Slot|exact(quote_marks C root start callee Env no_marks(paying za)Paying _ _(fun q m In=>False_ind _(None1 _ _ _ In))Qt)]. }
assert(Tail:paid C root start funding_tail b).
{ refine(quote_marks C root start callee Env _(paying za)Paying _ _ _ Qb);intros q m In.
rewrite(proj2(funding_marks(pass_cost r L t)))in In;destruct In as[[= <- <-]|[]];exact Pass. }
assert(Row1:paid C root start YuO r1).
{ refine(quote_marks C root start callee Env _(paying za)Paying _ _ _ Q1);intros q m In.
rewrite(proj1(funding_marks(fee b)))in In;destruct In as[[= <- <-]|[]];exact(funded_site root start C Fund b Tail). }
pose proof(heap_cap_paid root start L C from_base available small Counts Fund Space r1 r3 r4 e Row1(Plain _ _ Q3) (Plain _ _ Q4) (Plain _ _ Qe))as Cap.
refine(YQZ root start _ _ replay n Env _ Q);apply YUJ;intros q m In.
rewrite(proj2(heap_root_marks 0(heap_cap_cost available r1 r3 r4 from_base e L C)))in In;destruct In as[[= <- <-]|[]].
intros s x y k R M;exact(Cap s x y k R M).
Qed.
End Composition.
End QdoK.

Module QdoL.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import QN QU QQ Qav Qae Qaw Qa0x Qo9 Qay QKJ QrC Qa13 Qa14.
Open Scope N_scope.
Local Opaque Yi evaluate.
Import asm.
Import QT Qa15 Qak QZ QaK QaG Q7v Qa16 Q8i.
Import Ast.
Import Parameters.
Import QaZ Qa1B Qa1A Qa0b Qa10 QbL Qa1D Qa1I Qa1E Qa18 QfR Qa0Z Qa0X Qa19 QnN Qa0Y Qa0 QfU Qa1J QbW Qat QaE QoW QbS QcV QdUH QdUG QdUI Qfp Qgk.
Import panProps.
Import QdUJ Qc7 Qld QdLE QJ0 QdUO QdZS.

Import QdY QcH QbW Qdnn.
 
Section Upto.
Context {F:Type}.
Implicit Types s t u:state 64 F.
Definition upto s p n:=forall r t k,evaluate(p,s)=(r,t) ->r<>Some TimeOut ->source_work YI p s=Some k ->k<=n.
Lemma YlhL s p n:@Ycm F YI p n ->mapped s ->upto s p n.
Proof. intros B M r t k E Nt W;exact(B s r t k M E Nt W). Qed.
Lemma YlhM s key sh e q n:(forall v,eval s e=Some v ->upto(set_var key v s)q n) ->upto s(Dec key sh e q)(YI(Dec key sh e q)+n).
Proof.
intros Q r t k E Nt W;rewrite Ybb in W;cbn[work_layer]in W.
rewrite evaluate_eqn in E;cbn[evaluate_body]in E.
destruct(eval s e)as[v|]eqn:V;[|injection W as<-;lia].
destruct(bool_decide _);[|injection W as<-;lia].
rewrite<-?Ybb in W.
change(set_locals(locals s|+ (key,v))s)with(set_var key v s)in*.
destruct(evaluate(q,set_var key v s))as[o z]eqn:B;injection E as<- <-.
destruct(YaN YI q(set_var key v s))as[j J];rewrite J in W;injection W as<-.
pose proof(Q v eq_refl o z j B Nt J)as P.
change(YI(Dec key sh e q)+j<=YI(Dec key sh e q)+n);lia.
Qed.
Lemma YlhN s p q a b:upto s p a ->(forall u,evaluate(p,s)=(None,u) ->upto u q b) ->upto s(Seq p q)(1+(a+b)).
Proof.
intros Ps Q r t k E Nt W;rewrite Ybb in W;cbn[work_layer]in W.
rewrite evaluate_eqn in E;cbn[evaluate_body]in E;rewrite fix_clock_evaluate in E.
destruct(evaluate(p,s))as[[z|]u]eqn:L;rewrite<-?Ybb in W;
destruct(YaN YI p s)as[j J];rewrite J in W.
- injection E as<- <-;pose proof(Ps _ _ _ L Nt J)as X;injection W as<-;change(1+j<=1+(a+b));lia.
- destruct(YaN YI q u)as[h Hw];rewrite Hw in W.
pose proof(Ps _ _ _ L ltac:(discriminate)J)as X;pose proof(Q u eq_refl _ _ _ E Nt Hw)as X2.
injection W as<-;change(1+(j+h)<=1+(a+b));lia.
Qed.
 
Definition YlhO f:exp 64:=RField 2(Var Local(strlit f)).
Definition length_ok f cap s:=forall n,eval s(YlhO f)=Some(ValWord n) ->w2n n<=cap.
Definition YlhP f cap args:prog 64:=If(Cmp asm.Lower(panLang.Const(n2w cap))(YlhO f))(panLang.Call(Some(None,None))(strlit "mpt_fail")args)panLang.Skip.
Definition length_loop f p:prog 64:=While(Cmp asm.Lower(Var Local(strlit "i"))(YlhO f))p.
Lemma YlhQ f cap s t:FLOOKUP(locals t)(strlit f)=FLOOKUP(locals s)(strlit f) ->length_ok f cap s ->length_ok f cap t.
Proof. intros Same Ok n E;apply Ok;unfold YlhO in*;cbn[eval]in*;rewrite Same in E;exact E. Qed.
Lemma Ykcl f cap args s t:cap<dimword 64 ->mapped s ->evaluate(YlhP f cap args,s)=(None,t) ->t=s/\length_ok f cap s.
Proof.
intros Small M E;pose proof(Q4Z.YMt _ _ s t(proj1 M)E)as ->;split;[reflexivity|].
destruct(eval s(Cmp asm.Lower(panLang.Const(n2w cap))(YlhO f)))as[[[w]| |]|]eqn:G;
try solve[unfold YlhP in E;rewrite evaluate_eqn in E;cbn[evaluate_body]in E;rewrite G in E;discriminate E].
destruct(classical_dec(w=n2w 0))as[->|Ne];[|destruct(Qam1.Ydo6 _ args s s w(proj1 M)G Ne E)].
destruct(QEI.YeVR s _ _ G)as(x&y&X&Y&Le).
cbn[eval]in X;injection X as<-;intros n N;rewrite N in Y;injection Y as<-.
rewrite w2n_n2w,N.mod_small in Le by exact Small;exact Le.
Qed.
Lemma YlhR f p cap s:nested_stride(strlit "i")p=Some 1 ->keeps_local(strlit f)p=true ->body_without_continue p=true ->
@Ycm F YI p 150 ->cap<dimword 64 ->mapped s ->Ya s(strlit "i")(n2w 0) ->length_ok f cap s ->
upto s(length_loop f p)(YI(length_loop f p)+(YI(length_loop f p)+150)*cap).
Proof.
intros St Keep No Cost Small M I Ok r t k E Nt W.
refine(Ynt YI _ p(fun u n=>mapped u/\length_ok f cap u/\exists i,Ya u(strlit "i")i/\w2n i<=cap/\n=cap-w2n i)150 _ _ _ _ _
(conj M(conj Ok(ex_intro _(n2w 0)(conj I(conj(N.le_0_l _)(eq_sym(N.sub_0_r cap)))))))E Nt _ W).
intros z n v res u(Mz&Okz&i&Iz&Le& ->)G Nz _ B Good.
destruct(Qt9.lower_true z _ _ v G Nz)as(x&y&X&Y&Lt).
pose proof(eq_trans(eq_sym X)Iz)as Xi;injection Xi as ->.
pose proof(Okz y Y)as Cap.
split;[intros j J;exact(Cost(dec_clock z)res u j Mz B Good J)|].
destruct res as[a|];[destruct a;try lia;exfalso;exact(YaHv _ No _ _ B)|].
pose proof(YhS(strlit "i")p 1 St(dec_clock z)i Iz)as Next;rewrite B in Next.
pose proof(YeG(strlit f)(p,dec_clock z)Keep None u B(or_introl eq_refl))as Same.
assert(Up:w2n(i+n2w 1)%w=w2n i+1)by(rewrite Yq by lia;reflexivity).
exists(cap-w2n(i+n2w 1)%w);split;[lia|split;[exact(YQ _ _ _ _ B Mz)|split;[exact(YlhQ f cap(dec_clock z)u Same Okz)|]]].
exists(i+n2w 1)%w;split;[exact Next|split;[lia|reflexivity]].
Qed.
End Upto.
 
Definition starts f(p:prog 64):bool:=match p with Seq(If(Cmp asm.Lower _(RField _(Var Local v)))_ _)_=>bool_decide(v=strlit f)|_=>false end.
Definition YlhS a b(p:prog 64):option N:=if starts "f0" p then a else if starts "f1" p then b else None.
Definition part f:prog 64:=match Qvx.marked_regions(fun p=>if starts f p then Some 0 else None)leaf_body with(p,_)::_=>p|_=>panLang.Skip end.
Definition YlhT(p:prog 64):prog 64:=match p with Seq _ q|Dec _ _ _ q=>q|_=>panLang.Skip end.
Definition nonce_rest:=Eval vm_compute in YlhT(YlhT(YlhT(YlhT(part "f0")))).
Definition balance_rest:=Eval vm_compute in YlhT(YlhT(YlhT(YlhT(part "f1")))).
Definition YlhU:prog 64:=panLang.Call(Some(None,None))(strlit "memzero")[Op asm.Add[Var Local(strlit "acct_out");panLang.Const(n2w 8)];panLang.Const(n2w 32)].
Definition restart:prog 64:=Assign Local(strlit "i")(panLang.Const(n2w 0)).
Example Y7E:part "f0"=Seq(YlhP "f0" 8[panLang.Const(n2w 21)])(Dec(strlit "nonce")One(panLang.Const(n2w 0))(Dec(strlit "i")One(panLang.Const(n2w 0))(Seq(length_loop "f0" nonce_step)nonce_rest))).
Proof. vm_compute;reflexivity. Qed.
Example balance_shape:part "f1"=Seq(YlhP "f1" 32[panLang.Const(n2w 22)])(Seq YlhU(Seq restart(Seq(length_loop "f1" Yl6N)balance_rest))).
Proof. vm_compute;reflexivity. Qed.
Definition quote:=YdJ(YaX capped_prices).
Definition worth o:N:=match o with Some n=>n|None=>0 end.
Definition plain p:N:=worth(quote p).
Definition YlhV f p cap:=YI(length_loop f p)+(YI(length_loop f p)+150)*cap.
Definition YlhW:N:=Eval vm_compute in 1+(plain(YlhP "f1" 32[panLang.Const(n2w 22)])+(1+(plain YlhU+(1+(plain restart+(1+(YlhV "f1" Yl6N 32+plain balance_rest))))))).
Definition no_loops(_:exp 64)(_:prog 64):option N:=None.
Definition nonce_tail:N:=Eval vm_compute in worth(Qvx.region_quote(YlhS None(Some YlhW))no_loops(YaX capped_prices)nonce_rest).
Definition YlhX:N:=Eval vm_compute in 1+(plain(YlhP "f0" 8[panLang.Const(n2w 21)])+(YI(Dec(strlit "nonce")One(panLang.Const(n2w 0))panLang.Skip)+(YI(Dec(strlit "i")One(panLang.Const(n2w 0))panLang.Skip)+(1+(YlhV "f0" nonce_step 8+nonce_tail))))).
Definition YlhY:N:=Eval vm_compute in worth(Qvx.region_quote(YlhS(Some YlhX)None)no_loops(YaX capped_prices)leaf_body).
Print YlhY.
Lemma quoted {F}p n:quote p=Some n ->@Ycm F YI p n.
Proof. exact(Ye6 _(capped_prices_sound F)p n). Qed.
Lemma YlhZ:YlhW=1+(plain(YlhP "f1" 32[panLang.Const(n2w 22)])+(1+(plain YlhU+(1+(plain restart+(1+(YlhV "f1" Yl6N 32+plain balance_rest))))))).
Proof. vm_cast_no_check(eq_refl YlhW). Qed.
Lemma Ylha:YlhX=1+(plain(YlhP "f0" 8[panLang.Const(n2w 21)])+(YI(Dec(strlit "nonce")One(panLang.Const(n2w 0))(Dec(strlit "i")One(panLang.Const(n2w 0))(Seq(length_loop "f0" nonce_step)nonce_rest)))+(YI(Dec(strlit "i")One(panLang.Const(n2w 0))(Seq(length_loop "f0" nonce_step)nonce_rest))+(1+(YlhV "f0" nonce_step 8+nonce_tail))))).
Proof. vm_cast_no_check(eq_refl YlhX). Qed.
Lemma YUU p:quote p<>None ->quote p=Some(plain p).
Proof. unfold plain;destruct(quote p);[reflexivity|contradiction]. Qed.
Local Opaque quote plain.
Theorem Ylhb {F}:@Ycm F YI(part "f1")YlhW.
Proof.
intros s r t k M;revert r t k;rewrite balance_shape.
rewrite YlhZ;fold(upto s(Seq(YlhP "f1" 32[panLang.Const(n2w 22)])(Seq YlhU(Seq restart(Seq(length_loop "f1" Yl6N)balance_rest))))(1+(plain(YlhP "f1" 32[panLang.Const(n2w 22)])+(1+(plain YlhU+(1+(plain restart+(1+(YlhV "f1" Yl6N 32+plain balance_rest))))))))).
apply YlhN;[apply YlhL;[apply quoted,YUU;vm_compute;discriminate|exact M]|intros u E;destruct(Ykcl "f1" 32 _ s u ltac:(reflexivity)M E)as(-> &Ok)].
apply YlhN;[apply YlhL;[apply quoted,YUU;vm_compute;discriminate|exact M]|intros u Z].
pose proof(YQ _ _ _ _ Z M)as Mu.
pose proof(YlhQ "f1" 32 s u(YeG(strlit "f1")(YlhU,s)eq_refl None u Z(or_introl eq_refl))Ok)as Oku.
apply YlhN;[apply YlhL;[apply quoted,YUU;vm_compute;discriminate|exact Mu]|intros v A].
destruct(YcX _ _ _ _ A)as(x&X& ->);cbn[eval]in X;injection X as<-.
apply YlhN.
- refine(YlhR "f1" Yl6N 32(set_var(strlit "i")(ValWord(n2w 0))u)eq_refl eq_refl eq_refl(scan_row _(or_intror eq_refl))ltac:(reflexivity)Mu _ _).
+unfold Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity.
+refine(YlhQ "f1" 32 u _ _ Oku);cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity.
- intros w L;apply YlhL;[apply quoted,YUU;vm_compute;discriminate|exact(YQ _ _ _ _ L Mu)].
Qed.
Definition always {F}(_:prog 64)(_:state 64 F):Prop:=True.
Lemma Ylhc {F}a b p n:(forall q m,List.In(q,m)(Qvx.marked_regions(YlhS a b)p) ->@Ycm F YI q m) ->
@QJ.context_checks F always(fun _=>true)no_loops p ->
Qvx.region_quote(YlhS a b)no_loops(YaX capped_prices)p=Some n ->@Ycm F YI p n.
Proof.
intros Parts Checks Q s r t k M E Nt W.
refine(Qvx.Y5W(YlhS a b)no_loops(YaX capped_prices)always(fun _=>true)(fun _ _ _ _ _ _ _ _=>Logic.I)_ p n _ Checks Q s r t k Logic.I M E Nt W).
- intros f ps q sh m D L z ? ? ? _ Mz;exact(capped_prices_sound F f ps q sh m D L z _ _ _ Mz).
- apply Qvx.YUJ;intros q m In z ? ? ? _ Mz;exact(Parts q m In z _ _ _ Mz).
Qed.
Lemma Ylhd {F}:@Ycm F YI nonce_rest nonce_tail.
Proof.
refine(Ylhc None(Some YlhW)nonce_rest nonce_tail _ _ _).
- assert(R:Qvx.marked_regions(YlhS None(Some YlhW))nonce_rest=[(part "f1",YlhW)])by(vm_compute;reflexivity).
intros q m In;rewrite R in In;destruct In as[In|[]];injection In as<- <-;exact Ylhb.
- unfold nonce_rest;cbn;repeat split;intros extra Bad;discriminate Bad.
- vm_compute;reflexivity.
Qed.
Theorem nonce_part {F}:@Ycm F YI(part "f0")YlhX.
Proof.
intros s r t k M;revert r t k;rewrite Y7E.
rewrite Ylha;refine(_:upto s _ _).
apply YlhN;[apply YlhL;[apply quoted,YUU;vm_compute;discriminate|exact M]|intros u E;destruct(Ykcl "f0" 8 _ s u ltac:(reflexivity)M E)as(-> &Ok)].
apply YlhM;intros v V;cbn[eval]in V;injection V as<-.
apply YlhM;intros v V;cbn[eval]in V;injection V as<-.
apply YlhN.
- refine(YlhR "f0" nonce_step 8(set_var(strlit "i")(ValWord(n2w 0))(set_var(strlit "nonce")(ValWord(n2w 0))s))eq_refl eq_refl eq_refl(scan_row _(or_introl eq_refl))ltac:(reflexivity)M _ _).
+unfold Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity.
+refine(YlhQ "f0" 8 s _ _ Ok);cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;reflexivity.
- intros w L;apply YlhL;[exact Ylhd|exact(YQ _ _ _ _ L M)].
Qed.
Theorem Ylhe {F}:@Ycm F YI leaf_body YlhY.
Proof.
refine(Ylhc(Some YlhX)None leaf_body YlhY _ _ _).
- assert(R:Qvx.marked_regions(YlhS(Some YlhX)None)leaf_body=[(part "f0",YlhX)])by(vm_compute;reflexivity).
intros q m In;rewrite R in In;destruct In as[In|[]];injection In as<- <-;exact nonce_part.
- unfold leaf_body;cbn;repeat split;try(intros extra Bad;discriminate Bad).
- vm_compute;reflexivity.
Qed.
End QdoL.

Module QdoM.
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
Import QG QjJ QjC Qis QyL QG1 QaE Qat Qqo QN QT QQ QJ Qaj Qei Qzl QsL Qob QIA QHq QGq Qb0 Qw8 Qmx QFi QHr Quc QhA QjQ QGA QsB QG0 Qod QmV Qbi Qbe QaL Qw9 QGl QG5 QHc QaX QnU QtR Qwc Qsj Qgq QcT QHw QcV QBB Qvv QHe Qcy Qof QGm Qba Qom Qi6 QGy Qam QjN Qn0 Qqf Qja Qav Qqs Qij QeM QeO Qlh Qo8 Qoq Qfm QJm QiJ QsD QLi Qa4 QsH QjS QeA Qc9 Qc7 Qaa.

Open Scope N_scope.
Local Opaque evaluate Yi guestAst panSem.evaluate evaluate_decls.

Import QLp Qgk QNb QEA QFB QMl QB5 QyV QJ Qaa Qdnn QdoL.
 
Local Abbreviation replay:=(Yh guestFn_compute_state_root).
Import QL5 QMr QJ0 QNz Qdnn QMR Qfm QkJ QFB.
Definition account_args:=match FLOOKUP Yi(strlit "decode_account_from_leaf")with Some(ps,_)=>ps|None=>[]end.
Lemma account_decl:FLOOKUP Yi(strlit "decode_account_from_leaf")=Some(account_args,(leaf_body,One)).
Proof. vm_compute;reflexivity. Qed.

Definition Ylhf:=(strlit "ws_account_leaf",Qdc7.leaf_steps)::root_layers.
Lemma Ylhg:Y2C Ylhf.
Proof.
assert(D:FLOOKUP Yi(strlit "ws_account_leaf")=Some([(strlit "addr",One)],(Yh guestFn_ws_account_leaf,Comb[One;One;One])))by(vm_compute;reflexivity).
refine(YNg _ _ _ _ _ _ root_layers_covered D _).
refine(YbZ _ _ _ Yc3);intros input ctxt s0 k _;apply Yfi;apply Qdc7.YlMA.
Qed.
Definition account_seed:=(strlit "decode_account_from_leaf",YlhY)::Ylhf.
Definition price_of m p:=match Ymv(over m)2(Yh p)with Some k=>k|None=>0 end.
Definition optional_cost:=Eval vm_compute in price_of account_seed guestFn_ws_get_account_optional.
Definition root_cost:=Eval vm_compute in price_of((strlit "ws_get_account_optional",optional_cost)::account_seed)guestFn_ws_storage_root_of.
Definition account_layers:=[(strlit "ws_storage_root_of",root_cost);(strlit "ws_get_account_optional",optional_cost)].
Definition refreshed:=account_layers++account_seed.
Lemma account_prices_ok:Y2C refreshed.
Proof.
apply YkXu;[|vm_compute;reflexivity].
refine(YNg _ _ _ _ _ _ Ylhg account_decl _).
refine(YbZ _ _ _ Yc3);intros input ctxt s0 k _;apply Yfi;exact Ylhe.
Qed.
Definition cache_cost:=Eval vm_compute in price_of refreshed guestFn_cache_get_root.
Definition cached:=(strlit "cache_get_root",cache_cost)::refreshed.
Lemma cached_prices_ok:Y2C cached.
Proof.
refine(YkXu refreshed account_prices_ok[(strlit "cache_get_root",cache_cost)]_);vm_compute;reflexivity.
Qed.

Print cache_cost.
Print optional_cost.
Print root_cost.
End QdoM.

Module QdoN.
Import Base Classical.
Import words alignment.
Import finite_map.
Import panSem panProps.
Import mlstring.
Import string.
Import lemmas.
Import Ast.
Import panLang.
Import extra.
Import alignment.
Import QL1 Qb5 QT Qcc Qai QJ QeW Qaa QN QG Qlr.
Import words.
Import Q6V QG Qahk QqF QrW Qa9 Qah QQ Qaf QJ QN QT QU Qlr Qanu Qana QuS QBA Qbp QaA QdQ Qbf QaL QcI Qaz QaV Qgo Qai QfD QZ Qg5 QgX Qaa QbC QaT Qdb Qfs Qf1 Qdi QeB Qbx QaY Qa7 Qad Qae Qao QbN Qab Qaj QcT Qey Qbd QbQ Qd2 QaQ QaH Qdp Qbl Qc6 QdS QeK QcC Qek Qau QY Qaw Qdm Qan Qc8 QcE Qfz QeL Qfq Qf6 QdR Qf9 QcS QeD Qg8 Qgi Qg2 QgQ Qgc Qhe QfX Qhg QgW Qhi Qhb QgY Qhj Qha Qgz QgJ QeU QfS Qhp Qhr QaM Qhf Qhn Qcq Qav QhC Qhx Qhy Qge QaB Qfg QhD Qht QcQ Qg4 QdJ QhG Qho Qg3 QgR QgU Qbr Qch Qea QhJ Qb0 Qhk Qgt QbV QhW Qb5 QhO Qd6 Qhc QhS Qg9 QhU QhX QhM QeQ Qfr Qcr QhK Qdw Qdq Qev Qac Qfx Qcc Qfe Qbb Qas Qca QeR Qes Qf3 QaC QbA QaW Qdc Qdz Qa5 QfL QhZ Qb2 Qaq Qcl Qbs QfZ Qeb Qbt Qb1 Qgm QcF QiM QgB QbD QLA Qn4 QiB QpH QpM QF0 Qbo Qv2 Qu0 Qxj Qcw Q5V Q5O QgK Qx1 Q6t QQd QKQ QOf QPd QAI Qdn Qmb QJ7 Qabn Q7P Qxz Qpx Qzo Qac0 Q6U Qfc Qe3 Qr6 QNE QvT Q5X QE7 Qjs Qdk QL8 Qf8 Qbn QWn QacT Qks Qyh QbZ QiW Qa8 QDQ Qts Qg7 Qbh Qa3 QaF Qacc QaiR Qayg Qd8 QbM QaiQ QaiN QaiO Qd4 QU6 Qda Qayf QavQ Qacd Qayh QL9 Qcg Qayi Qpm Qayj Qap QSH Qabq.

Import QKg Q8W.

Import Qiy Qace QVa Qb7 QjP Q8d Qeh QYo Qacs QwR Qayk Qnr QbF QbI Qayl QGt Qaym Qff Qayn.
Import option.
Import Qat QaE Qc7 Ql5 Qc5 QaO QbX Qbu Qauw QcW QbG Q90 QYe Qcc Qez Qar Qi1 Qfd Qtc QrN Q6H Qayz QazF QazG QCb QcN QazH Qa2 QaK QgH Qi3 Qan8 QaG.
Import asm.
Import list.
Import alist.
Import QcL Qci QcR QzB Qgy QeZ QnO Qd3 Qxi Qf4 Qxk QFn QazL Qfi Qcp QeP QjI QiH Qly Q5r Qb0K Qb0L Q6m.

Import Q8E QaiF Qud QvI QaiG Q4x Qck QdO QcP QgN Qfa QlR QaP Qba Qa6 Qfk Qhq Qm2 Qoz Qbc QoJ QmI Qdt QiS QdU Qdd QmJ QkH Qfl Qpy QdL QaRY QaRZ QrM QgS QSU.

Import Qjy Qcn Qde Qb0N.

Import QaD QbL QaZ QfU QcX Qgs QsP QmW QjW Qhu QZy QZK QcD Qe6 Qfu Qzr QcK QaF2 QwM Q1W QA4 QVi QiT QCW QdG Qgp Qbz QiU QcA Qaal QgM Qbi Qta Q6k Qac1.

Import Qzt Q8P QuJ Qe5 QD1 QBO QbS QcV Qqw QAo QqF QaNU QaNV Qw5 Qabp QaNS QTh QTk QT1 Q41 QrA Qb8 QaNZ Qb0O QaY7 QHj Q1w QLu QaYA Qi2 QaYD QrW Qb0P QP4 QaYO Qb0Q Qb0R Qb0S QMt Qx8 Qjp Qxt QwX Qq2 Qnd QQl QcB Qjb Qh8 QxE QZn Qb0T Qac2 QD9 Qa0 Qo9 QPA QaF1 QaF0 QgV QMm QfW Qsh.
Import ffi.
Import Qky QEg Q5W Qabo QaKQ Qc1 QPJ QaN5 Qgb QaRC QaRD QaRE QzI Qve QaRG Q9F QaRW QaRX QNK QzF QaHH Qow QaRF QjD QlA QaRc QaYB Q2Q Qabm Q0c QeS QnF Qim QbJ Qdo QbK.

Import Qgh QlM Qh6 Qj9 Qna QiQ Qnj Qh1 QnC QlY Qk9 Qli Qei QbW Qip QeJ Qm3 Qk7 QoE Qnb QfR Qdl QnD QpE Qp9 QfI QdY Qn3 Ql8 Qjm Qo5 QoZ Qoj QpY QpX QqI Qp0 Qp6 Qpr Qp2 QjG Qqq Qpg QmB Qfw Qp5 Qpi Qjr QnG Qot QpZ Qo1 QlX QoD Qrl Qo7 Qrd QrD QrE QrO Qqz Qoc Qj2 Qcb QjX QmN Qla Qlm QiY Qcv Qcs QfQ QfM Qqh Qor QqD QvE QiO Qft QyH QqZ Qql QuX Qwz.

Import QlJ Qdy Qfo QDP QAq Qiw QrC QFD QCf Qy5 QDl QBG Qmd QD2.

Import QjY QBs Q4U QgT QdT Qlf.

Import QlC Qml Qmm Qi9 QfK Qdj QdM QlE Qih Qjn Qgf QhN QfB Qmj Qib QlV Qms QeT Qg0 Qku QlO Qmu Qmv Ql0 Qfj QdA Qec Qm9 Qej QkV QgP Qjx Ql1 QmX Qlp QjO Qlj Qjc Qio QWO QWl Ql2 QJC Q3p.

Import Qlb.


Import QoK QFL QIk Qkc Qf7 Qgg Qj0 QaY3 QaY4 QaY5.

Import QaM QNF QKd QaA Qjg Qol QhF Qar QY QNG QKQ Qcc QbC Qax Qbh QaC QNQ QGJ Qcd Qfy QcSY QeW QcSg QQd Qaq Qas Qm1 Qaz QOf QPd Qbp Qcj QCb QcL QcM Qai QN QT QJ Qah QU QG QQ Qaa Qbx QaY Qad Qab Qaj QaQ Qau Qan Qc8 Qac Qca QaW Qbs Qb1 QbD QLA Qn4 QiB QpH QpM QF0 Qbo Qu0 Qxj Qcw QgK Qx1 QAI Qdn.
Import finite_map alist.
Import panSem.
Import QN QT QJ.
Import panProps.
Import QG QbD QU QaY.

Import Qbx QjY Qaz Qdn QiB Qc1 Qb1 Qca QaV QBs Qu0 Qcw QgK Qsm Qbo Qn4 QFb QiL QaM QNF QcSf QcSh Qb0Y QZ6 Qb0W QcSi QaA Ql7 Qjg QhF QBA QY Qks QvT Qbh QDQ QaH QQ QaL Qdk Qe3 Qmb Qab Qbn Qjs Qf8 QJ Qac Qag QZT Q7i QcW Qfc Qaa QN Qad Qbp QcL.
Import Base.
Import Qau Q7i QcSq QiW Qjg Qch QBA Qar QjP QY Qks Qan Qbh QDQ QaN QwM Qa8 QSH Qe3 Qmb Qaf Qcd Qfc Qas Qaz Qbi Qae QU QaG Qak QaK QaE Qat Qg7 Qyh QbZ Qbn QaV QZT Qbp QgN Qdk QvT Qjs QgH QVa QcSr QcSs QcSt QcSz QaA Ql7 QhF QT QZ QbF QaF Qaj Qiy QbI QYo QQ QaL QAn Qab Qai QbnK Qeh Q5q QJ Qac QcSj QcW Qbn8 Qb7 Qaa QN QG Qgy Qad QcL.
Import HostMemory.
Import pan_commonProps.
Import Ql7 QhF QpV QcT3 QcW Qbo Qfd QcT0 QcT4 Qck QYW QcT9 QTN QZn QNF Q4x Qdf QbR Qj5 Qkp Qes Qmt QL1 QND Qfe Qlr Qdq Qb0V Qc8 QL2 Qpf QOv QNV Qd7 QbA QOn Qrx Qje.


Import QcZs Qcah Qp7 Qkt Qvd Qr3 QuN QrT Qb9 Qcai Q8v Qee QVY Qsl QfJ Qcj QMh Q5S QcbQ QcbP QcbO QcbF QcbG Qdr Qv3 QpL QcZv QcbT Qq6 QcbS QcbN Qwv QaS QcbL Qwq QcbK Qwp QcbJ Qv4 QcUu QcbU Qb4y QAb QzO QBE QuM Q5x QeG Qq8 QnJ QaA Qb6 Qfn Q8T QbV Qar QdC Qcc Qfy QeW QrB Q2S Qca5 Qrz Qmq Qiv Qlg QdD Qj1 QkC QkK QcJ Qcf Qfc QhQ QbO Qct Q6X Qwy Q2A QsR Qra QbG Qd0 Qov QaI Qia QV6 QcTV QvL QfT Qcba QcbX QcbY QcbZ QdV QlD QmF QdA Qcbc Qcc0 Qm7.

Import QcZI QMf Qcc7 Q6Q Qie Qcc2 QcZO Qaq Qcc8 QccS QccR Qccc Qccl Qcd2 QLx QcZz QrH QrG Qca7 QcL Q84 QmL QlG Qca3 QrU QqX Qjf Qlq QkO Qcd3 Qcaf Qs9 QcM QcYr QYs Qoi QYt QcTT QH7 QT9 Qcd4 Qu6 QCt QcP1 QL6 QwT Qma Qj6 Qji.

Import Ql9.

Import QL9 Qk1 QN6 Quj QwM Qg7 QgH QPK Qt7 QI2 Qbg Q1l Qiu QbNp Qmi QLE Quh Qxm QgN.

Import QQN Q9U QbM0 Q6a QiW QZL QkT QoB.

Import QPD QCB Q7e Q9T Qm5 QaC Qa8 Q45 QdF Qaz Qby Q1R QnT Q98 QzM QAU Qcw QQx Q4y.




Import QXw Qq0 QdW QbDU QbAT QbAQ QjH Qe8 QbAS Qb7 QqR.

Import Qjt Qa2 Q1g QX7 QwJ QlL QcH QdP QV8 Qj3 Q81 QbPu QLR.
Import Q8m QgI QgC QzC QvP QYD Q79 QbAy QbAz QbB1 Q96 QbBB QxC Qvq Qos QiA Qci QaO QaU QmZ SiteEm.
Import QR2 Qpo QbPp QbPq QbPr QbPs QbPt Qns QpQ Qp3 Qq5 QqQ Qj4 Qjy QjU QNg Q6b Qiy QqT.

Import QDx Q2u Q2I QVk.

Import QbT QbDl QUf.


Import QGQ Qrb QwR QwY Qd3 QnO QBk QHS QNm QA5 QtM Qgy QLg.

Import QHT QO6 Q4T Qkn QKL QWo QBR Q9s QCm Qju QUl Qgn QCp QbDc Qjv Qqi Qi8 QEm Q4W QbDd QbDe QbDf QRi QbDg QbDj.

Import Q2p.

Import QbPO Qx9 QH5 QrL QbPd Q7f QbPv.

Import Qxl QvQ Qro QyA QmU Qew Q2z QbPT QbPU QbPV QwL QkA QbPS Qis QjC QjJ QjS QsH QeA Qcn QbPw Qer QoF QuT.

Import QZb Qe3 QXp Q0x QWM QcR QdK QdG QnP Qf8 QJJ QCk Qu9 Qtm Qt1 QXB Q97 QI9 QAN QI3 QQj Qmp QmD Qxv Qqv QNs QNJ Q89 QoH Qd9 QeC.

Import QoS Qde Qr7 Qep Q3r Qcm QnX Qvf Qwo Qh9 QAC QMS QuA Qy3 Qnc Qqm QJp Qk2 QqA QIT QFQ Qmg Qp8 Qeg QLz QnN QfG Qzn QpB Qqb QtC Qt3 Qqt QoW.



Import QpO.


Import Qhq.


Import Qpt Qce QCI QjB QbX Qrg Qcx QOb QO5 Qd4 Qlc Qfv QaF QdB QJN QVw QBo Q9Z QUy QoR QhB Qc4 QvX Qd1 QeF Qeo Qbq Qn5 QDT QRa QTp QyU Qxx Qrj QakS Qpe QQu Qm0 Q7n Qb9Y QRh Qb9W QU2 QRK QBj QS2 Qb9X QAs Qy8 Qd8 QWx Qpd QUD Qb9d Qhz Q7p.

Import QJB Qpm QpC Qgl QhR QwW QBz Qmd QiG Qog QqM Ql5 Qx7 Qkl Qq7 Qch QcD QBN Qk4 Qbn Qa7 Qbi QcI Qe6 QkQ Qs3 Qup QCK QC4 QgM Qgp QiT QbF QnE QbI QCg Qqa QtD QEr QDF QCq QbZ QoQ Qkg Qbj Qbh QwC QCD QDB QdH QhE Qb8 QiU QDw Qas Qa5 Qfi Qcp QFS QdX QBc QGB Qgu QG2 Qeh Qmw QGS Qk3 Qxk.

Import QGT QjE Qf5 QBp QoU Qk5 Qbr QkG QEN QbU Qpa QEa Qbw QAh QFc QLf QHR QM7 Qh2 Q39.

Import QOU QAf Qdg QbB.

Import QFh QdO QqN Qab Qnh Q09 Qsj QsL Qob QzQ Qwc QmV Qb0 QLj QzE Q3N Qyz Qw8 Qi6 Qja Qw9 Qmx Qom Q4R QWk QWW QuO QjN Q5M QnU Q5z Q6D QQi QTQ Qam QcV Q4h Q7k QUJ Qvl Qta Qwr QbS Qa4 QfU Qye QiN Qba Qfa QjQ QCC QQa QbY Qc9 QtP Qyo QpD QDY Q6r Qcy.


Import QaF4 QjD Qor Qda QlN Qbu QVF Qdv Q8r.

Import QeS QnF Qdo QbK.

Import Qgh QlM Qh6 Qna QiQ Qnj Qh1 QnC QlY Qk9 Qli Qei QbW Qip QeJ Qhu Qm3 Qk7 QoE Qnb QfR Qdl QnD QfI Qj9 QdY QcX Ql8 Qag Qjm.

Import Qfu Qo5 QoZ Qn3.
Import Qpg ProtectedGlobal QmB Qfw Qa3.
Import QnG Qot QpZ Qo1 QaN QlX QoD Qbl Qan Qj2 Qcb QjX QmN QcT Qaj Qau QbN Qla Qlm QiY Qao Qcv Qcs QfQ QrR Qkh QpJ QyX Qph QjW QbJ Qr4 Qah QrV Qw0 QxT QkS QaM QfM Qbe Qyu QxD QbH QyY QzN QAr Qig QbD QdU QsK QoV QaP QcZ QkY QjK Qt6 Qe5 QiS Qzt QeY Qvk.
Import MessageFields Qim.
Import QNk Qll QFo QvU.

Import QV7 Qaf Qax QbE QJb QaT QJU QG Qdw Qb5 Qbk QOG Qdk QaL QVA QcP QzH QT Qaw QU QZ Qay Qap QaD QN QQ Qdt QaG QaK Qat QaE QhP QaZ QaH QY Qqn QeV QEG QEL Qx0 Qc0 QhY Qbm QeX QmG Qc7 Qmr Qae0 Q0f Qiq Qwj QcK Qdh Qac Qb4 Qx4 Qa0 QaX QnV QJ Qaa QbL Qbf QAM Qai QaV Qav QoI Q5g Qcz QcO Qjo QGt QkN QSN QSk QKI QIi QwH QnH QTL QN3 QbM Qlx QE0 QDe QP7 Qff Qbz QcA QN4 Qym Qkw QqE QJg QbPx QxX QLn QCi QU3 QCZ QAu QVo.

Import QbPy Qps QnY Qcg Q9R Q9S Qae Qad Qe2 QMU QtZ Q92 QRR Qak QVC Qu5 Qb3t Qb3u Qi5 QaR Qcu QeN Qu1 Qbp Qoy QaJ Qj8 QCs Qtn QbCX QR3 Qet Qqx Qh7 QgA QfN QoN QbP QwG Qfb Qb3 Qkm Qnr QJa QJe QII QK3 QqB Qdy Qbc QKy Qa6 QlJ Qa1 Qgw QXS Q0Q Q1a Qacr QQ8 Qzm.

Import BBPc QAt Qzm Qtn Qj8.
Import QUf QCi Qcz QcO.

Import QrY QbPz.
Import BBJump QbQ0 QCs.
Import BBSwap QbQ1.
Import Qr8 QbQ2 Qi5 Qsa QbQ3 Qsb QbQ4 QiR Qqk QbQ5 QbQ6 QbQ7 QUM Qlx QCZ QE0 QTj QoC Q0m.

Import QKL QagK QaqN Quh QaqP QadP QadO Qa9R.



Import QxW QV9 QVu QIu QGi QBl QpC QPs QI8 Qwf Qxq.

Import QIg QNf Qcv QiY QjX QfM QcT Qk8 QWp QbRD QCt QbRE Qcn QBK QyA Qh9 Qix Qnm QlQ Qdn QbC QaY QaM QDk QEW QaK8 QEX QXJ QfW Quj Qiy Ql9 Qjy Qyn QkN.

Import QX0 Qk4 QQt QFo Qgp.

Import Q1G Qnc.

Import Q3j Q0P QQk Q2W QOF Q3G Q2a QbK QYn QX3.


Import QBu Qwr Qsg QxS QGE Qvf Qfa Qta QBW QBX QFt QGd QjQ Qye QiN Qdh.

Import QGx QIs QzB Qxi QqN QdO.


Import Qcy QwJ QqR QcP QDY QnV QjH Q0s QMH Q2P QJA QKS Q3q QTe Qnu Q4a QaS Qmy QYO Q3T Qyy QZ4 Q4l QYC QLE QTJ QDa QLI Qf0 Q2f.

Import QdH QQC QSo Qmw QUU QU7 QSy QVb QSp QAC QA5 QtM Qi8 Qqi QBk QoN QgA Qqx QAY QuA Q8x.


Import QwT Qma Qj6 Qji QcO Qro QW4 QYE QAf Qh7 Qkn Qqm QKE Qrv Qzj QqV QayX QaMf QTG QWx QTp QakF QRK QOe QwB QQ5 QQF QC0 QDz QSR Q93 QS2 Qkk Qsk Qwk.

Import QWN Qy3 QbDZ QbbO QvS QbNi QbrY Qbfr QbiB QU2 QUD QRh QBM QbrZ QyU QBj Q87 Qbro.

Import Q5o Q6B QEk Qb9z Qb9w QzA QAw Q9f QRG Q2e QPV Qy0 QsJ QiP Q9K Q4n Qy8 QbQf QLD Qbi Qe7 QLn QkP Qi4 Qdg Qt4 Qvr Qc4 QjT QbB Qkt QPH QAu Qru Qjk Qiv QmG QDr QzR Q1K Qxf Qke QqH QXV Q6W Qr2 QwP QwH QMa QWY QCN Qgw Qj8 Qff QtZ QbP Qu5 QVE QwN.
Import Q3H BBCopy.
Import QSW Qyx Qyr QWE QQZ Qqn Qkw.

Import Qpm Qnk QcA QgL Q6P Qsu QpW Qsz QeI Qgr QaI Qmc QkE Qas QWR QgF Qjl Qfb Qid QjA Qb3 Qkb QdX Q1p QGL QIQ QVN QMM Q3y QfY Qn2.
Import QnY BBPc Q6Y Q60 QpS QnH Qx9 QQT Q1q QAt Qcu QuP QpI Qil Qe4 QoP Qjj QSX QOl QWf Q7c.
Import Qbrl Qw1 QkR Q8V QVd Qwg QbQJ Qa9e Qbrd Qyg Q2t QA9 Qbre Qd9 QbY Qjv Qwj QF9 QFR.

Import QbO Qbv Qai QbH QmA QYB QgV QjW Qde QNo QgS QY8 Qco Qjw Qgj Qc6 Qdp Qjn QZl Qdb QA4 QvJ QmW QcI Qzo Qaj Qau Q0t Qpx Qi1 Qfc Qvn Qeh Qmb QNE QJ7 QyC QnP Q0e Q5p QdG Qdk Qrq QSU QbQ QPJ QrA QTh QTk QE7 Qf8 QEg Q15 Qfu Qaab Qky QbD Qbl QL8 Qn4 QiB QgB QO8 QZX QtT QBJ Qbo Qo0 QdI Qabv QcN QeT QVW QcC Qqr Qlt QhR QgD Qdz Qa5 QaW Qb2 Qaq QAn Q63 Qcp QhE Qacw QeP Qbj QkB QDO Qd3 QFZ QBF QaK Qpe Q7V QN5 QUw QdT QRn QaG.

Import Qcd5 Qb8W Qcd6 QOt Qb8V QbQI Ql5 Q7R Q6z QHJ Q2g Qan Qbfw Qbrq Qbrf Qbrg Qt7.

Import QpO QJB QcK.

Import Qbra Qbrb Qbfs Q83 Qbi9 QUF Q99 QbR QfN QbM Qn5 QJN QbQt QOb Qb9q QUL QcZa QcZb QeN Qba Qgn Qd8 QcZZ QcZe Qm0 QvX Qrj Qxx QRa Qpd Qcg QwY QUs QbbN Qbrp Qbrc QcZf Qbft QcQd QbT QbQ8 Q7a Q5J Qb6 QHg Qqp Qb8 QcZ QcZc QcQ3 Qkm Q7b QcQR QcQU Q82 QcQ4 Q3a Qaz Qct Qfv QRv Qkz QaQ Q4A QjD QQO Q8s QZq QdW QeA Qeu QfF QvN QRb Qce Qxp QiA Qoa QOQ Q75 QdP QhT QpP Qxw QRM QQz QGX QEz Qoy QaC QkU Qar QaH QP6 Qb5C Q94 QOX QgM QX4 Q5c Qbz Q9J Qb5D Qb5E QAs QOz QcX QaN QbDB Qci Q6n Q8R Qpt QjB QaP Q5R QzP Qi3 Qjq.
Import QcW ProtectedGlobal.
Import QdB Qf4 Qkr QkD QdL Qe2 Qa8 QeZ Qlu Qj7 Qd4.
Import Qui Qgl QjR QkW QkF Qa3 Qkf QpU Qda Que RunInvCont Qon Qum Qh2 Qtb.
Import SiteEm QrI Qsq Qiq Qkh QkS Qmr Qax Qdv Qs1 PlacedSites QmC QoO HandlerFam3 QqS QsG Qrw CoreSites2 Qsi QsV QqJ Qox QhY Qsy Qss Qe8 Qav Qaw QbJ QcH Qbx Qa2 Qs4 QoS QnL Qr1 Qii QeV QhL Qbg QsQ QsM Qhw Qr5 Qrc Qig QeY QrF QsU Qc0 QlI Qa6 Qel QnA Qoo Qki QtA Qsw QfE Qex Qa1 QaO QoL Qti Ql4 QhP Qbc Qs8 QsE Qs0 QmZ CoreSites3 QqL Qbu QdZ Qsc.
Import QG QT QN QQ QbF QY Qe3 QdQ Qr6 QaF Qb7 QaL QJ Qaf Qi2 Qbe Qcm Qat QaE Qa4 QbZ Qbn QnO QGe Qac QaB Qay Qam QU QaA Qnr QaJ QiV QeF Qap QZ Qps Qb4 QaX Qjo QaD QIC Qag Qbm Qeo QIe Qd1 Qwb QoR Qaa QhB QmT Qa0 Qh0 Qep QLZ Qpk QwR Qak Q74 Qrb Qah Qe6 QaZ Qcx QaU QAM QmO QcJ QiI QaR Qbp Qad Qae QaV QbI Qb5A Q7s Q0K QPh QbU QbX Qhz Qnf QlW QcR QMu Q5Z Q9o QP1 QoA Qab Qao Qbw Qbq Qk1 Qbh.

Import QOz QbAW QbQR Q7T Q7y QAs QbAX Q78 Q9e QMu QhT QRb.

Import QbQS QQF QPh.


Import QSR QDz QBj Qd8 Qqg QQ5 QE9 Ql3 QiY QfO Qcq QaS QHY.

Import QkF QcW QdB Qlu Qf4 QjR QeF Qkf Qj7 QkW Qd4 QiV.
Import Qui QpU Que RunInvCont.
Import Qon Qum Qh2 Qtb.




Import QEO QBy QbO QFj Qdx QcG QcY Qcs Qft QHz QDR QG4 QHm Qxz QHt QHX Qy9 QxK Qzs Qgj Qc6 QBb QfI Qgx QbV Qjw QDV QCL QC5 QDs Qyp Qu9 Qbf QvJ Qvn Qe0 QaM Qva Qbl Qt1 Qdp Qih QdN Qsh Qfh QzJ QmW QcB QC8 Qeq QEj Qq2 QfW Qdu QfC QEd QDC QbE QgN QgV Qxo QwF QDm QcU QlE QG7 QE8 QHf QsS QyZ QC3 Qh8 QD4 QEx QGM Qdt Qgw QsK QoV Qpr QkY QbZ Qmp Qd9 QAm Qwg Qyl Quh Qyq QDM Qnc QrR Qr4 QAD QEB QDN QER Qgp QD3 QvU.
Import QAH QB3 QEC QF4 QGo LowCells QGr QGs QF5 QF8 QiU.
Import QFE QGF QFy Qi1 QAW QG3 Qdi QeB QHH QHA QGC QGG Qpx QmI QzX QHW QHV Qc1 QeR Qb1 Qaz QgZ Qfd Qkd QgB QGH QES Qcw Qu3 Qem Qhv Qca Qbk QrW Qrr QAx QBS Qs7 Qqd QDG QEZ Qez Qsr Qsd Qd7 QdV Qdf Qh5 Qe9 QAa Qeb QCU QiL Quw QBV QnR QiM QCr Qwk QCQ Qb2 QHF Qgo QfD Qg5 QgX QaN Qco Qf2 Qdb Qfs Qf1 Qa7 QcT QbQ QdS QeK Qek Qdm Qc8 QcE Qfz QeL Qfq Qf6 QdR Qf9 QcS QeD Qg8 Qgi Qg2 QgQ Qgc Qhe QfX Qhg QgW Qhi Qhb QgY Qhj Qha Qgz QgJ QeU QfS Qhp Qhr Qhf Qhn QhC Qhx Qhy Qge Qfg QhD Qht Qg4 QhG Qho Qg3 QgR QgU Qbr Qch Qea QhJ Qb0 Qhk Qgt QhW Qb5 QhO Qd6 Qhc QhS Qg9 QhU QhX QhM QeQ Qfr Qcr QhK Qdw Qdq Qev Qfx Qfe Qes Qf3 QbA Qdc Qdz Qa5 QfL QhZ QfZ Qgm QcF Qkc QfQ Qf7 Qgg Qj0 QgK QlK QdE QuS QHG QnS QG9 Qv2 Qh3 QHE QIh QIx QIa QJq QJX QIO QJw QJy QJY QJz QJ9 Qnd QKk QJx QJW QJ3 Qmi QJi QJh QJV QiT Qiw QbK Qkg Qcz QH9 QeS QnF Qim Qdo Qgh QlM Qh6 Qj9 Qna QiQ Qnj Qh1 QnC QlY Qk9 Qli Qei QbW Qip QeJ Qhu Qm3 Qk7 QoE Qnb QfR Qdl QnD QpE Qp9 QdY Qn3 Ql8 Qjm Qfu Qo5 QoZ Qoj QpY QpX QqI Qp0 Qp6 Qp2 QjG Qqq Qpg QmB Qfw Qp5 Qpi Qjr QnG Qot QpZ Qo1 QlX QoD Qrl Qo7 Qrd QrD QrE QrO Qqz Qoc Qj2 QjX QmN Qla Qlm QyX QjW Qw0 QxT QfM Qyu QxD QyY QzN QAr QIm QIt QID QkQ QIv QI4 QJ4 Qi2 QJE QKi Qb7 QgH Qfa Qc5 QcI QlR Qfk Qhq Qm2 Qoz QoJ QiS Qdd QmJ QkH Qfl Qqw Qpy QAo QpM QpH QqF QiB QvI Qud Qe6 QuJ QrA QKA QKt QJP QzV QzL QKa QKj QI6 QIy Qp8 QKb Qgq Qyi Qul QKB QJF QIY QH2 QHO QHb QGn QHx Qtw Qow QFA QBt QA7 QHN QcD Qx3 QJD Qg1 QnN Qy7 Qnn QB0 QGg QJf QJK Qwf Qxq Qxa QE3 QIL Qey QdJ Qjp QKC Qjb QgT Qlf QgS QlC Qml Qmm Qi9 QfK QcN Qjn Qgf QiO QhN QfB Qmj Qib QlV Qms QeT Qg0 Qku QlO Qmu Qmv Ql0 Qfj Qgb QdA Qm9 QkV QgP Qjx Ql1 QmX Qlp QjO Qlj Qjc Qio Qn9 QpT Qnq Qmn Qv6 QlA Qvy Qlb QrM QAK QDp QDD QDE QDL QDc QDd QKF.

Import Qx8 Qxt QwX QuC QFU QKN QKu Qqh Qor QqD QKl QE2 QGc QKc QKU QxC QH4 Qos QCc QFV QGI QHn Qm6 Qvq QDt.
Import QdW QqB Qwz QAO QJr QIo RmdEffect ShaEffect.
Import QKV QKO QJv Qpn Qrs QwS QcQ Quu QBT QFq QE4 Qpl QJo QKm Qql QCl Qu2 QFv QrZ Qtf QFf QFw QJZ QHP QJM QFl QKn QJL QKo QFO QKH QIB QvN QHl QKG QzC QKs QJ1 QKW QzP QKR QKX QJH QK7 QEI QLc QKY Qkq Qdj QoT QsT Qm4 QdM Qlw Qej Qec Qqu.

Import QAE QiZ QdI QjV.

Import Qcb Qpc Qan QrX QEy QKZ Qbd QGW QGa QAT Qb8 Qbv QIz Qa8 Qby QaC QJI QBM QFG QKp QFg QBn QuD Qte Qzw Qun.
Import Qvz QB8 QnW FirstDirectRows QvB Qmy Qar QgD.
Import QNp QIV QMO QHy Qds QKh QJ2 QKz QiH QIN Qw2 QEE Qas QaA QbG Qcl Qbs Qbj QaR Qb9 Qcp QLV QJG Qbo QfV QiX QFk QGV QD0 QeE Qa9 QAS QMw QwK QC6 QMK QzW QHk Qyw Qnw Qaq QMX QGp QOi Qbb QaH QeP QjI QFX QK4 QFp QHU QpK.


Import QMz QOc Qbt QOC QOW QLH QJO QIE QzD QHZ QNN QPf QHI QOx Ql2 QML QgO Qpq QOy QPg QH3 Qth QOH QlP QoX Qkk QP0 QPm QO7 QO2 QtN Qd2 QaQ QcC QaW Qub QP5 QAZ QKv QsF Qd5 QQr QCF QED QDy QQy Qjh QNw QkU Qxw QRM Q7x QSD QQz Qbw QcR QdP Qe2 QOQ Qbp Qhz QGi QBl QkD Q5G Qkr Qgl Qeo QGX QdL QbU Qbm QdQ Qi3 Qjq.


Import Qgv Qll Qa3 QaK Qc7 Q9H Qog Ql6 QD1 Quy Q8f QeX Qx0 QakU QmG QaDM QcK QcX QC0 Q6I QTG QbE5 QbQV Qo2.
Import SiteEm QrI Qsq Qiq Qkh QkS Qmr Qdv Qs1 PlacedSites QmC HandlerFam3 QqS QsG Qrw CoreSites2 Qsi QsV Qnf QqJ Qox QhY Qsy Qss Qe8 Qav Qaw Qbx Qs4 QoS QnL Qr1 Qii QeV QhL Qbg QsQ QsM Qhw Qr5 Qrc Qig QeY QrF QsU QlI Qa6 Qel QnA Qoo Qki QtA Qsw QfE Qex QoL Qti Ql4 QhP Qbc Qs8 QsE Qs0 QmZ CoreSites3 QaZ QaB QqL QdZ Qsc QlW QyN QyS QcH QoO Qoa QiA Qxu QCw QqO QgC.
Import QvP QFd Qt9 QBe QDH QET LinDom LinRel QEc Qfo QzZ QFe.
Import QbQU QA8.
Import QOe QP6 QvX QpO Qa2 QbQD QcA Qc0 ProtectedGlobal.
Import QaO QWp QIg QbM QbQW QbQX QbQY QbQZ QbQG QbQa QbQb QAA QwB QbQc QbQd QFZ Qrj QbJ QbQe QbQg Qm0 Qy0 QPV QbQh Qzj QbQT Qk8 QIK QdH QdX QIf Qrb Qwb Qtn QaI Qk3 Qck QaT QcP QbH Qr7 Qax QQe QdO QQI QhE QAR.

Import QDO Qeu QfF QdT.

Import Qde Qcn QrV Qau.



Import Q8g Qbh Qbq QOt QHJ Qad Q5u Q6J QbLy QbK4 QbQi QXJ QbQk QaV QbQl QbQn Q29 QuU Qnm Qab QaJ Qdn QbC Qaj QpG Qqc Qah Qce QkB QQa QyA QaJs QlQ QU Qvg.

Import QbN Qpe Qdy QLa Qcv QK5 QpJ Qxp QLT QmA Qao Qph Qky QbD QLN QdU QxI Qam QxO Qgu Qag QEW QOa QbF.

Import Qpt Qbu QbX Qrg QDk Qkn QSx QCI QadJ QaU Qji QbI Qay Qdh Qac QaD QbL QeZ Qd1 QnV Qjo Qep Qps Qy8 Qb4 Qat QaE QoR QLZ Qa0 QaY Qix QNZ QmT Qh0 QhB QIe QT QY6 QlH QqE Qwe Qkw QBF Qaf QaMd Qxx QbQo QN5 QWN QQ Qbi QaP Qak QaG QqA QyU QjB Qci Qzu Qcx QHh QwW QtB Qa1 QL0 Quj Qda QLS Qbz Qj6 Q0m QcO Qcm QiN QAY QwT Q3k QbKl QjD QRn Q6B Qcd7 Qcd8 Qbn Qh7 QZ QbP Qqi Qjv Qgn Qi8 QbrF Qnp Qga QcZ Qyn QbrG Qqp Qap Qae Qb3 Qqx Qcg QfA Qdg QY QgA Qc4 QaX Qbe QbY QaF QbB Qa4 QaL QJ Qba QbrH Qr9 Q5o QJR Qw1 Q4O QeC QuT QAi Q0n Qai Qer Qew QdK Qaa QN QZr QwO QBQ QjM QG Qil QlU.

Import QrL Qah QbZ Qda Qci QdO Qd9 Qce Qjt QlN QjU QmU QqQ Qiy QoB Qq5 QbI QaU QbT Qns Qdk Qk1 Qbn QgI Qpo Qer Qj4 QdG QpQ Qew QqT Qeh Qj3 Qaf QdK Ql9 Qiu Qb7 QmD Qcy Qd8 QkT Qp3 QlL Qgy Qjy Qq0 Qam Qay QjH Qe7 Qk0 Qjj QtI Qs2 Qua QjM QvK Qu7 QpI Qil Quk Qvh Qvc QtU QvM QvO QvR Qrt QaM Qaz Qrf Qtq QsA Qtg QaC Qtp Qtu QsY Qsf Qtk QT QoP Qtj.

Import Qtt.

Import QU Qar QG QN QaL QJ QaX Qbm Qbe Qnt QbM Qav Qcz QcO Qaa QlT Qo3 Qid Qlc QdH QaF Qb3 QkM Qd3 QY QaJ QZ Qac Qab Qi7 QiR Qnz Qlx QdL QgF Qcg QdB Qng QpA Qad Qme Qrn Qbj QoC Qpz Qan QrK Qi4 QiF QfY Qba Qqj Qfv Qse Qcu Qok QbB Qcm Qc4 Qat QaE Qa4 Qb4 Qak Qi5 Qju Qne QcL Qcd QcE Qbk Qa9 QaB Qmz QcQ Qdm QaT Qkv QfV Qtd Qaj Qau QQ Qai Qdg QjL Qn2 Qnp Qga Qhl.
Import QrQ Qe4 QtJ QoF QnX QhA QoI BBPc QrY BBJump BBSwap Qr8 Qsa Qsb Qrv Qqk BBCopy QqV QfA Qff Qcf Qh9 QkA QkR QvY QvZ.
Import Qjk QBQ Q1r.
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
Import Qk0 QkN QmY QuT QvQ QjC Qt4 Qvr Qb5f QAi QPB QeA QjT Qcn QjS QjJ Qyb QwL Qis QwO QjM Qxl Qru Qwo Qnh QuP Qil Q7j QCV Qri Qcdg QQE QCy QNU.



Import QcJU QcJN Qcdq Qcdi QyG.


Import Qjk QJl Q1r QrQ QhA Qw1 Q52 Qcnx Qcny Qcnz Qco0 Qwi Qco1 Qco2 QkR Qcnw Q4O Qco3 QH0 QJt.

Import QcYW QbM Qpu QPH Qfn QaA QeC QfY QiF Qb8 QhB QdC Qh0 QaJ QaX Qbe QoH Qa4 Qcm Qcu Qer Qew QdK QtQ QuG Qov Qjf Qso QqW QuQ Qu8 QkC Qcy QaR Qct QtO Qe4 Qsv Qq6 QrS QrT QfA QcQ1 Q7h Qzg QHC Qs6 Qid QcQt Q5n Qiv QiN Qjv Qdg Qkm QaE QlZ QoN QbP Qba QnY Qat Qc4 QMk QoM QLB QsR Qv0 QdD Q2S Qmq Qra QcVg QV6 Q2A Qp7 Qwy Qd0 Qlg QMf QbG Qd1 QcZF QbY QcVE Qtx QZH QeN Qj6 Qcx Qix QoR Qv8 QlD QrG Qm7 Qia QrH.
Import BBCopy.
Import Qe7 Qr3 Qlq QuV QrB QjL Qga Qhl QbB QaI Qrz QqX Qvj QuK Qvi QpS QuH QrU Qr9 Qvm QcO Qkt QkO Qv5 Qv1 Qwa QuI Quv Qur Qut QCM Qant Q49 Q6L Qie Qj1 QkK QcJ QhQ QL2 Q9g Qgx Qcd4.


Import QRr QLh QbXE QcBo Qc2u QbWY Qcd9 QIW QpN Qug Qca QcHC QZQ QpR QqU QWP Qaz QcHF QcHJ QSE Qlr Q9a Q6O Qc2t Q4B QFP QcH7 QlU Qcdr QiK QHa Qzk Qcdv Qcdu QXF Qcf Q9Y Q7z QcC1 QUA.

Import QcoV Qt2 Q5x Qcgg QcpF.

Import Qm8 QT9 QcoG Q53 Q6R QcoH QcoI QcoJ QkG.
Import QbO Qco Qjw QEt QhV Q0u QUc Qeu Q0g QBU QzS QLL Qu3 QZC Q0v QS1 Q0w QN1 Qhv QWw Q0z QdT QAz QfZ QcF Qwm QoK QRp Qb2 QiM Qeb QJc Qsm Qno QXT QnR QUr QX5 QiL Qcw Qf7 Qgg QW1 QYp QX6 Qxb QLb Q0h Qvp Qag QTs QI5 QZY QWG Qkp QC9 QUi QVl Qgo QfD Qg5 QgX QaN Qeq QcG Qe0 Qfh QcU Qdu Qbv QdN Qdx QcY ProtectedGlobal Qf2 QbE QbH QfC Qak QbC Qfs Qf1 Qdi QeB Qbx QaY Qa7 Qao QbN QcT Qey Qd2 Qdp Qc6 QeK QcC Qek Qaw Qdm Qc8 QcE Qfz QeL Qfq Qf6 QdR Qf9 QcS Qg8 Qgi Qg2 QgQ Qgc Qhe QfX Qhg QgW Qhi Qhb QgY Qhj Qha Qgz QgJ QeU QfS Qhp Qhr Qhf Qhn Qcq Qav QhC Qhx Qhy Qge Qfg QhD Qht QcQ Qg4 QdJ QhG Qho Qg3 QgR QgU Qbr Qch QhJ Qhk Qgt QhW Qb5 QhO Qhc QhS Qg9 QhU QhX QhM Qfr QhK Qfx Qfe QeR Qes Qf3 Qdz QfL QhZ Qkc QfQ Qcv Qdy Qj0 QkZ Qbc QgG QkI QnQ Q0A Q07 Q1D Q2s QGu Qpf QOv QNV QmL QEv QyQ Qtc Qj5 QbR Qf0 Q2h QaD QcD QaP QbJ QaG QgT Qfl Qdd QaK Qbi Qlf QgV QgS QfW QlC Qml Qmm Qi9 QfK QcN Qdj QdM QlE Qih Qjn Qgf QiO QhN QfB Qmj Qib Qdo QlV Qms QeT Qg0 Qku QlO Qmu Qmv Ql0 Qfj Qgb QdA Qec Qm9 Qej QkV QgP Qjx Ql1 QmX Qlp QjO Qlj Qjc Qio Qn9 QpT Qnq Qmn QA2 Qlb Qzz QsC Qww Q2w QiH.

Import Qby Qa1 QaT Qaj Qau QaB.


Import QgB.

Import QcB.

Import QeE QGN.



Import QRg QYF Qds QZM QZB Qrr QS0 Q0k QWd QLG Q0l Qtf QZZ QY9 QRu.

Import Q0N.

Import QVP QVI QZR QMJ Q00 Q0M Qh8 Q1n QVr QeQ Qwt Qam QcH Qab QaM QaV QeD Qd6 Qdf QqK Qac QPl Qbo Qdb Qbl Qdq Qlz QgE Qbt QaO QuB QT Qah QU Qcc Qan QQ Qaf QJ QN QdS QjY Qay QDi Qas Qaq Qdc Qb1 QaW Qbd Qbb QaH QgO QaC Qcr QY QZ QbV Qar QG Qaa Qcd QcL QhF QV5 QoG Qad Qai QaQ Qq4 QbQ QdE QIZ Qax Qa9 QbA Qol Qcl Qbs Qjb Qae Qm1 Qwh Qqe QaS Qcs QCh Qvb Q1o Q1E QlK Qbk Q0B Qez QrN QPi QYj Q0C QeP QjI Qbj Qdv QXG Qvw Qcj QfT QmQ QlG QdV Qe9 Qh5 Qd7 Qb9 Qee Q1H Qgm QP2 QQV Q1i QU9 Qg6 QOY QQh QFY QX8 Q3d Q3A Q34 QCv QtY Q4d Qrx Qje QwD QeW QcM Qnl QkX Qem Qa5 Qre Qic QSG Qcdz Qoi Qq8 QLx QnJ QeG QZE QaL QaF.

Import QtL Qcom Qc5U Qkx QTM QRd QMx QxN Qev QLW Qdw QIb QIM Qpp QM0 Qc1 Qb0 Qrm QmK Qea QTl Qv9 QcoN Qb1L QCA QfP QNh QcoO Q1j QQ3 Qcos Qvs QcpG.

Import QSG Qcox Qcoy QaC Qcr QG QJ QN QT QU QQ Qab Qaa Qau Qaj Qbl Qaf Qai QcH QaM Qam Qdq Qb0 Qrm QmK Qc1 Qcc Qwt QEV Qou QY Qad Qae QeD Qax Qv9 QiK Qcot Qcou QH8.


Import QjY QEV Qwt QuB QIM Q2j Qcoq Qeq Qe0 Qfh QcU Qdu QdN Qa9 Qf2 QbH QfC Qa1 QbC Qf1 Qdi QeB Qbx Qa7 Qd2 Qdp Qc6 Qaw Qak Qdm Qc8 QcE Qfz QeL QbE Qfq Qf6 Qf9 Qbl QcS Qag Qge QaY Q7I Qgt QeD Qdw Qdq QaYE QPl Qc1 QaYK QaNR QaYb QmK.

Import QaYd Qc2N.

Import Qc2h.

Import Qc2j QaZH Qc2b QaZJ Qhc QaXx Qbf Qc2g Qc2e.

Import Qaaf QcK QaD Q0c Qc2R Qou QH8 Qc2O Qc2T Qc2S Qc2V Qc2X Qc2l Qc2r QuX Qc2k QSG.


Import Qfs Qgx Qbk QaT.

Import QlS Qcp QY Qbj QjI QeP Qa5.

Import QbOV Qb1 QcR Qem Qaz Qkp QaO QU QaV Qdb Qay QbV Qaj QRp QS0 QeQ QDi Qjw QVr QbPG QbPH QfQ QfM Qsh Qbv QbX Qbu Qcv Qcs Qqh Qor QqD Qao Qla Qlm Qax Qaa QvE QMm QiO QyH QqZ Qql Qj2 QcT QFN Qam Qcb Ql3 QcY Qey Qgc QdR Qow QcG Qdx QiY Qgi QbOW Qang QsH QvQ Qcq Qft QfO QbN QanZ QanY QUg Qdf QbR Qje QdV Qd7 Qmt Qre Qcr QNB QF7 QmP QJ QaM Qac Qek QaK QQ QG QN QT Qaf Qab Qae Qdv Qby Qd6 QaS Qq4 QkZ QMB Qbb Qbd QbQ QaQ QaI QkI Qg6 Qcu5 Qcu7 QcsF QcGy Q9Y QMY Qc5U Q6O Qcc Qnl Qic Qas Qad QbOX QdGJ QdGM Qc2m Qds Qfd Qasa QaB QNO Q9g QnS QaC QNh Qc2i Qcos QQ3 Qcor QdD QCA QdGR QdGS Qcty QcuB QcuC QdG4 QdG6 QdG7 QdG8 QdGI.
Import QiK Qcov Qv9 Qcot Qb5 Qev QhV Qco QbO Qaq QZ Qan QdE QcB QlK ProtectedGlobal Q3Q Qjb Qh8.
Import QcoN Qb1L Qc2s Qc2W Qc2f Qa2 QcpG QtL Q1j Qrm QWh QUC QCv Qvs Qkx QuY QTl Qlr QdGN QdG2 QdGT Qav Qcz Qai Qkh Qau QeA QaN QtS QOJ QanM QanX Qeu QanP QanN QanO QanS QjS QanT QanR QuS Qana QaH QdGL QdGP QdGQ QdGU QdGV QdGd QdGO Qah QdHQ QdHA QdHW QdHU QdIS.


Import QdIW QdNf QdNg QdLp QsD QdNh Qa5j QdDH QaqI QsH Qas QaI QnM Qb8p QlS QaS QIZ Qan1 QaoO QaqC Qg6 QanR Qaku Qao2.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Local Abbreviation replay:=(Yh guestFn_compute_state_root).
Local Abbreviation listbody:=(Yh guestFn_build_block_access_list_rlp).
Local Abbreviation S:=(state 64 HostMemory.HostMemory).

 
Definition table_limit:=4194301.
Example table_limit_checked:YDJ 20=table_limit.
Proof. vm_compute;reflexivity. Qed.
Lemma capacity_mono stride:20<=stride ->YDJ stride<=table_limit.
Proof.
intros W;rewrite<-table_limit_checked;unfold YDJ.
apply N.sub_le_mono_r,N.div_le_compat_l;lia.
Qed.
 
Import QsT Qdz.
Definition Ylhh:N:=2097150.
Lemma instance_limit {F}(s:state 64 F)hp r:mapped s ->Ybe s hp r ->
exists pos,Yan s(Yx r)24 pos/\w2n pos<=Ylhh.
Proof.
intros M R.
destruct R as(_&Key&_&_&_&_&_&_&pos&next&live&slots&Lay&_&_&Bal&Bound&_).
pose proof(Yatl _ _ _ _ _ _ _ _ _ M Lay)as(Cap&_).
pose proof(proj1(proj2(proj2(proj2(proj2 Lay)))))as Wide.
assert(W:20<=table_stride r).
{ unfold Yky in Key;lia. }
pose proof(capacity_mono(table_stride r)W)as Width.
exists pos;split;[apply Lay|].
unfold Ytz in Bal;unfold Ylhh,table_limit in*.
destruct(w2n pos=?0)eqn:Z;[apply N.eqb_eq in Z|];lia.
Qed.
Lemma instance_room {F}(s:state 64 F)hp r:Ybe s hp r ->w2n(Yx r)+88<=w2n hp.
Proof. intros(_&_&_&_&_&_&_&Top&pos&nx&live&slots& ((Tn&No&Eo) &Tk&Kn&_) &_);unfold YcZ in*;lia. Qed.

Section Replay.
Context {F:Type}.
 
Theorem replay_is_quiet(start en:state 64 F)cache upper bs storage ws lo hi:
mapped start ->base_addr start=n2w 2701131776 ->(forall key,List.In key YzD ->YhL start key) ->
YD QG.entry_call start 0 ->YC QG.entry_call start 0 ->YgD start ->
reached QG.entry_call start replay en ->Yo en cache ->aligned 3 cache ->w2n cache<=w2n Yz ->
Ya en(strlit "out")upper ->YNJ en(strlit "out")32(w2n upper) ->w2n upper+32<=w2n cache ->Y2q start en upper ws lo hi bs storage ->
Ykoo en upper hi.
Proof.
intros M B Constants P Pw Sites En H Al Cap External Placed Gap(_&Low&Sp&Hi&Older&Ws&Layout&Bs&BsFit& (top&row&Hp&Slot&Row&Size) &Sw&Ready&Width&Floor).
unfold Yo in H,Hp;rewrite H in Hp;injection Hp as<-.
destruct(evaluate(replay,en))as[res fin]eqn:Whole.
intros q caller D E Path.
destruct(Ydys start en fin caller cache upper bs row storage ws lo hi q res upper M B Constants P Pw En Whole H Al Cap Row Size Bs Slot ltac:(lia)Sw ltac:(lia)Ready Width Layout Floor ltac:(lia)Sites Hi ltac:(lia)ltac:(lia)Low ltac:(lia)Ws External Gap Placed D E Path)as(r&_&_&Q).
exact Q.
Qed.
End Replay.

Example YTd:keeps_key(strlit "bs")Ydj list_site=true/\keeps_key(strlit "ws")Ydj YaV=true/\
keeps_key(strlit "bs")Ydj YaV=true.
Proof. vm_compute;repeat split;reflexivity. Qed.
Theorem root_counts_at_entry input ctxt s0 k:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
Yjnp start(1+1) ->YgD start ->
(forall b,reached QG.entry_call start YaV b ->YlC YaV b(YiN start)YduY) ->
forall en,reached QG.entry_call start replay en ->1<=clock en ->Y53 replay en Ylhh.
Proof.
intros D start Arch Pairs Frames en Re Cut.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YR guestAst _ s0 D)).
pose proof(Yae _ _ _ D)as Base.
destruct(YgW start M Base(YgY _(proj1 M)Pairs))as(U&P).
pose proof(path_mapped _ _ _ _ M Re)as Men.
 
destruct(Ydtn start en(proj1 M)Re)as(e&site&caller&args&ls&rt&Block&At&Here&Enter&Een).
destruct(Ydtj e caller site args(path_mapped _ _ _ _ M Block)At Here)as(b&sys&before0&Beacon&Rs&Prefix0&End0).
pose proof(Yn _ _ _ _ _ _ Block Beacon)as Rb.
pose proof(path_mapped _ _ _ _ M Rb)as Mb.
assert(L:lreach YaV b site caller)by exact(ProofBatch0064.QamL.lreach_compose _ _ _ _ _ _(YCp _ _ _ _ _ Prefix0)End0).
destruct before_root_checked as(Mark1&Mark2&Checked&Phrase).
destruct(Yyh list_mark(strlit "compute_state_root")YaV list_site b caller site args Mark1 L Here)as(y&PathY&Ly).
pose proof(YCp _ _ _ _ _ PathY)as Lb.
pose proof(Yn _ _ _ _ _ _ Rb(Yac _ _ _ _ Lb))as Ry.
pose proof(path_mapped _ _ _ _ M Ry)as My.
assert(Alive:1<=clock caller).
{ destruct Enter as(vs&_&_&A);lia. }
assert(Tc:1+1<=clock caller)by(rewrite Een in Cut;change(1<=clock caller-1)in Cut;lia).
assert(Ty:1+1<=clock y)by(pose proof(YaE _ _ _ _(Yac _ _ _ _ Ly));lia).
 
destruct(Ydz1 input ctxt s0 k en D Re U P Frames)
as(ws&lo&hi&bs&storage&upper&cache&H&Al&Lim&Out&Placed&Gap&Layout).
pose proof Layout as(F1&F2&F3&F4&F5&Ws&F7&Bs&F9& (hc&row&Hc&Slot72&Row&Size) &Sw&Ready&Width&Floor).
assert(hc=cache)by(unfold Yo in Hc,H;rewrite Hc in H;injection H as X;exact X);subst hc.
destruct location_keys_checked as(_&_&CBs&_).
assert(BsY:FLOOKUP(globals y)(strlit "bs")=Some(ValWord bs)).
{ rewrite<-Bs,Een;change(FLOOKUP(globals y)(strlit "bs")=FLOOKUP(globals caller)(strlit "bs"));symmetry.
exact(proj2(Yak _ _ CBs _ _ _ _(proj1 My)(proj1 YTd)(Yac _ _ _ _ Ly))). }
 
assert(WsBs:w2n ws+8<=w2n bs).
{ destruct(Yk4B input ctxt s0 k b sys 0 D U P Rb Rs ltac:(lia))as(w0&b0&lo0&hi0&Ws0&Bs0&Room&_).
assert(E1:FLOOKUP(globals en)(strlit "ws")=FLOOKUP(globals b)(strlit "ws")).
{ rewrite Een;exact(proj2(Yak _ _ QdIS.witness_name_kept_here _ _ _ _(proj1 Mb)(proj1(proj2 YTd))(Yac _ _ _ _ L))). }
assert(E2:FLOOKUP(globals en)(strlit "bs")=FLOOKUP(globals b)(strlit "bs")).
{ rewrite Een;exact(proj2(Yak _ _ CBs _ _ _ _(proj1 Mb)(proj2(proj2 YTd))(Yac _ _ _ _ L))). }
rewrite Ws,Ws0 in E1;injection E1 as ->;rewrite Bs,Bs0 in E2;injection E2 as ->;lia. }
 
destruct(Yyh Ydth(strlit "compute_state_root")list_site Ydti y caller site args Mark2 Ly Here)as(before&Path&End).
pose proof(Yn _ _ _ _ _ _ Ry(Yac _ _ _ _(YCp _ _ _ _ _ Path)))as Rbefore.
pose proof(path_mapped _ _ _ _ M Rbefore)as Mbefore.
assert(Entered:exists ll lt,QJ.entry_call y(strlit "build_block_access_list_rlp")[]listbody ll lt).
{ destruct YkET as(kk&sh&q&Es&_).
destruct(QdG2.lreach_first _ _ _ _ Ly)as[(E&_)|(r&u&Step&_)].
- rewrite E,Es in Here;destruct Here as(Bad&_);discriminate Bad.
- rewrite Es in Step;inversion Step as[| | | | | | |k1 s1 f1 a1 q1 st1 bd ll lt v1 u1 Enter1 _ _ _];subst.
exists ll,lt.
pose proof(QdHW.Y1n y _[]bd ll lt listbody My Enter1 ltac:(vm_compute;do 2 eexists;reflexivity))as ->.
exact Enter1. }
destruct Entered as(ll&lt&Eq0).
pose proof(YbK _ _ _ _ _ _ _ _ _ Ry YkEU Eq0)as Rl.
destruct(Arch y[]ll lt bs Rl Eq0 Ty BsY)as(bo&arr&pl&rows&n&cell&Cat&Room&Reads).
pose proof Cat as(_& (idx&hj&key&log&owner&tab&Hj&_&Jy&_&_&_&LogBo&BoArr&_) &_).
set(low:=n2w(w2n log+YJ):word 64).
assert(Lw:w2n low=w2n log+YJ)by(unfold low;rewrite w2n_n2w;apply N.mod_small;pose proof(w2n_lt bo);lia).
pose proof(Yjnn y bs bo arr pl rows n cell log low Reads Cat Room Jy Lw)as Band.
destruct(Ykoj y bs bo arr pl rows n cell log low Reads Cat Room Jy Lw)as(hp&st&ac&Hy&Ty0&Rst&Rac).
set(J:=spared y bs low arr)in*.
set(P0:=fun s:S=>Ykof s hp bs st ac J).
assert(Frame:forall s t:S,Yl t=Yl s ->P0 s ->P0 t)by(intros s t E;exact(Ykoh s t hp bs st ac J E)).
assert(Calls:YlC list_site y P0 YkES).
{ intros q u f xs body ls1 rt1 Lq Hq Allowed Eq z r Body Own.
unfold YkES in Allowed;apply Bool.orb_true_iff in Allowed as[G|G];apply bool_decide_spec in G;subst f.
- destruct(YkEV y q u xs Lq Hq)as(-> & -> & ->).
assert(Own1:P0 y)by exact(Frame(Yl y)y eq_refl Own).
apply(Frame z(Yl z)eq_refl).
pose proof(QdHW.Y1n y _[]body ls1 rt1 listbody My Eq ltac:(vm_compute;do 2 eexists;reflexivity))as ->.
pose proof(YbK _ _ _ _ _ _ _ _ _ Ry Hq Eq)as Rl1.
exact(Ykom start y z ls1 r bo arr pl rows n bs cell low hp st ac M Base Rl1 Body Cat Band Hy Rst Rac Own1).
- exact(Ydtc list_site y P0 _ q u _ xs body ls1 rt1(proj1 My)
(Ydtz list_site y P0 8(proj1 My))Lq Hq validation_preserves_block_state Eq z r Body Own). }
assert(Before:P0 before).
{ apply(Frame(Yl before)before eq_refl).
refine(Ydte list_site y P0(fun _=>false)Ydth YkES _ _ _ _(proj1 My)_ Calls Path Checked(lr0 _ _)_).
- intros p No;discriminate No.
- exact(Frame y(Yl y)eq_refl Ty0). }
rewrite Phrase in End.
destruct(Ydtm before caller site args replay ls rt Mbefore End Here Enter)
as(upper0&Hp&_&Out0&Heap&Mem&Dom&Byte&Glob&Grow&Cap).
rewrite<-Een in Out0,Heap,Mem,Dom,Byte,Glob.
unfold Ya in Out0,Out;rewrite Out in Out0;injection Out0 as<-.
pose proof Before as((h1&Hh1&Lh1&Lim1) &_).
assert(h1=upper)by(unfold Yo in Hp;rewrite Hh1 in Hp;injection Hp as X;exact X);subst h1.
assert(NotHeap:strlit "bs"<>strlit "heap_ptr")by discriminate.
assert(Ten:Ykof en hp bs st ac J).
{ refine(Ykog before en hp bs st ac J J Dom Byte _(Glob(strlit "bs")NotHeap)_ _ _ _ Before).
- exists(Yab upper(n2w 32));split;[exact Heap|specialize(Grow Lim1);lia].
- intros;now rewrite Mem.
- intros ? ? ? _ _;now rewrite Mem.
- intros ? ? ? _ _;now rewrite Mem.
- intros x Jx;split;[intros ? ? ? _ _;now rewrite Mem|exact Jx]. }
destruct Ten as(_&_&Bs88&Ss&Sa&Os&Oa&Rds&Rda&Values).
assert(Same:Yx st=Yx storage).
{ destruct Ss as(_&A),Sw as(_&B0);unfold Yj in A,B0;rewrite A in B0;injection B0 as X;exact X. }
rewrite Same in Values.
assert(Counted:forall r,w2n bs+80<=w2n(Yx r) ->Ybe en hp r ->Ykon en upper hi Ylhh(Yx r)).
{ intros r Above Rr;split;[lia|split;[pose proof(instance_room en hp r Rr);lia|exact(instance_limit en hp r Men Rr)]]. }
refine(Ykp0 en cache upper hi row storage bs(Yx ac)Ylhh Men H Al Lim(proj1 Row)Bs Slot72 F9 ltac:(lia)Sw Ready Sa
(replay_is_quiet start en cache upper bs storage ws lo hi M Base(YZg input ctxt s0 k D)U P Pairs Re H Al Lim Out Placed Gap Layout)Floor _ _ _).
- rewrite<-Same;exact(Counted st Os Rds).
- exact(Counted ac Oa Rda).
- refine(Ykoc en _ _ _ _ Values);intros v(x& <- &Above&Rx&_);exact(Counted x Above Rx).
Qed.
End QdoN.

Module QdoO.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map alist.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import asm.
Import Qa6G Qli QlY QaN QaP QaD QJ Qh6 QS5 Qdl QU QlM Qh1 QN.
Import Ast.
Import QT QaZ Qay QaP Qc5 Q5L QcS QdU Qaw Qx3.
Import list.
Import Qa6J Qak Qa6H Qa6K Qa6I Qa0 QfR QZ Qa6L QaK Qjr Qa4 Qbf Qa6M Qp4 Qa6N QQ Qa6P Qa6O Qa6Q Qaf Qk9 Qei Qat QaE.
Import finite_map.
Import QN QT Qli Qh1 QlY Qa6M Qa6R Qdl QU Qc9 Qa0Y QO8 QQ QJ Qat Qh6 QaG QaK Qa0 Qa6I Qa6H Qay QaP QfR Qa6L QaFm QaFn QaFo Qqg Qag QS5 QaD QlM QaFp QaFq QDb Q4Z QaFr QaFs QaFv QaFu QaFx QaFw QaFz QaFy QaFt QaG2 Qac Qi0 Qei Qk9 QaE Qa4.
Import FunctionalExtensionality.
Import QaK2 QaK3 QaK4 Qhm Qnj QaDf QaG3 Qa6T QaK1 QaK5 QaG4 Qa7y Qa7z QG QbW QxH QGz QhL QbS QdLR QbL Qc7 QaE.
Import extra.
Open Scope N_scope.
Local Opaque evaluate Yi source_work.
 
Import QdLS.
Theorem Ylhi {F} bound(s:state 64 F)al bl:mapped s ->Ya s(strlit "al")al ->Ya s(strlit "bl")bl ->w2n al<=bound ->
Qc9.YbL s(Yh guestFn_common_prefix_length) (YkUY bound).
Proof.
intros M Al Bl Small;rewrite YkUX.
assert(Bound:Qc9.YbL s
(DecCall(strlit "n")One(strlit "min") [Var Local(strlit "al");Var Local(strlit "bl")]
(Dec(strlit "i")One(panLang.Const(n2w 0)) (Seq(While Yb0m Yb0n) (panLang.Return(Var Local(strlit "n"))))))
(YI(Yh guestFn_common_prefix_length)
+(9+((1+operand_steps(panLang.Const(n2w 0:word 64)))+(1+((4+(4+prefix_round)*bound)+(1+operand_steps(Var Local(strlit "n"):exp 64)))))))).
{ apply(YkUV(strlit "n")One(strlit "min")_ _ _ _ s[ValWord al;ValWord bl]);[cbn[extra.OPT_MMAP eval];rewrite Al,Bl;reflexivity|].
intros p ls rt Look;unfold lookup_code in Look;rewrite(proj1 M),Yb0r in Look;destruct(_&&_)%bool in Look;[injection Look as<- <- <-|discriminate Look].
split.
- intros r t k E NT W;exact(Ye6(F:=F)(fun _=>None)ltac:(intros f ps p sh n _ Q;discriminate Q)_ _ YkUW _ r t k(M:mapped(set_locals _(dec_clock s)))E NT W).
- intros v u Run;lazymatch type of Run with evaluate(_,?en)=_=>
assert(En:Ya en(strlit "a")al/\Ya en(strlit "b")bl)
by(split;unfold Ya;cbn[set_locals locals list.ZIP list.MAP List.map];rewrite FLOOKUP_FUPDATE_LIST;reflexivity)end.
pose proof(eq_trans(eq_sym Run)(YadI _ al bl(proj1 En)(proj2 En)))as Same;injection Same as -> ->.
apply YaPd;intros z[= <-]_.
apply Yzh.
+apply(prefix_scan_work bound _(YQ4 true al bl)).
*exact M.
*unfold Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity.
*unfold Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;reflexivity.
*unfold YQ4;destruct(N.ltb_spec(w2n al)(w2n bl));lia.
+intros w _ r t k _ _ W;rewrite Ybb in W;cbn[work_layer]in W;injection W as<-;vm_compute;discriminate. }
intros r t k E NT W;refine(N.le_trans _ _ _(Bound r t k E NT W)_);unfold YkUY.
assert(A1:YI(Yh guestFn_common_prefix_length)<=10)by(vm_compute;discriminate).
assert(A2:operand_steps(panLang.Const(n2w 0:word 64))<=3)by(vm_compute;discriminate).
assert(A3:operand_steps(Var Local(strlit "n"):exp 64)<=3)by(vm_compute;discriminate).
set(x:=(4+prefix_round)*bound);lia.
Qed.
End QdoO.

Module QdoP.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map alist.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import asm.
Import Qa6G Qli QlY QaN QaP QaD QJ Qh6 QS5 Qdl QU QlM Qh1 QN.
Import Ast.
Import QT QaZ Qay QaP Qc5 Q5L QcS QdU Qaw Qx3.
Import list.
Import Qa6J Qak Qa6H Qa6K Qa6I Qa0 QfR QZ Qa6L QaK Qjr Qa4 Qbf Qa6M Qp4 Qa6N QQ Qa6P Qa6O Qa6Q Qaf Qk9 Qei Qat QaE.
Import finite_map.
Import QN QT Qli Qh1 QlY Qa6M Qa6R Qdl QU Qc9 Qa0Y QO8 QQ QJ Qat Qh6 QaG QaK Qa0 Qa6I Qa6H Qay QaP QfR Qa6L QaFm QaFn QaFo Qqg Qag QS5 QaD QlM QaFp QaFq QDb Q4Z QaFr QaFs QaFv QaFu QaFx QaFw QaFz QaFy QaFt QaG2 Qac Qi0 Qei Qk9 QaE Qa4.
Import FunctionalExtensionality.
Import QaK2 QaK4 Qhm Qnj QaDf QaG3 Qa6T QaG4 Qa7y Qa7z QG QbW QbL QaQp QaK5 QaK3 QaFr QaK1 QaFt.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import Qc7 QdLS QdoO QdLW QcV QbS.
Local Opaque source_work.

Section Charge.
Context {F:Type}.
Definition bill(s:state 64 F)p:=match source_work YI p s with Some n=>n|None=>0 end.
Lemma billed s p:source_work YI p s=Some(bill s p).
Proof. unfold bill;destruct(YaN YI p s)as[k ->];reflexivity. Qed.
Lemma Ylhj s a b t:evaluate(a,s)=(None,t)->bill s(Seq a b)=1+(bill s a+bill t b).
Proof.
intro E;pose proof(billed s(Seq a b))as W;rewrite Ybb in W;cbn[work_layer]in W;rewrite E,<-!Ybb,(billed s a),(billed t b)in W;now injection W.
Qed.
Lemma Ylhk s x sh e p v:eval s e=Some v ->
bill s(Dec x sh e p)<=YI(Dec x sh e p)+bill(set_var x v s)p.
Proof.
intro E;pose proof(billed s(Dec x sh e p))as W;rewrite Ybb in W;cbn[work_layer]in W;rewrite E,<-Ybb,billed in W.
unfold set_var,set_locals in*;destruct(bool_decide _)in W;injection W as<-;lia.
Qed.
Lemma Ylhl s e a b w:eval s e=Some(ValWord w) ->
bill s(If e a b)=YI(If e a b)+bill s(if negb(bool_decide(w=n2w 0))then a else b).
Proof.
intro E;pose proof(billed s(If e a b))as W;rewrite Ybb in W;cbn[work_layer]in W;rewrite E in W.
cbn[ValWord]in W;destruct(negb(bool_decide(w=n2w 0)))in W|-*;rewrite<-Ybb,billed in W;injection W as<-;reflexivity.
Qed.
Lemma Ylhm s k sh f args q vs pc ls rt v z:
extra.OPT_MMAP(eval s)args=Some vs ->lookup_code(code s)f vs=Some(pc,(ls,rt)) ->
evaluate(pc,set_locals ls(dec_clock s))=(Some(panSem.Return v),z) ->
bill s(DecCall k sh f args q)<=YI(DecCall k sh f args q)+
(bill(set_locals ls(dec_clock s))pc+bill(set_var k v(set_locals(locals s)z))q).
Proof.
intros A L R;pose proof(billed s(DecCall k sh f args q))as W.
rewrite Ybb in W;cbn[work_layer]in W;unfold Yih in W;rewrite A,L in W.
destruct(clock s=?0)in W;[injection W as<-;lia|].
rewrite R,!billed in W;destruct(andb _ _)in W;injection W as<-;lia.
Qed.
Lemma Ylhn(root:prog 64)(start:state 64 F):forall p,reached_loops root start(fun _ _=>None)p.
Proof.
fix IH 1;intro p;destruct p;cbn[reached_loops];try exact I;try solve[apply IH|split;apply IH|intros ? Bad;discriminate Bad].
destruct o as[[dst[[tag[var h]]|]]|];try exact I;apply IH.
Qed.
Lemma Ylho s p t n:mapped s ->evaluate(p,s)=(None,t) ->
normal_quote_using(fun _ _=>None)(YaX Yb0Q)p=Some n ->bill s p<=n.
Proof.
intros M E Q;refine(YWx p s(fun _ _=>None)_(Yb0W p s)p n _ Q s None t _(reached_root _ _)M E ltac:(discriminate)(billed _ _)).
apply Ylhn.
Qed.
End Charge.
End QdoP.

Module QdoQ.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map alist.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import asm.
Import Qa6G Qli QlY QaN QaP QaD QJ Qh6 QS5 Qdl QU QlM Qh1 QN.
Import Ast.
Import QT QaZ Qay QaP Qc5 Q5L QcS QdU Qaw Qx3.
Import list.
Import Qa6J Qak Qa6H Qa6K Qa6I Qa0 QfR QZ Qa6L QaK Qjr Qa4 Qbf Qa6M Qp4 Qa6N QQ Qa6P Qa6O Qa6Q Qaf Qk9 Qei Qat QaE.
Import finite_map.
Import QN QT Qli Qh1 QlY Qa6M Qa6R Qdl QU Qc9 Qa0Y QO8 QQ QJ Qat Qh6 QaG QaK Qa0 Qa6I Qa6H Qay QaP QfR Qa6L QaFm QaFn QaFo Qqg Qag QS5 QaD QlM QaFp QaFq QDb Q4Z QaFr QaFs QaFv QaFu QaFx QaFw QaFz QaFy QaFt QaG2 Qac Qi0 Qei Qk9 QaE Qa4.
Import FunctionalExtensionality.
Import QaK2 QaK4 Qhm Qnj QaDf QaG3 Qa6T QaG4 Qa7y Qa7z QG QbW QbL QaQp QaK5 QaK3 QaFr QaK1 QaFt.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import Qc7 QdLS QdoO QdLW QbS.
Local Opaque source_work.
Import QdoP.
Lemma Ylhp {F}(s u:state 64 F)pc ls rt val seg key level klen:
mapped s ->Ya s(strlit "seg")seg ->Ya s(strlit "sl")(n2w 0) ->
Ya s(strlit "key")key ->Ya s(strlit "level")level ->Ya s(strlit "klen")klen ->
QJ.entry_call s(strlit "common_prefix_length")Yb0t pc ls rt ->
evaluate(pc,set_locals ls(dec_clock s))=(Some(panSem.Return val),u) ->
bill(set_locals ls(dec_clock s))pc<=40.
Proof.
intros M Seg Sl Key Level Len(vs&Args&L&Clock)Run.
unfold Yb0t in Args;cbn[extra.OPT_MMAP eval]in Args;rewrite Seg,Sl,Key,Level,Len in Args.
change(Some[ValWord seg;ValWord(n2w 0);ValWord(key+(level+n2w 0))%w;ValWord(klen-level)%w]=Some vs)in Args.
rewrite(proj1 WORD_ADD_0)in Args;injection Args as<-.
unfold lookup_code in L;rewrite(proj1 M),prefix_decl in L;destruct(_&&_)%bool in L;[injection L as<- <- <-|discriminate].
lazymatch type of Run with evaluate(_,?st)=_=>set(en:=st)in*end.
refine(Ylhi 0 en(n2w 0)(klen-level)%w M _ _(N.le_refl _)_ _ _ Run ltac:(discriminate)(billed _ _)).
all:unfold en,Ya;cbn[set_locals locals ZIP MAP List.map];rewrite FLOOKUP_FUPDATE_LIST;reflexivity.
Qed.
Theorem Ylhq {F}(s t:state 64 F)level:
mapped s ->Ya s(strlit "level")level ->inactive(strlit "go")s ->
evaluate(Yb0w,s)=(None,t) ->Y5J t \/(empty_step s t/\ bill s Yb0w<=118).
Proof.
intros M Level Off E;pose proof(proj1 M)as Code.
destruct(classical_dec(Yb1N s))as[Pos|Zero];[left;exact(Yb1Q s t Code Pos E(or_introl Off))|].
destruct(YdU _ _ _ _ _ _ E)as(x&u&Read&B& ->).
destruct(Yb1O s 32 x Read)as(node&seg&Node&Seg& ->).
set(a:=set_var(strlit "seg")(ValWord seg)s)in*.
assert(Na:Ya a(strlit "node")node)by(unfold a,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact Node).
destruct(YdU _ _ _ _ _ _ B)as(y&v&Read2&Call& ->).
destruct(memory s(node+n2w 40)%w)as[sl]eqn:Len;pose proof(Yzc a node 40 sl y Na Len Read2)as Vy;subst y.
assert(Z:sl=n2w 0).
{ destruct(classical_dec(sl=n2w 0))as[Yes|No];[exact Yes|exfalso;apply Zero;intros node' len N' M'].
unfold Ya in N',Node;rewrite Node in N';injection N' as<-;rewrite Len in M';injection M' as<-.
destruct(N.eq_dec(w2n sl)0)as[W|W];[|lia];exfalso;apply No;rewrite<-(n2w_w2n sl),W;reflexivity. }
subst sl;set(b:=set_var(strlit "sl")(ValWord(n2w 0))a)in*.
pose proof(YHU _ _ _ _ _ b v Call)as Clock.
destruct(Yhk _ _ _ _ _ _ _ Call)as(vs&pc&ls&rt&val&z&done0&Args&Look&Run&Tail& ->).
assert(S:Ya b(strlit "seg")seg)by(unfold b,a,Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;reflexivity).
assert(L:Ya b(strlit "sl")(n2w 0))by apply YaS.
destruct(Yb1P b vs seg _ S L Args)as(key&lv&klen&K&Lv&Kl).
assert(Site:QJ.entry_call b(strlit "common_prefix_length")Yb0t pc ls rt).
{ exists vs;auto. }
destruct(Yb0u b z pc ls rt val seg _ key lv klen Code S L K Lv Kl Site Run)as(w& -> &Small&_).
assert(W:w=n2w 0).
{ change(w2n(n2w 0:word 64))with 0 in Small;rewrite<-(n2w_w2n w);f_equal;lia. }
subst w;set(after:=set_var(strlit "pl")(ValWord(n2w 0))(set_locals(locals b)z))in*.
assert(Has:Ya after(strlit "pl")(n2w 0) /\Ya after(strlit "sl")(n2w 0) /\Ya after(strlit "level")level/\Ya after(strlit "node")node).
{ unfold after,b,a,Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;auto. }
destruct Has as(Pl&Sl&Current&Nd).
pose proof(Yb12 after _ _ _ _ Pl Sl)as Guard.
rewrite(proj2(bool_decide_spec(n2w 0=n2w 0))eq_refl)in Guard.
rewrite(YrY _ _ _ _ Guard)in Tail.
destruct(YkVL after done0 node level Nd Current Pl Tail)as[Nl Ns].
right;split.
2:{ pose proof(Ylhp b z pc ls rt _ seg key lv klen M S L K Lv Kl Site Run)as Price.
eapply N.le_trans;[eapply Ylhk;exact Read|].
apply N.le_trans with(6+112);[apply N.add_le_mono;[vm_compute;discriminate|]|exact(N.le_refl _)].
eapply N.le_trans;[eapply Ylhk;exact Read2|].
apply N.le_trans with(6+106);[apply N.add_le_mono;[vm_compute;discriminate|]|exact(N.le_refl _)].
eapply N.le_trans;[eapply Ylhm;[exact Args|exact Look|exact Run]|].
eapply N.le_trans with(25+(40+41));[apply N.add_le_mono;[vm_compute;discriminate|apply N.add_le_mono;[exact Price|]]|exact(N.le_refl _)].
rewrite(Ylhl _ _ _ _ _ Guard).

eapply N.le_trans with(10+31);[apply N.add_le_mono;[vm_compute;discriminate|]|exact(N.le_refl _)].
assert(Ma:mapped after)by exact(YQ _(set_locals ls(dec_clock b))_ _ Run M).
eapply N.le_trans;[eapply Ylho;[exact Ma|exact Tail|vm_compute;reflexivity]|vm_compute;discriminate]. }
exists node,level;split;[exact Node|split;[exact Level|]].
split;repeat(eapply YcJ;[discriminate|]);assumption.
Qed.
End QdoQ.

Module QdoR.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map alist.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import asm.
Import Qa6G Qli QlY QaN QaP QaD QJ Qh6 QS5 Qdl QU QlM Qh1 QN.
Import Ast.
Import QT QaZ Qay QaP Qc5 Q5L QcS QdU Qaw Qx3.
Import list.
Import Qa6J Qak Qa6H Qa6K Qa6I Qa0 QfR QZ Qa6L QaK Qjr Qa4 Qbf Qa6M Qp4 Qa6N QQ Qa6P Qa6O Qa6Q Qaf Qk9 Qei Qat QaE.
Import finite_map.
Import QN QT Qli Qh1 QlY Qa6M Qa6R Qdl QU Qc9 Qa0Y QO8 QQ QJ Qat Qh6 QaG QaK Qa0 Qa6I Qa6H Qay QaP QfR Qa6L QaFm QaFn QaFo Qqg Qag QS5 QaD QlM QaFp QaFq QDb Q4Z QaFr QaFs QaFv QaFu QaFx QaFw QaFz QaFy QaFt QaG2 Qac Qi0 Qei Qk9 QaE Qa4.
Import FunctionalExtensionality.
Import QaK2 QaK4 Qhm Qnj QaDf QaG3 Qa6T QaG4 Qa7y Qa7z QG QbW QbL QaQp QaK5 QaK3 QaFr QaK1 QaFt.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import Qc7 QdLS QdoO QdLW QbS.
Local Opaque source_work.
Import QdoP QdoQ.
Theorem Ylhr {F}(s t:state 64 F)level:
mapped s ->Ya s(strlit "level")level ->inactive(strlit "go")s ->
evaluate(YsY,s)=(None,t) ->Y5J t \/(empty_step s t/\ bill s YsY<=208).
Proof.
intros M Level Off E;pose proof(proj1 M)as Code.
assert(Keep:forall p(u v:state 64 F),framed(strlit "go")p=true ->inactive(strlit "go")u ->evaluate(p,u)=(None,v) ->inactive(strlit "go")v).
{ intros p u v Fr O R;unfold inactive,Ya in*;rewrite(Ybk(strlit "go")p Fr u v None R I);exact O. }
let p:=eval hnf in YsY in change(evaluate(p,s)=(None,t))in E.
destruct(YcC1 s t E)as(node&N).
pose proof(branch_guard s _ node(n2w 0)N)as Guard;destruct(bool_decide(node=n2w 0))eqn:Null.
- rewrite(YrY _ _ _ _ Guard)in E;left;left;eapply Keep;[|exact Off|exact E];reflexivity.
- rewrite(YnV _ _ _ _ Guard)in E;destruct(YdU _ _ _ _ _ _ E)as(val&fin&Read&Run& ->).
set(entry:=set_var(strlit "k")val s)in*;destruct(YpG _ _ _ _ Run)as(u&Check&Tail).
pose proof(YMt _ _ entry u Code Check)as ->;destruct(YpG _ _ _ _ Tail)as(z&Inval&Choose).
assert(En:Ya entry(strlit "node")node)by(unfold entry,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact N).
destruct(Ybi1 entry z node Code En Inval)as[Loc _].
assert(Same:forall k,k<>strlit "k" ->FLOOKUP(locals z)k=FLOOKUP(locals s)k).
{ intros k D;rewrite Loc;unfold entry;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide _);congruence. }
assert(Cz:code z=Yi)by exact(eq_trans(evaluate_code_invariant _ _ _ _ Inval)Code).
assert(Oz:inactive(strlit "go")z)by(unfold inactive,Ya;rewrite Same by discriminate;exact Off).
assert(Lz:Ya z(strlit "level")level)by(unfold Ya;rewrite Same by discriminate;exact Level).
assert(Mz:mapped z)by exact(YQ _ entry _ _ Inval M).
lazymatch type of Choose with evaluate(?q,_)=_=>set(actions:=q)in*end.
assert(Step:Y5J fin \/(empty_step z fin/\ bill z actions<=134)).
{ pose proof Choose as Split1;unfold actions in Split1;rewrite evaluate_eqn in Split1;cbn[evaluate_body]in Split1.
destruct(eval z _)as[[[w]| |]|]eqn:G1 in Split1;try discriminate Split1;destruct(negb _)eqn:B1 in Split1.
- left;left;eapply Keep;[|exact Oz|exact Split1];reflexivity.
- pose proof Split1 as Split2;rewrite evaluate_eqn in Split2;cbn[evaluate_body]in Split2.
destruct(eval z _)as[[[w2]| |]|]eqn:G2 in Split2;try discriminate Split2;destruct(negb _)eqn:B2 in Split2.
+destruct(Ylhq z fin level Mz Lz Oz Split2)as[P|[F0 Cost]];[left;exact P|right;split;[exact F0|]].
unfold actions;rewrite(Ylhl _ _ _ _ _ G1),B1,(Ylhl _ _ _ _ _ G2),B2.
eapply N.le_trans with(8+(8+118));[apply N.add_le_mono;[vm_compute;discriminate|apply N.add_le_mono;[vm_compute;discriminate|exact Cost]]|exact(N.le_refl _)].
+left;exact(Yb1C z fin Split2(or_introl Oz)). }
destruct Step as[P|[(n&l&Nz&Lv&Nl&Ns)Price]].
+left;exact(Yb18(strlit "k")s fin eq_refl P).
+right;split.
2:{ let p:=eval hnf in YsY in change(bill s p<=208).
rewrite(Ylhl _ _ _ _ _ Guard).
eapply N.le_trans with(8+200);[apply N.add_le_mono;[vm_compute;discriminate|]|exact(N.le_refl _)].
eapply N.le_trans;[eapply Ylhk;exact Read|].
eapply N.le_trans with(8+(1+191));[apply N.add_le_mono;[vm_compute;discriminate|]|exact(N.le_refl _)].
fold entry;rewrite(Ylhj _ _ _ _ Check),(Ylhj _ _ _ _ Inval).
apply N.add_le_mono_l.
eapply N.le_trans with(23+(1+(33+134)));[apply N.add_le_mono;[|apply N.add_le_mono_l,N.add_le_mono;[|exact Price]]|exact(N.le_refl _)].
- eapply N.le_trans;[eapply Ylho;[exact M|exact Check|vm_compute;reflexivity]|vm_compute;discriminate].
- eapply N.le_trans;[eapply Ylho;[exact M|exact Inval|vm_compute;reflexivity]|vm_compute;discriminate]. }
exists n,l;unfold Ya in Nz,Lv;rewrite Same in Nz,Lv by discriminate.
split;[exact Nz|split;[exact Lv|split;(eapply YcJ;[discriminate|assumption])]].
Qed.
End QdoR.

Module QdoS.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map alist.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import asm.
Import Qa6G Qli QlY QaN QaP QaD QJ Qh6 QS5 Qdl QU QlM Qh1 QN.
Import Ast.
Import QT QaZ Qay QaP Qc5 Q5L QcS QdU Qaw Qx3.
Import list.
Import Qa6J Qak Qa6H Qa6K Qa6I Qa0 QfR QZ Qa6L QaK Qjr Qa4 Qbf Qa6M Qp4 Qa6N QQ Qa6P Qa6O Qa6Q Qaf Qk9 Qei Qat QaE.
Import finite_map.
Import QN QT Qli Qh1 QlY Qa6M Qa6R Qdl QU Qc9 Qa0Y QO8 QQ QJ Qat Qh6 QaG QaK Qa0 Qa6I Qa6H Qay QaP QfR Qa6L QaFm QaFn QaFo Qqg Qag QS5 QaD QlM QaFp QaFq QDb Q4Z QaFr QaFs QaFv QaFu QaFx QaFw QaFz QaFy QaFt QaG2 Qac Qi0 Qei Qk9 QaE Qa4.
Import FunctionalExtensionality.
Import QaK2 QaK4 Qhm Qnj QaDf QaG3 Qa6T QaG4 Qa7y Qa7z QG QbW QbL QaQp QaK5 QaK3 QaFr QaK1 QaFt.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import Qc7 QdLS QdoO QdLW QbS.
Local Opaque source_work.
Import QdoP QdoR.
Theorem Ylhs {F}(s t:state 64 F)level:
mapped s ->Ya s(strlit "level")level ->
evaluate(Yea,s)=(None,t) ->~inactive(strlit "go")t ->
(Yqg t "level"<Yqg s "level" \/
(bill s Yea<=268/\ exists node,Ya s(strlit "node")node/\Ya t(strlit "level")level/\Ya t(strlit "slot")(node+n2w 48)%w)) /\
(forall slot,Ya s(strlit "slot")slot ->slot<>n2w 0 ->FLOOKUP(locals t)(strlit "result")=FLOOKUP(locals s)(strlit "result")).
Proof.
intros M Level Run On;pose proof(proj1 M)as Code.
destruct(YdU _ _ _ _ _ _ Run)as(x1&u1&R1&Run1& ->).
destruct(YdU _ _ _ _ _ _ Run1)as(x2&u2&R2&Run2& ->).
destruct(YdU _ _ _ _ _ _ Run2)as(x3&u3&R3&Run3& ->).
destruct(YdU _ _ _ _ _ _ Run3)as(x4&u4&R4&Run4& ->).
lazymatch type of Run4 with evaluate(_,?st)=_=>set(entry:=st)in*end.
destruct(YpG _ _ _ _ Run4)as(v&Reset&Rest).
destruct(YpG _ _ _ _ Rest)as(z&Choose&Last).
pose proof Reset as Reset0;destruct(YcX _ _ _ _ Reset)as(zero& [= <-] & ->).
set(mid:=set_var(strlit "go")(ValWord(n2w 0))entry)in*.
assert(Keep:forall k,~List.In k(map strlit["r";"next_node";"next_slot";"next_level";"go"]) ->FLOOKUP(locals mid)k=FLOOKUP(locals s)k).
{ intros k Out;cbn in Out;unfold mid,entry;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;repeat(destruct(decide _);[exfalso;subst;tauto|]);reflexivity. }
assert(Out:forall k,~List.In k(map strlit["r";"next_node";"next_slot";"next_level"]) ->
FLOOKUP(locals(YcQ s(YcQ(set_var(strlit "r")x1 s)(YcQ(set_var(strlit "next_node")x2(set_var(strlit "r")x1 s))(YcQ(set_var(strlit "next_slot")x3(set_var(strlit "next_node")x2(set_var(strlit "r")x1 s)))u4(strlit "next_level"))(strlit "next_slot"))(strlit "next_node"))(strlit "r")))k=FLOOKUP(locals u4)k).
{ intros k O;cbn in O;rewrite !Yb0c by(intros<-;tauto);reflexivity. }
assert(Lm:Ya mid(strlit "level")level)by(unfold Ya;rewrite Keep by(cbn;intuition discriminate);exact Level).
assert(Om:inactive(strlit "go")mid)by(unfold inactive,mid;apply YaS).
assert(Go:~inactive(strlit "go")u4).
{ intro O;apply On;unfold inactive,Ya in*;rewrite Out by(cbn;intuition discriminate);exact O. }
pose proof(Ylhr mid z level M Lm Om Choose)as Step.
change(evaluate(YZf,z)=(None,u4))in Last.
pose proof Last as Tail;rewrite insertion_tail_shape in Tail;destruct(YpG _ _ _ _ Tail)as(w&Parent&Rotate).
split.
- destruct Step as[Fall|[(node&lv&Nm&Lv&Nl&Ns)Price]].
+destruct(Yb1H z u4 Fall Last)as[O|Less];[contradiction|left].
rewrite(remaining_frame u4 _ "level")by(apply Out;cbn;intuition discriminate).
assert(Sz:Yqg z "level"=Yqg s "level").
{ apply remaining_frame;[rewrite(Ybk(strlit "klen")YsY eq_refl mid z None Choose I)|rewrite(Ybk(strlit "level")YsY eq_refl mid z None Choose I)];apply Keep;cbn;intuition discriminate. }
rewrite<-Sz;exact Less.
+right;split.
{ eapply N.le_trans;[eapply Ylhk;exact R1|].
eapply N.le_trans with(2+266);[apply N.add_le_mono;[exact(N.le_refl _)|]|exact(N.le_refl _)].
eapply N.le_trans;[eapply Ylhk;exact R2|].
eapply N.le_trans with(2+264);[apply N.add_le_mono;[exact(N.le_refl _)|]|exact(N.le_refl _)].
eapply N.le_trans;[eapply Ylhk;exact R3|].
eapply N.le_trans with(2+262);[apply N.add_le_mono;[exact(N.le_refl _)|]|exact(N.le_refl _)].
eapply N.le_trans;[eapply Ylhk;exact R4|].
eapply N.le_trans with(2+260);[apply N.add_le_mono;[exact(N.le_refl _)|]|exact(N.le_refl _)].
fold entry;rewrite(Ylhj _ _ _ _ Reset0);fold mid;rewrite(Ylhj _ _ _ _ Choose).
eapply N.le_trans with(1+(2+(1+(208+48))));[|exact(N.le_refl _)].
apply N.add_le_mono_l,N.add_le_mono.
- unfold bill;rewrite Ybb;exact(N.le_refl _).
- apply N.add_le_mono_l,N.add_le_mono;[exact Price|].
assert(Mz:mapped z)by exact(YQ _ mid _ _ Choose M).
eapply N.le_trans;[eapply Ylho;[exact Mz|exact Last|vm_compute;reflexivity]|vm_compute;discriminate]. }
exists node.
assert(Lv':lv=level)by(unfold Ya in*;rewrite Lm in Lv;injection Lv as EqL;exact(eq_sym EqL));subst lv.
split;[unfold Ya in*;rewrite Keep in Nm by(cbn;intuition discriminate);exact Nm|].
assert(Nw:Ya w(strlit "next_level")level/\Ya w(strlit "next_slot")(node+n2w 48)%w).
{ unfold Ya;rewrite(Ybk(strlit "next_level")Y4m eq_refl z w None Parent I),(Ybk(strlit "next_slot")Y4m eq_refl z w None Parent I);exact(conj Nl Ns). }
destruct(YpG _ _ _ _ Rotate)as(a&A&Ra);destruct(YpG _ _ _ _ Ra)as(b&B&C).
destruct(YcX _ _ _ _ A)as(va&Va& ->);destruct(YcX _ _ _ _ B)as(vb&Vb& ->);destruct(YcX _ _ _ _ C)as(vc&Vc& ->).
destruct Nw as[Nw1 Nw2];unfold Ya in Nw1,Nw2;cbn[eval set_var set_locals locals]in Vb,Vc.
rewrite !FLOOKUP_UPDATE in Vb,Vc;cbn in Vb,Vc;rewrite Nw2 in Vb;rewrite Nw1 in Vc;injection Vb as<-;injection Vc as<-.
split;unfold Ya;rewrite Out by(cbn;intuition discriminate);cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;reflexivity.
- intros slot Sl Nz;rewrite Out by(cbn;intuition discriminate).
rewrite(Ybk(strlit "result")Ybth eq_refl w u4 None Rotate I).
assert(Sz:Ya z(strlit "slot")slot).
{ unfold Ya;rewrite(Ybk(strlit "slot")YsY eq_refl mid z None Choose I),Keep by(cbn;intuition discriminate);exact Sl. }
assert(Rz:FLOOKUP(locals z)(strlit "result")=FLOOKUP(locals s)(strlit "result")).
{ rewrite(Ybk(strlit "result")YsY eq_refl mid z None Choose I);apply Keep;cbn;intuition discriminate. }
rewrite<-Rz;unfold Y4m in Parent.
pose proof(branch_guard z _ slot(n2w 0)Sz)as Guard;destruct(bool_decide(slot=n2w 0))eqn:Eq;[apply bool_decide_spec in Eq;contradiction|].
rewrite(YnV _ _ _ _ Guard)in Parent;lazymatch type of Parent with evaluate(?q,z)=_=>exact(Ybk(strlit "result")q eq_refl z w None Parent I)end.
Qed.
End QdoS.

Module QdoT.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map alist.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import asm.
Import Qa6G Qli QlY QaN QaP QaD QJ Qh6 QS5 Qdl QU QlM Qh1 QN.
Import Ast.
Import QT QaZ Qay QaP Qc5 Q5L QcS QdU Qaw Qx3.
Import list.
Import Qa6J Qak Qa6H Qa6K Qa6I Qa0 QfR QZ Qa6L QaK Qjr Qa4 Qbf Qa6M Qp4 Qa6N QQ Qa6P Qa6O Qa6Q Qaf Qk9 Qei Qat QaE.
Import finite_map.
Import QN QT Qli Qh1 QlY Qa6M Qa6R Qdl QU Qc9 Qa0Y QO8 QQ QJ Qat Qh6 QaG QaK Qa0 Qa6I Qa6H Qay QaP QfR Qa6L QaFm QaFn QaFo Qqg Qag QS5 QaD QlM QaFp QaFq QDb Q4Z QaFr QaFs QaFv QaFu QaFx QaFw QaFz QaFy QaFt QaG2 Qac Qi0 Qei Qk9 QaE Qa4.
Import FunctionalExtensionality.
Import QaK2 QaK3 QaK4 Qhm Qnj QaDf QaG3 Qa6T QaK1 QaK5 QaG4 Qa7y Qa7z QG QbW Qc7 QaG0 Qa4 QaE Qat.
Open Scope N_scope.
Local Opaque evaluate Yi source_work.
Import QdLX.
 
Section Unroll.
Context {F:Type} (g:exp 64) (b:prog 64) (Inv:state 64 F->Prop) (last cheap:N).
Variable reserve:state 64 F->N.
Let loop:=While g b.
Let guard:=YI loop.
Hypothesis step:forall s res u,Inv s ->0<clock s ->evaluate(b,dec_clock s)=(res,u) ->Yli res=true ->Inv u \/Yao g u=false.
Hypothesis price_last:forall s res u k,Inv s ->0<clock s ->evaluate(b,dec_clock s)=(res,u) ->res<>Some TimeOut ->
source_work YI b(dec_clock s)=Some k ->k<=last.
Hypothesis price_next:forall s res u k,Inv s ->0<clock s ->evaluate(b,dec_clock s)=(res,u) ->Yli res=true ->Inv u ->
source_work YI b(dec_clock s)=Some k ->k+reserve u<=cheap+reserve s.
Theorem Ylht:forall s r t k,Inv s ->evaluate(loop,s)=(r,t) ->r<>Some TimeOut ->source_work YI loop s=Some k ->
exists m f,f 0%nat=s/\rounds g b Inv f m r t/\k<=guard+(guard+last)+N.of_nat m*(guard+cheap)+reserve s.
Proof.
intro s;remember(clock s)as fuel eqn:C;revert s C.
induction fuel as[fuel IH]using(well_founded_induction N.lt_wf_0);intros s ->r t k V E NT W.
assert(Stop:k<=guard+(guard+last) ->exists m f,f 0%nat=s/\rounds g b Inv f m r t/\k<=guard+(guard+last)+N.of_nat m*(guard+cheap)+reserve s).
{ intro B;exists 0%nat,(fun _=>s);split;[reflexivity|split;[split;[intros i _;auto|intros i Bad;lia]|change(N.of_nat 0)with 0;rewrite N.mul_0_l,N.add_0_r;lia]]. }
pose proof E as Whole;pose proof W as Total.
rewrite Ybb in W;cbn[loop work_layer]in W;unfold Yao in W.
unfold loop in E;rewrite evaluate_eqn in E;cbn[evaluate_body]in E;rewrite fix_clock_evaluate in E.
destruct(eval s g)as[[[v]|xs|nm xs]|];try solve[apply Stop;injection W as<-;unfold guard,loop;lia].
destruct(bool_decide(v=n2w 0));cbn[negb andb]in W,E;[apply Stop;injection W as<-;unfold guard,loop;lia|].
destruct(clock s=?0)eqn:Z;[apply Stop;injection W as<-;unfold guard,loop;lia|apply N.eqb_neq in Z].
cbn[andb negb]in W. destruct(evaluate(b,dec_clock s))as[res u]eqn:B.
assert(nt:res<>Some TimeOut)by(intros ->;injection E as<- _;contradiction).
destruct(YaN YI b(dec_clock s))as[j J].
pose proof(price_last s res u j V ltac:(lia)B nt J)as Cap.
rewrite<-Ybb,J in W.
destruct(Yli res)eqn:R;[|apply Stop;injection W as<-;unfold guard,loop;lia].
assert(tail:evaluate(loop,u)=(r,t))by(destruct res as[res|];[destruct res|];try discriminate R;exact E).
destruct(YaN YI loop u)as[a A];unfold loop in A;rewrite A in W;injection W as<-.
destruct(step s res u V ltac:(lia)B R)as[U|Off].
- pose proof(evaluate_clock _ _ _ _ B)as Less;cbn[clock dec_clock set_clock]in Less.
destruct(IH(clock u)ltac:(lia)u eq_refl r t a U tail NT A)as(m&f&Zero& (All&Next) &Cost).
pose proof(price_next s res u j V ltac:(lia)B R U J)as Small.
exists(S m),(fun i=>match i with O=>s|S i=>f i end);split;[reflexivity|split;[split|]].
+intros[|i]Hi;[auto|apply All;lia].
+intros[|i]Hi;[split;[lia|exists res;rewrite Zero;auto]|apply Next;lia].
+rewrite Nat2N.inj_succ;unfold guard,loop in*;nia.
- rewrite Ybb in A;cbn[work_layer]in A;rewrite Off in A;injection A as<-.
apply Stop;unfold guard,loop;lia.
Qed.
End Unroll.
End QdoT.

Module QdoU.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map alist.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import asm.
Import Qa6G Qli QlY QaN QaP QaD QJ Qh6 QS5 Qdl QU QlM Qh1 QN.
Import Ast.
Import QT QaZ Qay QaP Qc5 Q5L QcS QdU Qaw Qx3.
Import list.
Import Qa6J Qak Qa6H Qa6K Qa6I Qa0 QfR QZ Qa6L QaK Qjr Qa4 Qbf Qa6M Qp4 Qa6N QQ Qa6P Qa6O Qa6Q Qaf Qk9 Qei Qat QaE.
Import finite_map.
Import QN QT Qli Qh1 QlY Qa6M Qa6R Qdl QU Qc9 Qa0Y QO8 QQ QJ Qat Qh6 QaG QaK Qa0 Qa6I Qa6H Qay QaP QfR Qa6L QaFm QaFn QaFo Qqg Qag QS5 QaD QlM QaFp QaFq QDb Q4Z QaFr QaFs QaFv QaFu QaFx QaFw QaFz QaFy QaFt QaG2 Qac Qi0 Qei Qk9 QaE Qa4.
Import FunctionalExtensionality.
Import QaK2 QaK4 Qhm Qnj QaDf QaG3 Qa6T QaG4 Qa7y Qa7z QG QbW QaQp QaK5 QaK3 QaFr QaK1 QaFt QdLV QdLW QdLX.
Import SourceSemantics.
Import QbL Qit Qhm QaFq.

Open Scope N_scope.
Local Opaque evaluate Yi source_work.
Import QdLY.
Definition triple_limit:= (node_cells+6)/3+1.
Definition cells_plus:=List.map YkVQ(List.seq 0(N.to_nat(node_cells+6))).
Lemma cells_size:(List.length cells_plus<3*N.to_nat triple_limit)%nat.
Proof.
unfold cells_plus;rewrite List.length_map,List.length_seq.
unfold triple_limit;lia.
Qed.

Lemma node_triple_listed w:ordinaryDomain w ->
List.In w cells_plus/\List.In(w+n2w 24)%w cells_plus/\List.In(w+n2w 48)%w cells_plus.
Proof.
intro H;unfold ordinaryDomain in H;apply pan_globalsProof.in_addresses in H as[i[E B]].
change(i<node_cells)in B;change(w=(n2w 2701131776+n2w i*n2w 8)%w)in E.
assert(In:forall j,j<node_cells+6 ->List.In(n2w 2701131776+n2w j*n2w 8)%w cells_plus).
{ intros j Hj;unfold cells_plus;apply List.in_map_iff;exists(N.to_nat j);split.
- unfold YkVQ;rewrite N2Nat.id;reflexivity.
- apply List.in_seq;split;[apply Nat.le_0_l|cbn[Nat.add];apply Nat.compare_lt_iff;rewrite<-N2Nat.inj_compare;exact Hj]. }
subst w;split;[apply In;lia|].
split.
{ specialize(In(i+3)ltac:(lia));rewrite !word_mul_n2w,!word_add_n2w in In.
rewrite !word_mul_n2w,!word_add_n2w.
assert(C:2701131776+i*8+24=2701131776+(i+3)*8)by lia;rewrite C;exact In. }
specialize(In(i+6)ltac:(lia));rewrite !word_mul_n2w,!word_add_n2w in In.
rewrite !word_mul_n2w,!word_add_n2w.
assert(C:2701131776+i*8+48=2701131776+(i+6)*8)by lia.
rewrite C. exact In.
Qed.
Lemma not_tag w:ordinaryDomain w ->w<>n2w 2.
Proof. intros H E;destruct(YB5 w H)as[L _];change(2701131776<=w2n w)in L;rewrite E in L;change(2701131776<=2)in L;lia. Qed.
Definition four_limit:= (node_cells+6)/4+1.
Lemma four_size:(List.length cells_plus<4*N.to_nat four_limit)%nat.
Proof. unfold cells_plus;rewrite List.length_map,List.length_seq;unfold four_limit;lia. Qed.
Definition advance(w:word 64):word 64:=(w+n2w 8)%w.
Lemma advanced_listed w:ordinaryDomain w ->
forall j,(j<4)%nat ->List.In(Nat.iter j advance w)cells_plus.
Proof.
intro H;unfold ordinaryDomain in H;apply pan_globalsProof.in_addresses in H as[i[E B]].
change(i<node_cells)in B;change(w=(n2w 2701131776+n2w i*n2w 8)%w)in E.
intros j J;subst w;unfold cells_plus;apply List.in_map_iff;exists(N.to_nat(i+N.of_nat j));split.
- unfold YkVQ;rewrite N2Nat.id.
destruct j as[|[|[|[|j]]]];try lia;cbv beta iota zeta delta[Nat.iter Nat.recursion nat_rect advance];rewrite !word_mul_n2w,!word_add_n2w;apply f_equal;try lia.

- apply List.in_seq;split;[apply Nat.le_0_l|cbn[Nat.add];apply Nat.compare_lt_iff;rewrite<-N2Nat.inj_compare;apply N.compare_lt_iff;lia].
Qed.
Lemma advance_cache(w:word 64)j:(S j<4)%nat ->Ybu1 w(advance(Nat.iter j advance w)).
Proof.
intro J;destruct j as[|[|[|j]]];try lia;cbv beta iota zeta delta[Nat.iter Nat.recursion nat_rect advance];try rewrite<-WORD_ADD_ASSOC,word_add_n2w;try rewrite<-WORD_ADD_ASSOC,word_add_n2w;
first[left;reflexivity|right;left;reflexivity|right;right;reflexivity].
Qed.
Global Opaque cells_plus.
End QdoU.

Module QdoV.
Import Arith Lia List Stdlib.Logic.Classical.
Import ListNotations.
Lemma Ylhu {A}(l r:list A):NoDup l ->NoDup r ->
(forall x,In x l ->~In x r) ->NoDup(l++r).
Proof.
intros D E;induction D as[|a l F D IH];intro Apart;[exact E|].
constructor.
- rewrite in_app_iff;intros[Bad|Bad];[contradiction|exact(Apart a(or_introl eq_refl)Bad)].
- apply IH;intros x H;apply Apart;right;exact H.
Qed.
Lemma two_cells {A} (cells:list A) (x:nat->A) (child:A->A)a c:
length cells<2*(c+1) ->
(forall i,i<=c ->In(x(a+i))cells/\ In(child(x(a+i)))cells) ->
(forall i j,i<=c ->j<=c ->x(a+i)<>child(x(a+j))) ->
(forall y z,child y=child z ->y=z) ->
exists i j,i<j<=c/\x(a+i)=x(a+j).
Proof.
intros Size Live Apart Inj;apply NNPP;intro No.
set(nodes:=map(fun i=>x(a+i))(seq 0(S c))).
assert(D:NoDup nodes).
{ apply NoDup_map_NoDup_ForallPairs;[|apply seq_NoDup].
intros i j Hi Hj Eq;apply in_seq in Hi,Hj.
destruct(Nat.lt_trichotomy i j)as[Lt|[Same|Lt]];[|exact Same|];exfalso;apply No.
- exists i,j;split;[lia|exact Eq].
- exists j,i;split;[lia|symmetry;exact Eq]. }
assert(R:forall y,In y nodes ->exists i,i<=c/\ y=x(a+i)).
{ intros y H;apply in_map_iff in H as(i& <- &H);apply in_seq in H;exists i;split;[lia|reflexivity]. }
assert(E:NoDup(nodes++map child nodes)).
{ apply Ylhu;[exact D|apply NoDup_map_NoDup_ForallPairs;[intros u v _ _ H;exact(Inj u v H)|exact D]|].
intros y G B;apply in_map_iff in B as(z& <- &B).
destruct(R _ G)as(i&Hi&Eq);destruct(R _ B)as(j&Hj& ->).
apply(Apart i j Hi Hj);symmetry;exact Eq. }
assert(I:incl(nodes++map child nodes)cells).
{ intros y H;apply in_app_iff in H as[H|H].
- destruct(R _ H)as(i&Hi& ->);exact(proj1(Live i Hi)).
- apply in_map_iff in H as(z& <- &H);destruct(R _ H)as(i&Hi& ->);exact(proj2(Live i Hi)). }
pose proof(NoDup_incl_length E I)as L;unfold nodes in L;rewrite length_app,!length_map,length_seq in L;lia.
Qed.
End QdoV.

Module QdoW.
Import Arith Lia List Stdlib.Logic.Classical.
Import ListNotations.
Import QdoV.
Lemma three_cells {A} (cells:list A) (x:nat->A) (mid child:A->A)a c:
length cells<3*(c+1) ->
(forall i,i<=c ->In(x(a+i))cells/\ In(mid(x(a+i)))cells/\ In(child(x(a+i)))cells) ->
(forall i j,i<=c ->j<=c ->x(a+i)<>child(x(a+j))) ->
(forall i j,i<=c ->j<=c ->x(a+i)<>mid(x(a+j))) ->
(forall y z,mid y=mid z ->y=z) ->
(forall y,mid(mid y)=child y) ->
(forall y z,child y=child z ->y=z) ->
exists i j,i<j<=c/\x(a+i)=x(a+j).
Proof.
intros Size Live Apart Gap Mono Twice Inj;apply NNPP;intro No.
set(nodes:=map(fun i=>x(a+i))(seq 0(S c))).
assert(D:NoDup nodes).
{ apply NoDup_map_NoDup_ForallPairs;[|apply seq_NoDup].
intros i j Hi Hj Eq;apply in_seq in Hi,Hj.
destruct(Nat.lt_trichotomy i j)as[Lt|[Same|Lt]];[|exact Same|];exfalso;apply No.
- exists i,j;split;[lia|exact Eq].
- exists j,i;split;[lia|symmetry;exact Eq]. }
assert(R:forall y,In y nodes ->exists i,i<=c/\ y=x(a+i)).
{ intros y H;apply in_map_iff in H as(i& <- &H);apply in_seq in H;exists i;split;[lia|reflexivity]. }
assert(E:NoDup(nodes++map child nodes)).
{ apply Ylhu;[exact D|apply NoDup_map_NoDup_ForallPairs;[intros u v _ _ H;exact(Inj u v H)|exact D]|].
intros y G B;apply in_map_iff in B as(z& <- &B).
destruct(R _ G)as(i&Hi&Eq);destruct(R _ B)as(j&Hj& ->).
apply(Apart i j Hi Hj);symmetry;exact Eq. }
assert(T:NoDup((nodes++map child nodes)++map mid nodes)).
{ apply Ylhu;[exact E|apply NoDup_map_NoDup_ForallPairs;[intros u v _ _ H;exact(Mono u v H)|exact D]|].
intros y G B;apply in_map_iff in B as(z& <- &B).
destruct(R _ B)as(j&Hj& ->).
apply in_app_iff in G as[G|G].
- destruct(R _ G)as(i&Hi&Eq);exact(Gap i j Hi Hj(eq_sym Eq)).
- apply in_map_iff in G as(z&Eq&G);destruct(R _ G)as(i&Hi& ->).
rewrite<-Twice in Eq;apply Mono in Eq;exact(Gap j i Hj Hi(eq_sym Eq)). }
assert(I:incl((nodes++map child nodes)++map mid nodes)cells).
{ intros y H;apply in_app_iff in H as[H|H];[apply in_app_iff in H as[H|H]|].
- destruct(R _ H)as(i&Hi& ->);exact(proj1(Live i Hi)).
- apply in_map_iff in H as(z& <- &H);destruct(R _ H)as(i&Hi& ->);exact(proj2(proj2(Live i Hi))).
- apply in_map_iff in H as(z& <- &H);destruct(R _ H)as(i&Hi& ->);exact(proj1(proj2(Live i Hi))). }
pose proof(NoDup_incl_length T I)as L;unfold nodes in L;rewrite !length_app,!length_map,length_seq in L;lia.
Qed.
End QdoW.

Module QdoX.
Import Arith Lia List Stdlib.Logic.Classical.
Import QdoV.
Section Pack.
Context {A:Type} (step:A->A) (cells:list A) (xs:list A).
Hypothesis mono:forall x y,step x=step y ->x=y.
Fixpoint lanes(n:nat):list A:=match n with
|0=>nil
|S m=>xs++map step(lanes m)
end.
Lemma Ylhv n z:In z(lanes n) ->exists j x,j<n/\ In x xs/\ z=Nat.iter j step x.
Proof.
revert z;induction n as[|n IH];intros z H;[contradiction|].
cbn[lanes]in H;apply in_app_iff in H as[H|H].
- exists 0,z;split;[lia|auto].
- apply in_map_iff in H as(w& <- &H);destruct(IH w H)as(j&x&J&X& ->).
exists(S j),x;split;[lia|split;[exact X|reflexivity]].
Qed.
Lemma Ylhw n:length(lanes n)=n*length xs.
Proof. induction n;[reflexivity|cbn[lanes];rewrite length_app,length_map,IHn;reflexivity]. Qed.
Lemma Ylhx n:NoDup xs ->
(forall x y,In x xs ->In y xs ->forall j,j<n ->x<>step(Nat.iter j step y)) ->
NoDup(lanes n).
Proof.
intros D;induction n as[|n IH];intro Apart;[constructor|].
cbn[lanes];apply Ylhu;[exact D| |].
- apply NoDup_map_NoDup_ForallPairs;[intros u v _ _ H;exact(mono _ _ H)|].
apply IH;intros x y X Y j J;exact(Apart x y X Y j ltac:(lia)).
- intros x X H;apply in_map_iff in H as(w&Eq&H).
destruct(Ylhv n w H)as(j&y&J&Y& ->).
apply(Apart x y X Y j ltac:(lia));symmetry;exact Eq.
Qed.
Lemma Ylhy n:NoDup xs ->
(forall x y,In x xs ->In y xs ->forall j,S j<n ->x<>step(Nat.iter j step y)) ->
(forall y,In y xs ->forall j,j<n ->In(Nat.iter j step y)cells) ->
n*length xs<=length cells.
Proof.
intros D Apart Live;rewrite<-Ylhw;destruct n as[|n];[cbn;lia|].
apply NoDup_incl_length.
- cbn[lanes];apply Ylhu;[exact D| |].
+apply NoDup_map_NoDup_ForallPairs;[intros u v _ _ H;exact(mono _ _ H)|].
apply Ylhx;[exact D|intros x y X Y j J;apply Apart;auto;lia].
+intros x X H;apply in_map_iff in H as(w&Eq&H).
destruct(Ylhv n w H)as(j&y&J&Y& ->).
apply(Apart x y X Y j ltac:(lia));symmetry;exact Eq.
- intros z H;destruct(Ylhv _ _ H)as(j&x&J&X& ->);exact(Live x X j J).
Qed.
End Pack.
Lemma Ylhz {W:Type} (x:nat->W)c:
(exists i j,i<j<=c/\x i=x j) ->
exists i j,i<j<=c/\x i=x j/\forall u v,u<v<j ->x u<>x v.
Proof.
induction c as[|c IH];intros(i&j&L&E);[lia|].
destruct(classic(exists u v,u<v<=c/\x u=x v))as[H|H].
- destruct(IH H)as(u&v&B&Eq&D);exists u,v;split;[lia|auto].
- exists i,j;split;[exact L|split;[exact E|]];intros u v B Eq;apply H;exists u,v;split;[lia|exact Eq].
Qed.
End QdoX.

Module QdoY.
Import Arith Lia List Stdlib.Logic.Classical.
Import ListNotations.
Import QdoW QdoX QdoV.
Section Walk.
Context {W V:Type} (zero:V) (word:W->V) (mid child:W->W) (cell:W->W->Prop).
Variables(x sl:nat->W) (mem:nat->W->V) (nodes:list W).
Variables(a n cmax:nat) (tag:V).
Variable step:W->W.
Variable qmax:nat.
Hypothesis word_inj:forall u v,word u=word v ->u=v.
 
Hypothesis in_nodes:forall i,i<=cmax ->In(x(a+i))nodes/\ In(mid(x(a+i)))nodes/\ In(child(x(a+i)))nodes.
Hypothesis small:length nodes<3*cmax.
Hypothesis mono:forall y z,mid y=mid z ->y=z.
Hypothesis twice:forall y,mid(mid y)=child y.
Hypothesis cache:forall y,cell y(mid y).
Hypothesis child_inj:forall y z,child y=child z ->y=z.
Hypothesis tags:forall i,i<n ->mem(a+i)(x(a+i))=tag.
Hypothesis nz:tag<>zero.
Hypothesis other:forall i,i<=n ->word(x(a+i))<>tag.
Hypothesis nonzero:forall i,i<=n ->word(x(a+i))<>zero.
Hypothesis next_cell:forall i,i<n ->sl(a+S i)=child(x(a+i)).
Hypothesis next_node:forall i,i<n ->mem(a+S i)(sl(a+S i))=word(x(a+S i)).
Hypothesis cleared:forall i c,i<n ->cell(x(a+i))c ->c<>sl(a+i) ->mem(a+S i)c=zero.
Hypothesis kept:forall i c,i<n ->~(cell(x(a+i))c/\c<>sl(a+i)) ->mem(a+S i)c=mem(a+i)c.

Lemma falls i d c:i+d<=n ->mem(a+(i+d))c=mem(a+i)c \/mem(a+(i+d))c=zero.
Proof.
induction d as[|d IH];intro Le;[left;now rewrite Nat.add_0_r|].
replace(i+S d)with(S(i+d))by lia.
destruct(classic(cell(x(a+(i+d)))c/\c<>sl(a+(i+d))))as[[C D]|Out].
- right;exact(cleared(i+d)c ltac:(lia)C D).
- rewrite(kept(i+d)c ltac:(lia)Out);exact(IH ltac:(lia)).
Qed.

Lemma second_lap i p t:x(a+i)=x(a+(i+p)) ->i+p+t<=n ->x(a+(i+t))=x(a+(i+p+t)).
Proof.
intros Same;induction t as[|t IH];intro Le;[now rewrite !Nat.add_0_r|].
specialize(IH ltac:(lia)).
replace(i+S t)with(S(i+t))by lia;replace(i+p+S t)with(S(i+p+t))by lia.
pose proof(next_node(i+t)ltac:(lia))as First;pose proof(next_node(i+p+t)ltac:(lia))as Second.
rewrite(next_cell(i+t)ltac:(lia))in First;rewrite(next_cell(i+p+t)ltac:(lia)),<-IH in Second.
destruct(falls(S(i+t))p(child(x(a+(i+t))))ltac:(lia))as[Keep|Zero];
replace(S(i+t)+p)with(S(i+p+t))in*by lia.
- apply word_inj;congruence.
- exfalso;apply(nonzero(S(i+p+t))ltac:(lia));congruence.
Qed.

Hypothesis inj_step:forall y z,step y=step z ->y=z.
Hypothesis listed:forall i,i<=cmax ->forall j,j<4 ->In(Nat.iter j step(x(a+i)))nodes.
Hypothesis writes:forall y j,S j<4 ->cell y(step(Nat.iter j step y)).
Hypothesis fewer:length nodes<4*qmax.
Theorem Yli0:cmax+qmax+2<=n ->
exists i p,0<p/\i+p<=n/\x(a+i)=x(a+(i+p)) /\sl(a+i)=sl(a+(i+p)) /\(forall c,mem(a+i)c=mem(a+(i+p))c) /\1<=i.
Proof.
intro Long.
assert(Apart:forall i j,i<=cmax ->j<=cmax ->x(a+i)<>child(x(a+j))).
{ intros i j I J Eq;pose proof(tags i ltac:(lia))as T;rewrite Eq in T.
pose proof(next_node j ltac:(lia))as Ptr;rewrite next_cell in Ptr by lia.
pose proof(other(S j)ltac:(lia))as Diff;pose proof(nonzero(S j)ltac:(lia))as Live.
destruct(falls 0 i(child(x(a+j)))ltac:(lia))as[A|A];
destruct(falls 0(S j) (child(x(a+j)))ltac:(lia))as[B|B];cbn in A,B;congruence. }
 
assert(Repeat:exists i j,i<j<=cmax/\ x(a+i)=x(a+j)).
{ apply NNPP;intro No.
assert(Gap:forall i j,S i<=cmax ->S j<=cmax ->
x(a+S i)<>mid(x(a+S j))).
{ intros i j I J Eq.
destruct(Nat.lt_ge_cases(S j) (S i))as[L|L].
- assert(Away:x(a+S i)<>sl(a+S j)).
{ rewrite next_cell by lia;exact(Apart(S i)j I ltac:(lia)). }
assert(C:cell(x(a+S j))(x(a+S i)))by(rewrite Eq;apply cache).
pose proof(cleared(S j)_ ltac:(lia)C Away)as Z.
pose proof(tags(S i)ltac:(lia))as T.
destruct(falls(S(S j)) (S i-S(S j)) (x(a+S i))ltac:(lia))as[H|H];
replace(S(S j)+(S i-S(S j)))with(S i)in H by lia;congruence.
- assert(C:cell(x(a+S i))(child(x(a+S j))))by(rewrite Eq,<-twice;apply cache).
assert(Away:child(x(a+S j))<>sl(a+S i)).
{ rewrite next_cell by lia;intro E;apply child_inj in E;apply No;exists i,(S j);split;[lia|symmetry;exact E]. }
pose proof(cleared(S i)_ ltac:(lia)C Away)as Z.
pose proof(next_node(S j)ltac:(lia))as T;rewrite next_cell in T by lia.
pose proof(nonzero(S(S j))ltac:(lia))as Nz.
destruct(falls(S(S i)) (j-i) (child(x(a+S j)))ltac:(lia))as[H|H];
replace(S(S i)+(j-i))with(S(S j))in H by lia;congruence. }
destruct(three_cells nodes(fun i=>x(a+S i))mid child 0(cmax-1)
ltac:(lia)ltac:(intros i Hi;cbn[Nat.add];apply in_nodes;lia)
ltac:(intros i j I J;cbn[Nat.add];apply Apart;lia)
ltac:(intros i j I J;cbn[Nat.add];apply Gap;lia)
mono twice child_inj)as(i&j&L&E).
apply No;exists(S i),(S j);split;[lia|exact E]. }
destruct(Ylhz(fun i=>x(a+i))cmax Repeat)as(i&j&Ord&Same&Dist).
set(p:=j-i);replace j with(i+p)in*by lia.
assert(P:0<p)by lia.
assert(Short:p<=qmax).
{ destruct(Nat.le_gt_cases p qmax)as[H|H];[exact H|exfalso].
set(ys:=map(fun u=>x(a+(i+S u)))(seq 0 qmax)).
assert(Which:forall y,In y ys ->exists u,u<qmax/\ y=x(a+(i+S u))).
{ intros y Y;apply in_map_iff in Y as(u& <- &U);apply in_seq in U;exists u;split;[lia|reflexivity]. }
assert(B:4*length ys<=length nodes).
{ apply(Ylhy step nodes ys inj_step).
- apply NoDup_map_NoDup_ForallPairs;[|apply seq_NoDup].
intros u v U Vv Eq;apply in_seq in U,Vv.
destruct(Nat.lt_trichotomy u v)as[Huv|[Huv|Huv]];[|exact Huv|];exfalso.
+exact(Dist(i+S u) (i+S v)ltac:(lia)Eq).
+exact(Dist(i+S v) (i+S u)ltac:(lia) (eq_sym Eq)).
- intros y z Y Z d D Eq.
destruct(Which y Y)as(u&U& ->);destruct(Which z Z)as(v&Vv& ->).
assert(Away:x(a+(i+S u))<>sl(a+(i+S v))).
{ replace(i+S v)with(S(i+v))by lia;rewrite next_cell by lia;apply Apart;lia. }
pose proof(cleared(i+S v)_ ltac:(lia) (eq_ind_r(cell(x(a+(i+S v)))) (writes _ d D)Eq)Away)as Gone.
pose proof(second_lap i p(S u)Same ltac:(lia))as Again.
pose proof(tags(i+p+S u)ltac:(lia))as Tag;rewrite<-Again in Tag.
destruct(falls(S(i+S v))(i+p+S u-S(i+S v))(x(a+(i+S u)))ltac:(lia))as[F|F];
replace(S(i+S v)+(i+p+S u-S(i+S v)))with(i+p+S u)in F by lia;congruence.
- intros y Y d D;destruct(Which y Y)as(u&U& ->);apply listed;lia. }
unfold ys in B;rewrite length_map,length_seq in B;lia. }
 
assert(Cells:forall t,i+p+S t<=n ->sl(a+(i+S t))=sl(a+(i+p+S t))).
{ intros t Le;replace(i+S t)with(S(i+t))by lia;replace(i+p+S t)with(S(i+p+t))by lia.
rewrite !next_cell by lia;f_equal;exact(second_lap i p t Same ltac:(lia)). }
 
assert(Quiet:forall t c,t<=p ->mem(a+(i+p+1+t))c=mem(a+(i+p+1))c).
{ induction t as[|t IH];intros c Le;[now rewrite Nat.add_0_r|].
rewrite<-(IH c ltac:(lia));replace(i+p+1+S t)with(S(i+p+1+t))by lia.
destruct(classic(cell(x(a+(i+p+1+t)))c/\c<>sl(a+(i+p+1+t))))as[[C D]|Out];[|exact(kept(i+p+1+t)c ltac:(lia)Out)].
rewrite(cleared(i+p+1+t)c ltac:(lia)C D).
pose proof(second_lap i p(S t)Same ltac:(lia))as Node;pose proof(Cells t ltac:(lia))as Cell.
replace(i+p+1+t)with(i+p+S t)in*by lia.
rewrite<-Node in C;rewrite<-Cell in D.
pose proof(cleared(i+S t)c ltac:(lia)C D)as Z.
destruct(falls(S(i+S t))(p-1)c ltac:(lia))as[K|K];
replace(S(i+S t)+(p-1))with(i+p+S t)in K by lia;congruence. }
exists(i+p+1),p.
assert(Later:x(a+(i+p+1))=x(a+(i+p+1+p))).
{ pose proof(second_lap i p 1 Same ltac:(lia))as One.
pose proof(second_lap i p(1+p)Same ltac:(lia))as Two.
replace(i+(1+p))with(i+p+1)in Two by lia;replace(i+p+(1+p))with(i+p+1+p)in Two by lia;exact Two. }
split;[exact P|split;[lia|split;[exact Later|split;[|split;[|lia]]]]].
- pose proof(Cells p ltac:(lia))as K;replace(i+S p)with(i+p+1)in K by lia;replace(i+p+S p)with(i+p+1+p)in K by lia;exact K.
- intro c;symmetry;exact(Quiet p c(Nat.le_refl p)).
Qed.
End Walk.
End QdoY.

Module QdoZ.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map alist.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import asm.
Import Qa6G Qli QlY QaN QaP QaD QJ Qh6 QS5 Qdl QU QlM Qh1 QN.
Import Ast.
Import QT QaZ Qay QaP Qc5 Q5L QcS QdU Qaw Qx3.
Import list.
Import Qa6J Qak Qa6H Qa6K Qa6I Qa0 QfR QZ Qa6L QaK Qjr Qa4 Qbf Qa6M Qp4 Qa6N QQ Qa6P Qa6O Qa6Q Qaf Qk9 Qei Qat QaE.
Import finite_map.
Import QN QT Qli Qh1 QlY Qa6M Qa6R Qdl QU Qc9 Qa0Y QO8 QQ QJ Qat Qh6 QaG QaK Qa0 Qa6I Qa6H Qay QaP QfR Qa6L QaFm QaFn QaFo Qqg Qag QS5 QaD QlM QaFp QaFq QDb Q4Z QaFr QaFs QaFv QaFu QaFx QaFw QaFz QaFy QaFt QaG2 Qac Qi0 Qei Qk9 QaE Qa4.
Import FunctionalExtensionality.
Import QaK2 QaK4 Qhm Qnj QaDf QaG3 Qa6T QaG4 Qa7y Qa7z QG QbW QbL QaQp QaK5 QaK3 QaFr QaK1 QaFt.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import Qc7 QdLS QdoO QdLW QbS.
Local Opaque source_work.
Import QdoP QdoQ.

Theorem Yli1 {F}(s t:state 64 F)level:
mapped s ->Ya s(strlit "level")level ->inactive(strlit "go")s ->
evaluate(YsY,s)=(None,t) ->Y5J t \/(empty_step s t/\ bill s YsY<=208/\ forall a,Ya s(strlit "node")a ->memory s a=panSem.Word(n2w 2)).
Proof.
intros M Level Off E;pose proof(proj1 M)as Code.
assert(Keep:forall p(u v:state 64 F),framed(strlit "go")p=true ->inactive(strlit "go")u ->evaluate(p,u)=(None,v) ->inactive(strlit "go")v).
{ intros p u v Fr O R;unfold inactive,Ya in*;rewrite(Ybk(strlit "go")p Fr u v None R I);exact O. }
let p:=eval hnf in YsY in change(evaluate(p,s)=(None,t))in E.
destruct(YcC1 s t E)as(node&N).
pose proof(branch_guard s _ node(n2w 0)N)as Guard;destruct(bool_decide(node=n2w 0))eqn:Null.
- rewrite(YrY _ _ _ _ Guard)in E;left;left;eapply Keep;[|exact Off|exact E];reflexivity.
- rewrite(YnV _ _ _ _ Guard)in E;destruct(YdU _ _ _ _ _ _ E)as(val&fin&Read&Run& ->).
set(entry:=set_var(strlit "k")val s)in*;destruct(YpG _ _ _ _ Run)as(u&Check&Tail).
pose proof(YMt _ _ entry u Code Check)as ->;destruct(YpG _ _ _ _ Tail)as(z&Inval&Choose).
assert(En:Ya entry(strlit "node")node)by(unfold entry,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact N).
destruct(Ybi1 entry z node Code En Inval)as[Loc _].
assert(Same:forall k,k<>strlit "k" ->FLOOKUP(locals z)k=FLOOKUP(locals s)k).
{ intros k D;rewrite Loc;unfold entry;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide _);congruence. }
assert(Cz:code z=Yi)by exact(eq_trans(evaluate_code_invariant _ _ _ _ Inval)Code).
assert(Oz:inactive(strlit "go")z)by(unfold inactive,Ya;rewrite Same by discriminate;exact Off).
assert(Lz:Ya z(strlit "level")level)by(unfold Ya;rewrite Same by discriminate;exact Level).
assert(Mz:mapped z)by exact(YQ _ entry _ _ Inval M).
lazymatch type of Choose with evaluate(?q,_)=_=>set(actions:=q)in*end.
assert(Step:Y5J fin \/(empty_step z fin/\ bill z actions<=134/\ memory s node=panSem.Word(n2w 2))).
{ pose proof Choose as Split1;unfold actions in Split1;rewrite evaluate_eqn in Split1;cbn[evaluate_body]in Split1.
destruct(eval z _)as[[[w]| |]|]eqn:G1 in Split1;try discriminate Split1;destruct(negb _)eqn:B1 in Split1.
- left;left;eapply Keep;[|exact Oz|exact Split1];reflexivity.
- pose proof Split1 as Split2;rewrite evaluate_eqn in Split2;cbn[evaluate_body]in Split2.
destruct(eval z _)as[[[w2]| |]|]eqn:G2 in Split2;try discriminate Split2;destruct(negb _)eqn:B2 in Split2.
+destruct(Ylhq z fin level Mz Lz Oz Split2)as[P|[F0 Cost]];[left;exact P|right;split;[exact F0|]].
split.
2:{ pose proof(QzP.YeVK s _ _ _ _ N Read)as V.
change(val=Val(memory s(node+(n2w 0+n2w 0))%w))in V.
assert(E0:(node+(n2w 0+n2w 0))%w=node)by(rewrite<-(n2w_w2n node),!word_add_n2w,N.add_0_r;reflexivity).
rewrite E0 in V.
destruct(memory s node)as[tag]eqn:Kind;subst val.
- assert(Key:Ya z(strlit "k")tag).
{ unfold Ya;rewrite Loc;unfold entry;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity. }
pose proof(QtB.eq_guard z _ _ _ _ Key G2)as Eq.
destruct(bool_decide _)eqn:B in Eq;[apply bool_decide_spec in B;subst tag;reflexivity|subst w2;vm_compute in B2;discriminate].
}
unfold actions;rewrite(Ylhl _ _ _ _ _ G1),B1,(Ylhl _ _ _ _ _ G2),B2.
eapply N.le_trans with(8+(8+118));[apply N.add_le_mono;[vm_compute;discriminate|apply N.add_le_mono;[vm_compute;discriminate|exact Cost]]|exact(N.le_refl _)].
+left;exact(Yb1C z fin Split2(or_introl Oz)). }
destruct Step as[P|[(n&l&Nz&Lv&Nl&Ns) [Price Kind]]].
+left;exact(Yb18(strlit "k")s fin eq_refl P).
+right;split.
2:{ split;[|intros a Ha;change(Ya s(strlit "node")node)in N;unfold Ya in Ha,N;rewrite N in Ha;injection Ha as<-;exact Kind]. let p:=eval hnf in YsY in change(bill s p<=208).
rewrite(Ylhl _ _ _ _ _ Guard).
eapply N.le_trans with(8+200);[apply N.add_le_mono;[vm_compute;discriminate|]|exact(N.le_refl _)].
eapply N.le_trans;[eapply Ylhk;exact Read|].
eapply N.le_trans with(8+(1+191));[apply N.add_le_mono;[vm_compute;discriminate|]|exact(N.le_refl _)].
fold entry;rewrite(Ylhj _ _ _ _ Check),(Ylhj _ _ _ _ Inval).
apply N.add_le_mono_l.
eapply N.le_trans with(23+(1+(33+134)));[apply N.add_le_mono;[|apply N.add_le_mono_l,N.add_le_mono;[|exact Price]]|exact(N.le_refl _)].
- eapply N.le_trans;[eapply Ylho;[exact M|exact Check|vm_compute;reflexivity]|vm_compute;discriminate].
- eapply N.le_trans;[eapply Ylho;[exact M|exact Inval|vm_compute;reflexivity]|vm_compute;discriminate]. }
exists n,l;unfold Ya in Nz,Lv;rewrite Same in Nz,Lv by discriminate.
split;[exact Nz|split;[exact Lv|split;(eapply YcJ;[discriminate|assumption])]].
Qed.
End QdoZ.

Module Qdoa.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map alist.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import asm.
Import Qa6G Qli QlY QaN QaP QaD QJ Qh6 QS5 Qdl QU QlM Qh1 QN.
Import Ast.
Import QT QaZ Qay QaP Qc5 Q5L QcS QdU Qaw Qx3.
Import list.
Import Qa6J Qak Qa6H Qa6K Qa6I Qa0 QfR QZ Qa6L QaK Qjr Qa4 Qbf Qa6M Qp4 Qa6N QQ Qa6P Qa6O Qa6Q Qaf Qk9 Qei Qat QaE.
Import finite_map.
Import QN QT Qli Qh1 QlY Qa6M Qa6R Qdl QU Qc9 Qa0Y QO8 QQ QJ Qat Qh6 QaG QaK Qa0 Qa6I Qa6H Qay QaP QfR Qa6L QaFm QaFn QaFo Qqg Qag QS5 QaD QlM QaFp QaFq QDb Q4Z QaFr QaFs QaFv QaFu QaFx QaFw QaFz QaFy QaFt QaG2 Qac Qi0 Qei Qk9 QaE Qa4.
Import FunctionalExtensionality.
Import QaK2 QaK4 Qhm Qnj QaDf QaG3 Qa6T QaG4 Qa7y Qa7z QG QbW QbL QaQp QaK5 QaK3 QaFr QaK1 QaFt.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import Qc7 QdLS QdoO QdLW QbS.
Local Opaque source_work.
Import QdoP QdoR QdoZ.
Theorem Yli2 {F}(s t:state 64 F)level:
mapped s ->Ya s(strlit "level")level ->
evaluate(Yea,s)=(None,t) ->~inactive(strlit "go")t ->
(Yqg t "level"<Yqg s "level" \/
(bill s Yea<=268/\ exists node,Ya s(strlit "node")node/\memory s node=panSem.Word(n2w 2) /\Ya t(strlit "level")level/\Ya t(strlit "slot")(node+n2w 48)%w)) /\
(forall slot,Ya s(strlit "slot")slot ->slot<>n2w 0 ->FLOOKUP(locals t)(strlit "result")=FLOOKUP(locals s)(strlit "result")).
Proof.
intros M Level Run On;pose proof(proj1 M)as Code.
destruct(YdU _ _ _ _ _ _ Run)as(x1&u1&R1&Run1& ->).
destruct(YdU _ _ _ _ _ _ Run1)as(x2&u2&R2&Run2& ->).
destruct(YdU _ _ _ _ _ _ Run2)as(x3&u3&R3&Run3& ->).
destruct(YdU _ _ _ _ _ _ Run3)as(x4&u4&R4&Run4& ->).
lazymatch type of Run4 with evaluate(_,?st)=_=>set(entry:=st)in*end.
destruct(YpG _ _ _ _ Run4)as(v&Reset&Rest).
destruct(YpG _ _ _ _ Rest)as(z&Choose&Last).
pose proof Reset as Reset0;destruct(YcX _ _ _ _ Reset)as(zero& [= <-] & ->).
set(mid:=set_var(strlit "go")(ValWord(n2w 0))entry)in*.
assert(Keep:forall k,~List.In k(map strlit["r";"next_node";"next_slot";"next_level";"go"]) ->FLOOKUP(locals mid)k=FLOOKUP(locals s)k).
{ intros k Out;cbn in Out;unfold mid,entry;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;repeat(destruct(decide _);[exfalso;subst;tauto|]);reflexivity. }
assert(Out:forall k,~List.In k(map strlit["r";"next_node";"next_slot";"next_level"]) ->
FLOOKUP(locals(YcQ s(YcQ(set_var(strlit "r")x1 s)(YcQ(set_var(strlit "next_node")x2(set_var(strlit "r")x1 s))(YcQ(set_var(strlit "next_slot")x3(set_var(strlit "next_node")x2(set_var(strlit "r")x1 s)))u4(strlit "next_level"))(strlit "next_slot"))(strlit "next_node"))(strlit "r")))k=FLOOKUP(locals u4)k).
{ intros k O;cbn in O;rewrite !Yb0c by(intros<-;tauto);reflexivity. }
assert(Lm:Ya mid(strlit "level")level)by(unfold Ya;rewrite Keep by(cbn;intuition discriminate);exact Level).
assert(Om:inactive(strlit "go")mid)by(unfold inactive,mid;apply YaS).
assert(Go:~inactive(strlit "go")u4).
{ intro O;apply On;unfold inactive,Ya in*;rewrite Out by(cbn;intuition discriminate);exact O. }
pose proof(Yli1 mid z level M Lm Om Choose)as Step.
change(evaluate(YZf,z)=(None,u4))in Last.
pose proof Last as Tail;rewrite insertion_tail_shape in Tail;destruct(YpG _ _ _ _ Tail)as(w&Parent&Rotate).
split.
- destruct Step as[Fall|[(node&lv&Nm&Lv&Nl&Ns) [Price Kind]]].
+destruct(Yb1H z u4 Fall Last)as[O|Less];[contradiction|left].
rewrite(remaining_frame u4 _ "level")by(apply Out;cbn;intuition discriminate).
assert(Sz:Yqg z "level"=Yqg s "level").
{ apply remaining_frame;[rewrite(Ybk(strlit "klen")YsY eq_refl mid z None Choose I)|rewrite(Ybk(strlit "level")YsY eq_refl mid z None Choose I)];apply Keep;cbn;intuition discriminate. }
rewrite<-Sz;exact Less.
+right;split.
{ eapply N.le_trans;[eapply Ylhk;exact R1|].
eapply N.le_trans with(2+266);[apply N.add_le_mono;[exact(N.le_refl _)|]|exact(N.le_refl _)].
eapply N.le_trans;[eapply Ylhk;exact R2|].
eapply N.le_trans with(2+264);[apply N.add_le_mono;[exact(N.le_refl _)|]|exact(N.le_refl _)].
eapply N.le_trans;[eapply Ylhk;exact R3|].
eapply N.le_trans with(2+262);[apply N.add_le_mono;[exact(N.le_refl _)|]|exact(N.le_refl _)].
eapply N.le_trans;[eapply Ylhk;exact R4|].
eapply N.le_trans with(2+260);[apply N.add_le_mono;[exact(N.le_refl _)|]|exact(N.le_refl _)].
fold entry;rewrite(Ylhj _ _ _ _ Reset0);fold mid;rewrite(Ylhj _ _ _ _ Choose).
eapply N.le_trans with(1+(2+(1+(208+48))));[|exact(N.le_refl _)].
apply N.add_le_mono_l,N.add_le_mono.
- unfold bill;rewrite Ybb;exact(N.le_refl _).
- apply N.add_le_mono_l,N.add_le_mono;[exact Price|].
assert(Mz:mapped z)by exact(YQ _ mid _ _ Choose M).
eapply N.le_trans;[eapply Ylho;[exact Mz|exact Last|vm_compute;reflexivity]|vm_compute;discriminate]. }
exists node.
assert(Lv':lv=level)by(unfold Ya in*;rewrite Lm in Lv;injection Lv as EqL;exact(eq_sym EqL));subst lv.
split;[unfold Ya in*;rewrite Keep in Nm by(cbn;intuition discriminate);exact Nm|].
split;[exact(Kind node Nm)|].
assert(Nw:Ya w(strlit "next_level")level/\Ya w(strlit "next_slot")(node+n2w 48)%w).
{ unfold Ya;rewrite(Ybk(strlit "next_level")Y4m eq_refl z w None Parent I),(Ybk(strlit "next_slot")Y4m eq_refl z w None Parent I);exact(conj Nl Ns). }
destruct(YpG _ _ _ _ Rotate)as(a&A&Ra);destruct(YpG _ _ _ _ Ra)as(b&B&C).
destruct(YcX _ _ _ _ A)as(va&Va& ->);destruct(YcX _ _ _ _ B)as(vb&Vb& ->);destruct(YcX _ _ _ _ C)as(vc&Vc& ->).
destruct Nw as[Nw1 Nw2];unfold Ya in Nw1,Nw2;cbn[eval set_var set_locals locals]in Vb,Vc.
rewrite !FLOOKUP_UPDATE in Vb,Vc;cbn in Vb,Vc;rewrite Nw2 in Vb;rewrite Nw1 in Vc;injection Vb as<-;injection Vc as<-.
split;unfold Ya;rewrite Out by(cbn;intuition discriminate);cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;reflexivity.
- intros slot Sl Nz;rewrite Out by(cbn;intuition discriminate).
rewrite(Ybk(strlit "result")Ybth eq_refl w u4 None Rotate I).
assert(Sz:Ya z(strlit "slot")slot).
{ unfold Ya;rewrite(Ybk(strlit "slot")YsY eq_refl mid z None Choose I),Keep by(cbn;intuition discriminate);exact Sl. }
assert(Rz:FLOOKUP(locals z)(strlit "result")=FLOOKUP(locals s)(strlit "result")).
{ rewrite(Ybk(strlit "result")YsY eq_refl mid z None Choose I);apply Keep;cbn;intuition discriminate. }
rewrite<-Rz;unfold Y4m in Parent.
pose proof(branch_guard z _ slot(n2w 0)Sz)as Guard;destruct(bool_decide(slot=n2w 0))eqn:Eq;[apply bool_decide_spec in Eq;contradiction|].
rewrite(YnV _ _ _ _ Guard)in Parent;lazymatch type of Parent with evaluate(?q,z)=_=>exact(Ybk(strlit "result")q eq_refl z w None Parent I)end.
Qed.
End Qdoa.

Module Qdob.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map alist.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import asm.
Import Qa6G Qli QlY QaN QaP QaD QJ Qh6 QS5 Qdl QU QlM Qh1 QN.
Import Ast.
Import QT QaZ Qay QaP Qc5 Q5L QcS QdU Qaw Qx3.
Import list.
Import Qa6J Qak Qa6H Qa6K Qa6I Qa0 QfR QZ Qa6L QaK Qjr Qa4 Qbf Qa6M Qp4 Qa6N QQ Qa6P Qa6O Qa6Q Qaf Qk9 Qei Qat QaE.
Import finite_map.
Import QN QT Qli Qh1 QlY Qa6M Qa6R Qdl QU Qc9 Qa0Y QO8 QQ QJ Qat Qh6 QaG QaK Qa0 Qa6I Qa6H Qay QaP QfR Qa6L QaFm QaFn QaFo Qqg Qag QS5 QaD QlM QaFp QaFq QDb Q4Z QaFr QaFs QaFv QaFu QaFx QaFw QaFz QaFy QaFt QaG2 Qac Qi0 Qei Qk9 QaE Qa4.
Import FunctionalExtensionality.
Import QaK2 QaK4 Qhm Qnj QaDf QaG3 Qa6T QaG4 Qa7y Qa7z QG QbW QaQp QaK5 QaK3 QaFr QaK1 QaFt QdLV QdLW QdLX.
Import SourceSemantics.
Import QbL Qit Qhm QaFq.

Open Scope N_scope.
Local Opaque evaluate Yi source_work.
Import QdLY QdoY QdoU Qdoa.
Section Count.
Context {F:Type} (entry:state 64 F) (extra:state 64 F->Prop) (top:N).
Local Abbreviation walking:=(QdLY.walking entry extra).
Theorem triple_rounds f m r t:rounds YeY Yea walking f m r t ->r<>Some TimeOut ->
Yqg(f 0%nat)"level"<=top ->N.of_nat m<=(top+1)*(triple_limit+four_limit+3).
Proof.
intros Rounds NT Top.
assert(Facts:forall i,(i<m)%nat ->Y3T entry(f i) /\evaluate(Yea,dec_clock(f i))=(None,f(S i)) /\Y3T entry(f(S i))).
{ intros i Hi;destruct Rounds as[All Next];destruct(Next i Hi)as(_&res&Run&Rep).
rewrite(YkVZ _ _ _ Run Rep)in Run.
split;[exact(proj1(proj1(All i ltac:(lia))))|split;[exact Run|exact(proj1(proj1(All(S i)ltac:(lia))))]]. }
set(extra_cells:=N.to_nat four_limit).
set(cells:=N.to_nat triple_limit).
set(level:=fun i=>N.to_nat(Yqg(f i)"level")).
assert(Keep:forall i,(i<m)%nat ->Yqg(f(S i))"level"<Yqg(f i)"level" \/
(Yqg(f(S i))"level"=Yqg(f i)"level" /\FLOOKUP(locals(f(S i)))(strlit "level")=FLOOKUP(locals(f i))(strlit "level") /\
exists node,Ya(f i)(strlit "node")node/\Ya(f(S i))(strlit "slot")(node+n2w 48)%w)).
{ intros i Hi;destruct(Facts i Hi)as(R&E&R').
destruct(round_facts entry _ _ R E R')as(node&slot&lv&node' &slot' &N&S&L&N' &S' &_&_&_&_&_& [Fall|[Lv Sl]]);[left;exact Fall|right].
assert(Eq:FLOOKUP(locals(f(Datatypes.S i)))(strlit "level")=FLOOKUP(locals(f i))(strlit "level"))by(unfold Ya in*;congruence).
split;[apply remaining_frame;[exact(Ybk(strlit "klen")Yea eq_refl _ _ _ E I)|exact Eq]|split;[exact Eq|]].
exists node;split;[exact N|subst slot';exact S']. }
assert(Bound:(m<=(N.to_nat top+1)*(cells+extra_cells+3))%nat).
{ apply(YkVJ level(cells+extra_cells+3) (N.to_nat top)0 m).
- intros i Hi;cbn[Nat.add];unfold level;destruct(Keep i Hi)as[Less|(Same&_)];lia.
- unfold level;lia.
- intros b _ Hb;cbn[Nat.add]in Hb.
destruct(Nat.lt_ge_cases(level(b+(cells+extra_cells+3))%nat)(level b))as[Good|Bad];[exact Good|exfalso].
assert(Mono:forall i d,(i+d<=m)%nat ->(level(i+d)%nat<=level i)%nat).
{ intros i d;induction d as[|d IH];intro H;[rewrite Nat.add_0_r;reflexivity|].
specialize(IH ltac:(lia));replace(i+Datatypes.S d)%nat with(Datatypes.S(i+d))by lia.
unfold level in*;destruct(Keep(i+d)%nat ltac:(lia))as[Less|(Same&_)];lia. }
assert(Flat:forall i,(i<cells+extra_cells+3)%nat ->Yqg(f(Datatypes.S(b+i)))"level"=Yqg(f(b+i)%nat)"level").
{ intros i Hi;destruct(Keep(b+i)%nat ltac:(lia))as[Less|(Same&_)];[exfalso|exact Same].
pose proof(Mono b i ltac:(lia))as A;pose proof(Mono(Datatypes.S(b+i))(cells+extra_cells+3-Datatypes.S i)%nat ltac:(lia))as B.
replace(Datatypes.S(b+i)+(cells+extra_cells+3-Datatypes.S i))%nat with(b+(cells+extra_cells+3))%nat in B by lia.
unfold level in*;lia. }
assert(Zero:forall i,(i<cells+extra_cells+3)%nat ->FLOOKUP(locals(f(Datatypes.S(b+i))))(strlit "level")=FLOOKUP(locals(f(b+i)%nat))(strlit "level") /\
exists node,Ya(f(b+i)%nat)(strlit "node")node/\Ya(f(Datatypes.S(b+i)))(strlit "slot")(node+n2w 48)%w).
{ intros i Hi;pose proof(Flat i Hi)as Eq;destruct(Keep(b+i)%nat ltac:(lia))as[Less|(_&Rest)];[lia|exact Rest]. }
set(x:=fun i=>YcCE(f i)"node");set(sl:=fun i=>YcCE(f i)"slot").
assert(Dom:forall i,(i<cells+extra_cells+3)%nat ->ordinaryDomain(x(b+i)%nat)).
{ intros i Hi;destruct(Facts(b+i)%nat ltac:(lia))as(R&E&R').
destruct(round_facts entry _ _ R E R')as(node&slot&lv&node' &slot' &N&_&_&_&_&D&_).
unfold x;rewrite(YJb _ _ _ N);exact D. }
assert(Cell:forall i,(i<cells+extra_cells+3)%nat ->sl(Datatypes.S(b+i))=(x(b+i)%nat+n2w 48)%w).
{ intros i Hi;destruct(Zero i Hi)as(_&node&N&S);unfold x,sl;rewrite(YJb _ _ _ N),(YJb _ _ _ S);reflexivity. }
assert(Mem:forall i c,(i<cells+extra_cells+3)%nat ->memory(f(Datatypes.S(b+i)))c=
if bool_decide(Ybu7(sl(b+i)%nat)(x(b+i)%nat)c)then panSem.Word(n2w 0)else memory(f(b+i)%nat)c).
{ intros i c Hi;destruct(Facts(b+i)%nat ltac:(lia))as(R&E&R').
destruct(round_facts entry _ _ R E R')as(node&slot&lv&node' &slot' &N&S&_&_&_&_&Data&_).
unfold x,sl;rewrite(YJb _ _ _ N),(YJb _ _ _ S);exact(Data c). }
destruct(Yli0(panSem.Word(n2w 0:word 64)) (fun w:word 64=>panSem.Word w) (fun w:word 64=>(w+n2w 24)%w) (fun w:word 64=>(w+n2w 48)%w)Ybu1 x sl(fun i=>memory(f i))cells_plus b(cells+extra_cells+2)cells(panSem.Word(n2w 2))advance extra_cells)
as(i&p&P&Le&Xs&Sls&Mems&One).
+intros u v Eq;injection Eq;auto.
+intros i Hi;apply node_triple_listed,Dom;lia.
+exact cells_size.
+intros u v H;apply WORD_EQ_ADD_RCANCEL in H;exact H.
+intro u;rewrite<-WORD_ADD_ASSOC,word_add_n2w;reflexivity.
+intro u;right;right;reflexivity.
+intros u v H;apply WORD_EQ_ADD_RCANCEL in H;exact H.
+intros i Hi.
destruct(Facts(b+i)%nat ltac:(lia))as(R&E&R').
destruct R as[(Map&Link&Slots&Fr)Flag].
destruct(Slots(strlit "level")ltac:(cbn;tauto))as(level0&Lv).
assert(On:~inactive(strlit "go")(f(Datatypes.S(b+i)))).
{ destruct R' as(_&Go);unfold inactive,Ya in*;rewrite Go;intro B;injection B as B;vm_compute in B;discriminate. }
destruct(Yli2(dec_clock(f(b+i)%nat))_ level0 Map Lv E On)as[[Step|[Low(node&Nm&Tag&_)]]_].
*change(Yqg(f(Datatypes.S(b+i)))"level"<Yqg(f(b+i)%nat)"level")in Step;rewrite(Flat i ltac:(lia))in Step;lia.
*change(Ya(f(b+i)%nat)(strlit "node")node)in Nm;unfold x;rewrite(YJb _ _ _ Nm);exact Tag.
+intro Ztag;injection Ztag as Zt;change(2=0)in Zt;discriminate.
+intros i Hi Nil;exact(not_tag _(Dom i ltac:(lia)) (f_equal(fun l:panSem.word_lab 64=>match l with panSem.Word w=>w end)Nil)).
+intros i Hi Nil;exact(proj1(YkVU _(Dom i ltac:(lia))) (f_equal(fun l:panSem.word_lab 64=>match l with panSem.Word w=>w end)Nil)).
+intros i Hi;rewrite Nat.add_succ_r;exact(Cell i ltac:(lia)).
+intros i Hi;rewrite Nat.add_succ_r;destruct(Facts(b+i)%nat ltac:(lia))as(R&E&R').
destruct(round_facts entry _ _ R E R')as(node&slot&lv&node' &slot' &N&S&_&N' &S' &_&_&Link&_).
pose proof(Cell i ltac:(lia))as C;pose proof(YkVU _(Dom i ltac:(lia)))as(_&Nz&_).
pose proof(YkVU _(Dom(Datatypes.S i)ltac:(lia)))as(Nx&_);rewrite Nat.add_succ_r in Nx.
unfold x,sl in*;rewrite(YJb _ _ _ N')in*;rewrite(YJb _ _ _ S')in*;apply Link;[rewrite C;exact Nz|exact Nx].
+intros i c Hi C D;rewrite Nat.add_succ_r,(Mem i c ltac:(lia)),(proj2(bool_decide_spec _));[reflexivity|split;[exact C|tauto]].
+intros i c Hi No;rewrite Nat.add_succ_r,(Mem i c ltac:(lia)).
destruct(bool_decide _)eqn:Rep;[|reflexivity];apply bool_decide_spec in Rep as[C D];exfalso;apply No;split;[exact C|].
intros ->;apply D;split;[|reflexivity];intro Z;rewrite Z in C;exact(proj2(proj2(YkVU _(Dom i ltac:(lia))))C).
+intros u v H;unfold advance in H;apply WORD_EQ_ADD_RCANCEL in H;exact H.
+intros i Hi;apply advanced_listed;apply Dom;lia.
+exact advance_cache.
+exact four_size.
+fold cells extra_cells;lia.
+assert(Later:forall q,(i+q<=cells+extra_cells+2)%nat ->
FLOOKUP(locals(f(b+(i+q))%nat))(strlit "level")=FLOOKUP(locals(f(b+i)%nat))(strlit "level") /\
FLOOKUP(locals(f(b+(i+q))%nat))(strlit "result")=FLOOKUP(locals(f(b+i)%nat))(strlit "result") /\
Ybud(f(b+(i+q))%nat)=Ybud(f(b+i)%nat)).
{ induction q as[|q IH];intro Hq;[rewrite Nat.add_0_r;auto|].
destruct(IH ltac:(lia))as(A&B&C);replace(b+(i+Datatypes.S q))%nat with(Datatypes.S(b+(i+q)))by lia.
destruct(Zero(i+q)%nat ltac:(lia))as[Lv _];destruct(Facts(b+(i+q))%nat ltac:(lia))as(R&E&R').
destruct(round_facts entry _ _ R E R')as(node&slot&lv&node' &slot' &N&S&_&_&_&_&_&_&Amb&Res&_).
split;[congruence|split;[|congruence]].
rewrite Res;[exact B|].
pose proof(Cell(i+q-1)%nat ltac:(lia))as Sl;replace(Datatypes.S(b+(i+q-1)))%nat with(b+(i+q))%nat in Sl by lia.
unfold sl in Sl;rewrite(YJb _ _ _ S)in Sl;rewrite Sl.
exact(proj1(proj2(YkVU _(Dom(i+q-1)%nat ltac:(lia))))). }
destruct(Later p ltac:(lia))as(Lv&Res&Amb).
pose proof(proj1(Facts(b+i)%nat ltac:(lia)))as R1;pose proof(proj1(Facts(b+(i+p))%nat ltac:(lia)))as R2.
refine(YkVP YeY Yea walking f m r t(b+i)p Rounds NT P ltac:(lia)_).
replace(b+i+p)%nat with(b+(i+p))%nat by lia.
apply(YcCP entry _ _ R1 R2).
*apply YkVY;intros k K;cbn[YcCN List.map List.In]in K.
destruct R1 as[(_&_&W1&_)_];destruct R2 as[(_&_&W2&_)_].
destruct K as[<-|[<-|[<-|[<-|[]]]]];[| |symmetry;exact Lv|symmetry;exact Res].
-- destruct(W1(strlit "node")ltac:(cbn;tauto))as(u&U);destruct(W2(strlit "node")ltac:(cbn;tauto))as(v&V).
unfold x in Xs;rewrite(YJb _ _ _ U),(YJb _ _ _ V)in Xs;unfold Ya in U,V;rewrite U,V,Xs;reflexivity.
-- destruct(W1(strlit "slot")ltac:(cbn;tauto))as(u&U);destruct(W2(strlit "slot")ltac:(cbn;tauto))as(v&V).
unfold sl in Sls;rewrite(YJb _ _ _ U),(YJb _ _ _ V)in Sls;unfold Ya in U,V;rewrite U,V,Sls;reflexivity.
*unfold Ybv9;f_equal;[apply functional_extensionality;exact Mems|symmetry;exact Amb]. }
unfold cells,extra_cells in Bound;lia.
Qed.

End Count.
End Qdob.

Module Qdoc.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map alist.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import asm.
Import Qa6G Qli QlY QaN QaP QaD QJ Qh6 QS5 Qdl QU QlM Qh1 QN.
Import Ast.
Import QT QaZ Qay QaP Qc5 Q5L QcS QdU Qaw Qx3.
Import list.
Import Qa6J Qak Qa6H Qa6K Qa6I Qa0 QfR QZ Qa6L QaK Qjr Qa4 Qbf Qa6M Qp4 Qa6N QQ Qa6P Qa6O Qa6Q Qaf Qk9 Qei Qat QaE.
Import finite_map.
Import QN QT Qli Qh1 QlY Qa6M Qa6R Qdl QU Qc9 Qa0Y QO8 QQ QJ Qat Qh6 QaG QaK Qa0 Qa6I Qa6H Qay QaP QfR Qa6L QaFm QaFn QaFo Qqg Qag QS5 QaD QlM QaFp QaFq QDb Q4Z QaFr QaFs QaFv QaFu QaFx QaFw QaFz QaFy QaFt QaG2 Qac Qi0 Qei Qk9 QaE Qa4.
Import FunctionalExtensionality.
Import QaK2 QaK4 Qhm Qnj QaDf QaG3 Qa6T QaG4 Qa7y Qa7z QG QbW QaQp QaK5 QaK3 QaFr QaK1 QaFt QdLV QdLW QdLX.
Import SourceSemantics.
Import QbL Qit Qhm QaFq.

Open Scope N_scope.
Local Opaque evaluate Yi source_work.
 
Import QdLY QdoP QdoS QdoT QdoU Qdob.
Section Count.
Context {F:Type} (entry:state 64 F) (extra:state 64 F->Prop) (top last cheap:N).
Let loop:=While YeY Yea.
Local Abbreviation walking:=(QdLY.walking entry extra).
Hypothesis extra_next:forall s u,walking s ->0<clock s ->evaluate(Yea,dec_clock s)=(None,u) ->Y3T entry u ->extra u.
Hypothesis price_last:forall s res u k,walking s ->0<clock s ->evaluate(Yea,dec_clock s)=(res,u) ->res<>Some TimeOut ->
source_work YI Yea(dec_clock s)=Some k ->k<=last.
Hypothesis price_next:forall s u k,walking s ->0<clock s ->evaluate(Yea,dec_clock s)=(None,u) ->walking u ->
source_work YI Yea(dec_clock s)=Some k ->k<=cheap.

Theorem priced_descent s r t k:walking s ->Yqg s "level"<=top ->
evaluate(loop,s)=(r,t) ->r<>Some TimeOut ->source_work YI loop s=Some k ->
k<=4+(4+last)+(top+1)*(triple_limit+four_limit+3)*(4+268)+top*cheap.
Proof.
intros V Top E NT W.
destruct(Ylht YeY Yea walking last 268(fun z=>Yqg z "level"*cheap))with(s:=s)(r:=r)(t:=t)(k:=k)as(m&f&Zero&Rounds&Cost);try assumption.
- intros a res u A Pos Run Rep;pose proof(YkVZ _ _ _ Run Rep);subst res.
destruct(YkVa entry a u(proj1 A)Run)as[U|Off];[left;split;[exact U|exact(extra_next a u A Pos Run U)]|right;exact Off].
- intros a res u j A Pos Run Rep U J;pose proof(YkVZ _ _ _ Run Rep);subst res;pose proof(price_next a u j A Pos Run U J)as Full.
destruct(proj1 A)as[(Map&Link&Slots&Fr)Flag].
destruct(Slots(strlit "level")ltac:(cbn;tauto))as(level&Lv).
assert(On:~inactive(strlit "go")u).
{ destruct(proj1 U)as(_&Go);unfold inactive,Ya in*;rewrite Go;intro B;injection B as B;vm_compute in B;discriminate B. }
destruct(Ylhs(dec_clock a)u level Map Lv Run On)as[[Step|[Low(node&_&Future&_)]]_].
+change(Yqg u "level"<Yqg a "level")in Step;nia.
+rewrite(billed _ _)in J;injection J as<-.
assert(Eq:Yqg u "level"=Yqg a "level").
{ apply remaining_frame;[exact(Ybk(strlit "klen")Yea eq_refl _ _ _ Run I)|].
unfold Ya in*;rewrite Future,Lv;reflexivity. }
rewrite Eq;lia.
- rewrite<-Zero in Top,Cost;pose proof(triple_rounds entry extra top f m r t Rounds NT Top)as M.
change(YI(While YeY Yea))with 4 in Cost;nia.
Qed.
End Count.
End Qdoc.

Module Qdod.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map alist.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import asm.
Import Qa6G Qli QlY QaN QaP QaD QJ Qh6 QS5 Qdl QU QlM Qh1 QN.
Import Ast.
Import QT QaZ Qay QaP Qc5 Q5L QcS QdU Qaw Qx3.
Import list.
Import Qa6J Qak Qa6H Qa6K Qa6I Qa0 QfR QZ Qa6L QaK Qjr Qa4 Qbf Qa6M Qp4 Qa6N QQ Qa6P Qa6O Qa6Q Qaf Qk9 Qei Qat QaE.
Import finite_map.
Import QN QT Qli Qh1 QlY Qa6M Qa6R Qdl QU Qc9 Qa0Y QO8 QQ QJ Qat Qh6 QaG QaK Qa0 Qa6I Qa6H Qay QaP QfR Qa6L QaFm QaFn QaFo Qqg Qag QS5 QaD QlM QaFp QaFq QDb Q4Z QaFr QaFs QaFv QaFu QaFx QaFw QaFz QaFy QaFt QaG2 Qac Qi0 Qei Qk9 QaE Qa4.
Import FunctionalExtensionality.
Import QaK2 QaK3 QaK4 Qhm Qnj QaDf QaG3 Qa6T QaK1 QaK5 QaG4 Qa7y Qa7z QG QbW QdLY QdLS QdLT QdLR QaQq QaK6 QxH QGz QhL QbS QbL Qc7 QaE.
Open Scope N_scope.
Local Opaque evaluate Yi source_work Yea.
 
Import Qdoc QdoU.
Definition capped_loop:=4+(4+YkUl)+(64+1)*(triple_limit+four_limit+3)*(4+268)+64*next_row.
Section Insertion.
Context {F:Type} (start:state 64 F).
Let root:=QG.entry_call.
Hypothesis M0:mapped start.
Hypothesis B0:base_addr start=n2w 2701131776.
Lemma running_guard(s u:state 64 F):Y3T s u ->exists w,eval u YeY=Some(ValWord w) /\w<>n2w 0.
Proof.
intros(_&G);exists(n2w 1);unfold Ya in G;cbn[YeY Yx8 eval];rewrite G;split;[reflexivity|].
intro E;apply(f_equal w2n)in E;vm_compute in E;discriminate E.
Qed.
Theorem capped_loop_work s:reached root start(While YeY Yea)s ->mapped s ->Y3T s s ->
Qc9.YbL s(While YeY Yea)capped_loop.
Proof.
intros At M Run r t k E NT W.
set(extra:=fun u=>reached root start(While YeY Yea)u/\mapped u).
assert(Row:forall u,walking s extra u ->0<clock u ->reached root start Yea(dec_clock u) /\mapped(dec_clock u)).
{ intros u(R&A&Mu)Pos;destruct(running_guard s u R)as(w&G&Nz);split;[|exact Mu].
exact(reached_child _ _ _ _ _ _ A(while_body_run YeY Yea u w G Nz ltac:(lia))). }
refine(Qdoc.priced_descent s extra 64 YkUl next_row _ _ _ s r t k _ _ E NT W).
- intros a u(R&A&Ma)Pos Rn U;destruct(running_guard s a R)as(w&G&Nz);split.
+exact(reached_child _ _ _ _ _ _ A(while_next_run YeY Yea a w None u G Nz ltac:(lia)Rn(or_introl eq_refl))).
+exact(YQ _ _ _ _ Rn(Ma:mapped(dec_clock a))).
- intros a res u j A Pos Rn Ok J;destruct(Row a A Pos)as(Ra&Ma);exact(YkUr start M0 B0 _ _ _ _ Ra Ma Rn Ok J).
- intros a u j A Pos Rn(U&_)J;destruct(Row a A Pos)as(Ra&Ma);refine(next_row_price start M0 B0 _ Ra Ma u j Rn _ J).
intro Off;destruct U as(_&G);unfold inactive,Ya,go_key in*;rewrite G in Off;injection Off as Off;vm_compute in Off;discriminate Off.
- split;[exact Run|split;[exact At|exact M]].
- destruct(YcZk start s M0 B0 At)as[Off|Rest].
+exfalso;destruct Run as(_&G);unfold inactive,Ya in*;rewrite G in Off;injection Off as Off;vm_compute in Off;discriminate Off.
+destruct(YkUA start s(proj1 M0)At)as(len&L&Small).
unfold YMq at 1 in Rest;unfold Yuv in Rest;unfold Ya in L;rewrite L in Rest;cbn[ValWord]in Rest;lia.
Qed.
Lemma declared_step key sh e q s n:reached root start(Dec key sh e q)s ->
(forall v,eval s e=Some v ->reached root start q(set_var key v s) ->Qc9.YbL(set_var key v s)q n) ->
Qc9.YbL s(Dec key sh e q)((1+operand_steps e)+n).
Proof.
intros R Step;apply YaPd;intros v V Sh;apply(Step v V);refine(reached_child _ _ _ _ _ _ R(dec_run _ _ _ _ _ _ V _));symmetry;exact Sh.
Qed.
Theorem broken_loop_work s:reached root start(While YeY Yea)s ->mapped s ->(~exists n,Ya s(strlit "node")n) ->
Qc9.YbL s(While YeY Yea) (8+YkUl).
Proof.
intros At M Bad r t k E NT W.
assert(B:k<=YI(While YeY Yea)+(YI(While YeY Yea)+YkUl)*1).
{ eapply(Ynt YI YeY Yea(fun st j=>st=s/\j=1)YkUl);[|split;reflexivity|exact E|exact NT|exact W].
intros st j x res u[-> ->]G NZ Pos Rn Ok;split.
- intros h H;refine(YkUr start M0 B0(dec_clock s)_ _ _ _(M:mapped(dec_clock s))Rn Ok H).
exact(reached_child _ _ _ _ _ _ At(while_body_run YeY Yea s x G NZ ltac:(lia))).
- destruct res as[o|];[destruct o|];try reflexivity;exfalso;first[exact(YbvD _ _ Rn)|exact(Bad(YcC3(dec_clock s)u Rn))]. }
change(YI(While YeY Yea))with 4 in B;lia.
Qed.
Definition capped_insertion:=3*2+(1+capped_loop+(1+1)).
Lemma insertion_shape:Yh guestFn__mpt_insert_node=Dec(strlit "result")One(panLang.Const(n2w 0)) (Dec(strlit "slot")One(panLang.Const(n2w 0))
(Dec(strlit "go")One(panLang.Const(n2w 1)) (Seq(While YeY Yea) (panLang.Return(Var Local(strlit "result")))))).
Proof. reflexivity. Qed.
Theorem capped_insert_budget:Yb2 root start(Yh guestFn__mpt_insert_node)capped_insertion.
Proof.
intros s r t k At M;revert r t k;change(Qc9.YbL s(Yh guestFn__mpt_insert_node)capped_insertion).
destruct(YbGU start s(proj1 M0)At)as(len&K&Level&Bound).
rewrite insertion_shape in At|-*.
change capped_insertion with((1+1)+((1+1)+((1+1)+(1+capped_loop+(1+1))))).
apply(declared_step _ _ _ _ s _ At);intros x X R1;injection X as<-.
apply(declared_step _ _ _ _ _ _ R1);intros y Y R2;injection Y as<-.
apply(declared_step _ _ _ _ _ _ R2);intros z Z R3;injection Z as<-.
lazymatch type of R3 with reached _ _ _ ?st=>set(entry:=st)in*end.
assert(Loop:reached root start(While YeY Yea)entry)by exact(reached_child _ _ _ _ _ _ R3(seq_left_run _ _ _)).
intros r t k E NT W;refine(YaIX(While YeY Yea) (Var Local(strlit "result"))entry t r k capped_loop _ E NT W).
destruct(classical_dec(exists node,Ya s(strlit "node")node))as[[node Node]|Bad].
- refine(capped_loop_work entry Loop M _).
assert(Scalars:YbuS YbuR entry).
{ intros key In;cbn[YbuR List.map List.In]in In;destruct In as[<-|[<-|[<-|[<-|[<-|[]]]]]];
unfold Ya,entry;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;
first[exists node;exact Node|exists(n2w 0);exact Level|eexists;reflexivity]. }
assert(Link:Ybu6 entry).
{ left;exists(n2w 0),node;unfold Ya,entry;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;
split;[reflexivity|split;[exact Node|congruence]]. }
split;[exact(conj M(conj Link(conj Scalars(fun k _=>eq_refl))))|unfold Ya,entry;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity].
- intros o u h Eo No Ho;refine(N.le_trans _ _ _(broken_loop_work entry Loop M _ o u h Eo No Ho)_);[|unfold capped_loop;lia].
intros(n&N);apply Bad;exists n;unfold Ya in*;unfold entry in N;cbn[set_var set_locals locals]in N;rewrite !FLOOKUP_UPDATE in N;exact N.
Qed.
End Insertion.
Definition insertion_literal:=Eval vm_compute in capped_insertion.
Eval vm_compute in(insertion_literal,N.log2 insertion_literal).


Print insertion_literal.
End Qdod.

Module Qdoe.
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
Import QT QU QaK QaZ QN QbL Qbc Qt6 QqA Qdl Qa0 QZ Qay.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import Qgv Qaw Qhq Qav QcK Qa7Q QiZ QdI QQ Qfw Qa7R QfR QaG Qo9 QiS Q7v Qae QKJ.
Import alist.
Import Qk7 Qa7S Qa7T QZ Qo9 Qaw QaD QGk QJ QU Qdl QaP QbL Qa0 QE2 Qnb Qag QcD QY Qip Qa7V Qa7W Qfu QHv Qaf Qh1 Qk9 Qei QbW QnN QnC Qli Qa6E QQ Qat Qc2 QlY Qhm Qe5 QaK QaE QiQ QaDf QaDe Qlo QaDd QaJE QaJC QhL QGz Qc9 Qc7 QaJG QaJz Qnj Qi0 QcV QbS Qa6S QAQ QbK QkJ Qvl Qj9 QG QaF9 Qa7z Qa6R QaFl QaG4 Qa7q QaJF QaDg QIj Qab QaK0 QaK6 QeM QeO Qoq Qlh QdLb QdLZ QdLd QEA QdLi QdLj QmB QaeX QEM QkL Qqt Qau Qaj Qfm.
Open Scope N_scope.
Import QFB QdTh.
Theorem deletion_covered:YjF(Yh guestFn__mpt_delete_node_body)deletion_literal.
Proof.
refine(YbZ _ _ _(YaA _ _ Yhr(YaA _ _ Yc3 YkVe)));intros input ctxt s0 k(D& (M&_) &Descent);unfold start_setup in D.
set(start:=set_clock k s0)in*.
pose proof(Yae _ _ _ D)as B;change(base_addr start=n2w 2701131776)in B.
change deletion_literal with small_deletion;exact(Yl5c start M B Descent).
Qed.
Local Transparent over walk_row YbFg.
Import Qdod.
Theorem insert_covered:YjF(Yh guestFn__mpt_insert_node)insertion_literal.
Proof.
refine(YbZ _ _ _(YaA _ _ Yhr Yc3));intros input ctxt s0 k(D&M&_);unfold start_setup in D.
pose proof(Yae _ _ _ D)as B;change(base_addr(set_clock k s0)=n2w 2701131776)in B.
exact(capped_insert_budget(set_clock k s0)M B).
Qed.

Definition trie_layers:list(mlstring*N):=[(strlit "_mpt_insert_node",insertion_literal);(strlit "_mpt_delete_node_body",deletion_literal);(strlit "_node_rlp_fill",Qdo5.fill_price)].
Definition leaf_cost(m:list(mlstring*N))p:=match Ymv(over m)2 p with Some k=>k|None=>0 end.
Definition Yli3:=(strlit "_mpt_delete_node",deletion_literal+33)::trie_layers.
Definition Yli4:N:=Eval vm_compute in leaf_cost Yli3(Yh guestFn_node_rlp).
Definition Yli5:=(strlit "node_rlp",Yli4)::Yli3.
Definition Yli6:N:=Eval vm_compute in leaf_cost Yli5(Yh guestFn_node_hash).
Definition set_price:N:=Eval vm_compute in match Ymv(over([(strlit "node_hash",Yli6);(strlit "node_rlp",Yli4);(strlit "_mpt_delete_node",deletion_literal+33)]++trie_layers))2(Yh guestFn_mpt_set)with Some k=>k|None=>0 end.
Print set_price.
Print deletion_literal.
Definition root_price:N:=Eval vm_compute in leaf_cost((strlit "mpt_set",set_price)::(strlit "node_hash",Yli6)::Yli5) (Yh guestFn_mpt_root).
Print root_price.
Definition trie_tops:list(mlstring*N):=[(strlit "mpt_root",root_price);(strlit "mpt_set",set_price);(strlit "node_hash",Yli6);(strlit "node_rlp",Yli4);(strlit "_mpt_delete_node",deletion_literal+33)].
Lemma tops_checked:layered trie_tops trie_layers=true.
Proof. vm_compute;reflexivity. Qed.
Lemma tops_named:over(trie_tops++trie_layers)(strlit "mpt_set")=Some set_price/\over(trie_tops++trie_layers)(strlit "mpt_root")=Some root_price.
Proof. vm_compute;split;reflexivity. Qed.
Local Opaque over.
Lemma layers_covered:Y2C trie_layers.
Proof.
refine(YNg _ _ _ _ _ _ _ Yb1Y insert_covered).
refine(YNg _ _ _ _ _ _ _ Yb1Z deletion_covered).
exact(YNg _ _ _ _ _ _ YkXp Yb1a Qdo5.fill_covered).
Qed.
Theorem trie_env_covered:Y2C(trie_tops++trie_layers).
Proof. exact(YkXu _ layers_covered _ tops_checked). Qed.
Theorem sharp_set:YjF YkSj set_price.
Proof. refine(YbZ _ _ _ trie_env_covered);intros input ctxt s0 k Env;exact(Env _ _ _ _ _ Yb1b(proj1 tops_named)). Qed.
Theorem sharp_root:YjF YkSk root_price.
Proof. refine(YbZ _ _ _ trie_env_covered);intros input ctxt s0 k Env;exact(Env _ _ _ _ _ Yb1c(proj2 tops_named)). Qed.
End Qdoe.

Module Qdof.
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
Import QG QjJ QjC Qis QyL QG1 QaE Qat Qqo QN QT QQ QJ Qaj Qei Qzl QsL Qob QIA QHq QGq Qb0 Qw8 Qmx QFi QHr Quc QhA QjQ QGA QsB QG0 Qod QmV Qbi Qbe QaL Qw9 QGl QG5 QHc QaX QnU QtR Qwc Qsj Qgq QcT QHw QcV QBB Qvv QHe Qcy Qof QGm Qba Qom Qi6 QGy Qam QjN Qn0 Qqf Qja Qav Qqs Qij QeM QeO Qlh Qo8 Qoq Qfm QJm QiJ QsD QLi Qa4 QsH QjS QeA Qc9 Qc7 Qaa.

Import QLp QEA QMl QB5 QyV QJ Qaa QL5 Qdo4 Qdo1 QNj QMR Qfm QkJ QFB QMZ QdoM Qfp QYl Qdo9 QdoA Qdo6 QdoB QdoF QdoG.


















Open Scope N_scope.
Local Opaque evaluate Yi guestAst panSem.evaluate evaluate_decls.


Local Abbreviation replay:=(Yh guestFn_compute_state_root).




Import Qau Qde Qcn Qfm QdoH QdoK.

Theorem Yli7:covered_starts(fun _ _ s0 k=>let start:=set_clock k s0 in
forall en,reached QG.entry_call start replay en ->1<=clock en ->Y53 replay en QdoN.Ylhh).
Proof.
refine(YbZ _ _ _(YaA _ _ Yhr(YaA _ _ Yc3(YaA _ _ Ykp4 YkOC)))).
intros input ctxt s0 k(D& (_&Sites&_) &Arch& (_&_&_&_&Frames&_)).
exact(QdoN.root_counts_at_entry input ctxt s0 k D Arch Sites Frames).
Qed.



Definition sharper:=(strlit "htab_set",QdYH.YlG9)::(strlit "mpt_set",Qdoe.set_price)::(strlit "mpt_root",Qdoe.root_price)::cached.
Lemma Yli8:Y2C sharper.
Proof.
refine(YNg _ _ _ _ _ _ _ QdYI.set_declared _).
2:{ unfold YjF,covered_starts;intros;apply Yfi,QdYH.YlGA. }
refine(YNg _ _ _ _ _ _ _ _ Qdoe.sharp_set).
2:{ vm_compute;reflexivity. }
refine(YNg _ _ _ _ _ _ cached_prices_ok _ Qdoe.sharp_root).
vm_compute;reflexivity.
Qed.

Definition Yli9:=Qdo3.from_base.
Definition state_at n:=low_root_calc n QdoN.Ylhh rate root_paid(over sharper)Yli9.
Definition state_fixed:N:=Eval vm_compute in match state_at 0 with Some k=>k|None=>0 end.
Print state_fixed.
Eval vm_compute in rate.
Definition size_ok n:bool:=match state_at n with Some k=>k=?state_fixed+rate*n|None=>false end.
Lemma base_correct:dead_cost replay<=state_fixed.
Proof. vm_compute;discriminate. Qed.
Example sizes:List.forallb(fun i=>size_ok(N.of_nat i*1048576)) (List.seq 0 257)=true.
Proof. vm_compute;reflexivity. Qed.
End Qdof.

Module Qdog.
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
Import Qa1 QU QT QbS QtP Qc9 Qat QQ QN Qc2 QcV Qmk Qyo QxH QbW Qmg Qk2 QBO Qdl Qnn Qc7 QaE.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import extra.
Import SourceSemantics.
Import QO9 QMG QNr QBr QOZ Qp1 QeX QpD Qgq QNY QfG QoW QpB QN9.
Import list.

Import Qei QtC Qe5 Qgq QJ QsO QDg QkJ QzQ Qt3 Qqb QbK Qob QOq Qyz QmV QQY Qi6 Qvl Qja QEM QRQ Qvx QvA QdY QY QnM QyJ QtR Qof Qod Qn0 Qom QGz Qc9.
Local Opaque root_lookup.

Import QsD QeS Qdo QaS Qcq QbN Qcs Qax Qft QfO QJ Qaa Qg1 Qat QbK Qav QaP Qiw Qa4 QbJ Qgh Qvx QAQ Qae Qaw Qh6 QvA QyJ.
Local Opaque root_lookup.
 
Definition depth:N:=2000000.
 
 
Definition lift(c:N):N:=c+(if w2n Yz<?c then 100 else 0).
Lemma lift_mono a b:a<=b ->lift a<=lift b.
Proof. intro H;unfold lift;destruct(N.ltb_spec(w2n Yz)a),(N.ltb_spec(w2n Yz)b);lia. Qed.
Section Paid.
Context {F:Type}.
Variable C:N.
Definition room(s:state 64 F):=1+depth+lift(Ysq(globals s)).
Definition left(r:option(panSem.result 64)) (t:state 64 F):=match r with None|Some panSem.Break|Some panSem.Continue|Some(panSem.Return _)=>C*room t|_=>0 end.
Definition pays(s:state 64 F)p a:=forall r t k,evaluate(p,s)=(r,t) ->r<>Some TimeOut ->source_work YI p s=Some k ->k+left r t<=a+C*room s.
Lemma pays_work s p a:pays s p a ->YbL s p(a+C*room s).
Proof. intros P r t k E Nt W;pose proof(P r t k E Nt W);lia. Qed.
Lemma pays_more s p a b:pays s p a ->a<=b ->pays s p b.
Proof. intros P L r t k E Nt W;pose proof(P r t k E Nt W);lia. Qed.
Definition fits n gs:=Ysq gs<=n.
Lemma fits_other n gs key v:YaD5 Global key=true ->fits n gs ->fits n(gs|+ (key,v)).
Proof.
intros K;apply bool_decide_spec in K;unfold fits,Ysq;rewrite FLOOKUP_UPDATE;destruct(decide _);[|auto].
subst;intuition congruence.
Qed.
Lemma pays_flat allow(s:state 64 F)p b:(forall n,@Yso(fits n)F allow) ->arena_check allow p=true ->mapped s ->YbL s p b ->pays s p b.
Proof.
intros Env Chk M W r t k E Nt K;pose proof(W r t k E Nt K)as Le.
assert(G:successful r ->room t<=room s).
{ intro Ok;apply N.add_le_mono_l,lift_mono;exact(YpB(fits(Ysq(globals s))) (fits_other _)allow(Env _)p Chk s t r M(N.le_refl _)E Ok). }
destruct r as[[]|];unfold left;try lia.
all:specialize(G I);nia.
Qed.
Lemma pays_dec(s:state 64 F)key sh e q n:(forall v,eval s e=Some v ->sh=shape_of v ->pays(set_var key v s)q n) ->pays s(Dec key sh e q) (YI(Dec key sh e q)+n).
Proof.
intros Q r t k E Nt W;rewrite Ybb in W;cbn[work_layer]in W.
rewrite evaluate_eqn in E;cbn[evaluate_body]in E.
destruct(eval s e)as[v|];[|injection W as<-;injection E as<- <-;unfold left;lia].
destruct(bool_decide _)eqn:Bs;[|injection W as<-;injection E as<- <-;unfold left;lia].
assert(Shp:sh=shape_of v)by(apply bool_decide_spec in Bs;congruence).
rewrite<-?Ybb in W.
change(set_locals(locals s|+ (key,v))s)with(set_var key v s)in*.
destruct(evaluate(q,set_var key v s))as[o z]eqn:B;injection E as<- <-.
destruct(YaN YI q(set_var key v s))as[j J];rewrite J in W;injection W as<-.
pose proof(Q v eq_refl Shp o z j B Nt J)as P;change(room(set_var key v s))with(room s)in P.
match goal with|-context[left o ?u]=>assert(Lf:left o u=left o z)by(destruct o as[[]|];reflexivity);rewrite Lf end;lia.
Qed.
Lemma pays_seq(s:state 64 F)p q a b:pays s p a ->(forall u,evaluate(p,s)=(None,u) ->pays u q b) ->pays s(Seq p q) (1+(a+b)).
Proof.
intros P Q r t k E Nt W;rewrite Ybb in W;cbn[work_layer]in W.
rewrite evaluate_eqn in E;cbn[evaluate_body]in E;rewrite fix_clock_evaluate in E.
destruct(evaluate(p,s))as[[z|]u]eqn:L;rewrite<-?Ybb in W;
destruct(YaN YI p s)as[j J];rewrite J in W.
- injection E as<- <-;pose proof(P _ _ _ L Nt J);injection W as<-;change(1+j+left(Some z)u<=1+(a+b)+C*room s);lia.
- destruct(YaN YI q u)as[h H];rewrite H in W.
pose proof(P _ _ _ L ltac:(discriminate)J)as X;pose proof(Q _ eq_refl _ _ _ E Nt H);cbn[left]in X.
injection W as<-;change(1+(j+h)+left r t<=1+(a+b)+C*room s);lia.
Qed.
Lemma pays_if(s:state 64 F)e p q a b:(forall w,eval s e=Some(ValWord w) ->w<>n2w 0 ->pays s p a) ->(eval s e=Some(ValWord(n2w 0)) ->pays s q b) ->
pays s(If e p q) (YI(If e p q)+N.max a b).
Proof.
intros P Q r t k E Nt W;rewrite Ybb in W;cbn[work_layer]in W.
rewrite evaluate_eqn in E;cbn[evaluate_body]in E.
destruct(eval s e)as[[[w]| |]|]eqn:G;try solve[injection W as<-;injection E as<- <-;unfold left;lia].
rewrite<-?Ybb in W.
destruct(bool_decide(w=n2w 0))eqn:Z;cbn[negb]in*.
- apply bool_decide_spec in Z;subst w;destruct(YaN YI q s)as[j J];rewrite J in W;injection W as<-.
pose proof(Q eq_refl _ _ _ E Nt J);lia.
- assert(w<>n2w 0)by(intro e0;apply(proj2(bool_decide_spec _))in e0;congruence).
destruct(YaN YI p s)as[j J];rewrite J in W;injection W as<-.
pose proof(P w eq_refl ltac:(assumption)_ _ _ E Nt J);lia.
Qed.
 
Definition takes(s:state 64 F)f args d:=forall body ls rt v z,QJ.entry_call s f args body ls rt ->evaluate(body,set_locals ls(dec_clock s))=(Some(panSem.Return v),z) ->room z+d<=room s.
Lemma pays_bind key sh f args q(s:state 64 F)a b d:
(forall body ls rt,QJ.entry_call s f args body ls rt ->YbL(set_locals ls(dec_clock s))body a) ->takes s f args d ->
(forall(u z:state 64 F)v,u=set_var key v(set_locals(locals s)z) ->child_run(DecCall key sh f args q)s q u ->mapped z ->pays u q b) ->
mapped s ->pays s(DecCall key sh f args q) (YI(DecCall key sh f args q)+(a+(b-C*d))).
Proof.
intros Cost Grow Cont M r t k E good W.
rewrite Ybb in W;cbn[work_layer]in W;unfold Yih in W.
rewrite evaluate_eqn in E;cbn[evaluate_body]in E.
destruct(extra.OPT_MMAP _ _)as[vs|]eqn:Args;[|injection W as<-;injection E as<- <-;cbn[left];lia].
destruct(lookup_code _ _ _)as[[body[ls rt]]|]eqn:L;[|injection W as<-;injection E as<- <-;cbn[left];lia].
destruct(clock s=?0)eqn:Z;[injection W as<-;injection E as<- <-;contradiction|]. rewrite ?fix_clock_evaluate in E.
apply N.eqb_neq in Z.
assert(En:QJ.entry_call s f args body ls rt)by(exists vs;auto).
destruct(evaluate(body,set_locals ls(dec_clock s)))as[o z]eqn:B.
assert(Good:o<>Some TimeOut)by(intros ->;injection E as<- _;contradiction).
destruct(YaN YI body(set_locals ls(dec_clock s)))as[j J];rewrite J in W.
pose proof(Cost _ _ _ En _ _ _ B Good J)as Paid.
assert(Mz:mapped z)by exact(YQ _ _ _ _ B M).
destruct o as[res|];[destruct res|];cbn beta iota in W;try solve[injection W as<-;injection E as<- <-;cbn[left];lia].
pose proof(Grow _ _ _ _ _ En B)as Up.
destruct(andb _ _)eqn:Sh;[|injection W as<-;injection E as<- <-;cbn[left];lia].
apply Bool.andb_true_iff in Sh as[S1 S2];apply bool_decide_spec in S1;apply bool_decide_spec in S2.
lazymatch type of W with context[source_work _ q ?entry] =>
destruct(YaN YI q entry)as[h H];rewrite H in W;
destruct(evaluate(q,entry))as[o2 y]eqn:Q;
pose proof(Cont entry z _ eq_refl ltac:(eapply continuation_run;eassumption)Mz o2 y h Q)as P;change(room entry)with(room z)in P end.
injection E as<- <-;specialize(P good H).
match goal with|-context[left ?o ?u]=>assert(Lf:left o u=left o y)by(destruct o as[[]|];reflexivity);rewrite Lf end.
injection W as<-;nia.
Qed.
Lemma pays_call f args(s:state 64 F)a d:
(forall body ls rt,QJ.entry_call s f args body ls rt ->YbL(set_locals ls(dec_clock s))body a) ->takes s f args d ->d<=1+depth ->
pays s(panLang.Call(Some(None,None))f args) (YI(panLang.Call(Some(None,None))f args)+(a-C*d)).
Proof.
intros Cost Grow Small r t k E good W.
rewrite Ybb in W;cbn[work_layer]in W;unfold Yih in W.
rewrite evaluate_eqn in E;cbn[evaluate_body]in E.
destruct(extra.OPT_MMAP _ _)as[vs|]eqn:Args;[|injection W as<-;injection E as<- <-;cbn[left];lia].
destruct(lookup_code _ _ _)as[[body[ls rt]]|]eqn:L;[|injection W as<-;injection E as<- <-;cbn[left];lia].
destruct(clock s=?0)eqn:Z;[injection W as<-;injection E as<- <-;contradiction|]. rewrite ?fix_clock_evaluate in E.
assert(En:QJ.entry_call s f args body ls rt)by(exists vs;split;[exact Args|split;[exact L|apply N.eqb_neq,Z]]).
destruct(evaluate(body,set_locals ls(dec_clock s)))as[o z]eqn:B.
assert(Good:o<>Some TimeOut)by(intros ->;injection E as<- _;contradiction).
destruct(YaN YI body(set_locals ls(dec_clock s)))as[j J];rewrite J in W.
pose proof(Cost _ _ _ En _ _ _ B Good J)as Paid.
destruct o as[res|];[destruct res|];cbn beta iota in W,E;try solve[injection W as<-;injection E as<- <-;cbn[left];assert(1+depth<=room s)by(unfold room;lia);nia].
pose proof(Grow _ _ _ _ _ En B)as Up;injection W as<-.
repeat match type of E with(if ?b then _ else _)=_=>destruct b|match ?b with _=>_ end=_=>destruct b end;injection E as<- <-;cbn[left];
repeat match goal with|-context[room(set_locals ?l ?u)]=>change(room(set_locals l u))with(room u)end;nia.
Qed.
Lemma pays_body_call f args(s:state 64 F)a:
(forall body ls rt,QJ.entry_call s f args body ls rt ->pays(set_locals ls(dec_clock s))body a) ->
pays s(panLang.Call(Some(None,None))f args) (YI(panLang.Call(Some(None,None))f args)+a).
Proof.
intros Cost r t k E good W.
rewrite Ybb in W;cbn[work_layer]in W;unfold Yih in W.
rewrite evaluate_eqn in E;cbn[evaluate_body]in E.
destruct(extra.OPT_MMAP _ _)as[vs|]eqn:Args;[|injection W as<-;injection E as<- <-;cbn[left];lia].
destruct(lookup_code _ _ _)as[[body[ls rt]]|]eqn:L;[|injection W as<-;injection E as<- <-;cbn[left];lia].
destruct(clock s=?0)eqn:Z;[injection W as<-;injection E as<- <-;contradiction|]. rewrite ?fix_clock_evaluate in E.
assert(En:QJ.entry_call s f args body ls rt)by(exists vs;split;[exact Args|split;[exact L|apply N.eqb_neq,Z]]).
destruct(evaluate(body,set_locals ls(dec_clock s)))as[o z]eqn:B.
assert(Good:o<>Some TimeOut)by(intros ->;injection E as<- _;contradiction).
destruct(YaN YI body(set_locals ls(dec_clock s)))as[j J];rewrite J in W.
pose proof(Cost _ _ _ En _ _ _ B Good J)as Paid;change(room(set_locals ls(dec_clock s)))with(room s)in Paid.
destruct o as[res|];[destruct res|];cbn beta iota in W,E;try solve[injection W as<-;injection E as<- <-;cbn[left]in*;nia].
injection W as<-.
repeat match type of E with(if ?b then _ else _)=_=>destruct b|match ?b with _=>_ end=_=>destruct b end;injection E as<- <-;cbn[left]in*;
repeat match goal with|-context[room(set_locals ?l ?u)]=>change(room(set_locals l u))with(room u)end;nia.
Qed.
Lemma pays_body_bind key sh f args q(s:state 64 F)a b:
(forall body ls rt,QJ.entry_call s f args body ls rt ->pays(set_locals ls(dec_clock s))body a) ->
(forall(u z:state 64 F)v,u=set_var key v(set_locals(locals s)z) ->child_run(DecCall key sh f args q)s q u ->mapped z ->pays u q b) ->
mapped s ->pays s(DecCall key sh f args q) (YI(DecCall key sh f args q)+(a+b)).
Proof.
intros Cost Cont M r t k E good W.
rewrite Ybb in W;cbn[work_layer]in W;unfold Yih in W.
rewrite evaluate_eqn in E;cbn[evaluate_body]in E.
destruct(extra.OPT_MMAP _ _)as[vs|]eqn:Args;[|injection W as<-;injection E as<- <-;cbn[left]in*;lia].
destruct(lookup_code _ _ _)as[[body[ls rt]]|]eqn:L;[|injection W as<-;injection E as<- <-;cbn[left]in*;lia].
destruct(clock s=?0)eqn:Z;[injection W as<-;injection E as<- <-;contradiction|]. rewrite ?fix_clock_evaluate in E.
apply N.eqb_neq in Z.
assert(En:QJ.entry_call s f args body ls rt)by(exists vs;auto).
destruct(evaluate(body,set_locals ls(dec_clock s)))as[o z]eqn:B.
assert(Good:o<>Some TimeOut)by(intros ->;injection E as<- _;contradiction).
destruct(YaN YI body(set_locals ls(dec_clock s)))as[j J];rewrite J in W.
pose proof(Cost _ _ _ En _ _ _ B Good J)as Paid;change(room(set_locals ls(dec_clock s)))with(room s)in Paid.
assert(Mz:mapped z)by exact(YQ _ _ _ _ B M).
destruct o as[res|];[destruct res|];cbn beta iota in W;try solve[injection W as<-;injection E as<- <-;cbn[left]in*;lia].
cbn[left]in Paid.
destruct(andb _ _)eqn:Sh;[|injection W as<-;injection E as<- <-;cbn[left]in*;lia].
apply Bool.andb_true_iff in Sh as[S1 S2];apply bool_decide_spec in S1;apply bool_decide_spec in S2.
lazymatch type of W with context[source_work _ q ?entry] =>
destruct(YaN YI q entry)as[h H];rewrite H in W;
destruct(evaluate(q,entry))as[o2 y]eqn:Q;
pose proof(Cont entry z _ eq_refl ltac:(eapply continuation_run;eassumption)Mz o2 y h Q)as P;change(room entry)with(room z)in P end.
injection E as<- <-;specialize(P good H).
match goal with|-context[left ?o ?u]=>assert(Lf:left o u=left o y)by(destruct o as[[]|];reflexivity);rewrite Lf end.
injection W as<-;nia.
Qed.
 
Theorem pays_rounds g body(inv:state 64 F ->N ->Prop)price
(step:forall s n v r u,inv s n ->eval s g=Some(ValWord v) ->v<>n2w 0 ->0<clock s ->evaluate(body,dec_clock s)=(r,u) ->r<>Some TimeOut ->
pays(dec_clock s)body price/\ match r with None|Some panSem.Continue=>exists m,m<n/\inv u m|_=>0<n end):
forall n s,inv s n ->pays s(While g body) (YI(While g body)+(YI(While g body)+price)*n).
Proof.
induction n as[n IH]using(well_founded_induction N.lt_wf_0).
intros s I r t k E good W.
rewrite Ybb in W;cbn[work_layer]in W;unfold Yao in W.
rewrite evaluate_eqn in E;cbn[evaluate_body]in E;rewrite fix_clock_evaluate in E.
destruct(eval s g)as[[[v]|fs|nm fs]|]eqn:G;try solve[injection W as<-;injection E as<- <-;cbn[left];lia].
destruct(bool_decide(v=n2w 0))eqn:Z;cbn[negb andb]in E,W;[injection W as<-;injection E as<- <-;cbn[left];lia|].
destruct(clock s=?0)eqn:K;[injection E as<- <-;contradiction|apply N.eqb_neq in K].
cbn[negb andb]in W;destruct(evaluate(body,dec_clock s))as[res u]eqn:B.
assert(nt:res<>Some TimeOut)by(intros ->;injection E as<- _;contradiction).
destruct(step _ _ _ _ _ I G ltac:(intro e;apply(proj2(bool_decide_spec _))in e;congruence)ltac:(lia)B nt)as[bound next].
destruct(YaN YI body(dec_clock s))as[j J];pose proof(bound _ _ _ B nt J)as Pd;change(room(dec_clock s))with(room s)in Pd.
rewrite<-Ybb,J in W.
destruct res as[res|];[destruct res|];cbn[Yli]in W;cbn[left]in Pd;
try solve[injection W as<-;injection E as<- <-;cbn[left];nia].
all:destruct next as(m&smaller&next);
destruct(YaN YI(While g body)u)as[h H];
pose proof(IH _ smaller u next _ _ _ E good H);rewrite H in W;injection W as<-;nia.
Qed.
End Paid.

 
Definition growing:list mlstring:=List.map strlit["htab_item";"htab_has";"htab_set";"ws_storage_root_of";"mpt_from_witness";"u256_is_zero";"u256_to_be_min";"rlp_encode_bytes";"memcpy";"mpt_set";"mpt_root";"alloc";
"keccak256";"key_to_nibbles";"mpt_nibble_key";"_mpt_delete_node";"_mpt_insert_node";
"rlp_list_header_len";"rlp_encode_list_header";"rlp_value_encoded_len";"node_ref_len";"node_write_ref";"_node_rlp_begin";"_node_needs_rlp";"_node_rlp_finish";"_node_rlp_fill";"node_rlp";"node_hash";
"scratch_alloc";"scratch_mark";"scratch_release";"mpt_fail"].
Definition grows f:=existsb(fun g=>bool_decide(f=g))growing.
Definition heap_checked f:=match FLOOKUP Yi f with None=>false|Some(_,(p,_))=>orb(bool_decide(f=strlit "alloc"))(andb(YjS[]p)(andb(YhI p)(excludes_site YlQ Yl2 p)))end.
Lemma growing_checked:List.forallb heap_checked growing=true.
Proof. vm_compute;reflexivity. Qed.
Lemma body_fits {F} n p(s t:state 64 F)v:YjS[]p=true ->YhI p=true ->excludes_site YlQ Yl2 p=true ->
mapped s ->fits n(globals s) ->evaluate(p,s)=(Some(panSem.Return v),t) ->fits n(globals t).
Proof.
intros A B D M Fit E;unfold fits in*.
assert(Q:(exists hp,FLOOKUP(globals s)(strlit "heap_ptr")=Some(ValWord hp) /\w2n hp<=w2n Yz) \/Ysq(globals s)=1+w2n Yz).
{ unfold Ysq;destruct(FLOOKUP(globals s)(strlit "heap_ptr"))as[[[hp]|?|? ?]|]eqn:H;try(right;reflexivity).
destruct(N.leb_spec(w2n hp)(w2n Yz));[left;exists hp;split;[reflexivity|assumption]|right;reflexivity]. }
destruct Q as[(hp&H&Le)|Full].
- destruct(Yho p s t(w2n hp)v(proj1 M)A B D(ex_intro _ hp(conj H(conj(N.le_refl _)Le)))E)as(hq&Hq&Lo&Hi).
unfold Ysq in*;rewrite H in Fit;rewrite Hq;cbn[ValWord]in*.
destruct(N.leb_spec(w2n hp)(w2n Yz));[|lia];destruct(N.leb_spec(w2n hq)(w2n Yz));lia.
- pose proof(Yb6S(globals t))as Cap;rewrite Full in Fit;change(w2n Yz)with 2952790016 in Fit;lia.
Qed.
Theorem growing_env {F} n:@Yso(fits n)F grows.
Proof.
intros f Ok vs p ls sh L s t v M Fit E;unfold grows in Ok;apply existsb_exists in Ok as(g&In&Eq);apply bool_decide_spec in Eq;subst g.
pose proof(proj1(List.forallb_forall _ _)growing_checked f In)as Q;unfold heap_checked in Q.
pose proof L as L0;unfold lookup_code in L0;destruct(FLOOKUP Yi f)as[[ps[q rt]]|]eqn:D;[|discriminate Q].
destruct(andb _ _)in L0;[injection L0 as -> <- <-|discriminate L0].
apply orb_true_iff in Q as[Q|Q].
- apply bool_decide_spec in Q;subst f;destruct(Yd1 _ _ _ _ _ _ _ _ Yew L)as(w& -> &_).
exact(N.le_trans _ _ _(proj1(Yb6T _ _ _ _ s t v(proj1 M)L E))Fit).
- apply andb_true_iff in Q as[A Q];apply andb_true_iff in Q as[B X].
match type of E with evaluate(_,?u)=_=>exact(body_fits n p u t v A B X M Fit E)end.
Qed.
 
Definition below_heap {F} (s t:state 64 F):=Ysq(globals t)<=Ysq(globals s).
Lemma flat_grows {F} p(s t:state 64 F)r:arena_check grows p=true ->mapped s ->evaluate(p,s)=(r,t) ->successful r ->below_heap s t.
Proof. intros Chk M E Ok;exact(YpB(fits(Ysq(globals s)))(fits_other _)grows(growing_env _)p Chk s t r M(N.le_refl _)E Ok). Qed.
Lemma bound_return {F} key sh f args q(s t:state 64 F)v:evaluate(DecCall key sh f args q,s)=(Some(panSem.Return v),t) ->
exists body ls rt rv z y,QJ.entry_call s f args body ls rt/\evaluate(body,set_locals ls(dec_clock s))=(Some(panSem.Return rv),z) /\
evaluate(q,set_var key rv(set_locals(locals s)z))=(Some(panSem.Return v),y) /\globals t=globals y.
Proof.
intro E;rewrite evaluate_eqn in E;cbn[evaluate_body]in E.
destruct(extra.OPT_MMAP _ _)as[vs|]eqn:Args;[|discriminate E].
destruct(lookup_code _ _ _)as[[body[ls rt]]|]eqn:L;[|discriminate E].
destruct(clock s=?0)eqn:Z;[discriminate E|];rewrite ?fix_clock_evaluate in E;apply N.eqb_neq in Z.
destruct(evaluate(body,_))as[o z]eqn:B;destruct o as[[]|];try discriminate E.
destruct(andb _ _);[|discriminate E].
match type of E with context[evaluate(q,?en)]=>destruct(evaluate(q,en))as[o y]eqn:Q;injection E as -> <- end.
eexists body,ls,rt,_,z,y;split;[exists vs;auto|split;[exact B|split;[exact Q|reflexivity]]].
Qed.
Lemma bound_none {F} key sh f args q(s t:state 64 F):evaluate(DecCall key sh f args q,s)=(None,t) ->exists(st y:state 64 F),evaluate(q,st)=(None,y).
Proof.
intro E;rewrite evaluate_eqn in E;cbn[evaluate_body]in E.
destruct(extra.OPT_MMAP _ _)as[vs|]eqn:Args;[|discriminate E].
destruct(lookup_code _ _ _)as[[body[ls rt]]|]eqn:L;[|discriminate E].
destruct(clock s=?0)eqn:Z;[discriminate E|];rewrite ?fix_clock_evaluate in E.
destruct(evaluate(body,_))as[o z]eqn:B;destruct o as[[]|];try discriminate E.
destruct(andb _ _);[|discriminate E].
match type of E with context[evaluate(q,?en)]=>destruct(evaluate(q,en))as[o y]eqn:Q;injection E as -> <- end;eauto.
Qed.
Lemma alloc_room {F} n pc ls rt(s t:state 64 F)v:code s=Yi ->lookup_code Yi(strlit "alloc")[ValWord n]=Some(pc,(ls,rt)) ->
evaluate(pc,set_locals ls s)=(Some(panSem.Return v),t) ->room t+N.min(w2n n)100<=room s.
Proof.
intros C0 L E;unfold lookup_code in L;rewrite Yew in L;destruct(_&&_)%bool;[injection L as<- <- <-|discriminate L].
apply(YdT _ _ n v)in E;[|exact C0|reflexivity];destruct E as(p&Old&Room&Cap&_&_&Writes).
unfold room,lift,Ysq;cbn[globals set_locals]in Old,Writes;rewrite Writes,FLOOKUP_UPDATE,Old.
destruct(decide(strlit "heap_ptr"=strlit "heap_ptr"));[|congruence]. cbn[ValWord].
destruct(N.leb_spec(w2n(Yab p n))(w2n Yz));[|lia].
destruct(N.ltb_spec(w2n Yz)(w2n Yz-w2n(Yab p n)));[lia|].
destruct(N.leb_spec(w2n p)(w2n Yz))as[Within|Outside];[specialize(Room Within);destruct(N.ltb_spec(w2n Yz)(w2n Yz-w2n p));lia|].
destruct(N.ltb_spec(w2n Yz)(1+w2n Yz));lia.
Qed.
Lemma alloc_takes {F} key sh e q(s t:state 64 F)v n:arena_check grows q=true ->mapped s ->eval s e=Some(ValWord n) ->
evaluate(DecCall key sh(strlit "alloc") [e]q,s)=(Some(panSem.Return v),t) ->room t+N.min(w2n n)100<=room s.
Proof.
intros Chk M Ev E;destruct(bound_return _ _ _ _ _ _ _ _ E)as(body&ls&rt&rv&z&y& (vs&Args&L&Ck) &B&Q&G).
cbn[extra.OPT_MMAP]in Args;rewrite Ev in Args;injection Args as<-;rewrite(proj1 M)in L.
pose proof(alloc_room _ _ _ _(dec_clock s)z rv(proj1 M)L B)as Drop;change(room(dec_clock s))with(room s)in Drop.
assert(Mz:mapped z)by exact(YQ _ _ _ _ B M).
pose proof(flat_grows q _ y _ Chk(Mz:mapped(set_var key rv(set_locals(locals s)z)))Q I)as Le;unfold below_heap in Le;cbn[set_var set_locals globals]in Le.
apply lift_mono in Le;unfold room in*;rewrite G;lia.
Qed.
Definition key_short:=match Yh guestFn_mpt_nibble_key with Seq a _=>a|_=>panLang.Skip end.
Definition key_long:=match Yh guestFn_mpt_nibble_key with Seq _ b=>b|_=>panLang.Skip end.
Lemma nibble_takes {F}(s t:state 64 F)v:mapped s ->Ya s(strlit "klen")(n2w 32) ->evaluate(Yh guestFn_mpt_nibble_key,s)=(Some(panSem.Return v),t) ->
room t+64<=room s.
Proof.
intros M K E;change(evaluate(Seq key_short key_long,s)=(Some(panSem.Return v),t))in E.
rewrite evaluate_eqn in E;cbn[evaluate_body]in E;rewrite fix_clock_evaluate in E.
destruct(evaluate(key_short,s))as[r u]eqn:A;unfold key_short in A;cbn[Yh guestFn_mpt_nibble_key body]in A.
rewrite evaluate_eqn in A;cbn[evaluate_body]in A.
match type of A with context[match ?x with _=>_ end]=>destruct x as[[[w]| |]|]end;try(injection A as<- <-;discriminate E).
destruct(bool_decide _);cbn[negb]in A.
- rewrite evaluate_eqn in A;cbn[evaluate_body]in A;injection A as<- <-.
unfold key_long in E;cbn[Yh guestFn_mpt_nibble_key body]in E.
refine(alloc_takes _ _ _ _ s t v(n2w 64)_ M _ E);[vm_compute;reflexivity|].
cbn[eval extra.OPT_MMAP];unfold Ya in K;rewrite K;vm_compute;reflexivity.
- rewrite evaluate_eqn in A;cbn[evaluate_body]in A;rewrite fix_clock_evaluate in A.
match type of A with context[evaluate(?c,s)]=>destruct(evaluate(c,s))as[r1 u1]eqn:C1 end.
assert(L1:successful r1 ->below_heap s u1)by(intro Ok;refine(flat_grows _ s u1 r1 _ M C1 Ok);vm_compute;reflexivity).
pose proof(YQ _ _ _ _ C1 M)as M1.
destruct r1 as[x|].
+injection A as<- <-;injection E as -> <-.
exfalso;rewrite evaluate_eqn in C1;cbn[evaluate_body]in C1.
repeat match type of C1 with match ?x with _=>_ end=_=>destruct x|(if ?x then _ else _)=_=>destruct x end;discriminate C1.
+pose proof(L1 I)as Le;unfold below_heap in Le.
destruct r as[x|].
*injection E as -> <-.
assert(Lt:room u+64<=room u1).
{ refine(alloc_takes _ _ _ _ u1 u v(n2w 64)_ M1 _ A);[vm_compute;reflexivity|reflexivity]. }
apply lift_mono in Le;unfold room in*;lia.
*exfalso;destruct(bound_none _ _ _ _ _ _ _ A)as(st&y&Q).
destruct(YpG _ _ _ _ Q)as(z&_&R).
rewrite evaluate_eqn in R;cbn[evaluate_body]in R.
repeat match type of R with match ?x with _=>_ end=_=>destruct x|(if ?x then _ else _)=_=>destruct x end;discriminate R.
Qed.


Definition set_rest:=match Yh guestFn_mpt_set with DecCall _ _ _ _ q=>q|_=>panLang.Skip end.
Lemma set_takes {F}(s:state 64 F)a b c d:mapped s ->takes s(strlit "mpt_set")[a;b;panLang.Const(n2w 32);c;d]64.
Proof.
intros M body ls rt v z(vs&Args&L&Ck)B.
rewrite(proj1 M)in L;unfold lookup_code in L.
assert(D:FLOOKUP Yi(strlit "mpt_set")=Some([(strlit "m",One);(strlit "key",One);(strlit "klen",One);(strlit "vptr",One);(strlit "vlen",One)],(Yh guestFn_mpt_set,One)))by(vm_compute;reflexivity).
rewrite D in L;destruct(andb _ _)in L;[injection L as<- <- <-|discriminate L].
cbn[extra.OPT_MMAP]in Args.
destruct(eval s a)as[va|];[|discriminate Args];destruct(eval s b)as[vb|];[|discriminate Args];
destruct(eval s c)as[vc|];[|discriminate Args];destruct(eval s d)as[vd|];[|discriminate Args];injection Args as<-.
set(en:=set_locals _(dec_clock s))in B.
assert(Me:mapped en)by exact M.
assert(K:eval en(Var Local(strlit "klen"))=Some(ValWord(n2w 32)))by(vm_compute;reflexivity).
change(evaluate(DecCall(strlit "nk")(Comb[One;One])(strlit "mpt_nibble_key")[Var Local(strlit "m");Var Local(strlit "key");Var Local(strlit "klen")]set_rest,en)=(Some(panSem.Return v),z))in B.
destruct(bound_return _ _ _ _ _ _ _ _ B)as(body2&l2&rt2&rv&u&y& (vs2&Args2&L2&Ck2) &B2&Q&G).
rewrite(proj1 Me)in L2;unfold lookup_code in L2.
assert(D2:FLOOKUP Yi(strlit "mpt_nibble_key")=Some([(strlit "m",One);(strlit "key",One);(strlit "klen",One)],(Yh guestFn_mpt_nibble_key,Comb[One;One])))by(vm_compute;reflexivity).
rewrite D2 in L2;destruct(andb _ _)in L2;[injection L2 as<- <- <-|discriminate L2].
cbn[extra.OPT_MMAP]in Args2;rewrite K in Args2.
destruct(eval en(Var Local(strlit "m")))as[v1|];[|discriminate Args2];destruct(eval en(Var Local(strlit "key")))as[v2|];[|discriminate Args2];injection Args2 as<-.
match type of B2 with evaluate(_,?e2)=_=>assert(Lt:room u+64<=room e2)by(refine(nibble_takes e2 u rv Me _ B2);vm_compute;reflexivity);change(room e2)with(room s)in Lt end.
assert(Mu:mapped u)by exact(YQ _ _ _ _ B2 Me).
assert(Ck3:arena_check grows set_rest=true)by(vm_compute;reflexivity).
pose proof(flat_grows set_rest _ y _ Ck3(Mu:mapped(set_var(strlit "nk")rv(set_locals(locals en)u)))Q I)as Le.
unfold below_heap in Le;cbn[set_var set_locals globals]in Le;apply lift_mono in Le;unfold room in*;rewrite G;lia.
Qed.
Lemma grows_takes {F}(s:state 64 F)f args:mapped s ->grows f=true ->takes s f args 0.
Proof.
intros M Ok body ls rt v z(vs&Args&L&Ck)B;rewrite(proj1 M)in L.
pose proof(growing_env(Ysq(globals s))f Ok vs body ls rt L(dec_clock s)z v M(N.le_refl _)B)as Le;unfold fits in Le;apply lift_mono in Le;unfold room;change(globals(dec_clock s))with(globals s)in Le;lia.
Qed.

 
Section Quote.
Context {F:Type}.
Variable C:N.
Variable root:prog 64.
Variable start:state 64 F.
Variable callee:mlstring ->option N.
Hypothesis Env:YiY root start callee.
Variable marks:prog 64 ->option N.
Variable bodies:mlstring ->option N.
Hypothesis bodies_ok:forall f ps p sh n s,FLOOKUP Yi f=Some(ps,(p,sh)) ->bodies f=Some n ->reached root start p s ->mapped s ->pays C s p n.
Definition alloc_bytes f(args:list(exp 64)):N:=match args with[panLang.Const w]=>if bool_decide(f=strlit "alloc")then N.min(w2n w)100 else 0|_=>0 end.
Definition paid_name f:=orb(bool_decide(f=strlit "mpt_set"))(match bodies f with Some _=>true|None=>false end).
Fixpoint has_set(p:prog 64):bool:=match p with
|Dec _ _ _ b=>has_set b|DecCall _ _ f _ b=>orb(orb(bool_decide(f=strlit "alloc"))(paid_name f))(has_set b)
|Seq a b|If _ a b=>orb(has_set a)(has_set b)|While _ b=>has_set b
|panLang.Call _ f _=>paid_name f|_=>false end.
Definition flat_quote p:=if has_set p then None else if arena_check grows p then region_quote no_marks no_loops callee p else None.
Definition set_call f(args:list(exp 64)):=match args with[_;_;panLang.Const k;_;_]=>andb(bool_decide(f=strlit "mpt_set"))(w2n k=?32)|_=>false end.
Fixpoint heap_quote p:option N:=match marks p with Some n=>Some n|None=>match flat_quote p with Some n=>Some n|None=>match p with
|Dec _ _ _ b=>YjB(YI p)(heap_quote b)
|DecCall _ _ f args b=>match bodies f with Some u=>YjB(YI p)(Yp7(Some u)(heap_quote b))|None=>if grows f then YjB(YI p)(Yp7(callee f)(option_map(fun k=>k-C*alloc_bytes f args)(heap_quote b)))else None end
|Seq a b=>YjB 1(Yp7(heap_quote a)(heap_quote b))
|If _ a b=>YjB(YI p)(YAz N.max(heap_quote a)(heap_quote b))
|panLang.Call(Some(None,None))f args=>if set_call f args then match callee f with Some u=>if u<=?64*C then Some(YI p)else None|None=>None end else match bodies f with Some u=>Some(YI p+u)|None=>None end
|_=>None end end end.
Definition paid p a:=forall s,reached root start p s ->mapped s ->pays C s p a.
Lemma call_cost p f args(s:state 64 F)u body ls rt:reached root start p s ->mapped s ->callee f=Some u ->
child_run p s body(set_locals ls(dec_clock s)) ->QJ.entry_call s f args body ls rt ->YbL(set_locals ls(dec_clock s))body u.
Proof.
intros R M Cu Step(vs&_&L&_);rewrite(proj1 M)in L;unfold lookup_code in L.
destruct(FLOOKUP Yi f)as[[ps[q sh]]|]eqn:D;[|discriminate L];destruct(andb _ _)in L;[injection L as -> <- <-|discriminate L].
intros r t k;exact(Env f ps body sh u D Cu _ r t k(reached_child _ _ _ _ _ _ R Step)M).
Qed.
Lemma args_take(s:state 64 F)f args:mapped s ->grows f=true ->takes s f args(alloc_bytes f args).
Proof.
intros M Gr;pose proof(grows_takes s f args M Gr)as Zero;unfold alloc_bytes.
destruct args as[|a[|? ?]];try exact Zero;destruct a;try exact Zero.
destruct(bool_decide(f=strlit "alloc"))eqn:Fe;[|exact Zero];apply bool_decide_spec in Fe;subst f.
intros body ls rt v z(vs&Args&L&Ck)B;cbn[extra.OPT_MMAP eval]in Args;injection Args as<-;rewrite(proj1 M)in L.
exact(alloc_room _ _ _ _(dec_clock s)z v(proj1 M)L B).
Qed.
Lemma quote_marks p n:(forall q m,List.In(q,m)(marked_regions marks p) ->paid q m) ->heap_quote p=Some n ->paid p n.
Proof.
revert p n;fix rec 1;intros p n Mk Q s R M.
assert(Holes:match marks p with Some m=>paid p m|None=>True end).
{ destruct(marks p)eqn:E;[|exact I];apply Mk;destruct p;cbn[marked_regions];rewrite E;left;reflexivity. }
destruct p;cbn[heap_quote]in Q;destruct(marks _)as[mk0|]eqn:Em;try(injection Q as<-;exact(Holes s R M)).
all:destruct(flat_quote _)as[k|]eqn:Fl;try(injection Q as<-;unfold flat_quote in Fl;destruct(has_set _);[discriminate Fl|];destruct(arena_check _ _)eqn:Chk;[|discriminate Fl];
refine(pays_flat C grows s _ k(fun j=>growing_env j)Chk M _);intros r t j;exact(YQZ root start no_marks callee _ k Env(unmarked _ _)Fl s r t j R M)).
all:try discriminate Q;clear Fl Holes;cbn[marked_regions]in Mk;rewrite Em in Mk.
- destruct(heap_quote p)as[k|]eqn:B;[|discriminate Q];injection Q as<-.
apply pays_dec;intros v V Sh;refine(rec p k Mk B _ _ _).
+exact(reached_child _ _ _ _ _ _ R(dec_run _ _ _ _ _ _ V Sh)).
+exact M.
- destruct(heap_quote p1)as[k1|]eqn:B1;[|discriminate Q];destruct(heap_quote p2)as[k2|]eqn:B2;[|discriminate Q];injection Q as<-.
apply pays_seq.
+exact(rec p1 k1(fun q m In=>Mk q m(List.in_or_app _ _ _(or_introl In)))B1 s(reached_child _ _ _ _ _ _ R(seq_left_run _ _ _))M).
+intros u Run;exact(rec p2 k2(fun q m In=>Mk q m(List.in_or_app _ _ _(or_intror In)))B2 u(reached_child _ _ _ _ _ _ R(seq_right_run _ _ _ _ Run))(YQ _ _ _ _ Run M)).
- destruct(heap_quote p1)as[k1|]eqn:B1;[|discriminate Q];destruct(heap_quote p2)as[k2|]eqn:B2;[|discriminate Q];injection Q as<-.
apply pays_if.
+intros w W Nz;refine(rec p1 k1(fun q m In=>Mk q m(List.in_or_app _ _ _(or_introl In)))B1 s _ M).
pose proof(branch_run e p1 p2 s w W)as Step;destruct(bool_decide(w=n2w 0))eqn:Z in Step;[exfalso;apply Nz,(proj1(bool_decide_spec _)Z)|];cbn[negb]in Step;exact(reached_child _ _ _ _ _ _ R Step).
+intros W;refine(rec p2 k2(fun q m In=>Mk q m(List.in_or_app _ _ _(or_intror In)))B2 s _ M).
pose proof(branch_run e p1 p2 s _ W)as Step;destruct(bool_decide(_=n2w 0))eqn:Z in Step;[|exfalso;pose proof(proj2(bool_decide_spec _)(eq_refl(n2w 0:word 64)))as Z';congruence];cbn[negb]in Step;exact(reached_child _ _ _ _ _ _ R Step).
- destruct o as[[[dst|] [h|]]|];try discriminate Q.
destruct(set_call _ _)eqn:Sc;
[|destruct(bodies _)as[u|]eqn:Bu;[|discriminate Q];injection Q as<-;apply pays_body_call;intros body ls rt Enter;pose proof Enter as(vs&_&L0&_);
pose proof(reached_child _ _ _ _ _ _ R(called_run _ _ _ _ _ _ _ Enter))as Rb;unfold lookup_code in L0;rewrite(proj1 M)in L0;
match type of L0 with context[FLOOKUP Yi ?g]=>destruct(FLOOKUP Yi g)as[[ps0[p0 sh0]]|]eqn:D0;[|discriminate L0]end;
destruct(_&&_)%bool in L0;[injection L0 as -> <- <-|discriminate L0];exact(bodies_ok _ _ _ _ _ _ D0 Bu Rb M)].
destruct(callee _)as[u|]eqn:Cu;[|discriminate Q];destruct(N.leb_spec u(64*C));[|discriminate Q];injection Q as<-.
unfold set_call in Sc.
repeat match type of Sc with match ?y with _=>_ end=_=>is_var y;destruct y;try discriminate Sc end.
apply andb_true_iff in Sc as[Sf Sk];apply bool_decide_spec in Sf;apply N.eqb_eq in Sk;subst.
match type of Sk with w2n ?k=_=>assert(k=n2w 32)as->by(rewrite<-(n2w_w2n k),Sk;reflexivity)end.
eapply pays_more;[refine(pays_call C _ _ s u 64 _(set_takes s _ _ _ _ M)ltac:(vm_compute;discriminate))|lia].
intros body ls rt Enter;exact(call_cost _ _ _ s u body ls rt R M Cu(called_run _ _ _ _ _ _ _ Enter)Enter).
- destruct(bodies _)as[u|]eqn:Bu.
+destruct(heap_quote p)as[k|]eqn:B;[|discriminate Q];injection Q as<-.
eapply pays_more;[refine(pays_body_bind C _ _ _ _ p s u k _ _ M)|apply N.le_refl].
*intros body ls rt Enter;pose proof Enter as(vs&_&L0&_);
pose proof(reached_child _ _ _ _ _ _ R(bound_run _ _ _ _ _ _ _ _ _ Enter))as Rb;unfold lookup_code in L0;rewrite(proj1 M)in L0.
match type of L0 with context[FLOOKUP Yi ?g]=>destruct(FLOOKUP Yi g)as[[ps0[p0 sh0]]|]eqn:D0;[|discriminate L0]end.
destruct(_&&_)%bool in L0;[injection L0 as -> <- <-|discriminate L0];exact(bodies_ok _ _ _ _ _ _ D0 Bu Rb M).
*intros u' z v Eq Step Mz;refine(rec p k Mk B u'(reached_child _ _ _ _ _ _ R Step)_);rewrite Eq;exact Mz.
+destruct(grows _)eqn:Gr;[|discriminate Q];destruct(callee _)as[u|]eqn:Cu;[|discriminate Q];destruct(heap_quote p)as[k|]eqn:B;[|discriminate Q];injection Q as<-.
eapply pays_more;[refine(pays_bind C _ _ _ _ p s u k _ _(args_take s _ _ M Gr)_ M)|apply N.le_refl].
*intros body ls rt Enter;exact(call_cost _ _ _ s u body ls rt R M Cu(bound_run _ _ _ _ _ _ _ _ _ Enter)Enter).
*intros u' z v Eq Step Mz;refine(rec p k Mk B u'(reached_child _ _ _ _ _ _ R Step)_);rewrite Eq;exact Mz.
Qed.
End Quote.

 
Lemma counted_pays {F} C root(start s:state 64 F)i e b pos row L:
framed_stride i b=Some 1 ->L<2^63 ->
(forall st u:state 64 F,eval st e=Some(ValWord pos) ->evaluate(b,st)=(None,u) ->eval u e=Some(ValWord pos)) ->
(forall st:state 64 F,eval st e=Some(ValWord pos) ->eval(dec_clock st)e=Some(ValWord pos)) ->
framed_stride i b=Some 1 ->paid C root start b row ->
reached root start(While(below i e)b)s ->mapped s ->Ya s i(n2w 0) ->eval s e=Some(ValWord pos) ->w2n pos<=L ->
pays C s(While(below i e)b) (scan_cost(below i e)b row L).
Proof.
intros Step Small Keep Tick _ Body Site M Zero Upper Fit.
set(inv:=fun(st:state 64 F)(n:N)=>exists v,Ya st i(n2w v) /\v<=w2n pos/\reached root start(While(below i e)b)st/\mapped st/\eval st e=Some(ValWord pos) /\n=L+1-v).
refine(pays_rounds C(below i e)b inv row _(L+1)s _).
2:{ exists 0;split;[exact Zero|split;[lia|split;[exact Site|split;[exact M|split;[exact Upper|lia]]]]]. }
intros st n w r u(v&Idx&Le&Here&Map&Up& ->)G Nz Ck Run Ok.
pose proof(YkOM st i e v pos w Idx Up ltac:(lia)ltac:(lia)G Nz)as Lt.
pose proof(reached_child _ _ _ _ _ _ Here(while_body_run _ _ _ _ G Nz ltac:(lia)))as Inside.
split;[exact(Body(dec_clock st)Inside Map)|].
pose proof(Yary _ _ _ Step(dec_clock st)(n2w v)Idx)as Next;rewrite Run in Next.
destruct r as[r|];[destruct r|];try lia;try contradiction.
exists(L+1-(v+1));split;[lia|];exists(v+1);split;[rewrite<-word_add_n2w;exact Next|split;[lia|]].
split;[eapply reached_child;[exact Here|eapply while_next_run;[exact G|exact Nz|lia|exact Run|auto]]|].
split;[exact(YQ _ _ _ _ Run Map)|split;[exact(Keep(dec_clock st)u(Tick st Up)Run)|reflexivity]].
Qed.
End Qdog.

Module Qdoh.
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
Import Qa1 QU QT QbS QtP Qc9 Qat QQ QN Qc2 QcV Qmk Qyo QxH QbW Qmg Qk2 QBO Qdl Qnn Qc7 QaE.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import extra.
Import SourceSemantics.
Import QO9 QMG QNr QBr QOZ Qp1 QeX QpD Qgq QNY QfG QoW QpB QN9.
Import list.

Import Qei QtC Qe5 Qgq QJ QsO QDg QkJ QzQ Qt3 Qqb QbK Qob QOq Qyz QmV QQY Qi6 Qvl Qja QEM QRQ Qvx QvA QdY QY QnM QyJ QtR Qof Qod Qn0 Qom QGz Qc9.
Local Opaque root_lookup.

Import QsD QeS Qdo QaS Qcq QbN Qcs Qax Qft QfO QJ Qaa Qg1 Qat QbK Qav QaP Qiw Qa4 QbJ Qgh Qvx QAQ Qae Qaw Qh6 QvA QyJ.
Local Opaque root_lookup.

Import alignment.
Import Qdog Qjd.
Definition blocks {F} (s:state 64 F):=(lift(Ysq(globals s))+7)/8.
Lemma YliA {F} (s t:state 64 F):below_heap s t->blocks t<=blocks s.
Proof. intro L;unfold blocks;apply N.div_le_mono;[lia|];apply N.add_le_mono_r,lift_mono,L. Qed.
Lemma YliB {F} n pc ls rt(s t:state 64 F)v:code s=Yi ->lookup_code Yi(strlit "alloc")[ValWord n]=Some(pc,(ls,rt)) ->
evaluate(pc,set_locals ls s)=(Some(panSem.Return v),t) ->0<w2n n->blocks t<blocks s.
Proof.
intros C L E Pos;pose proof(alloc_room _ _ _ _ _ _ _ C L E)as Lt.
unfold room in Lt.
unfold lookup_code in L;rewrite Yew in L;destruct(_&&_)%bool;[injection L as<- <- <-|discriminate L].
apply(YdT _ _ n v)in E;[|exact C|reflexivity];destruct E as(p&Old&Room&Cap&_&_&Writes).
assert(A:=Ylo p n);apply aligned_w2n in A;change(w2n(Yab p n)mod 8=0)in A.
assert(B:lift(Ysq(globals t))mod 8=0).
{ unfold lift,Ysq;rewrite Writes,FLOOKUP_UPDATE.
destruct(decide(strlit "heap_ptr"=strlit "heap_ptr"));[|congruence]. cbn[ValWord].
destruct(N.leb_spec(w2n(Yab p n))(w2n Yz));[|lia].
destruct(N.ltb_spec(w2n Yz)(w2n Yz-w2n(Yab p n)));[lia|].
pose proof(N.div_mod(w2n(Yab p n))8 ltac:(lia)).
change(w2n Yz)with 2952790016 in*.
apply N.mod_divide;[lia|exists(369098752-w2n(Yab p n)/8);lia]. }
unfold blocks;set(a:=lift(Ysq(globals t)))in*;set(b:=lift(Ysq(globals s)))in*.
pose proof(N.div_mod a 8 ltac:(lia));pose proof(N.div_mod(a+7)8 ltac:(lia));pose proof(N.div_mod(b+7)8 ltac:(lia)).
pose proof(N.mod_lt(b+7)8 ltac:(lia));lia.
Qed.
Lemma YliC {F} key sh e q(s t:state 64 F)v n:arena_check grows q=true ->mapped s ->eval s e=Some(ValWord n) ->
evaluate(DecCall key sh(strlit "alloc") [e]q,s)=(Some(panSem.Return v),t) ->0<w2n n->blocks t<blocks s.
Proof.
intros Chk M Ev E Pos;destruct(bound_return _ _ _ _ _ _ _ _ E)as(body&ls&rt&rv&z&y& (vs&Args&L&Ck) &B&Q&G).
cbn[extra.OPT_MMAP]in Args;rewrite Ev in Args;injection Args as<-;rewrite(proj1 M)in L.
pose proof(YliB _ _ _ _(dec_clock s)z rv(proj1 M)L B Pos)as Drop;change(blocks(dec_clock s))with(blocks s)in Drop.
assert(Mz:mapped z)by exact(YQ _ _ _ _ B M).
pose proof(flat_grows q _ y _ Chk(Mz:mapped(set_var key rv(set_locals(locals s)z)))Q I)as Le;unfold below_heap in Le;cbn[set_var set_locals globals]in Le.
refine(N.le_lt_trans _ _ _ _ Drop);apply YliA;unfold below_heap;rewrite G;exact Le.
Qed.
End Qdoh.

Module Qdoi.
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
Import QN QT QU QaD Qaw QQ QaP QaO Qae QaG QZ Qad QvH QJ Qaf Qaa QG QaS QcC Qdj QdM QY Qec QaH QgP Qej Qv6 Qbo QbQ QaQ QLq QaB Qak Qd2 QfV Qub QcF QkH QaW Qcs Qqh QaM Qor QqD Qao QbN Qla Qlm Qax Qbl QjX QmN QcT Qaj Qau QiY Qcv QfQ QfM Qcq Qb0 Qam Qn1 Qab QaK Qcz QfO Qav QaV Qcn Qde Qfl QdLo QaF5 QgT QbW Qbi QaE Qat Qac Qhq Qai QbH Qi0 Qag.
Open Scope N_scope.
Local Definition sourceBase:N:=2701131776.
Local Opaque evaluate Yi guestAst.
 
Import QDg Qdog Qdoh.
Definition ridge:=While(fst Yamp)Yin.
Definition YliD(p:prog 64):=match p with While _(DecCall _ _ f _ _)=>bool_decide(f=strlit "rlp_encode_word")|_=>false end.
Theorem YliE {F}(start u:state 64 F)lower:mapped start ->base_addr start=n2w sourceBase ->
YD QG.entry_call start lower ->YC QG.entry_call start lower ->lower<=clock u ->
reached QG.entry_call start ridge u ->Y8 u.
Proof.
intros M B U P Time Site.
refine(YkR YliD start u ridge lower _ _ eq_refl eq_refl _ _ _ M B U P eq_refl Site Time).
- vm_compute;reflexivity.
- vm_compute;reflexivity.
- vm_compute;reflexivity.
- destruct tag;reflexivity.
- intros tag tail;destruct tag;reflexivity.
Qed.
End Qdoi.

Module Qdoj.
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
Import Qa1 QU QT QbS QtP Qc9 Qat QQ QN Qc2 QcV Qmk Qyo QxH QbW Qmg Qk2 QBO Qdl Qnn Qc7 QaE.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import extra.
Import SourceSemantics.
Import QO9 QMG QNr QBr QOZ Qp1 QeX QpD Qgq QNY QfG QoW QpB QN9.
Import list.

Import Qei QtC Qe5 Qgq QJ QsO QDg QkJ QzQ Qt3 Qqb QbK Qob QOq Qyz QmV QQY Qi6 Qvl Qja QEM QRQ Qvx QvA QdY QY QnM QyJ QtR Qof Qod Qn0 Qom QGz Qc9.
Local Opaque root_lookup.

Import QsD QeS Qdo QaS Qcq QbN Qcs Qax Qft QfO QJ Qaa Qg1 Qat QbK Qav QaP Qiw Qa4 QbJ Qgh Qvx QAQ Qae Qaw Qh6 QvA QyJ.
Local Opaque root_lookup.

Import alignment.
Import Qdog Qjd Qdoh.
Lemma YliF {F} (len:N)(s t:state 64 F)v:mapped s ->Ya s(strlit "klen")(n2w len) ->1<=len<=9 ->evaluate(Yh guestFn_mpt_nibble_key,s)=(Some(panSem.Return v),t) ->
blocks t<blocks s.
Proof.
intros M K Len E;change(evaluate(Seq key_short key_long,s)=(Some(panSem.Return v),t))in E.
rewrite evaluate_eqn in E;cbn[evaluate_body]in E;rewrite fix_clock_evaluate in E.
destruct(evaluate(key_short,s))as[r u]eqn:A;unfold key_short in A;cbn[Yh guestFn_mpt_nibble_key body]in A.
rewrite evaluate_eqn in A;cbn[evaluate_body]in A.
match type of A with context[match ?x with _=>_ end]=>destruct x as[[[w]| |]|]end;try(injection A as<- <-;discriminate E).
destruct(bool_decide _);cbn[negb]in A.
- rewrite evaluate_eqn in A;cbn[evaluate_body]in A;injection A as<- <-.
unfold key_long in E;cbn[Yh guestFn_mpt_nibble_key body]in E.
refine(YliC _ _ _ _ s t v(n2w(2*len))_ M _ E _);[vm_compute;reflexivity| |rewrite w2n_n2w,N.mod_small;[lia|change(dimword 64)with 18446744073709551616;lia]].
cbn[eval extra.OPT_MMAP];unfold Ya in K;rewrite K;rewrite<-word_mul_n2w;reflexivity.
- rewrite evaluate_eqn in A;cbn[evaluate_body]in A;rewrite fix_clock_evaluate in A.
match type of A with context[evaluate(?c,s)]=>destruct(evaluate(c,s))as[r1 u1]eqn:C1 end.
assert(L1:successful r1 ->below_heap s u1)by(intro Ok;refine(flat_grows _ s u1 r1 _ M C1 Ok);vm_compute;reflexivity).
pose proof(YQ _ _ _ _ C1 M)as M1.
destruct r1 as[x|].
+injection A as<- <-;injection E as -> <-.
exfalso;rewrite evaluate_eqn in C1;cbn[evaluate_body]in C1.
repeat match type of C1 with match ?x with _=>_ end=_=>destruct x|(if ?x then _ else _)=_=>destruct x end;discriminate C1.
+pose proof(L1 I)as Le;unfold below_heap in Le.
destruct r as[x|].
*injection E as -> <-.
assert(Lt:blocks u<blocks u1).
{ refine(YliC _ _ _ _ u1 u v(n2w 64)_ M1 _ A _);vm_compute;reflexivity. }
exact(N.lt_le_trans _ _ _ Lt(YliA s u1 Le)).
*exfalso;destruct(bound_none _ _ _ _ _ _ _ A)as(st&y&Q).
destruct(YpG _ _ _ _ Q)as(z&_&R).
rewrite evaluate_eqn in R;cbn[evaluate_body]in R.
repeat match type of R with match ?x with _=>_ end=_=>destruct x|(if ?x then _ else _)=_=>destruct x end;discriminate R.
Qed.
Lemma YliG {F}(s:state 64 F)a b e c d(len:N):mapped s ->eval s e=Some(ValWord(n2w len))->1<=len<=9 ->
forall body ls rt v z,QJ.entry_call s(strlit "mpt_set")[a;b;e;c;d]body ls rt ->
evaluate(body,set_locals ls(dec_clock s))=(Some(panSem.Return v),z) ->blocks z<blocks s.
Proof.
intros M Arg Len body ls rt v z(vs&Args&L&Ck)B.
rewrite(proj1 M)in L;unfold lookup_code in L.
assert(D:FLOOKUP Yi(strlit "mpt_set")=Some([(strlit "m",One);(strlit "key",One);(strlit "klen",One);(strlit "vptr",One);(strlit "vlen",One)],(Yh guestFn_mpt_set,One)))by(vm_compute;reflexivity).
rewrite D in L;destruct(andb _ _)in L;[injection L as<- <- <-|discriminate L].
cbn[extra.OPT_MMAP]in Args;rewrite Arg in Args.
destruct(eval s a)as[va|];[|discriminate Args];destruct(eval s b)as[vb|];[|discriminate Args];
destruct(eval s c)as[vc|];[|discriminate Args];destruct(eval s d)as[vd|];[|discriminate Args];injection Args as<-.
set(en:=set_locals _(dec_clock s))in B.
assert(Me:mapped en)by exact M.
assert(K:eval en(Var Local(strlit "klen"))=Some(ValWord(n2w len)))by reflexivity.
change(evaluate(DecCall(strlit "nk")(Comb[One;One])(strlit "mpt_nibble_key")[Var Local(strlit "m");Var Local(strlit "key");Var Local(strlit "klen")]set_rest,en)=(Some(panSem.Return v),z))in B.
destruct(bound_return _ _ _ _ _ _ _ _ B)as(body2&l2&rt2&rv&u&y& (vs2&Args2&L2&Ck2) &B2&Q&G).
rewrite(proj1 Me)in L2;unfold lookup_code in L2.
assert(D2:FLOOKUP Yi(strlit "mpt_nibble_key")=Some([(strlit "m",One);(strlit "key",One);(strlit "klen",One)],(Yh guestFn_mpt_nibble_key,Comb[One;One])))by(vm_compute;reflexivity).
rewrite D2 in L2;destruct(andb _ _)in L2;[injection L2 as<- <- <-|discriminate L2].
cbn[extra.OPT_MMAP]in Args2;rewrite K in Args2.
destruct(eval en(Var Local(strlit "m")))as[v1|];[|discriminate Args2];destruct(eval en(Var Local(strlit "key")))as[v2|];[|discriminate Args2];injection Args2 as<-.
match type of B2 with evaluate(_,?e2)=_=>assert(Lt:blocks u<blocks e2)by(refine(YliF len e2 u rv Me _ Len B2);reflexivity);change(blocks e2)with(blocks s)in Lt end.
assert(Mu:mapped u)by exact(YQ _ _ _ _ B2 Me).
assert(Ck3:arena_check grows set_rest=true)by(vm_compute;reflexivity).
pose proof(flat_grows set_rest _ y _ Ck3(Mu:mapped(set_var(strlit "nk")rv(set_locals(locals en)u)))Q I)as Le.
unfold below_heap in Le;cbn[set_var set_locals globals]in Le;refine(N.le_lt_trans _ _ _ _ Lt);apply YliA;unfold below_heap;rewrite G;exact Le.
Qed.
End Qdoj.

Module Qdok.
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
Import Qa1 QU QT QbS QtP Qc9 Qat QQ QN Qc2 QcV Qmk Qyo QxH QbW Qmg Qk2 QBO Qdl Qnn Qc7 QaE.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import extra.
Import SourceSemantics.
Import QO9 QMG QNr QBr QOZ Qp1 QeX QpD Qgq QNY QfG QoW QpB QN9.
Import list.

Import Qei QtC Qe5 Qgq QJ QsO QDg QkJ QzQ Qt3 Qqb QbK Qob QOq Qyz QmV QQY Qi6 Qvl Qja QEM QRQ Qvx QvA QdY QY QnM QyJ QtR Qof Qod Qn0 Qom QGz Qc9.
Local Opaque root_lookup.

Import QsD QeS Qdo QaS Qcq QbN Qcs Qax Qft QfO QJ Qaa Qg1 Qat QbK Qav QaP Qiw Qa4 QbJ Qgh Qvx QAQ Qae Qaw Qh6 QvA QyJ.
Local Opaque root_lookup.

Import alignment.
Import Qdog Qjd.

Import QhI QmH QAp.
Lemma YliH {F}(s t:state 64 F)vs pc ls sh v:
mapped s->lookup_code Yi(strlit "rlp_encode_word")vs=Some(pc,(ls,sh))->
evaluate(pc,set_locals ls(dec_clock s))=(Some(panSem.Return v),t)->
exists n:N,v=ValWord(n2w n) /\ 1<=n<=9.
Proof.
intros M L E;unfold lookup_code in L;destruct(FLOOKUP Yi _)as[[ps[b ret]]|]eqn:D;[|discriminate L].
destruct(andb _ _)eqn:Ok;[|discriminate L];injection L as<- <- <-.
apply Bool.andb_true_iff in Ok as[_ Sh];apply bool_decide_spec in Sh.
set(x:=set_locals _(dec_clock s))in E.
assert(W:YM1 x {|wm:=memory x;wg:=fun a=>FLOOKUP(globals x)a|})by(split;auto).
destruct(YaN YI b x)as[k K].
assert(A:List.map snd ps=List.map(shape_of(a:=64))vs).
{ clear -Sh;revert vs Sh;induction ps as[|p ps IH];intros vs Sh;inversion Sh;subst;[reflexivity|cbn[map];f_equal;[assumption|apply IH;assumption]]. }
destruct(YkRs F ps b ret D x _ vs(fun _=>True) (fun u _ _=>YGY 1 9 u)
M W eq_refl A(conj(fun _ _=>I)(fun _ _ _ _ P=>proj2 P))_ _ _ E ltac:(discriminate)K)as[w[_ V]].
destruct v as[[a]| |];try contradiction;exists(w2n a);rewrite n2w_w2n;split;[reflexivity|exact V].
Qed.
End Qdok.

Module Qdol.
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
Import Qa1 QU QT QbS QtP Qc9 Qat QQ QN Qc2 QcV Qmk Qyo QxH QbW Qmg Qk2 QBO Qdl Qnn Qc7 QaE.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import extra.
Import SourceSemantics.
Import QO9 QMG QNr QBr QOZ Qp1 QeX QpD Qgq QNY QfG QoW QpB QN9.
Import list.

Import Qei QtC Qe5 Qgq QJ QsO QDg QkJ QzQ Qt3 Qqb QbK Qob QOq Qyz QmV QQY Qi6 Qvl Qja QEM QRQ Qvx QvA QdY QY QnM QyJ QtR Qof Qod Qn0 Qom QGz Qc9.
Local Opaque root_lookup.

Import QsD QeS Qdo QaS Qcq QbN Qcs Qax Qft QfO QJ Qaa Qg1 Qat QbK Qav QaP Qiw Qa4 QbJ Qgh Qvx QAQ Qae Qaw Qh6 QvA QyJ.
Local Opaque root_lookup.

Import alignment.
Import Qdog Qjd Qdoh Qdoj Qdok QDg QaD Qa0.
Lemma call_none {F} f args(s t:state 64 F):evaluate(panLang.Call(Some(None,None))f args,s)=(None,t) ->
exists b ls rt v z,QJ.entry_call s f args b ls rt/\evaluate(b,set_locals ls(dec_clock s))=(Some(panSem.Return v),z) /\t=set_locals(locals s)z.
Proof.
intro E;rewrite evaluate_eqn in E;cbn[evaluate_body]in E.
destruct(extra.OPT_MMAP _ _)as[vs|]eqn:A;[|discriminate E].
destruct(lookup_code _ _ _)as[[b[ls rt]]|]eqn:L;[|discriminate E].
destruct(clock s=?0)eqn:Ck;[discriminate E|apply N.eqb_neq in Ck];rewrite fix_clock_evaluate in E.
destruct(evaluate(b,_))as[o z]eqn:Bb.
destruct o as[[| | | |v|tag exn|ev']|];try discriminate E.
destruct(negb _)in E;[discriminate E|];injection E as<-.
exists b,ls,rt,v,z;split;[exists vs;auto|split;[exact Bb|reflexivity]].
Qed.

Lemma YliI {F}(s t:state 64 F):mapped s->evaluate(Yin,s)=(None,t)->blocks t<blocks s.
Proof.
intros M E;destruct(Yhk _ _ _ _ _ s t E)as(vs&p&ls&sh&val&z&u&Args&Look&Run&Tail& ->).
destruct(Ya4 _ _ _ _ Tail)as(v&Call&Last).
rewrite(proj1 M)in Look.
destruct(YliH s z vs p ls sh val M Look Run)as[n[->Len]].
assert(B:blocks z<=blocks s).
{ apply YliA;unfold below_heap.
unfold lookup_code in Look.
assert(D:FLOOKUP Yi(strlit "rlp_encode_word")=Some([(strlit "dst",One);(strlit "w",One)],(Yh guestFn_rlp_encode_word,One)))by(vm_compute;reflexivity).
rewrite D in Look;destruct(andb _ _)in Look;[injection Look as<- <- <-|discriminate Look].
match type of Run with evaluate(_,?st)=_=>refine(body_fits(Ysq(globals s))_ st z _ _ _ _ M(N.le_refl _)Run)end;vm_compute;reflexivity. }
set(mid:=set_var(strlit "klen") (ValWord(n2w n)) (set_locals(locals s)z))in*.
assert(Map:mapped mid)by exact(YQ _ _ _ _ Run M).
destruct(call_none _ _ mid v Call)as(pc&ls1&rt&rv&out&Enter&Back&->).
assert(K:eval mid(Var Local(strlit "klen"))=Some(ValWord(n2w n))).
{ unfold mid;cbn[eval set_var locals set_locals];rewrite FLOOKUP_UPDATE;destruct(decide(strlit "klen"=strlit "klen"));congruence. }
pose proof(YliG mid _ _ _ _ _ n Map K Len _ _ _ _ _ Enter Back)as Drop.
rewrite evaluate_eqn in Last;cbn[evaluate_body]in Last.
repeat match type of Last with context[match ?x with _=>_ end]=>destruct x eqn:?|context[if ?b then _ else _]=>destruct b eqn:? end;try discriminate Last;injection Last as<-.
exact(N.lt_le_trans _ _ _ Drop B).
Qed.
End Qdol.

Module Qdom.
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
Import QN QT QU QaD Qaw QQ QaP QaO Qae QaG QZ Qad QvH QJ Qaf Qaa QG QaS QcC Qdj QdM QY Qec QaH QgP Qej Qv6 Qbo QbQ QaQ QLq QaB Qak Qd2 QfV Qub QcF QkH QaW Qcs Qqh QaM Qor QqD Qao QbN Qla Qlm Qax Qbl QjX QmN QcT Qaj Qau QiY Qcv QfQ QfM Qcq Qb0 Qam Qn1 Qab QaK Qcz QfO Qav QaV Qcn Qde Qfl QdLo QaF5 QgT QbW Qbi QaE Qat Qac Qhq Qai QbH Qi0 Qag.
Open Scope N_scope.
Local Definition sourceBase:N:=2701131776.
Local Opaque evaluate Yi guestAst.
Import QDg Qdog Qdoh Qdoi Qdol QeS QbW Qaa QJ Qae.
Theorem ridge_budget {F} root(start:state 64 F)limit b:(forall s,reached root start ridge s->blocks s<=limit)->Yb2 root start Yin b ->
let g:=fst Yamp in let c:=YI(While g Yin)in
Yb2 root start(While g Yin) (c+(c+b)*(1+limit)).
Proof.
intros Limit Price g c s r t h Reached M E good W.
set(rank:=fun st:state 64 F=>1+blocks st).
assert(Bound:h<=c+(c+b)*rank s).
{ eapply(Ynt YI g Yin(fun st k=>mapped st/\ reached root start(While g Yin)st/\ k=rank st)b);
[|exact(conj M(conj Reached eq_refl))|exact E|exact good|exact W].
intros st k v res u[Map[At ->]]G nz clk B nt.
assert(Row:reached root start Yin(dec_clock st))by
(eapply reached_child;[exact At|eapply while_body_run;eassumption||lia]).
split;[intros j;exact(Price(dec_clock st)res u j Row Map B nt)|].
destruct res as[exit|];[destruct exit|];try solve[unfold rank;lia].
- exfalso;exact(YEd Yin eq_refl _ _ B).

- exists(rank u);split;[|split;[exact(YQ _ _ _ _ B Map)|split;[|reflexivity]]].
2:{ eapply reached_child;[exact At|eapply while_next_run with(w:=v) (r:=None);[exact G|exact nz|lia|exact B|left;reflexivity]]. }
apply N.add_lt_mono_l;exact(YliI(dec_clock st)u Map B). }
eapply N.le_trans;[exact Bound|];apply N.add_le_mono_l,N.mul_le_mono_l.
unfold rank;pose proof(Limit s Reached);lia.
Qed.
End Qdom.

Module Qdon.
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
Import Qa1 QU QT QbS QtP Qc9 Qat QQ QN Qc2 QcV Qmk Qyo QxH QbW Qmg Qk2 QBO Qdl Qnn Qc7 QaE.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import extra.
Import SourceSemantics Parameters.
Import QO9 QMG QNr QBr QOZ Qp1 QeX QpD Qgq QNY QfG QoW QpB QN9.
Import list.

Import Qei QtC Qe5 Qgq QJ QsO QDg QkJ QzQ QaJA QFu QFi Qdom Qdoi Qdoh.
Section VariableRoom.
Variable limit:N.
Definition ridge_extra row(g:exp 64)(body:prog 64):=Some((YI(While g body)+row)*(1+limit)).
Definition ridge_work(update digest:N):=(127+4*(1+limit))+(1+limit)*(340+update)+digest.
Lemma ridge_reflects update digest:normal_quote_using(ridge_extra(340+update))(YZ9 update digest)(Yh guestFn_build_mpt_indexed)=Some(ridge_work update digest).
Proof.
unfold Yh;cbn[guestFn_build_mpt_indexed body normal_quote_using].
reduce_sized_trie_calls update digest;cbn[ridge_extra YjB Yp7 YAz option_map].
f_equal;repeat match goal with|-context[YI ?p]=>let n:=eval vm_compute in(YI p)in change(YI p)with n end;
unfold ridge_work;nia.
Qed.

Lemma ridge_loop {F} root(start:state 64 F)b:
(forall s,reached root start ridge s->blocks s<=limit)->Yb2 root start Yin b ->
reached_loops root start(ridge_extra b)(Yh guestFn_build_mpt_indexed).
Proof.
intros Lim Row;unfold Yh;cbn[guestFn_build_mpt_indexed body reached_loops];split;[|repeat split].
intros extra H;unfold ridge_extra in H;injection H as<-;exact(ridge_budget root start limit b Lim Row).
Qed.
Local Opaque Yin YZ9 ridge_extra Yams guestFn_build_mpt_indexed.
Theorem ridge_trie_budget {F} root(start:state 64 F)update digest:
(forall s,reached root start ridge s->blocks s<=limit)->
Yb2 root start(Yh guestFn_mpt_set)update ->
Yb2 root start(Yh guestFn_mpt_root)digest ->
Yb2 root start(Yh guestFn_build_mpt_indexed)(ridge_work update digest).
Proof.
intros Lim U R;pose proof(Yc9Y _ _ _ _ U R)as Env.
apply(YWx root start(ridge_extra(340+update))(YZ9 update digest)Env);
[apply ridge_loop;[exact Lim|];exact(YNN root start _ _ Env Yin _(YSR _) (Yc9b update digest))|exact(ridge_reflects update digest)].
Qed.


End VariableRoom.
End Qdon.

Module Qdoo.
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
Import QN QT QU QaD Qaw QQ QaP QaO Qae QaG QZ Qad QvH QJ Qaf Qaa QG QaS QcC Qdj QdM QY Qec QaH QgP Qej Qv6 Qbo QbQ QaQ QLq QaB Qak Qd2 QfV Qub QcF QkH QaW Qcs Qqh QaM Qor QqD Qao QbN Qla Qlm Qax Qbl QjX QmN QcT Qaj Qau QiY Qcv QfQ QfM Qcq Qb0 Qam Qn1 Qab QaK Qcz QfO Qav QaV Qcn Qde Qfl QdLo QaF5 QgT QbW Qbi QaE Qat Qac Qhq Qai QbH Qi0 Qag.
Open Scope N_scope.
Local Definition sourceBase:N:=2701131776.
Local Opaque evaluate Yi guestAst.
Import Qft Qq2 Ql3 QcY Qdx Qax Qdoi.
Fixpoint rest_after(n:nat)(p:prog 64):prog 64:=match n,p with
|Datatypes.S j,Seq _ q=>rest_after j q
|_,_=>p end.
Definition YFZ:=rest_after 5%nat Yfp.
Example tail_checks:
YjS[]YFZ=true/\ YhI YFZ=true/\
excludes_site YlQ YDY YFZ=true/\
forallb(YaG YliD writer_family)(functions guestAst)=true.
Proof. vm_compute;repeat split;reflexivity. Qed.
Theorem YliJ {F}(s t:state 64 F)low:code s=Yi ->
YjA(Yks low)s ->
reached YFZ s ridge t ->YjA(Yks low)t.
Proof.
intros C Floor Path;destruct tail_checks as(Marks&Pure&NoMem&Table).
destruct output_floor_checks as(_&Closed&_).
refine(Ym9 YFZ s low C _ YliD Table Marks Pure Floor _ _ Path eq_refl).
intros p st args Site Here;pose proof(YaT _ _ Closed _ _ _ _ C NoMem Site)as Absent.
destruct p;cbn[YN]in Here;try contradiction;destruct Here as[->_];discriminate Absent.
Qed.
Import QeS Qdoh Qdog Qfp Qgk Qdon.
Theorem tail_blocks {F}(s t:state 64 F):mapped s ->has_heap s ->
reached YFZ s ridge t ->blocks t<=(room s+6)/8.
Proof.
intros M(l&h&P&_&Hi)At.
destruct(YliJ s t(w2n h) (proj1 M) (ex_intro _ h(conj P(conj(N.le_refl _)Hi)))At)as(g&Q&Low&High).
rewrite(YDg s h P Hi).
unfold blocks,lift,Ysq;rewrite Q;cbn[ValWord].
rewrite(proj2(N.leb_le(w2n g)(w2n Yz))High).
destruct(N.ltb_spec(w2n Yz)(w2n Yz-w2n g));[lia|].
apply N.Div0.div_le_mono;lia.
Qed.
End Qdoo.

Module Qdop.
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
Import QN QT QU QaD Qaw QQ QaP QaO Qae QaG QZ Qad QvH QJ Qaf Qaa QG QaS QcC Qdj QdM QY Qec QaH QgP Qej Qv6 Qbo QbQ QaQ QLq QaB Qak Qd2 QfV Qub QcF QkH QaW Qcs Qqh QaM Qor QqD Qao QbN Qla Qlm Qax Qbl QjX QmN QcT Qaj Qau QiY Qcv QfQ QfM Qcq Qb0 Qam Qn1 Qab QaK Qcz QfO Qav QaV Qcn Qde Qfl QdLo QaF5 QgT QbW Qbi QaE Qat Qac Qhq Qai QbH Qi0 Qag.
Open Scope N_scope.
Local Definition sourceBase:N:=2701131776.
Local Opaque evaluate Yi guestAst.
Import Qft Qq2 Ql3 QcY Qdx Qax Qdoi Qdoo QdoH QsD.
Example tail_checks:
YjS[]YFZ=true/\ YhI YFZ=true/\
excludes_site YlQ YDY YFZ=true/\
forallb(YaG cap_mark writer_family)(functions guestAst)=true.
Proof. vm_compute;repeat split;reflexivity. Qed.
Theorem YliK {F}(s t:state 64 F)low:code s=Yi ->
YjA(Yks low)s ->
reached YFZ s YI7 t ->YjA(Yks low)t.
Proof.
intros C Floor Path;destruct tail_checks as(Marks&Pure&NoMem&Table).
destruct output_floor_checks as(_&Closed&_).
refine(Ym9 YFZ s low C _ cap_mark Table Marks Pure Floor _ _ Path eq_refl).
intros p st args Site Here;pose proof(YaT _ _ Closed _ _ _ _ C NoMem Site)as Absent.
destruct p;cbn[YN]in Here;try contradiction;destruct Here as[->_];discriminate Absent.
Qed.
Import QeS Qdoh Qdo6 Qfp Qgk Qdon.
Theorem tail_blocks {F}(s t:state 64 F):mapped s ->has_heap s ->
reached YFZ s YI7 t ->room t<=room s.
Proof.
intros M(l&h&P&_&Hi)At.
destruct(YliK s t(w2n h) (proj1 M) (ex_intro _ h(conj P(conj(N.le_refl _)Hi)))At)as(g&Q&Low&High).
rewrite(YDg s h P Hi),(YDg t g Q High);lia.
Qed.
End Qdop.

Module Qdoq.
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
Import Qa1 QU QT QbS QtP Qc9 Qat QQ QN Qc2 QcV Qmk Qyo QxH QbW Qmg Qk2 QBO Qdl Qnn Qc7 QaE.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import extra.
Import SourceSemantics.
Import QO9 QMG QNr QBr QOZ Qp1 QeX QpD Qgq QNY QfG QoW QpB QN9.
Import list.

Import Qei QtC Qe5 Qgq QJ QsO QDg QkJ QzQ Qt3 Qqb QbK Qob QOq Qyz QmV QQY Qi6 Qvl Qja QEM QRQ Qvx QvA QdY QY QnM QyJ QtR Qof Qod Qn0 Qom QGz Qc9.
Local Opaque root_lookup.

Import QsD QeS Qdo QaS Qcq QbN Qcs Qax Qft QfO QJ Qaa Qg1 Qat QbK Qav QaP Qiw Qa4 QbJ Qgh Qvx QAQ Qae Qaw Qh6 QvA QyJ.
Local Opaque root_lookup.
Import Qdo6.

 
Definition YliL(r:option(panSem.result 64)) (extra:N):N:=
match r with None|Some panSem.Continue=>0|_=>extra end.
Definition row_bound {F} C root(start:state 64 F)body price extra:=
forall s,reached root start body s ->mapped s ->
forall r u,evaluate(body,s)=(r,u) ->r<>Some TimeOut ->
pays C s body(price+YliL r extra).

Section Exit.
Context {F:Type}.
Variable C:N.
Theorem YliM g body(inv:state 64 F ->N ->Prop)price extra
(step:forall s n v r u,inv s n ->eval s g=Some(ValWord v) ->v<>n2w 0 ->0<clock s ->evaluate(body,dec_clock s)=(r,u) ->r<>Some TimeOut ->
pays C(dec_clock s)body(price+YliL r extra) /\ match r with None|Some panSem.Continue=>exists m,m<n/\inv u m|_=>0<n end):
forall n s,inv s n ->pays C s(While g body) (YI(While g body)+(YI(While g body)+price)*n+extra).
Proof.
induction n as[n IH]using(well_founded_induction N.lt_wf_0).
intros s I r t k E good W.
rewrite Ybb in W;cbn[work_layer]in W;unfold Yao in W.
rewrite evaluate_eqn in E;cbn[evaluate_body]in E;rewrite fix_clock_evaluate in E.
destruct(eval s g)as[[[v]|fs|nm fs]|]eqn:G;try solve[injection W as<-;injection E as<- <-;cbn[left];lia].
destruct(bool_decide(v=n2w 0))eqn:Z;cbn[negb andb]in E,W;[injection W as<-;injection E as<- <-;cbn[left];lia|].
destruct(clock s=?0)eqn:K;[injection E as<- <-;contradiction|apply N.eqb_neq in K].
cbn[negb andb]in W;destruct(evaluate(body,dec_clock s))as[res u]eqn:B.
assert(nt:res<>Some TimeOut)by(intros ->;injection E as<- _;contradiction).
destruct(step _ _ _ _ _ I G ltac:(intro e;apply(proj2(bool_decide_spec _))in e;congruence)ltac:(lia)B nt)as[bound next].
destruct(YaN YI body(dec_clock s))as[j J];pose proof(bound _ _ _ B nt J)as Pd;change(room(dec_clock s))with(room s)in Pd.
rewrite<-Ybb,J in W.
destruct res as[res|];[destruct res|];cbn[Yli]in W;cbn[left YliL]in Pd;
try solve[injection W as<-;injection E as<- <-;cbn[left];nia].
all:destruct next as(m&smaller&next);
destruct(YaN YI(While g body)u)as[h H];
pose proof(IH _ smaller u next _ _ _ E good H);rewrite H in W;injection W as<-;nia.
Qed.
End Exit.

Lemma YliN {F} C root(start s:state 64 F)i e b pos row extra L:
framed_stride i b=Some 1 ->L<2^63 ->
(forall st u:state 64 F,eval st e=Some(ValWord pos) ->evaluate(b,st)=(None,u) ->eval u e=Some(ValWord pos)) ->
(forall st:state 64 F,eval st e=Some(ValWord pos) ->eval(dec_clock st)e=Some(ValWord pos)) ->
framed_stride i b=Some 1 ->row_bound C root start b row extra ->
reached root start(While(below i e)b)s ->mapped s ->Ya s i(n2w 0) ->eval s e=Some(ValWord pos) ->w2n pos<=L ->
pays C s(While(below i e)b) (scan_cost(below i e)b row L+extra).
Proof.
intros Step Small Keep Tick _ Body Site M Zero Upper Fit.
set(inv:=fun(st:state 64 F)(n:N)=>exists v,Ya st i(n2w v) /\v<=w2n pos/\reached root start(While(below i e)b)st/\mapped st/\eval st e=Some(ValWord pos) /\n=L+1-v).
refine(YliM C(below i e)b inv row extra _(L+1)s _).
2:{ exists 0;split;[exact Zero|split;[lia|split;[exact Site|split;[exact M|split;[exact Upper|lia]]]]]. }
intros st n w r u(v&Idx&Le&Here&Map&Up& ->)G Nz Ck Run Ok.
pose proof(YkOM st i e v pos w Idx Up ltac:(lia)ltac:(lia)G Nz)as Lt.
pose proof(reached_child _ _ _ _ _ _ Here(while_body_run _ _ _ _ G Nz ltac:(lia)))as Inside.
split;[exact(Body(dec_clock st)Inside Map _ _ Run Ok)|].
pose proof(Yary _ _ _ Step(dec_clock st)(n2w v)Idx)as Next;rewrite Run in Next.
destruct r as[r|];[destruct r|];try lia;try contradiction.
exists(L+1-(v+1));split;[lia|];exists(v+1);split;[rewrite<-word_add_n2w;exact Next|split;[lia|]].
split;[eapply reached_child;[exact Here|eapply while_next_run;[exact G|exact Nz|lia|exact Run|auto]]|].
split;[exact(YQ _ _ _ _ Run Map)|split;[exact(Keep(dec_clock st)u(Tick st Up)Run)|reflexivity]].
Qed.
End Qdoq.

Module Qdor.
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
Import Qa1 QU QT QbS QtP Qc9 Qat QQ QN Qc2 QcV Qmk Qyo QxH QbW Qmg Qk2 QBO Qdl Qnn Qc7 QaE.
Import extra.
Import SourceSemantics.
Import QO9 QMG QNr QBr QOZ Qp1 QeX QpD Qgq QNY QfG QoW QpB QN9.
Import list.
Import Qei QtC Qe5 Qgq QsO QDg QkJ QzQ Qt3 Qqb Qob QOq Qyz QmV QQY Qi6 Qvl Qja QEM QRQ QdY QY QnM QtR Qof Qod Qn0 Qom QGz Qc9 QsD QeS Qdo QaS Qcq QbN Qcs Qax Qft QfO QJ Qaa Qg1 Qat QbK Qav QaP Qiw Qa4 QbJ Qgh Qvx QAQ Qae Qaw Qh6 QvA QyJ Qdo6 QdoI Qa6S.












Open Scope N_scope.
Local Opaque evaluate Yi.



















Import QdoB.
Local Opaque root_lookup.
Local Abbreviation replay:=(Yh guestFn_compute_state_root).
Import Qdoq.
Lemma exit_seq {F} root(start s:state 64 F)i e b q pos row extra last L:
framed_stride i b=Some 1 ->L<2^63 ->
(forall st u:state 64 F,eval st e=Some(ValWord pos) ->evaluate(b,st)=(None,u) ->eval u e=Some(ValWord pos)) ->
(forall st:state 64 F,eval st e=Some(ValWord pos) ->eval(dec_clock st)e=Some(ValWord pos)) ->
row_bound 0 root start b row extra ->
reached root start(Seq(While(below i e)b)q)s ->mapped s ->Ya s i(n2w 0) ->eval s e=Some(ValWord pos) ->w2n pos<=L ->
(forall u:state 64 F,evaluate(While(below i e)b,s)=(None,u) ->reached root start q u ->mapped u ->YbL u q last) ->
YbL s(Seq(While(below i e)b)q) (1+(scan_cost(below i e)b row L+extra+last)).
Proof.
intros Step Small Keep Tick Body Site M Zero Upper Fit Tail;apply Yzh.
- pose proof(pays_work 0 _ _ _(YliN 0 root start s i e b pos row extra L Step Small Keep Tick Step Body
(reached_child _ _ _ _ _ _ Site(seq_left_run _ _ _))M Zero Upper Fit))as H.
rewrite N.mul_0_l,N.add_0_r in H;exact H.
- intros u Run;exact(Tail u Run(reached_child _ _ _ _ _ _ Site(seq_right_run _ _ _ _ Run)) (YQ _ _ _ _ Run M)).
Qed.

Definition exit_tail x r3 r4 w e L:=YI YkOR+(w+(1+(YI(Assign Local(strlit "i")zero)+
(1+(scan_cost(below(strlit "i") (var "cap"))YGp r3 L+x+
YVQ(count_word "aw") (1+(YI(Assign Local(strlit "i")zero)+
(1+(scan_cost(below(strlit "i") (var "acap"))account_row r4 L+x+e))))))))).

Definition exit_cost x y available r1 r3 r4 w e L c:=YVQ(count_word "sw") (YVQ zero
(1+((scan_cost(below(strlit "i") (var "cap"))YuO r1 L+x+c*(available))+exit_tail y r3 r4 w e L))).
Section Composition.
Context {F:Type}.
Variable root:prog 64.
Variable start:state 64 F.
Variables L C w za available:N.
Variable callee:mlstring ->option N.
Hypothesis small:L<2^63.
Hypothesis Counts:Y53 root start L.
Hypothesis Env:YiY root start callee.
Hypothesis Wit:paid C root start(Yh guestFn_mpt_from_witness)w.
Hypothesis Rootp:paid C root start(Yh guestFn_mpt_root)za.
Hypothesis Space:forall s,reached root start YI7 s ->room s<=available.
Lemma exit_paid x1 y1 r1 r3 r4 e:row_bound C root start YuO r1 x1 ->row_bound 0 root start YGp r3 y1 ->
row_bound 0 root start account_row r4 y1 ->Yb2 root start YSU e ->
Yb2 root start YI7(exit_cost x1 y1 available r1 r3 r4 w e L C).
Proof.
intros Row1 Row3 Row4 End s x y k R M;revert x y k;change(YbL s YI7(exit_cost x1 y1 available r1 r3 r4 w e L C)).
pose proof(Space _ R)as Initial.
pose proof(proj1 Counts s R M)as(tab&pos&Tab&Slot&Fit).
destruct phrases as(E1&E2&E3&E4&E5&E6&E7&E8&_).
destruct root_strides as(St&Keep).
rewrite E1 in R|-*;unfold exit_cost;apply(YSP root start);[exact R|];intros v V R1.
pose proof(YOJ _ _ _ _ _ Tab Slot V)as ->.
apply(YSP root start);[exact R1|];intros z Z R2;cbn[zero eval]in Z;injection Z as<-.
set(s2:=set_var(strlit "i")_ _)in*.
assert(Cap:Ya s2(strlit "cap")pos)by(apply YN6;[discriminate|apply YBT]).
rewrite E2 in R2|-*.
apply(YlhK C available);[exact Initial| |].
{ refine(YliN C root start s2(strlit "i")(var "cap")YuO pos r1 x1 L _ small _ _ _ Row1 _ M(YBT _ _ _)Cap Fit).
- exact(f_equal(fun x=>snd(fst(fst(fst(fst(fst x))))))St).
- intros st y;exact(Y0l "cap" YuO pos st y(f_equal(fun x=>snd(fst(fst(fst(fst x)))))St)).
- intros st H;exact H.
- exact(f_equal(fun x=>snd(fst(fst(fst(fst(fst x))))))St).
- exact(reached_child _ _ _ _ _ _ R2(seq_left_run _ _ _)).
}
intros s3 Run.
pose proof(reached_child _ _ _ _ _ _ R2(seq_right_run _ _ _ _ Run))as R3;pose proof(YQ _ _ _ _ Run M)as M3.
pose proof(YkON(strlit "cap")_ s2 s3 pos Keep Cap Run)as Cap3.
rewrite E3 in R3|-*;unfold exit_tail;rewrite E3 at 1.
match goal with|- YbL _ _(?d+(w+?h)+C*room s3) =>replace(d+(w+h)+C*room s3)with(d+((w+C*room s3)+h))by lia end.
apply YkOO;[| |exact M3].
{ intros body ls rt Enter a b c.
pose proof(reached_child _ _ _ _ _ _ R3(bound_run _ _ _ _ _ _ _ _ _ Enter))as Rb.
destruct Enter as(vs&_&Look&_).
assert(body=Yh guestFn_mpt_from_witness)as ->.
{ unfold lookup_code in Look;rewrite(proj1 M3)in Look.
assert(D:FLOOKUP Yi(strlit "mpt_from_witness")=Some([(strlit "db",One);(strlit "root_hash",One);(strlit "secured",One)],(Yh guestFn_mpt_from_witness,One)))by(vm_compute;reflexivity).
rewrite D in Look;destruct(andb _ _)in Look;[injection Look;congruence|discriminate Look]. }
exact(pays_work C _ _ _(Wit _ Rb M3)a b c). }
intros s4 z4 v4 Eq4 Step4 M4z.
pose proof(reached_child _ _ _ _ _ _ R3 Step4)as R4.
assert(M4:mapped s4)by(rewrite Eq4;exact M4z).
assert(Cap4:Ya s4(strlit "cap")pos)by(rewrite Eq4;apply YN6;[discriminate|exact Cap3]).
clear Eq4 Step4 M4z. rewrite E4 in R4|-*.
apply Yc2D;intros z Z Run4;cbn[zero eval]in Z;injection Z as<-.
pose proof(reached_child _ _ _ _ _ _ R4(seq_right_run _ _ _ _ Run4))as R5.
rewrite E5 in R5|-*.
apply(exit_seq root start _(strlit "i") (var "cap")YGp YkOT pos r3 y1 _ L);
[exact(f_equal(fun x=>snd(fst(fst(fst x))))St)|exact small
|intros st y;exact(Y0l "cap" YGp pos st y(f_equal(fun x=>snd(fst(fst x)))St))
|intros st H;exact H|exact Row3|exact R5|exact M4|apply YBT|apply YN6;[discriminate|exact Cap4]|exact Fit|].
intros s6 _ R6 M6.
pose proof(proj2(proj2 Counts)s6 R6 M6)as(atab&apos&Atab&Aslot&Afit).
rewrite E6 in R6|-*;apply(YSP root start);[exact R6|];intros av AV R7.
pose proof(YOJ _ _ _ _ _ Atab Aslot AV)as ->.
rewrite E7 in R7|-*.
apply Yc2D;intros z Z Run7;cbn[zero eval]in Z;injection Z as<-.
pose proof(reached_child _ _ _ _ _ _ R7(seq_right_run _ _ _ _ Run7))as R8.
rewrite E8 in R8|-*.
apply(exit_seq root start _(strlit "i") (var "acap")account_row YSU apos r4 y1 e L);
[exact(f_equal(fun x=>snd(fst x))St)|exact small
|intros st y;exact(Y0l "acap" account_row apos st y(f_equal snd St))
|intros st H;exact H|exact Row4|exact R8|exact M6|apply YBT|apply YN6;[discriminate|apply YBT]|exact Afit|].
intros s9 _ R9 M9 a b c;exact(End s9 a b c R9 M9).
Qed.
End Composition.
End Qdor.

Module Qdos.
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
Import Qa1 QU QT QbS QtP Qc9 Qat QQ QN Qc2 QcV Qmk Qyo QxH QbW Qmg Qk2 QBO Qdl Qnn Qc7 QaE.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import extra.
Import SourceSemantics.
Import QO9 QMG QNr QBr QOZ Qp1 QeX QpD Qgq QNY QfG QoW QpB QN9.
Import list.

Import Qei QtC Qe5 Qgq QJ QsO QDg QkJ QzQ Qt3 Qqb QbK Qob QOq Qyz QmV QQY Qi6 Qvl Qja QEM QRQ Qvx QvA QdY QY QnM QyJ QtR Qof Qod Qn0 Qom QGz Qc9.
Local Opaque root_lookup.

Import QsD QeS Qdo QaS Qcq QbN Qcs Qax Qft QfO QJ Qaa Qg1 Qat QbK Qav QaP Qiw Qa4 QbJ Qgh Qvx QAQ Qae Qaw Qh6 QvA QyJ.
Local Opaque root_lookup.
Import Qdo6.

Import Qdoq.
Section Price.
Context {F:Type}.
Variable C extra:N.
Definition split_cost(s:state 64 F)p a:=forall r t k,evaluate(p,s)=(r,t) ->r<>Some TimeOut ->source_work YI p s=Some k ->
k+left C r t<=a+YliL r extra+C*room s.
Lemma YliO s p a:pays C s p a ->split_cost s p a.
Proof. intros P r t k E H W;pose proof(P _ _ _ E H W);lia. Qed.
Lemma split_row root start p a:
(forall s:state 64 F,reached root start p s ->mapped s ->split_cost s p a) ->row_bound C root start p a extra.
Proof. intros P s R M r u E H r' t k E' H' W;rewrite E in E';injection E' as<- <-;exact(P _ R M _ _ _ E H W). Qed.
Lemma YliP(s:state 64 F)key sh e q n:(forall v,eval s e=Some v ->sh=shape_of v ->split_cost(set_var key v s)q n) ->split_cost s(Dec key sh e q) (YI(Dec key sh e q)+n).
Proof.
intros Q r t k E Nt W;rewrite Ybb in W;cbn[work_layer]in W.
rewrite evaluate_eqn in E;cbn[evaluate_body]in E.
destruct(eval s e)as[v|];[|injection W as<-;injection E as<- <-;unfold left;lia].
destruct(bool_decide _)eqn:Bs;[|injection W as<-;injection E as<- <-;unfold left;lia].
assert(Shp:sh=shape_of v)by(apply bool_decide_spec in Bs;congruence).
rewrite<-?Ybb in W.
change(set_locals(locals s|+ (key,v))s)with(set_var key v s)in*.
destruct(evaluate(q,set_var key v s))as[o z]eqn:B;injection E as<- <-.
destruct(YaN YI q(set_var key v s))as[j J];rewrite J in W;injection W as<-.
pose proof(Q v eq_refl Shp o z j B Nt J)as P;change(room(set_var key v s))with(room s)in P.
match goal with|-context[left C o ?u]=>assert(Lf:left C o u=left C o z)by(destruct o as[[]|];reflexivity);rewrite Lf end;lia.
Qed.
Lemma YliQ(s:state 64 F)p q a b:split_cost s p a ->(forall u,evaluate(p,s)=(None,u) ->split_cost u q b) ->split_cost s(Seq p q) (1+(a+b)).
Proof.
intros P Q r t k E Nt W;rewrite Ybb in W;cbn[work_layer]in W.
rewrite evaluate_eqn in E;cbn[evaluate_body]in E;rewrite fix_clock_evaluate in E.
destruct(evaluate(p,s))as[[z|]u]eqn:L;rewrite<-?Ybb in W;
destruct(YaN YI p s)as[j J];rewrite J in W.
- injection E as<- <-;pose proof(P _ _ _ L Nt J);injection W as<-;change(1+j+left C(Some z)u<=1+(a+b)+YliL(Some z)extra+C*room s);lia.
- destruct(YaN YI q u)as[h H];rewrite H in W.
pose proof(P _ _ _ L ltac:(discriminate)J)as X;pose proof(Q _ eq_refl _ _ _ E Nt H);cbn[left YliL]in X.
injection W as<-;change(1+(j+h)+left C r t<=1+(a+b)+YliL r extra+C*room s);lia.
Qed.
Lemma YliR(s:state 64 F)e p q a b:(forall w,eval s e=Some(ValWord w) ->w<>n2w 0 ->split_cost s p a) ->(eval s e=Some(ValWord(n2w 0)) ->split_cost s q b) ->
split_cost s(If e p q) (YI(If e p q)+N.max a b).
Proof.
intros P Q r t k E Nt W;rewrite Ybb in W;cbn[work_layer]in W.
rewrite evaluate_eqn in E;cbn[evaluate_body]in E.
destruct(eval s e)as[[[w]| |]|]eqn:G;try solve[injection W as<-;injection E as<- <-;unfold left;lia].
rewrite<-?Ybb in W.
destruct(bool_decide(w=n2w 0))eqn:Z;cbn[negb]in*.
- apply bool_decide_spec in Z;subst w;destruct(YaN YI q s)as[j J];rewrite J in W;injection W as<-.
pose proof(Q eq_refl _ _ _ E Nt J);lia.
- assert(w<>n2w 0)by(intro e0;apply(proj2(bool_decide_spec _))in e0;congruence).
destruct(YaN YI p s)as[j J];rewrite J in W;injection W as<-.
pose proof(P w eq_refl ltac:(assumption)_ _ _ E Nt J);lia.
Qed.
Lemma YliS key sh f args q(s:state 64 F)a b d:
(forall body ls rt,QJ.entry_call s f args body ls rt ->forall r t k,evaluate(body,set_locals ls(dec_clock s))=(r,t) ->r<>Some TimeOut ->
source_work YI body(set_locals ls(dec_clock s))=Some k ->
k<=a+match r with Some(panSem.Return _)=>0|_=>extra end) ->(C<>0 ->takes s f args d) ->
(forall(u z:state 64 F)v,u=set_var key v(set_locals(locals s)z) ->child_run(DecCall key sh f args q)s q u ->mapped z ->split_cost u q b) ->
mapped s ->split_cost s(DecCall key sh f args q) (YI(DecCall key sh f args q)+(a+(b-C*d))).
Proof.
intros Cost Grow Cont M r t k E good W.
rewrite Ybb in W;cbn[work_layer]in W;unfold Yih in W.
rewrite evaluate_eqn in E;cbn[evaluate_body]in E.
destruct(extra.OPT_MMAP _ _)as[vs|]eqn:Args;[|injection W as<-;injection E as<- <-;cbn[left YliL];lia].
destruct(lookup_code _ _ _)as[[body[ls rt]]|]eqn:L;[|injection W as<-;injection E as<- <-;cbn[left YliL];lia].
destruct(clock s=?0)eqn:Z;[injection W as<-;injection E as<- <-;contradiction|]. rewrite ?fix_clock_evaluate in E.
apply N.eqb_neq in Z.
assert(En:QJ.entry_call s f args body ls rt)by(exists vs;auto).
destruct(evaluate(body,set_locals ls(dec_clock s)))as[o z]eqn:B.
assert(Good:o<>Some TimeOut)by(intros ->;injection E as<- _;contradiction).
destruct(YaN YI body(set_locals ls(dec_clock s)))as[j J];rewrite J in W.
pose proof(Cost _ _ _ En _ _ _ B Good J)as Paid.
assert(Mz:mapped z)by exact(YQ _ _ _ _ B M).
destruct o as[res|];[destruct res|];cbn beta iota in W;try solve[injection W as<-;injection E as<- <-;cbn[left YliL];lia].
assert(Up:C*(room z+d)<=C*room s).
{ destruct(N.eq_dec C 0)as[->|nz];[lia|apply N.mul_le_mono_l;exact(Grow nz _ _ _ _ _ En B)]. }
destruct(andb _ _)eqn:Sh;[|injection W as<-;injection E as<- <-;cbn[left YliL];lia].
apply Bool.andb_true_iff in Sh as[S1 S2];apply bool_decide_spec in S1;apply bool_decide_spec in S2.
lazymatch type of W with context[source_work _ q ?entry] =>
destruct(YaN YI q entry)as[h H];rewrite H in W;
destruct(evaluate(q,entry))as[o2 y]eqn:Q;
pose proof(Cont entry z _ eq_refl ltac:(eapply continuation_run;eassumption)Mz o2 y h Q)as P;change(room entry)with(room z)in P end.
injection E as<- <-;specialize(P good H).
match goal with|-context[left C ?o ?u]=>assert(Lf:left C o u=left C o y)by(destruct o as[[]|];reflexivity);rewrite Lf end.
injection W as<-;nia.
Qed.
Lemma YliT dst f args(s:state 64 F)a:
(forall body ls rt,QJ.entry_call s f args body ls rt ->forall r t k,evaluate(body,set_locals ls(dec_clock s))=(r,t) ->r<>Some TimeOut ->
source_work YI body(set_locals ls(dec_clock s))=Some k ->
k<=a+match r with Some(panSem.Return _)=>0|_=>extra end) ->C=0 ->split_cost s(panLang.Call(Some(dst,None))f args) (YI(panLang.Call(Some(dst,None))f args)+a).
Proof.
intros Cost Cz r t k E good W.
rewrite Ybb in W;cbn[work_layer]in W;unfold Yih in W.
rewrite evaluate_eqn in E;cbn[evaluate_body]in E.
destruct(extra.OPT_MMAP _ _)as[vs|]eqn:Args;[|injection W as<-;injection E as<- <-;cbn[left YliL];try lia;try nia].
destruct(lookup_code _ _ _)as[[body[ls rt]]|]eqn:L;[|injection W as<-;injection E as<- <-;cbn[left YliL];try lia;try nia].
destruct(clock s=?0)eqn:Z;[injection W as<-;injection E as<- <-;contradiction|]. rewrite ?fix_clock_evaluate in E.
apply N.eqb_neq in Z.
assert(En:QJ.entry_call s f args body ls rt)by(exists vs;auto).
destruct(evaluate(body,set_locals ls(dec_clock s)))as[o z]eqn:B.
assert(Good:o<>Some TimeOut)by(intros ->;injection E as<- _;contradiction).
destruct(YaN YI body(set_locals ls(dec_clock s)))as[j J];rewrite J in W.
pose proof(Cost _ _ _ En _ _ _ B Good J)as Paid.
destruct o as[res|];[destruct res|];cbn beta iota in W;injection W as<-;
try(injection E as<- <-);unfold left;rewrite Cz;cbn[YliL];try lia.
all:destruct r as[[]|];cbn[YliL];lia.
Qed.
End Price.
End Qdos.

Module Qdot.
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
Import Qa1 QU QT QbS QtP Qc9 Qat QQ QN Qc2 QcV Qmk Qyo QxH QbW Qmg Qk2 QBO Qdl Qnn Qc7 QaE.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import extra.
Import SourceSemantics.
Import QO9 QMG QNr QBr QOZ Qp1 QeX QpD Qgq QNY QfG QoW QpB QN9.
Import list.

Import Qei QtC Qe5 Qgq QJ QsO QDg QkJ QzQ Qt3 Qqb QbK Qob QOq Qyz QmV QQY Qi6 Qvl Qja QEM QRQ Qvx QvA QdY QY QnM QyJ QtR Qof Qod Qn0 Qom QGz Qc9.
Local Opaque root_lookup.

Import QsD QeS Qdo QaS Qcq QbN Qcs Qax Qft QfO QJ Qaa Qg1 Qat QbK Qav QaP Qiw Qa4 QbJ Qgh Qvx QAQ Qae Qaw Qh6 QvA QyJ.
Local Opaque root_lookup.
Import Qdo6.

Import Qdoq Qdos.

Section Quote.
Variable base:prog 64 ->option N.
Variable price:mlstring ->option N.
Variable target:mlstring.
Variable C:N.
Fixpoint contains_target(p:prog 64):bool:=
match p with
|Dec _ _ _ q=>contains_target q
|DecCall _ _ f _ q=>orb(bool_decide(f=target))(contains_target q)
|Seq a b|If _ a b=>orb(contains_target a)(contains_target b)
|panLang.Call _ f _=>bool_decide(f=target)
|_=>false end.
Fixpoint split_quote(p:prog 64):option N:=
if contains_target p then match p with
|Dec _ _ _ b=>YjB(YI p)(split_quote b)
|DecCall _ _ f _ b=>if(C=?0)||grows f then YjB(YI p)(Yp7(price f)(split_quote b))else None
|Seq a b=>YjB 1(Yp7(split_quote a)(split_quote b))
|If _ a b=>YjB(YI p)(YAz N.max(split_quote a)(split_quote b))
|panLang.Call(Some(_,None))f _=>if C=?0 then YjB(YI p)(price f)else None
|_=>None end else base p.

Context {F:Type}.
Variable root:prog 64.
Variable start:state 64 F.
Variable extra:N.
Variable listed:prog 64 ->list(prog 64*N).
Variable valid:prog 64 ->N ->Prop.
Fixpoint obligations(p:prog 64):list(prog 64*N):=
if contains_target p then match p with
|Dec _ _ _ q|DecCall _ _ _ _ q=>obligations q
|Seq a b|If _ a b=>List.app(obligations a) (obligations b)
|_=>[]end else listed p.
Definition checked p:=forall q m,List.In(q,m) (obligations p) ->valid q m.
Hypothesis Plain:forall p a,(forall q m,List.In(q,m)(listed p) ->valid q m) ->base p=Some a ->paid C root start p a.
Hypothesis Calls:forall p s f args body ls rt a,reached root start p s ->mapped s ->
price f=Some a ->child_run p s body(set_locals ls(dec_clock s)) ->
QJ.entry_call s f args body ls rt ->forall r t k,evaluate(body,set_locals ls(dec_clock s))=(r,t) ->r<>Some TimeOut ->
source_work YI body(set_locals ls(dec_clock s))=Some k ->
k<=a+match r with Some(panSem.Return _)=>0|_=>extra end.

Lemma split_sound p n:checked p ->split_quote p=Some n ->forall s,reached root start p s ->mapped s ->split_cost C extra s p n.
Proof.
revert p n;fix rec 1;intros p n Guard Q s R M;unfold checked in Guard.
destruct p;cbn[split_quote obligations]in Q,Guard;
destruct(contains_target _)eqn:T in Q,Guard;try exact(YliO C extra _ _ _(Plain _ _ Guard Q s R M));try discriminate Q.
- destruct(split_quote p)as[k|]eqn:B;[|discriminate Q];injection Q as<-.
apply YliP;intros v V Sh;refine(rec p k Guard B _ _ _).
+exact(reached_child _ _ _ _ _ _ R(dec_run _ _ _ _ _ _ V Sh)).
+exact M.
- destruct(split_quote p1)as[k1|]eqn:B1;[|discriminate Q];destruct(split_quote p2)as[k2|]eqn:B2;[|discriminate Q];injection Q as<-.
apply YliQ.
+exact(rec p1 k1(fun q m In=>Guard q m(List.in_or_app _ _ _(or_introl In)))B1 s(reached_child _ _ _ _ _ _ R(seq_left_run _ _ _))M).
+intros u Run;exact(rec p2 k2(fun q m In=>Guard q m(List.in_or_app _ _ _(or_intror In)))B2 u(reached_child _ _ _ _ _ _ R(seq_right_run _ _ _ _ Run))(YQ _ _ _ _ Run M)).
- destruct(split_quote p1)as[k1|]eqn:B1;[|discriminate Q];destruct(split_quote p2)as[k2|]eqn:B2;[|discriminate Q];injection Q as<-.
apply YliR.
+intros w W Nz;refine(rec p1 k1(fun q m In=>Guard q m(List.in_or_app _ _ _(or_introl In)))B1 s _ M).
pose proof(branch_run e p1 p2 s w W)as Step;destruct(bool_decide(w=n2w 0))eqn:Z in Step;[exfalso;apply Nz,(proj1(bool_decide_spec _)Z)|];cbn[negb]in Step;exact(reached_child _ _ _ _ _ _ R Step).
+intros W;refine(rec p2 k2(fun q m In=>Guard q m(List.in_or_app _ _ _(or_intror In)))B2 s _ M).
pose proof(branch_run e p1 p2 s _ W)as Step;destruct(bool_decide(_=n2w 0))eqn:Z in Step;[|exfalso;pose proof(proj2(bool_decide_spec _)(eq_refl(n2w 0:word 64)))as Z';congruence];cbn[negb]in Step;exact(reached_child _ _ _ _ _ _ R Step).

- destruct o as[[dst[h|]]|];try discriminate Q.
destruct(N.eqb_spec C 0)as[Z|];[|discriminate Q].
destruct(price _)as[u|]eqn:Pr;[|discriminate Q];injection Q as<-.
apply YliT;[|exact Z];intros body ls rt En.
exact(Calls _ _ _ _ _ _ _ _ R M Pr(called_run _ _ _ _ _ _ _ En)En).
- destruct(orb _ _)eqn:Gr;[|discriminate Q];destruct(price _)as[u|]eqn:Pr;[|discriminate Q].
destruct(split_quote p)as[b|]eqn:B;[|discriminate Q];injection Q as<-.
replace(u+b)with(u+(b-C*0))by lia.
eapply YliS;[|intros Nz;apply orb_true_iff in Gr as[Gr|Gr];[apply N.eqb_eq in Gr;contradiction|exact(grows_takes s _ _ M Gr)]| |exact M].
+intros body ls rt En;exact(Calls _ _ _ _ _ _ _ _ R M Pr(bound_run _ _ _ _ _ _ _ _ _ En)En).
+intros u' z v Eq Step Mz;refine(rec p b Guard B u'(reached_child _ _ _ _ _ _ R Step)_);rewrite Eq;exact Mz.
Qed.
End Quote.
End Qdot.

Module Qdou.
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
Import Qa1 QU QT QbS QtP Qc9 Qat QQ QN Qc2 QcV Qmk Qyo QxH QbW Qmg Qk2 QBO Qdl Qnn Qc7 QaE.
Import extra.
Import SourceSemantics.
Import QO9 QMG QNr QBr QOZ Qp1 QeX QpD Qgq QNY QfG QoW QpB QN9.
Import list.
Import Qei QtC Qe5 Qgq QsO QDg QkJ QzQ Qt3 Qqb Qob QOq Qyz QmV QQY Qi6 Qvl Qja QEM QRQ QdY QY QnM QtR Qof Qod Qn0 Qom QGz Qc9 QsD QeS Qdo QaS Qcq QbN Qcs Qax Qft QfO QJ Qaa Qg1 Qat QbK Qav QaP Qiw Qa4 QbJ Qgh Qvx QAQ Qae Qaw Qh6 QvA QyJ Qdo6 QdoB Qfp Qdo4 Qdo3 QL5 QWD QdoE.











Open Scope N_scope.
Local Opaque evaluate Yi.



















Local Opaque root_lookup.
Local Abbreviation replay:=(Yh guestFn_compute_state_root).
Import QdoF QdoJ QdoK Qdoq Qdor Qdos Qdot.
Lemma top_sites h:obligations(strlit "ws_storage_root_of") (marked_regions(at_mpt h))YuO=[(funding_site,h)].
Proof. vm_compute;reflexivity. Qed.
Definition storage_quote c callee za h price:=
split_quote(heap_quote c callee(at_mpt h) (paying za))price(strlit "ws_storage_root_of")c YuO.
Definition touched_quote callee price:=
split_quote(region_quote no_marks no_loops callee)price(strlit "ws_get_account_optional")0 YGp.
Definition account_quote callee price:=
split_quote(region_quote no_marks no_loops callee)price(strlit "cache_get_root")0 account_row.
Definition split_calc price extra available L c za callee w:=
bind(heap_quote c callee no_marks(paying za)copy_slot) (fun d=>bind(heap_quote c callee(mslot(slot_fee c d)) (paying za)slot_row) (fun r=>bind(heap_quote c callee no_marks(paying za)YkOX) (fun t=>
bind(heap_quote c callee(mark_at "pass" (pass_cost r L t)) (paying za)funding_tail) (fun b=>
bind(storage_quote c callee za(fee b)price) (fun r1=>
bind(touched_quote callee price) (fun r3=>bind(account_quote callee price) (fun r4=>bind(region_quote no_marks no_loops callee YSU) (fun e=>
region_quote(mark_at "cap" (exit_cost extra extra available r1 r3 r4 w e L c))no_loops callee replay)))))))).
Section Composition.
Context {F:Type}.
Variable root:prog 64.
Variable start:state 64 F.
Variables L C w za available:N.
Variable callee:mlstring ->option N.
Hypothesis small:L<2^63.
Hypothesis Counts:Y53 root start L.
Hypothesis Env:YiY root start callee.
Hypothesis Alloc:callee(strlit "alloc")=Some 84.
Hypothesis Min:callee(strlit "u256_to_be_min")=Some 10000.
Hypothesis Rootp:paid C root start(Yh guestFn_mpt_root)za.
Let Paying:=root_body_pays root start C za Rootp.
Hypothesis Fund:forall s,reached root start mpt_in s ->mapped s ->pays C s mpt_in from_base.
Hypothesis Space:forall s,reached root start YI7 s ->room s<=available.
Variable price:mlstring ->option N.
Variable extra:N.
Hypothesis Calls:forall p s f args body ls rt a,reached root start p s ->mapped s ->
price f=Some a ->child_run p s body(set_locals ls(dec_clock s)) ->
QJ.entry_call s f args body ls rt ->forall r t k,evaluate(body,set_locals ls(dec_clock s))=(r,t) ->r<>Some TimeOut ->
source_work YI body(set_locals ls(dec_clock s))=Some k ->
k<=a+match r with Some(panSem.Return _)=>0|_=>extra end.
Lemma split_root_paid n:split_calc price extra available L C za callee from_base=Some n ->Yb2 root start replay n.
Proof.
intros Q;unfold split_calc in Q.
pose proof(fun p m=>YQZ root start no_marks callee p m Env(unmarked _ p))as Plain.
assert(None1:forall p q m,List.In(q,m)(marked_regions no_marks p) ->False).
{ fix rec 1;intros p q m In;destruct p;cbn[marked_regions no_marks]in In;try exact In;try exact(rec _ _ _ In);
try(apply in_app_or in In as[In|In];exact(rec _ _ _ In)).
destruct o as[[dst[[tag[key h]]|]]|];try exact In;exact(rec _ _ _ In). }
apply bind_some in Q as(d&Qd&Q);apply bind_some in Q as(r&Q0&Q);apply bind_some in Q as(t&Qt&Q);apply bind_some in Q as(b&Qb&Q);apply bind_some in Q as(r1&Q1&Q).
apply bind_some in Q as(r3&Q3&Q);apply bind_some in Q as(r4&Q4&Q);apply bind_some in Q as(e&Qe&Q).
assert(Copy:paid C root start copy_slot d)by exact(quote_marks C root start callee Env no_marks(paying za)Paying _ _(fun q m In=>False_ind _(None1 _ _ _ In))Qd).
assert(Slot:paid C root start slot_row r).
{ refine(quote_marks C root start callee Env _(paying za)Paying _ _ _ Q0);intros q m In.
rewrite slot_marks in In;destruct In as[[= <- <-]|[]];exact(slot_paid root start C callee Env Alloc Min d Copy). }
assert(Pass:paid C root start YXP(pass_cost r L t)).
{ refine(heap_pass root start L C small Counts r t _ _);[exact Slot|exact(quote_marks C root start callee Env no_marks(paying za)Paying _ _(fun q m In=>False_ind _(None1 _ _ _ In))Qt)]. }
assert(Tail:paid C root start funding_tail b).
{ refine(quote_marks C root start callee Env _(paying za)Paying _ _ _ Qb);intros q m In.
rewrite(proj2(funding_marks(pass_cost r L t)))in In;destruct In as[[= <- <-]|[]];exact Pass. }
assert(Row1:row_bound C root start YuO r1 extra).
{ apply split_row;refine(split_sound _ price _ C root start extra(marked_regions(at_mpt(fee b))) (paid C root start)_ Calls _ _ _ Q1).
- intros p a Mk H;exact(quote_marks C root start callee Env _(paying za)Paying _ _ Mk H).
- unfold checked;rewrite top_sites;intros q m In;destruct In as[[= <- <-]|[]];exact(funded_site root start C Fund b Tail). }
assert(Row3:row_bound 0 root start YGp r3 extra).
{ apply split_row;refine(split_sound _ price _ 0 root start extra(fun _=>[]) (fun _ _=>True)_ Calls _ _(fun _ _ _=>I)Q3).
intros p a _ H s R M o fin k E Nt W;pose proof(Plain _ _ H s o fin k R M E Nt W).
destruct o as[[]|];cbn[left];lia. }
assert(Row4:row_bound 0 root start account_row r4 extra).
{ apply split_row;refine(split_sound _ price _ 0 root start extra(fun _=>[]) (fun _ _=>True)_ Calls _ _(fun _ _ _=>I)Q4).
intros p a _ H s R M o fin k E Nt W;pose proof(Plain _ _ H s o fin k R M E Nt W).
destruct o as[[]|];cbn[left];lia. }
pose proof(exit_paid root start L C from_base available small Counts Fund Space extra extra r1 r3 r4 e Row1 Row3 Row4(Plain _ _ Qe))as Cap.
refine(YQZ root start _ _ replay n Env _ Q);apply YUJ;intros q m In.
rewrite(proj2(heap_root_marks 0(exit_cost extra extra available r1 r3 r4 from_base e L C)))in In;destruct In as[[= <- <-]|[]].
intros s x y k R M;exact(Cap s x y k R M).
Qed.
End Composition.
End Qdou.

Module Qdov.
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
Import Qa1 QU QT QbS QtP Qc9 Qat QQ QN Qc2 QcV Qmk Qyo QxH QbW Qmg Qk2 QBO Qdl Qnn Qc7 QaE.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import extra.
Import SourceSemantics.
Import QO9 QMG QNr QBr QOZ Qp1 QeX QpD Qgq QNY QfG QoW QpB QN9.
Import list.

Import Qei QtC Qe5 Qgq QJ QsO QDg QkJ QzQ Qt3 Qqb QbK Qob QOq Qyz QmV QQY Qi6 Qvl Qja QEM QRQ Qvx QvA QdY QY QnM QyJ QtR Qof Qod Qn0 Qom QGz Qc9.
Local Opaque root_lookup.

Import QsD QeS Qdo QaS Qcq QbN Qcs Qax Qft QfO QJ Qaa Qg1 Qat QbK Qav QaP Qiw Qa4 QbJ Qgh Qvx QAQ Qae Qaw Qh6 QvA QyJ.
Local Opaque root_lookup.
Import Qdo6.

Definition YliU(r:option(panSem.result 64))extra:=
match r with Some(panSem.Return _)=>0%N|_=>extra end.
Section Step.
Context {F:Type}.
Variable root:prog 64.
Variable start:state 64 F.
Variable extra:N.
Definition YliV(price:mlstring->option N):=
forall f ps p sh a,FLOOKUP Yi f=Some(ps,(p,sh)) ->price f=Some a ->
forall s r t k,reached root start p s ->mapped s ->evaluate(p,s)=(r,t) ->r<>Some TimeOut ->
source_work YI p s=Some k ->k<=a+YliU r extra.
Lemma YliW price:YiY root start price ->YliV price.
Proof.
intros P f ps p sh a D A s r t k R M E Nt W.
exact(N.le_trans _ _ _(P _ _ _ _ _ D A _ _ _ _ R M E Nt W)(N.le_add_r _ _)).
Qed.
Definition fast_price(name:mlstring)(n:N)(price:mlstring->option N)(f:mlstring):=
if bool_decide(f=name)then Some n else price f.


Lemma YliX price:YliV price ->forall p s f args body ls rt a,reached root start p s ->mapped s ->
price f=Some a ->child_run p s body(set_locals ls(dec_clock s)) ->
QJ.entry_call s f args body ls rt ->forall r t k,evaluate(body,set_locals ls(dec_clock s))=(r,t) ->r<>Some TimeOut ->
source_work YI body(set_locals ls(dec_clock s))=Some k ->
k<=a+match r with Some(panSem.Return _)=>0|_=>extra end.
Proof.
intros Env p s f args body ls rt a R M Cu Step(vs&_&L&_).
rewrite(proj1 M)in L;unfold lookup_code in L.
destruct(FLOOKUP Yi f)as[[ps[q sh]]|]eqn:D;[|discriminate L];destruct(andb _ _)in L;[injection L as -> <- <-|discriminate L].
intros r t k;exact(Env f ps body sh a D Cu _ r t k(reached_child _ _ _ _ _ _ R Step)M).
Qed.
End Step.
End Qdov.

Module Qdow.
Import Base Classical.
Import words.
Import finite_map.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import QaE Qc7 Qat Qc2 QT QN QQ QbW Qnn.
Open Scope N_scope.


Import QbS QJ.
 
Definition ends(r:option(panSem.result 64)):bool:=match r with None|Some(panSem.Return _)|Some panSem.Break|Some panSem.Continue=>true|_=>false end.
Definition pair_price:=(option N*N)%type.
Definition within(v:pair_price)(r:option(panSem.result 64))k:Prop:=if ends r then match fst v with Some n=>k<=n|None=>False end else k<=snd v.
Definition pair_at {F}(s:state 64 F)p v:=forall r t k,evaluate(p,s)=(r,t) ->r<>Some TimeOut ->source_work YI p s=Some k ->within v r k.
 
Definition YliY {F}(valid:prog 64 ->state 64 F ->Prop)p v:=forall s:state 64 F,valid p s ->mapped s ->pair_at s p v.
Definition YliZ {F}(valid:prog 64 ->state 64 F ->Prop):=forall p s q u,mapped s ->valid p s ->child_run p s q u ->valid q u.
Definition pay n(v:pair_price):pair_price:=(option_map(N.add n)(fst v),n+snd v).
Definition follow(v w:pair_price):pair_price:=match fst v with
|Some n=>(option_map(N.add n)(fst w),N.max(snd v)(n+snd w))|None=>(None,snd v)end.
 
Fixpoint no_exit(p:prog 64):bool:=match p with
|Seq a b|If _ a b=>no_exit a&&no_exit b
|Dec _ _ _ b|DecCall _ _ _ _ b|panLang.Call(Some(_,Some(_,(_,b))))_ _=>no_exit b
|panLang.Return _|panLang.Break|panLang.Continue|While _ _|panLang.Call None _ _=>false|_=>true end.
Definition after(quiet:bool)(v w:pair_price):pair_price:=let o:=follow v w in
(match fst o with Some n=>Some n|None=>if quiet then None else fst v end,snd o).
Definition choose(v w:pair_price):pair_price:=(match fst v,fst w with Some a,Some b=>Some(N.max a b)|Some a,None=>Some a|None,o=>o end,N.max(snd v)(snd w)).
 
Definition settle(v:pair_price):pair_price:=(fst v,N.max(snd v)(match fst v with Some n=>n|None=>0 end)).
Definition caught(v w:pair_price):pair_price:=choose(settle v)(option_map(N.add(snd v))(fst w),snd v+snd w).
Definition Ylia {A B D}(f:A ->B ->D)(a:option A)(b:option B):option D:=match a,b with Some x,Some y=>Some(f x y)|_,_=>None end.
Section Quote.
Variable marks:prog 64 ->option pair_price.
Variable callee:mlstring ->option pair_price.
Fixpoint pair_quote(p:prog 64):option pair_price:=match marks p with Some v=>Some v|None=>
option_map(pay(YI p))(match p with
|Dec _ _ _ b=>pair_quote b
|Seq a b=>Ylia(after(no_exit a))(pair_quote a)(pair_quote b)
|If _ a b=>Ylia choose(pair_quote a)(pair_quote b)
|DecCall _ _ f _ b=>Ylia(fun v w=>follow(settle v)w)(callee f)(pair_quote b)
|panLang.Call(Some(_,Some(_,(_,b))))f _=>Ylia caught(callee f)(pair_quote b)
|panLang.Call _ f _=>option_map settle(callee f)
|While _ _=>None
|Raise _ _=>Some(None,0)
|_=>Some(Some 0,0)end)end.
Fixpoint pair_checks {F}(valid:prog 64 ->state 64 F ->Prop)(p:prog 64):Prop:=match marks p with Some v=>YliY valid p v|None=>match p with
|Seq a b|If _ a b=>pair_checks valid a/\pair_checks valid b
|Dec _ _ _ b|DecCall _ _ _ _ b|panLang.Call(Some(_,Some(_,(_,b))))_ _=>pair_checks valid b
|_=>True end end.
End Quote.
Definition pair_env {F}(valid:prog 64 ->state 64 F ->Prop)(callee:mlstring ->option pair_price):=forall name args p sh v,
FLOOKUP Yi name=Some(args,(p,sh)) ->callee name=Some v ->YliY valid p v.
Lemma Ylib n v r k:within v r k ->within(pay n v)r(n+k).
Proof. unfold within,pay;destruct(ends r),(fst v);cbn;lia. Qed.
Lemma Ylic v w r k:ends r=false ->within v r k ->within(follow v w)r k.
Proof. unfold within,follow;intros ->;destruct(fst v);cbn;lia. Qed.
Lemma Ylid v w r0 r j h:ends r0=true ->within v r0 j ->within w r h ->within(follow v w)r(j+h).
Proof. unfold within,follow;intros ->;destruct(fst v);[|intros[]];destruct(ends r),(fst w);cbn;lia. Qed.


Lemma Ylie q v w r k:within(follow v w)r k ->within(after q v w)r k.
Proof. unfold within,after;destruct(ends r),(fst(follow v w));cbn;tauto. Qed.
Lemma Ylif v w r k:ends r=true ->within v r k ->within(after false v w)r k.
Proof. unfold within,after,follow;intros ->;destruct(fst v),(fst w);cbn;try lia;tauto. Qed.
Lemma Ylig v w r k:within v r k ->within(choose v w)r k.
Proof. unfold within,choose;destruct(ends r),(fst v),(fst w);cbn;lia. Qed.
Lemma Ylih v w r k:within w r k ->within(choose v w)r k.
Proof. unfold within,choose;destruct(ends r),(fst v),(fst w);cbn;lia. Qed.
Lemma Ylii v r k:within v r k ->within(settle v)r k.
Proof. unfold within,settle;destruct(ends r),(fst v);cbn;lia. Qed.
Lemma Ylij v r0 r k:within v r0 k ->ends r=false ->within(settle v)r k.
Proof. unfold within,settle;intros H ->;revert H;destruct(ends r0),(fst v);cbn;lia. Qed.
Lemma Ylik v r0 r k:within v r0 k ->ends r0=true ->ends r=true ->within(settle v)r k.
Proof. unfold within,settle;intros H E1 E2;rewrite E1 in H;rewrite E2;exact H. Qed.
Lemma Ylil v w r k:within(settle v)r k ->within(caught v w)r k.
Proof. exact(Ylig _ _ r k). Qed.
Lemma Ylim v w r0 r j h:ends r0=false ->within v r0 j ->within w r h ->within(caught v w)r(j+h).
Proof.
intros E V W;unfold caught;apply Ylih;unfold within in*;rewrite E in V;destruct(ends r);cbn[fst snd];[destruct(fst w);cbn;[lia|contradiction]|lia].
Qed.
Lemma Ylin n v r:ends r=false ->within(pay n v)r(n+0).
Proof. unfold within,pay;intros ->;cbn;lia. Qed.


Lemma pay_eq n v r h k:within v r h ->Some(n+h)=Some k ->within(pay n v)r k.
Proof. intros V[= <-];exact(Ylib n v r h V). Qed.
Lemma Ylio n v r h k:within v r h ->Some(n+(h+0))=Some k ->within(pay n v)r k.
Proof. rewrite N.add_0_r;exact(pay_eq n v r h k). Qed.
Lemma Ylip n v r k:ends r=false ->Some(n+0)=Some k ->within(pay n v)r k.
Proof. intros B[= <-];exact(Ylin n v r B). Qed.
Ltac fail_case W E:=injection E as<- _;refine(Ylip _ _ _ _ _ W);reflexivity.
Ltac paid_by W:=first[refine(pay_eq _ _ _ _ _ _ W)|refine(Ylio _ _ _ _ _ _ W)].
Local Opaque Yi evaluate source_work.
Lemma Yliq {F} p:no_exit p=true ->forall(s t:state 64 F)r,evaluate(p,s)=(Some r,t) ->ends(Some r)=false.
Proof.
revert p;fix IH 1;intros p N s t r E;destruct p as[ |y sh e p|vk y e|op y es|d e|d e|d e|p1 p2|e p1 p2|e p| | |kind f args|y sh f args p|f e1 e2 e3 e4|y e|e|op vk y e|op d e| |n1 n2];cbn[no_exit]in N;try discriminate N;
rewrite evaluate_eqn in E;cbn[evaluate_body]in E;rewrite ?fix_clock_evaluate in E.
all:repeat match goal with H:(_&&_)%bool=true|-_=>apply Bool.andb_true_iff in H as[? ?]end.
all:try solve[repeat match type of E with context[match ?x with _=>_ end]=>destruct x eqn:? end;try discriminate E;injection E as<- _;reflexivity].
- destruct(eval s e)as[v|];[destruct(bool_decide _)|];try solve[injection E as<- _;reflexivity].
destruct(evaluate(p,_))as[z u]eqn:B;injection E as ->_;exact(IH _ N _ _ _ B).
- destruct(evaluate(p1,s))as[[z|]u]eqn:L;[injection E as<- _;exact(IH _ H _ _ _ L)|exact(IH _ H0 _ _ _ E)].
- destruct(eval s e)as[[[v]| |]|];try solve[injection E as<- _;reflexivity].
destruct(negb _);[exact(IH _ H _ _ _ E)|exact(IH _ H0 _ _ _ E)].
- destruct kind as[[dst[[tag[key b]]|]]|];try discriminate N.
all:destruct(OPT_MMAP _ _)as[vs|];[|injection E as<- _;reflexivity];
destruct(lookup_code _ _ _)as[[body[ls sh]]|];[|injection E as<- _;reflexivity];
destruct(clock s=?0);[injection E as<- _;reflexivity|];rewrite ?fix_clock_evaluate in E;
destruct(evaluate(body,_))as[[z|]u]eqn:B;[destruct z|];try solve[injection E as<- _;reflexivity].
all:repeat match type of E with context[match ?x with _=>_ end]=>lazymatch x with evaluate _=>fail|_=>destruct x eqn:? end end;try discriminate E;try solve[injection E as<- _;reflexivity].
all:try exact(IH _ N _ _ _ E).
- destruct(OPT_MMAP _ _)as[vs|];[|injection E as<- _;reflexivity].
destruct(lookup_code _ _ _)as[[body[ls sh1]]|];[|injection E as<- _;reflexivity].
destruct(clock s=?0);[injection E as<- _;reflexivity|];rewrite ?fix_clock_evaluate in E.
destruct(evaluate(body,_))as[[z|]u]eqn:B;[destruct z|];try solve[injection E as<- _;reflexivity].
destruct(andb _ _);[|injection E as<- _;reflexivity].
destruct(evaluate(p,_))as[z u1]eqn:B1;injection E as ->_;exact(IH _ N _ _ _ B1).
- unfold sh_mem_load,sh_mem_store in E;repeat match type of E with context[match ?x with _=>_ end]=>destruct x eqn:? end;try discriminate E;injection E as<- _;reflexivity.
- unfold sh_mem_load,sh_mem_store in E;repeat match type of E with context[match ?x with _=>_ end]=>destruct x eqn:? end;try discriminate E;injection E as<- _;reflexivity.
Qed.
Ltac call_done E W X:=injection E as<- _;paid_by W;rewrite ?N.add_0_r;first[apply Ylil|idtac];
first[apply Ylii;exact X|refine(Ylij _ _ _ _ X _);reflexivity|refine(Ylik _ _ _ _ X _ _);reflexivity].
Theorem Ylir {F}(valid:prog 64 ->state 64 F ->Prop)marks callee:YliZ valid ->pair_env valid callee ->
forall p v,pair_checks marks valid p ->pair_quote marks callee p=Some v ->YliY valid p v.
Proof.
intros down prices;fix IH 1;intros p v checked Q s V M r t k E good W.
destruct(marks p)as[m0|]eqn:Mk.
{ assert(m0=v)by(destruct p;cbn[pair_quote]in Q;rewrite Mk in Q;congruence);subst m0.
assert(B:YliY valid p v)by(destruct p;cbn[pair_checks]in checked;rewrite Mk in checked;exact checked).
exact(B s V M r t k E good W). }
assert(step:forall q u,child_run p s q u ->valid q u)by(intros q u;exact(down p s q u M V)).
pose proof W as full;rewrite Ybb in W.
destruct p as[ |y sh e p|vk y e|op y es|d e|d e|d e|p1 p2|e p1 p2|e p| | |kind f args|y sh f args p|f e1 e2 e3 e4|y e|e|op vk y e|op d e| |n1 n2];cbn[pair_quote]in Q;rewrite Mk in Q;cbn[pair_checks]in checked;rewrite Mk in checked;cbn[work_layer]in W;
rewrite evaluate_eqn in E;cbn[evaluate_body]in E;rewrite ?fix_clock_evaluate in E.
all:try solve[injection Q as<-;cbn in W;injection W as<-;unfold within,pay;cbn;destruct(ends r);lia].
- destruct(pair_quote marks callee p)as[a|]eqn:A;[|discriminate Q];injection Q as<-.
destruct(eval s e)as[v|]eqn:Val;[destruct(bool_decide _)eqn:Sh|];try solve[fail_case W E].
rewrite<-?Ybb in W.
match type of W with context[source_work _ _ ?entry]=>
destruct(YaN YI p entry)as[j J];rewrite J in W;
destruct(evaluate(p,entry))as[z u]eqn:B;injection E as<- _;
pose proof(IH _ _ checked A entry(step _ _(dec_run _ _ _ _ _ _ Val(proj1(bool_decide_spec _)Sh)))M _ _ j B good J)as X end.
exact(pay_eq _ _ _ _ _ X W).
- destruct checked as[left right];destruct(pair_quote marks callee p1)as[a|]eqn:A,(pair_quote marks callee p2)as[b|]eqn:B;try discriminate Q.
injection Q as<-;destruct(evaluate(p1,s))as[[z|]u]eqn:L;rewrite<-?Ybb in W;
destruct(YaN YI p1 s)as[j J];rewrite J in W.
+injection E as<- <-;pose proof(IH _ _ left A s(step _ _(seq_left_run _ _ _))M _ _ _ L good J)as X;paid_by W.
destruct(ends(Some z))eqn:N;[|exact(Ylie _ _ _ _ _(Ylic _ _ _ _ N X))].
destruct(no_exit p1)eqn:Ne;[pose proof(Yliq _ Ne _ _ _ L);congruence|exact(Ylif _ _ _ _ N X)].
+destruct(YaN YI p2 u)as[h H];rewrite H in W.
pose proof(IH _ _ left A s(step _ _(seq_left_run _ _ _))M _ _ _ L ltac:(discriminate)J)as X.
pose proof(IH _ _ right B u(step _ _(seq_right_run _ _ _ _ L))(YQ _ _ _ _ L M)_ _ _ E good H)as Y.
paid_by W;exact(Ylie _ _ _ _ _(Ylid _ _ None _ _ _ eq_refl X Y)).
- destruct checked as[left right];destruct(pair_quote marks callee p1)as[a|]eqn:A,(pair_quote marks callee p2)as[b|]eqn:B;try discriminate Q.
injection Q as<-;destruct(eval s e)as[[[w]|fs|nm fs]|]eqn:Val;try solve[fail_case W E].
pose proof(step _ _(branch_run _ p1 p2 s w Val))as Branch.
destruct(negb _);rewrite<-?Ybb in W;
match type of E with evaluate(?q,_)=_=>destruct(YaN YI q s)as[j J];rewrite J in W end;paid_by W;
[exact(Ylig _ _ _ _(IH _ _ left A s Branch M _ _ _ E good J))|exact(Ylih _ _ _ _(IH _ _ right B s Branch M _ _ _ E good J))].
- discriminate Q.
- unfold Yih in W;destruct(callee f)as[a|]eqn:A;destruct kind as[[dst[[tag[var h]]|]]|];try discriminate Q.
all:try(destruct(pair_quote marks callee h)as[b|]eqn:B;[|discriminate Q]);injection Q as<-.
all:destruct(OPT_MMAP _ _)as[vs|]eqn:Args;[|fail_case W E];
unfold lookup_code in W,E;rewrite(proj1 M)in W,E;
destruct(FLOOKUP Yi f)as[[ps[body ret]]|]eqn:L;[|fail_case W E];
destruct(andb _ _)eqn:OK;[|fail_case W E];
destruct(clock s=?0)eqn:Clock;[injection E as<- _;contradiction|];rewrite ?fix_clock_evaluate in E.
all:lazymatch type of W with context[evaluate(?callee_body,?entry)]=>
destruct(evaluate(callee_body,entry))as[res u]eqn:R;
assert(ok:res<>Some TimeOut)by(intros ->;injection E as<- _;contradiction);
destruct(YaN YI callee_body entry)as[j J];rewrite J in W;
lazymatch type of Args with extra.OPT_MMAP _ ?args=Some _=>lazymatch type of L with FLOOKUP _ ?name=_=>
assert(Enter:entry_call s name args callee_body(FEMPTY|++list.ZIP(map fst ps,vs))ret)
by(exists vs;split;[exact Args|split;[unfold lookup_code;rewrite(proj1 M),L,OK;reflexivity|apply N.eqb_neq;exact Clock]])end end;
assert(Body:valid callee_body entry)by(eapply step;first[eapply called_run;exact Enter|eapply bound_run;exact Enter]);
pose proof(prices _ _ _ _ _ L A entry Body M _ _ _ R ok J)as X;
pose proof(YQ _ _ _ _ R(M:mapped entry))as mid end.
all:destruct res as[res|];[destruct res as[ | | | |v|m v|ff]|];cbn beta iota in W,E;try contradiction.
all:try solve[call_done E W X].
all:try solve[repeat match type of E with context[match ?x with _=>_ end]=>lazymatch x with evaluate _=>fail|_=>destruct x end end;call_done E W X].
destruct(bool_decide(m=tag))eqn:Tag;[destruct(FLOOKUP(eshapes s)m)as[sx|]eqn:Shape;[destruct(bool_decide(shape_of v=sx)&&is_valid_value s Local var v)eqn:Valid|]|];try solve[call_done E W X].
apply bool_decide_spec in Tag;subst m;apply Bool.andb_true_iff in Valid as(Sh&Valid);apply bool_decide_spec in Sh.
match type of W with context[source_work _ h ?entry]=>
destruct(YaN YI h entry)as[z H];rewrite H in W;
pose proof(IH _ _ checked B entry ltac:(eapply step;eapply handler_run;eassumption)mid _ _ _ E good H)as Y end.
paid_by W;exact(Ylim _ _(Some(Exception tag v))_ _ _ eq_refl X Y).
- unfold Yih in W;destruct(callee f)as[a|]eqn:A,(pair_quote marks callee p)as[b|]eqn:B;try discriminate Q;injection Q as<-.
destruct(OPT_MMAP _ _)as[vs|]eqn:Args;[|fail_case W E];unfold lookup_code in W,E;rewrite(proj1 M)in W,E.
destruct(FLOOKUP Yi f)as[[ps[body ret]]|]eqn:L;[|fail_case W E].
destruct(andb _ _)eqn:OK;[|fail_case W E];destruct(clock s=?0)eqn:Clock;[injection E as<- _;contradiction|];rewrite ?fix_clock_evaluate in E.
lazymatch type of W with context[evaluate(?callee_body,?entry)]=>
destruct(evaluate(callee_body,entry))as[res u]eqn:R;
assert(ok:res<>Some TimeOut)by(intros ->;injection E as<- _;contradiction);
destruct(YaN YI callee_body entry)as[j J];rewrite J in W;
lazymatch type of Args with extra.OPT_MMAP _ ?args=Some _=>lazymatch type of L with FLOOKUP _ ?name=_=>
assert(Enter:entry_call s name args callee_body(FEMPTY|++list.ZIP(map fst ps,vs))ret)
by(exists vs;split;[exact Args|split;[unfold lookup_code;rewrite(proj1 M),L,OK;reflexivity|apply N.eqb_neq;exact Clock]])end end;
assert(Body:valid callee_body entry)by(eapply step;first[eapply called_run;exact Enter|eapply bound_run;exact Enter]);
pose proof(prices _ _ _ _ _ L A entry Body M _ _ _ R ok J)as X;
pose proof(YQ _ _ _ _ R(M:mapped entry))as mid end.
destruct res as[res|];[destruct res as[ | | | |v|m v|ff]|];cbn beta iota in W,E;try contradiction.
all:try solve[injection E as<- _;paid_by W;rewrite ?N.add_0_r;apply Ylic;[reflexivity|first[apply Ylii;exact X|refine(Ylij _ _ _ _ X _);reflexivity]]].
match type of E with context[if ?c then _ else _]=>destruct c eqn:Fit end;[|injection E as<- _;paid_by W;rewrite ?N.add_0_r;apply Ylic;[reflexivity|refine(Ylij _ _ _ _ X _);reflexivity]].
apply Bool.andb_true_iff in Fit as(Fit1&Fit2);apply bool_decide_spec in Fit1,Fit2.
match type of W with context[source_work _ p ?entry]=>
destruct(YaN YI p entry)as[z H];rewrite H in W;
destruct(evaluate(p,entry))as[r1 u1]eqn:T;injection E as<- _;
pose proof(IH _ _ checked B entry ltac:(eapply step;eapply continuation_run;eassumption)mid _ _ _ T good H)as Y end.
paid_by W;exact(Ylid _ _(Some(panSem.Return v))_ _ _ eq_refl(Ylii _ _ _ X)Y).
- injection Q as<-;repeat match type of E with context[match ?x with _=>_ end]=>destruct x end;fail_case W E.
Qed.




Lemma Ylis {F}root(start:state 64 F):YliZ(reached root start).
Proof. intros p s q u _;exact(reached_child root start p s q u). Qed.
 
Lemma Ylit {F}root(start:state 64 F)p n:Yb2 root start p n ->YliY(reached root start)p(Some n,n).
Proof. intros B s At M r t k E Nt W;pose proof(B s r t k At M E Nt W);unfold within;destruct(ends r);exact H. Qed.
End Qdow.

Module Qdox.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import QN QU QQ Qav Qae Qaw Qa0x Qo9 Qay QKJ QrC Qa13 Qa14.
Import asm.
Import QT Qa15 Qak QZ QaK QaG Q7v Qa16 Q8i.
Import Ast.
Import Parameters.
Import QaZ Qa1B Qa1A Qa0b Qa10 QbL Qa1D Qa1I Qa1E Qa18 QfR Qa0Z Qa0X Qa19 QnN Qa0Y Qa0 QfU Qa1J QbW Qat QaE QoW QbS QcV QdUH QdUG QdUI Qfp Qgk.
Import panProps.
Import QdUJ Qc7 Qld QdLE QJ0 QdUO QdZS.

Import QdY QcH QbW Qdnn.
Import extra.
Import list.
Import QxA Qp1 QQ QaN QaB QbSe QZ QbSc QbSd QbSf QdoL.
Open Scope N_scope.
Local Opaque evaluate Yi source_work.
 
Lemma Yliu:FLOOKUP Yi(strlit "memzero")=Some([(strlit "dst",One);(strlit "n",One)],(Yh guestFn_memzero,One)).
Proof. Local Transparent Yi. vm_compute;reflexivity. Qed.
Local Opaque Yi.
Definition Yliv:N:=Eval vm_compute in YI YlhU+scan_steps 36 65 32.
Lemma Yliw g n k:YjB g(Some n)=Some k ->k=g+n.
Proof. intros[= <-];reflexivity. Qed.
Lemma Ylix {F}(s:state 64 F):mapped s ->upto s YlhU Yliv.
Proof.
intros M r t k E Nt W;change Yliv with(YI YlhU+scan_steps 36 65 32).
rewrite Ybb in W;unfold YlhU in W,E;cbn[work_layer]in W;unfold Yih in W.
rewrite evaluate_eqn in E;cbn[evaluate_body]in E.
match type of W with YjB ?g _=_=>change g with(YI YlhU)in W end.
destruct(extra.OPT_MMAP _ _)as[vs|]eqn:Args;[|apply Yliw in W;subst k;lia].
rewrite(proj1 M)in W,E;unfold lookup_code in W,E;rewrite Yliu in W,E.
destruct(andb _ _)eqn:OK;[|apply Yliw in W;subst k;lia].
destruct(clock s=?0);[apply Yliw in W;subst k;lia|];rewrite ?fix_clock_evaluate in E.
lazymatch type of W with context[evaluate(?b,?entry)]=>
destruct(evaluate(b,entry))as[res u]eqn:R;
assert(ok:res<>Some TimeOut)by(intros ->;injection E as<- _;contradiction);
destruct(YaN YI b entry)as[j J];rewrite J in W;
assert(N0:Ya entry(strlit "n")(n2w 32))end.
{ apply andb_true_iff in OK as(_&OK);unfold YlhU in Args;cbn[extra.OPT_MMAP]in Args.
destruct(eval s(Op _ _))as[a|]in Args;[|discriminate Args].
change(Some[a;ValWord(n2w 32)]=Some vs)in Args;injection Args as<-.
unfold Ya;cbn[set_locals locals];change(FLOOKUP(FEMPTY|+ (strlit "dst",a) |+ (strlit "n",ValWord(n2w 32)))(strlit "n")=Some(ValWord(n2w 32)));rewrite FLOOKUP_UPDATE;reflexivity. }
lazymatch type of N0 with Ya ?entry _ _=>pose proof(YkPd entry(n2w 32)(M:mapped entry)N0 ltac:(vm_compute;reflexivity)_ _ _ R ok J)as X end;change(w2n(n2w 32:word 64))with 32 in X.
destruct res as[[]|];cbn beta iota in W;first[apply(Yliw _(j+0))in W|apply Yliw in W];subst k;lia.
Qed.
Definition Yliy:N:=Eval vm_compute in 1+(plain(YlhP "f1" 32[panLang.Const(n2w 22)])+(1+(Yliv+(1+(plain restart+(1+(YlhV "f1" Yl6N 32+plain balance_rest))))))).
Definition Yliz:N:=Eval vm_compute in worth(Qvx.region_quote(YlhS None(Some Yliy))no_loops(YaX capped_prices)nonce_rest).
Definition Ylj0:N:=Eval vm_compute in 1+(plain(YlhP "f0" 8[panLang.Const(n2w 21)])+(YI(Dec(strlit "nonce")One(panLang.Const(n2w 0))panLang.Skip)+(YI(Dec(strlit "i")One(panLang.Const(n2w 0))panLang.Skip)+(1+(YlhV "f0" nonce_step 8+Yliz))))).
Lemma Ylj1:Yliy=1+(plain(YlhP "f1" 32[panLang.Const(n2w 22)])+(1+(Yliv+(1+(plain restart+(1+(YlhV "f1" Yl6N 32+plain balance_rest))))))).
Proof. vm_cast_no_check(eq_refl Yliy). Qed.
Lemma Ylj2:Ylj0=1+(plain(YlhP "f0" 8[panLang.Const(n2w 21)])+(YI(Dec(strlit "nonce")One(panLang.Const(n2w 0))(Dec(strlit "i")One(panLang.Const(n2w 0))(Seq(length_loop "f0" nonce_step)nonce_rest)))+(YI(Dec(strlit "i")One(panLang.Const(n2w 0))(Seq(length_loop "f0" nonce_step)nonce_rest))+(1+(YlhV "f0" nonce_step 8+Yliz))))).
Proof. vm_cast_no_check(eq_refl Ylj0). Qed.
Local Opaque quote plain.
Theorem Ylj3 {F}:@Ycm F YI(part "f1")Yliy.
Proof.
intros s r t k M;revert r t k;rewrite balance_shape.
rewrite Ylj1;fold(upto s(Seq(YlhP "f1" 32[panLang.Const(n2w 22)])(Seq YlhU(Seq restart(Seq(length_loop "f1" Yl6N)balance_rest))))(1+(plain(YlhP "f1" 32[panLang.Const(n2w 22)])+(1+(Yliv+(1+(plain restart+(1+(YlhV "f1" Yl6N 32+plain balance_rest))))))))).
apply YlhN;[apply YlhL;[apply quoted,YUU;vm_compute;discriminate|exact M]|intros u E;destruct(Ykcl "f1" 32 _ s u ltac:(reflexivity)M E)as(-> &Ok)].
apply YlhN;[exact(Ylix s M)|intros u Z].
pose proof(YQ _ _ _ _ Z M)as Mu.
pose proof(YlhQ "f1" 32 s u(YeG(strlit "f1")(YlhU,s)eq_refl None u Z(or_introl eq_refl))Ok)as Oku.
apply YlhN;[apply YlhL;[apply quoted,YUU;vm_compute;discriminate|exact Mu]|intros v A].
destruct(YcX _ _ _ _ A)as(x&X& ->);cbn[eval]in X;injection X as<-.
apply YlhN.
- refine(YlhR "f1" Yl6N 32(set_var(strlit "i")(ValWord(n2w 0))u)eq_refl eq_refl eq_refl(scan_row _(or_intror eq_refl))ltac:(reflexivity)Mu _ _).
+unfold Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity.
+refine(YlhQ "f1" 32 u _ _ Oku);cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity.
- intros w L;apply YlhL;[apply quoted,YUU;vm_compute;discriminate|exact(YQ _ _ _ _ L Mu)].
Qed.
Lemma Ylj4 {F}:@Ycm F YI nonce_rest Yliz.
Proof.
refine(Ylhc None(Some Yliy)nonce_rest Yliz _ _ _).
- assert(R:Qvx.marked_regions(YlhS None(Some Yliy))nonce_rest=[(part "f1",Yliy)])by(vm_compute;reflexivity).
intros q m In;rewrite R in In;destruct In as[In|[]];injection In as<- <-;exact Ylj3.
- unfold nonce_rest;cbn;repeat split;intros extra Bad;discriminate Bad.
- vm_compute;reflexivity.
Qed.
Theorem Ylj5 {F}:@Ycm F YI(part "f0")Ylj0.
Proof.
intros s r t k M;revert r t k;rewrite Y7E.
rewrite Ylj2;refine(_:upto s _ _).
apply YlhN;[apply YlhL;[apply quoted,YUU;vm_compute;discriminate|exact M]|intros u E;destruct(Ykcl "f0" 8 _ s u ltac:(reflexivity)M E)as(-> &Ok)].
apply YlhM;intros v V;cbn[eval]in V;injection V as<-.
apply YlhM;intros v V;cbn[eval]in V;injection V as<-.
apply YlhN.
- refine(YlhR "f0" nonce_step 8(set_var(strlit "i")(ValWord(n2w 0))(set_var(strlit "nonce")(ValWord(n2w 0))s))eq_refl eq_refl eq_refl(scan_row _(or_introl eq_refl))ltac:(reflexivity)M _ _).
+unfold Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity.
+refine(YlhQ "f0" 8 s _ _ Ok);cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;reflexivity.
- intros w L;apply YlhL;[exact Ylj4|exact(YQ _ _ _ _ L M)].
Qed.
 
Definition Ylj6:prog 64:=match YgHe with Seq g _=>g|_=>panLang.Skip end.
Example rest_shape:YgHe=Seq Ylj6(part "f0").
Proof. vm_compute;reflexivity. Qed.
Definition Ylj7:N:=Eval vm_compute in 1+(worth(quote Ylj6)+Ylj0).
Print Ylj7.
Theorem rest_price {F}(s:state 64 F):mapped s ->upto s YgHe Ylj7.
Proof.
intro M;rewrite rest_shape;assert(P:Ylj7=1+(plain Ylj6+Ylj0))by(vm_compute;reflexivity).
rewrite P.
apply YlhN;[apply YlhL;[apply quoted,YUU;vm_compute;discriminate|exact M]|intros u E].
apply YlhL;[exact Ylj5|exact(YQ _ _ _ _ E M)].
Qed.
End Qdox.

Module Qdoy.
Import Base Classical.
Import words alignment.
Import lemmas.
Import finite_map.
Import asm.
Import panLang.
Import panSem panProps.
Import QU Qdl Qc2 QQ QfG QpB Qzn QdY QnN.
Import Parameters SourceSemantics.
Import Qit QZP QaD Qhm Qqb.

Import string.
Import mlstring.
Import QN QT Qg1.
Import Ast.
Import Qx3 Qa1 Qyi Qk2 Qmg Q2U Qc2 QaP QA7 Qeg QBt Qa0 QaD Qa0X Q8i Qa0Z QZ QaG QaK QfR QbL Qa0K Qa6.
Import option.
Import Qwl Qag QcD Qa0M Q3M QU5 Qa0e Qa0g QfU.
Local Opaque Yi evaluate YaAe.
Open Scope N_scope.
 
Inductive laid {F}(original t:state 64 F)arr(p:word 64)(size:N):N ->N ->nat ->Prop:=
|laid_end i:laid original t arr p size i size O
|laid_item i off len enc n:descriptor t arr(n2w i)(p+n2w off)%w len ->YaBJ original(p+n2w off)%w enc len ->
off+YaBL enc<=size ->0<w2n len ->off+w2n len<=size ->laid original t arr p size(i+1)(off+w2n len)n ->laid original t arr p size i off(Datatypes.S n).
Lemma Ylj8(arr:word 64)i:w2n arr+(i+1)*16<=dimword 64 ->
w2n(Yoc arr(n2w i))=w2n arr+i*16/\w2n(Yoc arr(n2w i)+n2w 8)%w=w2n arr+i*16+8.
Proof.
intro Space;split.
- rewrite(proj1(Yzs arr i 8));unfold word_add;rewrite !w2n_n2w;rewrite(N.mod_small(i*16) (dimword 64))by lia;rewrite N.mod_small by lia;reflexivity.
- rewrite(proj2(Yzs arr i 8));unfold word_add;rewrite !w2n_n2w;rewrite(N.mod_small(i*16+8) (dimword 64))by lia;rewrite N.mod_small by lia;lia.
Qed.
Theorem Ylj9 {F} (s t:state 64 F)arr i p off len:
code s=Yi ->YaAk s(p+off)%w len ->
Ya s(strlit "arr")arr ->Ya s(strlit "i") (n2w i) ->
Ya s(strlit "p")p ->Ya s(strlit "off")off ->
evaluate(YaAh,s)=(None,t) ->
descriptor t arr(n2w i) (p+off)%w len/\ Ya t(strlit "off") (off+len)%w/\
Ya t(strlit "i") (n2w i+n2w 1)%w/\ globals t=globals s/\
(forall a,a<>Yoc arr(n2w i) ->a<>(Yoc arr(n2w i)+n2w 8)%w ->memory t a=memory s a).
Proof.
intros C Read A I P O E.
change(evaluate(DecCall(strlit "total")One(strlit "rlp_item_total_unchecked")
[Op Add[Var Local(strlit "p");Var Local(strlit "off")]]YaAe,s)=(None,t))in E.
rewrite evaluate_eqn in E;cbn[evaluate_body extra.OPT_MMAP]in E.
rewrite(Ya7q _ _ _ _ _ P O),C in E;cbn[OPTION_BIND]in E.
destruct(lookup_code _ _ _)as[[pc[ls rt]]|]eqn:L;[|discriminate].
destruct(clock s=?0);[discriminate|];rewrite fix_clock_evaluate in E.
destruct(evaluate(pc,_))as[[res|]z]eqn:B;[destruct res|];try discriminate E.
match type of B with context[panSem.Return ?v]=>pose proof(YaAj _ _ _ _ L(set_locals ls(dec_clock s))z _ C B)as MG;
rewrite(Read _ _ _ _ _ L B)in E end.
destruct(_&&_)%bool;[|discriminate].
match type of E with context[evaluate(YaAe,?u)]=>set(entry:=u)in*end.
destruct(evaluate(YaAe,entry))as[r u]eqn:W;injection E as -> <-.
unfold Yy in MG;injection MG as Mem Glob.
assert(M:memory entry=memory s)by exact Mem.
assert(G:globals entry=globals s)by exact Glob.
assert(AE:Ya entry(strlit "arr")arr)by(unfold entry,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact A).
assert(IE:Ya entry(strlit "i") (n2w i))by(unfold entry,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact I).
assert(PE:Ya entry(strlit "p")p)by(unfold entry,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact P).
assert(OE:Ya entry(strlit "off")off)by(unfold entry,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact O).
assert(TE:Ya entry(strlit "total")len)by(unfold entry,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity).
destruct(YaAf _ _ _ _ _ _ _ AE IE PE OE TE W)as(Next&Off&Index&Globals&Other).
split;[exact Next|];unfold Ya;cbn[set_locals locals globals];repeat split;try congruence.
3: { intros a D1 D2;change(memory u a=memory s a);rewrite Other by assumption;rewrite M;reflexivity. }
all:destruct(FLOOKUP(locals s) (strlit "total"));[rewrite FLOOKUP_UPDATE|rewrite DOMSUB_FLOOKUP_NEQ by discriminate];assumption.
Qed.
Theorem YljA {F} (original:state 64 F)p size off n:
item_layout original p size off n ->
forall(s:state 64 F)arr i count hi,
code s=Yi ->YOT original s hi ->w2n p+size<=hi ->hi<dimword 64 ->hi<=w2n arr ->
w2n arr+count*16<=dimword 64 ->i+N.of_nat n=count ->
Ya s(strlit "arr")arr ->Ya s(strlit "p")p ->
Ya s(strlit "i") (n2w i) ->Ya s(strlit "off") (n2w off) ->Ya s(strlit "count") (n2w count) ->
checks s YaBe(fun t=>laid original t arr p size i off n/\ YOT original t hi/\ globals t=globals s/\
forall j a l,j<i ->descriptor s arr(n2w j)a l ->descriptor t arr(n2w j)a l) (fun _=>False).
Proof.
intro Trace;induction Trace as[|off len enc n Seen Head Pos Fit Tail IH];intros s arr i count hi C Mem End Cap Sep Space Count A P I O N r t E;
unfold YaBe in E;rewrite evaluate_eqn in E;cbn[evaluate_body]in E;
assert(G:eval s(Cmp Lower(Var Local(strlit "i")) (Var Local(strlit "count")))=Some(ValWord(if i<? count then n2w 1 else n2w 0)))by
(cbn[eval];rewrite I,N;cbn[ValWord word_cmp];rewrite word_lo_w2n,!w2n_n2w,!N.mod_small by(cbn in Count;lia);reflexivity);
rewrite G in E.
- cbn in Count;assert(Eq:i=count)by lia;rewrite<-Eq in E;rewrite N.ltb_irrefl in E;injection E as<- <-;split;[constructor|split;[exact Mem|split;[reflexivity|intros;assumption]]].
- rewrite Nat2N.inj_succ in Count;assert(D:(i<? count)=true)by(apply N.ltb_lt;lia).
rewrite D in E;destruct(clock s=?0);[injection E as<- <-;exact Logic.I|];rewrite fix_clock_evaluate in E.
destruct(evaluate(YaAh,dec_clock s))as[out u]eqn:Step.
pose proof(YaBd YaAh eq_refl _ _ _ Step)as Ordinary.
destruct out as[res|];[destruct res;try contradiction;injection E as<- <-;exact Logic.I|].
assert(Off:w2n(n2w off:word 64)=off)by(rewrite w2n_n2w,N.mod_small;lia).
assert(Addr:w2n(p+n2w off)%w=w2n p+off)by(unfold word_add;rewrite w2n_n2w,Off,N.mod_small by lia;reflexivity).
assert(Ready:YaAk(dec_clock s) (p+n2w off)%w len)by
(apply(YaBf(dec_clock s)_ enc _ C);apply(YaBO original(dec_clock s)hi(p+n2w off)%w enc len Mem Cap ltac:(lia)Seen)).
destruct(Ylj9(dec_clock s)u arr i p(n2w off)len C Ready A I P O Step)
as(Next&O' &I' &Globals&Other).
assert(Keep:YOT original u hi)by(apply(YaBg original(dec_clock s)u arr i hi Mem Sep ltac:(lia)Step Other)).
rewrite word_add_n2w in I';replace len with(n2w(w2n len):word 64)in O' by apply n2w_w2n;rewrite word_add_n2w in O'.
assert(Stable:forall key,framed key YaAh=true ->FLOOKUP(locals u)key=FLOOKUP(locals s)key)
by(intros key Fm;exact(Ybk key _ Fm _ _ _ Step Logic.I)).
assert(Au:Ya u(strlit "arr")arr)by(unfold Ya;rewrite Stable by reflexivity;exact A).
assert(Pu:Ya u(strlit "p")p)by(unfold Ya;rewrite Stable by reflexivity;exact P).
assert(Nu:Ya u(strlit "count") (n2w count))by(unfold Ya;rewrite Stable by reflexivity;exact N).
pose proof(IH u arr(i+1)count hi(eq_trans(evaluate_code_invariant _ _ _ _ Step)C)Keep End Cap Sep Space ltac:(lia)Au Pu I' O' Nu _ _ E)as Done.
destruct r as[res|];[exact Done|];destruct Done as(Rows&Final&Gl&Held);split;[|split;[exact Final|split;[exact(eq_trans Gl Globals)|]]].
+exact(laid_item original t arr p size i off len enc n(Held i _ _ ltac:(lia)Next)Seen Head Pos Fit Rows).
+intros j a l Lt Row;apply(Held j a l ltac:(lia));destruct Row as(R1&R2).
destruct(Ylj8 arr i ltac:(lia))as(V1&V2),(Ylj8 arr j ltac:(lia))as(V3&V4).
split;(rewrite Other;[first[exact R1|exact R2]|intro Eq;apply(f_equal w2n)in Eq;rewrite ?V1,?V2,?V3,?V4 in Eq;lia..]).
Qed.
End Qdoy.

Module Qdoz.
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
Import QaWF Qhq Qa7g QfU Qwl Q3M QrC Qay QKJ QU5 Qav Qae QQ QU Qaw QaZ QaP QN QT QdU QDP Qdoy.
Open Scope N_scope.
Local Opaque evaluate Yi.
Local Abbreviation count_key:=(strlit "count").
Local Abbreviation ptr_key:=(strlit "p").
Local Abbreviation len_key:=(strlit "len").
Local Abbreviation array_key:=(strlit "arr").
Lemma YljB {F}(original t u:state 64 F)arr p size i off n:laid original t arr p size i off n ->memory u=memory t ->laid original u arr p size i off n.
Proof.
induction 1 as[|i off len enc n D O H P B L IH];intro E;[constructor|].
refine(laid_item original u arr p size i off len enc n _ O H P B(IH E)).
unfold descriptor in*;rewrite E;exact D.
Qed.
Theorem YljC {F}(s t:state 64 F)hp fp sp p rem out:
mapped s ->YaL s hp fp sp ->YbI hp fp sp ->
Ya s ptr_key p ->Ya s len_key rem ->w2n p+w2n rem<=w2n hp ->
evaluate(Yh guestFn_rlp_list_to_slices,s)=(Some(panSem.Return out),t) ->
exists count n,out=panSem.RStruct[ValWord hp;ValWord count] /\w2n count=N.of_nat n/\
laid(dec_clock s)t hp p(w2n rem)0 0 n/\YOT(dec_clock s)t(w2n p+w2n rem).
Proof.
intros Map Arena Ord P Len Bound Run.
destruct(YbBF s t hp fp sp out Map Arena Ord Run)as(count&Result&CountBound&_).
assert(Fits:w2n count*16<dimword 64).
{ change(w2n count<=1944059872)in CountBound;change(dimword 64)with 18446744073709551616;lia. }
unfold Yh in Run;cbn[guestFn_rlp_list_to_slices body]in Run.
destruct(Ya8 _ _ _ _ _ _ _ _ Run)as(vs&pc&ls&sh&number&counted&u&Args&Look&Check&Allocate& ->).
cbn[extra.OPT_MMAP]in Args;change(eval s(Var Local ptr_key)=Some(ValWord p))in P;
change(eval s(Var Local len_key)=Some(ValWord rem))in Len.
rewrite P,Len in Args;injection Args as<-.
rewrite(proj1 Map)in Look.
destruct(Ycnf(dec_clock s)counted hp fp sp p rem pc ls sh number
Map Arena Ord Bound Look Check)as(n& -> &Layout&Small).
set(size:=n2w(N.of_nat n):word 64)in*.
set(e:=set_locals ls(dec_clock s))in Check.
assert(Pre:QrC.framed s e hp fp sp)
by(exact(conj Map(conj Ord(conj Arena(conj(conj eq_refl(conj eq_refl(fun a H=>eq_refl)))(fun a H=>eq_refl)))))).
destruct(YaFE _ _ _ _ Look s e counted hp fp sp(ValWord size)Pre Check)
as(Mapped&_&Pointer&Below&_).
set(start:=set_var count_key(ValWord size)(set_locals(locals s)counted))in Allocate.
destruct(Ya8 _ _ _ _ _ _ _ _ Allocate)as(ws&b&l&rt&val&allocated&y&Bytes&Lookup&Alloc&Init& ->).
cbn[extra.OPT_MMAP eval start set_var set_locals locals]in Bytes;rewrite FLOOKUP_UPDATE in Bytes.
change(Some[ValWord(size*n2w 16)%w]=Some ws)in Bytes;injection Bytes as<-.
assert(C:code start=Yi)by exact(proj1 Mapped);rewrite C in Lookup.
destruct(YAw _ _ _ _(dec_clock start)allocated hp fp sp val C Pointer Ord Lookup Alloc)
as(-> &Room&_&_&Memory).
set(array:=set_var array_key(ValWord hp)(set_locals(locals start)allocated))in Init.
destruct(returned_decl _ _ _ _ _ _ _ Init)as(i&z& [= <-] &Init2& ->).
destruct(returned_decl _ _ _ _ _ _ _ Init2)as(off&finish& [= <-] &End& ->).
lazymatch type of End with evaluate(_,?x)=_=>set(entry:=x)in*end.
change(evaluate(Seq YaBe(panLang.Return(panLang.RStruct[Var Local array_key;Var Local count_key])),entry)=
(Some(panSem.Return out),finish))in End.
destruct(Ydq _ _ _ _ _(YaCp _ YaAh eq_refl)End)as(last&Loop&Return).
assert(A:Ya entry array_key hp)by(unfold entry,array,Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;reflexivity).
assert(I0:Ya entry(strlit "i")(n2w 0))by(unfold entry,Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;reflexivity).
assert(O0:Ya entry(strlit "off")(n2w 0))by(unfold entry,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity).
assert(N:Ya entry count_key size)by(unfold entry,array,start,Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;reflexivity).
assert(P0:Ya entry ptr_key p)by(unfold entry,array,start,Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;exact P).
pose proof(Ybk array_key YaBe eq_refl _ _ _ Loop Logic.I)as LastA.
pose proof(Ybk count_key YaBe eq_refl _ _ _ Loop Logic.I)as LastN.
pose proof(YtR _ _ _ _ Return)as Evaluated;pose proof Evaluated as V.
cbn[eval extra.OPT_MMAP]in V;rewrite LastA,LastN,A,N in V;cbn[OPTION_BIND]in V.
rewrite Result in V;injection V as Eq;subst count.
assert(Size:w2n size=N.of_nat n)by(unfold size;rewrite w2n_n2w,N.mod_small;auto).
assert(Mem:YOT(dec_clock s)entry(w2n p+w2n rem)).
{ destruct(evaluate_invariants _ _ _ _ Alloc)as(Dom&_&Byte&_).
destruct Below as(D&B&Low).
pose proof Ord as(_&Up&Floor&_).
split;[exact(eq_trans Dom D)|split;[exact(eq_trans Byte B)|]].
intros a Older;change(memory allocated a=memory s a);rewrite Memory;apply Low;lia. }
assert(Code:code entry=Yi)by(exact(eq_trans(evaluate_code_invariant _ _ _ _ Alloc)C)).
assert(Span:w2n hp+N.of_nat n*16<=dimword 64).
{ replace(size*n2w 16)%w with(n2w(w2n size*16):word 64)in Room
by(rewrite<-word_mul_n2w,n2w_w2n;reflexivity).
rewrite w2n_n2w,N.mod_small in Room by exact Fits.
pose proof(w2n_lt(Yab hp(n2w(w2n size*16))));lia. }
pose proof(YljA(dec_clock s)p(w2n rem)0 n Layout
entry hp 0(N.of_nat n) (w2n p+w2n rem)
Code Mem(N.le_refl _)
ltac:(pose proof(w2n_lt hp);lia)Bound Span ltac:(lia)A P0 I0 O0 N _ _ Loop)as Done.
destruct Done as(Own&Kept&_).
exists size,n;split;[exact Result|split;[exact Size|]].
pose proof(YbVS _ _ _ _ Return)as Same.
pose proof(f_equal(@memory _ _)Same:memory finish=memory last)as LastMemory.
pose proof(f_equal(@memaddrs _ _)Same:memaddrs finish=memaddrs last)as LastDomain.
pose proof(f_equal(@be _ _)Same:be finish=be last)as LastBe.
split;[refine(YljB _ last _ hp p _ _ _ _ Own _);exact LastMemory|].
destruct Kept as(K1&K2&K3);split;[exact(eq_trans LastDomain K1)|split;[exact(eq_trans LastBe K2)|]].
intros a In;change(memory finish a=memory(dec_clock s)a);rewrite LastMemory;exact(K3 a In).
Qed.
End Qdoz.

Module Qdp0.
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
Import Qc9 Qa4 Qg1 QU QaE Qc7 Qat Qc2 QT QN QQ QbW Qit Qp1 QhI QmH QoW Qwf QcV QbS QxA QdLB QdZM QdZP QdZR.
Import IRBackCapDecoderItems(YkRZ).
Open Scope N_scope.
Local Opaque evaluate Yi source_work affine_prices.
 
Lemma YljD p b:Ypl p 0 b<=b.
Proof. unfold Ypl,YkRL,YPc,Yi7,YcP,wrap in*;lia. Qed.
Lemma YljE(p n:word 64)k:k<=count_steps(Ypl(w2n p)0(w2n n)) ->k<=count_steps(w2n n).
Proof. pose proof(YljD(w2n p)(w2n n));unfold count_steps,count_rate;lia. Qed.
Definition YljF(f n:word 64):N:=if decide(f=n2w 0)then 0 else count_steps(w2n n).
Definition item_paid:spec:=fun vs w kx kr=>match vs with[panSem.Val(Word p);panSem.Val(Word len)]=>(forall k,kx k) /\
forall f a n t w' k,k<=1000+YljF f n ->kr(panSem.RStruct[ValWord f;ValWord a;ValWord n;ValWord t])w' k|_=>False end.
Definition YljG:spec:=fun vs w kx kr=>match vs with[panSem.Val(Word p);panSem.Val(Word len)]=>(forall k,kx k) /\
forall f a n t w' k,k<=1100+YljF f n ->kr(panSem.RStruct[ValWord f;ValWord a;ValWord n;ValWord t])w' k|_=>False end.
Definition YljH:spec:=fun vs w kx kr=>match vs with[panSem.Val(Word p);panSem.Val(Word len)]=>(forall k,kx k) /\
forall a n w' k,k<=1000+count_steps(w2n len)+540*w2n n ->kr(panSem.RStruct[ValWord a;ValWord n])w' k|_=>False end.
Ltac look:=repeat first[progress visit|progress unfold count_spec,slot_spec,Ygo,priced,item_paid].
Lemma YljI n:YljF(n2w 0)n=0.
Proof. unfold YljF;destruct(decide _);congruence. Qed.
Lemma YljJ n:YljF(n2w 1)n=count_steps(w2n n).
Proof. unfold YljF;destruct(decide _)as[E|];[apply(f_equal w2n)in E;vm_compute in E;discriminate E|reflexivity]. Qed.
Section Spans.
Variable F:Type.
Local Abbreviation spec_ok:=(@spec_ok F).
Lemma item_known:FLOOKUP Yi(strlit "rlp_item")=Some([(strlit "p",One);(strlit "len",One)],(Yh guestFn_rlp_item,Comb[One;One;One;One])).
Proof. vm_compute;reflexivity. Qed.
Theorem YljK:spec_ok(strlit "rlp_item")item_paid.
Proof.
apply(body_ok F list_table 60 _ _ _ _ _(list_table_ok F)item_known eq_refl);intros vs w kx kr Sh H.
destruct vs as[|[[p]|?|? ?][|[[len]|?|? ?][|? ?]]];try discriminate Sh;try contradiction;destruct H as(Hx&Hr).
unfold guestFn_rlp_item;open_step;unfold list_table;look;unfold after,read_cost in*;try solve[apply Hx].
all:try solve[tests;numbers;lia].
all:try solve[apply Hr;first[rewrite YljI|rewrite YljJ];try match goal with K:_<=count_steps _|-_=>apply YljE in K end;lia].
Qed.
Lemma YljL:FLOOKUP Yi(strlit "rlp_decode_fully")=Some([(strlit "p",One);(strlit "len",One)],(Yh guestFn_rlp_decode_fully,Comb[One;One;One;One])).
Proof. vm_compute;reflexivity. Qed.
Definition YeQA:specs:=[(strlit "rlp_item",item_paid);(strlit "rlp_fail",fails 10)].
Lemma YljM:@specs_ok F YeQA.
Proof. apply specs_cons;[exact YljK|apply specs_cons;[exact(fail_ok F)|apply specs_nil]]. Qed.
Theorem YljN:spec_ok(strlit "rlp_decode_fully")YljG.
Proof.
apply(body_ok F YeQA 60 _ _ _ _ _ YljM YljL eq_refl);intros vs w kx kr Sh H.
destruct vs as[|[[p]|?|? ?][|[[len]|?|? ?][|? ?]]];try discriminate Sh;try contradiction;destruct H as(Hx&Hr).
unfold guestFn_rlp_decode_fully;open_step;unfold YeQA;look;unfold after in*;try solve[apply Hx].
all:match goal with|-context[EL ?i ?l]=>match l with context[_::_::_::?x::_]=>replace(EL i l)with x by reflexivity end end;cbn beta iota.
all:repeat split;intros;try solve[apply Hx].
all:apply Hr;lia.
Qed.
Lemma YljO:FLOOKUP Yi(strlit "rlp_list_to_slices")=Some([(strlit "p",One);(strlit "len",One)],(Yh guestFn_rlp_list_to_slices,Comb[One;One])).
Proof. vm_compute;reflexivity. Qed.
Definition going(count len:word 64)(l:env)(_:world)(a:N):Prop:=exists o i arr p,
l=[(strlit "off",ValWord o);(strlit "i",ValWord i);(strlit "arr",ValWord arr);(strlit "count",ValWord count);(strlit "p",ValWord p);(strlit "len",ValWord len)] /\
w2n i<=w2n count/\a<=500+count_steps(w2n len)+540*w2n i.
Theorem YljP:spec_ok(strlit "rlp_list_to_slices")YljH.
Proof.
apply(body_ok F list_table 60 _ _ _ _ _(list_table_ok F)YljO eq_refl);intros vs w kx kr Sh H.
destruct vs as[|[[p]|?|? ?][|[[len]|?|? ?][|? ?]]];try discriminate Sh;try contradiction;destruct H as(Hx&Hr).
unfold guestFn_rlp_list_to_slices;open_step;unfold list_table;look;unfold after,room_cost in*;try solve[apply Hx].
all:match goal with K:_<=count_steps _,Sz:w2n ?n<=Ypl _ _ _|-goes _ _(While _ _)_ _ _ _ _ _ _=>apply YljE in K;apply(Yfk(going n len))end.
{ eexists _,_,_,_;split;[reflexivity|];change(w2n(n2w 0:word 64))with 0;split;[lia|lia]. }
intros l u c(o&i&arr&q& -> &Li&Lc);reduce;look;unfold after,slot_cost in*;tests;try solve[apply Hx].
all:try solve[apply Hr;lia].
all:match goal with|-context[going ?n _]=>assert(E:w2n(i+n2w 1)%w=w2n i+1)by(apply YkRW;pose proof(Ymu n);lia)end.
all:eexists _,_,_,_;split;[reflexivity|rewrite E;split;lia].
Qed.
 
Lemma run_paid f Sp ps body sh(s t:state 64 F)vs v k(Q:panSem.v 64 ->N ->Prop):spec_ok f Sp ->FLOOKUP Yi f=Some(ps,(body,sh)) ->mapped s ->
locals s=FEMPTY|++ZIP(map fst ps,vs) ->List.map snd ps=List.map(shape_of(a:=64))vs ->(forall w,Sp vs w(fun _=>True)(fun v _ k=>Q v k)) ->
evaluate(body,s)=(Some(panSem.Return v),t) ->source_work YI body s=Some k ->Q v k.
Proof.
intros Ok D M L Sh H E W.
destruct(Ok _ _ _ D s{|wm:=memory s;wg:=FLOOKUP(globals s)|}vs _ _ M(YLY _ s)L Sh(H _)_ _ _ E ltac:(discriminate)W)as(w' &_&R);exact R.
Qed.
End Spans.
End Qdp0.

Module Qdp1.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map.
Import string.
Import option.
Import mlstring.
Import asm.
Import panLang.
Import panSem panProps.
Import Ast.
Import QT QN QU Qwf Qa0N Qa0K Qa0J Qa0M QoV.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map.
Import string.
Import option.
Import mlstring.
Import asm.
Import panLang.
Import panSem panProps.
Import Ast.
Import QT QN QU Qwf Qa0N Qa0K Qa0J Qa0M QoV Q3M Qa0b Qa0a.

Import Qa0a Qa0e Qa0c QU5 Qa0L.
Import asm.
Open Scope N_scope.
Local Opaque evaluate Yi.
 
Ltac descend:=cbv beta;lazymatch goal with
| |- checks _(panLang.Seq _ _)_ _=>apply Ya7z;descend
| |- checks _(panLang.If _ _ _)_ _=>apply Ya80;[intros ? ? ?|intro];descend
| |- checks _(panLang.Dec _ _ _ _)_ _=>apply Ya84;intros ? ?;descend
| |- checks _(panLang.DecCall _ _ _ _ _)_ _=>apply Ya85;intros ? ? ?;descend
| |- checks _(panLang.Call _ _ _)_ _=>first[apply Ya82;cbn[set_var set_locals code]in*;congruence|apply YaAm;intros ? ?;descend]
| |- checks _ panLang.Skip _ _=>apply Ya81;descend
| |- checks _(panLang.Return _)_ _=>apply Ya83;intros result Val end.
Lemma YljQ {F}(s:state 64 F)c es f r:eval s(panLang.RStruct(panLang.Const c::es))=Some(panSem.RStruct(ValWord f::r)) ->c=f.
Proof. cbn[eval extra.OPT_MMAP];destruct(extra.OPT_MMAP _ _);[|discriminate];intros[= ->_];reflexivity. Qed.
Lemma YljR {F}(s:state 64 F)e0 e1 e2 e3 f a n t:eval s(panLang.RStruct[e0;e1;e2;e3])=Some(panSem.RStruct[f;a;n;t]) ->eval s e2=Some n.
Proof.
cbn[eval extra.OPT_MMAP];destruct(eval s e0),(eval s e1),(eval s e2),(eval s e3);cbn;try discriminate;intros[= -> -> -> ->];reflexivity.
Qed.
Lemma one_nonzero:(n2w 1:word 64)<>n2w 0.
Proof. intro E;apply(f_equal w2n)in E;vm_compute in E;discriminate E. Qed.
Lemma YljS {F}(s:state 64 F)e n:eval s e=Some(ValWord n) ->eval s(panLang.Cmp asm.NotLower(panLang.Const(n2w 55))e)=Some(ValWord(n2w 0)) ->w2n n<=55 ->False.
Proof.
intros V G Le;cbn[eval]in G;rewrite V in G;cbn[ValWord word_cmp]in G;rewrite word_lo_w2n in G;change(w2n(n2w 55:word 64))with 55 in G.
destruct(55<?w2n n)eqn:Q;[apply N.ltb_lt in Q;lia|change(Some(ValWord(n2w 1:word 64))=Some(ValWord(n2w 0)))in G;exact(one_nonzero(f_equal(fun v:option(panSem.v 64)=>match v with Some(panSem.Val(Word w))=>w|_=>n2w 1 end)G))].
Qed.
Definition YljT b(v:panSem.v 64):Prop:=forall f a n t,v=panSem.RStruct[ValWord f;ValWord a;ValWord n;ValWord t] ->f=n2w 0 ->w2n n<=55 ->
exists len,YaAv b=Some len/\w2n len<=1+w2n n.
Lemma YljU {F}(s:state 64 F)p b:code s=Yi ->Ya s(strlit "p")p ->prefix_byte s p b ->
checks s(Yh guestFn_rlp_item)(fun _=>False)(YljT b).
Proof.
intros C P Pre;pose proof(YaAz _ _ _ P Pre)as B.
unfold Yh;cbn[guestFn_rlp_item body];descend.
all:intros f a n t ->Tag Small.
all:pose proof(YljQ _ _ _ _ _ Val)as Hf;rewrite Tag in Hf;try(destruct(one_nonzero Hf)).
all:clear Hf;pose proof(YljR _ _ _ _ _ _ _ _ _ Val)as Vn;clear Val.
all:short_guards B;unfold YaAv.
all:cbn[word_cmp]in*;repeat match goal with G:Some(ValWord ?x)=Some(ValWord ?y)|-_=>injection G as G end;
repeat match goal with G:(if _ then n2w 1 else n2w 0) = ?w|- _=>is_var w;subst w end.
all:destruct(b<+n2w 128)%w eqn:C1;try congruence;try destruct(n2w 183<+b)%w eqn:C2;cbn[negb]in*;try congruence.
all:try solve[cbn in Vn;injection Vn as<-;exists(n2w 1);split;[reflexivity|vm_compute;discriminate]].
all:try solve[exfalso;match goal with G:eval ?u(panLang.Cmp _(panLang.Const(n2w 55))_)=_|-_=>exact(YljS u _ _ Vn G Small)end].
all:eexists;split;[reflexivity|].
all:match goal with G:eval _(Op Sub _)=Some ?v|-_=>cbn[eval extra.OPT_MMAP set_var set_locals locals]in G,Vn;rewrite !FLOOKUP_UPDATE in G,Vn;
change(Some(ValWord(b-n2w 128)%w)=Some v)in G;injection G as<-;change(Some(ValWord(b-n2w 128)%w)=Some(ValWord n))in Vn;injection Vn as<- end.
all:unfold word_add;rewrite w2n_n2w;eapply N.le_trans;[apply N.Div0.mod_le|];change(w2n(n2w 1:word 64))with 1;lia.
Qed.
Local Transparent Yi.
Lemma item_known:FLOOKUP Yi(strlit "rlp_item")=Some([(strlit "p",One);(strlit "len",One)],(Yh guestFn_rlp_item,Comb[One;One;One;One])).
Proof. vm_compute;reflexivity. Qed.
Local Opaque Yi.
 
Theorem YljV {F}(s u:state 64 F)p enc len f a n t v:code s=Yi ->Ya s(strlit "p")p ->YaBJ s p enc len ->
evaluate(Yh guestFn_rlp_item,s)=(Some(panSem.Return v),u) ->v=panSem.RStruct[ValWord f;ValWord a;ValWord n;ValWord t] ->f=n2w 0 ->w2n n<=55 ->w2n len<=1+w2n n.
Proof.
intros C P Obs E V Tag Small.
destruct enc as[b|b width bs];cbn[YaBJ]in Obs.
- destruct Obs as(Pre&Sh);destruct(YljU s p b C P Pre _ _ E f a n t V Tag Small)as(l&S1&Le);rewrite Sh in S1;injection S1 as<-;exact Le.
- destruct Obs as(Pre&Wd&_);exfalso;destruct(YljU s p b C P Pre _ _ E f a n t V Tag Small)as(l&S1&_).
unfold YaAv,YaBC in*;repeat match type of S1 with context[if ?c then _ else _]=>destruct c end;congruence.
Qed.
End Qdp1.

Module Qdp2.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import QN QU QQ Qav Qae Qaw Qa0x Qo9 Qay QKJ QrC Qa13 Qa14.
Import asm.
Import QT Qa15 Qak QZ QaK QaG Q7v Qa16 Q8i.
Import Ast.
Import Parameters.
Import QaZ Qa1B Qa1A Qa0b Qa10 QbL Qa1D Qa1I Qa1E Qa18 QfR Qa0Z Qa0X Qa19 QnN Qa0Y Qa0 QfU Qa1J QbW Qat QaE QoW QbS QcV QdUH QdUG QdUI Qfp Qgk.
Import panProps.
Import QdUJ Qc7 Qld QdLE QJ0 QdUO QdZS.

Import QdY QcH QbW Qdnn.
Import extra.
Import list.
Import QxA Qp1 QQ QaN QaB QbSe QZ QbSc QbSd QbSf QdoL Qdox QEI QnL QdY QcK QaP QdTz Qaa QJ.
Open Scope N_scope.
Local Opaque evaluate Yi source_work.
 
Definition YYZ {F}(s:state 64 F)f g a n t:=FLOOKUP(locals s)(strlit f)=Some(panSem.RStruct[ValWord g;ValWord a;ValWord n;ValWord t]).
Lemma YljW(g:word 64):(if negb(bool_decide(g=n2w 0))then n2w 1 else n2w 0)=(n2w 0:word 64) ->g=n2w 0.
Proof. destruct(bool_decide(g=n2w 0))eqn:D;[intros _;apply bool_decide_spec in D;exact D|cbn[negb];intro E;apply(f_equal w2n)in E;vm_compute in E;discriminate E]. Qed.
Lemma YljX {F}(s u:state 64 F)g0 a0 n0 t0 g1 a1 n1 t1 g2 a2 n2 t2 g3 a3 n3 t3:code s=Yi ->
YYZ s "f0" g0 a0 n0 t0 ->YYZ s "f1" g1 a1 n1 t1 ->YYZ s "f2" g2 a2 n2 t2 ->YYZ s "f3" g3 a3 n3 t3 ->
evaluate(Ylj6,s)=(None,u) ->u=s/\g0=n2w 0/\g1=n2w 0/\g2=n2w 0/\g3=n2w 0.
Proof.
intros C F0 F1 F2 F3 E.
change Ylj6 with(panLang.If(Cmp asm.NotEqual(Op asm.Or[RField 0(Var Local(strlit "f0"));RField 0(Var Local(strlit "f1"));RField 0(Var Local(strlit "f2"));RField 0(Var Local(strlit "f3"))])(panLang.Const(n2w 0)))
(panLang.Call(Some(None,None))(strlit "mpt_fail")[panLang.Const(n2w 20)])panLang.Skip:prog 64)in E.
destruct(YeVQ _ _ _ _ C E)as(-> &G);split;[reflexivity|].
unfold YYZ in*;cbn[eval extra.OPT_MMAP]in G;rewrite F0,F1,F2,F3 in G.
change(Some(ValWord(if negb(bool_decide(word_or g0(word_or g1(word_or g2(word_or g3(n2w 0))))=n2w 0))then n2w 1 else n2w 0))=Some(ValWord(n2w 0:word 64)))in G.
assert(Z:(if negb(bool_decide(word_or g0(word_or g1(word_or g2(word_or g3(n2w 0))))=n2w 0))then n2w 1 else n2w 0:word 64)=n2w 0)
by exact(f_equal(fun v:option(panSem.v 64)=>match v with Some(panSem.Val(Word w))=>w|_=>n2w 0 end)G).
apply YljW in Z.
apply YaSh in Z as(Z0&Z);apply YaSh in Z as(Z1&Z);apply YaSh in Z as(Z2&Z);apply YaSh in Z as(Z3&_);auto.
Qed.
Lemma YljY {F}(s t:state 64 F)off f absent c g a n x:code s=Yi ->YYZ s f g a n x ->
evaluate(YgHi off(strlit f)absent c,s)=(None,t) ->w2n n<=32.
Proof.
intros C Fd E;unfold YgHi in E;rewrite evaluate_eqn in E;cbn[evaluate_body]in E.
destruct(eval s _)as[[[w]| |]|]eqn:G;try discriminate E.
assert(Vn:eval s(RField 2(Var Local(strlit f)))=Some(ValWord n))by(cbn[eval];rewrite Fd;reflexivity).
assert(G1:w=if bool_decide(n=n2w 0)then n2w 1 else n2w 0).
{ cbn[eval]in G,Vn;rewrite Vn in G;change(Some(ValWord(if bool_decide(n=n2w 0)then n2w 1 else n2w 0))=Some(ValWord w))in G.
exact(eq_sym(f_equal(fun v:option(panSem.v 64)=>match v with Some(panSem.Val(Word w))=>w|_=>w end)G)). }
destruct(bool_decide(n=n2w 0))eqn:Z;[apply bool_decide_spec in Z;subst n;vm_compute;discriminate|subst w].
change(negb(bool_decide((n2w 0:word 64)=n2w 0)))with(negb(bool_decide((n2w 0:word 64)=n2w 0)))in E;rewrite(proj2(bool_decide_spec _)eq_refl)in E;cbn[negb]in E.
rewrite evaluate_eqn in E;cbn[evaluate_body]in E;rewrite fix_clock_evaluate in E.
match type of E with context[evaluate(?q,s)]=>destruct(evaluate(q,s))as[[r|]u]eqn:Q end;[discriminate E|].
destruct(YeVQ _ _ _ _ C Q)as(_&G2).
cbn[eval]in G2,Vn;rewrite Vn in G2;change(Some(ValWord(if negb(bool_decide(n=n2w 32))then n2w 1 else n2w 0))=Some(ValWord(n2w 0:word 64)))in G2.
destruct(bool_decide(n=n2w 32))eqn:Y;[apply bool_decide_spec in Y;subst n;vm_compute;discriminate|].
pose proof(f_equal(fun v:option(panSem.v 64)=>match v with Some(panSem.Val(Word w))=>w2n w|_=>0 end)G2)as Bad;vm_compute in Bad;discriminate Bad.
Qed.
Definition YljZ:=map strlit["f1";"f2";"f3"].
Example to_f1:prefix_target(starts "f1")YljZ(part "f0")=Some(part "f1").
Proof. vm_compute;reflexivity. Qed.
Example to_f2:prefix_target YgHl(map strlit["f2";"f3"])(part "f1")=Some YgHk.
Proof. vm_compute;reflexivity. Qed.
Example guard_ends:falls_through Ylj6=true/\falls_through(YlhP "f0" 8[panLang.Const(n2w 21)])=true/\falls_through(YlhP "f1" 32[panLang.Const(n2w 22)])=true.
Proof. vm_compute;repeat split. Qed.
Lemma Ylja {F}(s:state 64 F)f cap g a n x:YYZ s f g a n x ->length_ok f cap s ->w2n n<=cap.
Proof. intros Fd Ok;apply Ok;unfold YlhO;cbn[eval];rewrite Fd;reflexivity. Qed.
Theorem Yljb {F}(s t:state 64 F)out g0 a0 n0 t0 g1 a1 n1 t1 g2 a2 n2 t2 g3 a3 n3 t3:mapped s ->
YYZ s "f0" g0 a0 n0 t0 ->YYZ s "f1" g1 a1 n1 t1 ->YYZ s "f2" g2 a2 n2 t2 ->YYZ s "f3" g3 a3 n3 t3 ->
evaluate(YgHe,s)=(Some(panSem.Return out),t) ->
(g0=n2w 0/\g1=n2w 0/\g2=n2w 0/\g3=n2w 0) /\w2n n0<=8/\w2n n1<=32/\w2n n2<=32/\w2n n3<=32.
Proof.
intros M F0 F1 F2 F3 E;destruct guard_ends as(E0&E1&E2);rewrite rest_shape in E.
destruct(YaD _ _ _ _ _ E0 E)as(u&Gd&Part0).
destruct(YljX _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _(proj1 M)F0 F1 F2 F3 Gd)as(-> &Tags);split;[exact Tags|].
pose proof Part0 as Sites;rewrite Y7E in Sites.
destruct(YaD _ _ _ _ _ E1 Sites)as(u&L0&_).
destruct(Ykcl "f0" 8 _ s u ltac:(reflexivity)M L0)as(-> &Ok0).
split;[exact(Ylja _ _ _ _ _ _ _ F0 Ok0)|].
destruct(YgF _ _ _ _ to_f1 _ _ _ _ _(reached_root _ s)Part0)as(v&last&_&Rv&Kv&Part1).
pose proof(QdTz.path_mapped _ _ _ _ M Rv)as Mv.
assert(V1:YYZ v "f1" g1 a1 n1 t1)by(unfold YYZ;rewrite Kv;[exact F1|cbn;auto]).
assert(V2:YYZ v "f2" g2 a2 n2 t2)by(unfold YYZ;rewrite Kv;[exact F2|cbn;auto]).
assert(V3:YYZ v "f3" g3 a3 n3 t3)by(unfold YYZ;rewrite Kv;[exact F3|cbn;auto]).
pose proof Part1 as Sites1;rewrite balance_shape in Sites1.
destruct(YaD _ _ _ _ _ E2 Sites1)as(u&L1&_).
destruct(Ykcl "f1" 32 _ v u ltac:(reflexivity)Mv L1)as(-> &Ok1).
split;[exact(Ylja _ _ _ _ _ _ _ V1 Ok1)|].
destruct(YgF _ _ _ _ to_f2 _ _ _ _ _(reached_root _ v)Part1)as(z&lz&_&Rz&Kz&Tail).
pose proof(QdTz.path_mapped _ _ _ _ Mv Rz)as Mz.
assert(Z2:YYZ z "f2" g2 a2 n2 t2)by(unfold YYZ;rewrite Kz;[exact V2|cbn;auto]).
assert(Z3:YYZ z "f3" g3 a3 n3 t3)by(unfold YYZ;rewrite Kz;[exact V3|cbn;auto]).
unfold YgHk in Tail.
destruct(YaD(YgHi 40(strlit "f2")(strlit "empty_trie_root")23)_ _ _ _ eq_refl Tail)as(x&D2&Rest).
destruct(YaD(YgHi 48(strlit "f3")(strlit "empty_code_hash")24)_ _ _ _ eq_refl Rest)as(y&D3&_).
split;[exact(YljY _ _ _ _ _ _ _ _ _ _(proj1 Mz)Z2 D2)|].
pose proof(YQ _ _ _ _ D2 Mz)as Mx.
refine(YljY x _ _ _ _ _ g3 a3 n3 t3(proj1 Mx)_ D3).
unfold YYZ;rewrite(QaP.Ybk(strlit "f3")(YgHi 40(strlit "f2")(strlit "empty_trie_root")23)eq_refl _ _ _ D2 Logic.I);exact Z3.
Qed.
End Qdp2.

Module Qdp3.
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
Import Qa0b Qa0a QaWG QaWC Qwl Qa7g Qhq QrC QAq Qo9 Qyp Qa1C Qav Qae QQ QN QT QaZ Qaw QU QaD Qay QU5 QaP QbSb.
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
Import QaWF Qhq Qa7g QfU Qwl Q3M QrC Qay QKJ QU5 Qav Qae QQ QU Qaw QaZ QaP QN QT QdU QDP.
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
Import Qa0a Qwl QQ QY QcX QU Qhm QbSc QaWC QbSd QfU Q3M Qa0e QaE Qc7 Qat Quy QwI QeX QcK QaB QEI QdZP Qdoy Qdoz Qdp0 Qdp1 Qdnn QdoL Qdox Qdp2.
Open Scope N_scope.
Local Opaque evaluate Yi source_work.
 
Lemma Yljc {F}g args tail(s t:state 64 F)out k:code s=Yi ->
evaluate(Seq(panLang.If g(panLang.Call(Some(None,None))(strlit "mpt_fail")args)panLang.Skip)tail,s)=(Some(panSem.Return out),t) ->
source_work YI(Seq(panLang.If g(panLang.Call(Some(None,None))(strlit "mpt_fail")args)panLang.Skip)tail)s=Some k ->
exists h,eval s g=Some(ValWord(n2w 0)) /\evaluate(tail,s)=(Some(panSem.Return out),t) /\source_work YI tail s=Some h/\k=3+operand_steps g+h.
Proof.
intros C E W.
destruct(YaaS _ _ _ _ _ _(fun a b v=>Yio _(eq_refl:falls_through(panLang.If g(panLang.Call(Some(None,None))(strlit "mpt_fail")args)panLang.Skip)=true)_ _ _)E W)as(u&j&h&G&J&Tail&H& ->).
destruct(YeVQ _ _ _ _ C G)as(-> &Z);exists h;split;[exact Z|split;[exact Tail|split;[exact H|]]].
rewrite Ybb in J;cbn[work_layer]in J;rewrite Z in J;cbn[ValWord]in J;rewrite(proj2(bool_decide_spec _)eq_refl)in J;cbn[negb]in J.
first[apply(Yliw _(1+0))in J|apply(Yliw _ 1)in J];rewrite J;unfold YI;lia.
Qed.
Lemma Yljd {F}cost dst f args tail(s t:state 64 F)out k:code s=Yi ->
evaluate(Seq(Yafm cost dst f args)tail,s)=(Some(panSem.Return out),t) ->
source_work YI(Seq(Yafm cost dst f args)tail)s=Some k ->
exists vs pc ls rt v z j h,extra.OPT_MMAP(eval s)args=Some vs/\lookup_code Yi f vs=Some(pc,(ls,rt)) /\
evaluate(pc,set_locals ls(dec_clock s))=(Some(panSem.Return v),z) /\source_work YI pc(set_locals ls(dec_clock s))=Some j/\
evaluate(tail,set_var dst v(set_locals(locals s)z))=(Some(panSem.Return out),t) /\
source_work YI tail(set_var dst v(set_locals(locals s)z))=Some h/\k=1+(YI(Yafm cost dst f args)+j+h).
Proof.
intros C E W;rewrite Ybb in W;cbn[work_layer]in W.
rewrite evaluate_eqn in E;cbn[evaluate_body]in E;rewrite fix_clock_evaluate in E.
destruct(evaluate(Yafm cost dst f args,s))as[r u]eqn:Q;rewrite<-!Ybb in W.
destruct(YaN YI(Yafm cost dst f args)s)as[a A];rewrite A in W.
unfold Yafm in Q,A;rewrite evaluate_eqn in Q;cbn[evaluate_body]in Q.
rewrite Ybb in A;cbn[work_layer]in A;unfold Yih in A.
match type of A with YjB ?g _=_=>change g with(YI(Yafm cost dst f args))in A end.
destruct(extra.OPT_MMAP _ _)as[vs|]eqn:Args;[|injection Q as<- <-;discriminate E].
rewrite C in Q,A;destruct(lookup_code _ _ _)as[[pc[ls rt]]|]eqn:L;[|injection Q as<- <-;discriminate E].
destruct(clock s=?0);[injection Q as<- <-;discriminate E|];rewrite ?fix_clock_evaluate in Q.
destruct(evaluate(pc,_))as[res z]eqn:R;rewrite<-?Ybb in A.
destruct(YaN YI pc(set_locals ls(dec_clock s)))as[j J];rewrite J in A.
destruct res as[[ | | | |v|tg v|ff]|];try solve[injection Q as<- <-;discriminate E].
- destruct(negb _);[injection Q as<- <-;discriminate E|];destruct(is_valid_value _ _ _ _);[|injection Q as<- <-;discriminate E].
injection Q as<- <-;match type of W with context[source_work YI tail ?x]=>destruct(YaN YI tail x)as[h H];rewrite H in W end.
exists vs,pc,ls,rt,v,z,j,h;split;[reflexivity|split;[exact L|split;[exact R|split;[exact J|split;[exact E|split;[exact H|]]]]]].
apply(Yliw _(j+0))in A;apply(Yliw 1(a+h))in W;rewrite W,A;lia.
- exfalso;destruct(bool_decide _);[destruct(FLOOKUP _ _)|];try solve[injection Q as<- <-;discriminate E].
destruct(_&&_)%bool;[|injection Q as<- <-;discriminate E].
destruct r as[r|];[injection E as ->_|];match type of Q with evaluate(_,?x)=_=>exact(Y5A x _ _ _(eq_trans(evaluate_code_invariant _ _ _ _ R)C)Q I)end.
Qed.
Lemma Ylje {F}(s t:state 64 F)hi hi':hi'<=hi ->YOT s t hi ->YOT s t hi'.
Proof. intros Le(A&B&Mm);split;[exact A|split;[exact B|intros a In;apply Mm;lia]]. Qed.
Lemma below_trans {F}(s t u:state 64 F)hi:YOT s t hi ->YOT t u hi ->YOT s u hi.
Proof. intros(A&B&Mm)(A1&B1&M1);split;[congruence|split;[congruence|intros a In;rewrite M1,Mm by exact In;reflexivity]]. Qed.
Lemma Yljf {F}(orig s t:state 64 F)name i tail hp fp sp arr src len enc hi out k:
mapped s ->YaL s hp fp sp ->YbI hp fp sp ->Ya s(strlit "arr")arr ->
name<>strlit "arr" ->i<4 ->w2n arr+64<=w2n hp ->hi<=w2n arr ->YOT orig s hi ->
descriptor s arr(n2w i)src len ->YaBJ orig src enc len ->w2n src+YaBL enc<=hi ->
evaluate(YgHc name i tail,s)=(Some(panSem.Return out),t) ->
source_work YI(YgHc name i tail)s=Some k ->
exists(entry last:state 64 F)g a n x h,mapped entry/\YaL entry hp fp sp/\Ya entry(strlit "arr")arr/\YOT s entry(w2n hp) /\
FLOOKUP(locals entry)name=Some(panSem.RStruct[ValWord g;ValWord a;ValWord n;ValWord x]) /\
(forall key,key<>name ->FLOOKUP(locals entry)key=FLOOKUP(locals s)key) /\
(g=n2w 0 ->w2n n<=55 ->w2n len<=1+w2n n) /\
evaluate(tail,entry)=(Some(panSem.Return out),last) /\source_work YI tail entry=Some h/\k<=1040+YljF g n+h.
Proof.
intros Map Arena Ord A AN Index Span Low Old Desc Obs Fits Run W.
destruct(YaZE _ _ _ _ _ _ _ _ _ Run W)as(vs&b&ls&sh&v&mid&last&j&h&Args&Look&Exec&J&Next&H& ->).
destruct Desc as(Ptr&Len);destruct(YcnV s(strlit "arr")arr i A)as(P&L).
unfold YcnU in Args;cbn[extra.OPT_MMAP]in Args.
destruct(eval s(panLang.Load One(YcnT(strlit "arr")i 0)))as[p0|]eqn:R in Args;[|discriminate].
destruct(eval s(panLang.Load One(YcnT(strlit "arr")i 8)))as[q0|]eqn:S in Args;[injection Args as<-|discriminate].
destruct(Yg0 _ _ _ R)as(p& ->);destruct(Yg0 _ _ _ S)as(n& ->).
pose proof(Ymk _ _ _ _ P R)as Wp;rewrite Ptr in Wp;injection Wp as<-.
pose proof(Ymk _ _ _ _ L S)as Wn;rewrite Len in Wn;injection Wn as<-.
rewrite(proj1 Map)in Look;pose proof Look as Known.
unfold lookup_code in Known;rewrite Qdp1.item_known in Known;destruct(_&&_)%bool in Known;[injection Known as<- <- <-|discriminate Known].
match type of Exec with evaluate(_,?x)=_=>set(en:=x)in*end.
pose proof(run_paid F _ _ _ _ _ en mid[ValWord src;ValWord len]v j
(fun v k=>exists f a n x,v=panSem.RStruct[ValWord f;ValWord a;ValWord n;ValWord x] /\k<=1000+YljF f n)
(YljK F)Qdp1.item_known Map eq_refl eq_refl(fun w=>conj(fun _=>I)(fun f a n x w' k Hk=>ex_intro _ f(ex_intro _ a(ex_intro _ n(ex_intro _ x(conj eq_refl Hk))))))Exec J)as(g&a&n&x&Result&Jb).
assert(Pre:QrC.framed s en hp fp sp).
{ exact(conj Map(conj Ord(conj Arena(conj(conj eq_refl(conj eq_refl(fun a H=>eq_refl)))(fun a H=>eq_refl))))). }
pose proof(YXr _ _ _ _ Look s en mid hp fp sp v Pre Exec)as(M&_&Pm&Below&_).
match type of Next with evaluate(_,?x)=_=>set(entry:=x)in*end.
exists entry,last,g,a,n,x,h;split;[exact M|split;[exact Pm|split;[|split;[|split;[|split;[|split;[|split;[exact Next|split;[exact H|]]]]]]]]].
- unfold entry,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide(name=strlit "arr"));[contradiction|exact A].
- apply(Ylje _ _(w2n fp));[destruct Ord as(_&Up&Lw&_);lia|exact Below].
- unfold entry;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE,Result;destruct(decide(name=name));[reflexivity|contradiction].
- intros key Other;unfold entry;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide(name=key));congruence.
- intros Tag Small;refine(YljV en mid src enc len g a n x v(proj1 Map)_ _ Exec Result Tag Small).
+unfold en,Ya;cbn[set_locals locals];change(FLOOKUP(FEMPTY|+ (strlit "p",ValWord src) |+ (strlit "len",ValWord len))(strlit "p")=Some(ValWord src));rewrite !FLOOKUP_UPDATE;reflexivity.
+refine(YaBO orig en hi src enc len Old _ Fits Obs);pose proof(w2n_lt arr);lia.
- assert(Steps:YI(YgHc name i tail)<=40)by(unfold YgHc,YcnU,YcnT;cbn;lia).
unfold YgHc in Steps;lia.
Qed.
Lemma Yljg {F}(orig t:state 64 F)arr p size:laid orig t arr p size 0 0 4 ->exists l0 l1 l2 l3 e0 e1 e2 e3,
let o1:=0+w2n l0 in let o2:=o1+w2n l1 in let o3:=o2+w2n l2 in o3+w2n l3=size/\
(descriptor t arr(n2w 0)(p+n2w 0)%w l0/\YaBJ orig(p+n2w 0)%w e0 l0/\0+YaBL e0<=size) /\
(descriptor t arr(n2w 1)(p+n2w o1)%w l1/\YaBJ orig(p+n2w o1)%w e1 l1/\o1+YaBL e1<=size) /\
(descriptor t arr(n2w 2)(p+n2w o2)%w l2/\YaBJ orig(p+n2w o2)%w e2 l2/\o2+YaBL e2<=size) /\
(descriptor t arr(n2w 3)(p+n2w o3)%w l3/\YaBJ orig(p+n2w o3)%w e3 l3/\o3+YaBL e3<=size).
Proof.
intro H.
inversion H as[|i0 f0 l0 e0 m0 D0 O0 H0 P0 B0 T0];subst.
inversion T0 as[|i1 f1 l1 e1 m1 D1 O1 H1 P1 B1 T1];subst.
inversion T1 as[|i2 f2 l2 e2 m2 D2 O2 H2 P2 B2 T2];subst.
inversion T2 as[|i3 f3 l3 e3 m3 D3 O3 H3 P3 B3 T3];subst.
inversion T3;subst.
exists l0,l1,l2,l3,e0,e1,e2,e3;cbv zeta;split;[congruence|].
repeat split;try eassumption;first[exact(proj1 D0)|exact(proj2 D0)|exact(proj1 D1)|exact(proj2 D1)|exact(proj1 D2)|exact(proj2 D2)|exact(proj1 D3)|exact(proj2 D3)].
Qed.
End Qdp3.

Module Qdp4.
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
Import Qa0b Qa0a QaWG QaWC Qwl Qa7g Qhq QrC QAq Qo9 Qyp Qa1C Qav Qae QQ QN QT QaZ Qaw QU QaD Qay QU5 QaP QbSb.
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
Import QaWF Qhq Qa7g QfU Qwl Q3M QrC Qay QKJ QU5 Qav Qae QQ QU Qaw QaZ QaP QN QT QdU QDP.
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
Import Qa0a Qwl QQ QY QcX QU Qhm QbSc QaWC QbSd QfU Q3M Qa0e QaE Qc7 Qat Quy QwI QeX QcK QaB QEI QdZP Qdoy Qdoz Qdp0 Qdp1 Qdnn QdoL Qdox Qdp2 Qdp3.
Open Scope N_scope.
Local Opaque evaluate Yi source_work.
 
Definition Yljh:prog 64:=Dec(strlit "arr")One(RField 0(Var Local(strlit "sl")))YgHa.
Definition Ylji(e:exp 64)n q:prog 64:=Seq(panLang.If(Cmp asm.NotEqual e(panLang.Const(n2w n)))(panLang.Call(Some(None,None))(strlit "mpt_fail")[panLang.Const(n2w 20)])panLang.Skip)q.
Definition Yljj:list(exp 64):=[RField 1(Var Local(strlit "it"));RField 2(Var Local(strlit "it"))].
Definition quad:=Comb[One;One;One;One].
Definition zeros:exp 64:=panLang.RStruct[panLang.Const(n2w 0);panLang.Const(n2w 0);panLang.Const(n2w 0);panLang.Const(n2w 0)].
Example leaf_shape:leaf_body=Dec(strlit "it")quad zeros(Dec(strlit "e")One(panLang.Const(n2w 0))
(Seq(Yafm 20(strlit "it")(strlit "rlp_decode_fully")[Var Local(strlit "p");Var Local(strlit "n")])
(Ylji(RField 0(Var Local(strlit "it")))1(DecCall(strlit "sl")(Comb[One;One])(strlit "rlp_list_to_slices")Yljj(Ylji(RField 1(Var Local(strlit "sl")))4 Yljh))))).
Proof. vm_compute;reflexivity. Qed.
Example fields_shape:YgHa=YgHc(strlit "f0")0(YgHc(strlit "f1")1(YgHc(strlit "f2")2(YgHc(strlit "f3")3 YgHe))).
Proof. vm_compute;reflexivity. Qed.
Lemma Yljk f n:YljF f n<=count_steps(w2n n).
Proof. unfold YljF;destruct(decide _);lia. Qed.
Lemma Yljl {F}(s u:state 64 F)arr i src len fence:i<4 ->w2n arr+64<=fence ->fence<=dimword 64 ->YOT s u fence ->descriptor s arr(n2w i)src len ->descriptor u arr(n2w i)src len.
Proof.
intros I Room Cap(_&_&Keep)(A&B);destruct(Ylj8 arr i ltac:(lia))as(V1&V2).
split;rewrite Keep;try assumption;lia.
Qed.
Lemma Yljm n0 n1 n2 n3 l0 l1 l2 l3 size:n0<=8 ->n1<=32 ->n2<=32 ->n3<=32 ->l0<=1+n0 ->l1<=1+n1 ->l2<=1+n2 ->l3<=1+n3 ->0+l0+l1+l2+l3=size ->size<=108.
Proof. lia. Qed.
Definition Yljn:N:=4*1040+Ylj7.
 
Theorem Yljo {F}(orig s t:state 64 F)hp fp sp arr(p size:word 64)hi out k:
mapped s ->YaL s hp fp sp ->YbI hp fp sp ->Ya s(strlit "arr")arr ->w2n arr+64<=w2n hp ->
w2n p+w2n size<=hi ->hi<=w2n arr ->YOT orig s hi ->laid orig s arr p(w2n size)0 0 4 ->
evaluate(YgHa,s)=(Some(panSem.Return out),t) ->source_work YI YgHa s=Some k ->
w2n size<=108/\k<=Yljn.
Proof.
intros M0 A0 Ord R0 Room Hi Low U0 Laid E0 W0.
destruct(Yljg _ _ _ _ _ Laid)as(l0&l1&l2&l3&e0&e1&e2&e3&Sum& (D0&O0&H0) & (D1&O1&H1) & (D2&O2&H2) & (D3&O3&H3));cbv zeta in*.
pose proof(w2n_lt arr)as Ar;pose proof(w2n_lt hp)as Hr.
assert(At:forall o,o<=w2n size ->w2n(p+n2w o)%w=w2n p+o)by(intros o Le;unfold word_add;rewrite !w2n_n2w,(N.mod_small o),N.mod_small by lia;reflexivity).
assert(Hh:hi<=w2n hp)by lia;assert(Hc:w2n hp<=dimword 64)by lia.
rewrite fields_shape in E0,W0.
destruct(Yljf orig s t(strlit "f0")0 _ hp fp sp arr _ l0 e0 hi out k M0 A0 Ord R0 ltac:(discriminate)ltac:(lia)Room Low U0 D0 O0 ltac:(rewrite At by lia;lia)E0 W0)
as(s1&r1&g0&a0&n0&x0&h1&M1&A1&R1&K1&F0&L1&B0&E1&W1&C0).
pose proof(below_trans _ _ _ _ U0(Ylje _ _ _ hi Hh K1))as U1.
destruct(Yljf orig s1 r1(strlit "f1")1 _ hp fp sp arr _ l1 e1 hi out h1 M1 A1 Ord R1 ltac:(discriminate)ltac:(lia)Room Low U1(Yljl _ _ _ 1 _ _ _ ltac:(lia)Room Hc K1 D1)O1 ltac:(rewrite At by lia;lia)E1 W1)
as(s2&r2&g1&a1&n1&x1&h2&M2&A2&R2&K2&F1&L2&B1&E2&W2&C1).
pose proof(below_trans _ _ _ _ K1 K2)as J2;pose proof(below_trans _ _ _ _ U1(Ylje _ _ _ hi Hh K2))as U2.
destruct(Yljf orig s2 r2(strlit "f2")2 _ hp fp sp arr _ l2 e2 hi out h2 M2 A2 Ord R2 ltac:(discriminate)ltac:(lia)Room Low U2(Yljl _ _ _ 2 _ _ _ ltac:(lia)Room Hc J2 D2)O2 ltac:(rewrite At by lia;lia)E2 W2)
as(s3&r3&g2&a2&n2&x2&h3&M3&A3&R3&K3&F2&L3&B2&E3&W3&C2).
pose proof(below_trans _ _ _ _ J2 K3)as J3;pose proof(below_trans _ _ _ _ U2(Ylje _ _ _ hi Hh K3))as U3.
destruct(Yljf orig s3 r3(strlit "f3")3 _ hp fp sp arr _ l3 e3 hi out h3 M3 A3 Ord R3 ltac:(discriminate)ltac:(lia)Room Low U3(Yljl _ _ _ 3 _ _ _ ltac:(lia)Room Hc J3 D3)O3 ltac:(rewrite At by lia;lia)E3 W3)
as(s4&r4&g3&a3&n3&x3&h4&M4&A4&R4&K4&F3&L4&B3&E4&W4&C3).
assert(V0:YYZ s4 "f0" g0 a0 n0 x0)by(unfold YYZ;rewrite L4,L3,L2 by discriminate;exact F0).
assert(V1:YYZ s4 "f1" g1 a1 n1 x1)by(unfold YYZ;rewrite L4,L3 by discriminate;exact F1).
assert(V2:YYZ s4 "f2" g2 a2 n2 x2)by(unfold YYZ;rewrite L4 by discriminate;exact F2).
destruct(Yljb _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ M4 V0 V1 V2 F3 E4)as((G0&G1&G2&G3) &S0&S1&S2&S3).
pose proof(rest_price s4 M4 _ _ _ E4 ltac:(discriminate)W4)as Last.
rewrite G0,YljI in C0;rewrite G1,YljI in C1;rewrite G2,YljI in C2;rewrite G3,YljI in C3.
split;[refine(Yljm _ _ _ _ _ _ _ _ _ S0 S1 S2 S3(B0 G0 _)(B1 G1 _)(B2 G2 _)(B3 G3 _)Sum);lia|unfold Yljn;lia].
Qed.
Lemma Yljp(a b c d a' b' c' d':word 64):panSem.RStruct[ValWord a;ValWord b;ValWord c;ValWord d]=panSem.RStruct[ValWord a';ValWord b';ValWord c';ValWord d'] ->a=a' /\c=c'.
Proof. intros[= -> -> -> ->];auto. Qed.
Lemma Yljq(a b a' b':word 64):panSem.RStruct[ValWord a;ValWord b]=panSem.RStruct[ValWord a';ValWord b'] ->b=b'.
Proof. intros[= -> ->];auto. Qed.
Definition Yljr:N:=Eval vm_compute in 200+(1100+count_steps 108)+(1000+count_steps 108+540*4)+Yljn.
Print Yljr.
Lemma Yljs j1 j2 j3 size c:j1<=1100+count_steps size ->j2<=1000+count_steps size+540*4 ->j3<=Yljn ->size<=108 ->c<=200 ->c+j1+j2+j3<=Yljr.
Proof.
intros A B D E G;change Yljr with(200+(1100+count_steps 108)+(1000+count_steps 108+540*4)+Yljn).
unfold count_steps,count_base,count_rate in*;lia.
Qed.
Theorem Yljt {F}(s t:state 64 F)hp fp sp ptr rem out k:
mapped s ->YaL s hp fp sp ->YbI hp fp sp ->Ya s(strlit "p")ptr ->Ya s(strlit "n")rem ->w2n ptr+w2n rem<=w2n hp ->
evaluate(leaf_body,s)=(Some(panSem.Return out),t) ->source_work YI leaf_body s=Some k ->k<=Yljr.
Proof.
intros Map Arena Ord P N Bound Run W;rewrite leaf_shape in Run,W.
destruct(YaaJ _ _ _ _ _ _ _ _ Run W)as(it&z1&w1&_&Run1&W1& ->).
destruct(YaaJ _ _ _ _ _ _ _ _ Run1 W1)as(er&z2&w2&_&Run2&W2& ->).
lazymatch type of Run2 with evaluate(_,?x)=_=>set(start:=x)in*end.
destruct(Yljd _ _ _ _ _ _ _ _ _(proj1 Map:code start=Yi)Run2 W2)as(vs&pc&ls&sh&value&parsed&j1&w3&Args&Look&Parse&J1&Run3&W3& ->).
assert(Vs:vs=[ValWord ptr;ValWord rem]).
{ unfold start in Args;cbn[eval extra.OPT_MMAP set_var set_locals locals]in Args;rewrite !FLOOKUP_UPDATE in Args.
unfold Ya in P,N;change(extra.OPT_MMAP(fun x=>x)[FLOOKUP(locals s)(strlit "p");FLOOKUP(locals s)(strlit "n")]=Some vs)in Args.
rewrite P,N in Args;injection Args as<-;reflexivity. }
subst vs;set(entry0:=set_locals ls(dec_clock start))in Parse,J1.
assert(Was:QrC.framed s entry0 hp fp sp).
{ exact(conj Map(conj Ord(conj Arena(conj(conj eq_refl(conj eq_refl(fun a H=>eq_refl)))(fun a H=>eq_refl))))). }
pose proof(YaHW _ _ _ _ Look s entry0 parsed hp fp sp value Was Parse)as(Mp&_&Hp&_).
destruct(YaAu ptr rem value(YaAt ptr rem pc ls sh(dec_clock start)parsed value Map Look Parse)
ltac:(pose proof(w2n_lt hp);lia))as(tag&data&size&Shape&Lower&End).
pose proof Look as Known;unfold lookup_code in Known;rewrite YljL in Known;destruct(_&&_)%bool in Known;[injection Known as<- <- <-|discriminate Known].
pose proof(run_paid F _ _ _ _ _ entry0 parsed[ValWord ptr;ValWord rem]value j1
(fun v k=>exists f a n x,v=panSem.RStruct[ValWord f;ValWord a;ValWord n;ValWord x] /\k<=1100+YljF f n)
(YljN F)YljL Map eq_refl eq_refl(fun w=>conj(fun _=>I)(fun f a n x w' k Hk=>ex_intro _ f(ex_intro _ a(ex_intro _ n(ex_intro _ x(conj eq_refl Hk))))))Parse J1)as(f0&a0&n0&x0&Result&Jb).
rewrite Shape in Result;destruct(Yljp _ _ _ _ _ _ _ _ Result)as(<- & <-).
pose proof(Yljk tag size)as Lp;subst value.
set(before:=set_var(strlit "it")_(set_locals(locals start)parsed))in Run3,W3.
destruct(Yljc _ _ _ before _ _ _(proj1 Mp)Run3 W3)as(w4&_&Run4&W4& ->).
destruct(YaZE _ _ _ _ _ _ _ _ _ Run4 W4)as(vs&b&l&rt&rv&sliced&q&j2&w5&A&Lookup&Slice&J2&Run5&W5& ->).
unfold Yljj in A;cbn[extra.OPT_MMAP eval before set_var set_locals locals]in A;rewrite !FLOOKUP_UPDATE in A.
change(Some[ValWord data;ValWord size]=Some vs)in A;injection A as<-.
change(code before)with(code parsed)in Lookup;rewrite(proj1 Mp)in Lookup.
pose proof Lookup as Known;unfold lookup_code in Known;rewrite YljO in Known;destruct(_&&_)%bool in Known;[injection Known as<- <- <-|discriminate Known].
lazymatch type of Slice with evaluate(_,?x)=_=>set(entry:=x)in*end.
pose proof(run_paid F _ _ _ _ _ entry sliced[ValWord data;ValWord size]rv j2
(fun v k=>exists a n,v=panSem.RStruct[ValWord a;ValWord n] /\k<=1000+count_steps(w2n size)+540*w2n n)
(YljP F)YljO Mp eq_refl eq_refl(fun w=>conj(fun _=>I)(fun a n w' k Hk=>ex_intro _ a(ex_intro _ n(conj eq_refl Hk))))Slice J2)as(a1&n1&Result1&Jc).
assert(Ptr:Ya entry(strlit "p")data).
{ change(FLOOKUP(FEMPTY|+ (strlit "p",ValWord data) |+ (strlit "len",ValWord size))(strlit "p")=Some(ValWord data));rewrite !FLOOKUP_UPDATE;reflexivity. }
assert(Len:Ya entry(strlit "len")size).
{ change(FLOOKUP(FEMPTY|+ (strlit "p",ValWord data) |+ (strlit "len",ValWord size))(strlit "len")=Some(ValWord size));rewrite FLOOKUP_UPDATE;reflexivity. }
assert(Fits:w2n data+w2n size<=w2n hp)by lia.
destruct(YljC entry sliced hp fp sp data size rv Mp Hp Ord Ptr Len Fits Slice)as(count&m&Rv&Cm&Laid&Kept).
destruct(YbBF entry sliced hp fp sp _ Mp Hp Ord Slice)as(other&Eq&_&Frame).
rewrite Rv in Eq,Result1;pose proof(Yljq _ _ _ _ Eq);subst other;pose proof(Yljq _ _ _ _ Result1);subst n1 rv.
set(after:=set_var(strlit "sl")_(set_locals(locals before)sliced))in Run5,W5.
pose proof(YQ _ _ _ _ Slice Mp)as Mc.
destruct(Yljc _ _ _ after _ _ _(proj1 Mc)Run5 W5)as(w6&Four&Run6&W6& ->).
cbn[eval after set_var set_locals locals]in Four;rewrite FLOOKUP_UPDATE in Four.
change(Some(ValWord(if negb(bool_decide(count=n2w 4))then n2w 1 else n2w 0))=Some(ValWord(n2w 0:word 64)))in Four.
destruct(bool_decide(count=n2w 4))eqn:Count;[apply bool_decide_spec in Count;subst count|discriminate Four].
destruct Frame as(Span&Ptr' &Ord' &_&_).
destruct(YaaJ _ _ _ _ _ _ _ _ Run6 W6)as(arr&finish&w7&V&Fields&W7& ->).
cbn[eval after set_var set_locals locals]in V;rewrite FLOOKUP_UPDATE in V.
change(Some(ValWord hp)=Some arr)in V;injection V as<-.
lazymatch type of Fields with evaluate(_,?x)=_=>set(en:=x)in*end.
assert(Ar:Ya en(strlit "arr")hp)by(unfold en,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity).
assert(m=4%nat)by(change(w2n(n2w 4:word 64))with 4 in Cm;lia);subst m.
destruct(Yljo(dec_clock entry)en finish(Yab hp(n2w(4*16)))fp sp hp data size(w2n data+w2n size)out w7 Mc Ptr' Ord' Ar Span(N.le_refl _)Fits Kept(YljB _ sliced en _ _ _ _ _ _ Laid eq_refl)Fields W7)as(Small&Cost).
change(w2n(n2w 4:word 64))with 4 in Jc.
refine(N.le_trans _ _ _ _(Yljs j1 j2 w7(w2n size)200 ltac:(lia)Jc Cost Small(N.le_refl _))).
clear;unfold YI,Yafm,Yljj,zeros;cbn[operand_steps List.fold_right];lia.
Qed.
End Qdp4.

Module Qdp5.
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
Import QG QjJ QjC Qis QyL QG1 QaE Qat Qqo QN QT QQ QJ Qaj Qei Qzl QsL Qob QIA QHq QGq Qb0 Qw8 Qmx QFi QHr Quc QhA QjQ QGA QsB QG0 Qod QmV Qbi Qbe QaL Qw9 QGl QG5 QHc QaX QnU QtR Qwc Qsj Qgq QcT QHw QcV QBB Qvv QHe Qcy Qof QGm Qba Qom Qi6 QGy Qam QjN Qn0 Qqf Qja Qav Qqs Qij QeM QeO Qlh Qo8 Qoq Qfm QJm QiJ QsD QLi Qa4 QsH QjS QeA Qc9 Qc7 Qaa.

Import QLp Qgk QNb QEA QMl QB5 QyV QJ Qaa QdoL QL5 QMr QJ0 QNz Qdnn QMR Qfm QkJ QFB.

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
Import Qc9 Qa4 Qg1 QU QaE Qc7 Qat Qc2 QT QN QQ QbW Qit Qp1 QhI QmH Qwf QxA.


Import QdLh QxA QdLB QaP QcV QbS Qqt Qav Qdow QdoL QdoM Qdox Qdp4.
Open Scope N_scope.
Local Opaque evaluate Yi source_work.
 
 
Fixpoint calm(p:prog 64):bool:=match p with
|panLang.Break|panLang.Continue=>false
|Seq a b|If _ a b=>calm a&&calm b
|Dec _ _ _ q|DecCall _ _ _ _ q|panLang.Call(Some(_,Some(_,(_,q))))_ _=>calm q
|_=>true end.
Definition jumps(r:option(panSem.result 64)):bool:=match r with Some panSem.Break|Some panSem.Continue=>true|_=>false end.
Lemma Ylju {F} e q:forall(s t:state 64 F)r,evaluate(While e q,s)=(r,t) ->jumps r=false.
Proof.
intro s;remember(clock s)as n eqn:C;revert s C;induction n as[n IH]using(well_founded_induction N.lt_wf_0);intros s C t r E;subst n.
rewrite evaluate_eqn in E;cbn[evaluate_body]in E;rewrite ?fix_clock_evaluate in E.
destruct(eval s e)as[[[w]|?|? ?]|];try(injection E as<- <-;reflexivity);destruct(negb _);[|injection E as<- <-;reflexivity].
destruct(clock s=?0)eqn:Z;[injection E as<- <-;reflexivity|apply N.eqb_neq in Z].
destruct(evaluate(q,dec_clock s))as[[o|]u]eqn:B;[destruct o|];try(injection E as<- <-;reflexivity);
pose proof(evaluate_clock _ _ _ _ B)as Le;cbn[clock dec_clock set_clock]in Le;exact(IH(clock u)ltac:(lia)u eq_refl t r E).
Qed.
Lemma Yljv {F}:forall p,calm p=true ->forall(s t:state 64 F)r,evaluate(p,s)=(r,t) ->jumps r=false.
Proof.
fix IH 1;intros p C s t r E;destruct p;try discriminate C;cbn[calm]in C;
try solve[exact(Ylju _ _ _ _ _ E)].
all:rewrite evaluate_eqn in E;cbn[evaluate_body]in E;rewrite ?fix_clock_evaluate in E.
all:try apply andb_true_iff in C as[C1 C2].
all:repeat match type of E with
|evaluate _=_=>eapply IH;[|exact E];assumption
|(let(_,_):=evaluate _ in _)=_=>let R:=fresh "R" in match type of E with context[evaluate ?x]=>destruct(evaluate x)as[[[ | | | |v|tg v|ff]|]u]eqn:R end;cbv beta iota zeta in E
|context[match evaluate ?x with _=>_ end]=>let R:=fresh "R" in destruct(evaluate x)as[[[ | | | |v|tg v|ff]|]u]eqn:R
|context[match ?x with _=>_ end]=>let R:=fresh "D" in destruct x eqn:R
end.
all:try solve[injection E as<- <-;first[reflexivity|eapply IH;[|eassumption];assumption]]. all:unfold sh_mem_load,sh_mem_store in E;repeat match type of E with context[match ?x with _=>_ end]=>destruct x end;injection E as<- <-;reflexivity.
Qed.
Fixpoint surely(p:prog 64):bool:=match p with panLang.Return _=>true|Seq a b=>surely a||surely b|Dec _ _ _ q|DecCall _ _ _ _ q=>surely q|_=>false end.
Lemma Yljw {F}:forall p,surely p=true ->forall(s t:state 64 F)r,evaluate(p,s)=(r,t) ->r<>None.
Proof.
fix IH 1;intros p C s t r E;destruct p;try discriminate C;cbn[surely]in C;
rewrite evaluate_eqn in E;cbn[evaluate_body]in E;rewrite ?fix_clock_evaluate in E.
all:repeat match type of E with
|evaluate _=_=>eapply IH;[|exact E];first[assumption|apply orb_true_iff in C as[C|C];[exfalso;eapply(IH _ C);[eassumption|reflexivity]|exact C]]
|context[match evaluate ?x with _=>_ end]=>let R:=fresh "R" in destruct(evaluate x)as[[[ | | | |v|tg v|ff]|]u]eqn:R
|context[match ?x with _=>_ end]=>let R:=fresh "D" in destruct x eqn:R
end.
all:try solve[injection E as<- <-;first[discriminate|eapply IH;[|eassumption];assumption]].
Qed.
Example leaf_exits:calm leaf_body=true/\surely leaf_body=true.
Proof. vm_compute;split;reflexivity. Qed.
Lemma Yljx {F}(s t:state 64 F)r:evaluate(leaf_body,s)=(r,t) ->ends r=true ->exists out,r=Some(panSem.Return out).
Proof.
intros E Ok;pose proof(Yljv _(proj1 leaf_exits)_ _ _ E)as J;pose proof(Yljw _(proj2 leaf_exits)_ _ _ E)as N0.
destruct r as[[]|];try discriminate Ok;try discriminate J;[eexists;reflexivity|contradiction].
Qed.
 
Definition Yljy {F}(u:state 64 F):Prop:=exists hp fp sp ptr rem,YaL u hp fp sp/\YbI hp fp sp/\
Ya u(strlit "p")ptr/\Ya u(strlit "n")rem/\w2n ptr+w2n rem<=w2n hp.
Definition Yljz:pair_price:=(Some Yljr,YlhY).
Lemma leaf_paid {F}(valid:prog 64 ->state 64 F ->Prop):(forall u,valid leaf_body u ->mapped u ->Yljy u) ->YliY valid leaf_body Yljz.
Proof.
intros Ready s V M r t k E Nt W;unfold within;destruct(ends r)eqn:Ok.
- destruct(Yljx s t r E Ok)as(out& ->);destruct(Ready s V M)as(hp&fp&sp&ptr&rem&A&O&P&N0&B).
exact(Yljt s t hp fp sp ptr rem out k M A O P N0 B E W).
- exact(Ylhe s r t k M E Nt W).
Qed.
Definition two_of(l:list(mlstring*pair_price))(f:mlstring):option pair_price:=
match List.find(fun x=>bool_decide(fst x=f))l with Some x=>Some(snd x)|None=>option_map(fun n=>(Some n,n))(over cached f)end.
Definition Ylk0 l p:pair_price:=match pair_quote(fun _=>None)(two_of l)(Yh p)with Some v=>v|None=>(None,0)end.
Definition Ylk1:=[(strlit "decode_account_from_leaf",Yljz)].
Definition Ylk2:pair_price:=Eval vm_compute in Ylk0 Ylk1 guestFn_ws_get_account_optional.
Definition Ylk3:=(strlit "ws_get_account_optional",Ylk2)::Ylk1.
Definition Ylk4:pair_price:=Eval vm_compute in Ylk0 Ylk3 guestFn_ws_storage_root_of.
Definition Ylk5:=(strlit "ws_storage_root_of",Ylk4)::Ylk3.
Definition Ylk6:pair_price:=Eval vm_compute in Ylk0 Ylk5 guestFn_cache_get_root.
Definition Ylk7:=(strlit "cache_get_root",Ylk6)::Ylk5.
Print Ylk2.
Print Ylk4.
Print Ylk6.
Print optional_cost.
Print root_cost.
Print cache_cost.
 
Lemma Ylk8 {F}(valid:prog 64 ->state 64 F ->Prop)l f args p sh v:pair_env valid(two_of l) ->FLOOKUP Yi f=Some(args,(p,sh)) ->YliY valid p v ->pair_env valid(two_of((f,v)::l)).
Proof.
intros E D B g args' q sh' w D' Q;unfold two_of in Q;cbn[List.find fst]in Q;destruct(bool_decide(f=g))eqn:G.
- apply bool_decide_spec in G;subst g;rewrite D in D';injection D' as<- <- <-;cbn[snd]in Q;injection Q as<-;exact B.
- exact(E _ _ _ _ _ D' Q).
Qed.
Lemma Ylk9 {F}(valid:prog 64 ->state 64 F ->Prop)l f d v:YliZ valid ->pair_env valid(two_of l) ->
FLOOKUP Yi f=Some(match FLOOKUP Yi f with Some(ps,_)=>ps|None=>[]end,(Yh d,One)) ->
pair_quote(fun _=>None)(two_of l)(Yh d)=Some v ->pair_env valid(two_of((f,v)::l)).
Proof.
intros Dn E D Q;refine(Ylk8 valid l f _ _ _ v E D(Ylir valid _ _ Dn E _ v _ Q)).
generalize(Yh d);fix IH 1;intros p;destruct p;cbn;auto.
repeat match goal with|-context[match ?x with _=>_ end]=>destruct x end;auto.
Qed.
Section Readers.
Context {F:Type}.
Variable root:prog 64.
Variable start:state 64 F.
Hypothesis Rows:YiY root start(over cached).
Hypothesis Ready:forall u,reached root start leaf_body u ->mapped u ->Yljy u.
Theorem YlkA:pair_env(reached root start)(two_of Ylk7).
Proof.
assert(E0:pair_env(reached root start)(two_of[])).
{ intros f args p sh v D Q;cbn in Q;destruct(over cached f)as[n|]eqn:L;[|discriminate Q];injection Q as<-;exact(Ylit root start p n(Rows _ _ _ _ _ D L)). }
assert(E1:pair_env(reached root start)(two_of Ylk1))by exact(Ylk8 _ _ _ _ _ _ _ E0 account_decl(leaf_paid _ Ready)).
assert(E2:pair_env(reached root start)(two_of Ylk3))by(refine(Ylk9 _ _ _ guestFn_ws_get_account_optional _(Ylis root start)E1 _ _);vm_compute;reflexivity).
assert(E3:pair_env(reached root start)(two_of Ylk5))by(refine(Ylk9 _ _ _ guestFn_ws_storage_root_of _(Ylis root start)E2 _ _);vm_compute;reflexivity).
refine(Ylk9 _ _ _ guestFn_cache_get_root _(Ylis root start)E3 _ _);vm_compute;reflexivity.
Qed.
 
Definition failing(r:option(panSem.result 64))extra:=match r with Some(panSem.Return _)=>0|_=>extra end.
Lemma YlkB p n m extra:YliY(reached root start)p(Some n,m) ->m<=n+extra ->calm p=true ->surely p=true ->
forall s r t k,reached root start p s ->mapped s ->evaluate(p,s)=(r,t) ->r<>Some TimeOut ->source_work YI p s=Some k ->k<=n+failing r extra.
Proof.
intros B Le C1 C2 s r t k At M E Nt W;pose proof(B s At M r t k E Nt W)as H;unfold within in H.
pose proof(Yljv _ C1 _ _ _ E)as J;pose proof(Yljw _ C2 _ _ _ E)as N0.
destruct r as[[]|];cbn in*;try discriminate J;try contradiction;lia.
Qed.
Definition normal(v:pair_price):N:=match fst v with Some n=>n|None=>0 end.
Theorem YlkC name d v extra:List.In(name,d,v)[(strlit "ws_get_account_optional",guestFn_ws_get_account_optional,Ylk2);(strlit "ws_storage_root_of",guestFn_ws_storage_root_of,Ylk4);(strlit "cache_get_root",guestFn_cache_get_root,Ylk6)] ->
snd v<=normal v+extra ->forall s r t k,reached root start(Yh d)s ->mapped s ->evaluate(Yh d,s)=(r,t) ->r<>Some TimeOut ->
source_work YI(Yh d)s=Some k ->k<=normal v+failing r extra.
Proof.
intros In Le.
assert(B:YliY(reached root start)(Yh d)v).
{ destruct In as[[= <- <- <-]|[[= <- <- <-]|[[= <- <- <-]|[]]]].
- refine(YlkA(strlit "ws_get_account_optional")_ _ One _ _ _);vm_compute;reflexivity.
- refine(YlkA(strlit "ws_storage_root_of")_ _ One _ _ _);vm_compute;reflexivity.
- refine(YlkA(strlit "cache_get_root")_ _ One _ _ _);vm_compute;reflexivity. }
assert(S:v=(Some(normal v),snd v) /\calm(Yh d)=true/\surely(Yh d)=true).
{ destruct In as[[= <- <- <-]|[[= <- <- <-]|[[= <- <- <-]|[]]]];vm_compute;repeat split. }
destruct S as(S&C1&C2);rewrite S in B;exact(YlkB _ _ _ extra B Le C1 C2).
Qed.
End Readers.
End Qdp5.

Module Qdp6.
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
Import Qa1 QU QT QbS QtP Qc9 Qat QQ QN Qc2 QcV Qmk Qyo QxH QbW Qmg Qk2 QBO Qdl Qnn Qc7 QaE.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import extra.
Import SourceSemantics.
Import QO9 QMG QNr QBr QOZ Qp1 QeX QpD Qgq QNY QfG QoW QpB QN9.
Import list.

Import Qei QtC Qe5 Qgq QJ QsO QDg QkJ QzQ Qt3 Qqb QbK Qob QOq Qyz QmV QQY Qi6 Qvl Qja QEM QRQ Qvx QvA QdY QY QnM QyJ QtR Qof Qod Qn0 Qom QGz Qc9.
Local Opaque root_lookup.

Import QsD QeS Qdo QaS Qcq QbN Qcs Qax Qft QfO QJ Qaa Qg1 Qat QbK Qav QaP Qiw Qa4 QbJ Qgh Qvx QAQ Qae Qaw Qh6 QvA QyJ.
Local Opaque root_lookup.
Import Qdo6.

Import Qdov Qdof QFB.
Definition reserve:N:=160000000000000.
Definition readers a b c:=fast_price(strlit "cache_get_root")c
(fast_price(strlit "ws_storage_root_of")b
(fast_price(strlit "ws_get_account_optional")a(over sharper))).

Section Readers.
Context {F:Type}.
Variable root:prog 64.
Variable start:state 64 F.
Hypothesis Env:YiY root start(over sharper).
Definition on_return p a:=forall(s:state 64 F)v t k,reached root start p s ->mapped s ->
evaluate(p,s)=(Some(panSem.Return v),t) ->source_work YI p s=Some k ->k<=a.
Lemma YlkD price name ps p sh n high:
YliV root start reserve price ->FLOOKUP Yi name=Some(ps,(p,sh)) ->
over sharper name=Some high ->high<=reserve ->on_return p n ->
YliV root start reserve(fast_price name n price).
Proof.
intros Base D A Fits Cost f args body rt a L Q;unfold fast_price in Q.
destruct(bool_decide(f=name))eqn:H;[|exact(Base _ _ _ _ _ L Q)].
apply bool_decide_spec in H;subst f;rewrite D in L;injection L as<- <- <-;injection Q as<-.
intros s r t k R M E Nt W.
pose proof(Env _ _ _ _ _ D A s _ _ _ R M E Nt W)as B.
destruct r as[[]|];cbn[YliU];try lia.
exact(N.le_trans _ _ _(Cost _ _ _ _ R M E W)(N.le_add_r _ _)).
Qed.
Lemma YlkE a b c:
on_return(Yh guestFn_ws_get_account_optional)a ->
on_return(Yh guestFn_ws_storage_root_of)b ->
on_return(Yh guestFn_cache_get_root)c ->
YliV root start reserve(readers a b c).
Proof.
intros A B C;unfold readers.
refine(YlkD _ _[(strlit "cache",One);(strlit "addr",One)]_ One _ QdoM.cache_cost _ _ _ _ C).
2,3:vm_compute;reflexivity.
2:vm_compute;discriminate.
refine(YlkD _ _[(strlit "addr",One)]_ One _ QdoM.root_cost _ _ _ _ B).
2,3:vm_compute;reflexivity.
2:vm_compute;discriminate.
refine(YlkD _ _[(strlit "addr",One)]_ One _ QdoM.optional_cost _ _ _ _ A).
2,3:vm_compute;reflexivity.
2:vm_compute;discriminate.
exact(YliW _ _ reserve _ Env).
Qed.
Hypothesis Rows:YiY root start(over QdoM.cached).
Hypothesis Ready:forall u,reached root start(Yh guestFn_decode_account_from_leaf)u ->mapped u ->Qdp5.Yljy u.
Definition shade:=readers 10446082076238 10446082076252 11701944753454.
Lemma readers_ready:YliV root start reserve shade.
Proof.
apply YlkE.
- intros s v t k R M E W.
refine(Qdp5.YlkC root start Rows Ready(strlit "ws_get_account_optional")guestFn_ws_get_account_optional Qdp5.Ylk2 reserve _ _ s(Some(panSem.Return v))t k R M E ltac:(discriminate)W).
+left;reflexivity.
+vm_compute;discriminate.
- intros s v t k R M E W.
refine(Qdp5.YlkC root start Rows Ready(strlit "ws_storage_root_of")guestFn_ws_storage_root_of Qdp5.Ylk4 reserve _ _ s(Some(panSem.Return v))t k R M E ltac:(discriminate)W).
+right;left;reflexivity.
+vm_compute;discriminate.
- intros s v t k R M E W.
refine(Qdp5.YlkC root start Rows Ready(strlit "cache_get_root")guestFn_cache_get_root Qdp5.Ylk6 reserve _ _ s(Some(panSem.Return v))t k R M E ltac:(discriminate)W).
+right;right;left;reflexivity.
+vm_compute;discriminate.
Qed.
End Readers.
End Qdp6.

Module Qdp7.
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
Import Qa1 QU QT QbS QtP Qc9 Qat QQ QN Qc2 QcV Qmk Qyo QxH QbW Qmg Qk2 QBO Qdl Qnn Qc7 QaE.
Import extra.
Import SourceSemantics.
Import QO9 QMG QNr QBr QOZ Qp1 QeX QpD Qgq QNY QfG QoW QpB QN9.
Import list.
Import Qei QtC Qe5 Qgq QsO QDg QkJ QzQ Qt3 Qqb Qob QOq Qyz QmV QQY Qi6 Qvl Qja QEM QRQ QdY QY QnM QtR Qof Qod Qn0 Qom QGz Qc9 QsD QeS Qdo QaS Qcq QbN Qcs Qax Qft QfO QJ Qaa Qg1 Qat QbK Qav QaP Qiw Qa4 QbJ Qgh Qvx QAQ Qae Qaw Qh6 QvA QyJ Qdo6 QdoI Qa6S.












Open Scope N_scope.
Local Opaque evaluate Yi.



















Import QdoB.
Local Opaque root_lookup.
Local Abbreviation replay:=(Yh guestFn_compute_state_root).
Import Qdoq.
Lemma YlkF {F} C key sh f args q(s:state 64 F)a b:
(forall body ls rt,QJ.entry_call s f args body ls rt ->pays C(set_locals ls(dec_clock s))body a) ->
(forall(u z:state 64 F)v,u=set_var key v(set_locals(locals s)z) ->child_run(DecCall key sh f args q)s q u ->mapped z ->YbL u q(b+C*room u)) ->
mapped s ->YbL s(DecCall key sh f args q) (YI(DecCall key sh f args q)+(a+b)+C*room s).
Proof.
intros Cost Cont M r t k E good W.
rewrite Ybb in W;cbn[work_layer]in W;unfold Yih in W.
rewrite evaluate_eqn in E;cbn[evaluate_body]in E.
destruct(extra.OPT_MMAP _ _)as[vs|]eqn:Args;[|injection W as<-;injection E as<- <-;cbn[left]in*;lia].
destruct(lookup_code _ _ _)as[[body[ls rt]]|]eqn:L;[|injection W as<-;injection E as<- <-;cbn[left]in*;lia].
destruct(clock s=?0)eqn:Z;[injection W as<-;injection E as<- <-;contradiction|]. rewrite ?fix_clock_evaluate in E.
apply N.eqb_neq in Z.
assert(En:QJ.entry_call s f args body ls rt)by(exists vs;auto).
destruct(evaluate(body,set_locals ls(dec_clock s)))as[o z]eqn:B.
assert(Good:o<>Some TimeOut)by(intros ->;injection E as<- _;contradiction).
destruct(YaN YI body(set_locals ls(dec_clock s)))as[j J];rewrite J in W.
pose proof(Cost _ _ _ En _ _ _ B Good J)as Paid;change(room(set_locals ls(dec_clock s)))with(room s)in Paid.
assert(Mz:mapped z)by exact(YQ _ _ _ _ B M).
destruct o as[res|];[destruct res|];cbn beta iota in W;try solve[injection W as<-;injection E as<- <-;cbn[left]in*;lia].
cbn[left]in Paid.
destruct(andb _ _)eqn:Sh;[|injection W as<-;injection E as<- <-;cbn[left]in*;lia].
apply Bool.andb_true_iff in Sh as[S1 S2];apply bool_decide_spec in S1;apply bool_decide_spec in S2.
lazymatch type of W with context[source_work _ q ?entry] =>
destruct(YaN YI q entry)as[h H];rewrite H in W;
destruct(evaluate(q,entry))as[o2 y]eqn:Q;
pose proof(Cont entry z _ eq_refl ltac:(eapply continuation_run;eassumption)Mz o2 y h Q)as P;change(room entry)with(room z)in P end.
injection E as<- <-;specialize(P good H).
injection W as<-;lia.
Qed.
Lemma YlkG {F} C key e q(s:state 64 F)b:
(forall v,eval s e=Some v ->evaluate(Assign Local key e,s)=(None,set_var key v s) ->
YbL(set_var key v s)q(b+C*room(set_var key v s))) ->
YbL s(Seq(Assign Local key e)q) (1+(YI(Assign Local key e)+b)+C*room s).
Proof.
intros P;rewrite<-N.add_assoc,<-N.add_assoc;apply Yc2D;exact P.
Qed.
Lemma Yanx {F} C root(start s:state 64 F)key sh e q n:
reached root start(Dec key sh e q)s ->
(forall v,eval s e=Some v ->reached root start q(set_var key v s) ->
YbL(set_var key v s)q(n+C*room(set_var key v s))) ->
YbL s(Dec key sh e q) (YVQ e n+C*room s).
Proof.
intros R P;unfold YVQ;rewrite<-N.add_assoc;apply(YSP root start);[exact R|exact P].
Qed.
Lemma exit_seq {F} C root(start s:state 64 F)i e b q pos row extra last L:
framed_stride i b=Some 1 ->L<2^63 ->
(forall st u:state 64 F,eval st e=Some(ValWord pos) ->evaluate(b,st)=(None,u) ->eval u e=Some(ValWord pos)) ->
(forall st:state 64 F,eval st e=Some(ValWord pos) ->eval(dec_clock st)e=Some(ValWord pos)) ->
row_bound C root start b row extra ->
reached root start(Seq(While(below i e)b)q)s ->mapped s ->Ya s i(n2w 0) ->eval s e=Some(ValWord pos) ->w2n pos<=L ->
(forall u:state 64 F,evaluate(While(below i e)b,s)=(None,u) ->reached root start q u ->mapped u ->YbL u q(last+C*room u)) ->
YbL s(Seq(While(below i e)b)q) (1+(scan_cost(below i e)b row L+extra+last)+C*room s).
Proof.
intros Step Small Keep Tick Body Site M Zero Upper Fit Tail.
match goal with|- YbL _ _(1+(?a+last)+C*room s) =>
replace(1+(a+last)+C*room s)with(1+((a+C*room s)+last))by lia end.
apply(YlhK C(room s));[exact(N.le_refl _)| |].
- exact(YliN C root start s i e b pos row extra L Step Small Keep Tick Step Body
(reached_child _ _ _ _ _ _ Site(seq_left_run _ _ _))M Zero Upper Fit).
- intros u Run;exact(Tail u Run(reached_child _ _ _ _ _ _ Site(seq_right_run _ _ _ _ Run)) (YQ _ _ _ _ Run M)).
Qed.

Definition exit_tail x r3 r4 w e L:=YI YkOR+(w+(1+(YI(Assign Local(strlit "i")zero)+
(1+(scan_cost(below(strlit "i") (var "cap"))YGp r3 L+x+
YVQ(count_word "aw") (1+(YI(Assign Local(strlit "i")zero)+
(1+(scan_cost(below(strlit "i") (var "acap"))account_row r4 L+x+e))))))))).

Definition exit_cost x y available r1 r3 r4 w e L c:=YVQ(count_word "sw") (YVQ zero
(1+((scan_cost(below(strlit "i") (var "cap"))YuO r1 L+x+c*(available))+exit_tail y r3 r4 w e L))).
Section Composition.
Context {F:Type}.
Variable root:prog 64.
Variable start:state 64 F.
Variables L C w za available:N.
Variable callee:mlstring ->option N.
Hypothesis small:L<2^63.
Hypothesis Counts:Y53 root start L.
Hypothesis Env:YiY root start callee.
Hypothesis Wit:paid C root start(Yh guestFn_mpt_from_witness)w.
Hypothesis Rootp:paid C root start(Yh guestFn_mpt_root)za.
Hypothesis Space:forall s,reached root start YI7 s ->room s<=available.
Lemma exit_paid x1 y1 r1 r3 r4 e:row_bound C root start YuO r1 x1 ->row_bound C root start YGp r3 y1 ->
row_bound C root start account_row r4 y1 ->Yb2 root start YSU e ->
Yb2 root start YI7(exit_cost x1 y1 available r1 r3 r4 w e L C).
Proof.
intros Row1 Row3 Row4 End s x y k R M;revert x y k;change(YbL s YI7(exit_cost x1 y1 available r1 r3 r4 w e L C)).
pose proof(Space _ R)as Initial.
pose proof(proj1 Counts s R M)as(tab&pos&Tab&Slot&Fit).
destruct phrases as(E1&E2&E3&E4&E5&E6&E7&E8&_).
destruct root_strides as(St&Keep).
rewrite E1 in R|-*;unfold exit_cost;apply(YSP root start);[exact R|];intros v V R1.
pose proof(YOJ _ _ _ _ _ Tab Slot V)as ->.
apply(YSP root start);[exact R1|];intros z Z R2;cbn[zero eval]in Z;injection Z as<-.
set(s2:=set_var(strlit "i")_ _)in*.
assert(Cap:Ya s2(strlit "cap")pos)by(apply YN6;[discriminate|apply YBT]).
rewrite E2 in R2|-*.
apply(YlhK C available);[exact Initial| |].
{ refine(YliN C root start s2(strlit "i")(var "cap")YuO pos r1 x1 L _ small _ _ _ Row1 _ M(YBT _ _ _)Cap Fit).
- exact(f_equal(fun x=>snd(fst(fst(fst(fst(fst x))))))St).
- intros st y;exact(Y0l "cap" YuO pos st y(f_equal(fun x=>snd(fst(fst(fst(fst x)))))St)).
- intros st H;exact H.
- exact(f_equal(fun x=>snd(fst(fst(fst(fst(fst x))))))St).
- exact(reached_child _ _ _ _ _ _ R2(seq_left_run _ _ _)).
}
intros s3 Run.
pose proof(reached_child _ _ _ _ _ _ R2(seq_right_run _ _ _ _ Run))as R3;pose proof(YQ _ _ _ _ Run M)as M3.
pose proof(YkON(strlit "cap")_ s2 s3 pos Keep Cap Run)as Cap3.
rewrite E3 in R3|-*;unfold exit_tail;rewrite E3 at 1.
apply(YlkF C);[| |exact M3].
{ intros body ls rt Enter a b c.
pose proof(reached_child _ _ _ _ _ _ R3(bound_run _ _ _ _ _ _ _ _ _ Enter))as Rb.
destruct Enter as(vs&_&Look&_).
assert(body=Yh guestFn_mpt_from_witness)as ->.
{ unfold lookup_code in Look;rewrite(proj1 M3)in Look.
assert(D:FLOOKUP Yi(strlit "mpt_from_witness")=Some([(strlit "db",One);(strlit "root_hash",One);(strlit "secured",One)],(Yh guestFn_mpt_from_witness,One)))by(vm_compute;reflexivity).
rewrite D in Look;destruct(andb _ _)in Look;[injection Look;congruence|discriminate Look]. }
exact(Wit _ Rb M3 a b c). }
intros s4 z4 v4 Eq4 Step4 M4z.
pose proof(reached_child _ _ _ _ _ _ R3 Step4)as R4.
assert(M4:mapped s4)by(rewrite Eq4;exact M4z).
assert(Cap4:Ya s4(strlit "cap")pos)by(rewrite Eq4;apply YN6;[discriminate|exact Cap3]).
clear Eq4 Step4 M4z. rewrite E4 in R4|-*.
apply(YlkG C);intros z Z Run4;cbn[zero eval]in Z;injection Z as<-.
pose proof(reached_child _ _ _ _ _ _ R4(seq_right_run _ _ _ _ Run4))as R5.
rewrite E5 in R5|-*.
apply(exit_seq C root start _(strlit "i") (var "cap")YGp YkOT pos r3 y1 _ L);
[exact(f_equal(fun x=>snd(fst(fst(fst x))))St)|exact small
|intros st y;exact(Y0l "cap" YGp pos st y(f_equal(fun x=>snd(fst(fst x)))St))
|intros st H;exact H|exact Row3|exact R5|exact M4|apply YBT|apply YN6;[discriminate|exact Cap4]|exact Fit|].
intros s6 _ R6 M6.
pose proof(proj2(proj2 Counts)s6 R6 M6)as(atab&apos&Atab&Aslot&Afit).
rewrite E6 in R6|-*;apply(Yanx C root start);[exact R6|];intros av AV R7.
pose proof(YOJ _ _ _ _ _ Atab Aslot AV)as ->.
rewrite E7 in R7|-*.
apply(YlkG C);intros z Z Run7;cbn[zero eval]in Z;injection Z as<-.
pose proof(reached_child _ _ _ _ _ _ R7(seq_right_run _ _ _ _ Run7))as R8.
rewrite E8 in R8|-*.
apply(exit_seq C root start _(strlit "i") (var "acap")account_row YSU apos r4 y1 e L);
[exact(f_equal(fun x=>snd(fst x))St)|exact small
|intros st y;exact(Y0l "acap" account_row apos st y(f_equal snd St))
|intros st H;exact H|exact Row4|exact R8|exact M6|apply YBT|apply YN6;[discriminate|apply YBT]|exact Afit|].
intros s9 _ R9 M9 a b c E Good W;exact(N.le_trans _ _ _(End s9 a b c R9 M9 E Good W) (N.le_add_r _ _)).
Qed.
End Composition.
End Qdp7.

Module Qdp8.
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
Import Qa1 QU QT QbS QtP Qc9 Qat QQ QN Qc2 QcV Qmk Qyo QxH QbW Qmg Qk2 QBO Qdl Qnn Qc7 QaE.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import extra.
Import SourceSemantics.
Import QO9 QMG QNr QBr QOZ Qp1 QeX QpD Qgq QNY QfG QoW QpB QN9.
Import list.

Import Qei QtC Qe5 Qgq QJ QsO QDg QkJ QzQ Qt3 Qqb QbK Qob QOq Qyz QmV QQY Qi6 Qvl Qja QEM QRQ Qvx QvA QdY QY QnM QyJ QtR Qof Qod Qn0 Qom QGz Qc9.
Local Opaque root_lookup.

Import QsD QeS Qdo QaS Qcq QbN Qcs Qax Qft QfO QJ Qaa Qg1 Qat QbK Qav QaP Qiw Qa4 QbJ Qgh Qvx QAQ Qae Qaw Qh6 QvA QyJ.
Local Opaque root_lookup.
Import Qdo6.

Import Qdoq Qdos.

Theorem growing_env {F} n:@Yso(fits n)F heap_checked.
Proof.
intros f Ok vs p ls sh L s t v M Fit E.
unfold heap_checked in Ok;rename Ok into Q.
pose proof L as L0;unfold lookup_code in L0;destruct(FLOOKUP Yi f)as[[ps[q rt]]|]eqn:D;[|discriminate Q].
destruct(andb _ _)in L0;[injection L0 as -> <- <-|discriminate L0].
apply orb_true_iff in Q as[Q|Q].
- apply bool_decide_spec in Q;subst f;destruct(Yd1 _ _ _ _ _ _ _ _ Yew L)as(w& -> &_).
exact(N.le_trans _ _ _(proj1(Yb6T _ _ _ _ s t v(proj1 M)L E))Fit).
- apply andb_true_iff in Q as[A Q];apply andb_true_iff in Q as[B X].
match type of E with evaluate(_,?u)=_=>exact(body_fits n p u t v A B X M Fit E)end.
Qed.
Lemma grows_takes {F}(s:state 64 F)f args:mapped s ->heap_checked f=true ->takes s f args 0.
Proof.
intros M Ok body ls rt v z(vs&Args&L&Ck)B;rewrite(proj1 M)in L.
pose proof(growing_env(Ysq(globals s))f Ok vs body ls rt L(dec_clock s)z v M(N.le_refl _)B)as Le;unfold fits in Le;apply lift_mono in Le;unfold room;change(globals(dec_clock s))with(globals s)in Le;lia.
Qed.

Lemma args_take {F} (s:state 64 F)f args:mapped s ->heap_checked f=true ->takes s f args(alloc_bytes f args).
Proof.
intros M Gr;pose proof(grows_takes s f args M Gr)as Zero;unfold alloc_bytes.
destruct args as[|a[|? ?]];try exact Zero;destruct a;try exact Zero.
destruct(bool_decide(f=strlit "alloc"))eqn:Fe;[|exact Zero];apply bool_decide_spec in Fe;subst f.
intros body ls rt v z(vs&Args&L&Ck)B;cbn[extra.OPT_MMAP eval]in Args;injection Args as<-;rewrite(proj1 M)in L.
exact(alloc_room _ _ _ _(dec_clock s)z v(proj1 M)L B).
Qed.

Definition ordinary callee(p:prog 64):=if arena_check heap_checked p then region_quote no_marks no_loops callee p else None.
Local Opaque heap_checked arena_check.
Section Quote.
Variable base:prog 64 ->option N.
Variable price:mlstring ->option N.
Variable target:mlstring.
Variable C:N.
Fixpoint contains_target(p:prog 64):bool:=
match p with
|Dec _ _ _ q=>contains_target q
|DecCall _ _ f _ q=>orb(bool_decide(f=strlit "alloc"))(orb(bool_decide(f=target))(contains_target q))
|Seq a b|If _ a b=>orb(contains_target a)(contains_target b)
|panLang.Call _ f _=>bool_decide(f=target)
|_=>false end.
Fixpoint split_quote(p:prog 64):option N:=
if contains_target p then match p with
|Dec _ _ _ b=>YjB(YI p)(split_quote b)
|DecCall _ _ f args b=>if heap_checked f then YjB(YI p)(Yp7(price f)(option_map(fun k=>k-C*alloc_bytes f args)(split_quote b)))else None
|Seq a b=>YjB 1(Yp7(split_quote a)(split_quote b))
|If _ a b=>YjB(YI p)(YAz N.max(split_quote a)(split_quote b))
|panLang.Call(Some(_,None))f _=>if arena_check heap_checked p then YjB(YI p)(price f)else None
|_=>None end else base p.

Context {F:Type}.
Variable root:prog 64.
Variable start:state 64 F.
Variable extra:N.
Variable listed:prog 64 ->list(prog 64*N).
Variable valid:prog 64 ->N ->Prop.
Fixpoint obligations(p:prog 64):list(prog 64*N):=
if contains_target p then match p with
|Dec _ _ _ q|DecCall _ _ _ _ q=>obligations q
|Seq a b|If _ a b=>List.app(obligations a) (obligations b)
|_=>[]end else listed p.
Definition checked p:=forall q m,List.In(q,m) (obligations p) ->valid q m.
Hypothesis Plain:forall p a,(forall q m,List.In(q,m)(listed p) ->valid q m) ->base p=Some a ->paid C root start p a.
Hypothesis Calls:forall p s f args body ls rt a,reached root start p s ->mapped s ->
price f=Some a ->child_run p s body(set_locals ls(dec_clock s)) ->
QJ.entry_call s f args body ls rt ->forall r t k,evaluate(body,set_locals ls(dec_clock s))=(r,t) ->r<>Some TimeOut ->
source_work YI body(set_locals ls(dec_clock s))=Some k ->
k<=a+match r with Some(panSem.Return _)=>0|_=>extra end.

Lemma split_sound p n:checked p ->split_quote p=Some n ->forall s,reached root start p s ->mapped s ->split_cost C extra s p n.
Proof.
revert p n;fix rec 1;intros p n Guard Q s R M;unfold checked in Guard.
destruct p;cbn[split_quote obligations]in Q,Guard.
all:
destruct(contains_target _)eqn:T in Q,Guard; [try match type of Q with None=Some _=>discriminate Q end|exact(YliO C extra _ _ _(Plain _ _ Guard Q s R M))].
- destruct(split_quote p)as[k|]eqn:B;[|discriminate Q];injection Q as<-.
apply YliP;intros v V Sh;refine(rec p k Guard B _ _ _).
+exact(reached_child _ _ _ _ _ _ R(dec_run _ _ _ _ _ _ V Sh)).
+exact M.
- destruct(split_quote p1)as[k1|]eqn:B1;[|discriminate Q];destruct(split_quote p2)as[k2|]eqn:B2;[|discriminate Q];injection Q as<-.
apply YliQ.
+exact(rec p1 k1(fun q m In=>Guard q m(List.in_or_app _ _ _(or_introl In)))B1 s(reached_child _ _ _ _ _ _ R(seq_left_run _ _ _))M).
+intros u Run;exact(rec p2 k2(fun q m In=>Guard q m(List.in_or_app _ _ _(or_intror In)))B2 u(reached_child _ _ _ _ _ _ R(seq_right_run _ _ _ _ Run))(YQ _ _ _ _ Run M)).
- destruct(split_quote p1)as[k1|]eqn:B1;[|discriminate Q];destruct(split_quote p2)as[k2|]eqn:B2;[|discriminate Q];injection Q as<-.
apply YliR.
+intros w W Nz;refine(rec p1 k1(fun q m In=>Guard q m(List.in_or_app _ _ _(or_introl In)))B1 s _ M).
pose proof(branch_run e p1 p2 s w W)as Step;destruct(bool_decide(w=n2w 0))eqn:Z in Step;[exfalso;apply Nz,(proj1(bool_decide_spec _)Z)|];cbn[negb]in Step;exact(reached_child _ _ _ _ _ _ R Step).
+intros W;refine(rec p2 k2(fun q m In=>Guard q m(List.in_or_app _ _ _(or_intror In)))B2 s _ M).
pose proof(branch_run e p1 p2 s _ W)as Step;destruct(bool_decide(_=n2w 0))eqn:Z in Step;[|exfalso;pose proof(proj2(bool_decide_spec _)(eq_refl(n2w 0:word 64)))as Z';congruence];cbn[negb]in Step;exact(reached_child _ _ _ _ _ _ R Step).

- destruct o as[[dst[h|]]|];try discriminate Q.
destruct(arena_check heap_checked _)eqn:Z;[|discriminate Q].
destruct(price _)as[u|]eqn:Pr;[|discriminate Q];injection Q as<-.
intros r t k E Nt K.
assert(G:successful r ->room t<=room s).
{ intro Ok;apply N.add_le_mono_l,lift_mono;exact(YpB(fits(Ysq(globals s))) (fits_other _)heap_checked(growing_env _)_ Z s t r M(N.le_refl _)E Ok). }
pose proof(YliT 0 extra dst _ _ s u(fun body ls rt En=>Calls _ _ _ _ _ _ _ _ R M Pr(called_run _ _ _ _ _ _ _ En)En)eq_refl r t k E Nt K)as Le.
destruct r as[[]|];unfold left in*;try lia.
all:specialize(G I);nia.
- destruct(heap_checked _)eqn:Gr;[|discriminate Q];destruct(price _)as[u|]eqn:Pr;[|discriminate Q].
destruct(split_quote p)as[b|]eqn:B;[|discriminate Q];injection Q as<-.
eapply YliS;[|intros Nz;exact(args_take s _ _ M Gr)| |exact M].
+intros body ls rt En;exact(Calls _ _ _ _ _ _ _ _ R M Pr(bound_run _ _ _ _ _ _ _ _ _ En)En).
+intros u' z v Eq Step Mz;refine(rec p b Guard B u'(reached_child _ _ _ _ _ _ R Step)_);rewrite Eq;exact Mz.
Qed.
End Quote.
End Qdp8.

Module Qdp9.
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
Import Qa1 QU QT QbS QtP Qc9 Qat QQ QN Qc2 QcV Qmk Qyo QxH QbW Qmg Qk2 QBO Qdl Qnn Qc7 QaE.
Import extra.
Import SourceSemantics.
Import QO9 QMG QNr QBr QOZ Qp1 QeX QpD Qgq QNY QfG QoW QpB QN9.
Import list.
Import Qei QtC Qe5 Qgq QsO QDg QkJ QzQ Qt3 Qqb Qob QOq Qyz QmV QQY Qi6 Qvl Qja QEM QRQ QdY QY QnM QtR Qof Qod Qn0 Qom QGz Qc9 QsD QeS Qdo QaS Qcq QbN Qcs Qax Qft QfO QJ Qaa Qg1 Qat QbK Qav QaP Qiw Qa4 QbJ Qgh Qvx QAQ Qae Qaw Qh6 QvA QyJ Qdo6 QdoB Qfp Qdo4 Qdo3 QL5 QWD QdoE.











Open Scope N_scope.
Local Opaque evaluate Yi.



















Local Opaque root_lookup.
Local Abbreviation replay:=(Yh guestFn_compute_state_root).
Import QdoF QdoJ QdoK Qdoq Qdor Qdos Qdot.
Lemma top_sites h:obligations(strlit "ws_storage_root_of") (marked_regions(at_mpt h))YuO=[(funding_site,h)].
Proof. vm_compute;reflexivity. Qed.
Import Qdp7.

Definition storage_quote c callee za h price:=
split_quote(heap_quote c callee(at_mpt h) (paying za))price(strlit "ws_storage_root_of")c YuO.
Definition touched_quote c callee price:=
Qdp8.split_quote(Qdp8.ordinary callee)price(strlit "ws_get_account_optional")c YGp.
Definition account_quote c callee price:=
Qdp8.split_quote(Qdp8.ordinary callee)price(strlit "cache_get_root")c account_row.
Definition split_calc price extra available L c za callee w:=
bind(heap_quote c callee no_marks(paying za)copy_slot) (fun d=>bind(heap_quote c callee(mslot(slot_fee c d)) (paying za)slot_row) (fun r=>bind(heap_quote c callee no_marks(paying za)YkOX) (fun t=>
bind(heap_quote c callee(mark_at "pass" (pass_cost r L t)) (paying za)funding_tail) (fun b=>
bind(storage_quote c callee za(fee b)price) (fun r1=>
bind(touched_quote c callee price) (fun r3=>bind(account_quote c callee price) (fun r4=>bind(region_quote no_marks no_loops callee YSU) (fun e=>
region_quote(mark_at "cap" (exit_cost extra extra available r1 r3 r4 w e L c))no_loops callee replay)))))))).
Section Composition.
Context {F:Type}.
Variable root:prog 64.
Variable start:state 64 F.
Variables L C w za available:N.
Variable callee:mlstring ->option N.
Hypothesis small:L<2^63.
Hypothesis Counts:Y53 root start L.
Hypothesis Env:YiY root start callee.
Hypothesis Alloc:callee(strlit "alloc")=Some 84.
Hypothesis Min:callee(strlit "u256_to_be_min")=Some 10000.
Hypothesis Rootp:paid C root start(Yh guestFn_mpt_root)za.
Let Paying:=root_body_pays root start C za Rootp.
Hypothesis Fund:forall s,reached root start mpt_in s ->mapped s ->pays C s mpt_in from_base.
Hypothesis Space:forall s,reached root start YI7 s ->room s<=available.
Variable price:mlstring ->option N.
Variable extra:N.
Hypothesis Calls:forall p s f args body ls rt a,reached root start p s ->mapped s ->
price f=Some a ->child_run p s body(set_locals ls(dec_clock s)) ->
QJ.entry_call s f args body ls rt ->forall r t k,evaluate(body,set_locals ls(dec_clock s))=(r,t) ->r<>Some TimeOut ->
source_work YI body(set_locals ls(dec_clock s))=Some k ->
k<=a+match r with Some(panSem.Return _)=>0|_=>extra end.
Lemma split_root_paid n:split_calc price extra available L C za callee from_base=Some n ->Yb2 root start replay n.
Proof.
intros Q;unfold split_calc in Q.
pose proof(fun p m=>YQZ root start no_marks callee p m Env(unmarked _ p))as Plain.
assert(None1:forall p q m,List.In(q,m)(marked_regions no_marks p) ->False).
{ fix rec 1;intros p q m In;destruct p;cbn[marked_regions no_marks]in In;try exact In;try exact(rec _ _ _ In);
try(apply in_app_or in In as[In|In];exact(rec _ _ _ In)).
destruct o as[[dst[[tag[key h]]|]]|];try exact In;exact(rec _ _ _ In). }
apply bind_some in Q as(d&Qd&Q);apply bind_some in Q as(r&Q0&Q);apply bind_some in Q as(t&Qt&Q);apply bind_some in Q as(b&Qb&Q);apply bind_some in Q as(r1&Q1&Q).
apply bind_some in Q as(r3&Q3&Q);apply bind_some in Q as(r4&Q4&Q);apply bind_some in Q as(e&Qe&Q).
assert(Copy:paid C root start copy_slot d)by exact(quote_marks C root start callee Env no_marks(paying za)Paying _ _(fun q m In=>False_ind _(None1 _ _ _ In))Qd).
assert(Slot:paid C root start slot_row r).
{ refine(quote_marks C root start callee Env _(paying za)Paying _ _ _ Q0);intros q m In.
rewrite slot_marks in In;destruct In as[[= <- <-]|[]];exact(slot_paid root start C callee Env Alloc Min d Copy). }
assert(Pass:paid C root start YXP(pass_cost r L t)).
{ refine(heap_pass root start L C small Counts r t _ _);[exact Slot|exact(quote_marks C root start callee Env no_marks(paying za)Paying _ _(fun q m In=>False_ind _(None1 _ _ _ In))Qt)]. }
assert(Tail:paid C root start funding_tail b).
{ refine(quote_marks C root start callee Env _(paying za)Paying _ _ _ Qb);intros q m In.
rewrite(proj2(funding_marks(pass_cost r L t)))in In;destruct In as[[= <- <-]|[]];exact Pass. }
assert(Row1:row_bound C root start YuO r1 extra).
{ apply split_row;refine(split_sound _ price _ C root start extra(marked_regions(at_mpt(fee b))) (paid C root start)_ Calls _ _ _ Q1).
- intros p a Mk H;exact(quote_marks C root start callee Env _(paying za)Paying _ _ Mk H).
- unfold checked;rewrite top_sites;intros q m In;destruct In as[[= <- <-]|[]];exact(funded_site root start C Fund b Tail). }
assert(Cheap:forall p a, (forall q m,List.In(q,m)(@nil((prog 64*N)%type)) ->True) ->Qdp8.ordinary callee p=Some a ->paid C root start p a).
{ intros p a _ H s R M;unfold Qdp8.ordinary in H;destruct(arena_check heap_checked p)eqn:Chk;[|discriminate H].
refine(pays_flat C heap_checked s p a(fun j=>Qdp8.growing_env j)Chk M _);intros o fin k;exact(Plain _ _ H s o fin k R M). }
assert(Row3:row_bound C root start YGp r3 extra).
{ apply split_row;refine(Qdp8.split_sound _ price _ C root start extra(fun _=>[]) (fun _ _=>True)Cheap Calls _ _(fun _ _ _=>I)Q3). }
assert(Row4:row_bound C root start account_row r4 extra).
{ apply split_row;refine(Qdp8.split_sound _ price _ C root start extra(fun _=>[]) (fun _ _=>True)Cheap Calls _ _(fun _ _ _=>I)Q4). }
pose proof(Qdp7.exit_paid root start L C from_base available small Counts Fund Space extra extra r1 r3 r4 e Row1 Row3 Row4(Plain _ _ Qe))as Cap.
refine(YQZ root start _ _ replay n Env _ Q);apply YUJ;intros q m In.
rewrite(proj2(heap_root_marks 0(exit_cost extra extra available r1 r3 r4 from_base e L C)))in In;destruct In as[[= <- <-]|[]].
intros s x y k R M;exact(Cap s x y k R M).
Qed.
End Composition.
End Qdp9.

Module QdpA.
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
Import QG QjJ QjC Qis QyL QG1 QaE Qat Qqo QN QT QQ QJ Qaj Qei Qzl QsL Qob QIA QHq QGq Qb0 Qw8 Qmx QFi QHr Quc QhA QjQ QGA QsB QG0 Qod QmV Qbi Qbe QaL Qw9 QGl QG5 QHc QaX QnU QtR Qwc Qsj Qgq QcT QHw QcV QBB Qvv QHe Qcy Qof QGm Qba Qom Qi6 QGy Qam QjN Qn0 Qqf Qja Qav Qqs Qij QeM QeO Qlh Qo8 Qoq Qfm QJm QiJ QsD QLi Qa4 QsH QjS QeA Qc9 Qc7 Qaa.

Import QLp QEA QMl QB5 QyV QJ Qaa QL5 Qdo4 Qdo1 QNj QMR Qfm QkJ QFB QMZ QdoM Qfp QYl Qdo9 QdoA Qdo6 QdoB QdoF QdoG.


















Open Scope N_scope.
Local Opaque evaluate Yi guestAst panSem.evaluate evaluate_decls.


Local Abbreviation replay:=(Yh guestFn_compute_state_root).




Import Qau Qde Qcn Qfm QdoH QdoK.

Import Qdof Qdou Qdp6 Qdp9.
Definition state_at n:=split_calc shade reserve n QdoN.Ylhh rate root_paid(over sharper)Yli9.
Definition state_fixed:N:=Eval vm_compute in match state_at 0 with Some k=>k|None=>0 end.
Print state_fixed.
Eval vm_compute in rate.
Definition size_ok n:bool:=match state_at n with Some k=>k=?state_fixed+rate*n|None=>false end.
Lemma base_correct:dead_cost replay<=state_fixed.
Proof. vm_compute;discriminate. Qed.
Example sizes:List.forallb(fun i=>size_ok(N.of_nat i*1048576)) (List.seq 0 257)=true.
Proof. vm_compute;reflexivity. Qed.
End QdpA.

Module QdpB.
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
Import QG QjJ QjC Qis QyL QG1 QaE Qat Qqo QN QT QQ QJ Qaj Qei Qzl QsL Qob QIA QHq QGq Qb0 Qw8 Qmx QFi QHr Quc QhA QjQ QGA QsB QG0 Qod QmV Qbi Qbe QaL Qw9 QGl QG5 QHc QaX QnU QtR Qwc Qsj Qgq QcT QHw QcV QBB Qvv QHe Qcy Qof QGm Qba Qom Qi6 QGy Qam QjN Qn0 Qqf Qja Qav Qqs Qij QeM QeO Qlh Qo8 Qoq Qfm QJm QiJ QsD QLi Qa4 QsH QjS QeA Qc9 Qc7 Qaa.

Import QLp QEA QMl QB5 QyV QJ Qaa QL5 Qdo4 Qdo1 QNj QMR Qfm QkJ QFB QMZ QdY2 Qfp QYl Qdo9 QdoA Qdo6 QdoB QdoF QdoG.


















Open Scope N_scope.
Local Opaque evaluate Yi guestAst panSem.evaluate evaluate_decls.


Local Abbreviation replay:=(Yh guestFn_compute_state_root).




Import Qau Qde Qcn Qfm QdoH QdoK Qdof Qdoo Qgk.

Import Qyv Qdou Qdov Qdp6 Qdp9 QdpA.

Definition YlkH(s0:state 64 HostMemory.HostMemory)k:=forall en u,reached QG.entry_call(set_clock k s0)replay en ->
reached replay en(Yh guestFn_decode_account_from_leaf)u ->Qdp5.Yljy u.
Definition YlkI:=covered_starts(fun _ _ s0 k=>YjG 3 s0 k ->YlkH s0 k).
Lemma YlkJ:YlkI ->covered_starts(fun _ _ s0 k=>YlkH s0 k).
Proof.
intros A;refine(YkhQ 3 _ _ A _).
intros input ctxt s0 k C B en u At R.
exact(B(raised 3 en) (raised 3 u) (YMD 3 _ _ _ _ At) (YMD 3 _ _ _ _ R)).
Qed.
Definition bucket x:=(N.min(x+depth+100) (251658241+depth))/1048576+1.
Definition space x:=bucket x*1048576.
Lemma YlkK n:size_ok n=true ->state_at n=Some(state_fixed+rate*n).
Proof. unfold size_ok;generalize(state_at n) (state_fixed+rate*n);intros[k|]v H;[apply N.eqb_eq in H;now subst|discriminate]. Qed.
Lemma YlkL x:state_at(space x)=Some(state_fixed+rate*space x).
Proof.
assert(L:bucket x<=256).
{ unfold bucket;pose proof(N.Div0.div_le_mono _ _ 1048576(N.le_min_r(x+depth+100)(251658241+depth)))as A.
change((251658241+depth)/1048576)with 247 in A;lia. }
pose proof sizes as S;rewrite List.forallb_forall in S.
specialize(S(N.to_nat(bucket x))ltac:(apply List.in_seq;lia));rewrite N2Nat.id in S.
exact(YlkK _ S).
Qed.
Definition YlkM:N:=10000000000000.
Definition root_base:=state_fixed+YlkM*(depth+100+1048576).
Definition YlkN s:=root_base+YlkM*(Qgk.room(s:state 64 HostMemory.HostMemory)).
Lemma YlkO x:N.min(x+depth+100) (251658241+depth)<=space x<=x+depth+100+1048576.
Proof.
unfold space,bucket;pose proof(N.div_mod(N.min(x+depth+100) (251658241+depth))1048576 ltac:(discriminate)).
pose proof(N.mod_lt(N.min(x+depth+100) (251658241+depth))1048576 ltac:(discriminate));lia.
Qed.
Lemma rate_covers:witness_rate<=rate.
Proof. vm_compute;discriminate. Qed.
Local Opaque low_root_calc rate root_paid over Yli9 state_fixed sharper.
Theorem state_root_low(Ready:YlkI):covered_starts(fun _ _ s0 k=>forall s,reached QG.entry_call(set_clock k s0)YFZ s ->mapped s ->has_heap s ->Yb2 YFZ s replay(YlkN s)).
Proof.
refine(YbZ _ _ _(YaA _ _(YaA _ _(YlkJ Ready)QdoM.cached_prices_ok) (YaA _ _(YaA _ _ Yhr Yc3) (YaA _ _ Yli7(YaA _ _ Yli8(YaA _ _(funded_mpt _ rate_covers)root_heap_paid)))))).
intros input ctxt s0 k((Leaves&Rows)&(D&Facts) &Counts&Env&Fund&Rootp)s Site Ms H en r t j At0 M E Good Work.
pose proof(Yn _ _ _ _ _ _ Site At0)as At.
set(x:=Qgk.room s);destruct(YlkO x)as[Lo Hi].
assert(Price:state_fixed+rate*space x<=YlkN s)by(unfold YlkN,root_base;change rate with YlkM;unfold YlkM,x in*;lia).
refine(N.le_trans _ _ _ _ Price).
destruct(N.eq_dec(clock en)0)as[Z|Live].
- rewrite Ybb in Work;exact(N.le_trans _ _ _(Ykp3 _ _ en j Z Work)(N.le_trans _ _ _ base_correct(N.le_add_r _ _))).
- refine(split_root_paid replay en QdoN.Ylhh rate root_paid(space x) (over sharper)_(Counts en At _)_ _ _ _ _ _ shade reserve _ _(YlkL x)en r t j(reached_root _ _)M E Good Work).
+reflexivity.
+lia.
+intros f ps p sh n D0 Q s1 r1 t1 i As;exact(Env f ps p sh n D0 Q s1 r1 t1 i(Yn _ _ _ _ _ _ At As)).
+vm_compute;reflexivity.
+vm_compute;reflexivity.
+intros s1 As;exact(Rootp s1(Yn _ _ _ _ _ _ At As)).
+intros s1 As M1;exact(shifted _ _ _ _(Fund s1(Yn _ _ _ _ _ _ At As)M1)).
+intros s1 As;refine(N.le_trans _ _ _ _ Lo);apply N.min_glb.
{ pose proof(Qdop.tail_blocks s s1 Ms H(Yn _ _ _ _ _ _ At0 As))as Bound.
unfold Qdo6.room,lift,x,Qgk.room in*;destruct(N.ltb _ _);lia. }
apply cap_space.
unfold start_setup in D;unfold Yf2 in Facts;cbv zeta in Facts;destruct Facts as(M0&Sites&_).
pose proof(Yae _ _ _ D)as B.
destruct(YgW(set_clock k s0)M0 B(YgY _(proj1 M0)Sites))as(Un&P).
exact(cap_arenas _ s1 0 M0 B Un P(N.le_0_l _) (Yn _ _ _ _ _ _ At As)).
+refine(YliX replay en reserve _(readers_ready replay en _ _ _)).
*intros f ps p sh n D0 Q s1 r1 t1 i As;exact(Env f ps p sh n D0 Q s1 r1 t1 i(Yn _ _ _ _ _ _ At As)).
*intros f ps p sh n D0 Q s1 r1 t1 i As;exact(Rows f ps p sh n D0 Q s1 r1 t1 i(Yn _ _ _ _ _ _ At As)).
*intros u R _;exact(Leaves en u At R).
Qed.
End QdpB.

Module QdpC.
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
Import Qak QaH QcN QXl Qaf QaZ Qaw QZ Qag Qbg QfI QF2 Qbf QU QY Qxd Qds Qbw Qac QaP Qay QaV QaZW Qbo QcK QKg QaN Qdb QaB QaY QrM QaC QaO Qae QaK QAE QH3 Qth QarH Qas QtN QbA Qbb Qck QaT Qax Qao QcP QkU QaCw ProtectedGlobal Qah QrR QbBQ Qaz2 QbBP Qaz1 Qat QaE Qab QbE.
Import QN QT Qc2 QG QQ QJ Qaa Qaj Qau Qde Qcn Qai QjN Qam Qqs Qqf Qmx Qi6 Qja QaM Qcf QvD QAk QuO QnM QhV Qij QeM QeO Qlh Qo8 Qoq QGj QE1 QGZ QBx QCT QH1 QFx QE6 Q7B QdLt Q9D.
Open Scope N_scope.
Import QN QT Qc2 QG QQ QJ Qaa Qaj Qau Qde Qcn Qai QjN Qam Qqs Qmx Qi6 Qja QaM Qcf QvD QAk QuO QnM QhV Qij QeM QeO Qo8 QGj QE1 QGZ QBx QCT QH1 QFx QE6 Q7B Q9D QiJ QdMM QSw QkJ QdMN QTQ QEM QyV QdMO QdMW QdLt QdMX QdMY Qfm Qoq Qlh QnU Qqf.
Open Scope N_scope.
Import Qb0 Qi0 QdMX QdMZ QdMa QmV Qbi Qqf Qaa QbS QhA Qo8 Quc QaX QG.
Import QU QcK QaP QQ Qzh QSZ QdM4 QkU QbBR QaC Qaz1 Qaz2 QbBP ProtectedGlobal QbW Qat QaE Qc7 QbK QcV.
Import Base Classical.
Import words alignment.
Import finite_map.
Import string.
Import extra.
Import mlstring.
Import panSem panProps.
Import panLang.
Import Ast.
Import QawJ QawF QbQ Qbb QbA Qa5 Qas QaI Qbj Qfi Qbo QaH Qae QT QU QQ QN QgS QaEo Qac QaQ Qao QaW QJ Qaq QZ Qad Qaf Qaa.

Import QawK Q42 QCS QdT Qih QawL QawM Qaw9 Q3f QVD QAS QwK Quz Qa2 QeA QawN.
Import Permutation.
Import QawQ QawP Qec Qej QawR QawH Qfi Qdj.
Import lemmas.
Import QeT Q7C Qsp Qec QcN QiX QgO QaC QaZn Qcr QY QaO.

Import QC6 QHQ Qcp Q6G Qmn Qnq QtN Qte QpK Q7Q QZD Ql2 QDq Q86 Qawh QiH QeP QIw Qib Qab Qyw QlS QGV QFk Qawi QbL QaB QD0 Qawp Qawo.

Import Qawq Qawr Qawt Q8O QT7 Qcq QbN Qcv Qax QfO QaS QG QzD Qawy QF2 QbD QVj Quz QgB QaN QcWn Qak QZ.

Import QPj QtP QpD Qc9 Qll QxH QdY QcK QaP Qa6q Qdl.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
 
Local Abbreviation listing:=(listed(Ykfn++Ykfl)).
Import QuO QI5 Qvx Qa5g Qas8 Qa5j QGz QXb QsD Qa3L.
Open Scope N_scope.
 
Import QdYJ.
Definition merge_program:prog 64:=Yh guestFn_merge_tx_into_block.
Definition cap_stage(p:prog 64):bool:=match p with Dec k _(panLang.Load One _)(Dec i _ _ _)=>bool_decide(k=strlit "cap") &&bool_decide(i=strlit "i")|_=>false end.
Fixpoint stage_of(p:prog 64):prog 64:=if cap_stage p then p else match p with Seq _ q|Dec _ _ _ q=>stage_of q|_=>Skip end.
Definition merge_stage:prog 64:=Eval vm_compute in stage_of merge_program.
Definition merge_scan:prog 64:=match merge_stage with Dec _ _ _(Dec _ _ _(Seq l _))=>l|_=>Skip end.
Definition merge_round:prog 64:=match merge_scan with While _ b=>b|_=>Skip end.
Local Abbreviation merge_guard:=(Cmp Less(Var Local(strlit "i"))(Var Local(strlit "cap"))).
Local Abbreviation finish:=(panLang.Return(Const(n2w 0))).
Example merge_stage_shape:merge_stage=Dec(strlit "cap")One(panLang.Load One(Op asm.Add[Var Local(strlit "outer");Const(n2w 24)]))
(Dec(strlit "i")One(Const(n2w 0))(Seq(While merge_guard merge_round)finish)).
Proof. reflexivity. Qed.
 
Definition merge_callee(x:N)(f:mlstring):option N:=
if decide(f=strlit "htab_union_into")then Some x else if decide(f=strlit "htab_item")then Some 53 else
if decide(f=strlit "htab_get")then Some 1255862677210 else if decide(f=strlit "htab_new")then Some 441 else
if decide(f=strlit "htab_set")then Some 51638118288547 else None.
 
Definition merge_step:N:=52893980966300.
Definition merge_counted n M:N:=100+5*union_counted n+(merge_step+union_counted n)*M.
Lemma merge_listing f n x:merge_callee x f=Some n ->f<>strlit "htab_union_into" ->listing f=Some n.
Proof.
unfold merge_callee;intros H N;destruct(decide _)as[E|_];[contradiction|].
repeat(destruct(decide _)as[->|_];[injection H as<-;vm_compute;reflexivity|]);discriminate H.
Qed.
Lemma unmarked {F}(valid:prog 64 ->state 64 F ->Prop):forall p,region_checks valid no_marks p.
Proof.
fix rec 1;intros p;destruct p;cbn[region_checks no_marks];try exact Logic.I;try solve[apply rec|split;apply rec].
destruct o as[[dst[[tag[key h]]|]]|];try exact Logic.I;apply rec.
Qed.
Section Count.
Context {F:Type}(s:state 64 F)(n:N).
Definition union_sites(n:N):Prop:=forall u,reached merge_program s YyF u ->
exists src c,Ya u(strlit "src")src/\Yj u src 24=panSem.Word c/\w2n c<=n.
Lemma merge_env:n<2^63 ->union_sites n ->@YiY F merge_program s(merge_callee(union_counted n)).
Proof.
intros Small Sites f ps p sh k D P;destruct(decide(f=strlit "htab_union_into"))as[->|N].
- unfold merge_callee in P;destruct(decide _)as[_|X]in P;[injection P as<-|contradiction].
assert(E:p=YyF).
{ assert(D0:FLOOKUP Yi(strlit "htab_union_into")=Some([(strlit "dst",One);(strlit "src",One)],(YyF,One)))by(vm_compute;reflexivity).
rewrite D0 in D;injection D as _<- _;reflexivity. }
subst p;intros u r t k At M;destruct(Sites u At)as(src&c&Src&C&Le).
exact(counted_union_work u src c n M Src C Le Small r t k).
- exact(Yfi _ _ _ _(YLt _ _ _ _ _ D(merge_listing f k _ P N))).
Qed.
Definition outer_entries(M:N):Prop:=forall u v,reached merge_program s merge_stage u ->
eval u(panLang.Load One(Op asm.Add[Var Local(strlit "outer");Const(n2w 24)]))=Some v ->exists c,v=ValWord c/\w2n c<=M.
Lemma round_quote x:exists k,region_quote no_marks no_loops(merge_callee x)merge_round=Some k/\k+4<=merge_step+x.
Proof.
eexists;split;[cbv -[N.max N.add N.mul];reflexivity|unfold merge_step;lia].
Qed.
Lemma round_budget:n<2^63 ->union_sites n ->Yb2 merge_program s merge_round(merge_step+union_counted n-4).
Proof.
intros Small Sites;destruct(round_quote(union_counted n))as(k&Q&Le).
intros u r t j At M E Good W.
pose proof(YQZ merge_program s no_marks _ _ _(merge_env Small Sites)(unmarked _ _)Q u r t j At M E Good W);lia.
Qed.
Lemma stage_budget M:n<2^63 ->union_sites n ->outer_entries M ->
Yb2 merge_program s merge_stage(20+(merge_step+union_counted n)*M).
Proof.
intros Small Sites Outer u r t k At Map;revert r t k.
assert(Go:Qc9.YbL u merge_stage(20+(merge_step+union_counted n)*M));[|exact Go].
pose proof At as At0;rewrite merge_stage_shape in At0|-*.
set(row:=merge_step+union_counted n)in*.
assert(Exact:Qc9.YbL u(Dec(strlit "cap")One(panLang.Load One(Op asm.Add[Var Local(strlit "outer");Const(n2w 24)]))
(Dec(strlit "i")One(Const(n2w 0))(Seq(While merge_guard merge_round)finish)))
((1+operand_steps(panLang.Load One(Op asm.Add[Var Local(strlit "outer");Const(n2w 24)]):exp 64))+((1+operand_steps(Const(n2w 0):exp 64))+
(1+((YI(While merge_guard merge_round)+(YI(While merge_guard merge_round)+(row-4))*M)+2))))).
{ apply Ykhk;intros v V.
destruct(Outer u v At V)as(c& -> &Le).
pose proof(reached_child _ _ _ _ _ _ At0(dec_run _ _ _ _ _ _ V eq_refl))as A1.
apply Ykhk;intros z Z;cbn[eval]in Z;injection Z as<-.
pose proof(reached_child _ _ _ _ _ _ A1(dec_run(strlit "i")One(Const(n2w 0))(Seq(While merge_guard merge_round)finish)(set_var(strlit "cap")(ValWord c)u)(ValWord(n2w 0))eq_refl eq_refl))as A2.
set(x:=set_var(strlit "i")(ValWord(n2w 0))(set_var(strlit "cap")(ValWord c)u))in*.
assert(Mx:mapped x)by exact Map.
apply(YGU _ finish _ 2 x Mx);[|exact(@Ye6 F _ YLt finish 2 eq_refl)].
intros r t k Run Good W.
pose proof(reached_child _ _ _ _ _ _ A2(seq_left_run _ _ _))as A3.
eapply N.le_trans;[|apply N.add_le_mono_l,N.mul_le_mono_l;exact(N.le_trans _ _ _(Ye7h c)Le)].
refine(@Ye7i F merge_program s(strlit "i")(strlit "cap")merge_round(row-4)(fun _=>True)_ _ _ _ x t(n2w 0)c r k A3 Mx Logic.I _ _ _ Run Good W).
- intros;exact Logic.I.
- intros;exact Logic.I.
- vm_compute;reflexivity.
- vm_compute;reflexivity.
- unfold x,Ya;cbn[locals set_var set_locals];rewrite !FLOOKUP_UPDATE;reflexivity.
- unfold x,Ya;cbn[locals set_var set_locals];rewrite !FLOOKUP_UPDATE;reflexivity.
- intros st v Rs Ms _ _ _ _ r1 t1 j1 E1 G1 W1;exact(round_budget Small Sites st r1 t1 j1 Rs Ms E1 G1 W1). }
intros r t k Run Good W;pose proof(Exact r t k Run Good W)as B.
assert(S1:operand_steps(panLang.Load One(Op asm.Add[Var Local(strlit "outer");Const(n2w 24)]):exp 64)=4)by reflexivity.
assert(S2:operand_steps(Const(n2w 0):exp 64)=1)by reflexivity.
assert(S3:YI(While merge_guard merge_round)=4)by reflexivity.
rewrite S1,S2,S3 in B;assert(4<=row)by(unfold row,merge_step;lia).
replace(4+(row-4))with row in B by lia;lia.
Qed.
Definition stage_mark(k:N)(p:prog 64):option N:=if cap_stage p then Some k else None.
Lemma program_quote k x:exists m,region_quote(stage_mark k)no_loops(merge_callee x)merge_program=Some m/\m<=80+5*x+k.
Proof.
eexists;split;[cbv -[N.max N.add N.mul];reflexivity|lia].
Qed.
 
Theorem merge_counted_work M:mapped s ->n<2^63 ->union_sites n ->outer_entries M ->
Qc9.YbL s merge_program(merge_counted n M).
Proof.
intros Map Small Sites Outer r t j E Good W.
set(k:=20+(merge_step+union_counted n)*M).
destruct(program_quote k(union_counted n))as(m&Q&Le).
assert(Marks:region_checks(reached merge_program s)(stage_mark k)merge_program).
{ apply YUJ;intros q c In.
assert(L:marked_regions(stage_mark k)merge_program=[(merge_stage,k)])by reflexivity.
rewrite L in In;destruct In as[X|[]];injection X as<- <-;exact(stage_budget M Small Sites Outer). }
pose proof(YQZ merge_program s(stage_mark k)_ _ _(merge_env Small Sites)Marks Q s r t j(reached_root _ _)Map E Good W)as B.
unfold merge_counted,k in*;lia.
Qed.
End Count.
End QdpC.

Module QdpD.

Import Base Classical.
Import words.
Import lemmas.
Import finite_map.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qjn QjD Qc5 QN QT QJ Qaf Qax QFJ QU Qaa QY Qbl.
Open Scope N_scope.
Local Abbreviation body:=(Yh guestFn_merge_tx_into_block).
Import asm.
Import Qaqf QWv QaH QDi Qak Qbx QarT QLL QfF QdT Qay Qbg Qdb.
Local Abbreviation union_body:=(Yh guestFn_htab_union_into).
Local Abbreviation setter:=(Yh guestFn_htab_set).
Import QWw QarY QaQ QaW QDi Qaq QZ QaB Qay Qah QhV QI5 Qas9 QaZ QaN Qhm QnM Qjw QFJ Qac QdLq QQ Qb1 QdLp QeG Qas Qbt Qb9 QaI Qbb Qa5 Qdj.

Local Opaque Yi evaluate.

Import Qvw Qaz QgE Qbs Qcl QaI Qcr Qf3 Q2G QdPQ QdPS QdNI QdNK QG Qc9 Qab.

Theorem wd_merge_bound {F}(initial x:state 64 F)bs pl rows n bo arr tx log builder:
mapped initial ->reached QG.entry_call initial merge_program x ->
YaZ x bs pl rows n bo arr tx log builder ->Ypz x ->
YbL x merge_program QdYJ.YlGD.
Proof.
intros M A Tables Empty.
destruct(Ykx9 x bs pl rows n bo arr tx log builder Tables)as(hp&old&fresh&Top&_).
pose proof(YkxG initial x hp _ bs tx _ old fresh M A Top Empty)as Zero.
pose proof(Ykmh initial x hp _ bs tx _ old fresh M A Top Zero)as Sites.
exact(QdpC.merge_counted_work x 3145727 0(path_mapped _ _ _ _ M A)ltac:(vm_compute;reflexivity)Sites Zero).
Qed.
End QdpD.

Module QdpE.
Import QcR QbO1 Qar QbR.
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
Import QagM Qbg QaB QT Qaag QU QQ Qab Qaf QJ Qac Qfd Qbo QN Qad Qam Qae.
Import alignment.
Open Scope N_scope.
Import Qc9.
Definition YlkP {F} root(s:state 64 F):=forall e,reached root s(Yh guestFn_destroy_storage)e ->Qc9.YbL e(Yh guestFn_destroy_storage)8000000000000.
Local Opaque evaluate Yi guestAst.
Import SourceSemantics Parameters.
Import QagN Qcmn Qcmj QbNx QbNv Qauo Qaad Qgm QDi Qai QG Qaf QbV Qaj Qay Qaak QY QZ Qak QgO QRg QAa QaK QgB QYj Qcmk Qcml.
Local Abbreviation credit_body:=(Yh guestFn_create_ether).
Local Abbreviation commit_body:=(Yh guestFn_modify_state_commit).
Import Qcmo QdPV Qlk QjF QOo Q21 QXb Qbp QRD Qao Quf Qax Qci Qaa Qc9 QaT.
Local Abbreviation getter:=(Yh guestFn_get_account).
Definition wd_writer_ready {F}(s:state 64 F)addr:=
(forall en loaded value,reached credit_body s getter en ->Yl en=Yl s ->
Ya en(strlit "addr")addr ->evaluate(getter,en)=(Some(panSem.Return value),loaded) ->
exists hp,Yo loaded hp/\aligned 3 hp/\w2n hp<=w2n Yz) ->
forall x,reached credit_body s writer_commit x ->
exists en loaded value hp next,
reached credit_body s getter en/\Yl en=Yl s/\Ya en(strlit "addr")addr/\
evaluate(getter,en)=(Some(panSem.Return value),loaded) /\
Ya x(strlit "addr")addr/\Ya x(strlit "a")hp/\fresh_output loaded x hp next/\table_heap_frame loaded x hp next.
Definition wd_reach:=Eval vm_compute in Yud credit_body.
Example wd_paths:
forallb(Ywg[strlit "modify_state_commit"]YkO(no_destroy wd_reach))(functions guestAst)=true/\
excludes_site YkO(no_destroy wd_reach)credit_body=true/\
forallb(YaG other_commit(in_list wd_reach))(functions guestAst)=true/\
excludes_site other_commit(in_list wd_reach)credit_body=true.
Proof. vm_compute;repeat split;reflexivity. Qed.
Example wd_call:FLOOKUP Yi(strlit "modify_state_commit")=Some([(strlit "addr",One);(strlit "a",One)],(commit_body,One)).
Proof. vm_compute;reflexivity. Qed.
Import Qax.
Theorem cheap_through {F} names allow root(s:state 64 F):
forallb(Ywg names YkO allow)(functions guestAst)=true ->excludes_site YkO allow root=true ->code s=Yi ->
(forall f c x args b ls rt,named names f=true ->reached root s c x ->YN c f args ->QJ.entry_call x f args b ls rt ->
YlkP b(set_locals ls(dec_clock x))) ->YlkP root s.
Proof.
intros Closed Ok C All e At.
destruct(YtY names YkO allow Closed root s(Yh guestFn_destroy_storage)e C Ok At ltac:(vm_compute;reflexivity))
as(f&c&x&args&b&ls&rt&N&Ac&Here&En&In).
exact(All f c x args b ls rt N Ac Here En e In).
Qed.

Theorem wd_credit_destroys input ctxt s0 k out s bo arr idx w ca:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start Yas out ->reached Yas out credit_body s ->
withdrawal_complete_tables_layout s bo arr idx w ->w2n(w_bs w)<=w2n bo ->sourceBase<=w2n ca ->w2n ca+27<=w2n(w_bs w) ->Ya s(strlit "addr")ca ->
YD QG.entry_call start 0 ->YC QG.entry_call start 0 ->
wd_writer_ready s ca ->YlkP credit_body s.
Proof.
intros D start Out Site Input Order Lo HiKey Akey U P Ready.
assert(Map:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YR guestAst _ s0 D)]).
pose proof(path_mapped _ _ _ _ Map Out)as Mo;pose proof(path_mapped _ _ _ _ Mo Site)as M.
assert(Read:forall g z val,reached credit_body s getter g ->Yl g=Yl s ->Ya g(strlit "addr")ca ->
evaluate(getter,g)=(Some(panSem.Return val),z) ->withdrawal_complete_tables_layout z bo arr idx w).
{ intros g z val At E Key Run;exact(output_withdrawal_account_complete_layout input ctxt s0 k out g z bo arr idx w ca 0 val D Out
(Yn _ _ _ _ _ _ Site At)(complete_tables_at_frame_layout s g _ _ _ _ E Input)Order Lo HiKey Key U P Run(N.le_0_l _)). }
destruct wd_paths as(Cl&Cr&Sites&Root).
refine(cheap_through[strlit "modify_state_commit"](no_destroy wd_reach)credit_body s Cl Cr(proj1 M)_).
intros f x0 x args b0 ls0 rt0 N0 Ac Here En.
unfold named in N0;cbn[existsb]in N0;apply orb_true_iff in N0 as[N0|N0];[|discriminate N0];apply bool_decide_spec in N0;subst f.
pose proof(Qci.entry_body _ _ _ _ _ _(YP _ _(proj1 M)_ _ Ac)En)as Id;change(b0=commit_body)in Id;subst b0.
pose proof(YbK _ _ _ _ _ _ _ _ _ Ac Here En)as At.
assert(Point:x0=writer_commit).
{ pose proof(Qax.YaT _ _ Sites credit_body s x0 x(proj1 M)Root Ac)as Not;unfold other_commit in Not.
assert(Inv:QGf.invokes(strlit "modify_state_commit")x0=true)by(destruct x0;try contradiction Here;destruct Here as(-> &_);reflexivity).
rewrite Inv in Not;cbn[andb]in Not;apply Bool.negb_false_iff in Not;exact(writer_point_shape _ Not). }
subst x0.
assert(Pos:forall en loaded value,reached credit_body s getter en ->Yl en=Yl s ->
Ya en(strlit "addr")ca ->evaluate(getter,en)=(Some(panSem.Return value),loaded) ->
exists hp,Yo loaded hp/\aligned 3 hp/\w2n hp<=w2n Yz).
{ intros g z val V E Arg Get.
destruct(proj1(Read g z val V E Arg Get))as(ptr&aa&dd&ee&Ptr&Align&Lim&_).
exists ptr;auto. }
destruct(Ready Pos x Ac)as(g&z&val&hp&top&Visit&E&Arg&Get&Ax&Ap&Fresh&Frame).
set(u:=set_locals ls0(dec_clock x))in*.
assert(A:Ya u(strlit "addr")ca/\Ya u(strlit "a")hp).
{ pose proof En as(vs' &Args' &Lookup' &_);destruct Here as(_& <-).
cbn[extra.OPT_MMAP eval]in Args';rewrite Ax,Ap in Args';injection Args' as<-.
unfold lookup_code in Lookup';rewrite(YP _ _(proj1 M)_ _ Ac),wd_call in Lookup'.
destruct(_&&_)%bool in Lookup';[|discriminate Lookup'];injection Lookup' as<- <-;split;reflexivity. }
destruct Fresh as[H N Al Span Names Dom Byte Keep _].
assert(After:withdrawal_tables x bo arr idx w).
{ refine(Yd4N z x bo arr idx w hp top(proj1(Read g z val Visit E Arg Get))H N Al Span _ Dom Byte _).
- intros key I;apply Names;intro Eq;subst key;cbn in I;intuition discriminate.
- intros a Old _;exact(table_older_words _ _ _ _ Frame a Old). }
intros e Path r t j Run Ok Work.

exact(YkxJ u e bo arr idx w ca hp(path_mapped _ _ _ _ M At)
(YAs x u _ _ _ _ eq_refl After)Lo HiKey(proj1 A)(proj2 A)Path r t j Run Ok Work).
Qed.
End QdpE.

Module QdpF.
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
Import QhI QkL QK9 QNi Qpw Qyf QmM QxR Qyc QwV QtV QxY QJu Qrp Q21 QjF QJ QQ QN QT Qaa Qc9.
Open Scope N_scope.
Import QdpE.
Local Abbreviation credit_body:=(Yh guestFn_create_ether).
Import QcV.

Definition wd_clear:=(strlit "destroy_storage",8000000000000)::(strlit "decode_account_from_leaf",Qdnn.leaf_cost)::Qdeo.decoder_rows.
Definition names_wd:=List.map strlit["ws_get_account_optional";"get_pre_state_account_optional";"get_account_optional";"get_account";"destroy_account";"modify_state_commit"].
Definition wd_map P:=List.fold_left(Ykdv P)names_wd(YQl P).
Lemma wd_env_ok {F} root(start:state 64 F)P:List.Forall(YbV root start)P ->YiY root start(YaX(wd_map P)).
Proof.
intro G;unfold wd_map;apply(Ykbe(Ykdv P) (fun w=>YiY root start(YaX w)) (fun w f=>Yke0 root start P w f)).
exact(Y5d root start P G).
Qed.
Definition wd_cost P(p:prog 64):option N:=option_map QkL.rc(QmM.cost(QkL.known(wd_map P)sharp_rows)Yg4 40 p[]).


Definition wd_credit_price:N:=450257744325091.
Print wd_credit_price.
Example wd_credit_check:wd_cost wd_clear credit_body=Some wd_credit_price.
Proof. vm_compute;reflexivity. Qed.
Lemma wd_cost_sound {F} root(start:state 64 F)P p n:
List.Forall(YbV root start)P ->wd_cost P p=Some n ->Yb2 root start p n.
Proof.
intros G Q;unfold wd_cost in Q;destruct(QmM.cost _ _ _ _ _)as[o|]eqn:C;[injection Q as<-|discriminate Q].
exact(QmM.Yajj root start Yuj Yg4 YOv Ykdz sharp_rows _ 40 _ o(YYo F) (wd_env_ok _ _ _ G)C).
Qed.
Local Opaque wd_cost.
Lemma wd_create {F}(s:state 64 F):
mapped s ->YlkP credit_body s ->YbL s credit_body wd_credit_price.
Proof.
intros M D.
assert(G:List.Forall(YbV credit_body s)wd_clear).
{ constructor;[|constructor;[|apply Qdeo.decoder_given]].
intros ps p sh Lookup.
assert(E:FLOOKUP Yi(strlit "destroy_storage")=Some([(strlit "addr",One)],(Yh guestFn_destroy_storage,One)))by(vm_compute;reflexivity).
cbn[fst]in Lookup;rewrite E in Lookup;injection Lookup as<- <- <-.
intros u r t k At _;exact(D u At r t k).
refine(Qq1.Yg2 credit_body s "decode_account_from_leaf" _ _ _(Yfi _ _ _ _(@Qdnn.account_price F))).
vm_compute;reflexivity. }
intros r t k;exact(wd_cost_sound credit_body s wd_clear credit_body wd_credit_price G wd_credit_check s r t k(reached_root _ _)M).
Qed.
End QdpF.

Module QdpG.
Import Base.
Import words.
Import finite_map.
Import list.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QbW Qat QN QT QU QQ QbS QcV QhI QkL QK9 QNi Qpw Qyf QmM QxR Qyc QwV QtV QxY QdOK Qc2.
Open Scope N_scope.

Import Qas9 QxR QaE Qc7 Qat Qc2 QT QN QQ QbW Qnn Qav Qc9 QbS QBr QxH QbK QoW QcV QBB Qa0Y QpD Qa3I QAq Qa3L QCf QuO Qa5j Qas8 Qa5f Qa5i Qa5h QkJ QdY QaN QU Qc5 Qdj QaH QaG QaZ QnM Qvx QJ Qa5b Qa5g QhV QGz QI5 QWk.
Open Scope N_scope.
 


Definition credited:=Yuj|+ (strlit "ws_account_leaf",Qdc7.leaf_steps) |+ (strlit "decode_account_from_leaf",Qdnn.leaf_cost) |+ (strlit "htab_set",QdYH.YlG9) |+ (strlit "get_code",QdeT.YlSr).
Lemma YlkQ F:@Yds F(YaX credited).
Proof.
unfold credited.
eapply QSZ.Ykak;[|vm_compute;reflexivity|exact(@QdeT.YlSs F)].
eapply QSZ.Ykak;[|vm_compute;reflexivity|exact(QdYH.YlGA F)].
eapply QSZ.Ykak;[| |exact(@Qdnn.account_price F)].
- eapply QSZ.Ykak;[exact YOv| |exact(Qdc7.YlMA F)].
vm_compute;reflexivity.
- vm_compute;reflexivity.
Qed.
Definition account_plan:list step:=[Sink 300 "ws_get_account_optional";Row 40 "u256_byte_length" [top];Sink 300 "htab_item";Sink 300 "lst_new";Sink 300 "lst_push";Sink 300 "bal_ensure_account";Row 40 "memcpy" [top;top;(40,40)];Row 40 "memcpy" [top;top;(24,24)];Row 40 "memcpy" [top;top;(16,16)];Row 60 "lst_upsert_idx" [top;(40,40);top];Row 60 "lst_upsert_idx" [top;(24,24);top];Row 60 "bal_list_remove_idx" [top;(40,40);top];Row 60 "bal_list_remove_idx" [top;(16,16);top];Row 60 "bal_list_remove_idx" [top;(24,24);top];Row 60 "bal_remove_change" [top;(16,16);(40,40);top];Row 60 "bal_remove_change" [top;(24,24);(16,16);top];Row 60 "bal_remove_change" [top;(32,32);(24,24);top];Sink 300 "add_balance_change";Sink 300 "add_nonce_change";Sink 300 "add_code_change";Sink 300 "bal_remove_change";Sink 300 "get_pre_tx_account";Sink 300 "idx_start_account"].
Definition accounted:state2:=List.fold_left(Yksg trial_text)account_plan(credited,sharp_rows).
Definition row_price:option N:=option_map rc(cost(known(fst accounted) (snd accounted)) (Yksd trial_text(fst accounted) (snd accounted)60)60 YdC[]).
Definition account_row_price:N:=Eval vm_compute in match row_price with Some n=>n|None=>0 end.
Print account_row_price.
Lemma row_price_checked:match row_price with Some n=>n=?account_row_price|None=>false end=true.
Proof. vm_cast_no_check(eq_refl true). Qed.
Local Opaque account_plan Yuj sharp_rows cost known Yksd YdC.
Lemma row_price_eq:row_price=Some account_row_price.
Proof. pose proof row_price_checked as H;destruct row_price as[n|];[|discriminate H];apply N.eqb_eq in H;rewrite H;reflexivity. Qed.
Lemma accounted_good F:good F accounted.
Proof. unfold accounted;apply(Yksi F _(trial_text_ok F));split;[exact(YlkQ F)|exact(YYo F)]. Qed.
Theorem account_row_work F:@Ycm F YI YdC account_row_price.
Proof.
intros s r t k M E Nt W;pose proof row_price_eq as Q;unfold row_price in Q;destruct(cost _ _ _ _ _)as[o|]eqn:C;[|discriminate Q];cbn[option_map]in Q;injection Q as<-.
destruct(accounted_good F)as[Env All].
exact(proj1(cost_sound _ _ 60%nat _ s[]o(known_ok F _ _ Env All) (Ykse F _ 60%nat _ _(trial_text_ok F)Env All)M(knows_none F s)C r t k E Nt W)).
Qed.
Local Opaque evaluate source_work Yb3.
 
Definition account_region_price tail:N:=YI YVw+(YI Ye87+(1+(Ye7w account_row_price(YDJ 24)YdC+tail))).
Theorem account_region_at {F} root(start:state 64 F)tail:builder_counts root start ->YDx(YQT root start)Yb3 tail ->
YDx(YQT root start)YVw(account_region_price tail).
Proof.
intros Tables Tail;
intros s r t k[R A]M;destruct(account_count_bound _ _ Tables _ R M A)as(tab&pos&Aw&Slot&Count).
unfold account_region_price;rewrite account_scan_shape in R|-*.
eapply(Y7Z _ _ _ _ _ _ _ _ _ _ _ R);intros v V AfterCap u res j.
pose proof(YOJ _ _ _ _ _ Aw Slot V)as ->.
eapply(Y7Z _ _ _ _ _ _ _ _ _ _ _ AfterCap);intros z Z BeforeLoop finish exit_ h.
cbn[eval]in Z;injection Z as<-.
apply(@Ye7x F root start _ YdC Yb3 pos account_row_price tail(YDJ 24)).
- exact(f_equal fst builder_outer_controls).
- intros s0 r0 t0 k0 _ M0;exact(account_row_work F s0 r0 t0 k0 M0).
- exact Tail.
- exact BeforeLoop.
- exact M.
- exact A.
- unfold Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide _);congruence.
- unfold Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;vm_compute;reflexivity.
- exact Count.
Qed.
Definition builder_price tail:N:=YI YpV+(YI Ye89+account_region_price tail).
Theorem builder_at {F} root(start:state 64 F)tail:builder_counts root start ->YDx(YQT root start)Yb3 tail ->
YDx(YQT root start)YpV(builder_price tail).
Proof.
intros Tables Tail s r t k[R A]M;unfold builder_price;rewrite builder_entry_shape in R|-*.
eapply(Y7Z _ _ _ _ _ _ _ _ _ _ _ R);intros v V AfterIdx u res j.
eapply(Y7Z _ _ _ _ _ _ _ _ _ _ _ AfterIdx);intros z Z AtAccount finish exit_ h.
exact(account_region_at _ _ tail Tables Tail _ exit_ finish h(conj AtAccount A)M).
Qed.
End QdpG.

Module QdpH.
Import Base.
Import words.
Import finite_map.
Import list.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QbW Qat QN QT QU QQ QbS QcV QhI QkL QK9 QNi Qpw Qyf QmM QxR Qyc QwV QtV QxY QdOK Qc2.
Open Scope N_scope.

Import Qas9 QxR QaE Qc7 Qat Qc2 QT QN QQ QbW Qnn Qav Qc9 QbS QBr QxH QbK QoW QcV QBB Qa0Y QpD Qa3I QAq Qa3L QCf QuO Qa5j Qas8 Qa5f Qa5i Qa5h QkJ QdY QaN QU Qc5 Qdj QaH QaG QaZ QnM Qvx QJ Qa5b Qa5g QhV QGz QI5 QWk.
Open Scope N_scope.
Import QdpG QGZ QFx QdLt.
Definition wd_tail_cost:=YI Yb3+YkZB 0.
Lemma widen_empty {F} root(start:state 64 F)p key n:
count_at_site root start p key 0 ->count_at_site root start p key n.
Proof.
intros Z s At M A;destruct(Z _ At M A)as(tab&pos&H&S&L);exists tab,pos;split;[exact H|split;[exact S|lia]].
Qed.
Theorem wd_builder {F} root(start:state 64 F):
count_at_site root start YVw(strlit "aw") (YDJ 24) ->
YkZ9 root start 0 ->YkZh root start 0 ->
YDx(YQT root start)YpV(builder_price wd_tail_cost).
Proof.
intros Acc Out Inn;apply builder_at.
- constructor;[exact Acc|apply widen_empty;exact Out|apply widen_empty;exact Inn].
- intros s r t k[R A]M;unfold wd_tail_cost;rewrite storage_tail_shape in R|-*.
eapply(Y7Z _ _ _ _ _ _ _ _ _ _ _ R);intros v V Rc u res j.
exact(YkZJ root start 0 Out _ res u j(conj Rc A)M).
Qed.
Definition YlkR:=Eval vm_compute in builder_price wd_tail_cost.
Print YlkR.
Example wd_builder_price:builder_price wd_tail_cost=YlkR.
Proof. vm_compute;reflexivity. Qed.
End QdpH.

Module QdpI.

Import Base Classical.
Import words.
Import finite_map.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qc2 QT QN QQ Qat QaE Qc7 QbS QbW Qnn QbK QcV QkJ QBB Qa5h Qav Qa5c Qa5Z Qa5f Q5z Qa5i QGl QWk Q4R QWW QjN QaN QU QaZ QaH Qa5b Qa5g QnM Qvx QhV QGz QI5 QJ Qaa QuO QGj.
Open Scope N_scope.
Local Opaque Yi evaluate.

Import QGZ QdLt QdpG QdpH Qc9 Qa5j QdNI.
Lemma wd_env {F} (valid:prog 64 ->state 64 F ->Prop)b c:
YDx valid(Yh guestFn_update_builder_from_tx)b ->
YDx valid merge_program c ->YaN2 valid(YbqP b c).
Proof.
intros B C f ps p sh n L Q;unfold YbqP in Q;destruct(decide _)as[->|other].
- injection Q as<-.
assert(D:FLOOKUP Yi(strlit "update_builder_from_tx")=Some([],(Yh guestFn_update_builder_from_tx,One)))by(vm_compute;reflexivity).
rewrite D in L;injection L as _<- _;exact B.
- destruct(decide _)as[->|];[injection Q as<-|discriminate].
assert(D:FLOOKUP Yi(strlit "merge_tx_into_block")=Some([],(Yh guestFn_merge_tx_into_block,One)))by(vm_compute;reflexivity).
rewrite D in L;injection L as _<- _;exact C.
Qed.
Definition wd_inc_price:N:=6+YlkR+QdYJ.YlGD.
Example wd_inc_checked:Ymv(YbqP YlkR QdYJ.YlGD)0 YhM=Some wd_inc_price.
Proof. vm_compute;reflexivity. Qed.
Theorem wd_inc_work {F} root(start:state 64 F):
count_at_site root start YVw(strlit "aw") (YDJ 24) ->
YkZ9 root start 0 ->YkZh root start 0 ->
(forall st,reached root start merge_program st ->YbL st merge_program QdYJ.YlGD) ->
YDx(YQT root start)YhM wd_inc_price.
Proof.
intros Ac Out Inn Price.
pose proof(wd_builder root start Ac Out Inn)as B;rewrite wd_builder_price in B.
assert(C:YDx(YQT root start)merge_program QdYJ.YlGD).
{ intros s r t k[At _]_;exact(Price s At r t k). }
refine(@QJ.YaN5 F(YQT root start) (arena_check YS8)_(counted_loop_extra(YbqP YlkR QdYJ.YlGD)0)_(wd_env _ _ _ B C)YhM _ _ wd_inc_checked).
- intros a st b u S Ms[R A]Step;split;[eapply reached_child;eassumption|exact(@Yatf F YS8 _ _ _ _ Yatk S Ms A Step)].
- apply Yath;[|exact(f_equal snd incorporation_arena_checks)].
intros g b Safe extra L st res u j _ Ms Run Ok Work;exact(YaEE _ _ _ _ st j L(proj1 Ms)Work).
Qed.
End QdpI.

Module QdpJ.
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
Import QhI QkL QK9 QNi Qpw Qyf QmM QxR Qyc QwV QtV QxY QJu Qrp Q21 QjF QJ QQ QN QT Qaa Qc9.
Open Scope N_scope.
Local Abbreviation credit_body:=(Yh guestFn_create_ether).
Import QdpF QdPI QdpI QbOC Qc1.
Definition wd_rates:=[(strlit "create_ether",wd_credit_price);(strlit "incorporate_tx_into_block",wd_inc_price)].
Definition wd_iter_rate:N:=wd_credit_price+796.
Definition wd_end_rate:N:=wd_inc_price+4.
Example wd_rates_ok:wd_cost wd_rates withdrawal_iteration=Some wd_iter_rate/\
wd_cost wd_rates wtail=Some wd_end_rate/\wd_cost wd_rates Qc1.fresh_tx_call=Some 3706.
Proof. vm_compute;repeat split;reflexivity. Qed.
Local Opaque wd_cost.
Theorem wd_parts {F} root(start:state 64 F):
Yb2 root start credit_body wd_credit_price ->
Yb2 root start(Yh guestFn_incorporate_tx_into_block)wd_inc_price ->
Yb2 root start withdrawal_iteration wd_iter_rate/\
Yb2 root start wtail wd_end_rate/\
Yb2 root start Qc1.fresh_tx_call 3706.
Proof.
intros Credit Inc.
assert(G:List.Forall(YbV root start)wd_rates).
{ constructor.
- intros ps p sh Lookup.
assert(E:FLOOKUP Yi(strlit "create_ether")=Some([(strlit "addr",One);(strlit "amount",Comb[One;One;One;One])],(credit_body,One)))by(vm_compute;reflexivity).
cbn[fst]in Lookup;rewrite E in Lookup;injection Lookup as<- <- <-;exact Credit.
- constructor;[|constructor].
intros ps p sh Lookup;cbn[fst]in Lookup;rewrite Ykwu in Lookup;injection Lookup as<- <- <-;exact Inc. }
destruct wd_rates_ok as(A&B&C).
split;[exact(wd_cost_sound _ _ _ _ _ G A)|split;[exact(wd_cost_sound _ _ _ _ _ G B)|exact(wd_cost_sound _ _ _ _ _ G C)]].
Qed.
End QdpJ.

Module QdpK.
Import Qbf Qaz Qai QZ.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ Qaf Qah QU Qby.
Import Parameters.
Import Qa9 Qbk QG Qay QQ Qa1 Qaa QaT Qdb.
Import SourceSemantics.
Import Qab Qaj.
Import lemmas.
Import Qau QY Qan QaB Qd6 Qcr Qca.
Import alignment.
Import QgB.
Import extra.
Import option.
Import Qcc Qar QrN.
Import asm.
Import list.
Import alist.
Import QcB Qh8.
Import ffi.


Import QKd QeE QGN.

Import Qh5.

Import QRg QYF Qds QZM QZB Qrr QS0 Q0k QWd QeG QLG Q0l Qtf QZZ QY9 QRu.

Import Q0N.


Import QPi QZE QVP QVI QZR QMJ Q00 Q0M Qh8 QfP Q1n QVr QeQ Qwt Qrm Qb0 Qam QcH Qab QaM QaV QeD Qd6 Qem Qdf QqK Qac QPl Qbo Qdb Qbl Qdq Qev Qdw Qlz QgE Qbt Qnl Qic QaO QuB QT Qah QU Qcc Qan QmK QQ Qaf Qc1 QJ QN QdS QjY Qay Qgm QDi Qas Qaq Qdc Qcj Qb1 QaW Qbd Qbb QaH QgO QaC Qcr QY QZ QbV Qar QG Qaa Qcd QcL QhF QV5 QeW QoG Qa5 Qad Qai QaQ Qq4 QbQ QdE QIZ Qax Qa9 QbA QcM Qol Qcl Qbs Qjb Qae Qm1 QtY Qwh Qqe QaS Qcs QCh Qre Qvb Q1o Q1E QlK Qbk.
Import HostMemory.
Import QP2 Q0B QQV.

Import Qez QrN Qd7 QPi Q1i QYj Q0C Qg6 QeP QjI Qbj.


Import QU9 QdLq.
Open Scope N_scope.
Local Opaque Yi guestAst.
Strategy opaque[Yrp sys_allowed].
Local Abbreviation sysbody:=(Yh guestFn_process_unchecked_system_transaction).
Local Abbreviation wb:=(Yh guestFn_process_withdrawals).


Import QdPI QdPc QdPb Qa2 Qoo Qel Qci Qg6 QbOC QdpJ QdRD QdpF QdpI Qc9 QGz Qat QdXU.
Definition withdrawal_cost:=1+(3706+((1+operand_steps(panLang.Load One(panLang.Op asm.Add[Var Local(strlit "pl");panLang.Const(n2w 56)]:exp 64)))+
((1+operand_steps(panLang.Load One(panLang.Op asm.Add[Var Local(strlit "pl");panLang.Const(n2w 48)]:exp 64)))+
((1+operand_steps(panLang.Const(n2w 0):exp 64))+(1+(wd_loop_cost wd_iter_rate+wd_end_rate)))))).
Theorem wd_local_work input ctxt s0 k bo arr pl rows n bs cell s:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
YD QG.entry_call start 0 ->YC QG.entry_call start 0 ->
reached QG.entry_call start wb s ->
Ya s(strlit "pl")pl ->YbP s bo arr pl rows n bs cell ->
Yb2 wb s(Yh guestFn_create_ether)wd_credit_price ->
Yb2 wb s(Yh guestFn_incorporate_tx_into_block)wd_inc_price ->
YbL s wb withdrawal_cost.
Proof.
intros D start U P Site Pls CatS Credit Inc.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YR guestAst _ s0 D)]).
assert(Base:base_addr start=n2w sourceBase)by exact(Yae _ _ _ D).
pose proof(path_mapped _ _ _ _ M Site)as Ms.
destruct(wd_parts wb s Credit Inc)as(Iter&EndWork&FreshWork).
destruct CatS as((Bs&Low&Plend&Rlow&Rend&Rslot&Nslot) & (idx&O) &InputIndex&
hp&directory&parts&records&zones&keybuf&floor&Dir&Views&HeapFloor&FloorRange&BufName&SkEnd&BRegion&CellRegion&BufRegion&SkRegion).

rewrite wb_shape;unfold withdrawal_cost;apply Yzh.
{ intros r t j;apply(FreshWork s r t j);[eapply reached_child;[apply reached_root|rewrite wb_shape;apply seq_left_run]|exact Ms]. }
intros mid New.
assert(Fresh:reached QG.entry_call start Qc1.fresh_tx_call s)by(eapply reached_child;[exact Site|rewrite wb_shape;apply seq_left_run]).
assert(Cut0':0<=clock s)by lia.
destruct(Yg25 start s mid 0 bo arr idx M Base Fresh U P Cut0' New O)as(w&suffix&stop&W&Passive).
destruct(YtI start s mid 0 M Base Fresh U P Cut0' New)as(base&H&T&G&Dom&Byte&Older).
pose proof W as(mid_heap&a&d&e&Hm&Al&Hi&SkW&J&Cap&Bb&Ts&_&_&_&_&_&_&Bgap&Btend&Lr&Lw&Ls&End&_);rewrite G,Bs in Bb;injection Bb as Eq;rewrite T in Ts;injection Ts as Ts.
assert(Field:forall off,off<=56 ->Yj mid pl off=Yj s pl off).
assert(Bfit:w2n bs<=w2n base)by(rewrite Eq,Ts;lia).
{ intros off Bound;unfold Yj;apply Older;rewrite Yq by(pose proof(w2n_lt base);lia);lia. }
assert(Plm:Ya mid(strlit "pl")pl)by(unfold Ya;rewrite(YhE _ _ _ _ New);exact Pls).
assert(At:reached wb s wrest mid)by(eapply reached_child;[apply reached_root|rewrite wb_shape;apply seq_right_run;exact New]).

destruct wrest_shape as(e1&e2&Sh& -> & ->);rewrite Sh in At|-*.
intros r t j;eapply(Y7Z _ _ _ _ _ _ _ _ _ _ _ At);intros cnt ReadN A1 y res h.
pose proof(withdrawal_field_read mid pl 56 n cnt Plm(eq_trans(Field 56 ltac:(lia))Nslot)ReadN)as ->.
eapply(Y7Z _ _ _ _ _ _ _ _ _ _ _ A1);intros ptr ReadP A2 y2 res2 h2.
eapply(Y7Z _ _ _ _ _ _ _ _ _ _ _ A2);intros i Zv A3 y3 res3 h3.
cbn[eval]in Zv;injection Zv as<-.
match type of A3 with reached _ _ _ ?st=>set(b:=st)in*end.
assert(Nlim:w2n n<=5719505)by(change(w2n mid_heap<=2952790016)in Hi;change(2701131776<=w2n rows)in Rlow;rewrite Eq in Rend;lia).
assert(Nw:Ya b(strlit "nwd")(n2w(w2n n)))by(rewrite n2w_w2n;unfold b;repeat first[apply YaS|apply Yat;[discriminate|]]).
assert(Lp:reached wb s(While withdrawal_guard withdrawal_iteration)b)by(eapply reached_child;[exact A3|apply seq_left_run]).
refine(Yzh _ _ b _ _(wd_loop_price wb s b wd_iter_rate(w2n n)Ms Iter Lp Nw ltac:(unfold b;apply YaS)Nlim)_ res3 y3 h3).
intros last Stop rr tt jj;assert(AtEnd:reached wb s wtail last)by(eapply reached_child;[exact A3|apply seq_right_run;exact Stop]).
exact(EndWork last rr tt jj AtEnd(path_mapped _ _ _ _ Ms AtEnd)).
Qed.
End QdpK.

Module QdpL.
Import QcR QbO1 Qar QbR.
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
Import QagM Qbg QaB QT Qaag QU QQ Qab Qaf QJ Qac Qfd Qbo QN Qad Qam Qae.
Import alignment.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import SourceSemantics Parameters.
Import QagN Qcmn Qcmj QbNx QbNv Qauo Qaad Qgm QDi Qai QG Qaf QbV Qaj Qay Qaak QY QZ Qak QgO QRg QAa QaK QgB QYj Qcmk Qcml.
Local Abbreviation credit_body:=(Yh guestFn_create_ether).
Local Abbreviation commit_body:=(Yh guestFn_modify_state_commit).
Import Qcmo QdPV Qlk QjF QOo Q21 QXb Qbp QRD Qao Quf Qax Qci Qaa Qc9 QaT.
Local Abbreviation getter:=(Yh guestFn_get_account).
Import QdpE QdPY.
Theorem wd_cheap_create input ctxt s0 k out s bo arr idx w ca:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start Yas out ->reached Yas out credit_body s ->
withdrawal_complete_tables_layout s bo arr idx w ->w2n(w_bs w)<=w2n bo ->sourceBase<=w2n ca ->w2n ca+27<=w2n(w_bs w) ->Ya s(strlit "addr")ca ->
YD QG.entry_call start 0 ->YC QG.entry_call start 0 ->
YlkP credit_body s.
Proof.
intros D start Out Site Input Order Lo HiKey Akey U P.
assert(Map:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YR guestAst _ s0 D)]).
pose proof(path_mapped _ _ _ _ Map Out)as Mo;pose proof(path_mapped _ _ _ _ Mo Site)as M.
refine(wd_credit_destroys input ctxt s0 k out s bo arr idx w ca D Out Site Input Order Lo HiKey Akey U P _).
intros Pos x R;exact(YkxO s x ca M Akey Pos R).
Qed.
End QdpL.

Module QdpM.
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
Import QagM Qbg QaB QT Qaag QU QQ Qab Qaf QJ Qac Qfd Qbo QN Qad Qam Qae.
Import alignment.
Open Scope N_scope.
Import QdpE.
Local Opaque evaluate Yi guestAst.
Import SourceSemantics Parameters.
Import QagN Qcmn Qcmj QbNx QbNv Qauo Qaad Qgm QDi Qai QG Qaf QbV Qaj Qay Qaak QY QZ Qak QgO QRg QAa QaK QgB.
Local Abbreviation credit_body:=(Yh guestFn_create_ether).
Local Abbreviation commit_body:=(Yh guestFn_modify_state_commit).
Import Qcmo QbOC QasJ Qhm QiQ Qa0 QdY QaN QaIk Qds Qaa QYj Qcmk Qcml QdpL QjF QJ.
Theorem wd_row_create input ctxt s0 k out s bo arr idx w rows j count ls rt:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start Yas out ->reached Yas out withdraw_credit_call s ->
(withdrawal_complete_tables_layout)s bo arr idx w ->w2n(w_bs w)<=w2n bo ->sourceBase<=w2n rows ->w2n rows+44*count<=w2n(w_bs w) ->j<count ->
Ya s(strlit "w")(Ygp rows(n2w j)44) ->
YD QG.entry_call start 0 ->YC QG.entry_call start 0 ->
QJ.entry_call s(strlit "create_ether")[Op asm.Add[Var Local(strlit "w");Const(n2w 16)];Var Local(strlit "wei")]credit_body ls rt ->YlkP credit_body(set_locals ls(dec_clock s)).
Proof.
intros D start Out Site State Order Lo Size Active Row U P(vs&Args&L&Tick).
assert(Code:code start=Yi)by exact(evaluate_decls_functions _ guestAst s0 D).
assert(C:code s=Yi)by(exact(YP _ _ Code _ _(Yn _ _ _ _ _ _ Out Site))).
set(addr:=withdrawal_row_address rows j).
assert(K:eval s(Op asm.Add[Var Local(strlit "w");Const(n2w 16)])=Some(ValWord addr))by(exact(Ybd s _ _ _ Row)).
change(extra.OPT_MMAP(eval s)[Op asm.Add[Var Local(strlit "w");Const(n2w 16)];Var Local(strlit "wei")]=Some vs)in Args.
cbn[extra.OPT_MMAP]in Args;rewrite K in Args;destruct(eval s(Var Local(strlit "wei")))as[amount|]eqn:Amount;[injection Args as<-|discriminate Args].
assert(Fn:FLOOKUP Yi(strlit "create_ether")=Some([(strlit "addr",One);(strlit "amount",Comb[One;One;One;One])],(credit_body,One)))by(vm_compute;reflexivity).
pose proof L as Lookup;unfold lookup_code in L;rewrite C,Fn in L;destruct(_&&_)%bool in L;[injection L as<- <-|discriminate L].
lazymatch goal with|- YlkP _ ?e=>set(en:=e)in*end.
assert(Path:reached Yas out credit_body en).
{ eapply reached_child;[exact Site|unfold withdraw_credit_call,Yzk;apply called_run with(rt:=One);exists[ValWord addr;amount];split;[cbn[extra.OPT_MMAP];rewrite K,Amount;reflexivity|split;[exact Lookup|exact Tick]]]. }
destruct(withdrawal_row_in_input rows(w_bs w)j count Lo Size Active)as(Begin&End).
exact(wd_cheap_create input ctxt s0 k out en bo arr idx w addr D Out Path(complete_tables_at_frame_layout s en _ _ _ _ eq_refl State)Order Begin End eq_refl U P).
Qed.
End QdpM.

Module QdpN.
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
Import QagM Qbg QaB QT Qaag QU QQ Qab Qaf QJ Qac Qfd Qbo QN Qad Qam Qae.
Import alignment.
Open Scope N_scope.
Import QdpE.
Local Opaque evaluate Yi guestAst.
Import SourceSemantics Parameters.
Import QagN Qcmn Qcmj QbNx QbNv Qauo Qaad Qgm QDi Qai QG Qaf QbV Qaj Qay Qaak QY QZ Qak QgO QRg QAa QaK QgB.
Local Abbreviation credit_body:=(Yh guestFn_create_ether).
Local Abbreviation commit_body:=(Yh guestFn_modify_state_commit).
Import Qcmo QbOC QasJ Qhm QiQ Qa0 QdY QaN QaIk Qds Qaa QYj Qcmk Qcml QdpL QjF QJ QdpM Qa2 Qoo Qel Qbg Qci.
Definition wd_caller {F}(en:state 64 F):=forall ls rt,
QJ.entry_call en(strlit "create_ether")[Op asm.Add[Var Local(strlit "w");Const(n2w 16)];Var Local(strlit "wei")]credit_body ls rt ->YlkP credit_body(set_locals ls(dec_clock en)).
Theorem wd_iter_create input ctxt s0 k out s t bo arr idx w rows j n:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start Yas out ->reached Yas out withdrawal_iteration s ->
(withdrawal_complete_tables_layout)s bo arr idx w ->w2n(w_bs w)<=w2n bo ->sourceBase<=w2n rows ->w2n rows+44*n<=w2n(w_bs w) ->j<n ->
Ya s(strlit "wd")rows ->Ya s(strlit "i")(n2w j) ->
YD QG.entry_call start 0 ->YC QG.entry_call start 0 ->
lreach withdrawal_iteration s withdraw_credit_call t ->wd_caller t.
Proof.
intros D start Out Site W Order Lo Span Live Rows Iw U P Run.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YR guestAst _ s0 D)]).
pose proof(Yn _ _ _ _ _ _ Site(Yac _ _ _ _ Run))as At.
pose proof(YP _ _(proj1 M)_ _(Yn _ _ _ _ _ _ Out Site))as C.
destruct(Qoo.lreach_dec _ _ _ _ _ _ _ Run)as[(Bad&_)|(raw&V&B1)];[discriminate Bad|].
change(eval s(indexed_address(strlit "wd")(strlit "i")44)=Some raw)in V;rewrite(Yus s _ _ _ _ 44 Rows Iw)in V;injection V as<-.
destruct(Qoo.lreach_dec _ _ _ _ _ _ _ B1)as[(Bad&_)|(amt&_&B2)];[discriminate Bad|].
lazymatch type of B2 with lreach _ ?YOg _ _=>set(b:=YOg)in*end.
destruct(Qel.YmY _ _ _ _ _ _ _ _ B2)as[(Bad&_)|(pc&ls&rt&val&mid& (vs&Args&Look&_) &Get&_&Tail)];[discriminate Bad|].
assert(Cb:code b=Yi)by exact C.
rewrite Cb in Look;pose proof(YbQ 8(strlit "u256_mul")ltac:(vm_compute;reflexivity)vs pc ls rt Look(set_locals ls(dec_clock b))mid _ Cb Get)as Data.
injection Data as Mem G;destruct(evaluate_invariants _ _ _ _ Get)as(Dom&_&Byte&_).
destruct(Qel.lreach_seq _ _ _ _ _ Tail)as[(Bad&_)|[Left|(last&_&Right)]];[discriminate Bad| |pose proof(Qci.lreach_sub _ _ _ _ Right)as Bad;cbn in Bad;intuition discriminate].
destruct(Qel.YGK _ _ _ _ _ _ Left)as(_& ->).
intros ls1 rt1 Enter;refine(wd_row_create input ctxt s0 k out _ bo arr idx w rows j n ls1 rt1 D Out At _ Order Lo Span Live _ U P Enter).
- lazymatch goal with|- withdrawal_complete_tables_layout ?g _ _ _ _=>refine(complete_tables_at_frame_layout mid g bo arr idx w eq_refl _)end.
exact(complete_tables_same_layout bo arr idx w b _ Mem G Dom Byte(complete_tables_at_frame_layout s b _ _ _ _ eq_refl W)).
- unfold Ya,b;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;reflexivity.
Qed.
End QdpN.

Module QdpO.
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
Import QagM Qbg QaB QT Qaag QU QQ Qab Qaf QJ Qac Qfd Qbo QN Qad Qam Qae.
Import alignment.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import SourceSemantics Parameters.
Import QagN Qcmn Qcmj QbNx QbNv Qauo Qaad Qgm QDi Qai QG Qaf QbV Qaj Qay Qaak QY QZ Qak QgO QRg QAa QaK QgB.
Local Abbreviation credit_body:=(Yh guestFn_create_ether).
Local Abbreviation commit_body:=(Yh guestFn_modify_state_commit).
Import Qcmo QbOC QasJ Qhm QiQ Qa0 QdY QaN QaIk Qds Qaa QYj Qcmk Qcml QdpL QjF QJ QdpM Qa2 Qoo Qel Qbg Qci QdpN Q0C QdNJ.
Theorem wd_loop_create input ctxt s0 k out bo arr idx w rows n:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start Yas out ->w2n(w_bs w)<=w2n bo ->sourceBase<=w2n rows ->w2n rows+44*n<=w2n(w_bs w) ->
n<=2^32 ->YD QG.entry_call start 0 ->YC QG.entry_call start 0 ->
forall s t j,reached Yas out(While withdrawal_guard withdrawal_iteration)s ->
(withdrawal_complete_tables_layout)s bo arr idx w ->Ya s(strlit "wd")rows ->Ya s(strlit "i")(n2w j) ->Ya s(strlit "nwd")(n2w n) ->j<=n ->
lreach(While withdrawal_guard withdrawal_iteration)s withdraw_credit_call t ->wd_caller t.
Proof.
intros D start Out Order Lo Size Cap U P initial t j0 Site0 W0 Rows0 I0 N0 B0 Run.
set(I:=fun x=>reached Yas out(While withdrawal_guard withdrawal_iteration)x/\
withdrawal_complete_tables_layout x bo arr idx w/\Ya x(strlit "wd")rows/\Ya x(strlit "nwd")(n2w n) /\exists j,Ya x(strlit "i")(n2w j) /\j<=n).
assert(Base:I initial)by(exact(conj Site0(conj W0(conj Rows0(conj N0(ex_intro _ j0(conj I0 B0))))))).
assert(Step:forall x y r flag,I x ->eval x withdrawal_guard=Some(ValWord flag) ->flag<>n2w 0 ->clock x<>0 ->evaluate(withdrawal_iteration,dec_clock x)=(r,y) ->(r=None \/r=Some panSem.Continue) ->I y).
{ intros s mid r flag(Site&W&Rows&Nw&j&Iw&Bound)G Nz Tick Body[->| ->].
2:{ pose proof(YfQ withdrawal_iteration eq_refl _ _ _ Body)as Ordinary;contradiction. }
pose proof(Yc7p s "nwd" j n flag Bound Cap Iw Nw G Nz)as Live.
pose proof(reached_child _ _ _ _ _ _ Site(while_body_run _ _ _ _ G Nz Tick))as Here.
pose proof(withdrawal_iteration_complete_layout input ctxt s0 k out(dec_clock s)mid bo arr idx w rows j n 0 D Out Here((complete_tables_at_frame_layout)s(dec_clock s)bo arr idx w eq_refl W)Order Lo Size Live Rows Iw U P Body ltac:(lia))as Mid.
assert(L:clock mid<clock s)by(pose proof(evaluate_clock _ _ _ _ Body)as Cl;change(clock mid<=clock s-1)in Cl;lia).
pose proof(YhS(strlit "i")withdrawal_iteration 1 eq_refl(dec_clock s)(n2w j)Iw)as Inc.
pose proof(YhS(strlit "nwd")withdrawal_iteration 0 eq_refl(dec_clock s)(n2w n)Nw)as Count.
pose proof(YhS(strlit "wd")withdrawal_iteration 0 eq_refl(dec_clock s)rows Rows)as Array.
rewrite Body,word_add_n2w in Inc;rewrite Body,(proj1 WORD_ADD_0)in Count,Array.
unfold I;split;[exact(reached_child _ _ _ _ _ _ Site(while_next_run _ _ _ _ _ _ G Nz Tick Body(or_introl eq_refl)))|].
split;[exact Mid|split;[exact Array|split;[exact Count|exists(j+1);split;[exact Inc|lia]]]]. }
destruct(YkmF _ _ _ I _ _ Base Step Run)as[(Bad&_)|(s&flag& (Site&W&Rows&Nw&j&Iw&Bound) &G&Nz&Tick&Lex)];[discriminate Bad|].
pose proof(Yc7p s "nwd" j n flag Bound Cap Iw Nw G Nz)as Live.
pose proof(reached_child _ _ _ _ _ _ Site(while_body_run _ _ _ _ G Nz Tick))as Here.
exact(wd_iter_create input ctxt s0 k out(dec_clock s)t bo arr idx w rows j n D Out Here(complete_tables_at_frame_layout s(dec_clock s)bo arr idx w eq_refl W)Order Lo Size Live Rows Iw U P Lex).
Qed.
End QdpO.

Module QdpP.
Import Qbf Qaz Qai QZ.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ Qaf Qah QU Qby.
Import Parameters.
Import Qa9 Qbk QG Qay QQ Qa1 Qaa QaT Qdb.
Import SourceSemantics.
Import Qab Qaj.
Import lemmas.
Import Qau QY Qan QaB Qd6 Qcr Qca.
Import alignment.
Import QgB.
Import extra.
Import option.
Import Qcc Qar QrN.
Import asm.
Import list.
Import alist.
Import QcB Qh8.
Import ffi.


Import QKd QeE QGN.

Import Qh5.

Import QRg QYF Qds QZM QZB Qrr QS0 Q0k QWd QeG QLG Q0l Qtf QZZ QY9 QRu.

Import Q0N.


Import QPi QZE QVP QVI QZR QMJ Q00 Q0M Qh8 QfP Q1n QVr QeQ Qwt Qrm Qb0 Qam QcH Qab QaM QaV QeD Qd6 Qem Qdf QqK Qac QPl Qbo Qdb Qbl Qdq Qev Qdw Qlz QgE Qbt Qnl Qic QaO QuB QT Qah QU Qcc Qan QmK QQ Qaf Qc1 QJ QN QdS QjY Qay Qgm QDi Qas Qaq Qdc Qcj Qb1 QaW Qbd Qbb QaH QgO QaC Qcr QY QZ QbV Qar QG Qaa Qcd QcL QhF QV5 QeW QoG Qa5 Qad Qai QaQ Qq4 QbQ QdE QIZ Qax Qa9 QbA QcM Qol Qcl Qbs Qjb Qae Qm1 QtY Qwh Qqe QaS Qcs QCh Qre Qvb Q1o Q1E QlK Qbk.
Import HostMemory.
Import QP2 Q0B QQV.

Import Qez QrN Qd7 QPi Q1i QYj Q0C Qg6 QeP QjI Qbj.


Import QU9 QdLq.
Open Scope N_scope.
Local Opaque Yi guestAst.
Strategy opaque[Yrp sys_allowed].
Local Abbreviation sysbody:=(Yh guestFn_process_unchecked_system_transaction).
Local Abbreviation wb:=(Yh guestFn_process_withdrawals).


Import QdPI QdpO QdpN Qa2 Qoo Qel Qci Qg6 QbOC.
Theorem wd_local_credit input ctxt s0 k u bo arr pl rows n bs cell en s:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
YD QG.entry_call start 0 ->YC QG.entry_call start 0 ->
reached QG.entry_call start YiU u ->reached YiU u wb s ->
Yl s=Yl u ->Ya s(strlit "pl")pl ->YbP u bo arr pl rows n bs cell ->YcG u bs ->
lreach wb s withdraw_credit_call en ->wd_caller en.
Proof.
intros D start U P AtCall AtBody Frame Pls CatU LinkU Way.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YR guestAst _ s0 D)]).
assert(Base:base_addr start=n2w sourceBase)by exact(Yae _ _ _ D).
pose proof(path_mapped _ _ _ _ M AtCall)as Mu.
assert(Tu:0<=clock u)by lia.
destruct(YR0 YeaJ YiU start u 0 withdrawal_after_block_record M Base U P AtCall Tu)as(b0&out&_&Out&_&CallSite).
pose proof(Yn _ _ _ _ _ _ CallSite AtBody)as Site.
pose proof(YyP u s bo arr pl rows n bs cell Mu Frame CatU)as CatS.
destruct CatS as((Bs&Low&Plend&Rlow&Rend&Rslot&Nslot) & (idx&O) &InputIndex&
hp&directory&parts&records&zones&keybuf&floor&Dir&Views&HeapFloor&FloorRange&BufName&SkEnd&BRegion&CellRegion&BufRegion&SkRegion).
assert(Csx:code s=Yi)by exact(YP _ _(proj1 Mu)_ _ AtBody).
rewrite wb_shape in Way.
destruct(Qel.lreach_seq _ _ _ _ _ Way)as[(E&_)|[In|(mid&New&Rest)]];[discriminate E|apply Qel.YGK in In as(Bad&_);discriminate Bad|].
assert(Fresh:reached QG.entry_call start Qc1.fresh_tx_call s)by(eapply reached_child;[exact(Yn _ _ _ _ _ _ Out Site)|rewrite wb_shape;apply seq_left_run]).
assert(Cut0':0<=clock s)by lia.
destruct(Yg25 start s mid 0 bo arr idx M Base Fresh U P Cut0' New O)as(w&suffix&stop&W&Passive).
destruct(YtI start s mid 0 M Base Fresh U P Cut0' New)as(base&H&T&G&Dom&Byte&Older).
pose proof W as(mid_heap&a&d&e&Hm&Al&Hi&SkW&J&Cap&Bb&Ts&_&_&_&_&_&_&Bgap&Btend&Lr&Lw&Ls&End&_);rewrite G,Bs in Bb;injection Bb as Eq;rewrite T in Ts;injection Ts as Ts.
assert(Field:forall off,off<=56 ->Yj mid pl off=Yj s pl off).
assert(Bfit:w2n bs<=w2n base)by(rewrite Eq,Ts;lia).
{ intros off Bound;unfold Yj;apply Older;rewrite Yq by(pose proof(w2n_lt base);lia);lia. }
assert(Plm:Ya mid(strlit "pl")pl)by(unfold Ya;rewrite(YhE _ _ _ _ New);exact Pls).
assert(At:reached wb s wrest mid)by(eapply reached_child;[apply reached_root|rewrite wb_shape;apply seq_right_run;exact New]).
destruct wrest_shape as(e1&e2&Sh& -> & ->);rewrite Sh in At,Rest.
destruct(Qoo.lreach_dec _ _ _ _ _ _ _ Rest)as[(E&_)|(cnt&ReadN&Rest1)];[discriminate E|].
pose proof(withdrawal_field_read mid pl 56 n cnt Plm(eq_trans(Field 56 ltac:(lia))Nslot)ReadN)as ->.
destruct(Qoo.lreach_dec _ _ _ _ _ _ _ Rest1)as[(E&_)|(ptr&ReadP&Rest2)];[discriminate E|].
lazymatch type of ReadP with eval ?st _=_=>pose proof(withdrawal_field_read st pl 48 rows ptr ltac:(apply Yat;[discriminate|exact Plm]) (eq_trans(Field 48 ltac:(lia))Rslot)ReadP)as ->end.
destruct(Qoo.lreach_dec _ _ _ _ _ _ _ Rest2)as[(E&_)|(i&Zv&Rest3)];[discriminate E|].
cbn[eval]in Zv;injection Zv as<-.
match type of Rest3 with lreach _ ?st _ _=>set(b:=st)in*end.
destruct(Qel.lreach_seq _ _ _ _ _ Rest3)as[(E&_)|[In|(last&_&Later)]];[discriminate E| |pose proof(Qci.lreach_sub _ _ _ _ Later)as Bad;cbn in Bad;intuition discriminate].
assert(BodyLoop:reached wb s(While withdrawal_guard withdrawal_iteration)b).
{ assert(A1:=reached_child _ _ _ _ _ _ At(dec_run _ _ _ _ _ _ ReadN eq_refl)).
assert(A2:=reached_child _ _ _ _ _ _ A1(dec_run _ _ _ _ _ _ ReadP eq_refl)).
assert(A3:=reached_child _ _ _ _ _ _ A2(dec_run(strlit "i")One(panLang.Const(n2w 0))_(set_var(strlit "wd")(ValWord rows)(set_var(strlit "nwd")(ValWord n)mid)) (ValWord(n2w 0))eq_refl eq_refl)).
eapply reached_child;[exact A3|apply seq_left_run]. }
pose proof(Yn _ _ _ _ _ _ Site BodyLoop)as Here.
pose proof(YAs mid b _ _ _ _ eq_refl W)as Wb.
assert(Nlim:w2n n<=2^32)by(change(w2n mid_heap<=2952790016)in Hi;change(w2n n<=4294967296);rewrite Eq in Rend;lia).
assert(Nw:Ya b(strlit "nwd")(n2w(w2n n)))by(rewrite n2w_w2n;unfold b;repeat first[apply YaS|apply Yat;[discriminate|]]).
assert(Rw:Ya b(strlit "wd")rows)by(unfold b;apply Yat;[discriminate|apply YaS]).
assert(Order:w2n(w_bs w)<=w2n bo)by(exact(Ye8d input ctxt s0 k out _ b bo arr idx w D Out Here Wb)).
assert(Src:sourceBase<=w2n bs)by(lia).
assert(LinkM:YiwQ b w).
{ apply(Ynh mid b(w_bs w)eq_refl);rewrite<-Eq.
apply(Yiwa s mid bs base mid_heap ltac:(lia)ltac:(rewrite Eq,Ts;lia)H Hm ltac:(rewrite Ts;lia)Dom Byte(fun a L E=>Older a ltac:(lia)ltac:(lia)));exact(Ynh u s bs Frame LinkU). }
exact(wd_loop_create input ctxt s0 k out bo arr idx w rows(w2n n)D Out Order Rlow
ltac:(rewrite Eq in Rend;exact Rend)Nlim U P b en 0 Here(conj Wb LinkM)Rw ltac:(unfold b;apply YaS)Nw ltac:(lia)In).
Qed.
End QdpP.

Module QdpQ.
Import Base Classical.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Basic Ast HostMemory.
Import SourceSemantics.
Import QN QT Qc2 QG QQ QJ Qaa Qaj Qau Qde Qcn Qai QjN Qam Qqs Qqf Qmx Qi6 Qja QaM Qcf QvD QAk QuO QnM QhV Qij QeM QeO Qlh Qo8 Qoq QGj QE1 QGZ QBx QCT QH1 QFx QE6 Q7B QdLt Q9D.
Open Scope N_scope.
Import QdD Qkx Qai Qcf Qco QbO QdMV.
Local Opaque inner_limit YgL evaluate Yi guestAst panSem.evaluate evaluate_decls.
Local Opaque YFb Ys2 YhM.
Import QdPM QdPN QdPL QdPO QdM3 QdLq QdPI QaT Qax QcP Qck Qbk QI5 Qas9 Qasa Qaf Qco QbO.
Local Abbreviation wb:=(Yh guestFn_process_withdrawals).
Import QdPP QdPT QBU QdNI Qac QLL Qb1 Qc9 QQ QdpP QdPe QdpF QdPg QdIh QdIV QdHW QU9 Qcc Qg6 Qab Qa2 Qrm QbOC Qa9 Qao.
Section Facts.
Hypothesis Yc3:covered_starts Yf2.
Hypothesis YfK:covered_starts YE3.
Theorem withdrawal_create_price:covered_starts(fun _ _ s0 k=>forall sys,reached QG.entry_call(set_clock k s0)wb sys ->
Yb2 wb sys(Yh guestFn_create_ether)wd_credit_price).
Proof.
refine(YbZ _ _ _(YaA _ _(YaA _ _ Yhr Yc3)(YaA _ _(Yqv 2 _ Yc3)(Yqv 2 _ YfK)))).
intros input ctxt s0 k((D&Un) &Facts&Meter&Runs&_)sys Root.
unfold start_setup in D;unfold Yf2 in Facts;cbv zeta in Facts;destruct Facts as(M&Sites&_).
pose proof(Yae _ _ _ D)as B.
destruct(YgW(set_clock(k+2)s0)M B(YgY _(proj1 M)Sites))as(U&P).
destruct(Ycu _ _ _ U P)as(U1&P1).
assert(Seeds:Yb1(set_clock(k+2)s0)(0+1)).
{ destruct(proj2 Meter 0 U1 P1)as((_&Facts) &_);destruct(Facts(N.le_0_l _))as((Seeds&_) &_).
intros h G;exact(Seeds h ltac:(lia)). }
destruct(Runs 0(N.le_0_l _)U1 P1)as(Txs&_).
pose proof(Yos 2 _ _ _ _ Root)as R.
pose proof(YP _ _(proj1 M)_ _ R)as C.

destruct(YkxU input ctxt s0(k+2) (0+1)_ D U1 P1 Seeds Txs R(N.le_add_l _ _))as(bo&arr&pl&rows&n&bs&cell&Pl&Prior&Link).
unfold Yf2 in Un;cbv zeta in Un;destruct Un as(M0&Sites0&_).
destruct(YgW(set_clock k s0)M0 B(YgY _(proj1 M0)Sites0))as(U0&P0).
destruct withdraw_once as(Once&Lex&Mark&Shape).
destruct(YkF7 _ sys _ _ _ Once Lex Mark(proj1 M0)Root)as(bb&caller&args&ls&rt&Rb&At&Site&Enter&Eq).
rewrite Shape in At,Site.
assert(Rs:reached QG.entry_call(set_clock k s0)YiU caller)by exact(Yn _ _ _ _ _ _ Rb(Yac _ _ _ _ At)).
assert(Body:reached YiU caller wb sys).
{ rewrite Eq;unfold YN in Site;cbn in Site;destruct Site as(_& <-);eapply reached_child;[apply reached_root|econstructor;exact Enter]. }
assert(Frame:Yl sys=Yl caller)by(rewrite Eq;reflexivity).
assert(Ms:mapped(Yhw 2 sys))by exact(path_mapped _ _ _ _ M R).
assert(Back:Yl caller=Yl(Yhw 2 sys))by exact(eq_sym Frame).
intros st r t j Path Mt.
destruct(YkxT sys st C Path)as(en&locals&ret&L&Ent& ->).
pose proof(wd_local_credit input ctxt s0 k caller bo arr pl rows n bs cell en sys D U0 P0 Rs Body Frame Pl
(YyP _ _ _ _ _ _ _ _ _ Ms Back Prior)
(Ynh _ _ _ Back Link)L locals ret Ent)as Cheap.
exact(wd_create _ Mt Cheap r t j).
Qed.
End Facts.
End QdpQ.

Module QdpR.

Import Base Classical.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Basic Ast HostMemory.
Import SourceSemantics.
Import QN QT Qc2 QG QQ QJ Qaa Qaj Qau Qde Qcn Qai QjN Qam Qqs Qqf Qmx Qi6 Qja QaM Qcf QvD QAk QuO QnM QhV Qij QeM QeO Qlh Qo8 Qoq QGj QE1 QGZ QBx QCT QH1 QFx QE6 Q7B QdLt Q9D.
Open Scope N_scope.
Import QdD Qkx Qai Qcf Qco QbO QdMV.
Local Opaque inner_limit YgL evaluate Yi guestAst panSem.evaluate evaluate_decls.
Local Opaque YFb Ys2 YhM.
Import QdPM QdPN QdPL QdPO QdM3 QdLq QdPI QaT Qax QcP Qck Qbk QI5 Qas9 Qasa Qaf Qco QbO.
Local Abbreviation wb:=(Yh guestFn_process_withdrawals).
Import QdPP QdpD QBU QdNI Qac QLL Qb1 Qc9 QQ.
Section Facts.
Hypothesis Yc3:covered_starts Yf2.
Hypothesis YfK:covered_starts YE3.
Theorem withdrawal_merge_price:covered_starts(fun _ _ s0 k=>forall sys,reached QG.entry_call(set_clock k s0)wb sys ->
forall st,reached wb sys merge_program st ->YbL st merge_program QdYJ.YlGD).
Proof.
refine(YbZ _ _ _(YaA _ _ Yhr(YaA _ _(Yqv 2 _ Yc3)(Yqv 2 _ YfK)))).
intros input ctxt s0 k(D&Facts&Meter&Runs&_)sys Root.
unfold start_setup in D;unfold Yf2 in Facts;cbv zeta in Facts;destruct Facts as(M&Sites&_).
pose proof(Yae _ _ _ D)as B.
destruct(YgW(set_clock(k+2)s0)M B(YgY _(proj1 M)Sites))as(U&P).
destruct(Ycu _ _ _ U P)as(U1&P1).
assert(Seeds:Yb1(set_clock(k+2)s0)(0+1)).
{ destruct(proj2 Meter 0 U1 P1)as((_&Facts) &_);destruct(Facts(N.le_0_l _))as((Seeds&_) &_).
intros h G;exact(Seeds h ltac:(lia)). }
destruct(Runs 0(N.le_0_l _)U1 P1)as(Txs&_).
pose proof(Yos 2 _ _ _ _ Root)as R.
pose proof(YP _ _(proj1 M)_ _ R)as C.
intros st At;pose proof(Yos 2 _ _ _ _ At)as Path.
destruct wd_merge_cut as(Closed&Base&Bad&_).
destruct(Yfm _ _ _ Closed _ _ _ _ C Base Bad Path)as(p&inc&Mark&Seen&After).
pose proof(Yc5 _ _ _ _ _ C Seen Mark)as E;destruct wd_prep_cut as(_&_&_&Only);rewrite Only in E.
assert(p=withdrawal_merge)as ->by(destruct E as[<-|[<-|[<-|[<-|[]]]]];reflexivity).
destruct(Ykx7 inc _(YP _ _ C _ _ Seen)After)as(b&t&Build&Frame&Run&Same&Cl).
destruct(YeCd b t(YP _ _(YP _ _ C _ _ Seen)_ _ Build)Run)
as(first&z&Visit&Entry&Loop&Tail&Keep&last&ret&T&F&Time).
assert(Tz:0+1+1<=clock z)by(pose proof(evaluate_clock _ _ _ _ T);unfold Yhw in Cl;cbn[clock set_clock]in Cl;lia).
destruct(Ykx2 input ctxt s0(k+2) (0+1)_ _ _ _ _ D U1 P1 Seeds Txs R Seen Build Frame Visit Entry Loop Tz)
as(Empty&bs&pl&rows&n&bo&arr&tx&log&builder&Group).
assert(Sf:Yl st=Yl z)by exact(eq_trans Same(Keep Empty)).
apply(wd_merge_bound(set_clock k s0)st bs pl rows n bo arr tx log builder M(Yn _ _ _ _ _ _ Root At)).
- change(YaZ(Yl st)bs pl rows n bo arr tx log builder);rewrite Sf;exact Group.
- change(Ypz(Yl st));rewrite Sf;exact Empty.
Qed.
End Facts.
End QdpR.

Module QdpS.
Import Base Classical.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Basic Ast HostMemory.
Import SourceSemantics.
Import QN QT Qc2 QG QQ QJ Qaa Qaj Qau Qde Qcn Qai QjN Qam Qqs Qqf Qmx Qi6 Qja QaM Qcf QvD QAk QuO QnM QhV Qij QeM QeO Qlh Qo8 Qoq QGj QE1 QGZ QBx QCT QH1 QFx QE6 Q7B QdLt Q9D.
Open Scope N_scope.
Import QdD Qkx Qai Qcf Qco QbO QdMV.
Local Opaque inner_limit YgL evaluate Yi guestAst panSem.evaluate evaluate_decls.
Local Opaque YFb Ys2 YhM.
Import QdPM QdPN QdPL QdPO QdM3 QdLq QdPI QaT Qax QcP Qck Qbk QI5 Qas9 Qasa Qaf Qco QbO.
Local Abbreviation wb:=(Yh guestFn_process_withdrawals).
Import QdPP QdpD QBU QdNI Qac QLL Qb1 Qc9 QQ QdPd QdPe QdpF QdPg QdIh QdIV QdHW QU9 Qcc Qg6 Qab Qa2 Qrm QbOC Qa9 Qao QdpK.
Section Facts.
Hypothesis Yc3:covered_starts Yf2.
Hypothesis YfK:covered_starts YE3.
Import QdpQ QdR9 QdpR QdR8 QdpI QdpK.
Theorem withdrawal_phase:phase_ok Withdrawals QdpK.withdrawal_cost.
Proof.
change(YjF wb withdrawal_cost).
refine(YbZ _ _ _(YaA _ _
(YaA _ _(YaA _ _ Yhr Yc3)(YaA _ _(Yqv 2 _ Yc3)(Yqv 2 _ YfK)))
(YaA _ _(YaA _ _(YkzX Yc3 YfK)(YkzY Yc3 YfK))
(YaA _ _(withdrawal_create_price Yc3 YfK)(withdrawal_merge_price Yc3 YfK))))).
intros input ctxt s0 k(((D&Un) &Facts&Meter&Runs&_) & (Counts&Accounts) &Price&Merge)sys r t j Root Ms.
unfold start_setup in D;unfold Yf2 in Facts;cbv zeta in Facts;destruct Facts as(M&Sites&_).
pose proof(Yae _ _ _ D)as B.
destruct(YgW(set_clock(k+2)s0)M B(YgY _(proj1 M)Sites))as(U&P).
destruct(Ycu _ _ _ U P)as(U1&P1).
assert(Seeds:Yb1(set_clock(k+2)s0)(0+1)).
{ destruct(proj2 Meter 0 U1 P1)as((_&Facts) &_);destruct(Facts(N.le_0_l _))as((Seeds&_) &_).
intros h G;exact(Seeds h ltac:(lia)). }
destruct(Runs 0(N.le_0_l _)U1 P1)as(Txs&_).
pose proof(Yos 2 _ _ _ _ Root)as R.
pose proof(YP _ _(proj1 M)_ _ R)as C.

destruct(YkxU input ctxt s0(k+2) (0+1)_ D U1 P1 Seeds Txs R(N.le_add_l _ _))as(bo&arr&pl&rows&n&bs&cell&Pl&Prior&Link).
unfold Yf2 in Un;cbv zeta in Un;destruct Un as(M0&Sites0&_).
destruct(YgW(set_clock k s0)M0 B(YgY _(proj1 M0)Sites0))as(U0&P0).
destruct(Counts sys Root)as(Out&Inn).
pose proof(wd_inc_work wb sys(Accounts sys Root)Out Inn(Merge sys Root))as Inc.
assert(Budget:Yb2 wb sys(Yh guestFn_incorporate_tx_into_block)wd_inc_price).
{ intros x rr tt jj At H;exact(Inc x rr tt jj(conj At(YkZ5(set_clock k s0)x 0 M0 B U0 P0
(Yn _ _ _ _ _ _ Root At)(N.le_0_l _)))H). }
exact(wd_local_work input ctxt s0 k bo arr pl rows n bs cell sys D U0 P0 Root Pl
(YyP(Yhw 2 sys)sys bo arr pl rows n bs cell Ms eq_refl Prior)
(Price sys Root)Budget r t j).
Qed.
End Facts.

Eval vm_compute in QdpK.withdrawal_cost.
End QdpS.

Module QdpT.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem.
Import Qae Qaw QN QU.
Import panLang.
Import QeS QnF QaZ Qim QbJ Qdo QbK QQ QT Qgh QaD QlM Qh6 Qj9 Qna QiQ QJ Qnj Qh1 QnC QlY Qk9 Qli Qei Qat QbW Qip Qay QeJ.
Import Ast.
Import Qa7q QnD Qm3 Qa83.
Import lemmas.
Import alist.
Import extra.
Import option.
Import panSem panProps.

Import Qak QN QT Qaa QdU QLj Qhu QaZ QU QaN Qam Qa7 Qc5 QJ QzE QaD QbL Qa0 QaB Qa7Z Qa7a Qit Qa7Y QZ QQ Qe6 Qag QcD Qe5 Qqg QbK Qbi QcX Qhm QY QcK.
Import Parameters SourceSemantics.

Import Qip Q8K QX9 QdY Qae Qaw QcS Qg7 Qa3 ProtectedGlobal QbK.
Import Qa7c Qa7e Q2N Qa6 QaK QaG Qa7f Qgs Qhq Qwl Q3M QfU Qav QU5 QTv Qay QKJ Qa7g Q8y QrC QbD QmJ Qa7h Qa7i Qa7k Q71 Qa7l Q6s Qa3K Qy5 Qbr Qbv QmP Qb0 QkH QFu Qa7m Qbc QdR Ql8 Qfo Qmo Qa2t Qa28 Qo0 QdI QPr Qa86 QaP Qa8C Qa8B Qa88 Qa89 Qa8A Q6M Qa8E Qa8D Qa8F Qa8G Qa8H Qa7q.
Import alignment.

Import Qa8J Qa8L Qa8K Qfo Qa8M Qa8Y Qa84 QnD Qa88 QoE QfI Qa8Z Qp9 Qn3 Qp4 Qex Qa1 Qpc QfE QaO QbJ Qa8j Qmd Qoj Qa8k Qa8l Qa8m Qa8n Q4Z Qa8o Qa8N QnG Qav Qa8p Qa8H Qa8I Qa8F QU Qa8q Qa0 Qk7 QaS Qa8r.
Import SourceSemantics.
Import Qws Qa8s Qa8u Qh6 Qa8v Qa8w Qa97 Qa98 Qa99 Qa9A Qa9B Qa9C Qa8y Qa8z Qa90 Qa91 Qa92 Qa93 Qa94 Qn3 Qp9 QfI QnD.

Import Qa8x QmB Qpi Qh1 Qfw.

Import Qa84 Qa8a Qa9D Qa95 Qa8c Qa9E Qa9H Qaef Qa8f Qa8b Qa8A Qm3 Qa83 Qa7q Qaw QeS Qdog.
Open Scope N_scope.
Local Opaque evaluate Yi.
 
Lemma grown {F} p(s t:state 64 F)r:arena_check grows p=true ->mapped s ->evaluate(p,s)=(r,t) ->Qiw.successful r ->room t<=room s.
Proof. intros C M E Ok;pose proof(flat_grows p s t r C M E Ok)as Le;apply lift_mono in Le;unfold room;lia. Qed.
Lemma tail_grows:arena_check grows buffer_tail=true.
Proof. vm_compute;reflexivity. Qed.
Local Opaque buffer_tail YbEx.
Lemma header_drops {F} (s t:state 64 F)n v:Ya s(strlit "payload")n ->w2n n+9<dimword 64 ->1<=w2n n ->mapped s ->
evaluate(YbGY,s)=(Some(panSem.Return v),t) ->room t+2<=room s.
Proof.
intros P Room One0 M E;destruct(Ya8 _ _ _ _ _ _ _ _ E)
as(vs&pc&ls&rt&val&z&u&A&L&Call&Run& ->).
cbn[extra.OPT_MMAP eval]in A;unfold Yxp in A;rewrite P in A;injection A as<-;rewrite(proj1 M)in L.
assert(D:FLOOKUP Yi(strlit "rlp_list_header_len")=Some([(strlit "payload_len",One)],(Yh guestFn_rlp_list_header_len,One)))by(vm_compute;reflexivity).
destruct(Yd1 _ _ _ _ _ _ _ _ D L)as(w& [= <-] &Arg& ->).
destruct(YbEj(set_locals ls(dec_clock s))z _ val(proj1 M)Arg Call)as(h&H& ->).
assert(Low:room z<=room s).
{ pose proof(growing_env(Ysq(globals s))(strlit "rlp_list_header_len")ltac:(vm_compute;reflexivity)_ _ _ _ L(dec_clock s)z _ M(N.le_refl _)Call)as Le;
unfold fits in Le;apply lift_mono in Le;unfold room;change(globals(dec_clock s))with(globals s)in Le;lia. }
pose proof(YQ _ _ _ _ Call M)as Mz.
lazymatch type of Run with evaluate(_,?st)=_=>set(entry:=st)in*end.
assert(Args:Ya entry(strlit "hl")(n2w h) /\Ya entry(strlit "payload")n).
{ unfold entry,Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;auto. }
destruct Args as[Hl Pay].
unfold YbEy in Run;pose proof(alloc_takes(strlit "buf")One YbEx buffer_tail entry u v(n2w h+n)%w tail_grows Mz(YbGX entry _ _ Hl Pay)Run)as Drop.
change(room entry)with(room z)in Drop;change(room(YcQ s u(strlit "hl")))with(room u).
assert(W:w2n(n2w h+n)%w=h+w2n n).
{ unfold word_add;rewrite w2n_n2w,w2n_n2w;change(dimword 64)with 18446744073709551616 in*;rewrite(N.mod_small h)by lia;apply N.mod_small;lia. }
rewrite W in Drop;lia.
Qed.
Lemma width_pos n f:1<=YoG n f.
Proof. unfold YoG;destruct(YbH6 n f)eqn:B;[lia|]. pose proof(YbH5 n);lia. Qed.
Lemma leaf_drops {F} (s t:state 64 F)fr node hp payload compact clen cf value vlen vf ret:
mapped s ->FLOOKUP(globals s)(strlit "heap_ptr")=Some(ValWord hp) ->w2n hp<=w2n Yz ->
Ya s(strlit "node")node ->Ya s(strlit "fr")fr ->memory s node=panSem.Word(n2w 1) ->
memory s(fr+n2w 40)%w=panSem.Word payload ->memory s(fr+n2w 24)%w=panSem.Word compact ->
memory s(fr+n2w 32)%w=panSem.Word clen ->
YpK s compact clen cf ->YpK s value vlen vf ->
eval s(Ykg 48)=Some(ValWord value) ->eval s(Ykg 56)=Some(ValWord vlen) ->
(forall a,YbHY node compact value clen vlen a ->w2n a+8<=w2n hp) ->w2n node+24<=w2n hp ->
w2n clen+9<dimword 64 ->w2n vlen+9<dimword 64 ->w2n payload+9<dimword 64 ->
w2n payload=YoG clen cf+YoG vlen vf ->
evaluate(Yh guestFn__node_rlp_finish,s)=(Some(panSem.Return ret),t) ->
room t+2<=room s.
Proof.
intros Map Hp Fit Node Fr Tag Payload Compact Length CF VF Ptr Size Sep Before CS VS PS Sum Run.
destruct(returned_decl _ _ _ _ _ _ _ Run)as(k&u&Read&A& ->).
assert(Ek:k=ValWord(n2w 1))by(apply(YFa s _ node 0 _ _ Node);[rewrite(proj1 WORD_ADD_0);exact Tag|exact Read]);subst k.
destruct(returned_decl _ _ _ _ _ _ _ A)as(pay&v&Rp&B& ->).
destruct(returned_decl _ _ _ _ _ _ _ B)as(buf&w&Rc&D& ->).
destruct(returned_decl _ _ _ _ _ _ _ D)as(len&last&Rl&E& ->).
assert(Vp:pay=ValWord payload).
{ lazymatch type of Rp with eval ?st _=_=>eapply(YFa st(strlit "fr")fr 40 payload pay);[|exact Payload|exact Rp]end.
unfold Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;exact Fr. }
subst pay.
assert(Vb:buf=ValWord compact).
{ lazymatch type of Rc with eval ?st _=_=>eapply(YFa st(strlit "fr")fr 24 compact buf);[|exact Compact|exact Rc]end.
unfold Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;exact Fr. }
subst buf.
assert(Vl:len=ValWord clen).
{ lazymatch type of Rl with eval ?st _=_=>eapply(YFa st(strlit "fr")fr 32 clen len);[|exact Length|exact Rl]end.
unfold Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;exact Fr. }
subst len;lazymatch type of E with evaluate(_,?st)=_=>set(entry:=st)in E end.
change(evaluate(Seq(YCg 2 YUy)(Seq(YCg 3 YUc)YbGY),entry)=(Some(panSem.Return ret),last))in E.
destruct(Ydq _ _ _ _ _(fun a b v R=>YuI(YCg 2 YUy)eq_refl a b(Some(panSem.Return v))R)E)as(mid&Ext&Later).
assert(Keys:Ya entry(strlit "node")node/\Ya entry(strlit "k")(n2w 1) /\Ya entry(strlit "payload")payload/\
Ya entry(strlit "cbuf")compact/\Ya entry(strlit "clen")clen).
{ unfold entry,Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;auto 8. }
destruct Keys as(Ne&K&Pa&Co&Cl).
pose proof(YbHu _ _ _ _(or_introl eq_refl)K Ext)as ->.
destruct(Ydq _ _ _ _ _(fun a b v R=>YuI(YCg 3 YUc)eq_refl a b(Some(panSem.Return v))R)Later)as(mid&Branch&Header).
pose proof(YbHu _ _ _ _(or_intror eq_refl)K Branch)as ->.
refine(header_drops entry last payload ret Pa PS _ Map Header).
rewrite Sum;pose proof(width_pos clen cf);pose proof(width_pos vlen vf);lia.
Qed.
Lemma extension_drops {F} (s t:state 64 F)frame fr node hp fp sp st pad compact clen cf child tag len ret:
mapped s ->YaL s hp fp sp ->YbI hp fp sp ->holds frame(memory s) ->
FLOOKUP(globals s)(strlit "keccak_st")=Some(ValWord st) ->FLOOKUP(globals s)(strlit "keccak_pad")=Some(ValWord pad) ->
Ya s(strlit "node")node ->Ya s(strlit "fr")fr ->memory s node=panSem.Word(n2w 2) ->memory s(fr+n2w 40)%w=panSem.Word(n2w(YoG clen cf)) ->
memory s(fr+n2w 24)%w=panSem.Word compact ->memory s(fr+n2w 32)%w=panSem.Word clen ->
YpK s compact clen cf ->((n2w 0<+clen)%w=true ->w2n(byte_align compact)+8<=w2n hp) ->
eval s(Ykg 48)=Some(ValWord child) ->
(forall m,holds frame m ->m(node+n2w 48)%w=memory s(node+n2w 48)%w/\m child=panSem.Word tag/\m(child+n2w 16)%w=panSem.Word len) ->
Y7K frame hp ->aligned 3 st ->aligned 3 pad ->w2n st+200<=dimword 64 ->w2n pad+136<=dimword 64 ->
Yij(cells frame)(Yny(w2n st)200) ->Yij(cells frame)(Yny(w2n pad)136) ->
(YWm child tag len ->ordinaryDomain(child+n2w 16)%w/\w2n len+136<dimword 64/\~cells frame(child+n2w 24)%w) ->
let count:=YoG clen cf+w2n(Y3F child tag len)in count+9<dimword 64 ->w2n clen+9<dimword 64 ->
~cells frame(node+n2w 8)%w ->~cells frame(node+n2w 16)%w ->evaluate(Yh guestFn__node_rlp_finish,s)=(Some(panSem.Return ret),t) ->
room t+2<=room s.
Proof.
intros M P Ord Own StG Pg Node Fr Tag Initial Compact Length First Low Ptr Sources Out As Ap Rs Rpad St Pad Digest count Small CS C8 C16 Run.
destruct(returned_decl _ _ _ _ _ _ _ Run)as(k&u&Read&A& ->).
assert(Ek:k=ValWord(n2w 2))by(apply(YFa s _ node 0 _ _ Node);[rewrite(proj1 WORD_ADD_0);exact Tag|exact Read]);subst k.
destruct(returned_decl _ _ _ _ _ _ _ A)as(pay&v&Rp&B& ->).
destruct(returned_decl _ _ _ _ _ _ _ B)as(buf&w&Rc&D& ->).
destruct(returned_decl _ _ _ _ _ _ _ D)as(clvalue&last&Rl&E& ->).
assert(Vp:pay=ValWord(n2w(YoG clen cf))).
{ lazymatch type of Rp with eval ?st _=_=>eapply(YFa st(strlit "fr")fr 40(n2w(YoG clen cf))pay);[|exact Initial|exact Rp]end.
unfold Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;exact Fr. }
subst pay.
assert(Vb:buf=ValWord compact).
{ lazymatch type of Rc with eval ?st _=_=>eapply(YFa st(strlit "fr")fr 24 compact buf);[|exact Compact|exact Rc]end.
unfold Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;exact Fr. }
subst buf.
assert(Vl:clvalue=ValWord clen).
{ lazymatch type of Rl with eval ?st _=_=>eapply(YFa st(strlit "fr")fr 32 clen clvalue);[|exact Length|exact Rl]end.
unfold Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;exact Fr. }
subst clvalue;lazymatch type of E with evaluate(_,?st)=_=>set(entry:=st)in E end.
change(evaluate(Seq(YCg 2 YUy)(Seq(YCg 3 YUc)YbGY),entry)=(Some(panSem.Return ret),last))in E.
destruct(Ydq _ _ _ _ _(fun a b v R=>YuI(YCg 2 YUy)eq_refl a b(Some(panSem.Return v))R)E)as(mid&Ext&Later).
assert(Keys:Ya entry(strlit "node")node/\Ya entry(strlit "k")(n2w 2) /\Ya entry(strlit "payload")(n2w(YoG clen cf)) /\
Ya entry(strlit "cbuf")compact/\Ya entry(strlit "clen")clen).
{ unfold entry,Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;auto 8. }
destruct Keys as(Ne&K&Pa&Co&Cl).
rewrite evaluate_eqn in Ext;cbn[YCg evaluate_body eval]in Ext;rewrite K in Ext;change(evaluate(YUy,entry)=(None,mid))in Ext.
assert(Fe:eval entry(Ykg 48)=eval s(Ykg 48))by(apply(YXw s entry node 48 Node Ne);reflexivity).
destruct(YbJx entry mid(YoG clen cf)child(proj1 M)Pa(eq_trans Fe Ptr)Ext)as(Measured&Data).
destruct(Sources _ Own)as(_&Tg&Le0).
assert(W:Y5V entry child=Y3F child tag len)by(unfold Y5V,YbJ6,child_length;change(memory entry)with(memory s);rewrite Tg,Le0;reflexivity).
rewrite W in Measured.
pose proof(f_equal fst Data)as Mem;pose proof(f_equal snd Data)as G;change(memory mid=memory s)in Mem;change(globals mid=globals s)in G.
pose proof(evaluate_invariants _ _ _ _ Ext)as(D0&_&BE&_).
assert(Keep:forall key w,Ya entry key w ->framed key YUy=true ->Ya mid key w).
{ intros key word Prev Check;unfold Ya;rewrite(Ybk key YUy Check _ _ _ Ext Logic.I);exact Prev. }
assert(Km:Ya mid(strlit "k")(n2w 2))by(exact(Keep _ _ K eq_refl)).
assert(Nm:Ya mid(strlit "node")node)by(exact(Keep _ _ Ne eq_refl)).
destruct(Ydq _ _ _ _ _(fun a b v R=>YuI(YCg 3 YUc)eq_refl a b(Some(panSem.Return v))R)Later)as(after&Skip&Header).
rewrite evaluate_eqn in Skip;cbn[YCg evaluate_body eval]in Skip;rewrite Km in Skip;change(evaluate(panLang.Skip,mid)=(None,after))in Skip;rewrite evaluate_eqn in Skip;injection Skip as<-.
assert(C:w2n(n2w count:word64)=count)by(rewrite w2n_n2w,N.mod_small;[reflexivity|lia]).
pose proof(header_drops mid last(n2w count)ret Measured ltac:(rewrite C;exact Small)ltac:(rewrite C;unfold count;pose proof(width_pos clen cf);lia) (YQ _ _ _ _ Ext M)Header)as Drop.
unfold room in*;rewrite G in Drop;exact Drop.
Qed.
Lemma branch_drops {F} (s t:state 64 F)frame fr node hp fp sp st pad child tag len value vlen vf ret:
let width:=YbJJ child tag len in let sz:=YbJL width 0 16 in
mapped s ->YaL s hp fp sp ->YbI hp fp sp ->
FLOOKUP(globals s)(strlit "keccak_st")=Some(ValWord st) ->FLOOKUP(globals s)(strlit "keccak_pad")=Some(ValWord pad) ->
Ya s(strlit "node")node ->Ya s(strlit "fr")fr ->memory s node=panSem.Word(n2w 3) ->
memory s(fr+n2w 40)%w=panSem.Word(n2w 0) ->
sz+YoG vlen vf+9<dimword 64 ->
eval s(Ykg 160)=Some(ValWord value) ->eval s(Ykg 168)=Some(ValWord vlen) ->YpK s value vlen vf ->
(forall m,holds frame m ->forall a,YbJW node value vlen a ->m a=memory s a) ->
Y7K frame hp ->holds frame(memory s) ->w2n vlen+9<dimword 64 ->
~cells frame(node+n2w 8)%w ->~cells frame(node+n2w 16)%w ->
(forall i,i<16 ->ordinaryDomain(slot_address node i)) ->
YbJN frame node child tag len ->
aligned 3 st ->aligned 3 pad ->w2n st+200<=dimword 64 ->w2n pad+136<=dimword 64 ->
Yij(cells frame)(Yny(w2n st)200) ->Yij(cells frame)(Yny(w2n pad)136) ->
(forall i,i<16 ->YWm(child i)(tag i)(len i) ->
ordinaryDomain(child i+n2w 16)%w/\w2n(len i)+136<dimword 64/\~cells frame(child i+n2w 24)%w) ->
evaluate(Yh guestFn__node_rlp_finish,s)=(Some(panSem.Return ret),t) ->
room t+2<=room s.
Proof.
intros width sz M Ptrs Ord StG Pg Node Fr Tag Initial Small V L First Sources Outside Own Len C8 C16 Table Reads As Ap Rs Rp St Pad Hash Run;set(count:=sz+YoG vlen vf).
destruct(returned_decl _ _ _ _ _ _ _ Run)as(k&u&Read&A& ->).
assert(Ek:k=ValWord(n2w 3))by(apply(YFa s _ node 0 _ _ Node);[rewrite(proj1 WORD_ADD_0);exact Tag|exact Read]);subst k.
destruct(returned_decl _ _ _ _ _ _ _ A)as(pay&v&Rp0&B& ->).
assert(Vp:pay=ValWord(n2w 0)).
{ lazymatch type of Rp0 with eval ?st _=_=>eapply(YFa st(strlit "fr")fr 40(n2w 0)pay);[|exact Initial|exact Rp0]end.
unfold Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;exact Fr. }
subst pay;destruct(returned_decl _ _ _ _ _ _ _ B)as(cbuf&w&Rc&D0& ->).
destruct(returned_decl _ _ _ _ _ _ _ D0)as(clen&last&Rl&E& ->).
lazymatch type of E with evaluate(_,?st)=_=>set(entry:=st)in E end.
change(evaluate(Seq(YCg 2 YUy)(Seq(YCg 3 YUc)YbGY),entry)=(Some(panSem.Return ret),last))in E.
destruct(Ydq _ _ _ _ _(fun a b v R=>YuI(YCg 2 YUy)eq_refl a b(Some(panSem.Return v))R)E)as(mid&Ext&Later).
assert(Keys:Ya entry(strlit "node")node/\Ya entry(strlit "k")(n2w 3) /\Ya entry Yxp(n2w 0)).
{ unfold entry,Ya,Yxp;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;auto. }
destruct Keys as(Ne&Ke&Pe).
rewrite evaluate_eqn in Ext;cbn[YCg evaluate_body eval]in Ext;rewrite Ke in Ext;change(evaluate(panLang.Skip,entry)=(None,mid))in Ext;rewrite evaluate_eqn in Ext;injection Ext as<-.
destruct(Ydq _ _ _ _ _(fun a b v R=>YuI(YCg 3 YUc)eq_refl a b(Some(panSem.Return v))R)Later)as(mid&Scan&Header).
rewrite evaluate_eqn in Scan;cbn[YCg evaluate_body eval]in Scan;rewrite Ke in Scan;change(evaluate(YUc,entry)=(None,mid))in Scan.
assert(Fe:forall i,eval entry(Ykg i)=eval s(Ykg i))by(intro;apply(YXw s entry node i Node Ne);reflexivity).
pose proof(YbJm entry mid frame node child tag len value vlen vf 0 Reads Table M Own Ne Pe(eq_trans(Fe 160)V)(eq_trans(Fe 168)L)First Scan)as Measured.
pose proof(YbJn entry mid(proj1 M)Scan)as Data.
pose proof(f_equal fst Data)as Mem;pose proof(f_equal snd Data)as G;change(memory mid=memory s)in Mem;change(globals mid=globals s)in G.
pose proof(evaluate_invariants _ _ _ _ Scan)as(D&_&BE&_).
assert(Nm:Ya mid(strlit "node")node)by(unfold Ya;rewrite(Ybk(strlit "node")YUc eq_refl entry mid None Scan Logic.I);exact Ne).
assert(Km:Ya mid(strlit "k")(n2w 3))by(unfold Ya;rewrite(Ybk(strlit "k")YUc eq_refl entry mid None Scan Logic.I);exact Ke).
assert(Fm:forall i,eval mid(Ykg i)=eval s(Ykg i))by(intro;apply(YXw s mid node _ Node Nm D);rewrite Mem;reflexivity).
assert(Fir:YpK mid value vlen vf)by(apply(Y45 s mid _ _ _ D BE);[rewrite Mem;reflexivity|exact First]).
assert(C:w2n(n2w count:word64)=count)by(rewrite w2n_n2w,N.mod_small;[reflexivity|unfold count;lia]).
pose proof(header_drops mid last(n2w count)ret Measured ltac:(rewrite C;exact Small)ltac:(rewrite C;unfold count,sz;pose proof(width_pos vlen vf);lia) (YQ _ _ _ _ Scan M)Header)as Drop.
unfold room in*;rewrite G in Drop;exact Drop.
Qed.
Lemma leaf_call_drops {F} (s t:state 64 F)sp fr rest node:mapped s ->
YmR s sp(fr::rest) ->Ya s(strlit "nd")node ->YbHz s fr node ->
evaluate(YEJ,s)=(None,t) ->room t+2<=room s.
Proof.
intros Map(_&Low&Top&Links)Nd(hp&payload&compact&clen&cf&value&vlen&vf&Hp&Fit&Tag&Pay&Comp&Cl&
CF&VF&Ptr&Len&Pm&Lm&Sep&Before&CS&VS&PS&Sum)Call.
destruct(YbC _ _ _ _ _ Call Logic.I)as(vs&pc&ls&rt&ret&z&Args&L&Run&_& ->).
change(extra.OPT_MMAP(eval s)[Var Local(strlit "top");Var Local(strlit "nd")]=Some vs)in Args.
cbn[extra.OPT_MMAP eval]in Args;rewrite Top,Nd in Args;injection Args as<-.
change(lookup_code(code s)(strlit "_node_rlp_finish")[ValWord fr;ValWord node]=Some(pc,(ls,rt)))in L.
unfold lookup_code in L;rewrite(proj1 Map),YbGd in L;destruct(_&&_)%bool in L;[injection L as<- <- <-|discriminate].
lazymatch type of Run with evaluate(_,?st)=_=>set(entry:=st)in Run end.
assert(Keys:Ya entry(strlit "fr")fr/\Ya entry(strlit "node")node)by(split;reflexivity).
assert(Field:forall i w,memory s(node+n2w i)%w=panSem.Word w ->memaddrs s(node+n2w i)%w ->
eval entry(Ykg i)=Some(ValWord w)).
{ intros i w Cell Dom;unfold Ykg;cbn[eval];rewrite(Ybd entry _ _ _(proj2 Keys)).
cbn[ValWord mem_load mem_load_f];change(memaddrs entry)with(memaddrs s);change(memory entry)with(memory s);
destruct(classical_dec _)as[Yes|No];[rewrite Cell;reflexivity|contradiction]. }
change(room z+2<=room entry);exact(leaf_drops entry z fr node hp payload compact clen cf value vlen vf ret Map Hp Fit(proj2 Keys) (proj1 Keys)
Tag Pay Comp Cl CF VF(Field 48 value Ptr Pm) (Field 56 vlen Len Lm)Sep Before CS VS PS Sum Run).
Qed.
Lemma extension_call_drops {F} (s t:state 64 F)sp fr rest node:mapped s ->
YmR s sp(fr::rest) ->Ya s(strlit "nd")node ->YbK1 s fr node ->
evaluate(YEJ,s)=(None,t) ->room t+2<=room s.
Proof.
intros Map(_&Low&Top&Links)Nd(hp&fp&scratch&st&pad&compact&clen&cf&child&tag&len&
P&Ord&StG&Pg&Kind&Pay&Comp&Len&First&Before&Ptr&Pm&Tag&Length&Outside&
As&Ap&Rs&Rp&St&Pad&Digest&Small&Size&C8&C16)Call.
destruct(YbC _ _ _ _ _ Call Logic.I)as(vs&pc&ls&rt&ret&z&Args&L&Run&_& ->).
change(extra.OPT_MMAP(eval s)[Var Local(strlit "top");Var Local(strlit "nd")]=Some vs)in Args.
cbn[extra.OPT_MMAP eval]in Args;rewrite Top,Nd in Args;injection Args as<-.
change(lookup_code(code s)(strlit "_node_rlp_finish")[ValWord fr;ValWord node]=Some(pc,(ls,rt)))in L.
rewrite(proj1 Map)in L;destruct(YbHa _ _ _ _ _ _ _ _ _ _ YbGd L)as[-> [-> ->]].
lazymatch type of Run with evaluate(_,?st)=_=>set(entry:=st)in Run end.
assert(Keys:Ya entry(strlit "fr")fr/\Ya entry(strlit "node")node)by(split;reflexivity).
assert(Field:forall i w,memory s(node+n2w i)%w=panSem.Word w ->memaddrs s(node+n2w i)%w ->
eval entry(Ykg i)=Some(ValWord w)).
{ intros i w Cell Dom;unfold Ykg;cbn[eval];rewrite(Ybd entry _ _ _(proj2 Keys)).
cbn[ValWord mem_load mem_load_f];change(memaddrs entry)with(memaddrs s);change(memory entry)with(memory s);
destruct(classical_dec _)as[Yes|No];[rewrite Cell;reflexivity|contradiction]. }
set(frame:=YbK0(memory s)node child).
assert(Obs:forall m,holds frame m ->m(node+n2w 48)%w=memory s(node+n2w 48)%w/\m child=panSem.Word tag/\m(child+n2w 16)%w=panSem.Word len).
{ intros m H;rewrite<-Tag,<-Length;repeat split;apply H;left;unfold YbJz;cbn;auto. }
change(room z+2<=room entry);exact(extension_drops entry z frame fr node hp fp scratch st pad compact clen cf child tag len ret
Map P Ord ltac:(intros a _;reflexivity)StG Pg(proj2 Keys)(proj1 Keys)Kind Pay Comp Len First Before(Field 48 child Ptr Pm)
Obs Outside As Ap Rs Rp St Pad Digest Small Size C8 C16 Run).
Qed.
Lemma branch_call_drops {F} (s t:state 64 F)sp fr rest node:mapped s ->
YmR s sp(fr::rest) ->Ya s(strlit "nd")node ->YbK8 s fr node ->
evaluate(YEJ,s)=(None,t) ->room t+2<=room s.
Proof.
intros Map(_&Low&Top&Links)Nd(hp&fp&scratch&st&pad&child&tag&len&value&vlen&vf&
P&Ord&StG&Pg&Tag&Initial&Small&Ptr&Len&Pm&Lm&First&Below&Size&C8&C16&
Table&Reads&As&Ap&Rs&Rp&St&Pad&Hash)Call.
destruct(YbC _ _ _ _ _ Call Logic.I)as(vs&pc&ls&rt&ret&z&Args&L&Run&_& ->).
change(extra.OPT_MMAP(eval s)[Var Local(strlit "top");Var Local(strlit "nd")]=Some vs)in Args.
cbn[extra.OPT_MMAP eval]in Args;rewrite Top,Nd in Args;injection Args as<-.
change(lookup_code(code s)(strlit "_node_rlp_finish")[ValWord fr;ValWord node]=Some(pc,(ls,rt)))in L.
rewrite(proj1 Map)in L;destruct(YbHa _ _ _ _ _ _ _ _ _ _ YbGd L)as[-> [-> ->]].
lazymatch type of Run with evaluate(_,?st)=_=>set(entry:=st)in Run end.
assert(Keys:Ya entry(strlit "fr")fr/\Ya entry(strlit "node")node)by(split;reflexivity).
assert(Field:forall i w,memory s(node+n2w i)%w=panSem.Word w ->memaddrs s(node+n2w i)%w ->
eval entry(Ykg i)=Some(ValWord w)).
{ intros i w Cell Dom;unfold Ykg;cbn[eval];rewrite(Ybd entry _ _ _(proj2 Keys)).
cbn[ValWord mem_load mem_load_f];change(memaddrs entry)with(memaddrs s);change(memory entry)with(memory s);
destruct(classical_dec _)as[Yes|No];[rewrite Cell;reflexivity|contradiction]. }
set(frame:=YbJa(memory s)node child tag value vlen).
change(room z+2<=room entry);exact(branch_drops entry z frame fr node hp fp scratch st pad child tag len value vlen vf ret
Map P Ord StG Pg(proj2 Keys)(proj1 Keys)Tag Initial Small(Field 160 value Ptr Pm)(Field 168 vlen Len Lm)First
ltac:(intros m H a Source;apply H;right;left;exact Source)
(YbJc _ _ _ _ _ _ _ Below)ltac:(intros a _;reflexivity)Size C8 C16 Table
(YbJb _ _ _ _ _ _ _ Reads)As Ap Rs Rp St Pad Hash Run).
Qed.
Theorem finish_call_drops {F} root(start u t:state 64 F)sp fr rest:YdQA root start ->mapped u ->reached root start Y6t u ->YmR u sp(fr::rest) ->
evaluate(YEJ,u)=(None,t) ->room t+2<=room u.
Proof.
intros Sites Map At P Call;destruct(Sites _ _ _ _ At P _ Call)as(node&Nd& [Leaf|[Ext|Branch]]);
[exact(leaf_call_drops u t sp fr rest node Map P Nd Leaf Call)|exact(extension_call_drops u t sp fr rest node Map P Nd Ext Call)|exact(branch_call_drops u t sp fr rest node Map P Nd Branch Call)].
Qed.
End QdpT.

Module QdpU.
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
Import QT QU QaK QaZ QN QbL Qbc Qt6 QqA Qdl Qa0 QZ Qay Qgv Qaw Qhq Qav QcK Qa7Q QiZ QdI QQ Qfw Qa7R QfR QaG Qo9 QiS Q7v Qae QKJ.
Import alist.
Import Qk7 Qa7S Qa7T QZ Qo9 Qaw QaD QGk QJ QU Qdl QaP QbL Qa0 QE2 Qnb Qag QcD QY Qip Qa7V Qa7W Qfu QHv Qaf Qh1 Qk9 Qei QbW QnN QnC Qli Qa6E QQ Qat Qc2 QlY Qhm Qe5 QaK QaE QiQ QaDf QaDe Qlo QaDd QaJE QaJC QhL QGz Qc9 Qc7 QaJG QaJz Qnj Qi0 QcV QbS Qa6S QAQ QbK QkJ Qvl Qj9 QG QaF9 Qa7z Qa6R QaFl QaG4 Qa7q QaJF QaDg QIj Qab QaK0 QaK6 QeM QeO Qoq Qlh QdLb QdLZ QdLd QEA QdLi QdLj QmB QaeX QEM QkL Qqt Qau Qaj Qfm.
Import panSem.
Import Qae Qaw QN QU QeS QnF QaZ Qim QbJ Qdo QbK QQ QT Qgh QaD QlM Qh6 Qj9 Qna QiQ QJ Qnj Qh1 QnC QlY Qk9 Qli Qei Qat QbW Qip Qay QeJ Qa7r Qa7z QG Qa7q Qa80 Qaf Qa81 QaN Qrl.

Import Qaed Qaec Qaea QmB Qa8f Qo1 Qav Qab QnG QdU Qhu Qm3 QaP.
Import panProps.
Import QbL Qk7 QoE Qnb QaK QfR Qdl QnD Qak QaG Qap Qbc QpE Qp9 QfI Qa0 Qa1 Qj9 QdY QcX Ql8 Qag Qjm Qa6 QZ Qfu Qo5 QoZ Qn3.
Import Parameters.
Import Qoj QpY QpX QqI Qp0 Qp6 Qpr Qp2 QjG Qqq.
Import Qpg ProtectedGlobal QmB Qfw Qa3.
Import Qpi Qjr Qav QFB QdLi Qa8f Qa8b Qp5 Qa8e Qaee Qaec QnG Qa85 Qna QGz Qaef Qo1 QaJH QpD Qdog QdpT.
Open Scope N_scope.
Local Opaque evaluate Yi source_work.
 
Definition nd_e:exp 64:=match Ykp with Dec _ _ e _=>e|_=>panLang.Const(n2w 0)end.
Definition kind_e:exp 64:=match Ykp with Dec _ _ _(Dec _ _ e _)=>e|_=>panLang.Const(n2w 0)end.
Lemma walk_shape:Ykp=Dec(strlit "nd")One nd_e(Dec(strlit "k")One kind_e(Dec(strlit "child")One(panLang.Const(n2w 0))(Dec(strlit "found")One(panLang.Const(n2w 0))(Seq YwP Y6t)))).
Proof. vm_compute;reflexivity. Qed.
Definition scan_price:N:=Eval vm_compute in match cell_body walk_table YwP with Some n=>n|None=>0 end.
Definition push_price:N:=Eval vm_compute in match cell_body walk_table YY0 with Some n=>n|None=>0 end.
Lemma arms_checked:cell_body walk_table YwP=Some scan_price/\cell_body walk_table YY0=Some push_price/\
arena_check grows YwP=true/\arena_check grows YY0=true/\arena_check grows Yc9x=true.
Proof. vm_compute;repeat split;reflexivity. Qed.
Definition push_row:N:=(1+operand_steps nd_e)+((1+operand_steps kind_e)+((1+operand_steps(panLang.Const(n2w 0):exp 64))+((1+operand_steps(panLang.Const(n2w 0):exp 64))+(1+(scan_price+(YI Y6t+push_price)))))).
Eval vm_compute in(scan_price,push_price,push_row).
Lemma walk_grows:arena_check grows Ykp=true.
Proof. vm_compute;reflexivity. Qed.
Local Opaque walk_table scan_price push_price Ykp YwP nd_e kind_e.
Lemma dec_at {F} k sh e q(s:state 64 F)n:(forall v,eval s e=Some v ->YbL(set_var k v s)q n) ->YbL s(Dec k sh e q) ((1+operand_steps e)+n).
Proof. intros H r t j E Nt W;exact(YqP k sh e q s t r j n(fun v V u o h=>H v V o u h)E Nt W). Qed.
Lemma taken_if {F} e p q(s t:state 64 F)w b:eval s e=Some(ValWord w) ->w<>n2w 0 ->YbL s p b ->YbL s(If e p q)(YI(If e p q)+b).
Proof.
intros G Nz W r u k E Nt K;rewrite Ybb in K;cbn[work_layer]in K;rewrite G in K.
rewrite evaluate_eqn in E;cbn[evaluate_body]in E;rewrite G in E;rewrite<-?Ybb in K;unfold ValWord in E,K;cbv beta iota in E,K.
destruct(bool_decide(w=n2w 0))eqn:Z;[exfalso;exact(Nz(proj1(bool_decide_spec _)Z))|];cbn[negb]in E,K.
destruct(YaN YI p s)as[j J];rewrite J in K;cbv beta iota in K.
unfold YjB in K;cbn[option_map]in K;assert(Eq:k=YI(If e p q)+j)by congruence.
rewrite Eq;pose proof(W r u j E Nt J);lia.
Qed.
Section Step.
Context {F:Type}(root:prog 64)(start:state 64 F).
Hypothesis Protect:YbI5 root start.
Hypothesis Sites:YdQA root start.
Theorem walk_step(s t:state 64 F)sp q rest k:reached root start Ykp s ->mapped s ->Y8 s ->YmR s sp(q::rest) ->
evaluate(Ykp,s)=(None,t) ->source_work YI Ykp s=Some k ->
exists next after,YmR t next after/\((exists new,after=new::q::rest) /\k<=push_row/\room t<=room s \/after=rest/\k<=walk_row/\room t+2<=room s).
Proof.
intros Here M(hp&fp&ptr& (Hp&Fp&Sp) &Ordered)Packed Run Work;pose proof(proj1 M)as C.
pose proof(walk_row_work F s None t k M Run ltac:(discriminate)Work)as Any.
pose proof(grown Ykp s t None walk_grows M Run Logic.I)as Mono.
pose proof Run as Run0;pose proof Here as Here0.
destruct Packed as(G&Low&Top&Links);rewrite G in Sp;injection Sp as<-.
rewrite walk_shape in Run,Here.
destruct(YdU _ _ _ _ _ _ Run)as(nd&a&Read&A& ->).
destruct(Yg0 _ _ _ Read)as(node& ->).
destruct(YdU _ _ _ _ _ _ A)as(kind&b&Tag&B& ->).
destruct(Yg0 _ _ _ Tag)as(kd& ->).
destruct(YdU _ _ _ _ _ _ B)as(child&c& [= <-] &D& ->).
destruct(YdU _ _ _ _ _ _ D)as(found&last& [= <-] &E& ->).
destruct(Ya4 _ _ _ _ E)as(mid&Scan&Choice).
lazymatch type of Scan with evaluate(_,?st)=_=>set(entry:=st)in*end.
assert(K:Ya entry YbJ q/\Ya entry(strlit "child")(n2w 0)).
{ unfold entry,YbJ,Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;auto. }
assert(Initial:YmR entry sp(q::rest))by(exact(conj G(conj Low(conj(proj1 K)Links)))).
pose proof(reached_child _ _ _ _ _ _ Here(dec_run _ _ _ _ _ _ Read eq_refl))as H1.
pose proof(reached_child _ _ _ _ _ _ H1(dec_run _ _ _ _ _ _ Tag eq_refl))as H2.
pose proof(reached_child _ _ _ _ _ _ H2(dec_run(strlit "child")One(panLang.Const(n2w 0))_ _(ValWord(n2w 0))eq_refl eq_refl))as H3.
pose proof(reached_child _ _ _ _ _ _ H3(dec_run(strlit "found")One(panLang.Const(n2w 0))_ _(ValWord(n2w 0))eq_refl eq_refl))as H4.
assert(Site:reached root start Y6t mid)by exact(reached_child _ _ _ _ _ _ H4(seq_right_run _ _ _ _ Scan)).
pose proof(YbI3 entry mid sp q rest C Initial Scan)as Mid.
destruct arms_checked as(Q1&Q2&G1&G2&G3).
assert(Me:mapped entry)by exact M;pose proof(YQ _ _ _ _ Scan Me)as Mm.
pose proof(grown YwP entry mid None G1 Me Scan Logic.I)as Gs;change(room entry)with(room s)in Gs.
change(room(YcQ s _ _))with(room last)in Mono|-*.
destruct(YbI4 entry mid last hp fp sp q rest C(conj Hp(conj Fp G))Ordered Initial(proj2 K)Scan(Protect mid sp q rest Site Mid)Choice)as(next0&after0&Final0&_).
pose proof Choice as Choice0;unfold Y6t in Choice;rewrite evaluate_eqn in Choice;cbn[evaluate_body]in Choice.
destruct(eval mid Yb6a)as[[[w]|?|? ?]|]eqn:Dec0;try discriminate Choice.
destruct(bool_decide(w=n2w 0))eqn:Z;cbn[negb]in Choice.
-  
pose proof(YbHx mid last sp q rest(proj1 Mm)Mid(Protect mid sp q rest Site Mid)Choice)as(Final&Pop).
exists sp,rest;split;[repeat(apply YbI6;[discriminate|]);exact Final|right].
split;[reflexivity|split;[exact Any|]].
rewrite pop_code in Choice;destruct(Ya4 _ _ _ _ Choice)as(fin&Call&Tail).
pose proof(finish_call_drops root start mid fin sp q rest Sites Mm Site Mid Call)as Drop.
pose proof(grown Yc9x fin last None G3(YQ _ _ _ _ Call Mm)Tail Logic.I)as Gt.
lia.
-  
assert(Nz:w<>n2w 0)by(intro e;rewrite(proj2(bool_decide_spec _)e)in Z;discriminate Z).
assert(Moved:exists new next,YmR last next(new::q::rest)).
{ destruct(YbFa entry mid YwP _ _ eq_refl(proj2 K)Scan)as(nod&Child).
assert(Keep:forall key,In key[strlit "heap_ptr";strlit "frame_mem_ptr";strlit "scratch_ptr"] ->FLOOKUP(globals mid)key=FLOOKUP(globals entry)key).
{ intros key Kk;exact(YbG _ _(Ybx _ 4)YwP(scan_preserves_pointer key Kk)entry mid None C Scan). }
destruct Ordered as(_&Fit&Low1&Order&High&_).
destruct Mid as(Su&_&TopM&LinksM).
destruct(YbFn mid last sp fp hp nod(q::rest) (proj1 Mm)Su ltac:(rewrite Keep by(cbn;auto);exact Fp)
ltac:(unfold scratchStart in Low1;lia)TopM LinksM Child ltac:(rewrite Keep by(cbn;auto);exact Hp)Fit Low1 Choice)
as(new&_&_&_&New&_).
exists new,new;exact New. }
destruct Moved as(new&next&Final).
exists next,(new::q::rest);split;[repeat(apply YbI6;[discriminate|]);exact Final|left].
split;[exists new;reflexivity|split;[|exact Mono]].
assert(At:YbL s Ykp push_row);[|exact(At None _ k Run0 ltac:(discriminate)Work)].
clear Run0 Work Any;rewrite walk_shape;unfold push_row.
apply dec_at;intros v V;rewrite V in Read;injection Read as ->.
apply dec_at;intros v V1;rewrite V1 in Tag;injection Tag as ->.
apply dec_at;intros v V2;injection V2 as<-.
apply dec_at;intros v V3;injection V3 as<-.
apply Yzh;[exact(fun r1 t1 k1 E1 N1 W1=>YkXn F _ _ _(YkXt F)Q1 entry r1 t1 k1 Me E1 N1 W1)|].
intros m2 Scan2;change(evaluate(YwP,entry)=(None,m2))in Scan2;rewrite Scan in Scan2;injection Scan2 as<-.
unfold Y6t;apply(taken_if _ _ _ mid last w _ Dec0 Nz).
exact(fun r1 t1 k1 E1 N1 W1=>YkXn F _ _ _(YkXt F)Q2 mid r1 t1 k1 Mm E1 N1 W1).
Qed.
End Step.
End QdpU.

Module QdpV.
Import QmB Qaee.


Import QahR Qq3 QGh.

Import Q8X QahL QahM Qagv Qagk QafH QafL.

Import Qaey Q2m QjC QqN QjJ Qis Qof Qod QYa Qnh Q19 Qn0 Q9P QafG Qaez Qaem Qaeu Qaev QBy Qaex Qaei Qaeq Qaer Qaef Qao Qa2 QT QU Qac QQ Qau Qaj Qde Qcn QXw QZL QAR QwL Qcy QeM QJm QeO QsB QcIA QbB Qce QaY QgC Qw6 QlB Qpj Qix QkB Qai QbI QaM QEX Qro Qaa Qbe Qcm Qa4 QbH Qcx QbC QG QN Qap QaF QaL QJ Qaf.
Import SourceAllocation.
Import Classical.
Import ZArith.
Import option.
Import words alignment.
Import finite_map alist.
Import Base.
Import list.

Import extra.
Import alignment.
Import SourceSemantics.
Import Lia.
Import QOR QjQ Qagv Qxv Qro QAC.

Import QaqM QjS QsH QeA Qb5 Q8X Q9P QAR QhA QbY Qep QWo Qakf Qh9 Qju QqN Qba QyA Qai Qof Qaa QaL.

Import QT QN QaMv QQ Q2m Qod Qn0 Qaj Qau Qde Qcn Qcz Qav Qbe QaM0 QqC Qrh QaKk QFK QF3 QaKa Q19 QaMt QbI QJ QG QjJ QjC Qis QiW QnV QBK QYa QaJS Qnh Q3w.
Import Submission.
Import Ast GasLimit.
Import Challenge SourceSemantics NatE SubmissionModel Observations.
Import ffi.
Import QPW QBK QarF.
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
Import QT QU QaK QaZ QN QbL Qbc Qt6 QqA Qdl Qa0 QZ Qay Qgv Qaw Qhq Qav QcK Qa7Q QiZ QdI QQ Qfw Qa7R QfR QaG Qo9 QiS Q7v Qae QKJ.
Import alist.
Import Qk7 Qa7S Qa7T QZ Qo9 Qaw QaD QGk QJ QU Qdl QaP QbL Qa0 QE2 Qnb Qag QcD QY Qip Qa7V Qa7W Qfu QHv Qaf Qh1 Qk9 Qei QbW QnN QnC Qli Qa6E QQ Qat Qc2 QlY Qhm Qe5 QaK QaE QiQ QaDf QaDe Qlo QaDd QaJE QaJC QhL QGz Qc9 Qc7 QaJG QaJz Qnj Qi0 QcV QbS Qa6S QAQ QbK QkJ Qvl Qj9 QG QaF9 Qa7z Qa6R QaFl QaG4 Qa7q QaJF QaDg QIj Qab QaK0 QaK6 QeM QeO Qoq Qlh QdLb QdLZ QdLd QEA QdLi QdLj QmB QaeX QEM QkL Qqt Qau Qaj Qfm.
Import panSem.
Import Qae Qaw QN QU QeS QnF QaZ Qim QbJ Qdo QbK QQ QT Qgh QaD QlM Qh6 Qj9 Qna QiQ QJ Qnj Qh1 QnC QlY Qk9 Qli Qei Qat QbW Qip Qay QeJ Qa7r Qa7z QG Qa7q Qa80 Qaf Qa81 QaN Qrl.

Import Qaed Qaec Qaea QmB Qa8f Qo1 Qav Qab QnG QdU Qhu Qm3 QaP.
Import panProps.
Import QbL Qk7 QoE Qnb QaK QfR Qdl QnD Qak QaG Qap Qbc QpE Qp9 QfI Qa0 Qa1 Qj9 QdY QcX Ql8 Qag Qjm Qa6 QZ Qfu Qo5 QoZ Qn3.
Import Parameters.
Import Qoj QpY QpX QqI Qp0 Qp6 Qpr Qp2 QjG Qqq.
Import Qpg ProtectedGlobal QmB Qfw Qa3.
Import Qpi Qjr Qav QFB QdLi Qa8f Qa8b Qp5 Qa8e Qaee Qaec QnG Qa85 Qna QGz Qaef Qo1 QaJH QpD QdpT QdpU Qa6S QcH QfU QcK QvA QAg Qdog.
Open Scope N_scope.
Local Opaque evaluate Yi source_work.
 
Definition rate:N:=120000000000000.
Local Opaque walk_table Ykp.
Fixpoint straight(p:prog 64) :bool:=
match p with Dec _ _ _ q|DecCall _ _ _ _ q=>straight q
|Seq x y|If _ x y=>straight x&&straight y
|panLang.Call(Some(_,None))_ _|panLang.Skip=>true
|While _ b=>straight b
|_=>ordinary_code p end.
Lemma straight_sound {F} p:straight p=true ->forall(s t:state 64 F)r,
evaluate(p,s)=(r,t) ->YaBc r.
Proof.
induction p;cbn[straight];intros H st t r E;try solve[exact(YaBd _ H _ _ _ E)|discriminate H].
all:rewrite evaluate_eqn in E;cbn[evaluate_body]in E;rewrite ?fix_clock_evaluate in E.
- injection E as<- _;exact I.
- destruct(eval st e);[destruct(bool_decide _)|];try solve[injection E as<- _;exact I].
destruct(evaluate(p,_))as[o u]eqn:R;injection E as<- _;exact(IHp H _ _ _ R).
- apply Bool.andb_true_iff in H as[A B];destruct(evaluate(p1,st))as[[o|]u]eqn:L;[injection E as<- <-;exact(IHp1 A _ _ _ L)|exact(IHp2 B _ _ _ E)].
- apply Bool.andb_true_iff in H as[A B];destruct(eval st e)as[[[w]| | ]|];try solve[injection E as<- _;exact I].
destruct(negb _);[exact(IHp1 A _ _ _ E)|exact(IHp2 B _ _ _ E)].
- remember(clock st)as n eqn:C;revert st C E;induction n as[n IHn]using(well_founded_induction N.lt_wf_0);intros st ->E.
destruct(eval st e)as[[[w]|fs|nm fs]|];try solve[injection E as<- _;exact I].
destruct(negb _);[|injection E as<- _;exact I];destruct(clock st=?0)eqn:Zero;[injection E as<- _;exact I|].
destruct(evaluate(p,dec_clock st))as[out u]eqn:B;pose proof(IHp H _ _ _ B)as Ok;destruct out as[out|].
+destruct out;try contradiction;injection E as<- _;exact I.
+pose proof(evaluate_clock _ _ _ _ B)as Bound;cbn[clock dec_clock set_clock]in Bound;apply N.eqb_neq in Zero.
rewrite evaluate_eqn in E;cbn[evaluate_body]in E;rewrite fix_clock_evaluate in E.
exact(IHn(clock u)ltac:(lia)u eq_refl E).
- destruct o as[[dst[[tag[key h]]|]]|];try discriminate H.
destruct(extra.OPT_MMAP _ _);[|injection E as<- _;exact I];destruct(lookup_code _ _ _)as[[pc[ls rt]]|];[|injection E as<- _;exact I].
destruct(clock st=?0);[injection E as<- _;exact I|];rewrite fix_clock_evaluate in E.
destruct(evaluate(pc,_))as[[res|]u];[destruct res|];try solve[injection E as<- _;exact I].
destruct(negb _);[injection E as<- _;exact I|];destruct dst as[[kind key]|];[destruct(is_valid_value _ _ _ _)|];injection E as<- _;exact I.
- destruct(extra.OPT_MMAP _ _);[|injection E as<- _;exact I];destruct(lookup_code _ _ _)as[[pc[ls rt]]|];[|injection E as<- _;exact I].
destruct(clock st=?0);[injection E as<- _;exact I|];rewrite fix_clock_evaluate in E.
destruct(evaluate(pc,_))as[[res|]u];[destruct res|];try solve[injection E as<- _;exact I].
destruct(_&&_)%bool;[|injection E as<- _;exact I];destruct(evaluate(p,_))as[o z]eqn:B;injection E as<- _;exact(IHp H _ _ _ B).
Qed.
Lemma walk_plain:straight Ykp=true/\straight(While Ykk Ykp)=true.
Proof. Local Transparent Ykp. vm_compute;repeat split;reflexivity. Qed.
Local Opaque Ykp.
Lemma rate_checked:walk_row+push_row+8<=2*rate/\fill_loop_price<=rate*depth/\fill_price<=rate*depth.
Proof. vm_compute;repeat split;discriminate. Qed.
Lemma loop_steps:YI(While Ykk Ykp)=4.
Proof. vm_compute;reflexivity. Qed.
Local Opaque walk_row push_row rate fill_loop_price fill_price depth Ykk.
Section Loop.
Context {F:Type}(root:prog 64)(start:state 64 F).
Hypothesis Protect:YbI5 root start.
Hypothesis Sites:YdQA root start.
Hypothesis Size:YbFk root start.
Definition A:N:=4+push_row.
Lemma guard_off(s:state 64 F)sp frames:YmR s sp frames ->eval s Ykk=Some(ValWord(n2w 0)) ->frames=[].
Proof.
Local Transparent Ykk.
intros(_&_&Top&Links)G;destruct frames as[|q rest];[reflexivity|exfalso].
destruct Links as(_&NZ&_).
change(FLOOKUP(locals s)(strlit "top")=Some(ValWord q))in Top;cbn[Ykk Yx8 eval]in G;rewrite Top in G.
cbn -[bool_decide w2n n2w]in G;injection G as G.
unfold asm.word_cmp in G;cbn -[bool_decide w2n n2w]in G;rewrite ?(proj2(bool_decide_spec _)NZ)in G;repeat match type of G with context[bool_decide ?b]=>destruct(bool_decide b)eqn:?;cbn in G end;try discriminate G;
repeat match goal with H:bool_decide _=true|-_=>apply bool_decide_spec in H end;try contradiction.
Qed.
Lemma guard_empty(s:state 64 F)sp v:YmR s sp[] ->eval s Ykk=Some(ValWord v) ->v=n2w 0.
Proof.
intros(_&_&Top&_)G;change(FLOOKUP(locals s)(strlit "top")=Some(ValWord(n2w 0)))in Top;cbn[Ykk Yx8 eval]in G;rewrite Top in G.
change(Some(ValWord(n2w 0))=Some(ValWord v))in G;injection G as<-;reflexivity.
Qed.
Local Opaque Ykk.
Lemma walk_total:forall c(s t:state 64 F)sp frames k,clock s=c ->reached root start(While Ykk Ykp)s ->mapped s ->Y8 s ->YmR s sp frames ->
evaluate(While Ykk Ykp,s)=(None,t) ->source_work YI(While Ykk Ykp)s=Some k ->
k+rate*room t+A*N.of_nat(List.length frames)<=4+rate*room s.
Proof.
pose proof rate_checked as(Rt&_&_).
induction c as[c IH]using(well_founded_induction N.lt_wf_0).
intros s t sp frames k Ck Here M Ar Packed E W.
rewrite Ybb in W;cbn[work_layer]in W;unfold Yao in W;rewrite loop_steps in W.
rewrite evaluate_eqn in E;cbn[evaluate_body]in E;rewrite fix_clock_evaluate in E.
destruct(eval s Ykk)as[[[v]|fs|nm fs]|]eqn:G;try discriminate E.
destruct(bool_decide(v=n2w 0))eqn:Z;cbn[negb andb]in E,W.
{ apply bool_decide_spec in Z;subst v;rewrite(guard_off s sp frames Packed G);injection W as<-;injection E as<-;cbn;lia. }
destruct(clock s=?0)eqn:K;[discriminate E|apply N.eqb_neq in K].
cbn[negb andb]in W;destruct(evaluate(Ykp,dec_clock s))as[res u]eqn:B.
assert(Nz:v<>n2w 0)by(intro e;apply(proj2(bool_decide_spec _))in e;congruence).
destruct(YaN YI Ykp(dec_clock s))as[j J].
rewrite<-?Ybb,J in W.
destruct frames as[|q rest].
{ exfalso;exact(Nz(guard_empty s sp v Packed G)). }
pose proof(proj1 walk_plain)as P3.
destruct res as[res|].
{ exfalso;pose proof(straight_sound Ykp P3 _ _ _ B)as Bad;destruct res;try discriminate E;exact Bad. }
pose proof(reached_child _ _ _ _ _ _ Here(while_body_run _ _ _ _ G Nz K))as Inside.
destruct(walk_step root start Protect Sites(dec_clock s)u sp q rest j Inside M Ar Packed B J)as(next&after&New&Move).
cbn[Yli]in W;destruct(YaN YI(While Ykk Ykp)u)as[h H];rewrite H in W.
assert(Next:reached root start(While Ykk Ykp)u)by(eapply reached_child;[exact Here|eapply while_next_run;[exact G|exact Nz|exact K|exact B|auto]]).
assert(Lt:clock u<c). { pose proof(run_clock _ _ _ _ B)as Le;change(clock(dec_clock s))with(clock s-1)in Le;rewrite<-Ck;lia. }
pose proof(IH _ Lt u t next after h eq_refl Next(YQ _ _ _ _ B M) (YbGk(dec_clock s)u None M Ar B Logic.I)New E H)as Rest.
change(room(dec_clock s))with(room s)in Move.
assert(Kq:k=4+(j+h))by(cbn[option_map YjB Yp7 YAz]in W;congruence);rewrite Kq.
unfold A in*;destruct Move as[((new& ->) &J1&R1)|(-> &J1&R1)];cbn[List.length]in*;rewrite ?Nat2N.inj_succ in*;nia.
Qed.
Theorem walk_pays(s:state 64 F)q:reached root start(While Ykk Ykp)s ->mapped s ->Y8 s ->YmR s q[q] ->
pays rate s(While Ykk Ykp)4.
Proof.
intros Here M Ar Packed r t k E Nt W;pose proof rate_checked as(_&Lp&_).
pose proof(sharp_walk_work root start Size s r t k Here M E Nt W)as Any.
destruct r as[r|];[|unfold left;pose proof(walk_total _ s t q[q]k eq_refl Here M Ar Packed E W);lia].
assert(depth<=room s)by(unfold room;lia).
destruct r;cbn[left];try nia.
all:exfalso;exact(straight_sound _(proj2 walk_plain)_ _ _ E).
Qed.
End Loop.
End QdpV.

Module QdpW.
Import QmB Qaee.


Import QahR Qq3 QGh.

Import Q8X QahL QahM Qagv Qagk QafH QafL.

Import Qaey Q2m QjC QqN QjJ Qis Qof Qod QYa Qnh Q19 Qn0 Q9P QafG Qaez Qaem Qaeu Qaev QBy Qaex Qaei Qaeq Qaer Qaef Qao Qa2 QT QU Qac QQ Qau Qaj Qde Qcn QXw QZL QAR QwL Qcy QeM QJm QeO QsB QcIA QbB Qce QaY QgC Qw6 QlB Qpj Qix QkB Qai QbI QaM QEX Qro Qaa Qbe Qcm Qa4 QbH Qcx QbC QG QN Qap QaF QaL QJ Qaf.
Import SourceAllocation.
Import Classical.
Import ZArith.
Import option.
Import words alignment.
Import finite_map alist.
Import Base.
Import list.

Import extra.
Import alignment.
Import SourceSemantics.
Import Lia.
Import QOR QjQ Qagv Qxv Qro QAC.

Import QaqM QjS QsH QeA Qb5 Q8X Q9P QAR QhA QbY Qep QWo Qakf Qh9 Qju QqN Qba QyA Qai Qof Qaa QaL.

Import QT QN QaMv QQ Q2m Qod Qn0 Qaj Qau Qde Qcn Qcz Qav Qbe QaM0 QqC Qrh QaKk QFK QF3 QaKa Q19 QaMt QbI QJ QG QjJ QjC Qis QiW QnV QBK QYa QaJS Qnh Q3w.
Import Submission.
Import Ast GasLimit.
Import Challenge SourceSemantics NatE SubmissionModel Observations.
Import ffi.
Import QPW QBK QarF.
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
Import QT QU QaK QaZ QN QbL Qbc Qt6 QqA Qdl Qa0 QZ Qay Qgv Qaw Qhq Qav QcK Qa7Q QiZ QdI QQ Qfw Qa7R QfR QaG Qo9 QiS Q7v Qae QKJ.
Import alist.
Import Qk7 Qa7S Qa7T QZ Qo9 Qaw QaD QGk QJ QU Qdl QaP QbL Qa0 QE2 Qnb Qag QcD QY Qip Qa7V Qa7W Qfu QHv Qaf Qh1 Qk9 Qei QbW QnN QnC Qli Qa6E QQ Qat Qc2 QlY Qhm Qe5 QaK QaE QiQ QaDf QaDe Qlo QaDd QaJE QaJC QhL QGz Qc9 Qc7 QaJG QaJz Qnj Qi0 QcV QbS Qa6S QAQ QbK QkJ Qvl Qj9 QG QaF9 Qa7z Qa6R QaFl QaG4 Qa7q QaJF QaDg QIj Qab QaK0 QaK6 QeM QeO Qoq Qlh QdLb QdLZ QdLd QEA QdLi QdLj QmB QaeX QEM QkL Qqt Qau Qaj Qfm.
Import panSem.
Import Qae Qaw QN QU QeS QnF QaZ Qim QbJ Qdo QbK QQ QT Qgh QaD QlM Qh6 Qj9 Qna QiQ QJ Qnj Qh1 QnC QlY Qk9 Qli Qei Qat QbW Qip Qay QeJ Qa7r Qa7z QG Qa7q Qa80 Qaf Qa81 QaN Qrl.

Import Qaed Qaec Qaea QmB Qa8f Qo1 Qav Qab QnG QdU Qhu Qm3 QaP.
Import panProps.
Import QbL Qk7 QoE Qnb QaK QfR Qdl QnD Qak QaG Qap Qbc QpE Qp9 QfI Qa0 Qa1 Qj9 QdY QcX Ql8 Qag Qjm Qa6 QZ Qfu Qo5 QoZ Qn3.
Import Parameters.
Import Qoj QpY QpX QqI Qp0 Qp6 Qpr Qp2 QjG Qqq.
Import Qpg ProtectedGlobal QmB Qfw Qa3.
Import Qpi Qjr Qav QFB QdLi Qa8f Qa8b Qp5 Qa8e Qaee Qaec QnG Qa85 Qna QGz Qaef Qo1 QaJH QpD QdpT QdpU Qa6S QcH QfU QcK QvA QAg.

Import QsD Qvx QdpV Qdog.
Open Scope N_scope.
Local Opaque evaluate.
 
Definition walk_facts {F}(start:state 64 F):Prop:=mapped start/\(forall st,reached QG.entry_call start(Yh guestFn__node_rlp_fill)st ->Y8 st) /\
YdQA QG.entry_call start/\YbI5 QG.entry_call start/\YbFk QG.entry_call start.
Theorem covered_walk_facts:covered_starts(fun _ _ s0 k=>walk_facts(set_clock k s0)).
Proof.
refine(YbZ _ _ _(YaA _ _ Yhr YkOC)).
intros input ctxt s0 k(D&Funds&Output&Next&Steps&Writers&Arrays&Withdrawals&Layout).
unfold start_setup in D;cbv zeta.
set(start:=set_clock k s0)in*.
assert(Roots:YdZv start)by(intros lower U P h T At;destruct(Funds lower U P h T At)as(n&Pot&_);exists n;exact Pot).
pose proof(Ye0i input ctxt s0 k D Roots Next)as Records.
destruct(YhtT input ctxt s0 k D Output Layout Records)as(Sites&Zero).
destruct(Ydz5 input ctxt s0 k D Sites Writers)as(Setters&Pools).
assert(P:YdRi(set_clock k s0)).
{ intros node h en q caller args At Path Here Case Cell NZ _ _ _.
exact(Pools node h en q caller args At Path Here Case Cell NZ). }
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YR guestAst _ s0 D)).
pose proof(Yae _ _ _ D)as B;change(base_addr start=n2w 2701131776)in B.
assert(Entries:YdSU start).
{ apply(YdY3 input ctxt s0 k D Sites(Arrays Sites)).
exact(Withdrawals Sites). }
pose proof(YdSX input ctxt s0 k D Sites(YdSf input ctxt s0 k D)Entries P)as Measured.
pose proof(YdRf start M B Sites)as Fill;pose proof(YdQB QG.entry_call start M Measured)as Pres.
split;[exact M|split;[exact Fill|split;[exact Measured|split;[exact Pres|exact(YdQ9 start M Fill Pres)]]]].
Qed.
Local Opaque Yi source_work.
Definition full:=over(trie_tops++trie_layers).
Definition paid_everywhere p n:Prop:=covered_starts(fun _ _ s0 k=>paid rate QG.entry_call(set_clock k s0)p n).
Definition tail_after:prog 64:=match YLs with Seq _ b=>b|_=>panLang.Skip end.
Lemma tail_shape:YLs=Seq(While Ykk Ykp)tail_after.
Proof. vm_compute;reflexivity. Qed.
Definition no_bodies(_:mlstring):option N:=None.
Definition tail_price:N:=Eval vm_compute in match heap_quote rate full no_marks no_bodies tail_after with Some n=>1+(4+n)|None=>0 end.
Definition fill_marks(p:prog 64):option N:=match p with Seq(While _ _)_=>Some tail_price|_=>None end.
Definition fill_paid:N:=Eval vm_compute in match heap_quote rate full fill_marks no_bodies(Yh guestFn__node_rlp_fill)with Some n=>n|None=>0 end.
Definition fill_only(f:mlstring):option N:=if bool_decide(f=strlit "_node_rlp_fill")then Some fill_paid else None.
Definition rlp_paid:N:=Eval vm_compute in match heap_quote rate full no_marks fill_only(Yh guestFn_node_rlp)with Some n=>n|None=>0 end.
Definition rlp_only(f:mlstring):option N:=if bool_decide(f=strlit "node_rlp")then Some rlp_paid else None.
Definition hash_paid:N:=Eval vm_compute in match heap_quote rate full no_marks rlp_only(Yh guestFn_node_hash)with Some n=>n|None=>0 end.
Definition hash_only(f:mlstring):option N:=if bool_decide(f=strlit "node_hash")then Some hash_paid else None.
Definition root_paid:N:=Eval vm_compute in match heap_quote rate full no_marks hash_only(Yh guestFn_mpt_root)with Some n=>n|None=>0 end.
Eval vm_compute in(tail_price,fill_paid,rlp_paid,hash_paid,root_paid).
Lemma quotes_checked:heap_quote rate full no_marks no_bodies tail_after=Some(tail_price-5) /\heap_quote rate full fill_marks no_bodies(Yh guestFn__node_rlp_fill)=Some fill_paid/\
heap_quote rate full no_marks fill_only(Yh guestFn_node_rlp)=Some rlp_paid/\heap_quote rate full no_marks rlp_only(Yh guestFn_node_hash)=Some hash_paid/\
heap_quote rate full no_marks hash_only(Yh guestFn_mpt_root)=Some root_paid/\tail_price=1+(4+(tail_price-5)) /\0<fill_paid/\0<rlp_paid/\0<hash_paid/\0<root_paid.
Proof. vm_compute;repeat split;reflexivity. Qed.
Lemma fill_regions:marked_regions fill_marks(Yh guestFn__node_rlp_fill)=[(YLs,tail_price)].
Proof. vm_compute;reflexivity. Qed.
Lemma no_regions p:marked_regions no_marks p=[].
Proof.
assert(N0:forall p q m,List.In(q,m)(marked_regions no_marks p) ->False).
{ fix rec 1;intros p0 q m In;destruct p0;cbn[marked_regions no_marks]in In;try exact In;try exact(rec _ _ _ In);
try(apply in_app_or in In as[In|In];exact(rec _ _ _ In)).
destruct o as[[dst[[tag[key h]]|]]|];try exact In;exact(rec _ _ _ In). }
destruct(marked_regions no_marks p)as[|[q m]l]eqn:E;[reflexivity|destruct(N0 p q m);rewrite E;left;reflexivity].
Qed.
Lemma bodies_named:FLOOKUP Yi(strlit "node_rlp")=Some([(strlit "node",One)],(Yh guestFn_node_rlp,Comb[One;One])) /\
FLOOKUP Yi(strlit "node_hash")=Some([(strlit "node",One)],(Yh guestFn_node_hash,One)).
Proof. vm_compute;split;reflexivity. Qed.
Local Opaque full rate heap_quote fill_paid rlp_paid hash_paid root_paid tail_price.
Lemma one_body {F} root(start:state 64 F)g args q sh u:FLOOKUP Yi g=Some(args,(q,sh)) ->paid rate root start q u ->
forall f ps p sh n s,FLOOKUP Yi f=Some(ps,(p,sh)) ->(if bool_decide(f=g)then Some u else None)=Some n ->reached root start p s ->mapped s ->pays rate s p n.
Proof.
intros D P f ps p sh' n s Df B R M;destruct(bool_decide(f=g))eqn:E;[|discriminate B];apply bool_decide_spec in E;subst f;injection B as<-.
rewrite D in Df;injection Df as _ ->_;exact(P s R M).
Qed.
Theorem root_heap_paid:paid_everywhere(Yh guestFn_mpt_root)root_paid.
Proof.
refine(YbZ _ _ _(YaA _ _ trie_env_covered covered_walk_facts)).
intros input ctxt s0 k(Env&Map&Arena&Sites&Protect&Size);change(over(trie_tops++trie_layers))with full in Env.
set(start:=set_clock k s0)in*.
destruct quotes_checked as(Q0&Q1&Q2&Q3&Q4&Tp&_);destruct bodies_named as(D1&D2).
assert(None0:forall f ps p sh n s,FLOOKUP Yi f=Some(ps,(p,sh)) ->no_bodies f=Some n ->reached QG.entry_call start p s ->mapped s ->pays rate s p n)by(intros;discriminate).
assert(P0:paid rate QG.entry_call start YLs tail_price).
{ intros s R M;destruct(YdPr start s Map Arena R)as(Ar&q&Packed);rewrite tail_shape in R|- *;rewrite Tp.
apply pays_seq;[exact(walk_pays QG.entry_call start Protect Sites Size s q(reached_child _ _ _ _ _ _ R(seq_left_run _ _ _))M Ar Packed)|].
intros u E;refine(quote_marks rate QG.entry_call start full Env no_marks no_bodies None0 tail_after _ _ Q0 u(reached_child _ _ _ _ _ _ R(seq_right_run _ _ _ _ E))(YQ _ _ _ _ E M)).
intros q0 m I0;rewrite no_regions in I0;destruct I0. }
assert(P1:paid rate QG.entry_call start(Yh guestFn__node_rlp_fill)fill_paid).
{ refine(quote_marks rate QG.entry_call start full Env fill_marks no_bodies None0 _ _ _ Q1).
intros q0 m I0;rewrite fill_regions in I0;destruct I0 as[I0|[]];injection I0 as<- <-;exact P0. }
assert(P2:paid rate QG.entry_call start(Yh guestFn_node_rlp)rlp_paid).
{ refine(quote_marks rate QG.entry_call start full Env no_marks fill_only(one_body _ _ _ _ _ _ _ Yb1a P1)_ _ _ Q2);intros q0 m I0;rewrite no_regions in I0;destruct I0. }
assert(P3:paid rate QG.entry_call start(Yh guestFn_node_hash)hash_paid).
{ refine(quote_marks rate QG.entry_call start full Env no_marks rlp_only(one_body _ _ _ _ _ _ _ D1 P2)_ _ _ Q3);intros q0 m I0;rewrite no_regions in I0;destruct I0. }
refine(quote_marks rate QG.entry_call start full Env no_marks hash_only(one_body _ _ _ _ _ _ _ D2 P3)_ _ _ Q4);intros q0 m I0;rewrite no_regions in I0;destruct I0.
Qed.
End QdpW.

Module QdpX.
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
Import Qa1 QU QT QbS QtP Qc9 Qat QQ QN Qc2 QcV Qmk Qyo QxH QbW Qmg Qk2 QBO Qdl Qnn Qc7 QaE.
Import extra.
Import SourceSemantics.
Import QO9 QMG QNr QBr QOZ Qp1 QeX QpD Qgq QNY QfG QoW QpB QN9.
Import list.
Import Qei QtC Qe5 Qgq QsO QDg QkJ QzQ Qt3 Qqb Qob QOq Qyz QmV QQY Qi6 Qvl Qja QEM QRQ QdY QY QnM QtR Qof Qod Qn0 Qom QGz Qc9 QsD QeS Qdo QaS Qcq QbN Qcs Qax Qft QfO QJ Qaa Qg1 Qat QbK Qav QaP Qiw Qa4 QbJ Qgh Qvx QAQ Qae Qaw Qh6 QvA QyJ Qdog Qa6S.












Open Scope N_scope.
Local Opaque evaluate Yi.



















Local Opaque root_lookup.
Local Abbreviation replay:=(Yh guestFn_compute_state_root).
 
Lemma work_more {F}(s:state 64 F)p a b:YbL s p a ->a<=b ->YbL s p b.
Proof. intros W L r t k E Nt K;pose proof(W r t k E Nt K);lia. Qed.
Definition heap_cap_cost r1 r3 r4 w e L c:=YVQ(count_word "sw") (YVQ zero
(1+((scan_cost(below(strlit "i") (var "cap"))YuO r1 L+c*(2952790118+depth))+tail_cost r3 r4 w e L))).
Lemma room_cap {F}(s:state 64 F):room s<=2952790118+depth.
Proof. unfold room,lift;pose proof(Yb6S(globals s))as H;destruct(_<? _);lia. Qed.
Definition paying z(f:mlstring):option N:=if bool_decide(f=strlit "mpt_root")then Some z else None.
Lemma root_body_pays {F} root(start:state 64 F)C z:paid C root start(Yh guestFn_mpt_root)z ->
forall f ps p sh n s,FLOOKUP Yi f=Some(ps,(p,sh)) ->paying z f=Some n ->reached root start p s ->mapped s ->pays C s p n.
Proof.
intros P f ps p sh n s Df B R M;unfold paying in B;destruct(bool_decide(f=strlit "mpt_root"))eqn:E;[|discriminate B];apply bool_decide_spec in E;subst f;injection B as<-.
pose proof Yb1c as D0;revert D0 P;generalize(Yh guestFn_mpt_root);intros q D0 P;rewrite D0 in Df;injection Df as _<- _;exact(P s R M).
Qed.
Definition heap_root_calc L c za callee w:=
bind(heap_quote c callee no_marks(paying za)slot_row) (fun r=>bind(heap_quote c callee no_marks(paying za)YkOX) (fun t=>
bind(heap_quote c callee(mark_at "pass" (pass_cost r L t)) (paying za)YuO) (fun r1=>
bind(region_quote no_marks no_loops callee YGp) (fun r3=>bind(region_quote no_marks no_loops callee account_row) (fun r4=>bind(region_quote no_marks no_loops callee YSU) (fun e=>
region_quote(mark_at "cap" (heap_cap_cost r1 r3 r4 w e L c))no_loops callee replay)))))).
Section Composition.
Context {F:Type}.
Variable root:prog 64.
Variable start:state 64 F.
Variables L C w za:N.
Variable callee:mlstring ->option N.
Hypothesis small:L<2^63.
Hypothesis Counts:Y53 root start L.
Hypothesis Env:YiY root start callee.
Hypothesis Wit:Yb2 root start(Yh guestFn_mpt_from_witness)w.
Hypothesis Rootp:paid C root start(Yh guestFn_mpt_root)za.
Let Paying:=root_body_pays root start C za Rootp.
Local Opaque slot_row YuO YGp account_row YkOX YkOa YSU scan_cost.
Lemma heap_pass_row r:paid C root start slot_row r ->paid C root start YkOW(YkOe r L).
Proof.
intros Row s R M.
destruct phrases as(_&_&_&_&_&_&_&_&_&_&E1&E2&E3).
rewrite E1 in R|-*;unfold YkOe;apply pays_dec;intros z Z Sh.
pose proof(reached_child _ _ _ _ _ _ R(dec_run _ _ _ _ _ _ Z Sh))as R1;cbn[zero eval]in Z;injection Z as<-.
pose proof(proj1(proj2 Counts)_ R1 M)as(tab&pos&Tab&Slot&Fit).
rewrite E2 in R1|-*;apply pays_dec;intros v V Sh2.
pose proof(reached_child _ _ _ _ _ _ R1(dec_run _ _ _ _ _ _ V Sh2))as R2.
pose proof(YOJ _ _ _ _ _ Tab Slot V)as ->.
rewrite E3 in R2|-*;apply pays_seq.
- refine(counted_pays C root start _(strlit "j")(var "icount")slot_row pos r L _ small _ _ _ Row _ _ _ _ Fit).
+exact(f_equal(fun x=>fst(fst(fst(fst(fst(fst(fst(fst x)))))))) (proj1 root_strides)).
+intros st y;exact(Y0l "icount" slot_row pos st y(f_equal(fun x=>snd(fst(fst(fst(fst(fst(fst(fst x)))))))) (proj1 root_strides))).
+intros st H;exact H.
+exact(f_equal(fun x=>fst(fst(fst(fst(fst(fst(fst(fst x)))))))) (proj1 root_strides)).
+exact(reached_child _ _ _ _ _ _ R2(seq_left_run _ _ _)).
+exact M.
+apply YN6;[discriminate|apply YBT].
+exact(YBT _(strlit "icount")pos).
- intros u Run;refine(pays_flat C grows u _ _(fun j=>growing_env j)_(YQ _ _ _ _ Run M)(YkOd u)).
vm_compute;reflexivity.
Qed.
Lemma heap_pass r t:paid C root start slot_row r ->paid C root start YkOX t ->paid C root start YXP(pass_cost r L t).
Proof.
intros Row Rest s R M.
destruct phrases as(_&_&_&_&_&_&_&_&E1&E2&_).
rewrite E1 in R|-*;unfold pass_cost;apply pays_dec;intros z Z Sh.
pose proof(reached_child _ _ _ _ _ _ R(dec_run _ _ _ _ _ _ Z Sh))as R1;cbn[zero eval]in Z;injection Z as<-.
rewrite E2 in R1|-*;apply pays_seq.
- refine(counted_pays C root start _(strlit "pass")(panLang.Const(n2w 2))YkOW(n2w 2)_ 2 _ _ _ _ _(heap_pass_row r Row)_ _ _ eq_refl _).
+exact(f_equal(fun x=>snd(fst(fst(fst(fst(fst(fst x))))))) (proj1 root_strides)).
+vm_compute;reflexivity.
+intros st v _ _;reflexivity.
+intros st _;reflexivity.
+exact(f_equal(fun x=>snd(fst(fst(fst(fst(fst(fst x))))))) (proj1 root_strides)).
+exact(reached_child _ _ _ _ _ _ R1(seq_left_run _ _ _)).
+exact M.
+apply YBT.
+vm_compute;discriminate.
- intros u Run;exact(Rest u(reached_child _ _ _ _ _ _ R1(seq_right_run _ _ _ _ Run))(YQ _ _ _ _ Run M)).
Qed.
Lemma heap_cap_paid r1 r3 r4 e:paid C root start YuO r1 ->Yb2 root start YGp r3 ->
Yb2 root start account_row r4 ->Yb2 root start YSU e ->
Yb2 root start YI7(heap_cap_cost r1 r3 r4 w e L C).
Proof.
intros Row1 Row3 Row4 End s x y k R M;revert x y k;change(YbL s YI7(heap_cap_cost r1 r3 r4 w e L C)).
pose proof(proj1 Counts s R M)as(tab&pos&Tab&Slot&Fit).
destruct phrases as(E1&E2&E3&E4&E5&E6&E7&E8&_).
destruct root_strides as(St&Keep).
rewrite E1 in R|-*;unfold heap_cap_cost;apply(YSP root start);[exact R|];intros v V R1.
pose proof(YOJ _ _ _ _ _ Tab Slot V)as ->.
apply(YSP root start);[exact R1|];intros z Z R2;cbn[zero eval]in Z;injection Z as<-.
set(s2:=set_var(strlit "i")_ _)in*.
assert(Cap:Ya s2(strlit "cap")pos)by(apply YN6;[discriminate|apply YBT]).
rewrite E2 in R2|-*.
apply Yzh.
{ refine(work_more _ _ _ _(pays_work C _ _ _(counted_pays C root start s2(strlit "i")(var "cap")YuO pos r1 L _ small _ _ _ Row1 _ M(YBT _ _ _)Cap Fit))_).
- exact(f_equal(fun x=>snd(fst(fst(fst(fst(fst x))))))St).
- intros st y;exact(Y0l "cap" YuO pos st y(f_equal(fun x=>snd(fst(fst(fst(fst x)))))St)).
- intros st H;exact H.
- exact(f_equal(fun x=>snd(fst(fst(fst(fst(fst x))))))St).
- exact(reached_child _ _ _ _ _ _ R2(seq_left_run _ _ _)).
- apply N.add_le_mono_l,N.mul_le_mono_l;exact(room_cap s2). }
intros s3 Run.
pose proof(reached_child _ _ _ _ _ _ R2(seq_right_run _ _ _ _ Run))as R3;pose proof(YQ _ _ _ _ Run M)as M3.
pose proof(YkON(strlit "cap")_ s2 s3 pos Keep Cap Run)as Cap3.
rewrite E3 in R3|-*;unfold tail_cost;rewrite E3 at 1.
apply YkOO;[| |exact M3].
{ intros body ls rt Enter a b c.
pose proof(reached_child _ _ _ _ _ _ R3(bound_run _ _ _ _ _ _ _ _ _ Enter))as Rb.
destruct Enter as(vs&_&Look&_).
assert(body=Yh guestFn_mpt_from_witness)as ->.
{ unfold lookup_code in Look;rewrite(proj1 M3)in Look.
assert(D:FLOOKUP Yi(strlit "mpt_from_witness")=Some([(strlit "db",One);(strlit "root_hash",One);(strlit "secured",One)],(Yh guestFn_mpt_from_witness,One)))by(vm_compute;reflexivity).
rewrite D in Look;destruct(andb _ _)in Look;[injection Look;congruence|discriminate Look]. }
exact(Wit _ a b c Rb M3). }
intros s4 z4 v4 Eq4 Step4 M4z.
pose proof(reached_child _ _ _ _ _ _ R3 Step4)as R4.
assert(M4:mapped s4)by(rewrite Eq4;exact M4z).
assert(Cap4:Ya s4(strlit "cap")pos)by(rewrite Eq4;apply YN6;[discriminate|exact Cap3]).
clear Eq4 Step4 M4z. rewrite E4 in R4|-*.
apply Yc2D;intros z Z Run4;cbn[zero eval]in Z;injection Z as<-.
pose proof(reached_child _ _ _ _ _ _ R4(seq_right_run _ _ _ _ Run4))as R5.
rewrite E5 in R5|-*.
apply(counted_seq root start _(strlit "i") (var "cap")YGp YkOT pos r3 _ L);
[exact(f_equal(fun x=>snd(fst(fst(fst x))))St)|exact small
|intros st y;exact(Y0l "cap" YGp pos st y(f_equal(fun x=>snd(fst(fst x)))St))
|intros st H;exact H|exact Row3|exact R5|exact M4|apply YBT|apply YN6;[discriminate|exact Cap4]|exact Fit|].
intros s6 _ R6 M6.
pose proof(proj2(proj2 Counts)s6 R6 M6)as(atab&apos&Atab&Aslot&Afit).
rewrite E6 in R6|-*;apply(YSP root start);[exact R6|];intros av AV R7.
pose proof(YOJ _ _ _ _ _ Atab Aslot AV)as ->.
rewrite E7 in R7|-*.
apply Yc2D;intros z Z Run7;cbn[zero eval]in Z;injection Z as<-.
pose proof(reached_child _ _ _ _ _ _ R7(seq_right_run _ _ _ _ Run7))as R8.
rewrite E8 in R8|-*.
apply(counted_seq root start _(strlit "i") (var "acap")account_row YSU apos r4 e L);
[exact(f_equal(fun x=>snd(fst x))St)|exact small
|intros st y;exact(Y0l "acap" account_row apos st y(f_equal snd St))
|intros st H;exact H|exact Row4|exact R8|exact M6|apply YBT|apply YN6;[discriminate|apply YBT]|exact Afit|].
intros s9 _ R9 M9 a b c;exact(End s9 a b c R9 M9).
Qed.

Local Opaque region_quote heap_quote YI7 YXP mark_at pass_cost heap_cap_cost.
Lemma heap_root_marks a b:
marked_regions(mark_at "pass" a)YuO=[(YXP,a)] /\ marked_regions(mark_at "cap" b)replay=[(YI7,b)].
Proof. exact(root_marks a b). Qed.
Lemma heap_root_paid n:heap_root_calc L C za callee w=Some n ->Yb2 root start replay n.
Proof.
intros Q;unfold heap_root_calc in Q.
pose proof(fun p m=>YQZ root start no_marks callee p m Env(unmarked _ p))as Plain.
assert(None1:forall p q m,List.In(q,m)(marked_regions no_marks p) ->False).
{ fix rec 1;intros p q m In;destruct p;cbn[marked_regions no_marks]in In;try exact In;try exact(rec _ _ _ In);
try(apply in_app_or in In as[In|In];exact(rec _ _ _ In)).
destruct o as[[dst[[tag[key h]]|]]|];try exact In;exact(rec _ _ _ In). }
apply bind_some in Q as(r&Q0&Q);apply bind_some in Q as(t&Qt&Q);apply bind_some in Q as(r1&Q1&Q).
apply bind_some in Q as(r3&Q3&Q);apply bind_some in Q as(r4&Q4&Q);apply bind_some in Q as(e&Qe&Q).
assert(Pass:paid C root start YXP(pass_cost r L t)).
{ refine(heap_pass r t _ _);[exact(quote_marks C root start callee Env no_marks(paying za)Paying _ _(fun q m In=>False_ind _(None1 _ _ _ In))Q0)|exact(quote_marks C root start callee Env no_marks(paying za)Paying _ _(fun q m In=>False_ind _(None1 _ _ _ In))Qt)]. }
assert(Row1:paid C root start YuO r1).
{ refine(quote_marks C root start callee Env _(paying za)Paying _ _ _ Q1);intros q m In.
rewrite(proj1(heap_root_marks(pass_cost r L t)0))in In;destruct In as[[= <- <-]|[]];exact Pass. }
pose proof(heap_cap_paid r1 r3 r4 e Row1(Plain _ _ Q3) (Plain _ _ Q4) (Plain _ _ Qe))as Cap.
refine(YQZ root start _ _ replay n Env _ Q);apply YUJ;intros q m In.
rewrite(proj2(heap_root_marks 0(heap_cap_cost r1 r3 r4 w e L C)))in In;destruct In as[[= <- <-]|[]].
intros s x y k R M;exact(Cap s x y k R M).
Qed.
End Composition.
End QdpX.

Module QdpY.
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
Import Qa1 QU QT QbS QtP Qc9 Qat QQ QN Qc2 QcV Qmk Qyo QxH QbW Qmg Qk2 QBO Qdl Qnn Qc7 QaE.
Import extra.
Import SourceSemantics.
Import QO9 QMG QNr QBr QOZ Qp1 QeX QpD Qgq QNY QfG QoW QpB QN9.
Import list.
Import Qei QtC Qe5 Qgq QsO QDg QkJ QzQ Qt3 Qqb Qob QOq Qyz QmV QQY Qi6 Qvl Qja QEM QRQ QdY QY QnM QtR Qof Qod Qn0 Qom QGz Qc9 QsD Qdo QaS Qcq QbN Qcs Qax Qft QfO QJ Qaa Qg1 Qat QbK Qav QaP Qiw Qa4 QbJ Qgh Qvx QAQ Qae Qaw Qh6 QvA QyJ QdoC QxB Qdog QdUL QdpX Qfp QMr QNn QL5 QWD QdoD QAp QeS.











Open Scope N_scope.
Local Opaque evaluate Yi.

















Local Opaque root_lookup.


Local Opaque root_lookup.
 


Section WithPost.
Context {F:Type}.
Variable C:N.
Lemma pays_post(PostV:panSem.v 64->Prop)key sh f args q(s:state 64 F)a b d:
(forall body ls rt,QJ.entry_call s f args body ls rt ->YbL(set_locals ls(dec_clock s))body a) ->takes s f args d ->
(forall body ls rt v z j,QJ.entry_call s f args body ls rt ->
evaluate(body,set_locals ls(dec_clock s))=(Some(panSem.Return v),z) ->
source_work YI body(set_locals ls(dec_clock s))=Some j ->PostV v) ->
(forall(u z:state 64 F)v,u=set_var key v(set_locals(locals s)z) ->child_run(DecCall key sh f args q)s q u ->mapped z ->PostV v ->pays C u q b) ->
mapped s ->pays C s(DecCall key sh f args q) (YI(DecCall key sh f args q)+(a+(b-C*d))).
Proof.
intros Cost Grow Post Cont M r t k E good W.
rewrite Ybb in W;cbn[work_layer]in W;unfold Yih in W.
rewrite evaluate_eqn in E;cbn[evaluate_body]in E.
destruct(extra.OPT_MMAP _ _)as[vs|]eqn:Args;[|injection W as<-;injection E as<- <-;cbn[left];lia].
destruct(lookup_code _ _ _)as[[body[ls rt]]|]eqn:L;[|injection W as<-;injection E as<- <-;cbn[left];lia].
destruct(clock s=?0)eqn:Z;[injection W as<-;injection E as<- <-;contradiction|]. rewrite ?fix_clock_evaluate in E.
apply N.eqb_neq in Z.
assert(En:QJ.entry_call s f args body ls rt)by(exists vs;auto).
destruct(evaluate(body,set_locals ls(dec_clock s)))as[o z]eqn:B.
assert(Good:o<>Some TimeOut)by(intros ->;injection E as<- _;contradiction).
destruct(YaN YI body(set_locals ls(dec_clock s)))as[j J];rewrite J in W.
pose proof(Cost _ _ _ En _ _ _ B Good J)as Paid.
assert(Mz:mapped z)by exact(YQ _ _ _ _ B M).
destruct o as[res|];[destruct res|];cbn beta iota in W;try solve[injection W as<-;injection E as<- <-;cbn[left];lia].
pose proof(Grow _ _ _ _ _ En B)as Up.
destruct(andb _ _)eqn:Sh;[|injection W as<-;injection E as<- <-;cbn[left];lia].
apply Bool.andb_true_iff in Sh as[S1 S2];apply bool_decide_spec in S1;apply bool_decide_spec in S2.
lazymatch type of W with context[source_work _ q ?entry] =>
destruct(YaN YI q entry)as[h H];rewrite H in W;
destruct(evaluate(q,entry))as[o2 y]eqn:Q;
pose proof(Cont entry z _ eq_refl ltac:(eapply continuation_run;eassumption)Mz(Post _ _ _ _ _ _ En B J)o2 y h Q)as P;change(room entry)with(room z)in P end.
injection E as<- <-;specialize(P good H).
match goal with|-context[left _ ?o ?u]=>assert(Lf:left C o u=left C o y)by(destruct o as[[]|];reflexivity);rewrite Lf end.
injection W as<-;nia.
Qed.

End WithPost.













Open Scope N_scope.
Local Opaque evaluate Yi.



















Local Opaque root_lookup.
Local Abbreviation replay:=(Yh guestFn_compute_state_root).



Definition mslot n(p:prog 64):option N:=match p with DecCall _ _ f _ _=>if decide(f=strlit "u256_to_be_min")then Some n else None|_=>None end.
Definition hot_slot:=fst(List.hd(panLang.Skip,0) (marked_regions(mslot 0)slot_row)).
Definition enc_slot:=YkOQ 1 hot_slot.
Definition make_slot:=YkOQ 1 enc_slot.
Definition copy_slot:=YkOQ 1 make_slot.
Definition min_args:=match hot_slot with DecCall _ _ _ a _=>a|_=>[]end.
Definition enc_target:=match enc_slot with DecCall _ _ _(a::_)_=>a|_=>panLang.Const(n2w 0)end.
Definition enc_source:=match enc_slot with DecCall _ _ _(_::a::_)_=>a|_=>panLang.Const(n2w 0)end.
Lemma slot_shapes:hot_slot=DecCall(strlit "n")One(strlit "u256_to_be_min")min_args enc_slot/\
enc_slot=DecCall(strlit "w")One(strlit "rlp_encode_bytes") [enc_target;enc_source;Var Local(strlit "n")]make_slot/\
make_slot=DecCall(strlit "enc")One(strlit "alloc") [panLang.Const(n2w 40)]copy_slot.
Proof. vm_compute;repeat split;reflexivity. Qed.
Lemma slot_marks n:marked_regions(mslot n)slot_row=[(hot_slot,n)].
Proof. vm_compute;reflexivity. Qed.
Local Opaque hot_slot enc_slot make_slot copy_slot min_args enc_target enc_source.
Definition make_fee C b:=YI make_slot+(84+(b-C*40)).
Definition enc_fee C b:=YI enc_slot+(1440+(make_fee C b-C*0)).
Definition slot_fee C b:=YI hot_slot+(10000+(enc_fee C b-C*0)).
Section Cost.
Context {F:Type}(root:prog 64)(start:state 64 F)(C:N)(callee:mlstring->option N).
Hypothesis Env:YiY root start callee.
Hypothesis Alloc:callee(strlit "alloc")=Some 84.
Hypothesis Min:callee(strlit "u256_to_be_min")=Some 10000.
Lemma slot_paid b:paid C root start copy_slot b ->paid C root start hot_slot(slot_fee C b).
Proof.
intros Copy s R M;destruct slot_shapes as(E1&E2&E3).
unfold slot_fee;rewrite E1 in R|-*.
refine(pays_post C(YGY 0 32) (strlit "n")One(strlit "u256_to_be_min")min_args enc_slot s 10000(enc_fee C b)0 _(grows_takes s(strlit "u256_to_be_min")min_args M eq_refl)_ _ M).
- intros body ls rt En;exact(call_cost root start callee Env _ _ _ _ _ _ _ _ R M Min(bound_run _ _ _ _ _ _ _ _ _ En)En).
- intros body ls rt v z j;exact(YlhI s _ body ls rt v z j M).
- intros u z v Eq Step Mz Post.
assert(Mu:mapped u)by(rewrite Eq;exact Mz).
pose proof(reached_child _ _ _ _ _ _ R Step)as R1.
destruct v;try contradiction;match goal with a:panSem.word_lab 64|-_=>destruct a as[n]end.
unfold enc_fee;rewrite E2 in R1|-*.
refine(pays_bind C(strlit "w")One(strlit "rlp_encode_bytes") [enc_target;enc_source;Var Local(strlit "n")]make_slot u 1440(make_fee C b)0 _(grows_takes u(strlit "rlp_encode_bytes") [enc_target;enc_source;Var Local(strlit "n")]Mu eq_refl)_ Mu).
+intros body ls rt En;exact(YlhJ u enc_target enc_source(strlit "n")_ _ _ n Mu ltac:(rewrite Eq;apply YBT) (proj2 Post)En).
+intros m y v Emy Step2 My.
assert(Mm:mapped m)by(rewrite Emy;exact My).
pose proof(reached_child _ _ _ _ _ _ R1 Step2)as R2.
unfold make_fee;rewrite E3 in R2|-*.
refine(pays_bind C(strlit "enc")One(strlit "alloc") [panLang.Const(n2w 40)]copy_slot m 84 b 40 _(args_take m(strlit "alloc") [panLang.Const(n2w 40)]Mm eq_refl)_ Mm).
*intros body ls rt En;exact(call_cost root start callee Env _ _ _ _ _ _ _ _ R2 Mm Alloc(bound_run _ _ _ _ _ _ _ _ _ En)En).
*intros last t val ->Step3 Mt;exact(Copy _(reached_child _ _ _ _ _ _ R2 Step3)Mt).
Qed.
End Cost.
End QdpY.

Module QdpZ.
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
Import Qa1 QU QT QbS QtP Qc9 Qat QQ QN Qc2 QcV Qmk Qyo QxH QbW Qmg Qk2 QBO Qdl Qnn Qc7 QaE.
Import extra.
Import SourceSemantics.
Import QO9 QMG QNr QBr QOZ Qp1 QeX QpD Qgq QNY QfG QoW QpB QN9.
Import list.
Import Qei QtC Qe5 Qgq QsO QDg QkJ QzQ Qt3 Qqb Qob QOq Qyz QmV QQY Qi6 Qvl Qja QEM QRQ QdY QY QnM QtR Qof Qod Qn0 Qom QGz Qc9 QsD QeS Qdo QaS Qcq QbN Qcs Qax Qft QfO QJ Qaa Qg1 Qat QbK Qav QaP Qiw Qa4 QbJ Qgh Qvx QAQ Qae Qaw Qh6 QvA QyJ Qdog QdpX Qfp QMr QNn QL5 QWD QdpY.











Open Scope N_scope.
Local Opaque evaluate Yi.



















Local Opaque root_lookup.
Local Abbreviation replay:=(Yh guestFn_compute_state_root).

Lemma mpt_code:Y0I "mpt_from_witness" mpt_in.
Proof. unfold Y0I;rewrite witness_decl;reflexivity. Qed.
Definition at_mpt n(p:prog 64):option N:=match p with DecCall _ _ f _ _=>if decide(f=strlit "mpt_from_witness")then Some n else None|_=>None end.
Definition funding_site:=fst(List.hd(panLang.Skip,0) (marked_regions(at_mpt 0)YuO)).
Definition funding_tail:=YkOQ 1 funding_site.
Definition funding_args:=match funding_site with DecCall _ _ _ a _=>a|_=>[]end.
Lemma funding_shape:funding_site=DecCall(strlit "mpt")One(strlit "mpt_from_witness")funding_args funding_tail.
Proof. vm_compute;reflexivity. Qed.
Lemma funding_marks n:marked_regions(at_mpt n)YuO=[(funding_site,n)] /\ marked_regions(mark_at "pass" n)funding_tail=[(YXP,n)].
Proof. vm_compute;split;reflexivity. Qed.
Local Opaque funding_tail funding_args funding_site.
Definition fee b:=YI funding_site+(from_base+b).
Section Composition.
Context {F:Type}.
Variable root:prog 64.
Variable start:state 64 F.
Variables L C w:N.
Variable callee:mlstring ->option N.
Hypothesis small:L<2^63.
Hypothesis Counts:Y53 root start L.
Hypothesis Env:YiY root start callee.
Hypothesis Wit:Yb2 root start(Yh guestFn_mpt_from_witness)w.
Hypothesis Fund:forall s,reached root start mpt_in s ->mapped s ->pays C s mpt_in from_base.
Lemma funded_site b:paid C root start funding_tail b ->paid C root start funding_site(fee b).
Proof.
intros Tail s R M;unfold fee;rewrite funding_shape in R|-*.
refine(pays_body_bind C _ _ _ _ _ s from_base b _ _ M).
- intros body ls rt En.
pose proof(bound_run(strlit "mpt")One _ _ funding_tail _ _ _ _ En)as Run.
pose proof(YKt _ _ _ _ _ _ _ M En mpt_code)as ->.
exact(Fund _(reached_child _ _ _ _ _ _ R Run)M).
- intros u z v ->Step Mz;exact(Tail _(reached_child _ _ _ _ _ _ R Step)Mz).
Qed.
End Composition.












Open Scope N_scope.
Local Opaque evaluate Yi.



















Local Opaque root_lookup.




Definition low_root_calc L c za callee w:=
bind(heap_quote c callee no_marks(paying za)copy_slot) (fun d=>bind(heap_quote c callee(mslot(slot_fee c d)) (paying za)slot_row) (fun r=>bind(heap_quote c callee no_marks(paying za)YkOX) (fun t=>
bind(heap_quote c callee(mark_at "pass" (pass_cost r L t)) (paying za)funding_tail) (fun b=>
bind(heap_quote c callee(at_mpt(fee b)) (paying za)YuO) (fun r1=>
bind(region_quote no_marks no_loops callee YGp) (fun r3=>bind(region_quote no_marks no_loops callee account_row) (fun r4=>bind(region_quote no_marks no_loops callee YSU) (fun e=>
region_quote(mark_at "cap" (heap_cap_cost r1 r3 r4 w e L c))no_loops callee replay)))))))).
Section Composition.
Context {F:Type}.
Variable root:prog 64.
Variable start:state 64 F.
Variables L C w za:N.
Variable callee:mlstring ->option N.
Hypothesis small:L<2^63.
Hypothesis Counts:Y53 root start L.
Hypothesis Env:YiY root start callee.
Hypothesis Alloc:callee(strlit "alloc")=Some 84.
Hypothesis Min:callee(strlit "u256_to_be_min")=Some 10000.
Hypothesis Wit:Yb2 root start(Yh guestFn_mpt_from_witness)w.
Hypothesis Rootp:paid C root start(Yh guestFn_mpt_root)za.
Let Paying:=root_body_pays root start C za Rootp.
Hypothesis Fund:forall s,reached root start mpt_in s ->mapped s ->pays C s mpt_in from_base.
Lemma funded_root_paid n:low_root_calc L C za callee w=Some n ->Yb2 root start replay n.
Proof.
intros Q;unfold low_root_calc in Q.
pose proof(fun p m=>YQZ root start no_marks callee p m Env(unmarked _ p))as Plain.
assert(None1:forall p q m,List.In(q,m)(marked_regions no_marks p) ->False).
{ fix rec 1;intros p q m In;destruct p;cbn[marked_regions no_marks]in In;try exact In;try exact(rec _ _ _ In);
try(apply in_app_or in In as[In|In];exact(rec _ _ _ In)).
destruct o as[[dst[[tag[key h]]|]]|];try exact In;exact(rec _ _ _ In). }
apply bind_some in Q as(d&Qd&Q);apply bind_some in Q as(r&Q0&Q);apply bind_some in Q as(t&Qt&Q);apply bind_some in Q as(b&Qb&Q);apply bind_some in Q as(r1&Q1&Q).
apply bind_some in Q as(r3&Q3&Q);apply bind_some in Q as(r4&Q4&Q);apply bind_some in Q as(e&Qe&Q).
assert(Copy:paid C root start copy_slot d)by exact(quote_marks C root start callee Env no_marks(paying za)Paying _ _(fun q m In=>False_ind _(None1 _ _ _ In))Qd).
assert(Slot:paid C root start slot_row r).
{ refine(quote_marks C root start callee Env _(paying za)Paying _ _ _ Q0);intros q m In.
rewrite slot_marks in In;destruct In as[[= <- <-]|[]];exact(slot_paid root start C callee Env Alloc Min d Copy). }
assert(Pass:paid C root start YXP(pass_cost r L t)).
{ refine(heap_pass root start L C small Counts r t _ _);[exact Slot|exact(quote_marks C root start callee Env no_marks(paying za)Paying _ _(fun q m In=>False_ind _(None1 _ _ _ In))Qt)]. }
assert(Tail:paid C root start funding_tail b).
{ refine(quote_marks C root start callee Env _(paying za)Paying _ _ _ Qb);intros q m In.
rewrite(proj2(funding_marks(pass_cost r L t)))in In;destruct In as[[= <- <-]|[]];exact Pass. }
assert(Row1:paid C root start YuO r1).
{ refine(quote_marks C root start callee Env _(paying za)Paying _ _ _ Q1);intros q m In.
rewrite(proj1(funding_marks(fee b)))in In;destruct In as[[= <- <-]|[]];exact(funded_site root start C Fund b Tail). }
pose proof(heap_cap_paid root start L C w small Counts Wit r1 r3 r4 e Row1(Plain _ _ Q3) (Plain _ _ Q4) (Plain _ _ Qe))as Cap.
refine(YQZ root start _ _ replay n Env _ Q);apply YUJ;intros q m In.
rewrite(proj2(heap_root_marks 0(heap_cap_cost r1 r3 r4 w e L C)))in In;destruct In as[[= <- <-]|[]].
intros s x y k R M;exact(Cap s x y k R M).
Qed.
End Composition.
End QdpZ.

Module Qdpa.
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
Import Qa1 QU QT QbS QtP Qc9 Qat QQ QN Qc2 QcV Qmk Qyo QxH QbW Qmg Qk2 QBO Qdl Qnn Qc7 QaE.
Import extra.
Import SourceSemantics.
Import QO9 QMG QNr QBr QOZ Qp1 QeX QpD Qgq QNY QfG QoW QpB QN9.
Import list.
Import Qei QtC Qe5 Qgq QsO QDg QkJ QzQ Qt3 Qqb Qob QOq Qyz QmV QQY Qi6 Qvl Qja QEM QRQ QdY QY QnM QtR Qof Qod Qn0 Qom QGz Qc9 QsD QeS Qdo QaS Qft QJ Qaa Qg1 Qat QbK Qav QaP Qiw Qa4 QbJ Qgh Qvx QAQ Qae Qaw Qh6 QvA QyJ Qah Qgk Qqe Qcq Qcv Qcs QbN Qax QfO.
Import Classical.
Import Qfp Qvx Qae QbJ QXP QWD.
Import List.
Import Qfp QYl Qdog.
Open Scope N_scope.
Lemma shifted {F} C(s:state 64 F)p b:Yfx C s p b ->pays C s p b.
Proof.
intros P r t k E Nt W;destruct(P r t k E Nt W)as(Le&Heap).
assert(Up:Qgk.room s+depth<=room s)by(unfold Qgk.room,room,lift;lia).
unfold owed in Le.
assert(Any:k<=b+C*room s)by nia.
assert(Low:resumes r=true ->room t=Qgk.room t+depth).
{ intro Ok;destruct(Heap Ok)as(low&H);destruct(YkgM low t H)as(hp& (hq&Hq&Lo&Hi) &R).
pose proof(YDg t hq Hq Hi)as Eq;unfold Qgk.room,room,lift in*;destruct(N.ltb_spec(w2n Yz)(Ysq(globals t)));lia. }
destruct r as[[]|];cbn[left];try lia;cbn[resumes]in*;rewrite(Low eq_refl);nia.
Qed.
End Qdpa.

Module Qdpb.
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
Import QN QT QU QaD Qaw QQ QaP QaO Qae QaG QZ Qad QvH QJ Qaf Qaa QG QaS QcC Qdj QdM QY Qec QaH QgP Qej Qv6 Qbo QbQ QaQ QLq QaB Qak Qd2 QfV Qub QcF QkH QaW Qcs Qqh QaM Qor QqD Qao QbN Qla Qlm Qax Qbl QjX QmN QcT Qaj Qau QiY Qcv QfQ QfM Qcq Qb0 Qam Qn1 Qab QaK Qcz QfO Qav QaV Qcn Qde Qfl QdLo QaF5 QgT QbW Qbi QaE Qat Qac Qhq Qai QbH Qi0 Qag.
Open Scope N_scope.
Local Definition sourceBase:N:=2701131776.
Local Opaque evaluate Yi guestAst.
Import QsD Qdog Qae QeS.
Definition cap_mark(p:prog 64):=match p with Dec f _ _(Dec i _ _ _)=>bool_decide(f=strlit "cap") &&bool_decide(i=strlit "i")|_=>false end.
Theorem cap_arenas {F}(start u:state 64 F)lower:mapped start ->base_addr start=n2w sourceBase ->
YD QG.entry_call start lower ->YC QG.entry_call start lower ->lower<=clock u ->
reached QG.entry_call start YI7 u ->Y8 u.
Proof.
intros M B U P Time Site.
refine(YkR cap_mark start u YI7 lower _ _ eq_refl eq_refl _ _ _ M B U P eq_refl Site Time).
- vm_compute;reflexivity.
- vm_compute;reflexivity.
- vm_compute;reflexivity.
- destruct tag;reflexivity.
- intros tag tail;destruct tag;reflexivity.
Qed.


Lemma cap_space {F}(s:state 64 F):Y8 s ->Qdog.room s<=251658241+depth.
Proof.
intros(hp&fp&sp& (Ph&_) &Low&High&_).
change(2701131776<=w2n hp)in Low;change(w2n hp<=2952790016)in High.
unfold Qdog.room,lift,Ysq;rewrite Ph;cbn[ValWord];change(w2n Yz)with 2952790016.
rewrite(proj2(N.leb_le _ _)High). destruct(2952790016<? 2952790016-w2n hp)eqn:Q;[apply N.ltb_lt in Q|];lia.
Qed.
End Qdpb.

Module Qdpc.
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
Import Qa1 QU QT QbS QtP Qc9 Qat QQ QN Qc2 QcV Qmk Qyo QxH QbW Qmg Qk2 QBO Qdl Qnn Qc7 QaE.
Import extra.
Import SourceSemantics.
Import QO9 QMG QNr QBr QOZ Qp1 QeX QpD Qgq QNY QfG QoW QpB QN9.
Import list.
Import Qei QtC Qe5 Qgq QsO QDg QkJ QzQ Qt3 Qqb Qob QOq Qyz QmV QQY Qi6 Qvl Qja QEM QRQ QdY QY QnM QtR Qof Qod Qn0 Qom QGz Qc9 QsD QeS Qdo QaS Qcq QbN Qcs Qax Qft QfO QJ Qaa Qg1 Qat QbK Qav QaP Qiw Qa4 QbJ Qgh Qvx QAQ Qae Qaw Qh6 QvA QyJ Qdog Qa6S.












Open Scope N_scope.
Local Opaque evaluate Yi.



















Import QdpX.
Local Opaque root_lookup.
Local Abbreviation replay:=(Yh guestFn_compute_state_root).
Definition heap_cap_cost r1 r3 r4 w e L c:=YVQ(count_word "sw") (YVQ zero
(1+((scan_cost(below(strlit "i") (var "cap"))YuO r1 L+c*(251658241+depth))+tail_cost r3 r4 w e L))).
Section Composition.
Context {F:Type}.
Variable root:prog 64.
Variable start:state 64 F.
Variables L C w za:N.
Variable callee:mlstring ->option N.
Hypothesis small:L<2^63.
Hypothesis Counts:Y53 root start L.
Hypothesis Env:YiY root start callee.
Hypothesis Wit:Yb2 root start(Yh guestFn_mpt_from_witness)w.
Hypothesis Rootp:paid C root start(Yh guestFn_mpt_root)za.
Hypothesis Space:forall s,reached root start YI7 s ->room s<=251658241+depth.
Lemma heap_cap_paid r1 r3 r4 e:paid C root start YuO r1 ->Yb2 root start YGp r3 ->
Yb2 root start account_row r4 ->Yb2 root start YSU e ->
Yb2 root start YI7(heap_cap_cost r1 r3 r4 w e L C).
Proof.
intros Row1 Row3 Row4 End s x y k R M;revert x y k;change(YbL s YI7(heap_cap_cost r1 r3 r4 w e L C)).
pose proof(Space _ R)as Initial.
pose proof(proj1 Counts s R M)as(tab&pos&Tab&Slot&Fit).
destruct phrases as(E1&E2&E3&E4&E5&E6&E7&E8&_).
destruct root_strides as(St&Keep).
rewrite E1 in R|-*;unfold heap_cap_cost;apply(YSP root start);[exact R|];intros v V R1.
pose proof(YOJ _ _ _ _ _ Tab Slot V)as ->.
apply(YSP root start);[exact R1|];intros z Z R2;cbn[zero eval]in Z;injection Z as<-.
set(s2:=set_var(strlit "i")_ _)in*.
assert(Cap:Ya s2(strlit "cap")pos)by(apply YN6;[discriminate|apply YBT]).
rewrite E2 in R2|-*.
apply Yzh.
{ refine(work_more _ _ _ _(pays_work C _ _ _(counted_pays C root start s2(strlit "i")(var "cap")YuO pos r1 L _ small _ _ _ Row1 _ M(YBT _ _ _)Cap Fit))_).
- exact(f_equal(fun x=>snd(fst(fst(fst(fst(fst x))))))St).
- intros st y;exact(Y0l "cap" YuO pos st y(f_equal(fun x=>snd(fst(fst(fst(fst x)))))St)).
- intros st H;exact H.
- exact(f_equal(fun x=>snd(fst(fst(fst(fst(fst x))))))St).
- exact(reached_child _ _ _ _ _ _ R2(seq_left_run _ _ _)).
- apply N.add_le_mono_l,N.mul_le_mono_l;exact Initial. }
intros s3 Run.
pose proof(reached_child _ _ _ _ _ _ R2(seq_right_run _ _ _ _ Run))as R3;pose proof(YQ _ _ _ _ Run M)as M3.
pose proof(YkON(strlit "cap")_ s2 s3 pos Keep Cap Run)as Cap3.
rewrite E3 in R3|-*;unfold tail_cost;rewrite E3 at 1.
apply YkOO;[| |exact M3].
{ intros body ls rt Enter a b c.
pose proof(reached_child _ _ _ _ _ _ R3(bound_run _ _ _ _ _ _ _ _ _ Enter))as Rb.
destruct Enter as(vs&_&Look&_).
assert(body=Yh guestFn_mpt_from_witness)as ->.
{ unfold lookup_code in Look;rewrite(proj1 M3)in Look.
assert(D:FLOOKUP Yi(strlit "mpt_from_witness")=Some([(strlit "db",One);(strlit "root_hash",One);(strlit "secured",One)],(Yh guestFn_mpt_from_witness,One)))by(vm_compute;reflexivity).
rewrite D in Look;destruct(andb _ _)in Look;[injection Look;congruence|discriminate Look]. }
exact(Wit _ a b c Rb M3). }
intros s4 z4 v4 Eq4 Step4 M4z.
pose proof(reached_child _ _ _ _ _ _ R3 Step4)as R4.
assert(M4:mapped s4)by(rewrite Eq4;exact M4z).
assert(Cap4:Ya s4(strlit "cap")pos)by(rewrite Eq4;apply YN6;[discriminate|exact Cap3]).
clear Eq4 Step4 M4z. rewrite E4 in R4|-*.
apply Yc2D;intros z Z Run4;cbn[zero eval]in Z;injection Z as<-.
pose proof(reached_child _ _ _ _ _ _ R4(seq_right_run _ _ _ _ Run4))as R5.
rewrite E5 in R5|-*.
apply(counted_seq root start _(strlit "i") (var "cap")YGp YkOT pos r3 _ L);
[exact(f_equal(fun x=>snd(fst(fst(fst x))))St)|exact small
|intros st y;exact(Y0l "cap" YGp pos st y(f_equal(fun x=>snd(fst(fst x)))St))
|intros st H;exact H|exact Row3|exact R5|exact M4|apply YBT|apply YN6;[discriminate|exact Cap4]|exact Fit|].
intros s6 _ R6 M6.
pose proof(proj2(proj2 Counts)s6 R6 M6)as(atab&apos&Atab&Aslot&Afit).
rewrite E6 in R6|-*;apply(YSP root start);[exact R6|];intros av AV R7.
pose proof(YOJ _ _ _ _ _ Atab Aslot AV)as ->.
rewrite E7 in R7|-*.
apply Yc2D;intros z Z Run7;cbn[zero eval]in Z;injection Z as<-.
pose proof(reached_child _ _ _ _ _ _ R7(seq_right_run _ _ _ _ Run7))as R8.
rewrite E8 in R8|-*.
apply(counted_seq root start _(strlit "i") (var "acap")account_row YSU apos r4 e L);
[exact(f_equal(fun x=>snd(fst x))St)|exact small
|intros st y;exact(Y0l "acap" account_row apos st y(f_equal snd St))
|intros st H;exact H|exact Row4|exact R8|exact M6|apply YBT|apply YN6;[discriminate|apply YBT]|exact Afit|].
intros s9 _ R9 M9 a b c;exact(End s9 a b c R9 M9).
Qed.
End Composition.
End Qdpc.

Module Qdpd.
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
Import Qa1 QU QT QbS QtP Qc9 Qat QQ QN Qc2 QcV Qmk Qyo QxH QbW Qmg Qk2 QBO Qdl Qnn Qc7 QaE.
Import extra.
Import SourceSemantics.
Import QO9 QMG QNr QBr QOZ Qp1 QeX QpD Qgq QNY QfG QoW QpB QN9.
Import list.
Import Qei QtC Qe5 Qgq QsO QDg QkJ QzQ Qt3 Qqb Qob QOq Qyz QmV QQY Qi6 Qvl Qja QEM QRQ QdY QY QnM QtR Qof Qod Qn0 Qom QGz Qc9 QsD QeS Qdo QaS Qcq QbN Qcs Qax Qft QfO QJ Qaa Qg1 Qat QbK Qav QaP Qiw Qa4 QbJ Qgh Qvx QAQ Qae Qaw Qh6 QvA QyJ Qdog QdpX Qfp QMr QNn QL5 QWD QdpY.











Open Scope N_scope.
Local Opaque evaluate Yi.



















Local Opaque root_lookup.
Local Abbreviation replay:=(Yh guestFn_compute_state_root).
Import QdpZ Qdpc.
Definition low_root_calc L c za callee w:=
bind(heap_quote c callee no_marks(paying za)copy_slot) (fun d=>bind(heap_quote c callee(mslot(slot_fee c d)) (paying za)slot_row) (fun r=>bind(heap_quote c callee no_marks(paying za)YkOX) (fun t=>
bind(heap_quote c callee(mark_at "pass" (pass_cost r L t)) (paying za)funding_tail) (fun b=>
bind(heap_quote c callee(at_mpt(fee b)) (paying za)YuO) (fun r1=>
bind(region_quote no_marks no_loops callee YGp) (fun r3=>bind(region_quote no_marks no_loops callee account_row) (fun r4=>bind(region_quote no_marks no_loops callee YSU) (fun e=>
region_quote(mark_at "cap" (heap_cap_cost r1 r3 r4 w e L c))no_loops callee replay)))))))).
Section Composition.
Context {F:Type}.
Variable root:prog 64.
Variable start:state 64 F.
Variables L C w za:N.
Variable callee:mlstring ->option N.
Hypothesis small:L<2^63.
Hypothesis Counts:Y53 root start L.
Hypothesis Env:YiY root start callee.
Hypothesis Alloc:callee(strlit "alloc")=Some 84.
Hypothesis Min:callee(strlit "u256_to_be_min")=Some 10000.
Hypothesis Wit:Yb2 root start(Yh guestFn_mpt_from_witness)w.
Hypothesis Rootp:paid C root start(Yh guestFn_mpt_root)za.
Let Paying:=root_body_pays root start C za Rootp.
Hypothesis Fund:forall s,reached root start mpt_in s ->mapped s ->pays C s mpt_in from_base.
Hypothesis Space:forall s,reached root start YI7 s ->room s<=251658241+depth.
Lemma funded_root_paid n:low_root_calc L C za callee w=Some n ->Yb2 root start replay n.
Proof.
intros Q;unfold low_root_calc in Q.
pose proof(fun p m=>YQZ root start no_marks callee p m Env(unmarked _ p))as Plain.
assert(None1:forall p q m,List.In(q,m)(marked_regions no_marks p) ->False).
{ fix rec 1;intros p q m In;destruct p;cbn[marked_regions no_marks]in In;try exact In;try exact(rec _ _ _ In);
try(apply in_app_or in In as[In|In];exact(rec _ _ _ In)).
destruct o as[[dst[[tag[key h]]|]]|];try exact In;exact(rec _ _ _ In). }
apply bind_some in Q as(d&Qd&Q);apply bind_some in Q as(r&Q0&Q);apply bind_some in Q as(t&Qt&Q);apply bind_some in Q as(b&Qb&Q);apply bind_some in Q as(r1&Q1&Q).
apply bind_some in Q as(r3&Q3&Q);apply bind_some in Q as(r4&Q4&Q);apply bind_some in Q as(e&Qe&Q).
assert(Copy:paid C root start copy_slot d)by exact(quote_marks C root start callee Env no_marks(paying za)Paying _ _(fun q m In=>False_ind _(None1 _ _ _ In))Qd).
assert(Slot:paid C root start slot_row r).
{ refine(quote_marks C root start callee Env _(paying za)Paying _ _ _ Q0);intros q m In.
rewrite slot_marks in In;destruct In as[[= <- <-]|[]];exact(slot_paid root start C callee Env Alloc Min d Copy). }
assert(Pass:paid C root start YXP(pass_cost r L t)).
{ refine(heap_pass root start L C small Counts r t _ _);[exact Slot|exact(quote_marks C root start callee Env no_marks(paying za)Paying _ _(fun q m In=>False_ind _(None1 _ _ _ In))Qt)]. }
assert(Tail:paid C root start funding_tail b).
{ refine(quote_marks C root start callee Env _(paying za)Paying _ _ _ Qb);intros q m In.
rewrite(proj2(funding_marks(pass_cost r L t)))in In;destruct In as[[= <- <-]|[]];exact Pass. }
assert(Row1:paid C root start YuO r1).
{ refine(quote_marks C root start callee Env _(paying za)Paying _ _ _ Q1);intros q m In.
rewrite(proj1(funding_marks(fee b)))in In;destruct In as[[= <- <-]|[]];exact(funded_site root start C Fund b Tail). }
pose proof(heap_cap_paid root start L C w small Counts Wit Space r1 r3 r4 e Row1(Plain _ _ Q3) (Plain _ _ Q4) (Plain _ _ Qe))as Cap.
refine(YQZ root start _ _ replay n Env _ Q);apply YUJ;intros q m In.
rewrite(proj2(heap_root_marks 0(heap_cap_cost r1 r3 r4 w e L C)))in In;destruct In as[[= <- <-]|[]].
intros s x y k R M;exact(Cap s x y k R M).
Qed.
End Composition.
End Qdpd.

Module Qdpe.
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
Import QG QjJ QjC Qis QyL QG1 QaE Qat Qqo QN QT QQ QJ Qaj Qei Qzl QsL Qob QIA QHq QGq Qb0 Qw8 Qmx QFi QHr Quc QhA QjQ QGA QsB QG0 Qod QmV Qbi Qbe QaL Qw9 QGl QG5 QHc QaX QnU QtR Qwc Qsj Qgq QcT QHw QcV QBB Qvv QHe Qcy Qof QGm Qba Qom Qi6 QGy Qam QjN Qn0 Qqf Qja Qav Qqs Qij QeM QeO Qlh Qo8 Qoq Qfm QJm QiJ QsD QLi Qa4 QsH QjS QeA Qc9 Qc7 Qaa.

Import QLp QEA QMl QB5 QyV QJ Qaa QL5 QMr QJ0 QNj QMR Qfm QkJ QFB QMZ QdY2 Qfp QYl QdpV QdpW Qdog QdpX QdpZ Qdpa.


















Open Scope N_scope.
Local Opaque evaluate Yi guestAst panSem.evaluate evaluate_decls.


Local Abbreviation replay:=(Yh guestFn_compute_state_root).




Import Qau Qde Qcn Qfm Qdpb Qdpd.
Definition YlkS:N:=Eval vm_compute in match low_root_calc table_limit rate root_paid(over cached)YUh with Some n=>n|None=>0 end.
Lemma YlkT:low_root_calc table_limit rate root_paid(over cached)YUh=Some YlkS/\dead_cost replay<=YlkS.
Proof. vm_compute;split;[reflexivity|discriminate]. Qed.
Eval vm_compute in YlkS.
Lemma rate_covers:witness_rate<=rate.
Proof. vm_compute;discriminate. Qed.
Local Opaque low_root_calc rate root_paid over YUh YlkS cached.
Theorem state_root_low:phase_ok StateRoot YlkS.
Proof.
refine(YbZ _ _ _(YaA _ _(YaA _ _ Yhr Yc3) (YaA _ _ Ykp5(YaA _ _ cached_prices_ok(YaA _ _ YkeO(YaA _ _(funded_mpt _ rate_covers)root_heap_paid)))))).
intros input ctxt s0 k((D&Facts) &Counts&Env&Bw&Fund&Rootp)en r t j At M E Good Work.
destruct(N.eq_dec(clock en)0)as[Z|Live].
- rewrite Ybb in Work;exact(N.le_trans _ _ _(Ykp3 _ _ en j Z Work)(proj2 YlkT)).
- refine(funded_root_paid replay en table_limit rate YUh root_paid(over cached)_(Counts en At _)_ _ _ _ _ _ _ _(proj1 YlkT)en r t j(reached_root _ _)M E Good Work).
+reflexivity.
+lia.
+intros f ps p sh n D0 Q s1 r1 t1 i As;exact(Env f ps p sh n D0 Q s1 r1 t1 i(Yn _ _ _ _ _ _ At As)).
+vm_compute;reflexivity.
+vm_compute;reflexivity.
+intros s1 r1 t1 i As;exact(Bw s1 r1 t1 i(Yn _ _ _ _ _ _ At As)).
+intros s1 As;exact(Rootp s1(Yn _ _ _ _ _ _ At As)).
+intros s1 As M1;exact(shifted _ _ _ _(Fund s1(Yn _ _ _ _ _ _ At As)M1)).
+intros s1 As;apply cap_space.
unfold start_setup in D;unfold Yf2 in Facts;cbv zeta in Facts;destruct Facts as(M0&Sites&_).
pose proof(Yae _ _ _ D)as B.
destruct(YgW(set_clock k s0)M0 B(YgY _(proj1 M0)Sites))as(Un&P).
exact(cap_arenas _ s1 0 M0 B Un P(N.le_0_l _) (Yn _ _ _ _ _ _ At As)).
Qed.
End Qdpe.

Module Qdpf.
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
Import Qc9 Qa4 Qg1 QU QaE Qc7 Qat Qc2 QT QN QQ Qit Qp1 QhI QmH QxA Qzh QAp QnU QbS QbW QdLH.
Open Scope N_scope.
Local Opaque evaluate Yi source_work Yvq.
Local Abbreviation spec_ok F:=(@QhI.spec_ok F).

 
 
Definition rows_cap:N:=3888119741.
Definition few(n:word 64):Prop:=w2n n<=rows_cap \/half<=w2n n.
Lemma signed_true(c n:word 64):w2n c<half ->(if word_cmp asm.Less c n then n2w 1 else n2w 0:word 64)<>n2w 0 ->w2n c<w2n n/\w2n n<half.
Proof.
intros C G;apply Yvp in G;destruct(N.lt_ge_cases(w2n n)half)as[L|H];[|rewrite YkSA in G by assumption;discriminate G].
rewrite YkS9 in G by assumption;apply N.ltb_lt in G;split;assumption.
Qed.
Lemma signed_false(c n:word 64):w2n c<half ->(if word_cmp asm.Less c n then n2w 1 else n2w 0:word 64)=n2w 0 ->w2n n<=w2n c \/half<=w2n n.
Proof.
intros C G;apply YAu in G;destruct(N.lt_ge_cases(w2n n)half)as[L|H];[left|right;exact H].
rewrite YkS9 in G by assumption;apply N.ltb_ge in G;exact G.
Qed.
Lemma prefix_step(d k e:word 64):inside d(w2n k*w2n e) ->15<w2n e ->inside(d+k*e)%w(w2n e) ->inside d((w2n k+1)*w2n e).
Proof.
intros P Pos In;destruct P as[Z|[Lo Hi]].
- assert(Zk:w2n k=0)by nia;assert(Ek:(k*e)%w=n2w 0)by(unfold word_mul;rewrite Zk;reflexivity).
rewrite Ek,(proj1 WORD_ADD_0)in In;rewrite Zk;replace((0+1)*w2n e)with(w2n e)by lia;exact In.
- destruct(N.eq_dec(w2n k)0)as[Zk|Nk].
{ assert(Ek:(k*e)%w=n2w 0)by(unfold word_mul;rewrite Zk;reflexivity).
rewrite Ek,(proj1 WORD_ADD_0)in In;rewrite Zk;replace((0+1)*w2n e)with(w2n e)by lia;exact In. }
assert(Ek:w2n(k*e)%w=w2n k*w2n e)by(unfold word_mul;rewrite w2n_n2w;apply N.mod_small;change(dimword 64)with wrap;unfold YcP,wrap in*;lia).
assert(Ed:w2n(d+k*e)%w=w2n d+w2n k*w2n e)by(rewrite sum_value;rewrite Ek;[reflexivity|unfold YcP,wrap in*;lia]).
right;unfold inside in In;rewrite Ed in In;split;[exact Lo|lia].
Qed.
Definition far_price:N:=190*Yi7+10000.
Lemma prefix_price(d k e:word 64):inside d(w2n k*w2n e) ->15<w2n e ->Ys6(YiE(w2n e))*w2n k<=164*Yi7/\YiE(w2n e)<=300+20*Yi7.
Proof.
intros P Pos;apply Y7k in P;unfold Ys6,step_price,YiE,YUz,Yi7 in*.
split;[|lia];assert(16*w2n k<=w2n k*w2n e)by nia.
assert(20*N.min(w2n e)31104957928*w2n k<=20*(w2n k*w2n e))by nia.
nia.
Qed.
 
Definition far_state(base:env) (m:N) (dst e Lf lo mid right:word 64) (h:N) (l:env) (_:world) (a:N):Prop:=exists i j k:word 64,
l=(strlit "k",ValWord k)::(strlit "j",ValWord j)::(strlit "i",ValWord i)::(strlit "right",ValWord right)::(strlit "mid",ValWord mid)::(strlit "left",ValWord Lf)::base/\
(w2n lo<=w2n i<=w2n mid/\w2n mid<=w2n j<=w2n right) /\(w2n k+w2n mid=w2n i+w2n j/\inside dst(w2n k*w2n e)) /\a<=h+Ys6 m*w2n Lf+step_price m*(w2n k-w2n Lf).
Lemma placed_one m h l a b k:a<=h+Ys6 m*l+step_price m*(k-l) ->l<=k ->b<=a+m+YUz+90 ->b<=h+Ys6 m*l+step_price m*(k+1-l).
Proof. intros A L B;replace(k+1-l)with(k-l+1)by lia;rewrite N.mul_add_distr_l,N.mul_1_r;unfold step_price in*;lia. Qed.
Lemma turn_cost m h l a k:a<=h+Ys6 m*l+step_price m*(k-l) ->l<=k ->a<=h+Ys6 m*k.
Proof.
intros A L;assert(step_price m*(k-l)<=Ys6 m*(k-l))by(apply N.mul_le_mono_r;unfold Ys6;lia).
assert(Ys6 m*k=Ys6 m*l+Ys6 m*(k-l))by(rewrite<-N.mul_add_distr_l;f_equal;lia);lia.
Qed.
Lemma turn_done m h l a b k:a<=h+Ys6 m*l+step_price m*(k-l) ->l<k ->b<=a+10 ->h<=200 ->b<=20+Ys6 m*k.
Proof.
intros A L B Hh;assert(Ys6 m*(k-l)=step_price m*(k-l)+200*(k-l))by(unfold Ys6;lia).
assert(Ys6 m*k=Ys6 m*l+Ys6 m*(k-l))by(rewrite<-N.mul_add_distr_l;f_equal;lia);lia.
Qed.
Ltac far_cost:=match goal with P:inside ?d(w2n ?k*w2n ?e),Pos:15<w2n ?e|- _=>
let U:=fresh in let V:=fresh in destruct(prefix_price d k e P Pos)as[U V];
try match goal with Pd:_<=_+Ys6 _*w2n ?l+step_price _*(w2n k-w2n ?l) |- _=>let Q:=fresh in assert(Q:=turn_cost _ _ _ _ _ Pd ltac:(lia));clear Pd end;unfold after in*;unfold far_price,Yi7,YUz in*;lia end.
Ltac far_placed:=match goal with|- far_state _ _ ?d ?e _ _ _ _ _((_,panSem.Val(Word(?k+_)%w))::(_,panSem.Val(Word ?j'))::(_,panSem.Val(Word ?i'))::_)_ _=>
match goal with P:inside d(w2n k*w2n e),Pos:15<w2n e,In:copied _ _,Ek:w2n k+_=_+_|- _=>
let Q:=fresh in let U:=fresh in assert(Q:=prefix_step d k e P Pos In);assert(U:=add_one k ltac:(unfold half,wrap in*;lia));
try match i' with(?c+_)%w=>up1 c end;try match j' with(?c+_)%w=>up1 c end;
exists i',j',(k+n2w 1)%w;split;[reflexivity|split;[split;lia|split;[rewrite U;split;[lia|exact Q]|rewrite U;eapply placed_one;[eassumption|lia|unfold after,YUz in*;lia]]]]end end.
Ltac far_round:=walk;first[solve[far_cost]|far_placed].
Ltac far_loop base m dst e L lo mid right h:=
apply(Yfk(far_state base m dst e L lo mid right h));
[first[eexists _,_,_;split;[reflexivity|split;[split;split;first[assumption|lia]|split;[split;[first[assumption|lia]|assumption]|first[unfold after in*;lia|rewrite N.sub_diag,N.mul_0_r;unfold after in*;lia]]]]]
|repeat match goal with H:_<=_+Ys6 m*_+step_price m*_|- _=>clear H end;
let i:=fresh "i" in let j:=fresh "j" in let k:=fresh "k" in let Co:=fresh "Paid" in
intros ? ? ? (i&j&k& -> & ((? & ?) & (? & ?)) & (? & ?) &Co);unfold YAn;reduce;split;[far_cost|split]].
Theorem far_goes(n W:word 64) (src:panSem.v 64) (dst e:word 64) (kind:panSem.v 64)w:w2n n<half ->0<w2n W<=half ->15<w2n e ->
goes YkSF 40 YkSC(YAn n W src(ValWord dst) (ValWord e)kind)w 0(fun k=>k<=far_price) (fun _ _ k=>k<=far_price) (fun l _ k=>k<=far_price/\inside dst(w2n n*w2n e) /\l=YAn n(W*n2w 2)%w(ValWord dst)src(ValWord e)kind) (fun _ _ k=>k<=far_price).
Proof.
intros Small Wide Pos.
unfold YAn,YkSF;cbv beta iota delta[YkSC guestFn_sort_elems Yh panLang.body].
open_step;split;[unfold far_price;numbers;lia|].
apply(Yfk(fun l _ a=>exists L:word 64,l=(strlit "left",ValWord L)::YAn n W src(ValWord dst) (ValWord e)kind/\w2n L<=w2n n/\inside dst(w2n L*w2n e) /\a<=20+Ys6(YiE(w2n e))*w2n L)).
- exists(n2w 0);split;[reflexivity|change(w2n(n2w 0:word 64))with 0;split;[lia|split;[left;reflexivity|numbers;lia]]].
- intros l w1 a(L& -> &Ln&InL&Co);unfold YAn;reduce.
split;[far_cost|split;intro G].
+less_test.
walk.
all:try solve[far_cost].
all:assert(S1:=sum_value L W ltac:(unfold half,wrap in*;lia));assert(S2:=sum_value n W ltac:(unfold half,wrap in*;lia)).
all:try assert(S3:=sum_value(L+W)%w W ltac:(clamps;unfold half,wrap in*;lia)).
all:clamps.
all:match goal with|- goes _ _ _ ?l _ _ _ _ _ _=>lazymatch l with(_::_::_::(_,panSem.Val(Word ?right))::(_,panSem.Val(Word ?mid))::_)=>
assert(O1:w2n L<w2n mid)by lia;assert(O2:w2n mid<=w2n right)by lia;assert(O3:w2n right<=w2n n)by lia;
clear S1 S2;try clear S3;far_loop(YAn n W src(ValWord dst) (ValWord e)kind) (YiE(w2n e))dst e L L mid right(20+60)end end.
all:idtac "A".
all:try(intro G2;apply YkSD in G2;destruct G2 as[G2 G3];rewrite YkS9 in G2,G3 by(unfold half in*;lia);apply N.ltb_lt in G2,G3).
all:lazymatch goal with|- _ ->_=>intros _| |- _=>far_round end.
all:idtac "B".
all:match goal with|- goes _ _ _ ?l _ _ _ _ _ _=>lazymatch l with(_::_::_::(_,panSem.Val(Word ?right))::(_,panSem.Val(Word ?mid))::_)=>
far_loop(YAn n W src(ValWord dst) (ValWord e)kind) (YiE(w2n e))dst e L L mid right(20+60+20)end end.
all:lazymatch goal with|- _<>_ ->_=>intro;less_test;far_round| |- _=>let G4:=fresh in intro G4;apply signed_false in G4;[destruct G4 as[G4|G4];[|exfalso;unfold half in*;lia]|unfold half in*;lia]end.
all:idtac "C".
all:match goal with|- goes _ _ _ ?l _ _ _ _ _ _=>lazymatch l with(_::_::_::(_,panSem.Val(Word ?right))::(_,panSem.Val(Word ?mid))::_)=>
far_loop(YAn n W src(ValWord dst) (ValWord e)kind) (YiE(w2n e))dst e L mid mid right(20+60+20+20)end end.
all:lazymatch goal with|- _<>_ ->_=>intro;less_test;far_round| |- _=>let G4:=fresh in intro G4;apply signed_false in G4;[destruct G4 as[G4|G4];[|exfalso;unfold half in*;lia]|unfold half in*;lia]end.
all:idtac "D".
all:walk.
all:first[solve[far_cost]|match goal with|- exists L0:word 64,(_,panSem.Val(Word ?r))::_=_/\_=>exists r;split;[reflexivity|split;[assumption|]]end;
match goal with Ek:w2n ?k+_=_+_,P:inside ?d(w2n ?k*_) |- inside ?d(w2n ?r*_) /\_=>assert(Er:w2n k=w2n r)by lia;rewrite<-Er;split;[exact P|eapply turn_done;[eassumption|lia|unfold after;lia|lia]]end].
+assert(Size:inside dst(w2n n*w2n e)).
{ assert(D:w2n n<=w2n L)by(apply signed_false in G;[lia|lia]).
replace(w2n n)with(w2n L)by lia;exact InL. }
walk;first[exact Size|far_cost|reflexivity].
Qed.
End Qdpf.

Module Qdpg.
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
Import Qa4 Qg1 QaE Qat Qc2 QT QN Qit Qp1 QhI QmH QaFJ QaFI QpD QtP QMG QaFK QaFN QaFL Qa6E QxA Qzh QAp QnU QbS QbW QGm QdLH QGy QJ Qvl QU QaP QaFO QaFP Qa6F QaF7 Qi0 Qc7 Qc9 QQ QdLI Qdpf QxB QdO0.
Open Scope N_scope.
Local Opaque evaluate Yi source_work Yvq.
Local Abbreviation spec_ok F:=(@QhI.spec_ok F).
Import Qae Qdny.
Definition short_price(r:N):N:=6000000000000.
Section Far.
Context {F:Type}.
Theorem widths_far(s:state 64 F)n x(src dst e:word 64)kind:mapped s ->env_is s(YAn n(YTZ x) (ValWord src) (ValWord dst) (ValWord e)kind) ->w2n n<half ->x=0 ->w2n(Yab dst(n*e)%w)<=w2n Yz ->15<w2n e ->
Qc9.YbL s(Qa6F.Yz1 Qa6F.Ys8) (short_price far_price).
Proof.
intros M En Small Ex Alloc Pos r t k E Nt K;subst x.
destruct(N.le_gt_cases(w2n n*w2n e)251658240)as[Fits|Large].
{ pose proof(YkSL(F:=F)s n 0(ValWord src) (ValWord dst) (ValWord e)kind M En Small ltac:(discriminate)r t k E Nt K)as B.
change(YkSE(ValWord e))with(YiE(w2n e))in B.
refine(N.le_trans _ _ _ B _).
unfold YLc,QaF7.row_cost,YTt,Ys6,step_price,YUz,YiE,short_price.
change(YI(Qa6F.Yz1 Qa6F.Ys8))with 4.
pose proof(N.le_min_l(w2n e)Yi7);nia. }
set(R:=far_price).
set(inv:=fun(st:state 64 F) (d:N)=>st=s/\d=1).
eapply N.le_trans with(m:=QaF7.row_cost Qa6F.Ys8 R 1);[|vm_compute;discriminate].
eapply(Ynt YI(fst Qa6F.Ys8) (snd Qa6F.Ys8)inv R);
[|split;reflexivity|exact E|exact Nt|exact K].
intros st d bit res u(-> & ->)G Nz Fuel Run Good.
destruct(YaN YI(snd Qa6F.Ys8) (dec_clock s))as(h&Hh).
assert(Map':mapped(dec_clock s))by exact M.
assert(W0:=YLY F(dec_clock s)).
pose proof(far_goes n(YTZ 0) (ValWord src)dst e kind {|wm:=memory(dec_clock s);wg:=FLOOKUP(globals(dec_clock s))|} Small(Ybs6 0 ltac:(lia))Pos)as Step;cbv zeta in Step.
pose proof(goes_sound _ _ table_ok _ _ _ _ _ _ _ _ _ Map' En W0 Step res u h Run Good Hh)as Out;rewrite N.add_0_l in Out.
split.
- intros h' Hh';rewrite Hh in Hh';injection Hh' as<-;destruct res as[[]|];cbn[outcome]in Out;try exact Out;try contradiction.
+destruct Out as(l' &w' &_&_&Q);exact Q.
+destruct Out as(w' &_&Q);exact Q.
+destruct Out as(l' &w' &_&_&Q&_);exact Q.
- destruct res as[[]|];cbn[outcome]in Out;try contradiction;try lia.
destruct Out as(l' &w' &E' &_&_&Size& ->).
pose proof(Ylh8 _ _ _ Alloc Size);lia.
Qed.
End Far.
Lemma far_loop_price n(p src dst e:word 64)kind tmp aux mark w:w2n n<half ->15<w2n e ->w2n(Yab dst(n*e)%w)<=w2n Yz ->
loop_price(fst Qa6F.Ys8) (snd Qa6F.Ys8)
[(strlit "width",ValWord(n2w 1));(strlit "dst",ValWord dst);(strlit "src",ValWord src);(strlit "aux",aux);(strlit "mark",mark);(strlit "p",ValWord p);(strlit "n",ValWord n);(strlit "esz",ValWord e);(strlit "kind",kind);(strlit "tmp",tmp)]w
(short_price far_price).
Proof.
intros Small Pos Alloc G s M En _.
assert(En':env_is s(YAn n(YTZ 0) (ValWord src) (ValWord dst) (ValWord e)kind)).
{ refine(fun x v u A U=>En x v u _ U);revert A;unfold YAn;cbn[assoc].
destruct(YeO x(strlit "width"))as[->|];[exact(fun H=>H)|].
destruct(YeO x(strlit "n"))as[->|];[exact(fun H=>H)|].
destruct(YeO x(strlit "src"))as[->|];[exact(fun H=>H)|].
destruct(YeO x(strlit "dst"))as[->|];[exact(fun H=>H)|].
destruct(YeO x(strlit "esz"))as[->|];[exact(fun H=>H)|].
destruct(YeO x(strlit "kind"))as[->|];[exact(fun H=>H)|discriminate]. }
exact(widths_far(F:=G)s n 0 src dst e kind M En' Small eq_refl Alloc Pos).
Qed.

Definition far_sort:N:=short_price far_price+YiE Yi7+1000.
Definition sort_need(vs:list(panSem.v 64)):Prop:=match vs with[_;_;panSem.Val(Word e);_;_]=>15<w2n e|_=>True end.
Definition sort_table_full:specs:=[(strlit "heap_mark",Ygo 100);(strlit "alloc",priced(fun _=>100)Ylh6);(strlit "heap_release",Ygo 100);(strlit "bal_sort_gt",Ygo YUz);
(strlit "memcpy",priced(fun vs=>match vs with[_;_;panSem.Val(Word n)]=>YiE(w2n n)|_=>0 end)copied)].
Lemma sort_table_full_ok F:@specs_ok F sort_table_full.
Proof.
unfold sort_table_full;tables;[exact(YkS0 F)|exact(Ylh7 F)|exact(YkS1 F)| |exact(Y9Q F)].
refine(Yy1 F(strlit "bal_sort_gt")_ _ _ _ _(YkSB(F:=F)));vm_compute;reflexivity.
Qed.
Definition loop_env(width dst src aux mark:panSem.v 64) (p n e:word 64) (kind tmp:panSem.v 64):env:=
[(strlit "width",width);(strlit "dst",dst);(strlit "src",src);(strlit "aux",aux);(strlit "mark",mark);(strlit "p",ValWord p);(strlit "n",ValWord n);(strlit "esz",ValWord e);(strlit "kind",kind);(strlit "tmp",tmp)].
Ltac free_loop:=match goal with|- goes _ _ _(_::_::_::?base)_ _ _ _ _ _=>apply(Yfk(fun l _ _=>exists i j k,l=(strlit "k",ValWord k)::(strlit "j",ValWord j)::(strlit "i",ValWord i)::base));
[eexists _,_,_;reflexivity|let i:=fresh "i" in let j:=fresh "j" in let k:=fresh "k" in intros ? ? ? (i&j&k& ->);reduce;split;[exact I|split;intro]]end.
Theorem sort_spec F:spec_ok F(strlit "sort_elems") (fun vs w kx kr=>sort_need vs/\priced(fun _=>far_sort) (fun _ _=>True)vs w kx kr).
Proof.
eapply(body_ok F sort_table_full 40 _ _ _(Yh guestFn_sort_elems));[exact(sort_table_full_ok F)|found|reflexivity|].
intros vs w kx kr Sh[Pos[Hx Hr]].
destruct vs as[|[[p]|?|? ?] [|[[n]|?|? ?] [|[[e]|?|? ?] [|kind[|tmp[|? ?]]]]]];try discriminate Sh;cbn[sort_need]in Pos.
assert(Fs:exists C,C=short_price far_price)by(eexists;reflexivity);destruct Fs as(C&EC).
assert(Hc:forall c,YiE c<=YiE Yi7)by(intro c;unfold YiE;lia).
unfold far_sort in Hx,Hr;rewrite<-EC in Hx,Hr.
unfold sort_table_full,guestFn_sort_elems.
walk;try solve[apply Hx;unfold after;lia|apply Hr;[unfold after;lia|exact I]].
destruct(N.lt_ge_cases(w2n n)half)as[Small|Large].
- apply(YkPO C(fun l _=>exists(x:word 64)y z,l=loop_env(ValWord x)y z(panSem.Val(Word w1)) (panSem.Val(Word w0))p n e kind tmp)).
+rewrite EC;apply far_loop_price;cbn[Ylh6]in*;assumption.
+intros h Hk;apply Hx;unfold after in*;lia.
+eexists _,_,_;reflexivity.
+intros l w2 b(x&y&z& ->).
unfold loop_env;reduce;split;[exact I|split;intro G].
*walk.
match goal with|- goes _ _ _(_::?base)_ _ _ _ _ _=>apply(Yfk(fun l _ _=>exists L,l=(strlit "left",ValWord L)::base));[eexists;reflexivity|intros ? ? ? (L& ->);reduce;split;[exact I|split;intro]]end.
-- walk.
all:free_loop.
all:walk;try solve[eexists _,_,_;reflexivity].
all:idtac "m1".
all:free_loop.
all:walk;try solve[eexists _,_,_;reflexivity].
all:idtac "m2".
all:free_loop.
all:walk;try solve[eexists _,_,_;reflexivity].
all:idtac "m3".
all:eexists;reflexivity.
-- walk;eexists _,_,_;reflexivity.
*walk;repeat match goal with H:_<=YiE ?c|- _=>lazymatch c with Yi7=>fail|_=>pose proof(Hc c);revert H end end;intros.
all:first[apply Hx|apply Hr;[|exact I]];unfold after in*;lia.
- apply(Yfk(fun l _ a=>l=loop_env(ValWord(n2w 1)) (ValWord w1) (ValWord p) (ValWord w1) (ValWord w0)p n e kind tmp/\a<=800)).
+split;[reflexivity|unfold after;lia].
+intros l w2 a(-> &Co);unfold loop_env;reduce;split;[apply Hx;unfold after;lia|split;intro G].
*exfalso;apply Yvp in G;rewrite YkSA in G by(assumption||(change(w2n(n2w 1:word 64))with 1;unfold half;lia));discriminate G.
*walk;repeat match goal with H:_<=YiE ?c|- _=>lazymatch c with Yi7=>fail|_=>pose proof(Hc c);revert H end end;intros.
all:first[apply Hx|apply Hr;[|exact I]];unfold after in*;lia.
Qed.
Definition skeys_price:N:=YXv+far_sort+100.
Theorem sorted_keys_spec F:spec_ok F(strlit "sorted_keys32") (priced(fun _=>skeys_price) (fun _=>key_rows)).
Proof.
eapply(body_ok F[(strlit "htab_keys",_);(strlit "sort_elems",_)]20 _ _ _(Yh guestFn_sorted_keys32));[tables;[exact(Ykrj F)|exact(sort_spec F)]|found|reflexivity|].
intros vs w kx kr Sh[Hx Hr].
destruct vs as[|[[t]|?|? ?] [|tmp[|? ?]]];try discriminate Sh;clear Sh.
unfold guestFn_sorted_keys32;walk;try solve[apply Hx;unfold skeys_price,after;lia].
- exact(eq_refl:(15?=32)=Lt).
- apply Hr;[unfold skeys_price,after;lia|assumption].
Qed.
End Qdpg.

Module Qdph.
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
Import Qa4 Qg1 QaE Qat Qc2 QT QN Qit Qp1 QhI QmH QaFJ QaFI QpD QtP QMG QaFK QaFN QaFL Qa6E QxA Qzh QAp QnU QbS QbW QGm QdLH QGy QJ Qvl QU QaP QaFO QaFP Qa6F QaF7 Qi0 Qc7 Qc9 QQ QdLI Qdpf QxB QdO0.
Open Scope N_scope.
Import Qae Qdny Qdpg QdLI.
Local Opaque evaluate Yi source_work Yvq.
Local Abbreviation spec_ok F:=(@QhI.spec_ok F).
 
Definition sort_by(vs:list(panSem.v 64)):N:=match vs with
| [_;panSem.Val(Word n);panSem.Val(Word e);_;_]=>(if w2n n<?half then N.min(short_price far_price)(YLc(YTt(YiE(w2n e))(w2n n)))else 0)+(if w2n n<?half then YiE(w2n n*w2n e)else 0)+1000
|_=>0 end.
Lemma near_loop_price n(p src dst e:word 64)kind tmp aux mark w:w2n n<half ->15<w2n e ->w2n(Yab dst(n*e)%w)<=w2n Yz ->
loop_price(fst Qa6F.Ys8) (snd Qa6F.Ys8)
[(strlit "width",ValWord(n2w 1));(strlit "dst",ValWord dst);(strlit "src",ValWord src);(strlit "aux",aux);(strlit "mark",mark);(strlit "p",ValWord p);(strlit "n",ValWord n);(strlit "esz",ValWord e);(strlit "kind",kind);(strlit "tmp",tmp)]w
(N.min(short_price far_price)(YLc(YTt(YiE(w2n e))(w2n n)))).
Proof.
intros Small Pos Alloc G s M En _.
assert(En':env_is s(YAn n(YTZ 0) (ValWord src) (ValWord dst) (ValWord e)kind)).
{ refine(fun x v u A U=>En x v u _ U);revert A;unfold YAn;cbn[assoc].
destruct(YeO x(strlit "width"))as[->|];[exact(fun H=>H)|].
destruct(YeO x(strlit "n"))as[->|];[exact(fun H=>H)|].
destruct(YeO x(strlit "src"))as[->|];[exact(fun H=>H)|].
destruct(YeO x(strlit "dst"))as[->|];[exact(fun H=>H)|].
destruct(YeO x(strlit "esz"))as[->|];[exact(fun H=>H)|].
destruct(YeO x(strlit "kind"))as[->|];[exact(fun H=>H)|discriminate]. }
intros r t k E Nt K.
pose proof(widths_far(F:=G)s n 0 src dst e kind M En' Small eq_refl Alloc Pos r t k E Nt K)as A.
pose proof(YkSL(F:=G)s n 0(ValWord src) (ValWord dst) (ValWord e)kind M En' Small ltac:(discriminate)r t k E Nt K)as B.
change(YkSE(ValWord e))with(YiE(w2n e))in B;exact(N.min_glb _ _ _ A B).
Qed.
Ltac free_loop:=match goal with|- goes _ _ _(_::_::_::?base)_ _ _ _ _ _=>apply(Yfk(fun l _ _=>exists i j k,l=(strlit "k",ValWord k)::(strlit "j",ValWord j)::(strlit "i",ValWord i)::base));
[eexists _,_,_;reflexivity|let i:=fresh "i" in let j:=fresh "j" in let k:=fresh "k" in intros ? ? ? (i&j&k& ->);reduce;split;[exact I|split;intro]]end.
Theorem sort_sized_spec F:spec_ok F(strlit "sort_elems") (fun vs w kx kr=>sort_need vs/\priced sort_by(fun _ _=>True)vs w kx kr).
Proof.
eapply(body_ok F sort_table_full 40 _ _ _(Yh guestFn_sort_elems));[exact(sort_table_full_ok F)|found|reflexivity|].
intros vs w kx kr Sh[Pos[Hx Hr]].
destruct vs as[|[[p]|?|? ?] [|[[n]|?|? ?] [|[[e]|?|? ?] [|kind[|tmp[|? ?]]]]]];try discriminate Sh;cbn[sort_need]in Pos.
cbn[sort_by]in Hx,Hr.
assert(Hc:YiE(w2n(n*e)%w)<=YiE(w2n n*w2n e)).
{ assert(w2n(n*e)%w<=w2n n*w2n e)by(rewrite<-(n2w_w2n n),<-(n2w_w2n e),word_mul_n2w,!w2n_n2w,!(N.mod_small _ _(w2n_lt _));apply N.Div0.mod_le);unfold YiE;lia. }
set(L0:=if w2n n<?half then _ else 0)in Hx,Hr;set(Cp:=YiE(w2n n*w2n e))in*.
assert(EC:w2n n<half ->L0=N.min(short_price far_price)(YLc(YTt(YiE(w2n e))(w2n n))))by(intro Sm;unfold L0;rewrite(proj2(N.ltb_lt _ _)Sm);reflexivity).
set(C1:=if w2n n<?half then Cp else 0)in Hx,Hr.
assert(CS:w2n n<half ->C1=Cp)by(intro S;unfold C1;rewrite(proj2(N.ltb_lt _ _)S);reflexivity).
clearbody L0 Cp C1.
unfold sort_table_full,guestFn_sort_elems.
walk;try solve[apply Hx;unfold after;lia|apply Hr;[unfold after;lia|exact I]].
destruct(N.lt_ge_cases(w2n n)half)as[Small|Large].
- specialize(CS Small);subst C1;apply(YkPO L0(fun l _=>exists(x:word 64)y z,l=loop_env(ValWord x)y z(panSem.Val(Word w1)) (panSem.Val(Word w0))p n e kind tmp)).
+rewrite(EC Small);apply near_loop_price;cbn[Ylh6]in*;assumption.
+intros h Hk;apply Hx;unfold after in*;lia.
+eexists _,_,_;reflexivity.
+intros l w2 b(x&y&z& ->).
unfold loop_env;reduce;split;[exact I|split;intro G].
*walk.
match goal with|- goes _ _ _(_::?base)_ _ _ _ _ _=>apply(Yfk(fun l _ _=>exists L,l=(strlit "left",ValWord L)::base));[eexists;reflexivity|intros ? ? ? (L& ->);reduce;split;[exact I|split;intro]]end.
-- walk.
all:free_loop.
all:walk;try solve[eexists _,_,_;reflexivity].
all:idtac "m1".
all:free_loop.
all:walk;try solve[eexists _,_,_;reflexivity].
all:idtac "m2".
all:free_loop.
all:walk;try solve[eexists _,_,_;reflexivity].
all:idtac "m3".
all:eexists;reflexivity.
-- walk;eexists _,_,_;reflexivity.
*walk;repeat match goal with H:_<=YiE(w2n(n*e)%w) |- _=>apply(fun G=>N.le_trans _ _ _ G Hc)in H end.
all:first[apply Hx|apply Hr;[|exact I]];unfold after in*;lia.
- apply(Yfk(fun l _ a=>l=loop_env(ValWord(n2w 1)) (ValWord w1) (ValWord p) (ValWord w1) (ValWord w0)p n e kind tmp/\a<=800)).
+split;[reflexivity|unfold after;lia].
+intros l w2 a(-> &Co);unfold loop_env;reduce;split;[apply Hx;unfold after;lia|split;intro G].
*exfalso;apply Yvp in G;rewrite YkSA in G by(assumption||(change(w2n(n2w 1:word 64))with 1;unfold half;lia));discriminate G.
*walk.
all:try solve[first[apply Hx|apply Hr;[|exact I]];unfold after in*;lia].
all:assert(Same:bool_decide(p=p)=true)by(apply bool_decide_spec;reflexivity).
all:match goal with H:context[word_cmp NotEqual ?px ?px] |- _=>cbn[word_cmp]in H;rewrite Same in H;exact(False_rect _(H eq_refl))end.
Qed.
Lemma sort_by_far vs:sort_by vs<=far_sort.
Proof.
destruct vs as[|p[|[[n]|?|? ?] [|[[e]|?|? ?] [|kd[|tm[|? ?]]]]]];try(unfold sort_by;apply N.le_0_l);cbn[sort_by].
unfold far_sort;assert(YiE(w2n n*w2n e)<=YiE Yi7)by(unfold YiE;lia).
destruct(_<?_);lia.
Qed.
 
Lemma sort_by_forty p n kd tm:sort_by[p;ValWord n;ValWord(n2w 40);kd;tm]<=60000+300000*w2n n/\(half<=w2n n ->sort_by[p;ValWord n;ValWord(n2w 40);kd;tm]<=1000).
Proof.
unfold panSem.ValWord;cbn[sort_by];change(w2n(n2w 40:word 64))with 40.
assert(C40:YiE 40=1100)by(vm_compute;reflexivity).
assert(Cn:YiE(w2n n*40)<=300+800*w2n n)by(unfold YiE;lia).
split;[|intro Big;rewrite(proj2(N.ltb_ge _ _)Big);assert(YiE(w2n n*40)<=YiE Yi7)by(unfold YiE;lia);lia].
destruct(_<?_);[|lia];rewrite C40.
assert(W:YLc(YTt 1100(w2n n))<=50000+240000*w2n n).
{ unfold YLc,QaF7.row_cost,YTt,Ys6,step_price,YUz.
assert(S:YI(Qa6F.Yz1 Qa6F.Ys8)<=20)by(vm_compute;discriminate).
generalize dependent(YI(Qa6F.Yz1 Qa6F.Ys8));intros c S;lia. }
lia.
Qed.
End Qdph.

Module Qdpi.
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
Import Qc9 Qa4 Qg1 QU QaE Qc7 Qat Qc2 QT QN QQ Qit Qp1 QhI QmH QxA Qzh QAp QnU QbS QbW QdLH QkJ Qdpf QdO0 QxB Qdpg QdO2 Qaa QJ Qdph QdXc.
Open Scope N_scope.
Local Opaque evaluate Yi source_work Yvq.
Local Abbreviation spec_ok F:=(@QhI.spec_ok F).
 
Definition item_rate:N:=20000.
Definition slot_rate:N:=1000000000.
Definition list_rate:N:=slot_rate+100.
Definition account_rate:N:=slot_rate+200.
Definition account_base:N:=2200000000000000.
Definition account_cap:N:=account_base+account_rate*(YcP+10000).
Definition account_out(d:word 64) (v:panSem.v 64) (k:N):Prop:=match v with panSem.Val(Word c)=>w2n d<YcP/\1<=w2n c/\w2n d+w2n c<=YcP+50/\k<=310000000000000+account_rate*w2n c|_=>False end.
Definition far_sort_cost:N:=6622099159860.
Lemma far_sort_literal:far_sort=far_sort_cost.
Proof. vm_compute;reflexivity. Qed.
Lemma sort_by_far_cost vs:sort_by vs<=far_sort_cost.
Proof. rewrite<-far_sort_literal;apply sort_by_far. Qed.
Lemma copy_affine n:YiE n<=300+20*n.
Proof. unfold YiE;lia. Qed.
Lemma string_affine n:YsC n<=800+20*n.
Proof. unfold YsC;lia. Qed.
Lemma string_cap n:YsC n<=800+20*31104957928.
Proof. unfold YsC,Yi7;lia. Qed.
Import QdXh.
Definition read_limit:N:=3495251.
 
Definition member_spec:spec:=fun _ w kx kr=>(forall k,k<=get_price ->kx k) /\forall v w' k,k<=YlF8 ->kr v w' k.
Definition quick_members {F}(root:prog 64)(start:state 64 F):Prop:=forall s t v k,reached root start(Yh guestFn_htab_has)s ->
evaluate(Yh guestFn_htab_has,s)=(Some(panSem.Return v),t) ->source_work YI(Yh guestFn_htab_has)s=Some k ->k<=YlF8.
Lemma member_spec_ok F root(start:state 64 F):quick_members root start ->QdXg.spec_ok root start(strlit "htab_has")member_spec.
Proof.
intros Quick ps body sh Eq s w vs kx kr At M W L Sh(X&Y)r t k E Nt K.
assert(D:option_map(fun d=>fst(snd d))(FLOOKUP Yi(strlit "htab_has"))=Some(Yh guestFn_htab_has))by(vm_compute;reflexivity).
pose proof D as D2;rewrite Eq in D2;cbn in D2;injection D2 as ->.
pose proof(Ykrl F ps _ sh Eq s w vs(fun k0=>k0<=get_price)(fun _ _ k0=>k0<=get_price)M W L Sh ltac:(split;[intros k0 H;exact H|intros v0 w0 k0 H _;exact H])r t k E Nt K)as G.
destruct r as[[]|];try exact(X k G).
destruct G as(w1&Wt&Le);exists w1;split;[exact Wt|apply Y;exact(Quick s t _ k At E K)].
Qed.
Definition local_rows:=YlFX read_limit.

Definition read_fee:N:=1255862677210.
Lemma get_low F:@QhI.spec_ok F(strlit "htab_get") (Ygo read_fee).
Proof.
assert(D:exists ps sh,FLOOKUP Yi(strlit "htab_get")=Some(ps,(Yh guestFn_htab_get,sh)))by(do 2 eexists;vm_compute;reflexivity).
destruct D as(ps&sh&D);eapply Yy1;[exact D|].
exact(@QdMa.YLt F _ _ _ _ _ D QXb.Ykhr).
Qed.
Definition YlkU:spec:=fun _ w kx kr=>(forall k,k<=read_fee ->kx k) /\forall v w' k,k<=1000000000 ->kr v w' k.
Definition YlkV {F}(root:prog 64)(start:state 64 F):Prop:=forall s t v k,reached root start(Yh guestFn_htab_get)s ->
evaluate(Yh guestFn_htab_get,s)=(Some(panSem.Return v),t) ->source_work YI(Yh guestFn_htab_get)s=Some k ->k<=1000000000.
Lemma YlkW F root(start:state 64 F):YlkV root start ->QdXg.spec_ok root start(strlit "htab_get")YlkU.
Proof.
intros Quick ps body sh Eq s w vs kx kr At M W L Sh(X&Y)r t k E Nt K.
assert(D:option_map(fun d=>fst(snd d))(FLOOKUP Yi(strlit "htab_get"))=Some(Yh guestFn_htab_get))by(vm_compute;reflexivity).
pose proof D as D2;rewrite Eq in D2;cbn in D2;injection D2 as ->.
pose proof(get_low F ps _ sh Eq s w vs(fun k0=>k0<=read_fee)(fun _ _ k0=>k0<=read_fee)M W L Sh ltac:(split;[intros k0 H;exact H|intros v0 w0 k0 H _;exact H])r t k E Nt K)as G.
destruct r as[[]|];try exact(X k G).
destruct G as(w1&Wt&Le);exists w1;split;[exact Wt|apply Y;exact(Quick s t _ k At E K)].
Qed.
Definition encode_table:specs:=[
(strlit "rlp_encode_bytes",priced(fun vs=>match vs with[_;_;panSem.Val(Word n)]=>YsC(w2n n)|_=>0 end)YOQ);
(strlit "rlp_encode_word",priced(fun _=>380) (fun vs v=>written 1 9(YFY vs)v));
(strlit "rlp_put_u256",priced(fun _=>YkS7) (fun vs v=>written 1 41(YFY vs)v));
(strlit "rlp_list_header_len",priced(fun _=>128) (fun _=>YGY 1 9));
(strlit "rlp_encode_list_header",priced(fun _=>390) (fun vs v=>written 1 9(YFY vs)v));
(strlit "memcpy",priced(fun vs=>match vs with[_;_;panSem.Val(Word n)]=>YiE(w2n n)|_=>0 end)copied);
(strlit "heap_mark",Ygo 100);(strlit "heap_release",Ygo 100);
(strlit "sorted_keys32",priced(fun _=>skeys_price) (fun _=>key_rows));
(strlit "htab_keys",priced(fun _=>YXv) (fun _=>local_rows));
(strlit "htab_get",YlkU);(strlit "htab_has",member_spec);
(strlit "u256_from_be",priced YY6(fun _ _=>True));
(strlit "sort_elems",fun vs w kx kr=>sort_need vs/\priced sort_by(fun _ _=>True)vs w kx kr)].
Lemma encode_table_ok F root(start:state 64 F):
YlFV root start(Yh guestFn_htab_keys)local_rows ->quick_members root start ->YlkV root start ->
QdXg.specs_ok root start encode_table.
Proof.
intros R Quick Gets;unfold encode_table;repeat refine(QdXg.specs_cons root start _ _ _ _ _).
all:try exact(QdXg.specs_nil root start).
all:try exact(YlFY root start _ R).
all:try exact(member_spec_ok F root start Quick).
all:try exact(YlkW F root start Gets).
all:refine(QdXg.lift_spec root start _ _ _).
exact(YkRx F). exact(YkRs F). exact(YkS8 F). exact(YkRn F). exact(YkRt F). exact(Y9Q F).
exact(YkS0 F). exact(YkS1 F). exact(sorted_keys_spec F). exact(YkS2 F). exact(sort_sized_spec F).
Qed.
 
Definition near(x:word 64):Prop:=w2n x<=YcP+100.
Lemma small_add(x:word 64)k:w2n x<=YcP+1000 ->k<=1000 ->w2n(x+n2w k)%w=w2n x+k.
Proof. intros H K;rewrite sum_value;rewrite Y3a;unfold wrap,YcP in*;lia. Qed.
Lemma cursor_add(x y:word 64):w2n x<=YcP+1000 ->w2n y<=YcP+1000 ->w2n(x+y)%w=w2n x+w2n y.
Proof. intros H K;apply sum_value;unfold wrap,YcP in*;lia. Qed.
 
Lemma close_list(b c h:word 64):w2n b<YcP ->1<=w2n h<=9 ->w2n b+9<=w2n c ->w2n c<=YcP+1000 ->
let l:=(c-(b+n2w 9))%w in inside(b+h)%w(w2n l) ->
w2n l=w2n c-w2n b-9/\w2n(b+(h+l))%w=w2n b+w2n h+(w2n c-w2n b-9) /\w2n(b+(h+l))%w<=YcP+9.
Proof.
intros B H L C l In;assert(E9:=small_add b 9 ltac:(unfold YcP in*;lia)ltac:(lia)).
assert(El:w2n l=w2n c-w2n b-9)by(unfold l;rewrite sub_value;rewrite E9;lia).
assert(Eh:w2n(b+h)%w=w2n b+w2n h)by(apply cursor_add;unfold YcP in*;lia).
assert(Es:w2n(h+l)%w=w2n h+w2n l)by(apply cursor_add;unfold YcP in*;lia).
assert(Et:w2n(b+(h+l))%w=w2n b+(w2n h+w2n l))by(rewrite<-Es;apply sum_value;rewrite Es;unfold wrap,YcP in*;lia).
split;[exact El|split;[rewrite Et,El;lia|]].
rewrite Et;destruct In as[Z|[_ Hi]];[rewrite Z;lia|rewrite Eh in Hi;lia].
Qed.
Lemma pair_shape(v:panSem.v 64):shape_of v=Comb[One;One] ->exists a b:word 64,v=panSem.RStruct[panSem.Val(Word a);panSem.Val(Word b)].
Proof.
intro H;destruct v as[?|l|? ?];try discriminate H;cbn[shape_of]in H;injection H as H.
destruct l as[|x[|y[|? ?]]];try discriminate H;cbn[List.map MAP]in H;injection H as Hx Hy.
destruct x as[[a]|?|? ?];try discriminate Hx;destruct y as[[b]|?|? ?];try discriminate Hy;exists a,b;reflexivity.
Qed.
Ltac opened:=match goal with
|H:shape_of ?v=Comb[One;One] |- _=>is_var v;apply pair_shape in H;destruct H as(? & ? & ->)
|H:local_rows ?v,G:shape_of ?v=_|- _=>is_var v;clear G;destruct v as[|?l|];try contradiction
|H:local_rows(panSem.RStruct ?l) |- _=>is_var l;destruct l as[|[[?a]| |] [|[[?b]| |] [|? ?]]];try contradiction;change(w2n b<=read_limit)in H
|H:key_rows ?v,G:shape_of ?v=_|- _=>is_var v;clear G;destruct v as[|?l|];try contradiction
|H:key_rows(panSem.RStruct ?l) |- _=>is_var l;destruct l as[|[[?a]| |] [|[[?b]| |] [|? ?]]];try contradiction;change(few b)in H end.
Ltac picked:=match goal with|- context[EL 0(?x::?l)]=>change(EL 0(x::l))with x;cbv beta iota| |- context[EL 1(?x::?y::?l)]=>change(EL 1(x::y::l))with y;cbv beta iota end.
Ltac wstep:=first[exact I|picked|match goal with|- member_spec _ _ _ _=>unfold member_spec;cbv beta iota end|progress intros|progress opened|progress values|shifts|unknown|open_step|match goal with|- _/\ _=>split end].
Ltac wwalk:=repeat wstep.
Lemma skeys_literal:skeys_price=10622099159960.
Proof. unfold skeys_price;rewrite far_sort_literal;reflexivity. Qed.
Ltac plain:=repeat match goal with
|H:written _ _ _ ?v|- _=>is_var v;unfold written,YFY in H;destruct H as(? &_)
|H:written _ _ _ _|- _=>unfold written,YFY,YGY,panSem.ValWord in H;destruct H as(? & ? & ?)
|H:YGY _ _ _|- _=>unfold YGY,panSem.ValWord in H;destruct H as(? & ?)
|H:YOQ _ _|- _=>unfold YOQ in H;destruct H as(? & ? & ? & ? & ?)
|H:_<=YsC ?x|- _=>pose proof(N.le_trans _ _ _ H(string_cap x));apply(fun G=>N.le_trans _ _ _ G(string_affine x))in H
|H:_<=sort_by ?x|- _=>apply(fun G=>N.le_trans _ _ _ G(sort_by_far_cost x))in H
|H:_<=YiE ?x|- _=>apply(fun G=>N.le_trans _ _ _ G(copy_affine x))in H end.
Ltac numerals:=rewrite ?skeys_literal in*;unfold after,account_cap,account_base,account_rate,list_rate,slot_rate,item_rate,YkS7,get_price,read_fee,YXv,far_sort_cost,YcP in*.
Ltac paid Hx:=apply Hx;plain;numerals;lia.
Lemma steps_20:YsC(w2n(n2w 20:word 64))=1200.
Proof. vm_compute;reflexivity. Qed.
Lemma be_steps_32 x:YY6[x;ValWord(n2w 32)]=7400.
Proof. vm_compute;reflexivity. Qed.
 
Fixpoint whiles(p:prog 64):list(prog 64):=match p with While _ _=>[p]|Seq a b=>whiles a++whiles b|If _ a b=>whiles a++whiles b|Dec _ _ _ q=>whiles q|DecCall _ _ _ _ q=>whiles q|_=>[]end.
Definition loop_at k p:=nth k(whiles p)panLang.Skip.
Definition inner k p:=match p with While _ q=>loop_at k q|_=>panLang.Skip end.
Definition account_loop k:=loop_at k(Yh guestFn_bal_encode_account).
Ltac show_loop:=cbv beta iota zeta delta[account_loop inner loop_at whiles List.app List.nth guestFn_bal_encode_account Yh panLang.body].
Ltac sums:=repeat match goal with
| |- context[w2n(?x+n2w ?k)%w]=>rewrite(small_add x k)by(sums;unfold YcP in*;lia)
| |- context[w2n(?x+?y)%w]=>rewrite(cursor_add x y)by(sums;unfold YcP in*;lia)end.
Ltac payload:=repeat match goal with H:_<=300+20*w2n(?c-(?b+n2w 9))%w|- _=>
let E:=fresh "Lp" in assert(E:w2n(c-(b+n2w 9))%w=w2n c-(w2n b+9))by(rewrite sub_value;sums;lia);rewrite E in H;clear E;
try match c with(_+_)%w=>let E2:=fresh "Lc" in eassert(E2:w2n c=_)by(sums;reflexivity);rewrite E2 in H;clear E2 end end.
Ltac closing b c h In:=let L1:=fresh "Len" in let L2:=fresh "New" in let L3:=fresh "Top" in
destruct(close_list b c h ltac:(assumption)ltac:(lia)ltac:(sums;lia)ltac:(sums;unfold YcP in*;lia)In)as(L1&L2&L3);
try match c with(_+_)%w=>let E:=fresh "Sum" in eassert(E:w2n c=_)by(sums;reflexivity);rewrite E in L2 end.
Ltac norm:=repeat match goal with
|H:w2n(?x+n2w ?k)%w<_|- _=>rewrite(small_add x k)in H by(sums;unfold YcP in*;lia)
|H:w2n(?x+?y)%w<_|- _=>rewrite(cursor_add x y)in H by(sums;unfold YcP in*;lia)end.
Ltac norm_sum:=repeat match goal with H:?A<=YcP+_|- _=>match A with
|context[w2n(?x+n2w ?k)%w]=>rewrite(small_add x k)in H by(sums;unfold YcP in*;lia)
|context[w2n(?x+?y)%w]=>rewrite(cursor_add x y)in H by(sums;unfold YcP in*;lia)end end.
Ltac close_one:=norm;norm_sum;match goal with In:copied[panSem.Val(Word(?b+?h)%w);_;panSem.Val(Word(?c-_)%w)]_|- _=>unfold copied in In;closing b c h In;clear In end;
match goal with N:w2n ?x=_+_+_,T:w2n ?x<=YcP+9|- _=>generalize dependent x;intros end;try payload.
End Qdpi.

Module Qdpj.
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
Import Qa4 Qg1 QaE Qat Qc2 QT QN Qit Qp1 QhI QmH QaFJ QaFI QpD QtP QMG QaFK QaFN QaFL Qa6E QxA Qzh QAp QnU QbS QbW QGm QdLH QGy QJ Qvl QU QaP QaFO QaFP Qa6F QaF7 Qi0 Qc7 Qc9 QQ QdLI QdNz QxB QdO0.
Open Scope N_scope.
Import QdO1 QdLI.
Local Opaque evaluate Yi source_work Yvq.
Local Abbreviation spec_ok F:=(@QhI.spec_ok F).
 
Definition sort_by(vs:list(panSem.v 64)):N:=match vs with
| [_;panSem.Val(Word n);panSem.Val(Word e);_;_]=>(if w2n n<?half then N.min(YLc far_price)(YLc(YTt(YiE(w2n e))(w2n n)))else 0)+YiE(w2n n*w2n e)+1000
|_=>0 end.
Lemma near_loop_price n(p src dst e:word 64)kind tmp aux mark w:w2n n<half ->0<w2n e ->
loop_price(fst Qa6F.Ys8) (snd Qa6F.Ys8)
[(strlit "width",ValWord(n2w 1));(strlit "dst",ValWord dst);(strlit "src",ValWord src);(strlit "aux",aux);(strlit "mark",mark);(strlit "p",ValWord p);(strlit "n",ValWord n);(strlit "esz",ValWord e);(strlit "kind",kind);(strlit "tmp",tmp)]w
(N.min(YLc far_price)(YLc(YTt(YiE(w2n e))(w2n n)))).
Proof.
intros Small Pos G s M En _.
assert(En':env_is s(YAn n(YTZ 0) (ValWord src) (ValWord dst) (ValWord e)kind)).
{ refine(fun x v u A U=>En x v u _ U);revert A;unfold YAn;cbn[assoc].
destruct(YeO x(strlit "width"))as[->|];[exact(fun H=>H)|].
destruct(YeO x(strlit "n"))as[->|];[exact(fun H=>H)|].
destruct(YeO x(strlit "src"))as[->|];[exact(fun H=>H)|].
destruct(YeO x(strlit "dst"))as[->|];[exact(fun H=>H)|].
destruct(YeO x(strlit "esz"))as[->|];[exact(fun H=>H)|].
destruct(YeO x(strlit "kind"))as[->|];[exact(fun H=>H)|discriminate]. }
intros r t k E Nt K.
pose proof(widths_far(F:=G)s n 0 src dst e kind M En' Small ltac:(discriminate)Pos r t k E Nt K)as A.
pose proof(YkSL(F:=G)s n 0(ValWord src) (ValWord dst) (ValWord e)kind M En' Small ltac:(discriminate)r t k E Nt K)as B.
change(YkSE(ValWord e))with(YiE(w2n e))in B;exact(N.min_glb _ _ _ A B).
Qed.
Ltac free_loop:=match goal with|- goes _ _ _(_::_::_::?base)_ _ _ _ _ _=>apply(Yfk(fun l _ _=>exists i j k,l=(strlit "k",ValWord k)::(strlit "j",ValWord j)::(strlit "i",ValWord i)::base));
[eexists _,_,_;reflexivity|let i:=fresh "i" in let j:=fresh "j" in let k:=fresh "k" in intros ? ? ? (i&j&k& ->);reduce;split;[exact I|split;intro]]end.
Theorem sort_sized_spec F:spec_ok F(strlit "sort_elems") (fun vs w kx kr=>sort_need vs/\priced sort_by(fun _ _=>True)vs w kx kr).
Proof.
eapply(body_ok F sort_table_full 40 _ _ _(Yh guestFn_sort_elems));[exact(sort_table_full_ok F)|found|reflexivity|].
intros vs w kx kr Sh[Pos[Hx Hr]].
destruct vs as[|[[p]|?|? ?] [|[[n]|?|? ?] [|[[e]|?|? ?] [|kind[|tmp[|? ?]]]]]];try discriminate Sh;cbn[sort_need]in Pos.
cbn[sort_by]in Hx,Hr.
assert(Hc:YiE(w2n(n*e)%w)<=YiE(w2n n*w2n e)).
{ assert(w2n(n*e)%w<=w2n n*w2n e)by(rewrite<-(n2w_w2n n),<-(n2w_w2n e),word_mul_n2w,!w2n_n2w,!(N.mod_small _ _(w2n_lt _));apply N.Div0.mod_le);unfold YiE;lia. }
set(L0:=if w2n n<?half then _ else 0)in Hx,Hr;set(Cp:=YiE(w2n n*w2n e))in*.
assert(EC:w2n n<half ->L0=N.min(YLc far_price)(YLc(YTt(YiE(w2n e))(w2n n))))by(intro Sm;unfold L0;rewrite(proj2(N.ltb_lt _ _)Sm);reflexivity).
clearbody L0 Cp.
unfold sort_table_full,guestFn_sort_elems.
walk;try solve[apply Hx;unfold after;lia|apply Hr;[unfold after;lia|exact I]].
destruct(N.lt_ge_cases(w2n n)half)as[Small|Large].
- apply(YkPO L0(fun l _=>exists(x:word 64)y z,l=loop_env(ValWord x)y z(panSem.Val(Word w1)) (panSem.Val(Word w0))p n e kind tmp)).
+rewrite(EC Small);apply near_loop_price;assumption.
+intros h Hk;apply Hx;unfold after in*;lia.
+eexists _,_,_;reflexivity.
+intros l w2 b(x&y&z& ->).
unfold loop_env;reduce;split;[exact I|split;intro G].
*walk.
match goal with|- goes _ _ _(_::?base)_ _ _ _ _ _=>apply(Yfk(fun l _ _=>exists L,l=(strlit "left",ValWord L)::base));[eexists;reflexivity|intros ? ? ? (L& ->);reduce;split;[exact I|split;intro]]end.
-- walk.
all:free_loop.
all:walk;try solve[eexists _,_,_;reflexivity].
all:idtac "m1".
all:free_loop.
all:walk;try solve[eexists _,_,_;reflexivity].
all:idtac "m2".
all:free_loop.
all:walk;try solve[eexists _,_,_;reflexivity].
all:idtac "m3".
all:eexists;reflexivity.
-- walk;eexists _,_,_;reflexivity.
*walk;repeat match goal with H:_<=YiE(w2n(n*e)%w) |- _=>apply(fun G=>N.le_trans _ _ _ G Hc)in H end.
all:first[apply Hx|apply Hr;[|exact I]];unfold after in*;lia.
- apply(Yfk(fun l _ a=>l=loop_env(ValWord(n2w 1)) (ValWord w1) (ValWord p) (ValWord w1) (ValWord w0)p n e kind tmp/\a<=800)).
+split;[reflexivity|unfold after;lia].
+intros l w2 a(-> &Co);unfold loop_env;reduce;split;[apply Hx;unfold after;lia|split;intro G].
*exfalso;apply Yvp in G;rewrite YkSA in G by(assumption||(change(w2n(n2w 1:word 64))with 1;unfold half;lia));discriminate G.
*walk;repeat match goal with H:_<=YiE(w2n(n*e)%w) |- _=>apply(fun G=>N.le_trans _ _ _ G Hc)in H end.
all:first[apply Hx|apply Hr;[|exact I]];unfold after in*;lia.
Qed.
Lemma sort_by_far vs:sort_by vs<=far_sort.
Proof.
destruct vs as[|p[|[[n]|?|? ?] [|[[e]|?|? ?] [|kd[|tm[|? ?]]]]]];try(unfold sort_by;apply N.le_0_l);cbn[sort_by].
unfold far_sort;assert(YiE(w2n n*w2n e)<=YiE Yi7)by(unfold YiE;lia).
destruct(_<?_);lia.
Qed.
 
Lemma sort_by_forty p n kd tm:sort_by[p;ValWord n;ValWord(n2w 40);kd;tm]<=60000+300000*w2n n/\(half<=w2n n ->sort_by[p;ValWord n;ValWord(n2w 40);kd;tm]<=YiE Yi7+1000).
Proof.
unfold panSem.ValWord;cbn[sort_by];change(w2n(n2w 40:word 64))with 40.
assert(C40:YiE 40=1100)by(vm_compute;reflexivity).
assert(Cn:YiE(w2n n*40)<=300+800*w2n n)by(unfold YiE;lia).
split;[|intro Big;rewrite(proj2(N.ltb_ge _ _)Big);assert(YiE(w2n n*40)<=YiE Yi7)by(unfold YiE;lia);lia].
destruct(_<?_);[|lia];rewrite C40.
assert(W:YLc(YTt 1100(w2n n))<=50000+240000*w2n n).
{ unfold YLc,QaF7.row_cost,YTt,Ys6,step_price,YUz.
assert(S:YI(Qa6F.Yz1 Qa6F.Ys8)<=20)by(vm_compute;discriminate).
generalize dependent(YI(Qa6F.Yz1 Qa6F.Ys8));intros c S;lia. }
lia.
Qed.
End Qdpj.

Module Qdpk.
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
Import Qc9 Qa4 Qg1 QU QaE Qc7 Qat Qc2 QT QN QQ Qit Qp1 QhI QmH QxA Qzh QAp QnU QbS QbW QdLH QkJ QdNz QdO0 QxB QdO1 QdO2 QdO3 QdO4 QdO5 QdLJ QdOA.
Import finite_map alist.
Import QdO3 QdO5 QdOB QdLp Qae Qa5j Qdpj.
Open Scope N_scope.
Local Opaque evaluate Yi source_work Yvq.
Local Abbreviation spec_ok F:=(@QhI.spec_ok F).
Import QdRH Qdpi.
Definition account_spec:spec:=fun vs w kx kr=>(forall k,k<=account_base+account_rate*(YcP+10000-w2n(YFY vs+n2w 9)%w) ->kx k) /\forall v w' k,account_out(YFY vs)v k ->kr v w' k.
Definition outer_sort_cost:N:=4852995536578124.
Lemma outer_sort_literal:QdO1.far_sort=outer_sort_cost.
Proof. reflexivity. Qed.
Definition account_turn:N:=320000000000000.
Definition count_table:specs:=(strlit "bal_encode_account",account_spec)::QdRH.count_table.
Ltac needs:=match goal with|- sort_need _=>first[exact(eq_refl:(0?=40)=Lt)|exact(eq_refl:(0?=32)=Lt)|exact(eq_refl:(0?=24)=Lt)|exact(eq_refl:(0?=16)=Lt)]end.
Ltac opened_specs:=match goal with|- alloc_keeps _ _ _ _=>unfold alloc_keeps;cbv beta iota| |- Yl04 _ _ _ _=>unfold Yl04;cbv beta iota end.
Ltac wstep:=first[exact I|opened_specs|picked|progress intros|progress opened|progress values|shifts|unknown|open_step|match goal with|- _/\ _=>split end].
Ltac lwalk:=repeat first[third|match goal with|- Ykrn _ _ _ _=>unfold Ykrn;cbv beta iota| |- account_spec _ _ _ _=>unfold account_spec,YFY;cbv beta iota end|progress intros|titem|wstep].
Theorem slot_sizes_few n t(ad m:panSem.v 64)total(va vt vr vi vc vs:panSem.v 64)w a(kx:N ->Prop)kb kn kr h:a<=h ->
(forall k,k<=h+400*(rows_cap+1) ->kx k) ->
(forall j total' k,k<=h+10+400*(rows_cap+1) ->kn((strlit "j",ValWord j)::(strlit "scap",ValWord(YgO w(t+n2w 24)%w))::(strlit "sc",ValWord t)::(strlit "ad",ad)::(strlit "m",m)::(strlit "total",ValWord total')::Yr3 va vt vr vi vc vs)w k) ->
goes count_table(Nat.add 20 n) (inner 0(list_loop 2)) ((strlit "j",ValWord(n2w 0))::(strlit "scap",ValWord(YgO w(t+n2w 24)%w))::(strlit "sc",ValWord t)::(strlit "ad",ad)::(strlit "m",m)::(strlit "total",ValWord total)::Yr3 va vt vr vi vc vs)w a kx kb kn kr.
Proof.
intros Ha Hx Hn;show_list;cbn[Nat.add].
apply(Yfk(fun l0 w0 a0=>w0=w/\exists j total':word 64,l0=(strlit "j",ValWord j)::(strlit "scap",ValWord(YgO w(t+n2w 24)%w))::(strlit "sc",ValWord t)::(strlit "ad",ad)::(strlit "m",m)::(strlit "total",ValWord total')::Yr3 va vt vr vi vc vs/\
inside(YgO w(t+n2w 48)%w) (w2n j*w2n(n2w 8:word 64)) /\a0<=h+400*w2n j)).
- split;[reflexivity|eexists _,_;split;[reflexivity|change(w2n(n2w 0:word 64))with 0;split;[left;reflexivity|lia]]].
- intros l0 w2 a0(-> &j&total' & -> &In&Co);unfold count_table,QdRH.count_table,list_table,Yr3;reduce.
pose proof(Ykri _ _ In)as Rj.
split;[apply Hx;unfold after,rows_cap in*;lia|split;intro G].
+destruct(QdNz.signed_true j _ ltac:(unfold rows_cap,half in*;lia)G)as[G1 G2].
assert(Ei:=Y6e j ltac:(unfold rows_cap,half in*;lia)).
lwalk;try solve[apply Hx;unfold after,rows_cap in*;lia].
all:match goal with R:Ykrm _ _ _|- _=>destruct R as[R|R];[exfalso;lia|apply Ykrh in R;pose proof(Ykrg _ _ _ In R)as In']end.
all:first[reflexivity|eexists _,_;split;[reflexivity|rewrite Ei;split;[exact In'|unfold after,rows_cap in*;lia]]].
+apply Hn;unfold after,rows_cap in*;lia.
Qed.
Theorem code_sizes_few n cp cnt(cl scap sc ad m:panSem.v 64)total j0(va vt vr vi vc vs:panSem.v 64)w a(kx:N ->Prop)kb kn kr h:a<=h ->
(forall k,k<=h+400*(rows_cap+1) ->kx k) ->
(forall j total' w' k,k<=h+10+400*(rows_cap+1) ->kn((strlit "cp",ValWord cp)::(strlit "cn",ValWord cnt)::(strlit "cl",cl)::(strlit "j",ValWord j)::(strlit "scap",scap)::(strlit "sc",sc)::(strlit "ad",ad)::(strlit "m",m)::(strlit "total",ValWord total')::Yr3 va vt vr vi vc vs)w' k) ->w2n j0=0 ->
goes count_table(Nat.add 20 n) (inner 1(list_loop 2)) ((strlit "cp",ValWord cp)::(strlit "cn",ValWord cnt)::(strlit "cl",cl)::(strlit "j",ValWord j0)::(strlit "scap",scap)::(strlit "sc",sc)::(strlit "ad",ad)::(strlit "m",m)::(strlit "total",ValWord total)::Yr3 va vt vr vi vc vs)w a kx kb kn kr.
Proof.
intros Ha Hx Hn J0;show_list;cbn[Nat.add].
apply(Yfk(fun l0 _ a0=>exists j total':word 64,l0=(strlit "cp",ValWord cp)::(strlit "cn",ValWord cnt)::(strlit "cl",cl)::(strlit "j",ValWord j)::(strlit "scap",scap)::(strlit "sc",sc)::(strlit "ad",ad)::(strlit "m",m)::(strlit "total",ValWord total')::Yr3 va vt vr vi vc vs/\
laid(cp+n2w 16)%w(w2n j) /\a0<=h+400*w2n j)).
- eexists _,_;split;[reflexivity|rewrite J0;split;[left;reflexivity|lia]].
- intros l0 w2 a0(j&total' & -> &In&Co);unfold count_table,QdRH.count_table,list_table,Yr3;reduce.
pose proof(Ykrp _ _ In)as Rj.
split;[apply Hx;unfold after,rows_cap in*;lia|split;intro G].
+destruct(QdNz.signed_true j _ ltac:(unfold rows_cap,half in*;lia)G)as[G1 G2].
assert(Ei:=Y6e j ltac:(unfold rows_cap,half in*;lia)).
lwalk;try solve[apply Hx;unfold after,rows_cap in*;lia].
all:match goal with R:ordinaryDomain(?c+(_+_))%w|- _=>rewrite Ykrr in R;pose proof(Ykro _ _ In ltac:(unfold rows_cap in*;lia)R)as In' end.
all:eexists _,_;split;[reflexivity|rewrite Ei;split;[exact In'|unfold after,rows_cap in*;lia]].
+apply Hn;unfold after,rows_cap in*;lia.
Qed.
Definition pair_limit:N:=1966078.
Theorem sizes_few n x y total vt vr vc vs w a(kx:N ->Prop)kb kn kr h:w2n y<=pair_limit ->a<=h ->
(forall k,k<=h+Yyb*(pair_limit+1) ->kx k) ->
(forall i total' w' k,k<=h+10+Yyb*pair_limit ->kn((strlit "total",ValWord total')::Yr3(panSem.RStruct[ValWord x;ValWord y])vt vr(ValWord i)vc vs)w' k) ->
goes count_table(Nat.add 60 n) (list_loop 2) ((strlit "total",ValWord total)::Yr3(panSem.RStruct[ValWord x;ValWord y])vt vr(ValWord(n2w 0))vc vs)w a kx kb kn kr.
Proof.
intros Few Ha Hx Hn;show_list;cbn[Nat.add].
apply(Yfk(fun l0 _ a0=>exists i total':word 64,l0=(strlit "total",ValWord total')::Yr3(panSem.RStruct[ValWord x;ValWord y])vt vr(ValWord i)vc vs/\w2n i<=pair_limit/\a0<=h+Yyb*w2n i)).
- eexists _,_;split;[reflexivity|change(w2n(n2w 0:word 64))with 0;unfold pair_limit;split;lia].
- intros l0 w2 a0(i&total' & -> &Ir&Co);unfold count_table,QdRH.count_table,list_table,Yr3;reduce.
split;[apply Hx;unfold after,Yyb,pair_limit,rows_cap in*;lia|split;intro G].
+change(EL 1[panSem.Val(Word x);panSem.Val(Word y)])with(panSem.Val(Word y))in G;cbv beta iota in G.
destruct(QdNz.signed_true i _ ltac:(unfold pair_limit,rows_cap,half in*;lia)G)as[G1 G2].
assert(Ir2:w2n i+1<=pair_limit)by lia.
assert(Ei:=Y6e i ltac:(unfold pair_limit,rows_cap,half in*;lia)).
repeat first[titem|opened|wstep].
all:try solve[apply Hx;unfold after,Yyb,pair_limit,rows_cap,get_price in*;lia].
match goal with|- goes _ _ _ _ _ ?a1 _ _ _ _=>eapply slot_sizes_few with(h:=a1);[lia|intros k9 Hk;apply Hx;unfold after,Yyb,pair_limit,rows_cap,get_price in*;lia|]end.
intros j t2 k9 Ck;unfold Yr3,panSem.ValWord;cbv beta iota.
repeat first[titem|opened|wstep].
all:try solve[apply Hx;unfold after,Yyb,pair_limit,rows_cap,get_price in*;lia].
match goal with|- goes _ _ _ _ _ ?a1 _ _ _ _=>eapply code_sizes_few with(h:=a1);[lia|intros k8 Hk;apply Hx;unfold after,Yyb,pair_limit,rows_cap,get_price in*;lia| |reflexivity]end.
intros j3 t3 w3 k8 Ck3;unfold Yr3,panSem.ValWord;cbv beta iota.
repeat first[titem|opened|wstep].
all:try solve[apply Hx;unfold after,Yyb,pair_limit,rows_cap,get_price in*;lia].
eexists _,_;split;[reflexivity|rewrite Ei;unfold after,Yyb,get_price,pair_limit,rows_cap in*;split;lia].
+apply Hn;unfold after,Yyb,pair_limit,rows_cap in*;lia.
Qed.
Definition few_encode_cap:N:=account_turn*pair_limit+account_cap+10000000000000.
Theorem encode_few n x y total buf p0 vt vr vc vs w a(kx:N ->Prop)kb kn kr h:w2n y<=pair_limit ->a<=h ->
(forall k,k<=h+few_encode_cap ->kx k) ->
(forall i p w' k,k<=h+few_encode_cap ->kn(Y42 p buf total(panSem.RStruct[ValWord x;ValWord y])vt vr(ValWord i)vc vs)w' k) ->
goes count_table(Nat.add 60 n) (list_loop 3) (Y42 p0 buf total(panSem.RStruct[ValWord x;ValWord y])vt vr(ValWord(n2w 0))vc vs)w a kx kb kn kr.
Proof.
intros Few Ha Hx Hn;show_list;cbn[Nat.add].
apply(Yfk(fun l0 _ a0=>exists i p:word 64,l0=Y42 p buf total(panSem.RStruct[ValWord x;ValWord y])vt vr(ValWord i)vc vs/\w2n i<=pair_limit/\
(p=p0 \/w2n p0<=w2n p<=YcP+50) /\a0<=h+account_turn*w2n i+account_rate*(w2n p-w2n p0))).
- eexists _,_;split;[reflexivity|change(w2n(n2w 0:word 64))with 0;split;[unfold pair_limit;lia|split;[left;reflexivity|lia]]].
- intros l0 w2 a0(i&p& -> &Ir&Pp&Co);unfold count_table,QdRH.count_table,list_table,Y42,Yr3;reduce.
assert(Gap:w2n p-w2n p0<=YcP+50)by(destruct Pp as[->|?];lia).
assert(Left:w2n p-w2n p0+(YcP+10000-w2n(p+n2w 9)%w)<=YcP+10000).
{ destruct Pp as[->|Pp];[lia|rewrite small_add by lia;lia]. }
assert(Turn:account_turn*w2n i<=account_turn*pair_limit)by(apply N.mul_le_mono_l;exact Ir).
split;[apply Hx;unfold after,few_encode_cap,account_turn,account_cap,account_base,account_rate,slot_rate,YcP in*;lia|split;intro G].
+change(EL 1[panSem.Val(Word x);panSem.Val(Word y)])with(panSem.Val(Word y))in G;cbv beta iota in G.
destruct(QdNz.signed_true i _ ltac:(unfold pair_limit,rows_cap,half in*;lia)G)as[G1 G2].
assert(Ir2:w2n i+1<=pair_limit)by lia.
assert(Ei:=Y6e i ltac:(unfold pair_limit,rows_cap,half in*;lia)).
lwalk.
all:repeat match goal with O:account_out _ ?v _|- _=>unfold account_out,YFY in O;first[is_var v;destruct v as[[?]|?|? ?];try contradiction|destruct O as(? & ? & ? & ?)]end.
all:try solve[apply Hx;unfold after,few_encode_cap,account_turn,account_cap,account_base,account_rate,slot_rate,get_price,YcP in*;lia].
all:lwalk.
all:try solve[apply Hx;unfold after,few_encode_cap,account_turn,account_cap,account_base,account_rate,slot_rate,get_price,YcP in*;lia].
all:eexists _,_;split;[reflexivity|rewrite Ei;split;[exact Ir2|]].
all:rewrite cursor_add by(unfold YcP in*;lia);split;[right;destruct Pp as[->|?];lia|].
all:unfold after,account_turn,account_base,account_rate,slot_rate,get_price,YcP in*;destruct Pp as[->|?];lia.
+apply Hn;unfold after,few_encode_cap,account_turn,account_cap,account_base,account_rate,slot_rate,YcP in*;lia.
Qed.
Definition few_tail_cap:N:=few_encode_cap+Yyb*(pair_limit+1)+2*outer_sort_cost+10*YXv.
Ltac few_sums:=unfold few_tail_cap,few_encode_cap,after,outer_sort_cost,Yyb,pair_limit,rows_cap,get_price,YXv,account_turn,account_cap,account_base,account_rate,slot_rate,YcP in*;lia.
Theorem tail_few ar i cap sr w(kx:N ->Prop):(forall t:word 64,wg w(strlit "bal_accounts")=Some(ValWord t) ->w2n(YgO w(t+n2w 24)%w)<=pair_limit) ->
(forall k,k<=few_tail_cap ->kx k) ->
goes count_table 150 YJj[(strlit "ar",ar);(strlit "i",i);(strlit "cap",cap);(strlit "sr",sr)]w 0 kx(fun _ _=>kx) (fun _ _=>kx) (fun _ _=>kx).
Proof.
intros Count Hx;unfold count_table,QdRH.count_table,list_table;rewrite ?outer_sort_literal.
cbv beta iota zeta delta[YJj guestFn_build_block_access_list_rlp Yh panLang.body].
repeat first[titem|opened|wstep].
all:try solve[apply Hx;few_sums].
all:try needs.
match goal with A:forall a,YgO ?v a=YgO w a,B:forall x,YgZ x(strlit "heap_ptr")=false ->wg ?v x=wg w x,G:wg ?v(strlit "bal_accounts")=Some(panSem.Val(Word ?t)) |- _=>
assert(Few:w2n(YgO v(t+n2w 24)%w)<=pair_limit)by(rewrite A;apply Count;rewrite<-(B(strlit "bal_accounts")eq_refl);exact G)end.
match goal with|- goes _ _ _ _ _ ?a1 _ _ _ _=>eapply sizes_few with(h:=a1);[assumption|lia|let H:=fresh in intros ? H;apply Hx;few_sums|]end.
intros iA tA wA kA CA;unfold Yr3,panSem.ValWord;cbv beta iota.
repeat first[titem|opened|wstep].
all:try solve[apply Hx;few_sums].
match goal with|- goes _ _ _ _ _ ?a1 _ _ _ _=>eapply encode_few with(h:=a1);[assumption|lia|let H:=fresh in intros ? H;apply Hx;few_sums|]end.
intros iB pB wB kB CB;unfold Y42,Yr3,panSem.ValWord;cbv beta iota.
repeat first[titem|opened|wstep].
all:try solve[apply Hx;few_sums].
Qed.

Eval vm_compute in few_tail_cap.
End Qdpk.

Module Qdpl.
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
Import Qc9 Qa4 Qg1 QU QaE Qc7 Qat Qc2 QT QN QQ QbW Qit Qp1 QhI QmH.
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
Import QN QT QU Qc5 Qgv QZ QaK QaZ QaB Qay QaG QqY Qbc QbL Q6F QcK QfU Qa0 Q5d QY Qak QcX QQ7 QdR Qah Qad Qae QaO Qaq Qf0 QFT Qtv QatS QVJ QVX QW2 Qawc QsC QVQ.
Import alignment.
Import Qas Qcp Qte Q6G QIw QZD Qkk QlP QeP Qfi Qa5 QHQ QgP Qjx.

Import Qf0 QsC QSQ QvF QFT Qtv QyP Qej Qbf Q4i QatN Qasz QbQ Qgb Qio Qfj Qdz Qmn Qnq Qlb Qdj QfK QBa QdM QaH QarI Qaf QbO QG QgV Qi9 QBI Q0Y Qawa.

Import QiH.

Import QN QT QU QY QZ Qae QQ Qad Qac QaG QaK QaZ Qaw QaB Qfu Qhw QJ QaO Qaq Qb2 Quz QWv QF2 QcN QXl QpT QcC QqY QVJ Qawb QVQ QVX Q0I.
Import SourceSemantics.
Import extra.
Import QiH QcK QF2 Qhw QaB QqY QWv Quz.

Import Qfj Qawf Qoh Qib Qdo QaS QpK Qte.



Import Q7Q.

Import Qat QaE QwI Qnv QeX QbS Qmk QgM QgT QaD Qn8 Qa6 Qap QdI QiZ Ql6 Qgs Qlw QiG Qm4 QuW Qw4 Qec QoT QyD QKT QNA Qa1 Qeg Q9E QaB8 QyE QkV Q23 QaBC Q4J QjO Qlp Q2O QaB7 Qy7 Qc9 Qo0 QfB QaCb Q0E QxG Q2V QIX Q2F Qjc Q3Z QKe Q3P Q5A Q5B Q6N QLe Q1F Ql1 QZc QY7 QaCM QmX Qlj QaC6 QaCQ Q5N QJn QaBs Q5C QaZw QaZx QaCR Qxy Q7o QaCU QaCa QaCZ QabC Qab1 QabD QTc QabF QaCc QabG Q7O Qsp Q9N QabE QabH QTi QO0 Quy Qoe QR4 QRt QSd QvH QSe Qys QLq Qgf QeT QPj QRX QSI QsT QSf QTf QaI QTb QgD QaA Qbb QQc QTq QSV QB7 Qab2 QWa Qab3 QabA QabB QabI QaCd QaCh QaZz QXI QabJ QabK QaBo Q8z Qwd QA6 QN0 QYL Q4g QV3 QCJ QabL QfL Ql2 Qawg QawZ QaC8 QaCF QIH QLY QaCK QaCL QQM QaCf QW0 QawY QabM QawV QVG QVH QTE QV2 QWm QWb QoX QDq QW9 Qbj Q86 QawU Qaxa QcC QaQ.

Import Qag QcD QaP QbJ Qfl QdT Qdd Qbi QcU Qlf Qai QbH QgS QfW Qco Qaa QlC Qml Qmm QlE Qih Qjn Qdp QiO QhN Qmj QlV Qms Qg0 Qku QlO Qmu Qmv Ql0 QdA Qm9 Qn9 Qv6 Qbo QlA Qvy QrM QfV Qaxb QPP.

Import Qpv.

Import Q7C QaEd QaE5 QJC QBv.

Import Base.
Import Qll QjK Qsx QLF QPL QUK QU1 QRL Qdu Qfd QarJ QaV QcS QR6 QUq QT2 QVq QXo QaDh QQk QOF Qnu QfI QfF Qeu Qax QaE1 Qao Qck QFJ QOI QaY QbE Qaxc QBv Qpv Qaxb.

Import SourceSemantics.
Import list.
Import finite_map alist.
Import Qaxd Qab Qsk Q1d QeG QAy QbX Qbu ProtectedGlobal.
Import QdY Qaqg Qam QcI Qa2b QaE2 Q3f QaE3 QaER Qqu QaES Qa0L QaET QbD QrJ Qaxa.


Import QsP Qa7 QmW QjW Qhu QZy QZK Qbv Qzo Qe6 QaN QaL Qzr QbF Qfc QlH QoV Qpq Qaxe Qjw Qeu QhV.

Import Qaxf QdL.
Import list.

Import Qaxg.

Open Scope N_scope.
Local Opaque evaluate Yi.


Import QauV Qkp Qzz Qhv Qdf QG Qfd Qas QyQ QdV Qb6Q Qb6P Qb6Z Qx5 Qje QQ QfF QeG.

Import QdD8 Qaxh QdD3 QdD4 QdD5 QdD6 QdZ QaD Qvz Qxd Ql0 QdA Qjw Qaxe QarR QdD7 QdGf.

Import QpT Quz QF2 QrJ QnQ QdGg Qpq Qww QBv QCX Qtv Qf0 QFT QiH QW2 QVJ QVQ QVX Qpv QPP Qaq.

Import QdGi QdGj QdGk QdGm QgB QlW Qds Qaw QaP.

Import QdGn QdGo Qac Qoe Qii Qa7j Qgb QcC Qfi Qit Qae Qad.


Import QdGp QPr QVT Qhw QgB.

Import QdGq Ql8.

Import QdGr QdGs.

Import QdGt Qcq QbN Qcs Qax Qft QfO QT.


Import QdGu QdGf QdGv QIZ Qah QJ QdGh.



Import QxA Qzh QAp QdLH Qdpf QdO0 QxB Qdpg QdO2 QdO3 QdO4 QdO5 QdOB Qa5j QtP QpD QbW Qat QaE Qc7.

Local Opaque source_work.
Local Abbreviation YbL:=(Qc9.YbL).
Local Abbreviation listbody:=(Yh guestFn_build_block_access_list_rlp).
Import Qdf Qzz QcC Qgb QdLp QdNy QdOC QdRH.
Local Definition sourceBase:N:=2701131776.
Import QdRI QdXh QdXq Qdpi Qdpk.
Definition keys_at_accounts {F}(s:state 64 F):Prop:=forall en,
reached YJj s(Yh guestFn_bal_encode_account)en ->
YlFV(Yh guestFn_bal_encode_account)en(Yh guestFn_htab_keys)local_rows/\
quick_members(Yh guestFn_bal_encode_account)en/\ YlkV(Yh guestFn_bal_encode_account)en.
Lemma directory_pairs {F}(s:state 64 F)hp tab segs recs zones:mapped s ->YcM s hp tab segs recs zones ->
FLOOKUP(globals s)(strlit "bal_accounts")=Some(ValWord tab) /\YTV s tab pair_limit.
Proof.
intros M(_&Name&_&_&Index&_);split;[exact Name|].
destruct Index as[(ks&ns&ord&half&Lay&_)|((ks&ns&ord&half&pos&nx&_&Ready&Range&Twice&_) &_)].
- exists(n2w 0);split;[apply Lay|vm_compute;discriminate].
- destruct Ready as((Lay&_) &_);exists pos;split;[apply Lay|].
pose proof(Yatl _ _ _ _ _ _ _ _ _ M Lay)as(L&_).
change(2*half<=3932157)in L;unfold pair_limit;lia.
Qed.
Lemma cataloged_pairs {F}(X Y:word 64->N->Prop)(u:state 64 F)hp acc R out s:cataloging X Y u hp acc R out s ->
exists tab,FLOOKUP(globals s)(strlit "bal_accounts")=Some(ValWord tab) /\YTV s tab pair_limit.
Proof. intros(M&_& (h&rows&Q&parts&records&zones&_&_& (Dir&_)) &_);exists acc;exact(directory_pairs s h acc parts records zones M Dir). Qed.

Section Priced.
Context {F:Type}.
Hypothesis Accounts:forall s:state 64 F,keys_at_accounts s ->
QdXg.spec_ok YJj s(strlit "bal_encode_account")Qdpk.account_spec.
Lemma count_ok(s:state 64 F):keys_at_accounts s ->QdXg.specs_ok YJj s count_table.
Proof. intros A;refine(QdXg.specs_cons _ _ _ _ _(Accounts s A)_).
exact(QdXg.YlFU _ _ _(QdRH.count_table_ok F)).
Qed.
Lemma tail_short_work(s:state 64 F):keys_at_accounts s ->mapped s ->(exists tab,FLOOKUP(globals s)(strlit "bal_accounts")=Some(ValWord tab) /\YTV s tab pair_limit) ->
YbL s YJj few_tail_cap.
Proof.
intros Cap M(tab&Name&pos&Slot&Le).
destruct(YkPH F s[strlit "ar";strlit "i";strlit "cap";strlit "sr"])as(vs&L&En).
destruct vs as[|ar[|i[|cap[|sr[|? ?]]]]];try discriminate L.
refine(QdXq.goes_work YJj s count_table 150 YJj s _ few_tail_cap(count_ok s Cap) (reached_root _ _)M En _);intros w(Wm&Wg);destruct Slot as(_&Slot).
apply tail_few;[|intros k K;exact K].
intros t G;rewrite<-Wg,Name in G;injection G as<-.
unfold YgO;rewrite<-Wm;unfold Yj in Slot;rewrite Slot;exact Le.
Qed.
Definition few_scanned_cap:N:=2*scan_cost+few_tail_cap+28.
Theorem list_work_few(X Y:word 64->N->Prop)(start en:state 64 F)hp acc rows R out Q parts records zones bs r8 r24 c8 c24:
(forall s,cataloging X Y en hp acc R out s ->keys_at_accounts s) ->
mapped start ->base_addr start=n2w sourceBase ->reached QG.entry_call start listbody en ->
Yrr X en hp acc rows R out Q ->YCY X Y en hp acc rows R Q parts records zones ->
FLOOKUP(globals en)(strlit "bs")=Some(ValWord bs) ->88<=w2n bs ->X(n2w 88)(w2n bs+80-88) ->
Yj en bs 8=Word(Yx r8) ->Yj en bs 24=Word(Yx r24) ->
YaB en hp r8 ->YaB en hp r24 ->Yau r8=20 ->Yau r24=52 ->
(forall b n,YZ r8 b n ->X b n/\Y b n) ->(forall b n,YZ r24 b n ->X b n/\Y b n) ->
Yj en(Yx r8)24=Word c8 ->w2n c8<=scan_limit ->Yj en(Yx r24)24=Word c24 ->w2n c24<=scan_limit ->
YbL en listbody few_scanned_cap.
Proof.
intros Keys Ms Bs At Rd Wc Gb Lb Xb C8 C24 I8 I24 B8 B24 S8 S24 V8 L8 V24 L24.
pose proof(path_mapped _ _ _ _ Ms At)as Men;rewrite QdGw.Yk7w in*;unfold QdGw.first_part in*.
assert(Cat0:cataloging X Y en hp acc R out en).
{ split;[exact Men|split;[reflexivity|split;[exists hp,rows,Q,parts,records,zones;exact(conj(N.le_refl _)(conj Rd Wc))|reflexivity]]]. }
eapply Yks1.
apply Y0M;intros sr E1.
pose proof(QdGw.field_word en bs 24 sr Gb E1)as Vsr;rewrite C24 in Vsr;change(sr=ValWord(Yx r24))in Vsr;subst sr.
pose proof(reached_child _ _ _ _ _ _ At(dec_run _ _ _ _ _ _ E1(QdGw.one_shape _ _ _ E1)))as At1.
apply Y0M;intros cp E2.
pose proof(reached_child _ _ _ _ _ _ At1(dec_run _ _ _ _ _ _ E2(QdGw.one_shape _ _ _ E2)))as At2.
assert(Vcp:cp=ValWord c24).
{ rewrite<-(f_equal Val V24:Val(Yj en(Yx r24)24)=ValWord c24);refine(Yk6W _(strlit "sr")24 _ _ _ E2);unfold Ya;looks;reflexivity. }
subst cp;apply Y0M;intros iv E3.
assert(Vi:iv=ValWord(n2w 0))by(cbn[eval]in E3;injection E3 as<-;reflexivity);subst iv.
pose proof(reached_child _ _ _ _ _ _ At2(dec_run _ _ _ _ _ _ E3 eq_refl))as At3;clear At1 At2.
set(s3:=set_var(strlit "i")_ _)in*.
assert(Cat3:cataloging X Y en hp acc R out s3)by exact(YVF X Y en en s3 hp acc R out eq_refl eq_refl Cat0).
assert(L3:Ya s3(strlit "sr")(Yx r24))by(unfold s3,Ya;looks;reflexivity).
assert(P3:Ya s3(strlit "cap")c24)by(unfold s3,Ya;looks;reflexivity).
assert(I3:Ya s3(strlit "i")(n2w 0))by(unfold s3,Ya;looks;reflexivity).
assert(G3:FLOOKUP(globals s3)(strlit "bs")=Some(ValWord bs))by exact Gb.
clearbody s3;clear E1 E2 E3.
apply YsB;[exact(read_loop_work s3 c24 _(proj1 Cat3)I3 P3 L3 L24)|intros s4 Lp1].
pose proof(Yk7t X Y start en hp hp acc R out r24 I24 B24 S24 Ms Bs s3 s4(reached_child _ _ _ _ _ _ At3(seq_left_run _ _ _))Cat3 L3 Lp1)as Cat4.
destruct location_keys_checked as(_&_&CBs&_).
pose proof(Yap _ _ CBs(read_loop,s3)(proj1(proj1 Cat3))ltac:(vm_compute;reflexivity)_ _ Lp1)as G4;cbn[snd]in G4;rewrite G3 in G4.
pose proof(reached_child _ _ _ _ _ _ At3(seq_right_run _ _ _ _ Lp1))as At4;clear At3.
unfold QdGw.Yk7v in*;apply Y0M;intros ar E5.
pose proof(QdGw.field_word s4 bs 8 ar G4 E5)as Var8.
pose proof(w2n_lt bs)as Wb;change(dimword 64)with 18446744073709551616 in Wb.
assert(In8:Yj s4 bs 8=Yj en bs 8).
{ refine(proj2(proj2(proj2 Cat4))_ _ _ Xb _);unfold YB.
pose proof(proj2(proj2(proj1(proj2(proj1(proj1 Rd)))_ _(or_introl Xb))))as(Bx&_).
change(w2n(n2w 88:word 64))with 88 in*;pose proof(w2n_lt hp)as Wh;change(dimword 64)with 18446744073709551616 in Wh.
rewrite Yq by(change(dimword 64)with 18446744073709551616;lia);lia. }
rewrite In8,C8 in Var8;change(ar=ValWord(Yx r8))in Var8;subst ar.
pose proof(reached_child _ _ _ _ _ _ At4(dec_run _ _ _ _ _ _ E5(QdGw.one_shape _ _ _ E5)))as At5;clear At4.
assert(Head:Yj s4(Yx r8)24=Word c8).
{ rewrite<-V8;assert(Seg:YZ r8(Yx r8)88)by(unfold YZ,YJQ,YtE;auto 6).
refine(proj2(proj2(proj2 Cat4))_ _ _(proj1(S8 _ _ Seg))_);unfold YB.
pose proof(proj2(proj2(proj1(proj2(proj1(proj1 Rd)))_ _(or_introl(proj1(S8 _ _ Seg))))))as(Bx&_).
pose proof(w2n_lt hp)as Wh;change(dimword 64)with 18446744073709551616 in Wh.
rewrite Yq by(change(dimword 64)with 18446744073709551616;lia);lia. }
set(s5:=set_var(strlit "ar")_ s4)in*.
assert(Cat5:cataloging X Y en hp acc R out s5)by exact(YVF X Y en s4 s5 hp acc R out eq_refl eq_refl Cat4).
assert(L5:Ya s5(strlit "ar")(Yx r8))by(unfold s5,Ya;looks;reflexivity).
assert(H5:Yj s5(Yx r8)24=Word c8)by exact Head.
clearbody s5;apply YsB;[apply Yks0|intros s6 A6].
pose proof(reached_child _ _ _ _ _ _ At5(seq_right_run _ _ _ _ A6))as At6.
apply YsB;[apply Yks0|intros s7 A7].
pose proof(reached_child _ _ _ _ _ _ At6(seq_right_run _ _ _ _ A7))as At7.
destruct(YHx _ _ _ _ A6)as(c6&E6& ->);destruct(YHx _ _ _ _ A7)as(c7&E7& ->).
pose proof(Yk6W _(strlit "ar")24 _ _ L5 E6)as V6;rewrite H5 in V6;change(c6=ValWord c8)in V6;subst c6.
assert(V7:c7=ValWord(n2w 0))by(cbn[eval]in E7;injection E7 as<-;reflexivity);subst c7.
set(s7:=set_var(strlit "i")_ _)in*.
assert(Cat7:cataloging X Y en hp acc R out s7)by exact(YVF X Y en s5 s7 hp acc R out eq_refl eq_refl Cat5).
assert(L7:Ya s7(strlit "ar")(Yx r8))by(unfold s7,Ya;looks;exact L5).
assert(P7:Ya s7(strlit "cap")c8)by(unfold s7,Ya;looks;reflexivity).
assert(I7:Ya s7(strlit "i")(n2w 0))by(unfold s7,Ya;looks;reflexivity).
clearbody s7;apply YsB;[exact(touched_loop_work s7 c8 _(proj1 Cat7)I7 P7 L7 L8)|intros s8 Lp2].
pose proof(Yk7u X Y start en hp hp acc R out r8 I8 B8 S8 Ms Bs s7 s8(reached_child _ _ _ _ _ _ At7(seq_left_run _ _ _))Cat7 L7 Lp2)as Cat8.
rewrite Ykrz;exact(tail_short_work s8(Keys s8 Cat8)(proj1 Cat8)(cataloged_pairs X Y en hp acc R out s8 Cat8)).
vm_compute;reflexivity.
Qed.

End Priced.
Eval vm_compute in few_scanned_cap.
End Qdpl.

Module Qdpm.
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
Import Qc9 Qa4 Qg1 QU QaE Qc7 Qat Qc2 QT QN QQ Qit Qp1 QhI QmH QxA Qzh QAp QnU QbS QbW QdLH.
Open Scope N_scope.
Local Opaque evaluate Yi source_work Yvq.
Local Abbreviation spec_ok F:=(@QhI.spec_ok F).

 
 
Definition rows_cap:N:=3888119741.
Definition few(n:word 64):Prop:=w2n n<=rows_cap \/half<=w2n n.
Lemma signed_true(c n:word 64):w2n c<half ->(if word_cmp asm.Less c n then n2w 1 else n2w 0:word 64)<>n2w 0 ->w2n c<w2n n/\w2n n<half.
Proof.
intros C G;apply Yvp in G;destruct(N.lt_ge_cases(w2n n)half)as[L|H];[|rewrite YkSA in G by assumption;discriminate G].
rewrite YkS9 in G by assumption;apply N.ltb_lt in G;split;assumption.
Qed.
Lemma signed_false(c n:word 64):w2n c<half ->(if word_cmp asm.Less c n then n2w 1 else n2w 0:word 64)=n2w 0 ->w2n n<=w2n c \/half<=w2n n.
Proof.
intros C G;apply YAu in G;destruct(N.lt_ge_cases(w2n n)half)as[L|H];[left|right;exact H].
rewrite YkS9 in G by assumption;apply N.ltb_ge in G;exact G.
Qed.
Lemma prefix_step(d k e:word 64):inside d(w2n k*w2n e) ->15<w2n e ->inside(d+k*e)%w(w2n e) ->inside d((w2n k+1)*w2n e).
Proof.
intros P Pos In;destruct P as[Z|[Lo Hi]].
- assert(Zk:w2n k=0)by nia;assert(Ek:(k*e)%w=n2w 0)by(unfold word_mul;rewrite Zk;reflexivity).
rewrite Ek,(proj1 WORD_ADD_0)in In;rewrite Zk;replace((0+1)*w2n e)with(w2n e)by lia;exact In.
- destruct(N.eq_dec(w2n k)0)as[Zk|Nk].
{ assert(Ek:(k*e)%w=n2w 0)by(unfold word_mul;rewrite Zk;reflexivity).
rewrite Ek,(proj1 WORD_ADD_0)in In;rewrite Zk;replace((0+1)*w2n e)with(w2n e)by lia;exact In. }
assert(Ek:w2n(k*e)%w=w2n k*w2n e)by(unfold word_mul;rewrite w2n_n2w;apply N.mod_small;change(dimword 64)with wrap;unfold YcP,wrap in*;lia).
assert(Ed:w2n(d+k*e)%w=w2n d+w2n k*w2n e)by(rewrite sum_value;rewrite Ek;[reflexivity|unfold YcP,wrap in*;lia]).
right;unfold inside in In;rewrite Ed in In;split;[exact Lo|lia].
Qed.
Definition far_price:N:=190*Yi7+10000.
Lemma prefix_price(d k e:word 64):inside d(w2n k*w2n e) ->15<w2n e ->Ys6(YiE(w2n e))*w2n k<=164*Yi7/\YiE(w2n e)<=300+20*Yi7.
Proof.
intros P Pos;apply Y7k in P;unfold Ys6,step_price,YiE,YUz,Yi7 in*.
split;[|lia];assert(16*w2n k<=w2n k*w2n e)by nia.
assert(20*N.min(w2n e)31104957928*w2n k<=20*(w2n k*w2n e))by nia.
nia.
Qed.
 
Definition far_state(base:env) (m:N) (dst e Lf lo mid right:word 64) (h:N) (l:env) (_:world) (a:N):Prop:=exists i j k:word 64,
l=(strlit "k",ValWord k)::(strlit "j",ValWord j)::(strlit "i",ValWord i)::(strlit "right",ValWord right)::(strlit "mid",ValWord mid)::(strlit "left",ValWord Lf)::base/\
(w2n lo<=w2n i<=w2n mid/\w2n mid<=w2n j<=w2n right) /\(w2n k+w2n mid=w2n i+w2n j/\inside dst(w2n k*w2n e)) /\a<=h+Ys6 m*w2n Lf+step_price m*(w2n k-w2n Lf).
Lemma placed_one m h l a b k:a<=h+Ys6 m*l+step_price m*(k-l) ->l<=k ->b<=a+m+YUz+90 ->b<=h+Ys6 m*l+step_price m*(k+1-l).
Proof. intros A L B;replace(k+1-l)with(k-l+1)by lia;rewrite N.mul_add_distr_l,N.mul_1_r;unfold step_price in*;lia. Qed.
Lemma turn_cost m h l a k:a<=h+Ys6 m*l+step_price m*(k-l) ->l<=k ->a<=h+Ys6 m*k.
Proof.
intros A L;assert(step_price m*(k-l)<=Ys6 m*(k-l))by(apply N.mul_le_mono_r;unfold Ys6;lia).
assert(Ys6 m*k=Ys6 m*l+Ys6 m*(k-l))by(rewrite<-N.mul_add_distr_l;f_equal;lia);lia.
Qed.
Lemma turn_done m h l a b k:a<=h+Ys6 m*l+step_price m*(k-l) ->l<k ->b<=a+10 ->h<=200 ->b<=20+Ys6 m*k.
Proof.
intros A L B Hh;assert(Ys6 m*(k-l)=step_price m*(k-l)+200*(k-l))by(unfold Ys6;lia).
assert(Ys6 m*k=Ys6 m*l+Ys6 m*(k-l))by(rewrite<-N.mul_add_distr_l;f_equal;lia);lia.
Qed.
Ltac far_cost:=match goal with P:inside ?d(w2n ?k*w2n ?e),Pos:15<w2n ?e|- _=>
let U:=fresh in let V:=fresh in destruct(prefix_price d k e P Pos)as[U V];
try match goal with Pd:_<=_+Ys6 _*w2n ?l+step_price _*(w2n k-w2n ?l) |- _=>let Q:=fresh in assert(Q:=turn_cost _ _ _ _ _ Pd ltac:(lia));clear Pd end;unfold after in*;unfold far_price,Yi7,YUz in*;lia end.
Ltac far_placed:=match goal with|- far_state _ _ ?d ?e _ _ _ _ _((_,panSem.Val(Word(?k+_)%w))::(_,panSem.Val(Word ?j'))::(_,panSem.Val(Word ?i'))::_)_ _=>
match goal with P:inside d(w2n k*w2n e),Pos:15<w2n e,In:copied _ _,Ek:w2n k+_=_+_|- _=>
let Q:=fresh in let U:=fresh in assert(Q:=prefix_step d k e P Pos In);assert(U:=add_one k ltac:(unfold half,wrap in*;lia));
try match i' with(?c+_)%w=>up1 c end;try match j' with(?c+_)%w=>up1 c end;
exists i',j',(k+n2w 1)%w;split;[reflexivity|split;[split;lia|split;[rewrite U;split;[lia|exact Q]|rewrite U;eapply placed_one;[eassumption|lia|unfold after,YUz in*;lia]]]]end end.
Ltac far_round:=walk;first[solve[far_cost]|far_placed].
Ltac far_loop base m dst e L lo mid right h:=
apply(Yfk(far_state base m dst e L lo mid right h));
[first[eexists _,_,_;split;[reflexivity|split;[split;split;first[assumption|lia]|split;[split;[first[assumption|lia]|assumption]|first[unfold after in*;lia|rewrite N.sub_diag,N.mul_0_r;unfold after in*;lia]]]]]
|repeat match goal with H:_<=_+Ys6 m*_+step_price m*_|- _=>clear H end;
let i:=fresh "i" in let j:=fresh "j" in let k:=fresh "k" in let Co:=fresh "Paid" in
intros ? ? ? (i&j&k& -> & ((? & ?) & (? & ?)) & (? & ?) &Co);unfold YAn;reduce;split;[far_cost|split]].
Theorem far_goes(n W:word 64) (src:panSem.v 64) (dst e:word 64) (kind:panSem.v 64)w:w2n n<half ->0<w2n W<=half ->15<w2n e ->
goes YkSF 40 YkSC(YAn n W src(ValWord dst) (ValWord e)kind)w 0(fun k=>k<=far_price) (fun _ _ k=>k<=far_price) (fun l _ k=>k<=far_price/\l=YAn n(W*n2w 2)%w(ValWord dst)src(ValWord e)kind) (fun _ _ k=>k<=far_price).
Proof.
intros Small Wide Pos.
unfold YAn,YkSF;cbv beta iota delta[YkSC guestFn_sort_elems Yh panLang.body].
open_step;split;[unfold far_price;numbers;lia|].
apply(Yfk(fun l _ a=>exists L:word 64,l=(strlit "left",ValWord L)::YAn n W src(ValWord dst) (ValWord e)kind/\w2n L<=w2n n/\inside dst(w2n L*w2n e) /\a<=20+Ys6(YiE(w2n e))*w2n L)).
- exists(n2w 0);split;[reflexivity|change(w2n(n2w 0:word 64))with 0;split;[lia|split;[left;reflexivity|numbers;lia]]].
- intros l w1 a(L& -> &Ln&InL&Co);unfold YAn;reduce.
split;[far_cost|split;intro G].
+less_test.
walk.
all:try solve[far_cost].
all:assert(S1:=sum_value L W ltac:(unfold half,wrap in*;lia));assert(S2:=sum_value n W ltac:(unfold half,wrap in*;lia)).
all:try assert(S3:=sum_value(L+W)%w W ltac:(clamps;unfold half,wrap in*;lia)).
all:clamps.
all:match goal with|- goes _ _ _ ?l _ _ _ _ _ _=>lazymatch l with(_::_::_::(_,panSem.Val(Word ?right))::(_,panSem.Val(Word ?mid))::_)=>
assert(O1:w2n L<w2n mid)by lia;assert(O2:w2n mid<=w2n right)by lia;assert(O3:w2n right<=w2n n)by lia;
clear S1 S2;try clear S3;far_loop(YAn n W src(ValWord dst) (ValWord e)kind) (YiE(w2n e))dst e L L mid right(20+60)end end.
all:idtac "A".
all:try(intro G2;apply YkSD in G2;destruct G2 as[G2 G3];rewrite YkS9 in G2,G3 by(unfold half in*;lia);apply N.ltb_lt in G2,G3).
all:lazymatch goal with|- _ ->_=>intros _| |- _=>far_round end.
all:idtac "B".
all:match goal with|- goes _ _ _ ?l _ _ _ _ _ _=>lazymatch l with(_::_::_::(_,panSem.Val(Word ?right))::(_,panSem.Val(Word ?mid))::_)=>
far_loop(YAn n W src(ValWord dst) (ValWord e)kind) (YiE(w2n e))dst e L L mid right(20+60+20)end end.
all:lazymatch goal with|- _<>_ ->_=>intro;less_test;far_round| |- _=>let G4:=fresh in intro G4;apply signed_false in G4;[destruct G4 as[G4|G4];[|exfalso;unfold half in*;lia]|unfold half in*;lia]end.
all:idtac "C".
all:match goal with|- goes _ _ _ ?l _ _ _ _ _ _=>lazymatch l with(_::_::_::(_,panSem.Val(Word ?right))::(_,panSem.Val(Word ?mid))::_)=>
far_loop(YAn n W src(ValWord dst) (ValWord e)kind) (YiE(w2n e))dst e L mid mid right(20+60+20+20)end end.
all:lazymatch goal with|- _<>_ ->_=>intro;less_test;far_round| |- _=>let G4:=fresh in intro G4;apply signed_false in G4;[destruct G4 as[G4|G4];[|exfalso;unfold half in*;lia]|unfold half in*;lia]end.
all:idtac "D".
all:walk.
all:first[solve[far_cost]|match goal with|- exists L0:word 64,(_,panSem.Val(Word ?r))::_=_/\_=>exists r;split;[reflexivity|split;[assumption|]]end;
match goal with Ek:w2n ?k+_=_+_,P:inside ?d(w2n ?k*_) |- inside ?d(w2n ?r*_) /\_=>assert(Er:w2n k=w2n r)by lia;rewrite<-Er;split;[exact P|eapply turn_done;[eassumption|lia|unfold after;lia|lia]]end].
+walk;first[far_cost|reflexivity].
Qed.
End Qdpm.

Module Qdpn.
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
Import Qa4 Qg1 QaE Qat Qc2 QT QN Qit Qp1 QhI QmH QaFJ QaFI QpD QtP QMG QaFK QaFN QaFL Qa6E QxA Qzh QAp QnU QbS QbW QGm QdLH QGy QJ Qvl QU QaP QaFO QaFP Qa6F QaF7 Qi0 Qc7 Qc9 QQ QdLI Qdpm QxB QdO0.
Open Scope N_scope.
Local Opaque evaluate Yi source_work Yvq.
Local Abbreviation spec_ok F:=(@QhI.spec_ok F).
Section Far.
Context {F:Type}.
Theorem widths_far(s:state 64 F)n x(src dst e:word 64)kind:mapped s ->env_is s(YAn n(YTZ x) (ValWord src) (ValWord dst) (ValWord e)kind) ->w2n n<half ->x<=64 ->15<w2n e ->
Qc9.YbL s(Qa6F.Yz1 Qa6F.Ys8) (YLc far_price).
Proof.
intros M En Small Ex Pos r t k E Nt K.
set(R:=far_price).
set(inv:=fun(st:state 64 F)d=>mapped st/\exists y(a b:word 64),y<=64/\env_is st(YAn n(YTZ y) (ValWord a) (ValWord b) (ValWord e)kind) /\d=65-y).
eapply N.le_trans with(m:=QaF7.row_cost Qa6F.Ys8 R(65-x));[|unfold YLc,QaF7.row_cost;nia].
eapply(Ynt YI(fst Qa6F.Ys8) (snd Qa6F.Ys8)inv R);
[|split;[exact M|exists x,src,dst;auto]|exact E|exact Nt|exact K].
intros st d bit res u(Map&y&a&b&Bound&Env& ->)G Nz Fuel Run Good.
destruct(YkSK _ _ G)as[Dw Dn].
assert(Hw:=YkSJ st _(strlit "width")_ Env eq_refl Dw);assert(Hn:=YkSJ st _(strlit "n")_ Env eq_refl Dn).
destruct(N.eq_dec y 64)as[->|Ne].
{ change(YTZ 64)with(n2w 0:word 64)in Hw.
exfalso;apply Good;exact(YbsB(dec_clock st)u n bit res Hw Hn G Nz Run). }
destruct(YaN YI(snd Qa6F.Ys8) (dec_clock st))as(h&Hh).
assert(Map':mapped(dec_clock st))by exact Map.
assert(W0:=YLY F(dec_clock st)).
pose proof(far_goes n(YTZ y) (ValWord a)b e kind {|wm:=memory(dec_clock st);wg:=FLOOKUP(globals(dec_clock st))|} Small(Ybs6 y ltac:(lia))Pos)as Step;cbv zeta in Step.
pose proof(goes_sound _ _ table_ok _ _ _ _ _ _ _ _ _ Map' Env W0 Step res u h Run Good Hh)as Out;rewrite N.add_0_l in Out.
split.
- intros h' Hh';rewrite Hh in Hh';injection Hh' as<-;destruct res as[[]|];cbn[outcome]in Out;try exact Out;try contradiction.
+destruct Out as(l' &w' &_&_&Q);exact Q.
+destruct Out as(w' &_&Q);exact Q.
+destruct Out as(l' &w' &_&_&Q&_);exact Q.
- destruct res as[[]|];cbn[outcome]in Out;try contradiction;try lia.
destruct Out as(l' &w' &E' &_&_& ->).
exists(65-N.succ y);split;[lia|split;[exact(YQ _ _ _ _ Run Map')|]].
exists(N.succ y),b,a;split;[lia|split;[rewrite<-Ybs7;exact E'|reflexivity]].
Qed.
End Far.
Lemma far_loop_price n(p src dst e:word 64)kind tmp aux mark w:w2n n<half ->15<w2n e ->
loop_price(fst Qa6F.Ys8) (snd Qa6F.Ys8)
[(strlit "width",ValWord(n2w 1));(strlit "dst",ValWord dst);(strlit "src",ValWord src);(strlit "aux",aux);(strlit "mark",mark);(strlit "p",ValWord p);(strlit "n",ValWord n);(strlit "esz",ValWord e);(strlit "kind",kind);(strlit "tmp",tmp)]w
(YLc far_price).
Proof.
intros Small Pos G s M En _.
assert(En':env_is s(YAn n(YTZ 0) (ValWord src) (ValWord dst) (ValWord e)kind)).
{ refine(fun x v u A U=>En x v u _ U);revert A;unfold YAn;cbn[assoc].
destruct(YeO x(strlit "width"))as[->|];[exact(fun H=>H)|].
destruct(YeO x(strlit "n"))as[->|];[exact(fun H=>H)|].
destruct(YeO x(strlit "src"))as[->|];[exact(fun H=>H)|].
destruct(YeO x(strlit "dst"))as[->|];[exact(fun H=>H)|].
destruct(YeO x(strlit "esz"))as[->|];[exact(fun H=>H)|].
destruct(YeO x(strlit "kind"))as[->|];[exact(fun H=>H)|discriminate]. }
exact(widths_far(F:=G)s n 0 src dst e kind M En' Small ltac:(discriminate)Pos).
Qed.

Definition far_sort:N:=YLc far_price+YiE Yi7+1000.
Definition sort_need(vs:list(panSem.v 64)):Prop:=match vs with[_;_;panSem.Val(Word e);_;_]=>15<w2n e|_=>True end.
Definition sort_table_full:specs:=[(strlit "heap_mark",Ygo 100);(strlit "alloc",Ygo 100);(strlit "heap_release",Ygo 100);(strlit "bal_sort_gt",Ygo YUz);
(strlit "memcpy",priced(fun vs=>match vs with[_;_;panSem.Val(Word n)]=>YiE(w2n n)|_=>0 end)copied)].
Lemma sort_table_full_ok F:@specs_ok F sort_table_full.
Proof.
unfold sort_table_full;tables;[exact(YkS0 F)|exact(Y0w F)|exact(YkS1 F)| |exact(Y9Q F)].
refine(Yy1 F(strlit "bal_sort_gt")_ _ _ _ _(YkSB(F:=F)));vm_compute;reflexivity.
Qed.
Definition loop_env(width dst src aux mark:panSem.v 64) (p n e:word 64) (kind tmp:panSem.v 64):env:=
[(strlit "width",width);(strlit "dst",dst);(strlit "src",src);(strlit "aux",aux);(strlit "mark",mark);(strlit "p",ValWord p);(strlit "n",ValWord n);(strlit "esz",ValWord e);(strlit "kind",kind);(strlit "tmp",tmp)].
Ltac free_loop:=match goal with|- goes _ _ _(_::_::_::?base)_ _ _ _ _ _=>apply(Yfk(fun l _ _=>exists i j k,l=(strlit "k",ValWord k)::(strlit "j",ValWord j)::(strlit "i",ValWord i)::base));
[eexists _,_,_;reflexivity|let i:=fresh "i" in let j:=fresh "j" in let k:=fresh "k" in intros ? ? ? (i&j&k& ->);reduce;split;[exact I|split;intro]]end.
Theorem sort_spec F:spec_ok F(strlit "sort_elems") (fun vs w kx kr=>sort_need vs/\priced(fun _=>far_sort) (fun _ _=>True)vs w kx kr).
Proof.
eapply(body_ok F sort_table_full 40 _ _ _(Yh guestFn_sort_elems));[exact(sort_table_full_ok F)|found|reflexivity|].
intros vs w kx kr Sh[Pos[Hx Hr]].
destruct vs as[|[[p]|?|? ?] [|[[n]|?|? ?] [|[[e]|?|? ?] [|kind[|tmp[|? ?]]]]]];try discriminate Sh;cbn[sort_need]in Pos.
assert(Fs:exists C,C=YLc far_price)by(eexists;reflexivity);destruct Fs as(C&EC).
assert(Hc:forall c,YiE c<=YiE Yi7)by(intro c;unfold YiE;lia).
unfold far_sort in Hx,Hr;rewrite<-EC in Hx,Hr.
unfold sort_table_full,guestFn_sort_elems.
walk;try solve[apply Hx;unfold after;lia|apply Hr;[unfold after;lia|exact I]].
destruct(N.lt_ge_cases(w2n n)half)as[Small|Large].
- apply(YkPO C(fun l _=>exists(x:word 64)y z,l=loop_env(ValWord x)y z(panSem.Val(Word w1)) (panSem.Val(Word w0))p n e kind tmp)).
+rewrite EC;apply far_loop_price;assumption.
+intros h Hk;apply Hx;unfold after in*;lia.
+eexists _,_,_;reflexivity.
+intros l w2 b(x&y&z& ->).
unfold loop_env;reduce;split;[exact I|split;intro G].
*walk.
match goal with|- goes _ _ _(_::?base)_ _ _ _ _ _=>apply(Yfk(fun l _ _=>exists L,l=(strlit "left",ValWord L)::base));[eexists;reflexivity|intros ? ? ? (L& ->);reduce;split;[exact I|split;intro]]end.
-- walk.
all:free_loop.
all:walk;try solve[eexists _,_,_;reflexivity].
all:idtac "m1".
all:free_loop.
all:walk;try solve[eexists _,_,_;reflexivity].
all:idtac "m2".
all:free_loop.
all:walk;try solve[eexists _,_,_;reflexivity].
all:idtac "m3".
all:eexists;reflexivity.
-- walk;eexists _,_,_;reflexivity.
*walk;repeat match goal with H:_<=YiE ?c|- _=>lazymatch c with Yi7=>fail|_=>pose proof(Hc c);revert H end end;intros.
all:first[apply Hx|apply Hr;[|exact I]];unfold after in*;lia.
- apply(Yfk(fun l _ a=>l=loop_env(ValWord(n2w 1)) (ValWord w1) (ValWord p) (ValWord w1) (ValWord w0)p n e kind tmp/\a<=800)).
+split;[reflexivity|unfold after;lia].
+intros l w2 a(-> &Co);unfold loop_env;reduce;split;[apply Hx;unfold after;lia|split;intro G].
*exfalso;apply Yvp in G;rewrite YkSA in G by(assumption||(change(w2n(n2w 1:word 64))with 1;unfold half;lia));discriminate G.
*walk;repeat match goal with H:_<=YiE ?c|- _=>lazymatch c with Yi7=>fail|_=>pose proof(Hc c);revert H end end;intros.
all:first[apply Hx|apply Hr;[|exact I]];unfold after in*;lia.
Qed.
Definition skeys_price:N:=YXv+far_sort+100.
Theorem sorted_keys_spec F:spec_ok F(strlit "sorted_keys32") (priced(fun _=>skeys_price) (fun _=>key_rows)).
Proof.
eapply(body_ok F[(strlit "htab_keys",_);(strlit "sort_elems",_)]20 _ _ _(Yh guestFn_sorted_keys32));[tables;[exact(Ykrj F)|exact(sort_spec F)]|found|reflexivity|].
intros vs w kx kr Sh[Hx Hr].
destruct vs as[|[[t]|?|? ?] [|tmp[|? ?]]];try discriminate Sh;clear Sh.
unfold guestFn_sorted_keys32;walk;try solve[apply Hx;unfold skeys_price,after;lia].
- exact(eq_refl:(15?=32)=Lt).
- apply Hr;[unfold skeys_price,after;lia|assumption].
Qed.
End Qdpn.

Module Qdpo.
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
Import Qa4 Qg1 QaE Qat Qc2 QT QN Qit Qp1 QhI QmH QaFJ QaFI QpD QtP QMG QaFK QaFN QaFL Qa6E QxA Qzh QAp QnU QbS QbW QGm QdLH QGy QJ Qvl QU QaP QaFO QaFP Qa6F QaF7 Qi0 Qc7 Qc9 QQ QdLI Qdpm QxB QdO0.
Open Scope N_scope.
Import Qdpn QdLI.
Local Opaque evaluate Yi source_work Yvq.
Local Abbreviation spec_ok F:=(@QhI.spec_ok F).
 
Definition sort_by(vs:list(panSem.v 64)):N:=match vs with
| [_;panSem.Val(Word n);panSem.Val(Word e);_;_]=>(if w2n n<?half then N.min(YLc far_price)(YLc(YTt(YiE(w2n e))(w2n n)))else 0)+YiE(w2n n*w2n e)+1000
|_=>0 end.
Lemma near_loop_price n(p src dst e:word 64)kind tmp aux mark w:w2n n<half ->15<w2n e ->
loop_price(fst Qa6F.Ys8) (snd Qa6F.Ys8)
[(strlit "width",ValWord(n2w 1));(strlit "dst",ValWord dst);(strlit "src",ValWord src);(strlit "aux",aux);(strlit "mark",mark);(strlit "p",ValWord p);(strlit "n",ValWord n);(strlit "esz",ValWord e);(strlit "kind",kind);(strlit "tmp",tmp)]w
(N.min(YLc far_price)(YLc(YTt(YiE(w2n e))(w2n n)))).
Proof.
intros Small Pos G s M En _.
assert(En':env_is s(YAn n(YTZ 0) (ValWord src) (ValWord dst) (ValWord e)kind)).
{ refine(fun x v u A U=>En x v u _ U);revert A;unfold YAn;cbn[assoc].
destruct(YeO x(strlit "width"))as[->|];[exact(fun H=>H)|].
destruct(YeO x(strlit "n"))as[->|];[exact(fun H=>H)|].
destruct(YeO x(strlit "src"))as[->|];[exact(fun H=>H)|].
destruct(YeO x(strlit "dst"))as[->|];[exact(fun H=>H)|].
destruct(YeO x(strlit "esz"))as[->|];[exact(fun H=>H)|].
destruct(YeO x(strlit "kind"))as[->|];[exact(fun H=>H)|discriminate]. }
intros r t k E Nt K.
pose proof(widths_far(F:=G)s n 0 src dst e kind M En' Small ltac:(discriminate)Pos r t k E Nt K)as A.
pose proof(YkSL(F:=G)s n 0(ValWord src) (ValWord dst) (ValWord e)kind M En' Small ltac:(discriminate)r t k E Nt K)as B.
change(YkSE(ValWord e))with(YiE(w2n e))in B;exact(N.min_glb _ _ _ A B).
Qed.
Ltac free_loop:=match goal with|- goes _ _ _(_::_::_::?base)_ _ _ _ _ _=>apply(Yfk(fun l _ _=>exists i j k,l=(strlit "k",ValWord k)::(strlit "j",ValWord j)::(strlit "i",ValWord i)::base));
[eexists _,_,_;reflexivity|let i:=fresh "i" in let j:=fresh "j" in let k:=fresh "k" in intros ? ? ? (i&j&k& ->);reduce;split;[exact I|split;intro]]end.
Theorem sort_sized_spec F:spec_ok F(strlit "sort_elems") (fun vs w kx kr=>sort_need vs/\priced sort_by(fun _ _=>True)vs w kx kr).
Proof.
eapply(body_ok F sort_table_full 40 _ _ _(Yh guestFn_sort_elems));[exact(sort_table_full_ok F)|found|reflexivity|].
intros vs w kx kr Sh[Pos[Hx Hr]].
destruct vs as[|[[p]|?|? ?] [|[[n]|?|? ?] [|[[e]|?|? ?] [|kind[|tmp[|? ?]]]]]];try discriminate Sh;cbn[sort_need]in Pos.
cbn[sort_by]in Hx,Hr.
assert(Hc:YiE(w2n(n*e)%w)<=YiE(w2n n*w2n e)).
{ assert(w2n(n*e)%w<=w2n n*w2n e)by(rewrite<-(n2w_w2n n),<-(n2w_w2n e),word_mul_n2w,!w2n_n2w,!(N.mod_small _ _(w2n_lt _));apply N.Div0.mod_le);unfold YiE;lia. }
set(L0:=if w2n n<?half then _ else 0)in Hx,Hr;set(Cp:=YiE(w2n n*w2n e))in*.
assert(EC:w2n n<half ->L0=N.min(YLc far_price)(YLc(YTt(YiE(w2n e))(w2n n))))by(intro Sm;unfold L0;rewrite(proj2(N.ltb_lt _ _)Sm);reflexivity).
clearbody L0 Cp.
unfold sort_table_full,guestFn_sort_elems.
walk;try solve[apply Hx;unfold after;lia|apply Hr;[unfold after;lia|exact I]].
destruct(N.lt_ge_cases(w2n n)half)as[Small|Large].
- apply(YkPO L0(fun l _=>exists(x:word 64)y z,l=loop_env(ValWord x)y z(panSem.Val(Word w1)) (panSem.Val(Word w0))p n e kind tmp)).
+rewrite(EC Small);apply near_loop_price;assumption.
+intros h Hk;apply Hx;unfold after in*;lia.
+eexists _,_,_;reflexivity.
+intros l w2 b(x&y&z& ->).
unfold loop_env;reduce;split;[exact I|split;intro G].
*walk.
match goal with|- goes _ _ _(_::?base)_ _ _ _ _ _=>apply(Yfk(fun l _ _=>exists L,l=(strlit "left",ValWord L)::base));[eexists;reflexivity|intros ? ? ? (L& ->);reduce;split;[exact I|split;intro]]end.
-- walk.
all:free_loop.
all:walk;try solve[eexists _,_,_;reflexivity].
all:idtac "m1".
all:free_loop.
all:walk;try solve[eexists _,_,_;reflexivity].
all:idtac "m2".
all:free_loop.
all:walk;try solve[eexists _,_,_;reflexivity].
all:idtac "m3".
all:eexists;reflexivity.
-- walk;eexists _,_,_;reflexivity.
*walk;repeat match goal with H:_<=YiE(w2n(n*e)%w) |- _=>apply(fun G=>N.le_trans _ _ _ G Hc)in H end.
all:first[apply Hx|apply Hr;[|exact I]];unfold after in*;lia.
- apply(Yfk(fun l _ a=>l=loop_env(ValWord(n2w 1)) (ValWord w1) (ValWord p) (ValWord w1) (ValWord w0)p n e kind tmp/\a<=800)).
+split;[reflexivity|unfold after;lia].
+intros l w2 a(-> &Co);unfold loop_env;reduce;split;[apply Hx;unfold after;lia|split;intro G].
*exfalso;apply Yvp in G;rewrite YkSA in G by(assumption||(change(w2n(n2w 1:word 64))with 1;unfold half;lia));discriminate G.
*walk;repeat match goal with H:_<=YiE(w2n(n*e)%w) |- _=>apply(fun G=>N.le_trans _ _ _ G Hc)in H end.
all:first[apply Hx|apply Hr;[|exact I]];unfold after in*;lia.
Qed.
Lemma sort_by_far vs:sort_by vs<=far_sort.
Proof.
destruct vs as[|p[|[[n]|?|? ?] [|[[e]|?|? ?] [|kd[|tm[|? ?]]]]]];try(unfold sort_by;apply N.le_0_l);cbn[sort_by].
unfold far_sort;assert(YiE(w2n n*w2n e)<=YiE Yi7)by(unfold YiE;lia).
destruct(_<?_);lia.
Qed.
 
Lemma sort_by_forty p n kd tm:sort_by[p;ValWord n;ValWord(n2w 40);kd;tm]<=60000+300000*w2n n/\(half<=w2n n ->sort_by[p;ValWord n;ValWord(n2w 40);kd;tm]<=YiE Yi7+1000).
Proof.
unfold panSem.ValWord;cbn[sort_by];change(w2n(n2w 40:word 64))with 40.
assert(C40:YiE 40=1100)by(vm_compute;reflexivity).
assert(Cn:YiE(w2n n*40)<=300+800*w2n n)by(unfold YiE;lia).
split;[|intro Big;rewrite(proj2(N.ltb_ge _ _)Big);assert(YiE(w2n n*40)<=YiE Yi7)by(unfold YiE;lia);lia].
destruct(_<?_);[|lia];rewrite C40.
assert(W:YLc(YTt 1100(w2n n))<=50000+240000*w2n n).
{ unfold YLc,QaF7.row_cost,YTt,Ys6,step_price,YUz.
assert(S:YI(Qa6F.Yz1 Qa6F.Ys8)<=20)by(vm_compute;discriminate).
generalize dependent(YI(Qa6F.Yz1 Qa6F.Ys8));intros c S;lia. }
lia.
Qed.
End Qdpo.

Module Qdpp.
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
Import Qc9 Qa4 Qg1 QU QaE Qc7 Qat Qc2 QT QN QQ Qit Qp1 QhI QmH QxA Qzh QAp QnU QbS QbW QdLH QkJ Qdpm QdO0 QxB Qdpn QdO2 Qaa QJ Qdpo QdXc.
Open Scope N_scope.
Local Opaque evaluate Yi source_work Yvq.
Local Abbreviation spec_ok F:=(@QhI.spec_ok F).
 
Definition item_rate:N:=20000.
Definition slot_rate:N:=650000000000.
Definition list_rate:N:=slot_rate+100.
Definition account_rate:N:=slot_rate+200.
Definition account_base:N:=2200000000000000.
Definition account_cap:N:=account_base+account_rate*(YcP+10000).
Definition account_out(d:word 64) (v:panSem.v 64) (k:N):Prop:=match v with panSem.Val(Word c)=>w2n d<YcP/\1<=w2n c/\w2n d+w2n c<=YcP+50/\k<=account_base+account_rate*w2n c|_=>False end.
Definition far_sort_cost:N:=384768330220924.
Lemma far_sort_literal:far_sort=far_sort_cost.
Proof. vm_compute;reflexivity. Qed.
Lemma sort_by_far_cost vs:sort_by vs<=far_sort_cost.
Proof. rewrite<-far_sort_literal;apply sort_by_far. Qed.
Lemma copy_affine n:YiE n<=300+20*n.
Proof. unfold YiE;lia. Qed.
Lemma string_affine n:YsC n<=800+20*n.
Proof. unfold YsC;lia. Qed.
Lemma string_cap n:YsC n<=800+20*31104957928.
Proof. unfold YsC,Yi7;lia. Qed.
Import QdXh.
Definition read_limit:N:=3495251.
 
Definition member_spec:spec:=fun _ w kx kr=>(forall k,k<=get_price ->kx k) /\forall v w' k,k<=YlF8 ->kr v w' k.
Definition quick_members {F}(root:prog 64)(start:state 64 F):Prop:=forall s t v k,reached root start(Yh guestFn_htab_has)s ->
evaluate(Yh guestFn_htab_has,s)=(Some(panSem.Return v),t) ->source_work YI(Yh guestFn_htab_has)s=Some k ->k<=YlF8.
Lemma member_spec_ok F root(start:state 64 F):quick_members root start ->QdXg.spec_ok root start(strlit "htab_has")member_spec.
Proof.
intros Quick ps body sh Eq s w vs kx kr At M W L Sh(X&Y)r t k E Nt K.
assert(D:option_map(fun d=>fst(snd d))(FLOOKUP Yi(strlit "htab_has"))=Some(Yh guestFn_htab_has))by(vm_compute;reflexivity).
pose proof D as D2;rewrite Eq in D2;cbn in D2;injection D2 as ->.
pose proof(Ykrl F ps _ sh Eq s w vs(fun k0=>k0<=get_price)(fun _ _ k0=>k0<=get_price)M W L Sh ltac:(split;[intros k0 H;exact H|intros v0 w0 k0 H _;exact H])r t k E Nt K)as G.
destruct r as[[]|];try exact(X k G).
destruct G as(w1&Wt&Le);exists w1;split;[exact Wt|apply Y;exact(Quick s t _ k At E K)].
Qed.
Definition local_rows:=YlFX read_limit.

Definition read_fee:N:=1255862677210.
Lemma get_low F:@QhI.spec_ok F(strlit "htab_get") (Ygo read_fee).
Proof.
assert(D:exists ps sh,FLOOKUP Yi(strlit "htab_get")=Some(ps,(Yh guestFn_htab_get,sh)))by(do 2 eexists;vm_compute;reflexivity).
destruct D as(ps&sh&D);eapply Yy1;[exact D|].
exact(@QdMa.YLt F _ _ _ _ _ D QXb.Ykhr).
Qed.
Definition encode_table:specs:=[
(strlit "rlp_encode_bytes",priced(fun vs=>match vs with[_;_;panSem.Val(Word n)]=>YsC(w2n n)|_=>0 end)YOQ);
(strlit "rlp_encode_word",priced(fun _=>380) (fun vs v=>written 1 9(YFY vs)v));
(strlit "rlp_put_u256",priced(fun _=>YkS7) (fun vs v=>written 1 41(YFY vs)v));
(strlit "rlp_list_header_len",priced(fun _=>128) (fun _=>YGY 1 9));
(strlit "rlp_encode_list_header",priced(fun _=>390) (fun vs v=>written 1 9(YFY vs)v));
(strlit "memcpy",priced(fun vs=>match vs with[_;_;panSem.Val(Word n)]=>YiE(w2n n)|_=>0 end)copied);
(strlit "heap_mark",Ygo 100);(strlit "heap_release",Ygo 100);
(strlit "sorted_keys32",priced(fun _=>skeys_price) (fun _=>key_rows));
(strlit "htab_keys",priced(fun _=>YXv) (fun _=>local_rows));
(strlit "htab_get",Ygo read_fee);(strlit "htab_has",member_spec);
(strlit "u256_from_be",priced YY6(fun _ _=>True));
(strlit "sort_elems",fun vs w kx kr=>sort_need vs/\priced sort_by(fun _ _=>True)vs w kx kr)].
Lemma encode_table_ok F root(start:state 64 F):
YlFV root start(Yh guestFn_htab_keys)local_rows ->quick_members root start ->
QdXg.specs_ok root start encode_table.
Proof.
intros R Quick;unfold encode_table;repeat refine(QdXg.specs_cons root start _ _ _ _ _).
all:try exact(QdXg.specs_nil root start).
all:try exact(YlFY root start _ R).
all:try exact(member_spec_ok F root start Quick).
all:refine(QdXg.lift_spec root start _ _ _).
exact(YkRx F). exact(YkRs F). exact(YkS8 F). exact(YkRn F). exact(YkRt F). exact(Y9Q F).
exact(YkS0 F). exact(YkS1 F). exact(sorted_keys_spec F). exact(get_low F). exact(YkS2 F). exact(sort_sized_spec F).
Qed.
 
Definition near(x:word 64):Prop:=w2n x<=YcP+100.
Lemma small_add(x:word 64)k:w2n x<=YcP+1000 ->k<=1000 ->w2n(x+n2w k)%w=w2n x+k.
Proof. intros H K;rewrite sum_value;rewrite Y3a;unfold wrap,YcP in*;lia. Qed.
Lemma cursor_add(x y:word 64):w2n x<=YcP+1000 ->w2n y<=YcP+1000 ->w2n(x+y)%w=w2n x+w2n y.
Proof. intros H K;apply sum_value;unfold wrap,YcP in*;lia. Qed.
 
Lemma close_list(b c h:word 64):w2n b<YcP ->1<=w2n h<=9 ->w2n b+9<=w2n c ->w2n c<=YcP+1000 ->
let l:=(c-(b+n2w 9))%w in inside(b+h)%w(w2n l) ->
w2n l=w2n c-w2n b-9/\w2n(b+(h+l))%w=w2n b+w2n h+(w2n c-w2n b-9) /\w2n(b+(h+l))%w<=YcP+9.
Proof.
intros B H L C l In;assert(E9:=small_add b 9 ltac:(unfold YcP in*;lia)ltac:(lia)).
assert(El:w2n l=w2n c-w2n b-9)by(unfold l;rewrite sub_value;rewrite E9;lia).
assert(Eh:w2n(b+h)%w=w2n b+w2n h)by(apply cursor_add;unfold YcP in*;lia).
assert(Es:w2n(h+l)%w=w2n h+w2n l)by(apply cursor_add;unfold YcP in*;lia).
assert(Et:w2n(b+(h+l))%w=w2n b+(w2n h+w2n l))by(rewrite<-Es;apply sum_value;rewrite Es;unfold wrap,YcP in*;lia).
split;[exact El|split;[rewrite Et,El;lia|]].
rewrite Et;destruct In as[Z|[_ Hi]];[rewrite Z;lia|rewrite Eh in Hi;lia].
Qed.
Lemma pair_shape(v:panSem.v 64):shape_of v=Comb[One;One] ->exists a b:word 64,v=panSem.RStruct[panSem.Val(Word a);panSem.Val(Word b)].
Proof.
intro H;destruct v as[?|l|? ?];try discriminate H;cbn[shape_of]in H;injection H as H.
destruct l as[|x[|y[|? ?]]];try discriminate H;cbn[List.map MAP]in H;injection H as Hx Hy.
destruct x as[[a]|?|? ?];try discriminate Hx;destruct y as[[b]|?|? ?];try discriminate Hy;exists a,b;reflexivity.
Qed.
Ltac opened:=match goal with
|H:shape_of ?v=Comb[One;One] |- _=>is_var v;apply pair_shape in H;destruct H as(? & ? & ->)
|H:local_rows ?v,G:shape_of ?v=_|- _=>is_var v;clear G;destruct v as[|?l|];try contradiction
|H:local_rows(panSem.RStruct ?l) |- _=>is_var l;destruct l as[|[[?a]| |] [|[[?b]| |] [|? ?]]];try contradiction;change(w2n b<=read_limit)in H
|H:key_rows ?v,G:shape_of ?v=_|- _=>is_var v;clear G;destruct v as[|?l|];try contradiction
|H:key_rows(panSem.RStruct ?l) |- _=>is_var l;destruct l as[|[[?a]| |] [|[[?b]| |] [|? ?]]];try contradiction;change(few b)in H end.
Ltac picked:=match goal with|- context[EL 0(?x::?l)]=>change(EL 0(x::l))with x;cbv beta iota| |- context[EL 1(?x::?y::?l)]=>change(EL 1(x::y::l))with y;cbv beta iota end.
Ltac wstep:=first[exact I|picked|match goal with|- member_spec _ _ _ _=>unfold member_spec;cbv beta iota end|progress intros|progress opened|progress values|shifts|unknown|open_step|match goal with|- _/\ _=>split end].
Ltac wwalk:=repeat wstep.
Lemma skeys_literal:skeys_price=388768330221024.
Proof. unfold skeys_price;rewrite far_sort_literal;reflexivity. Qed.
Ltac plain:=repeat match goal with
|H:written _ _ _ ?v|- _=>is_var v;unfold written,YFY in H;destruct H as(? &_)
|H:written _ _ _ _|- _=>unfold written,YFY,YGY,panSem.ValWord in H;destruct H as(? & ? & ?)
|H:YGY _ _ _|- _=>unfold YGY,panSem.ValWord in H;destruct H as(? & ?)
|H:YOQ _ _|- _=>unfold YOQ in H;destruct H as(? & ? & ? & ? & ?)
|H:_<=YsC ?x|- _=>pose proof(N.le_trans _ _ _ H(string_cap x));apply(fun G=>N.le_trans _ _ _ G(string_affine x))in H
|H:_<=sort_by ?x|- _=>apply(fun G=>N.le_trans _ _ _ G(sort_by_far_cost x))in H
|H:_<=YiE ?x|- _=>apply(fun G=>N.le_trans _ _ _ G(copy_affine x))in H end.
Ltac numerals:=rewrite ?skeys_literal in*;unfold after,account_cap,account_base,account_rate,list_rate,slot_rate,item_rate,YkS7,get_price,read_fee,YXv,far_sort_cost,YcP in*.
Ltac paid Hx:=apply Hx;plain;numerals;lia.
Lemma steps_20:YsC(w2n(n2w 20:word 64))=1200.
Proof. vm_compute;reflexivity. Qed.
Lemma be_steps_32 x:YY6[x;ValWord(n2w 32)]=7400.
Proof. vm_compute;reflexivity. Qed.
 
Fixpoint whiles(p:prog 64):list(prog 64):=match p with While _ _=>[p]|Seq a b=>whiles a++whiles b|If _ a b=>whiles a++whiles b|Dec _ _ _ q=>whiles q|DecCall _ _ _ _ q=>whiles q|_=>[]end.
Definition loop_at k p:=nth k(whiles p)panLang.Skip.
Definition inner k p:=match p with While _ q=>loop_at k q|_=>panLang.Skip end.
Definition account_loop k:=loop_at k(Yh guestFn_bal_encode_account).
Ltac show_loop:=cbv beta iota zeta delta[account_loop inner loop_at whiles List.app List.nth guestFn_bal_encode_account Yh panLang.body].
Ltac sums:=repeat match goal with
| |- context[w2n(?x+n2w ?k)%w]=>rewrite(small_add x k)by(sums;unfold YcP in*;lia)
| |- context[w2n(?x+?y)%w]=>rewrite(cursor_add x y)by(sums;unfold YcP in*;lia)end.
Ltac payload:=repeat match goal with H:_<=300+20*w2n(?c-(?b+n2w 9))%w|- _=>
let E:=fresh "Lp" in assert(E:w2n(c-(b+n2w 9))%w=w2n c-(w2n b+9))by(rewrite sub_value;sums;lia);rewrite E in H;clear E;
try match c with(_+_)%w=>let E2:=fresh "Lc" in eassert(E2:w2n c=_)by(sums;reflexivity);rewrite E2 in H;clear E2 end end.
Ltac closing b c h In:=let L1:=fresh "Len" in let L2:=fresh "New" in let L3:=fresh "Top" in
destruct(close_list b c h ltac:(assumption)ltac:(lia)ltac:(sums;lia)ltac:(sums;unfold YcP in*;lia)In)as(L1&L2&L3);
try match c with(_+_)%w=>let E:=fresh "Sum" in eassert(E:w2n c=_)by(sums;reflexivity);rewrite E in L2 end.
Ltac norm:=repeat match goal with
|H:w2n(?x+n2w ?k)%w<_|- _=>rewrite(small_add x k)in H by(sums;unfold YcP in*;lia)
|H:w2n(?x+?y)%w<_|- _=>rewrite(cursor_add x y)in H by(sums;unfold YcP in*;lia)end.
Ltac norm_sum:=repeat match goal with H:?A<=YcP+_|- _=>match A with
|context[w2n(?x+n2w ?k)%w]=>rewrite(small_add x k)in H by(sums;unfold YcP in*;lia)
|context[w2n(?x+?y)%w]=>rewrite(cursor_add x y)in H by(sums;unfold YcP in*;lia)end end.
Ltac close_one:=norm;norm_sum;match goal with In:copied[panSem.Val(Word(?b+?h)%w);_;panSem.Val(Word(?c-_)%w)]_|- _=>unfold copied in In;closing b c h In;clear In end;
match goal with N:w2n ?x=_+_+_,T:w2n ?x<=YcP+9|- _=>generalize dependent x;intros end;try payload.
End Qdpp.

Module Qdpq.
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
Import QN QT QU Qc5 Qgv QZ QaK QaZ QaB Qay QaG QqY Qbc QbL Q6F QcK QfU Qa0 Q5d QY Qak QcX QQ7 QdR Qah Qad Qae QaO Qaq Qf0 QFT Qtv QatS QVJ QVX QW2 Qawc QsC QVQ.
Import alignment.
Import Qas Qcp Qte Q6G QIw QZD Qkk QlP QeP Qfi Qa5 QHQ QgP Qjx.

Import Qf0 QsC QSQ QvF QFT Qtv QyP Qej Qbf Q4i QatN Qasz QbQ Qgb Qio Qfj Qdz Qmn Qnq Qlb Qdj QfK QBa QdM QaH QarI Qaf QbO QG QgV Qi9 QBI Q0Y Qawa.

Import QiH.

Import QN QT QU QY QZ Qae QQ Qad Qac QaG QaK QaZ Qaw QaB Qfu Qhw QJ QaO Qaq Qb2 Quz QWv QF2 QcN QXl QpT QcC QqY QVJ Qawb QVQ QVX Q0I.
Import SourceSemantics.
Import extra.
Import QiH QcK QF2 Qhw QaB QqY QWv Quz.

Import Qfj Qawf Qoh Qib Qdo QaS QpK Qte.



Import Q7Q.

Import Qat QaE QwI Qnv QeX QbS Qmk QgM QgT QaD Qn8 Qa6 Qap QdI QiZ Ql6 Qgs Qlw QiG Qm4 QuW Qw4 Qec QoT QyD QKT QNA Qa1 Qeg Q9E QaB8 QyE QkV Q23 QaBC Q4J QjO Qlp Q2O QaB7 Qy7 Qc9 Qo0 QfB QaCb Q0E QxG Q2V QIX Q2F Qjc Q3Z QKe Q3P Q5A Q5B Q6N QLe Q1F Ql1 QZc QY7 QaCM QmX Qlj QaC6 QaCQ Q5N QJn QaBs Q5C QaZw QaZx QaCR Qxy Q7o QaCU QaCa QaCZ QabC Qab1 QabD QTc QabF QaCc QabG Q7O Qsp Q9N QabE QabH QTi QO0 Quy Qoe QR4 QRt QSd QvH QSe Qys QLq Qgf QeT QPj QRX QSI QsT QSf QTf QaI QTb QgD QaA Qbb QQc QTq QSV QB7 Qab2 QWa Qab3 QabA QabB QabI QaCd QaCh QaZz QXI QabJ QabK QaBo Q8z Qwd QA6 QN0 QYL Q4g QV3 QCJ QabL QfL Ql2 Qawg QawZ QaC8 QaCF QIH QLY QaCK QaCL QQM QaCf QW0 QawY QabM QawV QVG QVH QTE QV2 QWm QWb QoX QDq QW9 Qbj Q86 QawU Qaxa QcC QaQ.

Import Qag QcD QaP QbJ Qfl QdT Qdd Qbi QcU Qlf Qai QbH QgS QfW Qco Qaa QlC Qml Qmm QlE Qih Qjn Qdp QiO QhN Qmj QlV Qms Qg0 Qku QlO Qmu Qmv Ql0 QdA Qm9 Qn9 Qv6 Qbo QlA Qvy QrM QfV Qaxb QPP.

Import Qpv.

Import Q7C QaEd QaE5 QJC QBv.

Import Base.
Import Qll QjK Qsx QLF QPL QUK QU1 QRL Qdu Qfd QarJ QaV QcS QR6 QUq QT2 QVq QXo QaDh QQk QOF Qnu QfI QfF Qeu Qax QaE1 Qao Qck QFJ QOI QaY QbE Qaxc QBv Qpv Qaxb.

Import Parameters SourceSemantics.
Import list.
Import finite_map alist.
Import Qaxd Qab Qsk Q1d QeG QAy QbX Qbu ProtectedGlobal.
Import QdY Qaqg Qam QcI Qa2b QaE2 Q3f QaE3 QaER Qqu QaES Qa0L QaET QbD QrJ Qaxa.


Import QsP Qa7 QmW QjW Qhu QZy QZK Qbv Qzo Qe6 QaN QaL Qzr QbF Qfc QlH QoV Qpq Qaxe Qjw Qeu QhV.

Import Qaxf QdL.
Import list.

Import Qaxg.

Import Qbl Qax QJ QdXn QdXo QdXc QdXd QdXe QhI Qdpp QgP.
Open Scope N_scope.
Local Opaque evaluate Yi.


Import QauV Qkp Qzz Qhv Qdf QG Qfd Qas QyQ QdV Qb6Q Qb6P Qb6Z Qx5 Qje QQ QfF QeG.

Import QdD8 Qaxh QdD3 QdD4 QdD5 QdD6 QdZ QaD Qvz Qxd Ql0 QdA Qjw Qaxe QarR QdD7 QdGf.

Import QpT Quz QF2 QrJ QnQ QdGg Qpq Qww QBv QCX Qtv Qf0 QFT QiH QW2 QVJ QVQ QVX Qpv QPP Qaq.

Import QdGi QdGj QdGk QdGm QgB QlW Qds Qaw QaP.

Import QdGn QdGo Qac Qoe Qii Qa7j Qgb QcC Qfi Qit Qae Qad.


Import QdGp QPr QVT Qhw QgB.

Import QdGq Ql8.

Import QdGr QdGs.

Local Ltac member:=apply Yk62;vm_compute;reflexivity.
Local Ltac tidy:=lazymatch goal with|-triple _ _ _ _ _ _ _ _ _ ?E _ _ _=>let E':=eval vm_compute in E in change E with E' end.
Local Ltac bodies f:=let b:=eval hnf in(Yh f)in change(Yh f)with b.
Import QdXl QdXj QdXm QdXk QdXf.
 
Definition YlkX(p:prog 64):=match p with DecCall x _ f _(Seq(If _(panLang.Return(panLang.Const _))_) (Dec y _ _ _))=>bool_decide(x=strlit "leaf" /\ f=strlit "htab_find_leaf" /\ y=strlit "klen")|_=>false end.
Definition YlkY(f:funname):=(List.existsb(fun k=>bool_decide(f=k))(List.map strlit["htab_keys";"sorted_keys32"]) || (YlFR f&&negb(bool_decide(f=strlit "htab_has"))))%bool.
Lemma YlkZ:List.forallb(YaG YlkX YlkY)(functions guestAst)=true.
Proof. vm_compute;reflexivity. Qed.
Definition Ylka {F}(s:state 64 F):Prop:=forall v t k,evaluate(Yh guestFn_htab_has,s)=(Some(panSem.Return v),t) ->
source_work YI(Yh guestFn_htab_has)s=Some k ->k<=YlF8.
Lemma Ylkb {F}(s0 s:state 64 F)hp r tab:mapped s0 ->mapped s ->memory s=memory s0 ->YaP s0 hp r ->Yau r=32 ->
Qas.Yx r=tab ->Ya s(strlit "t")tab ->Ylka s.
Proof.
intros M0 M Mem Row B<- L v t k E W.
pose proof(YlFL s0 hp r {|wm:=memory s0;wg:=fun x=>FLOOKUP(globals s)x|} M0 eq_refl Row B F s M(conj Mem(fun x=>eq_refl)))as(nodes&root&live&tag&S0&S40&S56&Tree).
destruct(YlF9 root)as(p&Price&Lp);refine(N.le_trans _ _ _ _ Lp).
exact(YlF7 s t _ nodes root live tag 32 _ k p M L S0 S40 S56 Tree ltac:(vm_compute;reflexivity)Price E W).
Qed.
Lemma quick_call {F}(s:state 64 F)hp r tab key ls b rt:mapped s ->YaP s hp r ->Yau r=32 ->
Qas.Yx r=tab ->lookup_code(code s)(strlit "htab_has")[ValWord tab;key]=Some(b,(ls,rt)) ->
forall u,reached b(set_locals ls(dec_clock s)) (Yh guestFn_htab_has)u ->Ylka u.
Proof.
intros M Row B Et Look u Path.
assert(D:FLOOKUP Yi(strlit "htab_has")=Some([(strlit "t",One);(strlit "key",One)],(Yh guestFn_htab_has,One)))by(vm_compute;reflexivity).
unfold lookup_code in Look;rewrite(proj1 M),D in Look;destruct(_&&_)%bool in Look;[|discriminate Look];injection Look as<- <- <-.
set(e:=set_locals _ _)in Path.
assert(Me:mapped e)by exact M.
destruct(Ya2 _ _ _ _ Path)as[(_& <-)|(q&y&C&Tail)].
- refine(Ylkb s e hp r tab M Me eq_refl Row B Et _);unfold Ya,e;cbn[locals set_locals];vm_compute;reflexivity.
- clearbody e;exfalso.
let k:=eval hnf in(Yh guestFn_htab_has)in change(Yh guestFn_htab_has)with k in C.
inversion C;subst.
+lazymatch goal with En:QJ.entry_call _ _ _ _ ?ls0 _|- _=>
pose proof(YaT _ _ YlkZ _(set_locals ls0(dec_clock e))_ _(proj1 Me) (Yeq _ _ YlkZ _ _ _ _ _ _(proj1 Me)En ltac:(vm_compute;reflexivity))Tail)as Bad;vm_compute in Bad;discriminate Bad end.
+match type of Tail with reached ?a ?st _ _=>pose proof(YaT YlkX YlkY YlkZ a st _ _ ltac:(match goal with B:evaluate _=(Some(panSem.Return _),_)|-_=>exact(proj1(YQ _ _ _ _ B Me))end)ltac:(vm_compute;reflexivity)Tail)as Bad;vm_compute in Bad;discriminate Bad end.
Qed.
End Qdpq.

Module Qdpr.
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
Import QN QT QU Qc5 Qgv QZ QaK QaZ QaB Qay QaG QqY Qbc QbL Q6F QcK QfU Qa0 Q5d QY Qak QcX QQ7 QdR Qah Qad Qae QaO Qaq Qf0 QFT Qtv QatS QVJ QVX QW2 Qawc QsC QVQ.
Import alignment.
Import Qas Qcp Qte Q6G QIw QZD Qkk QlP QeP Qfi Qa5 QHQ QgP Qjx.

Import Qf0 QsC QSQ QvF QFT Qtv QyP Qej Qbf Q4i QatN Qasz QbQ Qgb Qio Qfj Qdz Qmn Qnq Qlb Qdj QfK QBa QdM QaH QarI Qaf QbO QG QgV Qi9 QBI Q0Y Qawa.

Import QiH.

Import QN QT QU QY QZ Qae QQ Qad Qac QaG QaK QaZ Qaw QaB Qfu Qhw QJ QaO Qaq Qb2 Quz QWv QF2 QcN QXl QpT QcC QqY QVJ Qawb QVQ QVX Q0I.
Import SourceSemantics.
Import extra.
Import QiH QcK QF2 Qhw QaB QqY QWv Quz.

Import Qfj Qawf Qoh Qib Qdo QaS QpK Qte.



Import Q7Q.

Import Qat QaE QwI Qnv QeX QbS Qmk QgM QgT QaD Qn8 Qa6 Qap QdI QiZ Ql6 Qgs Qlw QiG Qm4 QuW Qw4 Qec QoT QyD QKT QNA Qa1 Qeg Q9E QaB8 QyE QkV Q23 QaBC Q4J QjO Qlp Q2O QaB7 Qy7 Qc9 Qo0 QfB QaCb Q0E QxG Q2V QIX Q2F Qjc Q3Z QKe Q3P Q5A Q5B Q6N QLe Q1F Ql1 QZc QY7 QaCM QmX Qlj QaC6 QaCQ Q5N QJn QaBs Q5C QaZw QaZx QaCR Qxy Q7o QaCU QaCa QaCZ QabC Qab1 QabD QTc QabF QaCc QabG Q7O Qsp Q9N QabE QabH QTi QO0 Quy Qoe QR4 QRt QSd QvH QSe Qys QLq Qgf QeT QPj QRX QSI QsT QSf QTf QaI QTb QgD QaA Qbb QQc QTq QSV QB7 Qab2 QWa Qab3 QabA QabB QabI QaCd QaCh QaZz QXI QabJ QabK QaBo Q8z Qwd QA6 QN0 QYL Q4g QV3 QCJ QabL QfL Ql2 Qawg QawZ QaC8 QaCF QIH QLY QaCK QaCL QQM QaCf QW0 QawY QabM QawV QVG QVH QTE QV2 QWm QWb QoX QDq QW9 Qbj Q86 QawU Qaxa QcC QaQ.

Import Qag QcD QaP QbJ Qfl QdT Qdd Qbi QcU Qlf Qai QbH QgS QfW Qco Qaa QlC Qml Qmm QlE Qih Qjn Qdp QiO QhN Qmj QlV Qms Qg0 Qku QlO Qmu Qmv Ql0 QdA Qm9 Qn9 Qv6 Qbo QlA Qvy QrM QfV Qaxb QPP.

Import Qpv.

Import Q7C QaEd QaE5 QJC QBv.

Import Base.
Import Qll QjK Qsx QLF QPL QUK QU1 QRL Qdu Qfd QarJ QaV QcS QR6 QUq QT2 QVq QXo QaDh QQk QOF Qnu QfI QfF Qeu Qax QaE1 Qao Qck QFJ QOI QaY QbE Qaxc QBv Qpv Qaxb.

Import Parameters SourceSemantics.
Import list.
Import finite_map alist.
Import Qaxd Qab Qsk Q1d QeG QAy QbX Qbu ProtectedGlobal.
Import QdY Qaqg Qam QcI Qa2b QaE2 Q3f QaE3 QaER Qqu QaES Qa0L QaET QbD QrJ Qaxa.


Import QsP Qa7 QmW QjW Qhu QZy QZK Qbv Qzo Qe6 QaN QaL Qzr QbF Qfc QlH QoV Qpq Qaxe Qjw Qeu QhV.

Import Qaxf QdL.
Import list.

Import Qaxg.

Import Qdpq.
Open Scope N_scope.
Local Opaque evaluate Yi.


Import QauV Qkp Qzz Qhv Qdf QG Qfd Qas QyQ QdV Qb6Q Qb6P Qb6Z Qx5 Qje QQ QfF QeG.

Import QdD8 Qaxh QdD3 QdD4 QdD5 QdD6 QdZ QaD Qvz Qxd Ql0 QdA Qjw Qaxe QarR QdD7 QdGf.

Import QpT Quz QF2 QrJ QnQ QdGg Qpq Qww QBv QCX Qtv Qf0 QFT QiH QW2 QVJ QVQ QVX Qpv QPP Qaq.

Import QdGi QdGj QdGk QdGm QgB QlW Qds Qaw QaP.

Import QdGn QdGo Qac Qoe Qii Qa7j Qgb QcC Qfi Qit Qae Qad.


Import QdGp QPr QVT Qhw QgB.

Import QdGq Ql8.

Import QdGr QdGs.

Ltac member:=apply Yk62;vm_compute;reflexivity.
Ltac tidy:=lazymatch goal with|-triple _ _ _ _ _ _ _ _ _ ?E _ _ _=>let E':=eval vm_compute in E in change E with E' end.
Ltac bodies f:=let b:=eval hnf in(Yh f)in change(Yh f)with b.
Import Qax Qbl QdXf QdXj QdXk QdLp QdXY QdXb.
Section Encoding.
Context {F:Type}(X Y:word 64->N->Prop)(s1:state 64 F)(hp acc:word 64)(rows:word 64->table_instance->Prop)(R:word 64->N->Prop)(out:word 64)(Q:word 64->table_instance->Prop)
(parts:word 64->N->Prop)(records:word 64->Prop)(zones:YAi).
Hypothesis Rd:Yrr X s1 hp acc rows R out Q.
Hypothesis Wc:YCY X Y s1 hp acc rows R Q parts records zones.
Hypothesis M1:mapped s1.
Context(d0:word 64).



Local Abbreviation enc:=(encoding s1 hp R out records zones).
Local Abbreviation Sem:=(sem s1 hp rows R out Q records zones d0).
Local Abbreviation Den:=(den s1 hp rows R Q records d0).
Local Abbreviation Calls:=(calls s1 hp rows R out Q records zones d0).
Local Abbreviation Account:=(account rows Q records).
Local Abbreviation Islist:=(Yk63 s1 R records).


Local Abbreviation Triple:=(triple s1 hp rows R out Q records zones d0).


Local Abbreviation VisitCall:=(on_call s1 hp rows R out Q records zones d0(Yh guestFn_htab_has)Ylka).

Local Abbreviation keys:=(Yh guestFn_htab_has).
Local Abbreviation Visit:=(visit s1 hp rows R out Q records zones d0 keys Ylka).
Lemma follow_seq a b(s t:state 64 F):
mapped s ->excludes_site YlkX YlkY a=true ->reached(Seq a b)s keys t ->
exists u,evaluate(a,s)=(None,u) /\reached b u keys t.
Proof.
intros M A Rch;destruct(Ya2 _ _ _ _ Rch)as[(Bad&_)|(q&u&C&Tail)];[discriminate Bad|].
inversion C;subst;[pose proof(YaT _ _ YlkZ _ _ _ _(proj1 M)A Tail)as Bad;discriminate Bad|eexists;split;eassumption].
Qed.
Definition write_end q hl N:=Assign Local q(Op asm.Add[Var Local q;Var Local hl;N]):prog 64.
Lemma Ylkc E hl q c k N rest:List.In(q,c)(drop hl E) ->high c=Some k ->k<=4000 ->q<>hl ->stable hl N ->
Visit((q,Hi 31)::drop q(drop hl E))rest ->
Visit E(DecCall hl One(strlit "rlp_list_header_len")[N](moved hl q N(Seq(write_end q hl N)rest))).
Proof.
intros Iq Hk K Ne St Next s S t Rch;pose proof(proj1(proj1 S))as M.
destruct(Ya2 _ _ _ _ Rch)as[(Bad&_)|(pp&ss&C&Tail)];[discriminate Bad|].
inversion C;subst.
- match goal with A:QJ.entry_call _ _ _ ?b ?ls _|-_=>
pose proof(Yeq _ _ YlkZ _ _ _ _ _ _(proj1 M)A eq_refl)as Off;
pose proof(YaT _ _ YlkZ b(set_locals ls(dec_clock s))_ _(proj1 M)Off Tail)as Bad;discriminate Bad end.
- match goal with A:QJ.entry_call _ _ _ _ _ _,B:evaluate _=(Some(panSem.Return _),_)|-_=>
destruct A as(vs&Args&Look&_);rename B into Body end.
pose proof(YQ _ _ _ _ Body M)as Mz.
unfold moved,write_end in Tail.
match type of Tail with reached(Seq ?a ?b)?st _ _=>destruct(follow_seq a b st _ Mz eq_refl Tail)as(u1&Run1&Rem1)end.
match type of Run1 with evaluate(_,?st)=_=>pose proof(YQ _ st _ _ Run1 Mz)as Mx end.
match type of Rem1 with reached(Seq ?a ?b)?st _ _=>destruct(follow_seq a b st _ Mx eq_refl Rem1)as(u2&Run2&Rem2)end.
match type of Rem2 with reached(Seq ?a ?b)?st _ _=>destruct(follow_seq a b st _(YQ _ _ _ _ Run2 Mx)eq_refl Rem2)as(u3&Run3&Rem3)end.
refine(Next u3 _ t Rem3).
match type of Run1 with evaluate(_,?st)=_=>assert(Sub:evaluate(moved hl q N(Seq(write_end q hl N)panLang.Skip),st)=(None,u3))by
(unfold moved,write_end;rewrite evaluate_eqn;cbn[evaluate_body];rewrite fix_clock_evaluate,Run1;
rewrite evaluate_eqn;cbn[evaluate_body];rewrite fix_clock_evaluate,Run2;
rewrite evaluate_eqn;cbn[evaluate_body];rewrite fix_clock_evaluate,Run3;rewrite evaluate_eqn;reflexivity)end.
match type of Body with evaluate(?b,set_locals ?ls _)=(Some(panSem.Return ?v),?z)=>destruct(Yk7U s1 hp rows R out Q records zones d0 E[N]s vs b ls _ v z S Args Look Body)as(Ez&h&H&Ho&_);
pose proof(Yk6H s1 hp rows R out Q records zones d0 E s z hl v None h Ez H Ho I eq_refl)as S1 end.
cbn[bind]in S1.
cbn[extra.OPT_MMAP]in Args;destruct(eval s N)as[x|]eqn:Ex in Args;[|discriminate Args];injection Args as<-.
match type of Body with evaluate(?b,set_locals ?ls _)=(Some(panSem.Return ?v),?z)=>destruct(Yk7M s x b ls _ M Look)as(n& ->)end.
enter M Look "rlp_list_header_len" [(strlit "payload_len",One)](Yh guestFn_rlp_list_header_len)One.
match type of Body with evaluate(_,?u0)=(Some(panSem.Return ?v),?z)=>destruct(Yk5z u0 z n v M eq_refl Body)as(w& -> &W9)end.
refine(proj1(Yk7T s1 hp rows R out Q records zones d0 E hl q c k N(Seq(write_end q hl N)panLang.Skip)_(fun _=>True)_ u3 None w n Iq Hk K Ne _ S1 _ W9 _ _(or_introl eq_refl)Sub)eq_refl).
+apply Yk7X;apply t_skip.
+unfold Ya;rewrite look;destruct(decide _)as[_|Bad];[reflexivity|exfalso;exact(Bad eq_refl)].
+rewrite<-Ex;apply St;intros y Ny;rewrite look;destruct(decide _)as[X0|_];[exfalso;exact(Ny(eq_sym X0))|reflexivity].
+intros s' L;apply St;intros y _;rewrite L;reflexivity.
Qed.
End Encoding.
End Qdpr.

Module Qdps.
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
Import QN QT QU Qc5 Qgv QZ QaK QaZ QaB Qay QaG QqY Qbc QbL Q6F QcK QfU Qa0 Q5d QY Qak QcX QQ7 QdR Qah Qad Qae QaO Qaq Qf0 QFT Qtv QatS QVJ QVX QW2 Qawc QsC QVQ.
Import alignment.
Import Qas Qcp Qte Q6G QIw QZD Qkk QlP QeP Qfi Qa5 QHQ QgP Qjx.

Import Qf0 QsC QSQ QvF QFT Qtv QyP Qej Qbf Q4i QatN Qasz QbQ Qgb Qio Qfj Qdz Qmn Qnq Qlb Qdj QfK QBa QdM QaH QarI Qaf QbO QG QgV Qi9 QBI Q0Y Qawa.

Import QiH.

Import QN QT QU QY QZ Qae QQ Qad Qac QaG QaK QaZ Qaw QaB Qfu Qhw QJ QaO Qaq Qb2 Quz QWv QF2 QcN QXl QpT QcC QqY QVJ Qawb QVQ QVX Q0I.
Import SourceSemantics.
Import extra.
Import QiH QcK QF2 Qhw QaB QqY QWv Quz.

Import Qfj Qawf Qoh Qib Qdo QaS QpK Qte.



Import Q7Q.

Import Qat QaE QwI Qnv QeX QbS Qmk QgM QgT QaD Qn8 Qa6 Qap QdI QiZ Ql6 Qgs Qlw QiG Qm4 QuW Qw4 Qec QoT QyD QKT QNA Qa1 Qeg Q9E QaB8 QyE QkV Q23 QaBC Q4J QjO Qlp Q2O QaB7 Qy7 Qc9 Qo0 QfB QaCb Q0E QxG Q2V QIX Q2F Qjc Q3Z QKe Q3P Q5A Q5B Q6N QLe Q1F Ql1 QZc QY7 QaCM QmX Qlj QaC6 QaCQ Q5N QJn QaBs Q5C QaZw QaZx QaCR Qxy Q7o QaCU QaCa QaCZ QabC Qab1 QabD QTc QabF QaCc QabG Q7O Qsp Q9N QabE QabH QTi QO0 Quy Qoe QR4 QRt QSd QvH QSe Qys QLq Qgf QeT QPj QRX QSI QsT QSf QTf QaI QTb QgD QaA Qbb QQc QTq QSV QB7 Qab2 QWa Qab3 QabA QabB QabI QaCd QaCh QaZz QXI QabJ QabK QaBo Q8z Qwd QA6 QN0 QYL Q4g QV3 QCJ QabL QfL Ql2 Qawg QawZ QaC8 QaCF QIH QLY QaCK QaCL QQM QaCf QW0 QawY QabM QawV QVG QVH QTE QV2 QWm QWb QoX QDq QW9 Qbj Q86 QawU Qaxa QcC QaQ.

Import Qag QcD QaP QbJ Qfl QdT Qdd Qbi QcU Qlf Qai QbH QgS QfW Qco Qaa QlC Qml Qmm QlE Qih Qjn Qdp QiO QhN Qmj QlV Qms Qg0 Qku QlO Qmu Qmv Ql0 QdA Qm9 Qn9 Qv6 Qbo QlA Qvy QrM QfV Qaxb QPP.

Import Qpv.

Import Q7C QaEd QaE5 QJC QBv.

Import Base.
Import Qll QjK Qsx QLF QPL QUK QU1 QRL Qdu Qfd QarJ QaV QcS QR6 QUq QT2 QVq QXo QaDh QQk QOF Qnu QfI QfF Qeu Qax QaE1 Qao Qck QFJ QOI QaY QbE Qaxc QBv Qpv Qaxb.

Import Parameters SourceSemantics.
Import list.
Import finite_map alist.
Import Qaxd Qab Qsk Q1d QeG QAy QbX Qbu ProtectedGlobal.
Import QdY Qaqg Qam QcI Qa2b QaE2 Q3f QaE3 QaER Qqu QaES Qa0L QaET QbD QrJ Qaxa.


Import QsP Qa7 QmW QjW Qhu QZy QZK Qbv Qzo Qe6 QaN QaL Qzr QbF Qfc QlH QoV Qpq Qaxe Qjw Qeu QhV.

Import Qaxf QdL.
Import list.

Import Qaxg.

Import Qbl Qax QJ QdXn QdXo QdXc QdXd QdXe QhI Qdpp QgP Qdpq Qdpr.
Open Scope N_scope.
Local Opaque evaluate Yi.


Import QauV Qkp Qzz Qhv Qdf QG Qfd Qas QyQ QdV Qb6Q Qb6P Qb6Z Qx5 Qje QQ QfF QeG.

Import QdD8 Qaxh QdD3 QdD4 QdD5 QdD6 QdZ QaD Qvz Qxd Ql0 QdA Qjw Qaxe QarR QdD7 QdGf.

Import QpT Quz QF2 QrJ QnQ QdGg Qpq Qww QBv QCX Qtv Qf0 QFT QiH QW2 QVJ QVQ QVX Qpv QPP Qaq.

Import QdGi QdGj QdGk QdGm QgB QlW Qds Qaw QaP.

Import QdGn QdGo Qac Qoe Qii Qa7j Qgb QcC Qfi Qit Qae Qad.


Import QdGp QPr QVT Qhw QgB.

Import QdGq Ql8.

Import QdGr QdGs.

Ltac member:=apply Yk62;vm_compute;reflexivity.
Ltac tidy:=lazymatch goal with|-triple _ _ _ _ _ _ _ _ _ ?E _ _ _=>let E':=eval vm_compute in E in change E with E' end.
Ltac bodies f:=let b:=eval hnf in(Yh f)in change(Yh f)with b.
Import QdXl QdXj QdXm QdXk QdXf.
Section Encoding.
Context {F:Type}(X Y:word 64->N->Prop)(s1:state 64 F)(hp acc:word 64)(rows:word 64->table_instance->Prop)(R:word 64->N->Prop)(out:word 64)(Q:word 64->table_instance->Prop)
(parts:word 64->N->Prop)(records:word 64->Prop)(zones:YAi).
Hypothesis Rd:Yrr X s1 hp acc rows R out Q.
Hypothesis Wc:YCY X Y s1 hp acc rows R Q parts records zones.
Hypothesis M1:mapped s1.
Context(d0:word 64).



Local Abbreviation enc:=(encoding s1 hp R out records zones).
Local Abbreviation Sem:=(sem s1 hp rows R out Q records zones d0).
Local Abbreviation Den:=(den s1 hp rows R Q records d0).
Local Abbreviation Calls:=(calls s1 hp rows R out Q records zones d0).
Local Abbreviation Account:=(account rows Q records).
Local Abbreviation Islist:=(Yk63 s1 R records).


Local Abbreviation Triple:=(triple s1 hp rows R out Q records zones d0).
Local Abbreviation Spared:=(spared s1 hp R out records zones).


Local Abbreviation Holds:=(holds s1 hp rows R Q records d0).
Local Ltac plus_nine:=eapply(d_plus s1 hp rows R out Q records zones d0);[member|reflexivity|reflexivity|reflexivity].
Local Ltac dec T:=eapply(t_dec s1 hp rows R out Q records zones d0);[T|reflexivity|tidy].
Local Ltac dec0:=eapply(t_dec0 s1 hp rows R out Q records zones d0);tidy.
Local Ltac bind_with T:=eapply(t_bind s1 hp rows R out Q records zones d0);[T|reflexivity|tidy].
Local Ltac seq T:=eapply(t_seq s1 hp rows R out Q records zones d0);[T|tidy].
Local Ltac add_width:=seq ltac:(eapply(t_set s1 hp rows R out Q records zones d0);[eapply(d_step s1 hp rows R out Q records zones d0);[member|reflexivity|member]|reflexivity]).
Local Ltac set0:=seq ltac:(eapply(t_set0 s1 hp rows R out Q records zones d0)).
Local Ltac set_nine:=seq ltac:(eapply(t_set s1 hp rows R out Q records zones d0);[plus_nine|reflexivity]).
Local Ltac put_with T:=seq ltac:(eapply(Yk6I s1 hp rows R out Q records zones d0);[T|reflexivity]).
Local Ltac put_word_cell:=eapply(Yk70 s1 hp rows R out Q records zones d0);[member|reflexivity|vm_compute;discriminate|apply Yk6a].
Local Ltac u256_at:=eapply(Yk72 s1 hp rows R out Q records zones d0);[member|reflexivity|vm_compute;discriminate].
Local Ltac close:=eapply(Yk7V s1 hp rows R out Q records zones d0);[member|reflexivity|vm_compute;discriminate|discriminate|apply Yk7O;discriminate|eapply(Yk7X s1 hp rows R out Q records zones d0);tidy].
Local Ltac known:=first[exact Rd|exact Wc|exact M1|member].
Local Ltac loop I:=eapply(t_loop s1 hp rows R out Q records zones d0 _ I);[vm_compute;reflexivity|vm_compute;reflexivity|vm_compute;reflexivity| | |].
Local Ltac next_index:=eapply(t_set0 s1 hp rows R out Q records zones d0).
Local Ltac inside:=vm_compute;reflexivity.
Local Ltac YciZ k:=dec ltac:(eapply(d_list _ _ s1 hp acc rows R out Q _ records zones)with(kind:=k);known).
Local Ltac dat:=dec ltac:(eapply d_dat;known).
Local Ltac cnt:=dec ltac:(eapply d_cnt;known).
Local Ltac sort_list:=seq ltac:(eapply t_call;eapply Yk7H;known).
Local Ltac add_step:=add_width.
 
Definition base:env:=[(strlit "dst",Dst);(strlit "ad",Acct);(strlit "p",Hi 31);(strlit "mark",Mark)].
Definition with_q:env:=(strlit "q",Hi 40)::base.

Local Ltac vt:=lazymatch goal with|-visit _ _ _ _ _ _ _ _ _ _ _ ?E _=>let E':=eval vm_compute in E in change E with E' end.
Local Ltac vd T:=eapply(YlFf s1 hp rows R out Q records zones d0(Yh guestFn_htab_has)Ylka YlkX YlkY eq_refl YlkZ);[inside|T|reflexivity|vt].
Local Ltac vb U T:=eapply(YlFg s1 hp rows R out Q records zones d0(Yh guestFn_htab_has)Ylka YlkX YlkY eq_refl YlkZ);[inside|U|T|reflexivity|vt].
Local Ltac vignore:=eapply(YlFd s1 hp rows R out Q records zones d0(Yh guestFn_htab_has)Ylka YlkX YlkY eq_refl YlkZ);inside.
Lemma has_on E x a:List.In(x,Stor)E ->on_call s1 hp rows R out Q records zones d0(Yh guestFn_htab_has)Ylka E(strlit "htab_has")[Var Local x;a].
Proof.
intros In s b ls rt S(vs&Args&Look&_)u Path;pose proof S as(En&h&H&Ho);destruct(Ho x _ In)as(xv&Lx& (p&r&Hr& ->));pose proof(proj1 En)as M.
cbn[extra.OPT_MMAP]in Args;change(eval s(Var Local x))with(FLOOKUP(locals s)x)in Args;rewrite Lx in Args;destruct(eval s a)as[tv|]in Args;[|discriminate Args];injection Args as<-.
pose proof(proj1(proj1(proj1(proj1 Rd)))p r Hr)as(_&_& (B32&Row&_) &_).
refine(quick_call s hp r _ tv ls b rt M _ B32 eq_refl Look u Path).
refine(Yep s1 s hp r Row(Yk5Y s1 hp R out records zones M1 s En)(proj1(proj2 En))_).
intros c k a0 Seg C;exact(kept_region s1 hp R out records zones s c k a0 En(Yk52 X Y s1 hp acc rows R out Q parts records zones Rd Wc p r c k Hr Seg)(YiI s1 hp r c k Row Seg)C).
Qed.
Lemma Ylkd I:List.In(strlit "sc",Stor)I ->visit s1 hp rows R out Q records zones d0(Yh guestFn_htab_has)Ylka I Yk7d.
Proof.
intro In;unfold Yk7d.
eapply(YlFg s1 hp rows R out Q records zones d0(Yh guestFn_htab_has)Ylka YlkX YlkY eq_refl YlkZ);[inside|apply has_on;exact In|apply Yk6r|reflexivity|].
eapply(avoid s1 hp rows R out Q records zones d0(Yh guestFn_htab_has)Ylka YlkX YlkY eq_refl YlkZ);inside.
Qed.
Lemma Ylke E I rest:withinb I E=true ->List.In(strlit "rk",Keys 32)I ->List.In(strlit "sc",Stor)I ->drop(strlit "kept")I=I ->drop(strlit "i")I=I ->drop(strlit "hasw")I=I ->
excludes_site YlkX YlkY rest=true ->
visit s1 hp rows R out Q records zones d0(Yh guestFn_htab_has)Ylka E(Dec(strlit "kept")One(panLang.Const(n2w 0))(Seq(Assign Local(strlit "i")(panLang.Const(n2w 0)))(Seq(While Yk7b Yk7d)rest))).
Proof.
intros Wi Ik Is Dk Di Dh Off s S0 t Path;pose proof(Yk6F s1 hp rows R out Q records zones d0 I E s Wi S0)as S.
assert(Hit:YlkX(Yh guestFn_htab_has)=true)by(vm_compute;reflexivity).
destruct(Ya2 _ _ _ _ Path)as[(Eq&_)|(q&u&C&T1)];[rewrite<-Eq in Hit;discriminate Hit|].
inversion C;subst;clear C Path;match goal with Ev:eval s _=Some _|- _=>cbn[eval]in Ev;injection Ev as<- end.
pose proof(Yk69 s1 hp rows R out Q records zones d0 I s(strlit "kept")(ValWord(n2w 0))S)as S1;rewrite Dk in S1.
pose proof(Yk69 s1 hp rows R out Q records zones d0 I _(strlit "i")(ValWord(n2w 0))S1)as S2;rewrite Di in S2.
destruct(Yk6f s1 hp rows R out Q records zones d0 I s _ _ S Ik)as(kv&h&Lr&_& (o&n& -> &_)).
assert(C0:counting s1 hp rows R out Q records zones d0 I(set_var(strlit "i")(ValWord(n2w 0))(set_var(strlit "kept")(ValWord(n2w 0))s))).
{ split;[exact S2|exists o,n,(n2w 0),(n2w 0);unfold Ya;looks;split;[exact Lr|split;[reflexivity|split;[reflexivity|change(w2n(n2w 0:word 64))with 0;lia]]]]. }
destruct(Ya2 _ _ _ _ T1)as[(Eq&_)|(q1&u1&C1&T2)];[rewrite<-Eq in Hit;discriminate Hit|].
inversion C1;subst;clear C1 T1.
{ pose proof(YaT _ _ YlkZ(Assign Local(strlit "i")(panLang.Const(n2w 0)))_ _ _(proj1(proj1(proj1 S1)))eq_refl T2)as Bad;congruence. }
match goal with A:evaluate(Assign _ _ _,_)=(None,_)|-_=>destruct(YHx _ _ _ _ A)as(v&Ev& ->);cbn[eval]in Ev;injection Ev as<-;clear A end.
set(e:=set_var(strlit "i")_ _)in*;clearbody e.
destruct(Ya2 _ _ _ _ T2)as[(Eq&_)|(q2&u2&C2&T3)];[rewrite<-Eq in Hit;discriminate Hit|].
inversion C2;subst;clear C2 T2.
2:{ match goal with Run:evaluate _=(None,_)|-_=>pose proof(YQ _ _ _ _ Run(proj1(proj1(proj1 C0))))as M end.
pose proof(YaT _ _ YlkZ _ _ _ _(proj1 M)Off T3)as Bad;congruence. }
rename u2 into e;clear S S0 S1 S2 Lr s.
remember(clock e)as fuel eqn:Hf;revert e Hf C0 T3.
induction fuel as[fuel IH]using(well_founded_induction N.lt_wf_0);intros s ->S Tail.
assert(Sd:counting s1 hp rows R out Q records zones d0 I(dec_clock s))by(destruct S as(Sx&Rx);split;[exact(Yk67 s1 hp rows R out Q records zones d0 I s(dec_clock s)eq_refl eq_refl eq_refl Sx)|exact Rx]).
destruct(Ya2 _ _ _ _ Tail)as[(Eq&_)|(q&u&C&Rest)];[rewrite<-Eq in Hit;discriminate Hit|].
inversion C;subst;[exact(Ylkd I Is _(proj1 Sd)_ Rest)|].
match goal with Run:evaluate _=(?r,?z),Alt:?r=None \/_|-_=>
pose proof(evaluate_clock _ _ _ _ Run)as Le;change(clock z<=clock s-1)in Le;
pose proof(YfQ Yk7d eq_refl _ _ _ Run)as Fl;
destruct Alt as[->| ->];[|contradiction Fl];
refine(IH(clock z)ltac:(lia)z eq_refl _ Rest);
match goal with G:eval s Yk7b=Some _,Nz:_<>n2w 0|-_=>exact(Yk7g s1 hp rows R out Q records zones d0 I(dec_clock s)z _ Ik Dk Di Dh Sd G Nz Run)end end.
Qed.
Theorem Ylkf:visit s1 hp rows R out Q records zones d0(Yh guestFn_htab_has)Ylka[(strlit "dst",Dst);(strlit "ad",Acct)](Yh guestFn_bal_encode_account).
Proof.
bodies guestFn_bal_encode_account.
vd plus_nine.
vb ltac:(vignore)ltac:(eapply(Yk71 s1 hp rows R out Q records zones d0);[member|reflexivity|vm_compute;discriminate|apply Yk6b]).
eapply(YlFe s1 hp rows R out Q records zones d0(Yh guestFn_htab_has)Ylka YlkX YlkY eq_refl YlkZ);[inside|inside|eapply(t_set s1 hp rows R out Q records zones d0);[eapply(d_step s1 hp rows R out Q records zones d0);[member|reflexivity|member]|reflexivity]|vt].
vb ltac:(vignore)ltac:(apply(Yk74 s1 hp rows R out Q records zones d0)).
vd ltac:(eapply d_stor;known).
vb ltac:(vignore)ltac:(eapply Yk7L;known).
vd plus_nine.
eapply(YlFh s1 hp rows R out Q records zones d0(Yh guestFn_htab_has)Ylka YlkX YlkY eq_refl YlkZ);[inside|vt].
eapply(YlFi s1 hp rows R out Q records zones d0(Yh guestFn_htab_has)Ylka YlkX YlkY eq_refl YlkZ _((strlit "sc",Stor)::with_q));[inside|inside|inside|inside|inside| | |].
{  
dec0.
bind_with ltac:(eapply Yk6t;known).
dec ltac:(eapply d_got;known).
cnt.
dat.
sort_list.
dec plus_nine.
bind_with ltac:(apply Yk6o).
put_with u256_at.
add_width.
dec plus_nine.
dec0.
loop((strlit "sc",Stor)::(strlit "r",Hi 31)::(strlit "cs",Hi 40)::with_q).
{ dec0. dec plus_nine. put_with put_word_cell. add_width. put_with u256_at. add_width. close. next_index. }
{ inside. }
close. close. next_index. }
{ inside. }

eapply(Ylkc s1 hp rows R out Q records zones d0);[member|reflexivity|vm_compute;discriminate|discriminate|apply Yk7O;discriminate|vt].
vd ltac:(eapply Yk7Z;known).
vb ltac:(vignore)ltac:(eapply Yk7C;known).
eapply(Ylke _((strlit "rk",Keys 32)::(strlit "sc",Stor)::base));[inside|member|member|inside|inside|inside|inside].
Qed.
End Encoding.
End Qdps.

Module Qdpt.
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
Import QN QT QU Qc5 Qgv QZ QaK QaZ QaB Qay QaG QqY Qbc QbL Q6F QcK QfU Qa0 Q5d QY Qak QcX QQ7 QdR Qah Qad Qae QaO Qaq Qf0 QFT Qtv QatS QVJ QVX QW2 Qawc QsC QVQ.
Import alignment.
Import Qas Qcp Qte Q6G QIw QZD Qkk QlP QeP Qfi Qa5 QHQ QgP Qjx.

Import Qf0 QsC QSQ QvF QFT Qtv QyP Qej Qbf Q4i QatN Qasz QbQ Qgb Qio Qfj Qdz Qmn Qnq Qlb Qdj QfK QBa QdM QaH QarI Qaf QbO QG QgV Qi9 QBI Q0Y Qawa.

Import QiH.

Import QN QT QU QY QZ Qae QQ Qad Qac QaG QaK QaZ Qaw QaB Qfu Qhw QJ QaO Qaq Qb2 Quz QWv QF2 QcN QXl QpT QcC QqY QVJ Qawb QVQ QVX Q0I.
Import SourceSemantics.
Import extra.
Import QiH QcK QF2 Qhw QaB QqY QWv Quz.

Import Qfj Qawf Qoh Qib Qdo QaS QpK Qte.



Import Q7Q.

Import Qat QaE QwI Qnv QeX QbS Qmk QgM QgT QaD Qn8 Qa6 Qap QdI QiZ Ql6 Qgs Qlw QiG Qm4 QuW Qw4 Qec QoT QyD QKT QNA Qa1 Qeg Q9E QaB8 QyE QkV Q23 QaBC Q4J QjO Qlp Q2O QaB7 Qy7 Qc9 Qo0 QfB QaCb Q0E QxG Q2V QIX Q2F Qjc Q3Z QKe Q3P Q5A Q5B Q6N QLe Q1F Ql1 QZc QY7 QaCM QmX Qlj QaC6 QaCQ Q5N QJn QaBs Q5C QaZw QaZx QaCR Qxy Q7o QaCU QaCa QaCZ QabC Qab1 QabD QTc QabF QaCc QabG Q7O Qsp Q9N QabE QabH QTi QO0 Quy Qoe QR4 QRt QSd QvH QSe Qys QLq Qgf QeT QPj QRX QSI QsT QSf QTf QaI QTb QgD QaA Qbb QQc QTq QSV QB7 Qab2 QWa Qab3 QabA QabB QabI QaCd QaCh QaZz QXI QabJ QabK QaBo Q8z Qwd QA6 QN0 QYL Q4g QV3 QCJ QabL QfL Ql2 Qawg QawZ QaC8 QaCF QIH QLY QaCK QaCL QQM QaCf QW0 QawY QabM QawV QVG QVH QTE QV2 QWm QWb QoX QDq QW9 Qbj Q86 QawU Qaxa QcC QaQ.

Import Qag QcD QaP QbJ Qfl QdT Qdd Qbi QcU Qlf Qai QbH QgS QfW Qco Qaa QlC Qml Qmm QlE Qih Qjn Qdp QiO QhN Qmj QlV Qms Qg0 Qku QlO Qmu Qmv Ql0 QdA Qm9 Qn9 Qv6 Qbo QlA Qvy QrM QfV Qaxb QPP.

Import Qpv.

Import Q7C QaEd QaE5 QJC QBv.

Import Base.
Import Qll QjK Qsx QLF QPL QUK QU1 QRL Qdu Qfd QarJ QaV QcS QR6 QUq QT2 QVq QXo QaDh QQk QOF Qnu QfI QfF Qeu Qax QaE1 Qao Qck QFJ QOI QaY QbE Qaxc QBv Qpv Qaxb.

Import Parameters SourceSemantics.
Import list.
Import finite_map alist.
Import Qaxd Qab Qsk Q1d QeG QAy QbX Qbu ProtectedGlobal.
Import QdY Qaqg Qam QcI Qa2b QaE2 Q3f QaE3 QaER Qqu QaES Qa0L QaET QbD QrJ Qaxa.


Import QsP Qa7 QmW QjW Qhu QZy QZK Qbv Qzo Qe6 QaN QaL Qzr QbF Qfc QlH QoV Qpq Qaxe Qjw Qeu QhV.

Import Qaxf QdL.
Import list.

Import Qaxg.

Import Qbl Qax QJ QdXn QdXo QdXc QdXd QdXe QhI Qdpp QgP.
Open Scope N_scope.
Local Opaque evaluate Yi.


Import QauV Qkp Qzz Qhv Qdf QG Qfd Qas QyQ QdV Qb6Q Qb6P Qb6Z Qx5 Qje QQ QfF QeG.

Import QdD8 Qaxh QdD3 QdD4 QdD5 QdD6 QdZ QaD Qvz Qxd Ql0 QdA Qjw Qaxe QarR QdD7 QdGf.

Import QpT Quz QF2 QrJ QnQ QdGg Qpq Qww QBv QCX Qtv Qf0 QFT QiH QW2 QVJ QVQ QVX Qpv QPP Qaq.

Import QdGi QdGj QdGk QdGm QgB QlW Qds Qaw QaP.

Import QdGn QdGo Qac Qoe Qii Qa7j Qgb QcC Qfi Qit Qae Qad.


Import QdGp QPr QVT Qhw QgB.

Import QdGq Ql8.

Import QdGr QdGs.

Local Ltac member:=apply Yk62;vm_compute;reflexivity.
Local Ltac tidy:=lazymatch goal with|-triple _ _ _ _ _ _ _ _ _ ?E _ _ _=>let E':=eval vm_compute in E in change E with E' end.
Local Ltac bodies f:=let b:=eval hnf in(Yh f)in change(Yh f)with b.
Import QdXl QdXj QdXm QdXk QdXf.
 

Definition Ylkg(p:prog 64):=match p with DecCall _ _ _ _(Seq(If _(panLang.Return(panLang.Const _))_)_) =>false|DecCall x _ f _(Seq(If _(panLang.Return _)_) (Dec y _ _ _))=>bool_decide(x=strlit "leaf" /\ f=strlit "htab_find_leaf" /\ y=strlit "klen")|_=>false end.
Definition Ylkh(f:funname):=(List.existsb(fun k=>bool_decide(f=k))(List.map strlit["htab_keys";"sorted_keys32"]) || (YlFR f&&negb(bool_decide(f=strlit "htab_get"))))%bool.
Lemma Ylki:List.forallb(YaG Ylkg Ylkh)(functions guestAst)=true.
Proof. vm_compute;reflexivity. Qed.
Definition Ylkj {F}(s:state 64 F):Prop:=forall v t k,evaluate(Yh guestFn_htab_get,s)=(Some(panSem.Return v),t) ->
source_work YI(Yh guestFn_htab_get)s=Some k ->k<=QdcX.get_60.
Lemma Ylkk {F}(s0 s:state 64 F)hp r tab:mapped s0 ->mapped s ->memory s=memory s0 ->YaP s0 hp r ->Yau r=32 ->
Qas.Yx r=tab ->Ya s(strlit "t")tab ->Ylkj s.
Proof.
intros M0 M Mem Row B<- L v t k E W.
pose proof(YlFL s0 hp r {|wm:=memory s0;wg:=fun x=>FLOOKUP(globals s)x|} M0 eq_refl Row B F s M(conj Mem(fun x=>eq_refl)))as(nodes&root&live&tag&S0&S40&S56&Tree).
destruct(QdcX.YlOw 32 root ltac:(auto))as(p&Price&Lp);refine(N.le_trans _ _ _ _ Lp).
exact(QdcX.YlOv s t _ nodes root live tag 32 _ k p M L S0 S40 S56 Tree ltac:(vm_compute;reflexivity)Price E W).
Qed.
Lemma Ylkl {F}(s:state 64 F)hp r tab key ls b rt:mapped s ->YaP s hp r ->Yau r=32 ->
Qas.Yx r=tab ->lookup_code(code s)(strlit "htab_get")[ValWord tab;key]=Some(b,(ls,rt)) ->
forall u,reached b(set_locals ls(dec_clock s)) (Yh guestFn_htab_get)u ->Ylkj u.
Proof.
intros M Row B Et Look u Path.
assert(D:FLOOKUP Yi(strlit "htab_get")=Some([(strlit "t",One);(strlit "key",One)],(Yh guestFn_htab_get,Comb[One;One])))by(vm_compute;reflexivity).
unfold lookup_code in Look;rewrite(proj1 M),D in Look;destruct(_&&_)%bool in Look;[|discriminate Look];injection Look as<- <- <-.
set(e:=set_locals _ _)in Path.
assert(Me:mapped e)by exact M.
destruct(Ya2 _ _ _ _ Path)as[(_& <-)|(q&y&C&Tail)].
- refine(Ylkk s e hp r tab M Me eq_refl Row B Et _);unfold Ya,e;cbn[locals set_locals];vm_compute;reflexivity.
- clearbody e;exfalso.
let k:=eval hnf in(Yh guestFn_htab_get)in change(Yh guestFn_htab_get)with k in C.
inversion C;subst.
+lazymatch goal with En:QJ.entry_call _ _ _ _ ?ls0 _|- _=>
pose proof(YaT _ _ Ylki _(set_locals ls0(dec_clock e))_ _(proj1 Me) (Yeq _ _ Ylki _ _ _ _ _ _(proj1 Me)En ltac:(vm_compute;reflexivity))Tail)as Bad;vm_compute in Bad;discriminate Bad end.
+match type of Tail with reached ?a ?st _ _=>pose proof(YaT Ylkg Ylkh Ylki a st _ _ ltac:(match goal with B:evaluate _=(Some(panSem.Return _),_)|-_=>exact(proj1(YQ _ _ _ _ B Me))end)ltac:(vm_compute;reflexivity)Tail)as Bad;vm_compute in Bad;discriminate Bad end.
Qed.
End Qdpt.

Module Qdpu.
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
Import QN QT QU Qc5 Qgv QZ QaK QaZ QaB Qay QaG QqY Qbc QbL Q6F QcK QfU Qa0 Q5d QY Qak QcX QQ7 QdR Qah Qad Qae QaO Qaq Qf0 QFT Qtv QatS QVJ QVX QW2 Qawc QsC QVQ.
Import alignment.
Import Qas Qcp Qte Q6G QIw QZD Qkk QlP QeP Qfi Qa5 QHQ QgP Qjx.

Import Qf0 QsC QSQ QvF QFT Qtv QyP Qej Qbf Q4i QatN Qasz QbQ Qgb Qio Qfj Qdz Qmn Qnq Qlb Qdj QfK QBa QdM QaH QarI Qaf QbO QG QgV Qi9 QBI Q0Y Qawa.

Import QiH.

Import QN QT QU QY QZ Qae QQ Qad Qac QaG QaK QaZ Qaw QaB Qfu Qhw QJ QaO Qaq Qb2 Quz QWv QF2 QcN QXl QpT QcC QqY QVJ Qawb QVQ QVX Q0I.
Import SourceSemantics.
Import extra.
Import QiH QcK QF2 Qhw QaB QqY QWv Quz.

Import Qfj Qawf Qoh Qib Qdo QaS QpK Qte.



Import Q7Q.

Import Qat QaE QwI Qnv QeX QbS Qmk QgM QgT QaD Qn8 Qa6 Qap QdI QiZ Ql6 Qgs Qlw QiG Qm4 QuW Qw4 Qec QoT QyD QKT QNA Qa1 Qeg Q9E QaB8 QyE QkV Q23 QaBC Q4J QjO Qlp Q2O QaB7 Qy7 Qc9 Qo0 QfB QaCb Q0E QxG Q2V QIX Q2F Qjc Q3Z QKe Q3P Q5A Q5B Q6N QLe Q1F Ql1 QZc QY7 QaCM QmX Qlj QaC6 QaCQ Q5N QJn QaBs Q5C QaZw QaZx QaCR Qxy Q7o QaCU QaCa QaCZ QabC Qab1 QabD QTc QabF QaCc QabG Q7O Qsp Q9N QabE QabH QTi QO0 Quy Qoe QR4 QRt QSd QvH QSe Qys QLq Qgf QeT QPj QRX QSI QsT QSf QTf QaI QTb QgD QaA Qbb QQc QTq QSV QB7 Qab2 QWa Qab3 QabA QabB QabI QaCd QaCh QaZz QXI QabJ QabK QaBo Q8z Qwd QA6 QN0 QYL Q4g QV3 QCJ QabL QfL Ql2 Qawg QawZ QaC8 QaCF QIH QLY QaCK QaCL QQM QaCf QW0 QawY QabM QawV QVG QVH QTE QV2 QWm QWb QoX QDq QW9 Qbj Q86 QawU Qaxa QcC QaQ.

Import Qag QcD QaP QbJ Qfl QdT Qdd Qbi QcU Qlf Qai QbH QgS QfW Qco Qaa QlC Qml Qmm QlE Qih Qjn Qdp QiO QhN Qmj QlV Qms Qg0 Qku QlO Qmu Qmv Ql0 QdA Qm9 Qn9 Qv6 Qbo QlA Qvy QrM QfV Qaxb QPP.

Import Qpv.

Import Q7C QaEd QaE5 QJC QBv.

Import Base.
Import Qll QjK Qsx QLF QPL QUK QU1 QRL Qdu Qfd QarJ QaV QcS QR6 QUq QT2 QVq QXo QaDh QQk QOF Qnu QfI QfF Qeu Qax QaE1 Qao Qck QFJ QOI QaY QbE Qaxc QBv Qpv Qaxb.

Import Parameters SourceSemantics.
Import list.
Import finite_map alist.
Import Qaxd Qab Qsk Q1d QeG QAy QbX Qbu ProtectedGlobal.
Import QdY Qaqg Qam QcI Qa2b QaE2 Q3f QaE3 QaER Qqu QaES Qa0L QaET QbD QrJ Qaxa.


Import QsP Qa7 QmW QjW Qhu QZy QZK Qbv Qzo Qe6 QaN QaL Qzr QbF Qfc QlH QoV Qpq Qaxe Qjw Qeu QhV.

Import Qaxf QdL.
Import list.

Import Qaxg.

Import Qbl Qax QJ QdXn QdXo QdXc QdXd QdXe QhI Qdpp QgP Qdpt.
Open Scope N_scope.
Local Opaque evaluate Yi.


Import QauV Qkp Qzz Qhv Qdf QG Qfd Qas QyQ QdV Qb6Q Qb6P Qb6Z Qx5 Qje QQ QfF QeG.

Import QdD8 Qaxh QdD3 QdD4 QdD5 QdD6 QdZ QaD Qvz Qxd Ql0 QdA Qjw Qaxe QarR QdD7 QdGf.

Import QpT Quz QF2 QrJ QnQ QdGg Qpq Qww QBv QCX Qtv Qf0 QFT QiH QW2 QVJ QVQ QVX Qpv QPP Qaq.

Import QdGi QdGj QdGk QdGm QgB QlW Qds Qaw QaP.

Import QdGn QdGo Qac Qoe Qii Qa7j Qgb QcC Qfi Qit Qae Qad.


Import QdGp QPr QVT Qhw QgB.

Import QdGq Ql8.

Import QdGr QdGs.

Ltac member:=apply Yk62;vm_compute;reflexivity.
Ltac tidy:=lazymatch goal with|-triple _ _ _ _ _ _ _ _ _ ?E _ _ _=>let E':=eval vm_compute in E in change E with E' end.
Ltac bodies f:=let b:=eval hnf in(Yh f)in change(Yh f)with b.
Import QdXl QdXj QdXm QdXk QdXf.
Section Encoding.
Context {F:Type}(X Y:word 64->N->Prop)(s1:state 64 F)(hp acc:word 64)(rows:word 64->table_instance->Prop)(R:word 64->N->Prop)(out:word 64)(Q:word 64->table_instance->Prop)
(parts:word 64->N->Prop)(records:word 64->Prop)(zones:YAi).
Hypothesis Rd:Yrr X s1 hp acc rows R out Q.
Hypothesis Wc:YCY X Y s1 hp acc rows R Q parts records zones.
Hypothesis M1:mapped s1.
Context(d0:word 64).



Local Abbreviation enc:=(encoding s1 hp R out records zones).
Local Abbreviation Sem:=(sem s1 hp rows R out Q records zones d0).
Local Abbreviation Den:=(den s1 hp rows R Q records d0).
Local Abbreviation Calls:=(calls s1 hp rows R out Q records zones d0).
Local Abbreviation Account:=(account rows Q records).
Local Abbreviation Islist:=(Yk63 s1 R records).


Local Abbreviation Triple:=(triple s1 hp rows R out Q records zones d0).
Local Abbreviation Spared:=(spared s1 hp R out records zones).


Local Abbreviation Holds:=(holds s1 hp rows R Q records d0).
Local Ltac plus_nine:=eapply(d_plus s1 hp rows R out Q records zones d0);[member|reflexivity|reflexivity|reflexivity].
Local Ltac dec T:=eapply(t_dec s1 hp rows R out Q records zones d0);[T|reflexivity|tidy].
Local Ltac dec0:=eapply(t_dec0 s1 hp rows R out Q records zones d0);tidy.
Local Ltac bind_with T:=eapply(t_bind s1 hp rows R out Q records zones d0);[T|reflexivity|tidy].
Local Ltac seq T:=eapply(t_seq s1 hp rows R out Q records zones d0);[T|tidy].
Local Ltac add_width:=seq ltac:(eapply(t_set s1 hp rows R out Q records zones d0);[eapply(d_step s1 hp rows R out Q records zones d0);[member|reflexivity|member]|reflexivity]).
Local Ltac set0:=seq ltac:(eapply(t_set0 s1 hp rows R out Q records zones d0)).
Local Ltac set_nine:=seq ltac:(eapply(t_set s1 hp rows R out Q records zones d0);[plus_nine|reflexivity]).
Local Ltac put_with T:=seq ltac:(eapply(Yk6I s1 hp rows R out Q records zones d0);[T|reflexivity]).
Local Ltac put_word_cell:=eapply(Yk70 s1 hp rows R out Q records zones d0);[member|reflexivity|vm_compute;discriminate|apply Yk6a].
Local Ltac u256_at:=eapply(Yk72 s1 hp rows R out Q records zones d0);[member|reflexivity|vm_compute;discriminate].
Local Ltac close:=eapply(Yk7V s1 hp rows R out Q records zones d0);[member|reflexivity|vm_compute;discriminate|discriminate|apply Yk7O;discriminate|eapply(Yk7X s1 hp rows R out Q records zones d0);tidy].
Local Ltac known:=first[exact Rd|exact Wc|exact M1|member].
Local Ltac loop I:=eapply(t_loop s1 hp rows R out Q records zones d0 _ I);[vm_compute;reflexivity|vm_compute;reflexivity|vm_compute;reflexivity| | |].
Local Ltac next_index:=eapply(t_set0 s1 hp rows R out Q records zones d0).
Local Ltac inside:=vm_compute;reflexivity.
Local Ltac YciZ k:=dec ltac:(eapply(d_list _ _ s1 hp acc rows R out Q _ records zones)with(kind:=k);known).
Local Ltac dat:=dec ltac:(eapply d_dat;known).
Local Ltac cnt:=dec ltac:(eapply d_cnt;known).
Local Ltac sort_list:=seq ltac:(eapply t_call;eapply Yk7H;known).
Local Ltac add_step:=add_width.
 
Definition base:env:=[(strlit "dst",Dst);(strlit "ad",Acct);(strlit "p",Hi 31);(strlit "mark",Mark)].
Definition with_q:env:=(strlit "q",Hi 40)::base.

Local Ltac vt:=lazymatch goal with|-visit _ _ _ _ _ _ _ _ _ _ _ ?E _=>let E':=eval vm_compute in E in change E with E' end.
Local Ltac vd T:=eapply(YlFf s1 hp rows R out Q records zones d0(Yh guestFn_htab_get)Ylkj Ylkg Ylkh eq_refl Ylki);[inside|T|reflexivity|vt].
Local Ltac vb U T:=eapply(YlFg s1 hp rows R out Q records zones d0(Yh guestFn_htab_get)Ylkj Ylkg Ylkh eq_refl Ylki);[inside|U|T|reflexivity|vt].
Local Ltac vignore:=eapply(YlFd s1 hp rows R out Q records zones d0(Yh guestFn_htab_get)Ylkj Ylkg Ylkh eq_refl Ylki);inside.
Lemma get_on E x a:List.In(x,Stor)E ->on_call s1 hp rows R out Q records zones d0(Yh guestFn_htab_get)Ylkj E(strlit "htab_get")[Var Local x;a].
Proof.
intros In s b ls rt S(vs&Args&Look&_)u Path;pose proof S as(En&h&H&Ho);destruct(Ho x _ In)as(xv&Lx& (p&r&Hr& ->));pose proof(proj1 En)as M.
cbn[extra.OPT_MMAP]in Args;change(eval s(Var Local x))with(FLOOKUP(locals s)x)in Args;rewrite Lx in Args;destruct(eval s a)as[tv|]in Args;[|discriminate Args];injection Args as<-.
pose proof(proj1(proj1(proj1(proj1 Rd)))p r Hr)as(_&_& (B32&Row&_) &_).
refine(Ylkl s hp r _ tv ls b rt M _ B32 eq_refl Look u Path).
refine(Yep s1 s hp r Row(Yk5Y s1 hp R out records zones M1 s En)(proj1(proj2 En))_).
intros c k a0 Seg C;exact(kept_region s1 hp R out records zones s c k a0 En(Yk52 X Y s1 hp acc rows R out Q parts records zones Rd Wc p r c k Hr Seg)(YiI s1 hp r c k Row Seg)C).
Qed.

Local Abbreviation Visit:=(visit s1 hp rows R out Q records zones d0(Yh guestFn_htab_get)Ylkj).
Lemma Ylkm E I g p J rest:
withinb I E=true ->ordinary_with_bytes p=true ->
Triple I p J(fun _=>True) ->withinb I J=true ->Visit I p ->
excludes_site Ylkg Ylkh rest=true ->Visit E(Seq(While g p)rest).
Proof.
intros Wi Flow Tp Wj V Off s S t Path.
assert(Hit:Ylkg(Yh guestFn_htab_get)=true)by(vm_compute;reflexivity).
destruct(Ya2 _ _ _ _ Path)as[(Eq&_)|(q&u&C&Tail)];[rewrite<-Eq in Hit;discriminate Hit|].
inversion C;subst;clear C Path.
2:{ match goal with Run:evaluate _=(None,_)|-_=>pose proof(YQ _ _ _ _ Run(proj1(proj1 S)))as M end.
pose proof(YaT _ _ Ylki _ _ _ _(proj1 M)Off Tail)as Bad;congruence. }
pose proof(Yk6F s1 hp rows R out Q records zones d0 I E u Wi S)as Si;clear S.
remember(clock u)as fuel eqn:Hf;revert u Hf Si Tail.
induction fuel as[fuel IH]using(well_founded_induction N.lt_wf_0);intros s ->S Tail.
pose proof(Yk67 s1 hp rows R out Q records zones d0 I s(dec_clock s)eq_refl eq_refl eq_refl S)as Sd.
destruct(Ya2 _ _ _ _ Tail)as[(Eq&_)|(q&u&C&Rest)];[rewrite<-Eq in Hit;discriminate Hit|].
inversion C;subst;[exact(V _ Sd _ Rest)|].
match goal with Run:evaluate _=(?r,?z),Alt:?r=None \/_|-_=>
pose proof(evaluate_clock _ _ _ _ Run)as Le;change(clock z<=clock s-1)in Le;
pose proof(YfQ p Flow _ _ _ Run)as Fl;
destruct Alt as[->| ->];[|contradiction Fl];
refine(IH(clock z)ltac:(lia)z eq_refl _ Rest);
exact(Yk6F s1 hp rows R out Q records zones d0 I J z Wj(proj1(Tp _ _ _ Sd Run)eq_refl))end.
Qed.
Theorem Ylkn:visit s1 hp rows R out Q records zones d0(Yh guestFn_htab_get)Ylkj[(strlit "dst",Dst);(strlit "ad",Acct)](Yh guestFn_bal_encode_account).
Proof.
bodies guestFn_bal_encode_account.
vd plus_nine.
vb ltac:(vignore)ltac:(eapply(Yk71 s1 hp rows R out Q records zones d0);[member|reflexivity|vm_compute;discriminate|apply Yk6b]).
eapply(YlFe s1 hp rows R out Q records zones d0(Yh guestFn_htab_get)Ylkj Ylkg Ylkh eq_refl Ylki);[inside|inside|eapply(t_set s1 hp rows R out Q records zones d0);[eapply(d_step s1 hp rows R out Q records zones d0);[member|reflexivity|member]|reflexivity]|vt].
vb ltac:(vignore)ltac:(apply(Yk74 s1 hp rows R out Q records zones d0)).
vd ltac:(eapply d_stor;known).
vb ltac:(vignore)ltac:(eapply Yk7L;known).
vd plus_nine.
eapply(YlFh s1 hp rows R out Q records zones d0(Yh guestFn_htab_get)Ylkj Ylkg Ylkh eq_refl Ylki);[inside|vt].
eapply(Ylkm _((strlit "sc",Stor)::with_q));[inside|inside| | | |inside].
{  
dec0.
bind_with ltac:(eapply Yk6t;known).
dec ltac:(eapply d_got;known).
cnt.
dat.
sort_list.
dec plus_nine.
bind_with ltac:(apply Yk6o).
put_with u256_at.
add_width.
dec plus_nine.
dec0.
loop((strlit "sc",Stor)::(strlit "r",Hi 31)::(strlit "cs",Hi 40)::with_q).
{ dec0. dec plus_nine. put_with put_word_cell. add_width. put_with u256_at. add_width. close. next_index. }
{ inside. }
close. close. next_index. }
{ inside. }

{ eapply(YlFh s1 hp rows R out Q records zones d0(Yh guestFn_htab_get)Ylkj Ylkg Ylkh eq_refl Ylki);[inside|vt].
vb ltac:(apply get_on;member)ltac:(eapply Yk6t;known).
eapply(avoid s1 hp rows R out Q records zones d0(Yh guestFn_htab_get)Ylkj Ylkg Ylkh eq_refl Ylki);inside. }
Qed.
End Encoding.
End Qdpu.

Module Qdpv.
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
Import QN QT QU Qc5 Qgv QZ QaK QaZ QaB Qay QaG QqY Qbc QbL Q6F QcK QfU Qa0 Q5d QY Qak QcX QQ7 QdR Qah Qad Qae QaO Qaq Qf0 QFT Qtv QatS QVJ QVX QW2 Qawc QsC QVQ.
Import alignment.
Import Qas Qcp Qte Q6G QIw QZD Qkk QlP QeP Qfi Qa5 QHQ QgP Qjx.

Import Qf0 QsC QSQ QvF QFT Qtv QyP Qej Qbf Q4i QatN Qasz QbQ Qgb Qio Qfj Qdz Qmn Qnq Qlb Qdj QfK QBa QdM QaH QarI Qaf QbO QG QgV Qi9 QBI Q0Y Qawa.

Import QiH.

Import QN QT QU QY QZ Qae QQ Qad Qac QaG QaK QaZ Qaw QaB Qfu Qhw QJ QaO Qaq Qb2 Quz QWv QF2 QcN QXl QpT QcC QqY QVJ Qawb QVQ QVX Q0I.
Import SourceSemantics.
Import extra.
Import QiH QcK QF2 Qhw QaB QqY QWv Quz.

Import Qfj Qawf Qoh Qib Qdo QaS QpK Qte.



Import Q7Q.

Import Qat QaE QwI Qnv QeX QbS Qmk QgM QgT QaD Qn8 Qa6 Qap QdI QiZ Ql6 Qgs Qlw QiG Qm4 QuW Qw4 Qec QoT QyD QKT QNA Qa1 Qeg Q9E QaB8 QyE QkV Q23 QaBC Q4J QjO Qlp Q2O QaB7 Qy7 Qc9 Qo0 QfB QaCb Q0E QxG Q2V QIX Q2F Qjc Q3Z QKe Q3P Q5A Q5B Q6N QLe Q1F Ql1 QZc QY7 QaCM QmX Qlj QaC6 QaCQ Q5N QJn QaBs Q5C QaZw QaZx QaCR Qxy Q7o QaCU QaCa QaCZ QabC Qab1 QabD QTc QabF QaCc QabG Q7O Qsp Q9N QabE QabH QTi QO0 Quy Qoe QR4 QRt QSd QvH QSe Qys QLq Qgf QeT QPj QRX QSI QsT QSf QTf QaI QTb QgD QaA Qbb QQc QTq QSV QB7 Qab2 QWa Qab3 QabA QabB QabI QaCd QaCh QaZz QXI QabJ QabK QaBo Q8z Qwd QA6 QN0 QYL Q4g QV3 QCJ QabL QfL Ql2 Qawg QawZ QaC8 QaCF QIH QLY QaCK QaCL QQM QaCf QW0 QawY QabM QawV QVG QVH QTE QV2 QWm QWb QoX QDq QW9 Qbj Q86 QawU Qaxa QcC QaQ.

Import Qag QcD QaP QbJ Qfl QdT Qdd Qbi QcU Qlf Qai QbH QgS QfW Qco Qaa QlC Qml Qmm QlE Qih Qjn Qdp QiO QhN Qmj QlV Qms Qg0 Qku QlO Qmu Qmv Ql0 QdA Qm9 Qn9 Qv6 Qbo QlA Qvy QrM QfV Qaxb QPP.

Import Qpv.

Import Q7C QaEd QaE5 QJC QBv.

Import Base.
Import Qll QjK Qsx QLF QPL QUK QU1 QRL Qdu Qfd QarJ QaV QcS QR6 QUq QT2 QVq QXo QaDh QQk QOF Qnu QfI QfF Qeu Qax QaE1 Qao Qck QFJ QOI QaY QbE Qaxc QBv Qpv Qaxb.

Import Parameters SourceSemantics.
Import list.
Import finite_map alist.
Import Qaxd Qab Qsk Q1d QeG QAy QbX Qbu ProtectedGlobal.
Import QdY Qaqg Qam QcI Qa2b QaE2 Q3f QaE3 QaER Qqu QaES Qa0L QaET QbD QrJ Qaxa.


Import QsP Qa7 QmW QjW Qhu QZy QZK Qbv Qzo Qe6 QaN QaL Qzr QbF Qfc QlH QoV Qpq Qaxe Qjw Qeu QhV.

Import Qaxf QdL.
Import list.

Import Qaxg.

Import QdGv QdXp Qdpi Qdpl Qdps Qdpu.
Open Scope N_scope.
Local Opaque evaluate Yi.


Import QauV Qkp Qzz Qhv Qdf QG Qfd Qas QyQ QdV Qb6Q Qb6P Qb6Z Qx5 Qje QQ QfF QeG.

Import QdD8 Qaxh QdD3 QdD4 QdD5 QdD6 QdZ QaD Qvz Qxd Ql0 QdA Qjw Qaxe QarR QdD7 QdGf.

Import QpT Quz QF2 QrJ QnQ QdGg Qpq Qww QBv QCX Qtv Qf0 QFT QiH QW2 QVJ QVQ QVX Qpv QPP Qaq.

Import QdGi QdGj QdGk QdGm QgB QlW Qds Qaw QaP.

Import QdGn QdGo Qac Qoe Qii Qa7j Qgb QcC Qfi Qit Qae Qad.


Import QdGp QPr QVT Qhw QgB.

Import QdGq Ql8.

Import QdGr QdGs.

Import QdGt Qcq QbN Qcs Qax Qft QfO QT.


Import Qbl QdGu QdXn QdXo QdXk QdXf QdXi QdXh QdXj.
Definition Ylko {F}(en:state 64 F):=(YlFV(Yh guestFn_bal_encode_account)en(Yh guestFn_htab_keys)local_rows/\ quick_members(Yh guestFn_bal_encode_account)en/\ YlkV(Yh guestFn_bal_encode_account)en).
Section Tail.
Context {F:Type}(X Y:word 64->N->Prop)(s1:state 64 F)(hp acc:word 64)(rows:word 64->table_instance->Prop)(R:word 64->N->Prop)(out:word 64)(Q:word 64->table_instance->Prop)
(parts:word 64->N->Prop)(records:word 64->Prop)(zones:YAi).
Hypothesis Rd:Yrr X s1 hp acc rows R out Q.
Hypothesis Wc:YCY X Y s1 hp acc rows R Q parts records zones.
Hypothesis M1:mapped s1.
Context(d0:word 64).



Local Abbreviation enc:=(encoding s1 hp R out records zones).
Local Abbreviation Sem:=(sem s1 hp rows R out Q records zones d0).
Local Abbreviation Den:=(den s1 hp rows R Q records d0).
Local Abbreviation Calls:=(calls s1 hp rows R out Q records zones d0).
Local Abbreviation Account:=(account rows Q records).
Local Abbreviation Islist:=(Yk63 s1 R records).


Local Abbreviation Triple:=(triple s1 hp rows R out Q records zones d0).
Local Abbreviation Spared:=(spared s1 hp R out records zones).


Local Abbreviation Holds:=(holds s1 hp rows R Q records d0).

Lemma encode_on E p k a m t:List.In(p,Hi k)E ->k<=64 ->List.In(m,GotAcct)E ->
on_call s1 hp rows R out Q records zones d0(Yh guestFn_bal_encode_account)Ylko E(strlit "bal_encode_account")[Var Local p;a;RField 1(Var Local m);t].
Proof.
intros Ip K Im s b ls rt S(vs&Args&Look&_)u Reach;pose proof S as(En&h&H&Ho).
destruct(Ho p _ Ip)as(pv&Lp& (d& -> &Bd));destruct(Ho m _ Im)as(mv&Lm& (f&l& -> &Al)).
assert(E0:eval s(Var Local p)=Some(ValWord d))by exact Lp.
assert(E2:eval s(RField 1(Var Local m))=Some(ValWord l))by(cbn[eval];rewrite Lm;reflexivity).
cbn[extra.OPT_MMAP]in Args;rewrite E0,E2 in Args;destruct(eval s a)as[av|]in Args;[|discriminate Args];destruct(eval s t)as[tv|]in Args;[|discriminate Args];injection Args as<-.
destruct(encode_args s _ _ _ _ _ _ _(proj1 En)Look)as(-> &Ld&La).
pose proof(Yk6e s1 hp R out records zones s h En H)as Hh.
assert(S0:sem s1 hp rows R out Q records zones d[(strlit "dst",Dst);(strlit "ad",Acct)](set_locals ls(dec_clock s))).
{ split;[exact(Yk5Z s1 hp R out records zones s(set_locals ls(dec_clock s))eq_refl eq_refl En)|exists h;split;[exact H|]].
intros x c[Hd|[Hd|[]]];injection Hd as<- <-;eexists;(split;[eassumption|]);[split;[reflexivity|lia]|exists l;exact(conj eq_refl Al)]. }

destruct(Ya2 _ _ _ _ Reach)as[(_&Eq)|(q&y&C&Tail)].
- subst u;split;[intros x z v At Run;exact(YlFm X Y s1 hp acc rows R out Q parts records zones Rd Wc M1 d _ S0 x At z v Run)|split;intros x z v kq At Run Wq;[exact(Ylkf X Y s1 hp acc rows R out Q parts records zones Rd Wc M1 d _ S0 x At v z kq Run Wq)|refine(N.le_trans _ _ _(Ylkn X Y s1 hp acc rows R out Q parts records zones Rd Wc M1 d _ S0 x At v z kq Run Wq)_);vm_compute;discriminate]].
- let k:=eval hnf in(Yh guestFn_bal_encode_account)in change(Yh guestFn_bal_encode_account)with k in C.
inversion C;subst.
match type of Tail with reached ?a ?st _ _=>pose proof(YaT account_mark YlFo YhAb a st _ _ ltac:(exact(proj1(proj1 En)))ltac:(vm_compute;reflexivity)Tail)as Bad;discriminate Bad end.
Qed.
End Tail.
Section Tail.
Context {F:Type}(X Y:word 64->N->Prop)(s1:state 64 F)(hp acc:word 64)(rows:word 64->table_instance->Prop)(R:word 64->N->Prop)(out:word 64)(Q:word 64->table_instance->Prop)
(parts:word 64->N->Prop)(records:word 64->Prop)(zones:YAi).
Hypothesis Rd:Yrr X s1 hp acc rows R out Q.
Hypothesis Wc:YCY X Y s1 hp acc rows R Q parts records zones.
Hypothesis M1:mapped s1.
Context(d0:word 64).



Local Abbreviation enc:=(encoding s1 hp R out records zones).
Local Abbreviation Sem:=(sem s1 hp rows R out Q records zones d0).
Local Abbreviation Den:=(den s1 hp rows R Q records d0).
Local Abbreviation Calls:=(calls s1 hp rows R out Q records zones d0).
Local Abbreviation Account:=(account rows Q records).
Local Abbreviation Islist:=(Yk63 s1 R records).


Local Abbreviation Triple:=(triple s1 hp rows R out Q records zones d0).
Local Abbreviation Spared:=(spared s1 hp R out records zones).


Local Abbreviation Holds:=(holds s1 hp rows R Q records d0).

Local Ltac plus_nine:=eapply(d_plus s1 hp rows R out Q records zones d0);[member|reflexivity|reflexivity|reflexivity].
Local Ltac dec T:=eapply(t_dec s1 hp rows R out Q records zones d0);[T|reflexivity|tidy].
Local Ltac dec0:=eapply(t_dec0 s1 hp rows R out Q records zones d0);tidy.
Local Ltac bind_with T:=eapply(t_bind s1 hp rows R out Q records zones d0);[T|reflexivity|tidy].
Local Ltac seq T:=eapply(t_seq s1 hp rows R out Q records zones d0);[T|tidy].
Local Ltac add_width:=seq ltac:(eapply(t_set s1 hp rows R out Q records zones d0);[eapply(d_step s1 hp rows R out Q records zones d0);[member|reflexivity|member]|reflexivity]).
Local Ltac set0:=seq ltac:(eapply(t_set0 s1 hp rows R out Q records zones d0)).
Local Ltac set_nine:=seq ltac:(eapply(t_set s1 hp rows R out Q records zones d0);[plus_nine|reflexivity]).
Local Ltac put_with T:=seq ltac:(eapply(Yk6I s1 hp rows R out Q records zones d0);[T|reflexivity]).
Local Ltac YgO:=eapply(Yk70 s1 hp rows R out Q records zones d0);[member|reflexivity|vm_compute;discriminate|apply Yk6a].
Local Ltac u256_at:=eapply(Yk72 s1 hp rows R out Q records zones d0);[member|reflexivity|vm_compute;discriminate].
Local Ltac close:=eapply(Yk7V s1 hp rows R out Q records zones d0);[member|reflexivity|vm_compute;discriminate|discriminate|apply Yk7O;discriminate|eapply(Yk7X s1 hp rows R out Q records zones d0);tidy].
Local Ltac known:=first[exact Rd|exact Wc|exact M1|member].
Local Ltac loop I:=eapply(t_loop s1 hp rows R out Q records zones d0 _ I);[vm_compute;reflexivity|vm_compute;reflexivity|vm_compute;reflexivity| | |].
Local Ltac next_index:=eapply(t_set0 s1 hp rows R out Q records zones d0).
Local Ltac inside:=vm_compute;reflexivity.
Local Ltac YciZ k:=dec ltac:(eapply(d_list _ _ s1 hp acc rows R out Q _ records zones)with(kind:=k);known).
Local Ltac dat:=dec ltac:(eapply d_dat;known).
Local Ltac cnt:=dec ltac:(eapply d_cnt;known).
Local Ltac sort_list:=seq ltac:(eapply t_call;eapply Yk7H;known).
Local Ltac add_step:=add_width.


Local Ltac vt:=lazymatch goal with|-visit _ _ _ _ _ _ _ _ _ _ _ ?E _=>let E':=eval vm_compute in E in change E with E' end.
Local Ltac vb U T:=eapply(YlFg s1 hp rows R out Q records zones d0(Yh guestFn_bal_encode_account)Ylko account_mark YlFT eq_refl YWS);[inside|U|T|reflexivity|vt].
Local Ltac vi:=eapply(YlFd s1 hp rows R out Q records zones d0(Yh guestFn_bal_encode_account)Ylko account_mark YlFT eq_refl YWS);inside.
Local Ltac vsq T:=eapply(YlFe s1 hp rows R out Q records zones d0(Yh guestFn_bal_encode_account)Ylko account_mark YlFT eq_refl YWS);[inside|inside|T|vt].
Lemma tail_visited:visit s1 hp rows R out Q records zones d0(Yh guestFn_bal_encode_account)Ylko[]access_tail.
Proof.
unfold access_tail.
vb ltac:(vi)ltac:(eapply Yk77;first[apply Yk6b|known]).
vb ltac:(vi)ltac:(eapply Yk7E;known).
vsq ltac:(eapply t_call;eapply Yk7J;[split;[reflexivity|vm_compute;discriminate]|member]).
eapply(YlFh s1 hp rows R out Q records zones d0(Yh guestFn_bal_encode_account)Ylko account_mark YlFT eq_refl YWS);[inside|vt].
vsq ltac:(eapply(t_set0 s1 hp rows R out Q records zones d0)).
eapply(YlFi s1 hp rows R out Q records zones d0(Yh guestFn_bal_encode_account)Ylko account_mark YlFT eq_refl YWS _[(strlit "addrs",Keys 24)]);[inside|inside|inside|inside|inside| | |].
{ bind_with ltac:(eapply Yk6v;known).
dec0. set0. set0. dec0. dec0. dec0.
loop([(strlit "addrs",Keys 24)]).
{ bind_with ltac:(apply Yk6q).
seq ltac:(apply(t_if s1 hp rows R out Q records zones d0 _ _ _ _ keysenv);
[refine(Yk6G s1 hp rows R out Q records zones d0 _ keysenv _ keysenv(drop(strlit "total")keysenv)(fun _=>True)_ _ _);[inside|eapply t_set0|inside]
|refine(Yk6G s1 hp rows R out Q records zones d0 _ keysenv _ keysenv keysenv(fun _=>True)_ _ _);[inside|eapply t_skip|inside]]).
next_index. }
{ inside. }
set0. set0. dec0. dec0. dec0. set0.
loop([(strlit "addrs",Keys 24)]).
{ set0. next_index. }
{ inside. }
next_index. }
{ inside. }

vb ltac:(vi)ltac:(eapply Yk77;first[apply Yk7P|known]).
eapply(YlFf s1 hp rows R out Q records zones d0(Yh guestFn_bal_encode_account)Ylko account_mark YlFT eq_refl YWS);[inside|plus_nine|reflexivity|vt].
vsq ltac:(eapply(t_set0 s1 hp rows R out Q records zones d0)).
eapply(YlFn s1 hp rows R out Q records zones d0(Yh guestFn_bal_encode_account)Ylko account_mark YlFT eq_refl YWS _[(strlit "p",Hi 31);(strlit "buf",Hi 0);(strlit "addrs",Keys 24)]);[inside|inside|inside|inside|inside| | |].
{ bind_with ltac:(eapply Yk6v;known).
bind_with ltac:(eapply(Yk7l X Y s1 hp acc rows R out Q parts records zones Rd Wc M1 d0);[member|vm_compute;discriminate|member]).
add_width. next_index. }
{ inside. }
vb ltac:(vi)ltac:(eapply Yk6v;known).
vb ltac:(eapply(encode_on X Y s1 hp acc rows R out Q parts records zones Rd Wc M1 d0);[member|vm_compute;discriminate|member])ltac:(eapply(Yk7l X Y s1 hp acc rows R out Q parts records zones Rd Wc M1 d0);[member|vm_compute;discriminate|member]).
eapply(avoid s1 hp rows R out Q records zones d0(Yh guestFn_bal_encode_account)Ylko account_mark YlFT eq_refl YWS);inside.
Qed.
End Tail.
Lemma catalog_keys {F} X Y(u:state 64 F)hp0 acc R out s:
cataloging X Y u hp0 acc R out s ->keys_at_accounts s.
Proof.
intros(M&_& (hp&rows&Q&parts&records&zones&_&Rd&Wc) &_).
refine(tail_visited X Y s hp acc rows R out Q parts records zones Rd Wc M(n2w 0)s _).
split;[exact(Yk5a X s hp acc rows R out Q records zones Rd M)|exists hp;split;[pose proof(proj2(proj1 Rd))as(_&_&_&_&_&H&_&_);exact H|intros x c[]]].
Qed.
End Qdpv.

Module Qdpw.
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
Import Qc9 Qa4 Qg1 QU QaE Qc7 Qat Qc2 QT QN QQ Qit Qp1 QhI QmH QxA Qzh QAp QnU QbS QbW QdLH QkJ Qdpf QdO0 QxB Qdpg QdO2 Qdpi Qdph.
Open Scope N_scope.
Local Opaque evaluate Yi source_work Yvq.
Local Abbreviation spec_ok F:=(@QhI.spec_ok F).
Local Opaque YsC YY6.
 
Definition items_env(j cs r w1 lp cnt:word 64) (sv l m slot i q slots sc mark p d ad acc tmp:panSem.v 64):env:=
[(strlit "j",ValWord j);(strlit "cs",ValWord cs);(strlit "sv",sv);(strlit "r",ValWord r);(strlit "lp",ValWord lp);(strlit "n",ValWord cnt);(strlit "l",l);(strlit "m",m);(strlit "slot",slot);(strlit "i",i);(strlit "q",q);
(strlit "slots",slots);(strlit "sc",sc);(strlit "mark",mark);(strlit "w",ValWord w1);(strlit "p",p);(strlit "dst",d);(strlit "addr",ad);(strlit "ad",acc);(strlit "tmp",tmp)].
Theorem items_goes n lp cnt sv l m slot i q slots sc mark p d ad acc tmp cs0 r w0 w a(kx:N ->Prop)kb kn kr h:w2n r<=YcP+60 ->
w2n cs0=w2n r+9 ->a<=h ->
(forall k,k<=h+item_rate*(YcP+200) ->kx k) ->
(forall j cs w1 w' k,w2n r+9<=w2n cs<=YcP+100 ->(w2n cnt<=w2n cs-(w2n r+9) \/half<=w2n cnt) ->k<=h+10+item_rate*(w2n cs-(w2n r+9)) ->
kn(items_env j cs r w1 lp cnt sv l m slot i q slots sc mark p d ad acc tmp)w' k) ->
goes encode_table(Nat.add 30 n) (inner 0(account_loop 0)) (items_env(n2w 0)cs0 r w0 lp cnt sv l m slot i q slots sc mark p d ad acc tmp)w a kx kb kn kr.
Proof.
intros Hr0 Hc Ha Hx Hn;show_loop;cbn[Nat.add].
apply(Yfk(fun l0 _ a0=>exists j cs w1:word 64,l0=items_env j cs r w1 lp cnt sv l m slot i q slots sc mark p d ad acc tmp/\w2n r+9<=w2n cs<=YcP+100/\w2n j<=w2n cs-(w2n r+9) /\a0<=h+item_rate*(w2n cs-(w2n r+9)))).
- eexists _,_,_;split;[reflexivity|split;[rewrite Hc;unfold YcP in*;lia|split;[change(w2n(n2w 0:word 64))with 0;lia|rewrite Hc,N.sub_diag;lia]]].
- intros l0 w2 a0(j&cs&w1& -> &Fc&Jc&Co);unfold items_env,encode_table;reduce.
assert(Hp:forall k,k<=a0+item_rate*50 ->kx k)by(intros k Hk;apply Hx;unfold item_rate,YcP in*;lia).
split;[apply Hp;unfold after,item_rate;lia|split;intro G].
+wwalk.
all:plain.
all:try payload.
all:try solve[apply Hp;numerals;lia].
match goal with In:copied[panSem.Val(Word(?b+?h)%w);_;panSem.Val(Word(?c-_)%w)]_|- _=>unfold copied in In;closing b c h In end.
eexists _,_,_;split;[reflexivity|split;[lia|split;[rewrite(add_one j)by(unfold wrap,YcP in*;lia);lia|numerals;lia]]].
+apply Hn;[exact Fc| |unfold after;lia].
assert(Jh:w2n j<half)by(unfold half,YcP in*;lia).
destruct(Qdpf.signed_false j cnt Jh G)as[Q|Q];[left;lia|right;exact Q].
Qed.
End Qdpw.

Module Qdpx.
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
Import Qc9 Qa4 Qg1 QU QaE Qc7 Qat Qc2 QT QN QQ Qit Qp1 QhI QmH QxA Qzh QAp QnU QbS QbW QdLH QkJ Qdpf QdO0 QxB Qdpg QdO2 Qdpi Qdpw Qdph.
Open Scope N_scope.
Local Opaque evaluate Yi source_work Yvq.
Local Abbreviation spec_ok F:=(@QhI.spec_ok F).
Local Opaque YsC YY6.
 
Definition slots_env(i q w1:word 64) (slots:panSem.v 64) (sc mark p:word 64) (d ad acc tmp:panSem.v 64):env:=
[(strlit "i",ValWord i);(strlit "q",ValWord q);(strlit "slots",slots);(strlit "sc",ValWord sc);(strlit "mark",ValWord mark);(strlit "w",ValWord w1);(strlit "p",ValWord p);(strlit "dst",d);(strlit "addr",ad);(strlit "ad",acc);(strlit "tmp",tmp)].
Lemma Ylkp k p n kd tm:k<=sort_by[p;ValWord n;ValWord(n2w 40);kd;tm] ->k<=60000+300000*w2n n/\(half<=w2n n ->k<=1000).
Proof.
intro S;destruct(sort_by_forty p n kd tm)as(A&B);split;[lia|intro Big;pose proof(B Big)as C].
lia.
Qed.
Theorem slots_goes n ks cnt sc mark p d ad acc tmp q0 w0 w a(kx:N ->Prop)kb kn kr h:w2n p<=YcP+31 ->
w2n q0=w2n p+9 ->a<=h ->
(forall k,k<=h+slot_rate*(YcP+200)+10000000000000000 ->kx k) ->
(forall i q w1 w' k,w2n p+9<=w2n q<=YcP+50 ->k<=h+10+slot_rate*(w2n q-(w2n p+9)) ->
kn(slots_env i q w1(panSem.RStruct[ValWord ks;ValWord cnt])sc mark p d ad acc tmp)w' k) ->
goes encode_table(Nat.add 80 n) (account_loop 0) (slots_env(n2w 0)q0 w0(panSem.RStruct[ValWord ks;ValWord cnt])sc mark p d ad acc tmp)w a kx kb kn kr.
Proof.
intros Hp0 Hq Ha Hx Hn;show_loop;cbn[Nat.add].
apply(Yfk(fun l0 _ a0=>exists i q w1:word 64,l0=slots_env i q w1(panSem.RStruct[ValWord ks;ValWord cnt])sc mark p d ad acc tmp/\w2n p+9<=w2n q<=YcP+50/\a0<=h+slot_rate*(w2n q-(w2n p+9)))).
- eexists _,_,_;split;[reflexivity|split;[rewrite Hq;unfold YcP in*;lia|rewrite Hq,N.sub_diag;lia]].
- intros l0 w2 a0(i&q&w1& -> &Fc&Co);unfold slots_env,encode_table;rewrite ?far_sort_literal;reduce.
assert(Hp:forall k,k<=a0+slot_rate*50+10000000000000000 ->kx k)by(intros k Hk;apply Hx;unfold slot_rate,YcP in*;lia).
split;[apply Hp;unfold after,slot_rate;lia|split;intro G].
+repeat first[match goal with|- YlkU _ _ _ _=>unfold YlkU;cbv beta iota end|wstep].
all:rewrite ?be_steps_32 in*.
all:try match goal with S:?k9<=sort_by[_;panSem.Val(Word ?m9);_;_;_] |- _=>let P9:=fresh "Sorted" in pose proof(Ylkp _ _ _ _ _ S)as P9;generalize dependent P9;intro end.
all:plain.
all:try solve[apply Hp;numerals;lia].
all:try(match goal with|- sort_need _=>exact(eq_refl:(15?=40)=Lt)end).
all:idtac "left".
all:norm.
match goal with S:?k9<=60000+300000*w2n _/\_|- _=>destruct S as(Sa&Sb);refine(items_goes _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _(a0+2000000000+k9)_ _ _ _ _)end.
*sums;unfold YcP in*;lia.
*sums;reflexivity.
*numerals;lia.
*intros k9 Hk;apply Hp;numerals;lia.
*idtac "after items";match goal with|- context[items_env _ _ ?r1]=>assert(Fr:w2n q+10<=w2n r1<=YcP+41)by(sums;unfold YcP in*;lia);generalize r1 Fr end.
clear Hx Hq Ha w0 a w;intros r1 Fr1 j cs w4 w5 k9 Fs Out Ck;unfold items_env,panSem.ValWord;cbv beta iota.
wwalk.
all:plain.
all:norm.
all:try payload.
all:try solve[apply Hp;numerals;lia].
all:do 2(try close_one;try solve[apply Hp;numerals;lia]).
all:idtac "closed".
eexists _,_,_;split;[reflexivity|split;[lia|numerals;lia]].
+apply Hn;[exact Fc|unfold after;lia].
Qed.
End Qdpx.

Module Qdpy.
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
Import Qc9 Qa4 Qg1 QU QaE Qc7 Qat Qc2 QT QN QQ Qit Qp1 QhI QmH QxA Qzh QAp QnU QbS QbW QdLH QkJ Qdpf QdO0 QxB Qdpg QdO2 Qdpi Qdpw Qdph.
Open Scope N_scope.
Local Opaque evaluate Yi source_work Yvq.
Local Abbreviation spec_ok F:=(@QhI.spec_ok F).
Local Opaque YsC YY6.
 
Import Qdpx.
Theorem Ylkq n ks cnt sc mark p d ad acc tmp q0 w0 w a(kx:N ->Prop)kb kn kr h:w2n p<=YcP+31 ->
w2n q0=w2n p+9 ->a<=h ->
(forall k,k<=h+slot_rate*(YcP+200-w2n p)+1400000000000000 ->kx k) ->
(forall i q w1 w' k,w2n p+9<=w2n q<=YcP+50 ->k<=h+10+slot_rate*(w2n q-(w2n p+9)) ->
kn(slots_env i q w1(panSem.RStruct[ValWord ks;ValWord cnt])sc mark p d ad acc tmp)w' k) ->
goes encode_table(Nat.add 80 n) (account_loop 0) (slots_env(n2w 0)q0 w0(panSem.RStruct[ValWord ks;ValWord cnt])sc mark p d ad acc tmp)w a kx kb kn kr.
Proof.
intros Hp0 Hq Ha Hx Hn;show_loop;cbn[Nat.add].
apply(Yfk(fun l0 _ a0=>exists i q w1:word 64,l0=slots_env i q w1(panSem.RStruct[ValWord ks;ValWord cnt])sc mark p d ad acc tmp/\w2n p+9<=w2n q<=YcP+50/\a0<=h+slot_rate*(w2n q-(w2n p+9)))).
- eexists _,_,_;split;[reflexivity|split;[rewrite Hq;unfold YcP in*;lia|rewrite Hq,N.sub_diag;lia]].
- intros l0 w2 a0(i&q&w1& -> &Fc&Co);unfold slots_env,encode_table;rewrite ?far_sort_literal;reduce.
assert(Hp:forall k,k<=a0+slot_rate*50+1400000000000000 ->kx k)by(intros k Hk;apply Hx;unfold slot_rate,YcP in*;lia).
split;[apply Hp;unfold after,slot_rate;lia|split;intro G].
+repeat first[match goal with|- YlkU _ _ _ _=>unfold YlkU;cbv beta iota end|wstep].
all:rewrite ?be_steps_32 in*.
all:try match goal with S:?k9<=sort_by[_;panSem.Val(Word ?m9);_;_;_] |- _=>let P9:=fresh "Sorted" in pose proof(Ylkp _ _ _ _ _ S)as P9;generalize dependent P9;intro end.
all:plain.
all:try solve[apply Hp;numerals;lia].
all:try(match goal with|- sort_need _=>exact(eq_refl:(15?=40)=Lt)end).
all:idtac "left".
all:norm.
match goal with S:?k9<=60000+300000*w2n _/\_|- _=>destruct S as(Sa&Sb);refine(items_goes _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _(a0+2000000000+k9)_ _ _ _ _)end.
*sums;unfold YcP in*;lia.
*sums;reflexivity.
*numerals;lia.
*intros k9 Hk;apply Hp;numerals;lia.
*idtac "after items";match goal with|- context[items_env _ _ ?r1]=>assert(Fr:w2n q+10<=w2n r1<=YcP+41)by(sums;unfold YcP in*;lia);generalize r1 Fr end.
clear Hx Hq Ha w0 a w;intros r1 Fr1 j cs w4 w5 k9 Fs Out Ck;unfold items_env,panSem.ValWord;cbv beta iota.
wwalk.
all:plain.
all:norm.
all:try payload.
all:try solve[apply Hp;numerals;lia].
all:do 2(try close_one;try solve[apply Hp;numerals;lia]).
all:idtac "closed".
eexists _,_,_;split;[reflexivity|split;[lia|numerals;lia]].
+apply Hn;[exact Fc|unfold after;lia].
Qed.
End Qdpy.
