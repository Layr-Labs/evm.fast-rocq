From Candidate Require Import ProofBatch0002 ProofBatch0044 ProofBatch0047 ProofBatch0034 ProofBatch0065 ProofBatch0000 ProofBatch0012 ProofBatch0011 ProofBatch0006 ProofBatch0046 ProofBatch0040 ProofBatch0076 ProofBatch0080 ProofBatch0138 ProofBatch0056 ProofBatch0003 ProofBatch0051 ProofBatch0166 ProofBatch0104 ProofBatch0053 ProofBatch0069 ProofBatch0039 ProofBatch0007 ProofBatch0128 ProofBatch0013 ProofBatch0061 ProofBatch0070 ProofBatch0054 ProofBatch0023 ProofBatch0001 ProofBatch0024 ProofBatch0055 ProofBatch0041 ProofBatch0043 ProofBatch0004 ProofBatch0015 ProofBatch0014 ProofBatch0017 ProofBatch0042 ProofBatch0018 ProofBatch0019 ProofBatch0063 ProofBatch0035 ProofBatch0022 ProofBatch0045 ProofBatch0020 ProofBatch0021 ProofBatch0120 ProofBatch0119 ProofBatch0154 ProofBatch0152 ProofBatch0153 ProofBatch0151 ProofBatch0155 ProofBatch0005 ProofBatch0163 ProofBatch0161 ProofBatch0164 ProofBatch0066 ProofBatch0025 ProofBatch0026 ProofBatch0064 ProofBatch0052 ProofBatch0067 ProofBatch0010 ProofBatch0028 ProofBatch0118 ProofBatch0009 ProofBatch0029 ProofBatch0087 ProofBatch0008 ProofBatch0068 ProofBatch0032 ProofBatch0038 ProofBatch0162 ProofBatch0077 ProofBatch0144 ProofBatch0036 ProofBatch0143 ProofBatch0027 ProofBatch0073 ProofBatch0094 ProofBatch0057 ProofBatch0062 ProofBatch0072 ProofBatch0059 ProofBatch0037 ProofBatch0058 ProofBatch0060 ProofBatch0049 ProofBatch0030 ProofBatch0050 ProofBatch0031 ProofBatch0033 ProofBatch0092 ProofBatch0090 ProofBatch0085 ProofBatch0086 ProofBatch0121 ProofBatch0096 ProofBatch0125 ProofBatch0114 ProofBatch0091 ProofBatch0122 ProofBatch0089 ProofBatch0082 ProofBatch0124 ProofBatch0123 ProofBatch0126 ProofBatch0127 ProofBatch0093 ProofBatch0129 ProofBatch0081 ProofBatch0095 ProofBatch0078 ProofBatch0132 ProofBatch0131 ProofBatch0106 ProofBatch0083 ProofBatch0084 ProofBatch0133 ProofBatch0139 ProofBatch0156 ProofBatch0157 ProofBatch0165 ProofBatch0098 ProofBatch0097 ProofBatch0100 ProofBatch0099 ProofBatch0102 ProofBatch0146 ProofBatch0075 ProofBatch0101 ProofBatch0088 ProofBatch0111 ProofBatch0109 ProofBatch0103 ProofBatch0048 ProofBatch0074 ProofBatch0071 ProofBatch0134 ProofBatch0115 ProofBatch0105 ProofBatch0135 ProofBatch0116 ProofBatch0117 ProofBatch0079 ProofBatch0112 ProofBatch0113 ProofBatch0137 ProofBatch0130 ProofBatch0142 ProofBatch0145 ProofBatch0141 ProofBatch0140 ProofBatch0158 ProofBatch0159 ProofBatch0160.
From Galette Require Base Classical.
From Galette.HOL.src.n_bit Require words alignment byte.
From Galette.HOL.src.finite_maps Require finite_map alist.
From Galette.HOL.src.string Require string.
From Galette.cakeml.basis.pure Require mlstring.
From Galette.cakeml.pancake.semantics Require panSem panProps pan_commonProps.
From InitE.Guest Require Ast GasLimit HostMemory Basic.
From InitE.InitE Require Parameters Challenge SourceSemantics NatE SubmissionModel Observations SourceAllocation.
From Galette.HOL.src.n_bit.words Require lemmas fcp_defs.
From Galette.cakeml.pancake Require panLang.
From Galette.HOL.src.list.src.list Require extra.
From Galette.cakeml.semantics.ffi Require ffi.
From InitE.Baseline Require Submission.
From Galette.HOL.src.coretypes Require option.
From Galette.cakeml.compiler.encoders.asm Require asm.
From Galette.HOL.src.list.src Require list rich_list.
From Galette.cakeml.compiler.backend Require wordLang.
From Galette.cakeml.compiler.backend.proofs Require stack_removeProof.
From Stdlib Require ZArith Relations List Lia FunctionalExtensionality.
From Galette.cakeml.pancake.proofs Require pan_globalsProof.
From Stdlib.Logic Require Classical_Prop FunctionalExtensionality PropExtensionality.
Module QdfG.
Import Base.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem.
Import Ast.
Import Qab QT Qae.
Open Scope N_scope.
Import Parameters.
Import QxQ Qad QaVs.
  Definition YlNH {F}(start s:state 64 F)ws lo hi:Prop:=sourceBase<=lo/\ hi<=w2n ws/\ Yot start s ws lo hi.
Lemma YlNI {F}(start s:state 64 F)ws lo hi hp:YlNH start s ws lo hi ->Yn s hp ->w2n ws<=w2n hp ->w2n hp<=w2n Yy ->exists db arr n,memory s ws=panSem.Word db/\ YoM s db arr n lo hi/\ w2n arr+16*n<=w2n hp/\sourceBase<=lo/\hi<=w2n hp.
Proof.
intros(Base&Bound&_&_&_&_&_&db&arr&n&Cell&Extent&Registry)P H Top.
exists db,arr,n;split;[exact Cell|split;[|lia]].
apply(Registry s);[exists hp;split;[exact P|lia]|reflexivity|reflexivity|intros;reflexivity].
Qed.
End QdfG.
Module QdfH.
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
Import QT QJ QN QG.
Import words.
Import QG QQ Qah QJ QN QT Qab Qaw Qan Qby.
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
Import QG Qgr QN QT QQ QJ Qah QbY QwD QpE Qhj Qa3 QaH.
Import FrameIterationWork Qsy Qa2 Qem.
Import Qcl Qcn Qfl QcR QxJ Qj2 Qyl QaP QbM.
Import Qys QJ QyO Qzt QcR Qzw QdXb Qcg Qdf9 QdfB.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst panSem.evaluate evaluate_decls.
Local Abbreviation replay:=(Yh guestFn_compute_state_root).
Import Qaw Qcy Qb6 QcR QdfD QdfF.
Import Parameters.
Import Qan Qae Qad Qcy QAl Qaqw Qb6 QdZO QdIc QdfG.
Open Scope N_scope.
Theorem YlNJ:covered_starts(fun _ _ s0 k=>let start:=set_clock k s0 in forall en,reached QG.entry_call start replay en ->1<=clock en ->exists ws lo hi upper cache,YlNH start en ws lo hi/\ Yn en cache/\ w2n cache<=w2n Yy/\ w2n ws+8<=w2n upper/\ w2n upper+32<=w2n cache/\ FLOOKUP(globals en)(strlit "ws")=Some(ValWord ws) /\ YkLu en upper hi).
Proof.
refine(Ya8 _ _ _(Yab _ _ Ye5(Yab _ _ Ycn YkLD))).
intros input ctxt s0 k(D& (_&Pairs&_) & (_&_&_&_&Frames&_))start en Re Cut.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YQ guestAst _ s0 D)).
pose proof(Yaa _ _ _ D)as Base.
destruct(Yfa start M Base(Yfb _(proj1 M)Pairs))as(U&P).
destruct(YdxL input ctxt s0 k en D Re U P Frames)as(ws&lo&hi&bs&storage&upper&cache&H&Al&Lim&Out&Placed&Gap&Layout).
pose proof Layout as(_&Low&_&Hi&Older&Ws&Db&_).
assert(Floor:sourceBase<=lo)by(unfold sourceBase;change(w2n YG)with 2701132496 in Low;lia).
exists ws,lo,hi,upper,cache.
exact(conj(conj Floor(conj Hi Db))(conj H(conj Lim(conj Older(conj Gap(conj Ws(replay_is_quiet start en cache upper bs storage ws lo hi M Base(YXh input ctxt s0 k D)U P Pairs Re H Al Lim Out Placed Gap Layout))))))).
Qed.
End QdfH.
Module QdfI.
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
Import QcT Qdk Qav QJ Qab QN QT Qaq.
Local Abbreviation replay:=(Yh guestFn_compute_state_root).
Local Abbreviation mpt_in:=(Yh guestFn_mpt_from_witness).
Definition YlNK(p:prog 64):=match p with|DecCall m _ f _(Call None g _)=>bool_decide(m=strlit "root") &&bool_decide(f=strlit "decode_witness_to_mpt") &&bool_decide(g=strlit "mpt_new") |_=>false end.
Definition YlNL(f:funname):=bool_decide(f=strlit "mpt_from_witness").
Example ctor_origin:YBi YlNK Ymx YlNL/\ excludes_site(Yiw YlNK Ymx)(fun _=>true)replay=true/\YlNK replay=false.
Proof. Local Transparent guestAst. vm_compute;repeat split;reflexivity. Qed.
Lemma YlNM {F}(en s:state 64 F):code en=Yi ->reached replay en mpt_in s ->exists q site args ls rt,reached replay en q site/\ YJ q(strlit "mpt_from_witness")args/\ QJ.entry_call site(strlit "mpt_from_witness")args mpt_in ls rt/\ s=set_locals ls(dec_clock site).
Proof.
intros C At;destruct ctor_origin as((D&P) &G&Off).
destruct(Ygm _ _ _ D P replay en s mpt_in C G Off At eq_refl)as(q&site&Seen&_& [Bad|(n&args&ls&rt&N&Call&Enter& ->)]);[discriminate Bad|].
unfold YlNL in N;apply bool_decide_spec in N;subst n.
exists q,site,args,ls,rt;auto.
Qed.
End QdfI.
Module QdfJ.
Import Base.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem.
Import Ast.
Import Qab QT Qae.
Open Scope N_scope.
Import Parameters.
Import Qad QaVs.
Import QdfG QdfI QalW Qan7 QalV QdIc QJ Qbb Quw QQ QU.
Local Abbreviation replay:=(Yh guestFn_compute_state_root).
Local Abbreviation mpt_in:=(Yh guestFn_mpt_from_witness).
Lemma YlNN {F}(start en s:state 64 F)ws lo hi upper cache hp:mapped en ->YlNH start en ws lo hi ->Yn en cache ->w2n cache<=w2n Yy ->w2n ws+8<=w2n upper ->w2n upper+32<=w2n cache ->FLOOKUP(globals en)(strlit "ws")=Some(ValWord ws) ->YkLu en upper hi ->reached replay en mpt_in s ->Yn s hp ->exists db hash arr count,YoM s db arr count lo hi/\ w2n arr+16*count<=w2n hp/\hi<=w2n hp/\sourceBase<=lo/\ Ya s(strlit "db")db/\Ya s(strlit "root_hash")hash.
Proof.
intros M(Base&High&_&_&_&_&_&db&arr&count&Cell&Room&Protected)Heap Limit Older Gap Ws Quiet Re Ptr.
destruct(YlNM en s(proj1 M)Re)as(q&site&args&ls&rt&Visit&Here&Enter&Eq).
pose proof(Ydgt en site q args(proj1 M)Visit Here)as L.
assert(A:q<>replay)by(intros ->;destruct Here as(Bad&_);discriminate Bad).
assert(B:q<>YCu)by(intros ->;destruct Here as(Bad&_);discriminate Bad).
destruct(Quiet q site A B L)as((top&Hp&Floor&_) &Keep).
destruct(Ydo0 en site q args mpt_in ls rt cache ws db M Heap Limit Ws Cell ltac:(lia)Visit Here Enter)as(_&_&D&_&hash&H).
subst s;change(Yn site hp)in Ptr;unfold Yn in Ptr;rewrite Ptr in Hp;injection Hp as<-.
exists db,hash,arr,count;split.
- apply Protected.
+exists hp;split;[exact Ptr|split;[lia|]].
destruct(Quiet q site A B L)as((v&V&_&End) &_);rewrite Ptr in V;injection V as<-;exact End.
+exact(YbH _ _ _ _ Re).
+exact(Quw.reached_byte_order _ _ _ _ Re).
+intros a Low Fit;apply Keep;lia.
- split;[lia|split;[lia|exact(conj Base(conj D H))]].
Qed.
End QdfJ.
Module QdfK.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import QN QU QQ Qar QtU Qa12.
Open Scope N_scope.
Local Opaque Yi evaluate.
Import asm.
Import QT Q53.
Import Ast.
Import Parameters.
Import Qa18 Qa0Y QgX Q7F QaC Qa17 Qa7 Qa1C QdXt QdXs.
Definition due(mode:N):N:=if mode=? 1 then 52 else 130.
Definition charge {F} (mode:N)(t:state 64 F):N:=if mode=? 1 then 52 else if mode=? 0 then if bool_decide(Ya t YeL(n2w 2))then 1 else 130 else 130.
Lemma charge_zero {F}(t:state 64 F):charge 0 t<=130.
Proof. unfold charge;destruct(bool_decide _);cbn;lia. Qed.
Definition pending(mode:N):N:=if mode=? 1 then 52 else if mode=? 2 then 182 else 0.
Definition residual(hp:word 64):N:=(2952790016-w2n hp).
  Definition frame_due f:=match f with ExtensionFrame=>0|BranchFrame i=>183*(15-i)+130 end.
Fixpoint stack_due(fs:list witness_frame):N:=match fs with[]=>0|f::rest=>frame_due f+stack_due rest end.
Definition tally bytes fs mode:=7*bytes+stack_due fs+pending mode+420.
Lemma funded_frame(hp next:word 64)f fs fp sp:YbD next fp sp ->w2n hp+(match f with ExtensionFrame=>32|BranchFrame _=>448 end)<=w2n next ->tally(residual next) (f::fs)2+52<=tally(residual hp)fs 1.
Proof.
intros(_&H&_)Fund;change(w2n next<=2952790016)in H.
unfold tally,residual;change(pending 2)with 182;change(pending 1)with 52;destruct f;cbn[stack_due frame_due];lia.
Qed.
Theorem paid_iteration_decreases {F} (s t:state 64 F)hp fp sp root fs:mapped s ->YaH s hp fp sp ->YbD hp fp sp ->Ya s YbB root ->Ya s YeL(n2w 1) ->witness_chain(memory s) (w2n sp)scratchEnd root fs ->branch_owners(memory s)root fs(w2n hp) ->evaluate(snd YhK,s)=(None,t) ->exists hp' sp' root' fs' mode,w2n hp<=w2n hp' /\ YaH t hp' fp sp' /\ YbD hp' fp sp' /\ Ya t YbB root' /\ Ya t YeL(n2w mode) /\ witness_chain(memory t) (w2n sp')scratchEnd root' fs' /\ branch_owners(memory t)root' fs' (w2n hp') /\ ((mode=2/\ fs'<>[]) \/YaH8 t mode hp') /\ tally(residual hp')fs' mode+52<=tally(residual hp)fs 1.
Proof.
intros M Ptr O Top Mode Chain Owners E;rewrite(YaHY s Mode)in E.
destruct(Yhn _ _ _ _ _ _ _ E)as(args&pc&ls&rt&val&z&u&Args&L&Run&Tail& ->).
rewrite(proj1 M)in L.
destruct(paid_step_call _ _ _ _(dec_clock s)z hp fp sp root fs val L M Ptr O Chain Owners Run)as(next&Rise&Post).
set(entry:=set_var(strlit "d")val(set_locals(locals s)z))in*.
assert(D:FLOOKUP(locals entry) (strlit "d")=Some val)by(unfold entry;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity).
assert(T:Ya entry YbB root)by(unfold entry,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact Top).
match goal with|- ?goal=>assert(Child:forall child,val=panSem.RStruct[ValWord(n2w 0);ValWord child] ->w2n child+32<=w2n next ->YaH z next fp sp ->YbD next fp sp ->witness_chain(memory z) (w2n sp)scratchEnd root fs ->branch_owners(memory z)root fs(w2n next) ->goal)end.
{ intros child Val Bound Pt Ot Ch Own;rewrite Val in D.
pose proof(YaHZ entry u child D Tail)as ->.
exists next,sp,root,fs,0;split;[exact Rise|split;[exact Pt|split;[exact Ot|]]].
assert(Done:forall k w,strlit "d"<>k ->Ya(set_var YeL(ValWord(n2w 0)) (set_var(strlit "result") (ValWord child)entry))k w ->Ya(YcX s(set_var YeL(ValWord(n2w 0)) (set_var(strlit "result") (ValWord child)entry)) (strlit "d"))k w)by(intros;apply YcJ;assumption).
split;[apply Done;[discriminate|unfold Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;exact T]|].
split;[apply Done;[discriminate|unfold Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity]|split;[exact Ch|split;[exact Own|split]]].
- right;left;split;[reflexivity|exists child;split;[apply Done;[discriminate|unfold Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;reflexivity]|exact Bound]].
- unfold tally,residual;change(pending 0)with 0;change(pending 1)with 52;lia. }
destruct Post as[(Val&Pt&Ot&Ch&Own)|[(child&Val&Room&Pt&Ot&Ch&Own)|(f&Fund&New&q0&V0&Owner&Own)]].
- apply(Child(n2w 0)Val);try assumption;change(32<=w2n next);destruct Ot as(Floor&_);change(2701131776<=w2n next)in Floor;lia.
- apply(Child child Val);try assumption;lia.
- destruct New as(q&Val&NZ&Floor&Room&Pt&Ot&Fields&Ch).
rewrite Val in V0;injection V0 as<-;rewrite Val in D.
pose proof(YaHa entry u q D Tail)as Install.
assert(Lim:w2n sp<=scratchEnd)by(destruct O as(_&_&_&_&B&_);exact B).
destruct(YaAE entry u(ValWord(n2w 1))q root(w2n fp) (w2n sp)scratchEnd fs f D T NZ Floor Room Lim ltac:(vm_compute;discriminate)Fields Ch Install)as(Live&Top' &Mode' &Slot&G&Rank).
pose proof(YaHF entry u(ValWord(n2w 1))q root(w2n sp)scratchEnd fs f(w2n next)D T NZ Room Lim ltac:(vm_compute;discriminate)Fields Owner Ch Own Install)as Owners'.
exists next,q,q,(f::fs),2;split;[exact Rise|split;[change(YaH u next fp q);unfold YaH;rewrite G;exact Pt|split;[exact Ot|]]].
split;[apply YcJ;[discriminate|exact Top']|split;[apply YcJ;[discriminate|exact Mode']|split;[exact Live|split;[exact Owners'|split;[left;split;[reflexivity|discriminate]|exact(funded_frame _ _ _ _ _ _ Ot Fund)]]]]].
Qed.
End QdfK.
Module QdfL.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import QN QU QQ Qar Qad QtU Qa12.
Open Scope N_scope.
Local Opaque Yi evaluate.
Import asm.
Import QT Q5o Q53.
Import Ast.
Import Parameters.
Import Qa0z QbC Qa1H Qa1D QgX Q7F Qa18 Qf0 Qa1I QdXv QdXs QdfK.
  Definition funded {F} (s:state 64 F)rank:= ((exists hp fp sp,YaH s hp fp sp/\ rank=7*residual hp) /\ Ya s go_key(n2w 0)) \/exists hp fp sp root fs mode,Yro s hp fp sp root fs mode/\ rank=tally(residual hp)fs mode.
Lemma funded_branch {F} (s t:state 64 F)hp fp sp root rv slot fs:Yro s hp fp sp root(BranchFrame slot::fs)0 ->Ya s(strlit "result")rv ->w2n rv+32<=w2n hp ->evaluate(snd YhK,s)=(None,t) ->exists rank,rank+QdfK.charge 0 t<=tally(residual hp) (BranchFrame slot::fs)0/\ funded t rank.
Proof.
intros(M&P&O&Top&Md&Ch&Own&_)Child Bound Run.
destruct(proj1 Own)as(br&Br&Room).
assert(Space:w2n hp<=w2n sp)by(destruct O as(_&H&L&R&_);lia).
assert(Cap:scratchEnd<=dimword 64)by(vm_compute;discriminate).
destruct(YaFq s t hp fp sp scratchEnd br root rv slot fs(residual hp)M P O Top Child Md Br ltac:(lia)ltac:(lia)Cap Ch Run)as(newtop&frames&mode&T&Mode&Pt&Live&Rank&Cases).
destruct(YaHo s t hp fp sp scratchEnd br root rv slot fs M P O Top Child Md Br ltac:(lia)ltac:(lia)Cap Ch Own Run)as(owner&H&Kept).
unfold Ya in H;rewrite T in H;injection H as<-.
exists(tally(residual hp)frames mode);split;[|right;exists hp,fp,sp,newtop,frames,mode;split;[|reflexivity]].
{ destruct Cases as[(Lt&_& -> & ->)|(_&_& -> & ->)];unfold tally;cbn[stack_due frame_due];change(pending 0)with 0.
- change(pending 2)with 182.
assert(Z:QdfK.charge 0 t=1)by(unfold QdfK.charge;rewrite(proj2(bool_decide_spec _)Mode);reflexivity).
lia.
- pose proof(QdfK.charge_zero t);lia. }
split;[exact(YI _ _ _ _ Run M)|split;[exact Pt|split;[exact O|split;[exact T|split;[exact Mode|split;[exact Live|]]]]]].
unfold YaHk in Kept;destruct Cases as[(Lt&_& -> & ->)|(-> &Result& -> & ->)].
- rewrite(proj2(N.ltb_lt _ _)Lt)in Kept;split;[exact Kept|left;split;[reflexivity|discriminate]].
- split;[exact Kept|right;left;split;[reflexivity|exists br;split;[exact Result|lia]]].
Qed.
Lemma funded_progress {F} (s t:state 64 F)hp fp sp root fs mode:Yro s hp fp sp root fs mode ->evaluate(snd YhK,s)=(None,t) ->exists rank,rank+QdfK.charge mode t<=tally(residual hp)fs mode/\ funded t rank.
Proof.
intros Config Run;pose proof Config as(M&P&O&Top&Md&Ch&Own&Kind).
assert(Mt:mapped t)by exact(YI _ _ _ _ Run M).
assert(Cap:scratchEnd<=dimword 64)by(vm_compute;discriminate).
destruct Kind as[(-> &Nonempty)|[(-> &child&Res&Room)| ->]].
- destruct fs as[|f fs];[contradiction|].
destruct(YaHD s t hp fp sp scratchEnd root f fs(residual hp)M P O Top Md Cap Ch Own Run)as(next&mode&Rise&Pt&Ot&T&Mode&Ct&Ow&Pending&Rank).
exists(tally(residual next) (f::fs)mode);split;[unfold Yph in Rank;assert(D:mode=0 \/mode=1)by lia;destruct D as[->| ->];unfold tally,residual;change(QdfK.charge 2 t)with 130;change(pending 2)with 182;try change(pending 1)with 52;try change(pending 0)with 0;lia|right;exists next,fp,sp,root,(f::fs),mode;split;[|reflexivity]].
unfold Yro;repeat first[assumption|split];right;exact Pending.
- destruct fs as[|f fs].
+change(root=n2w 0)in Ch;subst root;rewrite(YaA7 s Md Top)in Run.
destruct(Yc5 _ _ _ _ Run)as(w& [= <-] & ->).
exists(7*residual hp);split;[unfold tally;match goal with|- context[QdfK.charge 0 ?u]=>pose proof(QdfK.charge_zero u)end;lia|left;split;[exists hp,fp,sp;split;[exact P|reflexivity]|unfold Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity]].
+destruct f as[|slot];[|exact(funded_branch s t hp fp sp root child slot fs Config Res Room Run)].
assert(Safe:w2n child+32<=w2n sp)by(destruct O as(_&H&L&R&_);lia).
destruct(YaFy s t hp fp sp scratchEnd root child fs(residual hp)M P O Top Res Md Safe Cap Ch Run)as(prev&T&R&Mode&Pt&Ot&Size&Ct&Rank).
pose proof(YaHe s t hp fp sp scratchEnd root child fs M P O Top Res Md Safe Cap Ch Own Run prev T)as Kept.
exists(tally(residual(Yac hp(n2w 56)))fs 0);split;[pose proof(proj1(proj2 Ot))as Upper;change(w2n(Yac hp(n2w 56))<=2952790016)in Upper;unfold tally,residual;cbn[stack_due frame_due];match goal with|- context[QdfK.charge 0 ?u]=>pose proof(QdfK.charge_zero u)end;lia|right;exists(Yac hp(n2w 56)),fp,sp,prev,fs,0;split;[|reflexivity]].
unfold Yro;repeat first[assumption|split];right;left;split;[reflexivity|exists hp;split;[exact R|lia]].
- destruct(paid_iteration_decreases s t hp fp sp root fs M P O Top Md Ch Own Run)as(next&sp' &top&fs' &mode&_&Pt&Ot&T&Mode&Ct&Ow&Next&Rank).
eexists;split;[exact Rank|right;exists next,fp,sp',top,fs',mode;split;[|reflexivity]].
unfold Yro;repeat first[assumption|split].
Qed.
End QdfL.
Module QdfM.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import QN QQ Qsg QtU Qa12.
Open Scope N_scope.
Local Opaque Yi evaluate.
Import asm.
Import QT Q53.
Import Ast.
Import Parameters.
Import QaZ Qf0 Qbn Qao Qa8 Qcg.
Import Q7t QbM.
Import extra.
Import QdXz QdTu.
Definition YlNO i:=RField i(Var Local(strlit "it")):exp 64.
Definition guard:prog 64:=If(Cmp Equal(YlNO 0) (panLang.Const(n2w 0))) (Seq(If(Cmp Equal(YlNO 2) (panLang.Const(n2w 0))) (panLang.Return(panLang.RStruct[panLang.Const(n2w 0);panLang.Const(n2w 0)]))panLang.Skip) (panLang.Call(Some(None,None)) (strlit "mpt_fail") [panLang.Const(n2w 4)]))panLang.Skip.
Lemma guard_same {F} (s t:state 64 F):mapped s ->evaluate(guard,s)=(None,t) ->s=t.
Proof.
intros M E;unfold guard in E;rewrite evaluate_eqn in E;cbn[evaluate_body]in E.
destruct(eval s _)as[[[w]| | ]|];try discriminate E;destruct(negb _).
- destruct(QaZ.Ya5 _ _ _ _ E)as(u&First&Bad).
exfalso;exact(Y5S _ _ _ _(proj1(YI _ _ _ _ First M))Bad I).
- rewrite evaluate_eqn in E;cbn[evaluate_body]in E;injection E;auto.
Qed.
Definition YlNP(f:mlstring):option N:=if bool_decide(f=strlit "mpt_fail")then Some 10 else None.
Lemma YlNQ {F}:@Ydq F YlNP.
Proof.
intros f ps b sh n D Q;unfold YlNP in Q;destruct(bool_decide _)eqn:B;[|discriminate].
apply bool_decide_spec in B;subst f;rewrite mpt_fail_lookup in D;injection D as _<- _;injection Q as<-.
assert(Z:@Ydq F(fun _=>None))by(intros ? ? ? ? ? ? X;discriminate X).
assert(C:exists n,Yda(fun _=>None)(Yh guestFn_mpt_fail)=Some n/\ n<=10)by(vm_compute;eexists;split;[reflexivity|discriminate]).
destruct C as(n&C&L);intros a r c k P Run G X;exact(N.le_trans _ _ _(YdY _ Z _ _ C a r c k P Run G X)L).
Qed.
Lemma YlNR {F} : @Yb1 F YA guard 1000.
Proof.
assert(Q:exists n,Yda YlNP guard=Some n/\ n<=1000)by(vm_compute;eexists;split;[reflexivity|discriminate]).
destruct Q as(n&Q&A);intros a r c k P Run G X;exact(N.le_trans _ _ _(YdY _ YlNQ _ _ Q a r c k P Run G X)A).
Qed.
End QdfM.
Module QdfN.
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
Import QaP QeQ Qay QbM QT QN Qds Qg3 QrN QA0 QBr QCE QDr QdJK QdJJ QnR Q8A QdXz QdZ4 QdZ6 QdZA Qdar Qdas Qdag Q7j.
Open Scope N_scope.
Open Scope hol_string_scope.
Local Opaque evaluate Yi guestAst source_work.
  Definition YlNS:spec:=fun vs w kx kr=>match vs with[panSem.Val(Word p);panSem.Val(Word len)]=>(forall k,kx k) /\ forall a n w' k,w2n n<=w2n len ->k<=1000+count_steps(w2n len)+540*w2n n ->kr(panSem.RStruct[ValWord a;ValWord n])w' k|_=>False end.
Ltac look:=repeat first[progress visit|progress unfold count_spec,slot_spec,Ye4,priced].
Section Tails.
Variable F:Type.
Local Abbreviation spec_ok:=(@spec_ok F).
Definition YlNT(count len:word 64)(l:env)(_:world)(a:N):Prop:=exists o i arr p,l=[(strlit "off",ValWord o);(strlit "i",ValWord i);(strlit "arr",ValWord arr);(strlit "count",ValWord count);(strlit "p",ValWord p);(strlit "len",ValWord len)] /\ w2n i<=w2n count/\w2n count<=w2n len/\a<=500+count_steps(w2n len)+540*w2n i.
Theorem YlNU:spec_ok(strlit "rlp_list_to_slices")YlNS.
Proof.
apply(body_ok F list_table 60 _ _ _ _ _(list_table_ok F)(Qdag.YlFW)eq_refl);intros vs w kx kr Sh H.
destruct vs as[|[[p]|?|? ?][|[[len]|?|? ?][|? ?]]];try discriminate Sh;try contradiction;destruct H as(Hx&Hr).
unfold guestFn_rlp_list_to_slices;open_step;unfold list_table;look;unfold after,room_cost in*;try solve[apply Hx].
all:match goal with K:_<=count_steps _,Sz:w2n ?n<=YiW ?p0 0 ?b0|-goes _ _(While _ _)_ _ _ _ _ _ _=>pose proof(N.le_trans _ _ _ Sz(YlFL p0 b0));apply YlFM in K;apply(Ye2(YlNT n len))end.
{ eexists _,_,_,_;split;[reflexivity|];change(w2n(n2w 0:word 64))with 0;split;[lia|split;[assumption|lia]]. }
intros l u c(o&i&arr&q& -> &Li&Ln&Lc);reduce;look;unfold after,slot_cost in*;tests;try solve[apply Hx].
all:try solve[apply Hr;[assumption|lia]].
all:match goal with|-context[YlNT ?n _]=>assert(E:w2n(i+n2w 1)%w=w2n i+1)by(apply YMP;pose proof(Yi8 n);lia)end.
all:eexists _,_,_,_;split;[reflexivity|rewrite E;split;[lia|split;[assumption|lia]]].
Qed.
  Definition key_step:N:=2600+copy_most.
Definition row_specs:specs:=[(strlit "rlp_list_to_slices",YlNS);(strlit "alloc",Ye4 84);(strlit "memcpy",guarded fits copy_price YkQF); (strlit "tx_fixed_bytes",field field_cost 2000(fun _=>True));(strlit "tx_scalar_word",field field_cost 5000(fun _=>True));(strlit "tx_scalar_u256",field field_cost 12000(fun _=>True))].
Lemma row_specs_ok:@specs_ok F row_specs.
Proof.
apply specs_cons;[exact YlNU|].
apply specs_cons;[apply(QA0.fixed_spec F _ _ _ _ _ alloc_decl);vm_compute;reflexivity|].
apply specs_cons;[apply YkQI|].
apply specs_cons;[apply fixed_item_ok|apply specs_cons;[apply scalar_word_ok|apply specs_cons;[apply scalar_wide_ok|apply specs_nil]]].
Qed.
End Tails.
Ltac els:=match goal with| |- context[EL 0(?a::?r)]=>change(EL 0(a::r))with a| |- context[EL 1(?a::?b::?r)]=>change(EL 1(a::b::r))with b| |- context[EL 2(?a::?b::?c::?r)]=>change(EL 2(a::b::c::r))with c end;cbv iota beta.
Ltac freed Hx:=repeat first[progress look|els|progress unfold field,guarded,YlNS|pairs|open_guard|settle|short_copy|solve[apply Hx]].
End QdfN.
Module QdfO.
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
Import QaP QeQ Qay QbM QT QN Qds QrN QA0 QBr QCE QDr QdJK QdJJ QnR Q8A QdXz QdZ4 QdZ6 QdZA Qdar Qdas Qdag Q7j QdfN.
Open Scope N_scope.
Open Scope hol_string_scope.
Local Opaque evaluate Yi guestAst source_work.
  Section Tails.
Variable F:Type.
Definition YlNV:prog 64:=match Yh guestFn_decode_access_list with|DecCall _ _ _ _(DecCall _ _ _ _(Dec _ _ _(Seq(While _(DecCall _ _ _ _(Seq _(DecCall _ _ _ _(Seq _(DecCall _ _ _ _(DecCall _ _ _ _ q)))))) )_)))=>q|_=>panLang.Skip end.
Definition YlNW n:N:=5000+count_steps n+(540+key_step)*n.
Definition walking(E:env)n c a0(l:env)(_:world)(a:N):Prop:=exists j:word 64,w2n j<=w2n(n:word 64) /\l=upd(strlit "j")(ValWord j)E/\a<=a0+c*w2n j.
Theorem YlNX a0 n w:forall kx:N ->Prop,(forall k,kx k) ->goes row_specs 60 YlNV[(strlit "sl",panSem.RStruct[ValWord a0;ValWord n])]w 0 kx(fun _ _ _=>True) (fun _ _ k=>k<=YlNW(w2n n)) (fun _ _ _=>True).
Proof.
intros kx Hx;unfold YlNV,guestFn_decode_access_list,row_specs;cbn[Yh body].
freed Hx.
match goal with|- goes _ _(While _ _) ?E _ ?a _ _ _ _=>match E with context[(strlit "slots",panSem.RStruct[_;panSem.Val(Word ?m)])]=>assert(Few:w2n m<=w2n n)by assumption;assert(Start:a<=2000+count_steps(w2n n)+540*w2n m)by(unfold after in*;lia);revert Start;generalize a;intros a1 Start;apply(Ye2(walking E m key_step a1));[exists(n2w 0);split;[change(w2n(n2w 0:word 64))with 0;lia|split;[reflexivity|lia]]|]end end.
intros l u b(j&Lj& -> &Pay);match type of Lj with _<=w2n ?x=>rename x into m end;reduce;split;[apply Hx|split;intro G].
all:freed Hx.
1:{ tests;assert(E:w2n(j+n2w 1)%w=w2n j+1)by(apply YMP;pose proof(Yi8 m);lia).
exists(j+n2w 1)%w;split;[rewrite E;lia|split;[reflexivity|rewrite E;unfold after,key_step in*;lia]]. }
all:unfold after,YlNW,key_step in*;nia.
Qed.
Definition YlNY:prog 64:=match Yh guestFn_decode_authorizations with|DecCall _ _ _ _(DecCall _ _ _ _(Dec _ _ _(Seq(While _(DecCall _ _ _ _(Seq _ q)))_)))=>q|_=>panLang.Skip end.
Definition YlNZ n:N:=70000+count_steps n+540*n.
Theorem YlNa f a0 n z w:forall kx:N ->Prop,(forall k,kx k) ->goes row_specs 60 YlNY[(strlit "it",panSem.RStruct[ValWord f;ValWord a0;ValWord n;ValWord z])]w 0 kx(fun _ _ _=>True) (fun _ _ k=>k<=YlNZ(w2n n)) (fun _ _ _=>True).
Proof.
intros kx Hx;unfold YlNY,guestFn_decode_authorizations,row_specs;cbn[Yh body].
freed Hx.
all:unfold after,YlNZ in*;lia.
Qed.
End Tails.
End QdfO.
Module QdfP.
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
Import QaZ QQ Qdd QhC QZ.
Import Parameters SourceSemantics.
Import QVa Qad ProtectedGlobal.
Import Q7j QWx Qa7 Qo0.
Import Qa0Z QyP QaWX Qar QcGF QcGH Qao Qay QbM QeQ QaP Qds Qg3 QdXz QdZ4 QdZ6 Qdar Qdas Qdag QdfN QdfO.
Import FrameIterationWork(YMn).
Import MappedSelectedCopy(normal_bind_grades).
Open Scope N_scope.
Open Scope hol_string_scope.
Local Opaque evaluate Yi guestAst source_work.
  Lemma YlNb {F} g eid arg tail(s t:state 64 F)k:evaluate(Seq(If g(Raise eid arg)panLang.Skip)tail,s)=(None,t) ->source_work YA(Seq(If g(Raise eid arg)panLang.Skip)tail)s=Some k ->exists h,eval s g=Some(ValWord(n2w 0)) /\evaluate(tail,s)=(None,t) /\source_work YA tail s=Some h/\k=1+((YA(If g(Raise eid arg)panLang.Skip)+1)+h).
Proof.
intros E W0;destruct(Yhm1 _ _ _ _ _ _ E)as(Z&Tail).
destruct(YMn _ _ _ _ _ E W0)as(u&j&h&G&J&Run&H& ->).
assert(Eq:evaluate(If g(Raise eid arg)panLang.Skip,s)=(None,s)).
{ rewrite evaluate_eqn;cbn[evaluate_body];rewrite Z;cbn[ValWord];rewrite(proj2(bool_decide_spec _)eq_refl);cbn[negb];rewrite evaluate_eqn;reflexivity. }
rewrite Eq in G;injection G as<-;exists h;split;[exact Z|split;[exact Tail|split;[exact H|]]].
assert(Ij:source_work YA(If g(Raise eid arg)panLang.Skip)s=Some(YA(If g(Raise eid arg)panLang.Skip)+1)).
{ rewrite YaO;cbn[work_layer];rewrite Z;cbn[ValWord];rewrite(proj2(bool_decide_spec _)eq_refl);cbn[negb];rewrite ?YaO;cbn[work_layer];reflexivity. }
rewrite Ij in J;injection J as<-;lia.
Qed.
Lemma YlNc f n:YlFN f n<=count_steps(w2n n).
Proof. unfold YlFN;destruct(decide _);lia. Qed.
Lemma count_mono a b:a<=b ->count_steps a<=count_steps b.
Proof. unfold count_steps,count_rate;lia. Qed.
Lemma one_name {F}(s:state 64 F)x v:FLOOKUP(locals s)x=Some v ->env_is s[(x,v)].
Proof. intros H y v0 u;cbn[assoc];destruct(Yc8 y x)as[->|D];[intros[= <-];rewrite H;intros[= <-];reflexivity|discriminate]. Qed.
  Theorem entry_head {F}(s t:state 64 F)hp fp sp i arr cnt lo hi sh q k:mapped s ->YaH s hp fp sp ->YbD hp fp sp ->Ya s(strlit "i")i ->FLOOKUP(locals s)(strlit "lst")=Some(panSem.RStruct[ValWord arr;ValWord cnt]) ->Yrp s arr(w2n cnt)lo hi ->w2n i<w2n cnt ->hi<=w2n hp ->evaluate(DecCall(strlit "it")sh(strlit "rlp_item")Yhm3 q,s)=(None,t) ->source_work YA(DecCall(strlit "it")sh(strlit "rlp_item")Yhm3 q)s=Some k ->exists f a n x(z u:state 64 F)h n1,evaluate(q,set_var(strlit "it")(panSem.RStruct[ValWord f;ValWord a;ValWord n;ValWord x])(set_locals(locals s)z))=(None,u) /\ source_work YA q(set_var(strlit "it")(panSem.RStruct[ValWord f;ValWord a;ValWord n;ValWord x])(set_locals(locals s)z))=Some h/\ k<=1100+count_steps(w2n n)+h/\lo<=w2n a/\w2n a+w2n n<=hi/\ mapped z/\YaH z n1 fp sp/\YbD n1 fp sp/\w2n hp<=w2n n1.
Proof.
intros M Ptr O I Lst Desc Ic Hi E W0.
pose proof(w2n_lt hp)as Hfit.
destruct(normal_bind_grades _ _ _ _ _ _ _ _ E W0)as(vs&pc&ls&rt&val&z&u&j&h&Args&Look&Call&J&Body&H& ->).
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
assert(Low0:w2n(n2w 0:word 64)+8<=w2n hp)by(change(8<=w2n hp);pose proof(proj1 O)as Hb;unfold sourceBase in Hb;lia).
destruct(YbC0(strlit "rlp_item")_ pc ls rt(set_locals ls(dec_clock s))z _(n2w 0)ltac:(vm_compute;reflexivity)Look M Call _ _ _ Ptr O Low0)as(n1&P1&O1&G1&_).
pose proof(YI _ _ _ _ Call M)as M1.
pose proof Look as Known;unfold lookup_code in Known;rewrite item_known in Known;destruct(_&&_)%bool in Known;[injection Known as<- <- <-|discriminate Known].
lazymatch type of Call with evaluate(_,?st)=_=>set(c1:=st)in Call,J end.
pose proof(run_paid F _ _ _ _ _ c1 z[ValWord src;ValWord bytes]_ j(fun v k=>exists f a n x,v=panSem.RStruct[ValWord f;ValWord a;ValWord n;ValWord x] /\k<=1000+YlFN f n) (YlFS F)item_known M eq_refl eq_refl(fun w=>conj(fun _=>Logic.I)(fun f a n x w' k Hk=>ex_intro _ f(ex_intro _ a(ex_intro _ n(ex_intro _ x(conj eq_refl Hk))))))Call J)as(f0&a0&n0&x0&Result&Jb).
injection Result as<- <- <- <-.
pose proof(YlNc tag size)as Lp.
exists tag,payload,size,total,z,u,h,n1;split;[exact Body|split;[exact H|split;[|split;[lia|split;[lia|split;[exact M1|split;[exact P1|split;[exact O1|exact G1]]]]]]]].
assert(St:YA(DecCall(strlit "it")sh(strlit "rlp_item")Yhm3 q)<=100)by(clear;unfold YA,Yhm3,Yhm2;cbn[operand_steps List.fold_right N.eqb];vm_compute;discriminate).
lia.
Qed.
Import Q5z Qiw Qad QrN Q8A QdXz QdZ4.
Definition list_len:spec:=fun vs w kx kr=>match vs with[panSem.Val(Word p);panSem.Val(Word j)]=>(forall k,kx k) /\ forall a n w' k,k<=1300+count_steps(w2n n) ->kr(panSem.RStruct[ValWord a;ValWord n])w' k|_=>False end.
Definition YlNd:specs:=[(strlit "rlp_item",item_paid)].
Lemma YlNe F:@specs_ok F YlNd.
Proof. apply specs_cons;[exact(YlFS F)|apply specs_nil]. Qed.
Theorem YlNf F:@spec_ok F(strlit "tx_list_item")list_len.
Proof.
apply(body_ok F YlNd 60 _ _ _ _ _(YlNe F)Yhm7 eq_refl);intros vs w kx kr Sh H.
destruct vs as[|[[p]|?|? ?][|[[len]|?|? ?][|? ?]]];try discriminate Sh;try contradiction;destruct H as(Hx&Hr).
unfold guestFn_tx_list_item;open_step;unfold YlNd,item_paid;look;unfold after in*;try solve[apply Hx].
all:repeat els;repeat split;intros;try solve[apply Hx].
all:apply Hr;match goal with|-context[count_steps(w2n ?n)]=>match goal with K:_<=1000+YlFN ?f n|- _=>pose proof(YlNc f n);lia end end.
Qed.
Definition YlNg n:N:=80000+2*count_steps n+540*n.
Theorem YlNh {F}(s t:state 64 F)hp fp sp i arr cnt lo hi sh e g k:mapped s ->YaH s hp fp sp ->YbD hp fp sp ->Ya s(strlit "i")i ->FLOOKUP(locals s)(strlit "lst")=Some(panSem.RStruct[ValWord arr;ValWord cnt]) ->Yrp s arr(w2n cnt)lo hi ->w2n i<w2n cnt ->hi<=w2n hp ->let row:=DecCall(strlit "it")sh(strlit "rlp_item")Yhm3(Seq(If g(Raise e(panLang.Const(n2w 20)))panLang.Skip)YlNY)in evaluate(row,s)=(None,t) ->source_work YA row s=Some k ->k<=100+YA(If g(Raise e(panLang.Const(n2w 20)))panLang.Skip)+YlNg(hi-lo).
Proof.
intros M Ptr O I Lst Desc Ic Hi row E W0.
destruct(entry_head s t hp fp sp i arr cnt lo hi sh _ k M Ptr O I Lst Desc Ic Hi E W0)as(f&a&n&x&z&u&h&n1&Body&H&Le&Lo&Up&M1&_).
lazymatch type of Body with evaluate(_,?st)=_=>set(st1:=st)in*end.
destruct(YlNb _ _ _ _ _ _ _ Body H)as(h1&_&Body1&H1& ->).
assert(Ia:FLOOKUP(locals st1)(strlit "it")=Some(panSem.RStruct[ValWord f;ValWord a;ValWord n;ValWord x]))by(unfold st1;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity).
pose proof(goes_sound row_specs 60(row_specs_ok F)YlNY st1 _ _ 0 _ _ _ _ M1(one_name st1 _ _ Ia) (YB4 _ st1) (YlNa f a n x _(fun _=>True)(fun _=>Logic.I))_ _ _ Body1 ltac:(discriminate)H1)as Out.
cbn[outcome]in Out;destruct Out as(? & ? &_&_&Q);rewrite N.add_0_l in Q.
pose proof(count_mono(w2n n)(hi-lo)ltac:(lia));unfold YlNZ,YlNg in*;lia.
Qed.
  Lemma YlNi a b:a<=b ->YlNW a<=YlNW b.
Proof. intro H;unfold YlNW;pose proof(count_mono a b H);pose proof(N.mul_le_mono_l a b(540+key_step)H);lia. Qed.
Definition YlNj n:N:=20000+4*count_steps n+YlNW n.
Theorem YlNk {F}(s t:state 64 F)hp fp sp i arr cnt lo hi k:mapped s ->YaH s hp fp sp ->YbD hp fp sp ->Ya s(strlit "i")i ->FLOOKUP(locals s)(strlit "lst")=Some(panSem.RStruct[ValWord arr;ValWord cnt]) ->Yrp s arr(w2n cnt)lo hi ->w2n i<w2n cnt ->hi<=w2n hp ->evaluate(YBB,s)=(None,t) ->source_work YA YBB s=Some k ->k<=YlNj(hi-lo).
Proof.
intros M Ptr O I Lst Desc Ic Hi E W0;pose proof(w2n_lt hp)as Hfit.
assert(Shape:exists sh1 e1 a1 sh2 e2 a2 sh4,YBB=DecCall(strlit "it")sh1(strlit "rlp_item")Yhm3(Seq(If(Cmp asm.NotEqual(RField 0(Var Local(strlit "it")))(panLang.Const(n2w 1)))(Raise e1(panLang.Const a1))panLang.Skip) (DecCall(strlit "ent")sh2(strlit "rlp_list_to_slices")[RField 1(Var Local(strlit "it"));RField 2(Var Local(strlit "it"))] (Seq(If(Cmp asm.NotEqual(RField 1(Var Local(strlit "ent")))(panLang.Const(n2w 2)))(Raise e2(panLang.Const a2))panLang.Skip) (DecCall(strlit "addr")One(strlit "tx_fixed_bytes")[RField 0(Var Local(strlit "ent"));panLang.Const(n2w 0);panLang.Const(n2w 20)] (DecCall(strlit "sl")sh4(strlit "tx_list_item")[RField 0(Var Local(strlit "ent"));panLang.Const(n2w 1)]YlNV))))))by(do 7 eexists;reflexivity).
destruct Shape as(sh1&e1&a1&sh2&e2&a2&sh4&Shape);rewrite Shape in E,W0;clear Shape.
destruct(entry_head s t hp fp sp i arr cnt lo hi _ _ k M Ptr O I Lst Desc Ic Hi E W0)as(tag&payload&size&total&z&u&h&n1&Body&H&Le&Lo&Up&M1&P1&O1&G1).
lazymatch type of Body with evaluate(_,?st)=_=>set(st1:=st)in*end.
destruct(YlNb _ _ _ _ _ _ _ Body H)as(h1&_&Body1&H1& ->);clear Body H.
destruct(normal_bind_grades _ _ _ _ _ _ _ _ Body1 H1)as(vs2&pc2&ls2&rt2&val2&z2&u2&j2&h2&Args2&Look2&Call2&J2&Body2&H2& ->).
assert(Ia:FLOOKUP(locals st1)(strlit "it")=Some(panSem.RStruct[ValWord tag;ValWord payload;ValWord size;ValWord total]))by(unfold st1;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity).
cbn[extra.OPT_MMAP eval]in Args2;rewrite Ia in Args2;cbn in Args2;injection Args2 as<-.
assert(C1:code st1=Yi)by exact(proj1 M1).
unfold lookup_code in Look2;rewrite C1,slices_lookup in Look2;destruct(_&&_)%bool in Look2;[injection Look2 as<- <- <-|discriminate Look2].
lazymatch type of Call2 with evaluate(_,?st)=_=>set(c2:=st)in Call2 end.
assert(Pp:Ya c2(strlit "p")payload)by(unfold c2,Ya;cbn[set_locals locals list.ZIP list.MAP List.map];rewrite FLOOKUP_FUPDATE_LIST;reflexivity).
assert(Pl:Ya c2(strlit "len")size)by(unfold c2,Ya;cbn[set_locals locals list.ZIP list.MAP List.map];rewrite FLOOKUP_FUPDATE_LIST;reflexivity).
destruct(Ycmi c2 z2 n1 fp sp payload size val2 M1 P1 O1 Pp Pl ltac:(lia)Call2)as(cnt2& -> &D2).
pose proof(YI _ _ _ _ Call2 M1)as M2.
assert(Room2:w2n cnt2*16<dimword 64)by(destruct(YbBo c2 z2 n1 fp sp _ M1 P1 O1 Call2)as(cc&Eq&Cb&_);injection Eq as<-;change(w2n cnt2<=1944059872)in Cb;change(dimword 64)with 18446744073709551616;lia).
destruct(YaGP c2 z2 n1 fp sp _ M1 P1 O1 Call2)as(cc&Eq&Fr);injection Eq as<-;destruct(Fr Room2)as(Lim&P2&O2&_&_);clear Fr.
pose proof(run_paid F _ _ _ _ _ c2 z2[ValWord payload;ValWord size]_ j2(fun v k=>exists a n,v=panSem.RStruct[ValWord a;ValWord n] /\k<=1000+count_steps(w2n size)+540*w2n n) (YlNU F)slices_lookup M1 eq_refl eq_refl(fun w=>conj(fun _=>Logic.I)(fun a n w' k _ Hk=>ex_intro _ a(ex_intro _ n(conj eq_refl Hk))))Call2 J2)as(aa&nn&Eq&Pay2);injection Eq as<- <-.
lazymatch type of Body2 with evaluate(_,?st)=_=>set(st2:=st)in*end.
destruct(YlNb _ _ _ _ _ _ _ Body2 H2)as(h3&G2&Body3&H3& ->).
assert(Ea:FLOOKUP(locals st2)(strlit "ent")=Some(panSem.RStruct[ValWord n1;ValWord cnt2]))by(unfold st2;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity).
assert(Two:cnt2=n2w 2).
{ cbn[eval]in G2;rewrite Ea in G2;cbn[ValWord asm.word_cmp]in G2;destruct(decide(cnt2=n2w 2))as[Eq|Ne];[exact Eq|].
change(Some(ValWord(if negb(bool_decide(cnt2=n2w 2))then n2w 1 else n2w 0))=Some(ValWord(n2w 0:word 64)))in G2.
destruct(bool_decide(cnt2=n2w 2))eqn:Z in G2;[apply bool_decide_spec in Z;contradiction|discriminate G2]. }
subst cnt2.
destruct(D2 1 ltac:(change(w2n(n2w 2:word 64))with 2;lia))as(p1&b1& (Dp&Dn) &L0&_&S0).
change(w2n(n2w 2:word 64))with 2 in*.
destruct(normal_bind_grades _ _ _ _ _ _ _ _ Body3 H3)as(vs3&pc3&ls3&rt3&val3&z3&u3&j3&h4&Args3&Look3&Call3&J3&Body4&H4& ->).
cbn[extra.OPT_MMAP eval]in Args3;rewrite Ea in Args3;cbn in Args3;injection Args3 as<-.
assert(C2:code st2=Yi)by exact(proj1 M2).
rewrite C2 in Look3.
set(limit:=Yac n1(n2w(2*16)))in*.
pose proof(proj1(proj2 O2))as Top;change scratchStart with 2952790016 in Top.
assert(Cell:w2n(YmG n1(n2w 1))=w2n n1+16).
{ change(YmG n1(n2w 1))with(n1+n2w 16)%w;rewrite sum_value;change(w2n(n2w 16:word 64))with 16;[reflexivity|unfold wrap;lia]. }
assert(Cell8:w2n(YmG n1(n2w 1)+n2w 8)%w=w2n n1+24).
{ rewrite sum_value;rewrite Cell;change(w2n(n2w 8:word 64))with 8;[lia|unfold wrap;lia]. }
destruct(YbC0(strlit "tx_fixed_bytes")_ pc3 ls3 rt3(set_locals ls3(dec_clock st2))z3 _(YmG n1(n2w 1))ltac:(vm_compute;reflexivity)Look3 M2 Call3 _ _ _ P2 O2 ltac:(lia))as(n3&P3&O3&G3&Mem3).
destruct(YbC0(strlit "tx_fixed_bytes")_ pc3 ls3 rt3(set_locals ls3(dec_clock st2))z3 _(YmG n1(n2w 1)+n2w 8)%w ltac:(vm_compute;reflexivity)Look3 M2 Call3 _ _ _ P2 O2 ltac:(lia))as(_&_&_&_&Mem8).
pose proof(YI _ _ _ _ Call3 M2)as M3.
pose proof Look3 as Known;unfold lookup_code in Known;rewrite YadN in Known;destruct(_&&_)%bool in Known;[injection Known as<- <- <-|discriminate Known].
lazymatch type of Call3 with evaluate(_,?st)=_=>set(c3:=st)in Call3,J3 end.
pose proof(run_paid F _ _ _ _ _ c3 z3[ValWord n1;ValWord(n2w 0);ValWord(n2w 20)]_ j3(fun _ k=>k<=2000) (fixed_item_ok F)YadN M2 eq_refl eq_refl(fun w=>conj(fun _ _=>Logic.I)(fun v w' k Hk _ _=>Hk))Call3 J3)as Pay3.
lazymatch type of Body4 with evaluate(_,?st)=_=>set(st3:=st)in*end.
destruct(normal_bind_grades _ _ _ _ _ _ _ _ Body4 H4)as(vs4&pc4&ls4&rt4&val4&z4&u4&j4&h5&Args4&Look4&Call4&J4&Body5&H5& ->).
assert(Eb:FLOOKUP(locals st3)(strlit "ent")=Some(panSem.RStruct[ValWord n1;ValWord(n2w 2)]))by(unfold st3;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact Ea).
cbn[extra.OPT_MMAP eval]in Args4;rewrite Eb in Args4;cbn in Args4;injection Args4 as<-.
assert(C3:code st3=Yi)by exact(proj1 M3).
unfold lookup_code in Look4;rewrite C3,Yhm7 in Look4;destruct(_&&_)%bool in Look4;[injection Look4 as<- <- <-|discriminate Look4].
lazymatch type of Call4 with evaluate(_,?st)=_=>set(c4:=st)in*end.
assert(Ar:Ya c4(strlit "arr")n1)by(unfold c4,Ya;cbn[set_locals locals list.ZIP list.MAP List.map];rewrite FLOOKUP_FUPDATE_LIST;reflexivity).
assert(Ix:Ya c4(strlit "i")(n2w 1))by(unfold c4,Ya;cbn[set_locals locals list.ZIP list.MAP List.map];rewrite FLOOKUP_FUPDATE_LIST;reflexivity).
assert(Dc:descriptor c4 n1(n2w 1)p1 b1)by(split;[exact(eq_trans Mem3 Dp)|exact(eq_trans Mem8 Dn)]).
destruct(Yhm6 c4 z4 n1(n2w 1)p1 b1(w2n payload+w2n size)val4 M3 Ar Ix Dc S0 ltac:(lia)Call4)as(a&m& -> &Am&Em).
pose proof(YI _ _ _ _ Call4 M3)as M4.
pose proof(run_paid F _ _ _ _ _ c4 z4[ValWord n1;ValWord(n2w 1)]_ j4(fun v k=>exists a n,v=panSem.RStruct[ValWord a;ValWord n] /\k<=1300+count_steps(w2n n)) (YlNf F)Yhm7 M3 eq_refl eq_refl(fun w=>conj(fun _=>Logic.I)(fun a n w' k Hk=>ex_intro _ a(ex_intro _ n(conj eq_refl Hk))))Call4 J4)as(a5&m5&Eq&Pay4);injection Eq as<- <-.
lazymatch type of Body5 with evaluate(_,?st)=_=>set(st4:=st)in*end.
assert(Sl:FLOOKUP(locals st4)(strlit "sl")=Some(panSem.RStruct[ValWord a;ValWord m]))by(unfold st4;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity).
pose proof(goes_sound row_specs 60(row_specs_ok F)YlNV st4 _ _ 0 _ _ _ _ M4(one_name st4 _ _ Sl) (YB4 _ st4) (YlNX a m _(fun _=>True)(fun _=>Logic.I))_ _ _ Body5 ltac:(discriminate)H5)as Out.
cbn[outcome]in Out;destruct Out as(? & ? &_&_&Q);rewrite N.add_0_l in Q.
pose proof(count_mono(w2n size)(hi-lo)ltac:(lia));pose proof(count_mono(w2n m)(hi-lo)ltac:(lia)).
pose proof(YlNi(w2n m)(hi-lo)ltac:(lia))as Sm.
clear -Le Pay2 Pay3 Pay4 Q Sm H H0.
unfold YlNj;unfold YA in*;cbn[operand_steps List.fold_right]in*;lia.
Qed.
End QdfP.
Module QdfQ.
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
Import QT Qao QQ QN QbM Qay.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import extra.
Import SourceSemantics.
Import QxV.
Import list.
Import Qsx QoT Qhj Qem.
Import QJ QeQ Qao QaN Qg2 QaP Qm0 Qcz Qce.
Import Classical.
Import Qcg Qvu.
Open Scope N_scope.
Local Opaque evaluate Yi source_work.
  Section Rules.
Context {F:Type}.
Variables C Extra:N.
Definition spare(r:option(panSem.result 64)):N:=match r with None|Some panSem.Break|Some panSem.Continue|Some(panSem.Return _)=>0|_=>Extra end.
Definition YKK(s:state 64 F)p b:=forall r t k,evaluate(p,s)=(r,t) ->r<>Some TimeOut ->source_work YA p s=Some k ->k+owed C r t<=b+spare r+C*room s/\(resumes r=true ->has_heap t).
  Definition spared(r:option(panSem.result 64)):N:=match r with Some(panSem.Return _)=>0|_=>Extra end.
Definition YlNl(s:state 64 F)p b:=forall r t k,evaluate(p,s)=(r,t) ->r<>Some TimeOut ->source_work YA p s=Some k ->k+owed C r t<=b+spared r+C*room s/\(resumes r=true ->has_heap t).
Definition YlNm root(start:state 64 F)p b:=forall s,reached root start p s ->mapped s ->has_heap s ->YlNl s p b.
Lemma YlNn s p b:YKK s p b ->YlNl s p b.
Proof. intros P r t k E Nt W;destruct(P r t k E Nt W)as(A&Y);split;[assert(spare r<=spared r)by(destruct r as[[]|];cbn[spare spared];lia);lia|exact Y]. Qed.
Lemma call_split p b(s:state 64 F):floor_ok p=true ->mapped s ->has_heap s -> (forall r t k,evaluate(p,s)=(r,t) ->r<>Some TimeOut ->source_work YA p s=Some k ->k<=b+spared r) ->YlNl s p b.
Proof.
intros Ok M H B r t k E Nt W;pose proof(B r t k E Nt W)as Le.
split;[|intro R;exact(proj2(YdS p s t r Ok M H E R))].
unfold owed;destruct(resumes r)eqn:R;[pose proof(proj1(YdS p s t r Ok M H E R));nia|lia].
Qed.
  Lemma YlNo p b(s:state 64 F):floor_ok p=true ->mapped s ->has_heap s -> (forall r t k,evaluate(p,s)=(r,t) ->r<>Some TimeOut ->source_work YA p s=Some k ->k<=b+spare r) ->YKK s p b.
Proof.
intros Ok M H B r t k E Nt W;pose proof(B r t k E Nt W)as Le.
split;[|intro R;exact(proj2(YdS p s t r Ok M H E R))].
unfold owed;destruct(resumes r)eqn:R;[pose proof(proj1(YdS p s t r Ok M H E R));nia|lia].
Qed.
Lemma YV3 p a b(s:state 64 F):YKK s p a ->a<=b ->YKK s p b.
Proof. intros P L r t k E Nt W;destruct(P r t k E Nt W)as(A&Y);split;[lia|exact Y]. Qed.
Local Ltac settle c z:=lazymatch goal with|- ?l+owed _ _ _<= ?rhs=>change(l+c*room z<=rhs)end;cbn[spare];rewrite ?N.add_0_r;nia.
Theorem YlNp D d g body price(I:state 64 F ->Prop):floor_ok body=true ->1<=d ->YA(While g body)+price<=D*d -> (forall s v,I s ->mapped s ->has_heap s ->eval s g=Some(ValWord v) ->v<>n2w 0 ->YKK(dec_clock s)body price) -> (forall s v r u,I s ->mapped s ->has_heap s ->eval s g=Some(ValWord v) ->v<>n2w 0 ->evaluate(body,dec_clock s)=(r,u) ->r=None \/r=Some panSem.Continue ->room u+d<=room s/\I u) ->forall s,I s ->mapped s ->has_heap s ->forall r t k,evaluate(While g body,s)=(r,t) ->r<>Some TimeOut ->source_work YA(While g body)s=Some k ->k+owed(C+D)r t<=2*YA(While g body)+price+spare r+(C+D)*room s/\(resumes r=true ->has_heap t).
Proof.
intros Fl Pos Rate Pay step s;remember(room s)as n eqn:Rn;revert s Rn;induction n as[n IH]using(well_founded_induction N.lt_wf_0).
intros s ->Is M H r t k E good W.
rewrite YaO in W;cbn[work_layer]in W;unfold Yam in W.
pose proof(evaluate_eqn(While g body)s)as E0;rewrite E in E0;cbn[evaluate_body]in E0;rewrite fix_clock_evaluate in E0.
destruct(eval s g)as[[[v]|fs|nm fs]|]eqn:G;try solve[injection W as<-;injection E0 as -> ->;split;[cbn[owed resumes spare spared];lia|discriminate]].
destruct(bool_decide(v=n2w 0))eqn:Z;cbn[negb andb]in E0,W;[injection W as<-;injection E0 as -> ->;split;[cbn[owed resumes spare spared];lia|intros _;exact H]|].
destruct(clock s=?0)eqn:K;[injection E0 as -> ->;contradiction|apply N.eqb_neq in K].
assert(Nz:v<>n2w 0)by(intro e;apply(proj2(bool_decide_spec _))in e;congruence).
cbn[negb andb]in W;destruct(evaluate(body,dec_clock s))as[res u]eqn:B.
assert(nt:res<>Some TimeOut)by(intros ->;injection E0 as ->_;contradiction).
pose proof(step _ _ _ _ Is M H G Nz B)as next.
destruct(Yaz YA body(dec_clock s))as[j J].
destruct(Pay s v Is M H G Nz _ _ _ B nt J)as(X&Y);change(room(dec_clock s))with(room s)in X.
pose proof(YdS body(dec_clock s)u res Fl M H B)as Low;change(room(dec_clock s))with(room s)in Low.
rewrite<-YaO,J in W.
destruct res as[res|];[destruct res|];cbn[Ykh]in W;cbn[owed resumes spare spared]in X;try solve[injection W as<-;injection E0 as -> ->;split;[cbn[owed resumes spare spared];try(destruct(Low eq_refl)as(Low' &_));nia|first[discriminate|intros _;exact(Y eq_refl)]]].
all:destruct(next ltac:(auto))as(smaller&Iu);destruct(Yaz YA(While g body)u)as[h Hw];destruct(IH(room u)ltac:(lia)u eq_refl Iu(YI _ _ _ _ B M) (Y eq_refl)_ _ _(eq_sym E0)good Hw)as(X2&Y2);rewrite Hw in W;injection W as<-;split;[|exact Y2];assert(D*(room u+d)<=D*room s)by(apply N.mul_le_mono_l;exact smaller);nia.
Qed.
  Section Quote.
Variable plain:prog 64 ->option N.
Variable prices rate:mlstring ->option N.
Variable marks sites:prog 64 ->option N.
Fixpoint needs(p:prog 64):bool:=match marks p,sites p with None,None=>match p with|Seq a b|If _ a b=>needs a||needs b|Dec _ _ _ b=>needs b|While _ b=>true|DecCall _ _ f _ b=>match rate f with Some _=>true|None=>needs b end|panLang.Call _ f _=>match rate f with Some _=>true|None=>false end|_=>false end|_,_=>true end.
Definition YlNq k sh f l q:option N:=match sites(DecCall k sh f l q)with Some n=>Some n|None=>YkV1 prices rate k sh f l end.
Fixpoint once_quote fuel(p:prog 64):option N:=match fuel with O=>None|S fuel=>match marks p with Some n=>Some n|None=>if needs p then match p with|Seq a b=>plus(Some 1) (plus(once_quote fuel a) (once_quote fuel b)) |If _ a b=>match once_quote fuel a,once_quote fuel b with Some x,Some y=>Some(YA p+N.max x y)|_,_=>None end|Dec _ _ _ b=>plus(Some(YA p)) (once_quote fuel b) |DecCall k sh f l b=>plus(Some(YA p)) (plus(YlNq k sh f l b) (once_quote fuel b)) |panLang.Call(Some(_,None))f _=>if Yg8 p then plus(Some(YA p)) (YkUu prices rate f)else None|_=>None end else if floor_ok p then plain p else None end end.
Fixpoint site_list(p:prog 64):list(prog 64*N):=match marks p with Some _=>[]|None=>match sites p with Some n=>[(p,n)]|None=>[]end++match p with|Seq a b|If _ a b=>site_list a++site_list b|Dec _ _ _ b|DecCall _ _ _ _ b=>site_list b|_=>[]end end.
Definition YlNr root start(p:prog 64)n:=match p with DecCall k sh f l q=>forall s body ls rt,reached root start(DecCall k sh f l q)s ->mapped s ->has_heap s ->QJ.entry_call s f l body ls rt ->YlNl(set_locals ls(dec_clock s))body n|_=>True end.
Variables(root:prog 64) (start:state 64 F).
Variable plain_ok:forall p n,plain p=Some n ->YbZ root start p n.
Variable prices_ok:Yhi root start prices.
Variable rate_ok:forall f ps body rt n,FLOOKUP Yi f=Some(ps,(body,rt)) ->rate f=Some n ->YlNm root start body n.
End Quote.
End Rules.
End QdfQ.
Module QdfR.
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
Import QT Qao QQ QN Qbn QbM Qay.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import extra.
Import SourceSemantics.
Import list.
Import Qsx QoT Qhj Qem.
Import QJ QeQ Qao QaN Qg2 QaP Qm0 Qcz.
Import Classical.
Import Qcg Qvu QdfQ.
Open Scope N_scope.
Local Opaque evaluate Yi source_work.
  Section Here.
Context {F:Type}.
Variables C Extra:N.
Local Abbreviation once:=(@YKK F C Extra).
Lemma YlNs key sh e q n(s:state 64 F):(forall v,eval s e=Some v ->once(set_var key v s)q n) ->mapped s ->has_heap s ->once s(Dec key sh e q) (YA(Dec key sh e q)+n).
Proof.
intros Q M H r t k E Nt W;rewrite YaO in W;cbn[work_layer]in W.
rewrite evaluate_eqn in E;cbn[evaluate_body]in E.
destruct(eval s e)as[v|]eqn:V;[|injection W as<-;injection E as<- <-;split;[cbn[owed resumes spare spared];lia|discriminate]].
destruct(bool_decide _)eqn:Bs;[|injection W as<-;injection E as<- <-;split;[cbn[owed resumes spare spared];lia|discriminate]].
assert(Shp:sh=shape_of v)by(apply bool_decide_spec in Bs;congruence).
rewrite<-?YaO in W.
change(set_locals(locals s|+ (key,v))s)with(set_var key v s)in*.
destruct(evaluate(q,set_var key v s))as[o z]eqn:B;injection E as<- <-.
destruct(Yaz YA q(set_var key v s))as[j J];rewrite J in W;injection W as<-.
destruct(Q v eq_refl o z j B Nt J)as(P&G).
change(room(set_var key v s))with(room s)in P.
split;[change(YA(Dec key sh e q)+j+owed C o z<=YA(Dec key sh e q)+n+spare Extra o+C*room s);lia|exact G].
Qed.
Lemma seq_here p q a b(s:state 64 F):once s p a ->(forall u,evaluate(p,s)=(None,u) ->mapped u ->has_heap u ->once u q b) ->mapped s ->has_heap s ->once s(Seq p q) (1+(a+b)).
Proof.
intros P Q M H r t k E Nt W;rewrite YaO in W;cbn[work_layer]in W.
rewrite evaluate_eqn in E;cbn[evaluate_body]in E;rewrite fix_clock_evaluate in E.
pose proof P as Ps.
destruct(evaluate(p,s))as[[z|]u]eqn:L;rewrite<-?YaO in W;destruct(Yaz YA p s)as[j J];rewrite J in W.
- injection E as<- <-;destruct(Ps _ _ _ L Nt J)as(X&Y);injection W as<-;split;[change(1+j+owed C(Some z)u<=1+(a+b)+spare Extra(Some z)+C*room s);lia|exact Y].
- destruct(Yaz YA q u)as[h Hw];rewrite Hw in W.
destruct(Ps _ _ _ L ltac:(discriminate)J)as(X&Y);cbn[owed resumes spare spared]in X.
destruct(Q u ltac:(first[exact L|reflexivity]) (YI _ _ _ _ L M) (Y eq_refl)_ _ _ E Nt Hw)as(X2&Y2).
injection W as<-;split;[change(1+(j+h)+owed C r t<=1+(a+b)+spare Extra r+C*room s);lia|exact Y2].
Qed.
Lemma YlNt key sh f args q a b(s:state 64 F): (forall vs body ls rt,extra.OPT_MMAP(eval s)args=Some vs ->lookup_code(code s)f vs=Some(body,(ls,rt)) ->YlNl C Extra(set_locals ls(dec_clock s))body a) -> (forall vs body ls rt v z,extra.OPT_MMAP(eval s)args=Some vs ->lookup_code(code s)f vs=Some(body,(ls,rt)) ->evaluate(body,set_locals ls(dec_clock s))=(Some(panSem.Return v),z) ->mapped z ->has_heap z ->once(set_var key v(set_locals(locals s)z))q b) ->mapped s ->has_heap s ->once s(DecCall key sh f args q) (YA(DecCall key sh f args q)+(a+b)).
Proof.
intros P Q M H r t k E good W.
rewrite YaO in W;cbn[work_layer]in W;unfold YgK in W.
rewrite evaluate_eqn in E;cbn[evaluate_body]in E.
destruct(extra.OPT_MMAP _ _)as[vs|]eqn:Args;[|injection W as<-;injection E as<- <-;split;[cbn[owed resumes spare spared];lia|discriminate]].
destruct(lookup_code _ _ _)as[[body[ls rt]]|]eqn:L;[|injection W as<-;injection E as<- <-;split;[cbn[owed resumes spare spared];lia|discriminate]].
destruct(clock s=?0)eqn:Z;[injection W as<-;injection E as<- <-;contradiction|]. rewrite ?fix_clock_evaluate in E.
apply N.eqb_neq in Z.
assert(En:QJ.entry_call s f args body ls rt)by(exists vs;auto).
pose proof(P vs body ls rt ltac:(first[exact Args|reflexivity])ltac:(first[exact L|reflexivity]))as Bd.
destruct(evaluate(body,set_locals ls(dec_clock s)))as[o z]eqn:B.
assert(Good:o<>Some TimeOut)by(intros ->;injection E as<- _;contradiction).
destruct(Yaz YA body(set_locals ls(dec_clock s)))as[j J];rewrite J in W.
destruct(Bd _ _ _ B Good J)as(X&Y);change(room(set_locals ls(dec_clock s)))with(room s)in X.
assert(Mz:mapped z)by exact(YI _ _ _ _ B M).
destruct o as[res|];[destruct res as[| | | |v|eid exn|ev]|];cbn beta iota in W;cbn[owed resumes spare spared]in X;try solve[injection W as<-;injection E as<- <-;split;[cbn[owed resumes spare spared];try change(room(empty_locals z))with(room z);nia|try discriminate;intros _;exact(Y eq_refl)]].
destruct(andb _ _)eqn:Sh;[|injection W as<-;injection E as<- <-;split;[cbn[owed resumes spare spared];lia|discriminate]].
apply Bool.andb_true_iff in Sh as[S1 S2];apply bool_decide_spec in S1;apply bool_decide_spec in S2.
lazymatch type of W with context[source_work _ q ?entry] =>destruct(Yaz YA q entry)as[h Hw];rewrite Hw in W;destruct(evaluate(q,entry))as[o2 y]eqn:Qe;destruct(Q vs body ls rt v z ltac:(first[exact Args|reflexivity])ltac:(first[exact L|reflexivity])ltac:(first[exact B|reflexivity])Mz(Y eq_refl)o2 y h Qe)as(X2&Y2); [injection E as<- _;exact good|exact Hw|];change(room entry)with(room z)in X2 end.
injection E as<- <-;injection W as<-;split;[lazymatch goal with|-context[owed C o2 ?w]=>change(owed C o2 w)with(owed C o2 y)end;nia|exact Y2].
Qed.
Lemma YlNu key sh f args q a b(s:state 64 F): (forall ps body rt,FLOOKUP Yi f=Some(ps,(body,rt)) ->@Yb1 F YA body a) ->floor_ok(DecCall key sh f args panLang.Skip)=true -> (forall vs body ls rt v z,extra.OPT_MMAP(eval s)args=Some vs ->lookup_code(code s)f vs=Some(body,(ls,rt)) ->evaluate(body,set_locals ls(dec_clock s))=(Some(panSem.Return v),z) ->mapped z ->has_heap z ->once(set_var key v(set_locals(locals s)z))q b) ->mapped s ->has_heap s ->once s(DecCall key sh f args q) (YA(DecCall key sh f args q)+(a+b)).
Proof.
intros P Ok Q M H r t k E good W.
rewrite YaO in W;cbn[work_layer]in W;unfold YgK in W.
destruct(evaluate(DecCall key sh f args panLang.Skip,s))as[r0 t0]eqn:D0;pose proof(YdS _ s t0 r0 Ok M H D0)as Fl.
rewrite evaluate_eqn in E,D0;cbn[evaluate_body]in E,D0.
destruct(extra.OPT_MMAP _ _)as[vs|]eqn:Args;[|injection W as<-;injection E as<- <-;split;[cbn[owed resumes spare spared];lia|discriminate]].
destruct(lookup_code _ _ _)as[[body[ls rt]]|]eqn:L;[|injection W as<-;injection E as<- <-;split;[cbn[owed resumes spare spared];lia|discriminate]].
destruct(clock s=?0)eqn:Z;[injection W as<-;injection E as<- <-;contradiction|]. rewrite ?fix_clock_evaluate in E,D0.
apply N.eqb_neq in Z.
assert(En:QJ.entry_call s f args body ls rt)by(exists vs;auto).
assert(Body:@Yb1 F YA body a).
{ unfold lookup_code in L;rewrite(proj1 M)in L;destruct(FLOOKUP Yi f)as[[ps[b0 r1]]|]eqn:D;[|discriminate L].
destruct(_&&_)%bool in L;[injection L as<- _ _|discriminate L];exact(P _ _ _ eq_refl). }
destruct(evaluate(body,set_locals ls(dec_clock s)))as[o z]eqn:Bd.
assert(Good:o<>Some TimeOut)by(intros ->;injection E as<- _;contradiction).
destruct(Yaz YA body(set_locals ls(dec_clock s)))as[j J];rewrite J in W.
pose proof(Body(set_locals ls(dec_clock s))_ _ _ M Bd Good J)as X.
assert(Mz:mapped z)by exact(YI _ _ _ _ Bd M).
destruct o as[res|];[destruct res as[| | | |v|eid exn|ev]|];cbn beta iota in W;try solve[injection W as<-;injection E as<- <-;injection D0 as<- <-;split;[unfold owed;destruct(resumes _)eqn:R;[destruct(Fl eq_refl)as(U&_);nia|lia]|intro R;exact(proj2(Fl R))]].
destruct(andb _ _)eqn:Sh;[|injection W as<-;injection E as<- <-;split;[cbn[owed resumes spare spared];lia|discriminate]].
apply Bool.andb_true_iff in Sh as[S1 S2];apply bool_decide_spec in S1;apply bool_decide_spec in S2.
rewrite evaluate_eqn in D0;cbn[evaluate_body]in D0;injection D0 as<- <-;destruct(Fl eq_refl)as(U&Y);change(room z<=room s)in U.
lazymatch type of W with context[source_work _ q ?entry] =>destruct(Yaz YA q entry)as[h Hw];rewrite Hw in W;destruct(evaluate(q,entry))as[o2 y]eqn:Qe;destruct(Q vs body ls rt v z ltac:(first[exact Args|reflexivity])ltac:(first[exact L|reflexivity])ltac:(first[exact Bd|reflexivity])Mz Y o2 y h Qe)as(X2&Y2); [injection E as<- _;exact good|exact Hw|];change(room entry)with(room z)in X2 end.
injection E as<- <-;injection W as<-;split;[change(owed C o2(set_locals ?l y))with(owed C o2 y);nia|exact Y2].
Qed.
End Here.
End QdfR.
Module QdfS.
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
Import QaZ QQ.
Import Parameters SourceSemantics.
Import QjB Qdo Qad ProtectedGlobal.
Import Q7j QWx Qa7.
Import Qa0Z QyP QaWX Qar QcGF QcGH Qao Qay QbM QeQ QaP Qbn Qds QdXz QdZ4 QdZ6 Qdar Qdas Qdag QdfN.
Import FrameIterationWork(YMn).
Import MappedSelectedCopy(normal_bind_grades).
Import Q5z Qiw Qad Qcz Qcg QdW8 QdZA Qdat QdfP QdfQ QdfR QcGG Qk5.
Open Scope N_scope.
Open Scope hol_string_scope.
Local Opaque evaluate Yi guestAst source_work.
  Definition YDE:N:=251658240.
Definition YAk:N:=Eval vm_compute in record_step.
Definition list_flat:N:=Eval vm_compute in 1000+count_steps YDE+540*YDE.
Lemma YlNv k(n len:word 64):w2n len<=YDE ->w2n n<=w2n len ->k<=1000+count_steps(w2n len)+540*w2n n ->k<=list_flat.
Proof.
intros Len Hn Hk;pose proof(count_mono(w2n len)YDE Len)as C;pose proof(N.le_trans _ _ _ Hn Len)as Nn.
assert(Eq:list_flat=1000+count_steps YDE+540*YDE)by(vm_compute;reflexivity);rewrite Eq.
generalize dependent(count_steps YDE);generalize dependent YDE;intros;lia.
Qed.
Section ListLoop.
Context {F:Type}.
Variables(row:prog 64) (width gain cheap dear rate:N).
Definition YlNw:=While YS3 row.
Definition YlNx:=DecCall(strlit "lst")(Comb[One;One])(strlit "rlp_list_to_slices")[Var Local(strlit "p");Var Local(strlit "len")] (DecCall(strlit "recs")One(strlit "alloc")[Panop Mul[YBf;panLang.Const(n2w width)]](Dec(strlit "i")One(panLang.Const(n2w 0))(Seq YlNw YG7))).
Definition standing(hp fp sp arr cnt recs i:word 64)lo hi(s:state 64 F):Prop:=mapped s/\YaH s hp fp sp/\YbD hp fp sp/\Ya s(strlit "recs")recs/\Ya s(strlit "i")i/\ FLOOKUP(locals s)(strlit "lst")=Some(panSem.RStruct[ValWord arr;ValWord cnt]) /\Yrp s arr(w2n cnt)lo hi/\ hi<=w2n arr/\w2n arr+w2n cnt*16<=w2n recs/\w2n recs+w2n cnt*width<=w2n hp.
Hypothesis Short:width<=120.
Hypothesis Gain:1<=gain.
Hypothesis Ordinary:ordinary_or_raise row=true.
Hypothesis Alloc_floor:floor_ok(DecCall(strlit "recs")One(strlit "alloc")[Panop Mul[YBf;panLang.Const(n2w width)]]panLang.Skip)=true.
Hypothesis Floor:floor_ok row=true.
Hypothesis Keeps_recs:QaN.framed(strlit "recs")row=true.
Hypothesis Keeps_lst:QaN.framed(strlit "lst")row=true.
Hypothesis Stride:nested_stride(strlit "i")row=Some 1.
Hypothesis Row_cost:forall hp fp sp arr cnt recs i lo hi s t k,standing hp fp sp arr cnt recs i lo hi s ->w2n i<w2n cnt ->hi-lo<=YDE ->evaluate(row,s)=(None,t) ->source_work YA row s=Some k ->k<=cheap.
Hypothesis Row_keeps:forall hp fp sp arr cnt recs i lo hi s t,standing hp fp sp arr cnt recs i lo hi s ->w2n i<w2n cnt ->evaluate(row,s)=(None,t) ->exists next,YaH t next fp sp/\YbD next fp sp/\w2n hp<=w2n next/\(forall a,w2n a+8<=w2n recs ->memory t a=memory s a).
Hypothesis Row_dear:@Yb1 F YA row dear.
Hypothesis Dear:dear<=cheap+YAk.
Hypothesis Shrinks:forall(s:state 64 F)r u,mapped s ->has_heap s ->evaluate(row,s)=(r,u) ->r=None \/r=Some panSem.Continue ->room u+gain<=room s.
Hypothesis Rate:YA YlNw+cheap<=rate*gain.
Lemma YlNy(s:state 64 F)i arr cnt v:Ya s(strlit "i")i ->FLOOKUP(locals s)(strlit "lst")=Some(panSem.RStruct[ValWord arr;ValWord cnt]) ->eval s YS3=Some(ValWord v) ->v<>n2w 0 ->w2n i<w2n cnt.
Proof.
intros I Lst G Nz;unfold YS3,YBf in G;cbn[eval]in G;rewrite I,Lst in G;cbn[ValWord asm.word_cmp]in G.
change(Some(ValWord(if word_lo i cnt then n2w 1 else n2w 0))=Some(ValWord v))in G;rewrite word_lo_w2n in G.
destruct(N.ltb_spec(w2n i)(w2n cnt));[assumption|injection G as<-;contradiction].
Qed.
Definition stand lo hi(s:state 64 F):=exists hp fp sp arr cnt recs i,standing hp fp sp arr cnt recs i lo hi s.
Theorem loop_paid lo hi s:hi-lo<=YDE ->stand lo hi s ->has_heap s ->YKK rate YAk s YlNw(2*YA YlNw+cheap).
Proof.
intros Len St H.
refine(YlNp 0 YAk rate gain YS3 row cheap(stand lo hi)Floor Gain Rate _ _ s St _ H).
- intros u v(hp&fp&sp&arr&cnt&recs&i&St')M Hu G Nz.
destruct St' as(M' &P&O&R&I&L&D&Rest).
pose proof(YlNy u i arr cnt v I L G Nz)as Lt.
apply YlNo;[exact Floor|exact M|exact Hu|];intros r t k E Nt W0.
pose proof(Ys8 row Ordinary _ _ _ E)as Exit.
destruct r as[o|];[|cbn[spare];pose proof(Row_cost hp fp sp arr cnt recs i lo hi(dec_clock u)t k(conj M'(conj P(conj O(conj R(conj I(conj L(conj D Rest)))))))Lt Len E W0);lia].
pose proof(Row_dear(dec_clock u)_ _ _ M E Nt W0);destruct o;cbn[Qf0.YaBY]in Exit;try contradiction;cbn[spare];lia.
- intros u v r z(hp&fp&sp&arr&cnt&recs&i&St')M Hu G Nz E Res.
split;[exact(Shrinks(dec_clock u)r z M Hu E Res)|].
destruct St' as(M' &P&O&R&I&L&D&B0&B1&B2).
pose proof(YlNy u i arr cnt v I L G Nz)as Lt.
pose proof(Ys8 row Ordinary _ _ _ E)as Exit.
destruct Res as[->| ->];[|destruct Exit].
assert(Sd:standing hp fp sp arr cnt recs i lo hi(dec_clock u))by exact(conj M'(conj P(conj O(conj R(conj I(conj L(conj D(conj B0(conj B1 B2))))))))).
destruct(Row_keeps hp fp sp arr cnt recs i lo hi(dec_clock u)z Sd Lt E)as(next&Pz&Oz&Grow&Mem).
exists next,fp,sp,arr,cnt,recs,(i+n2w 1)%w.
pose proof(w2n_lt hp)as Fit.
split;[exact(YI _(dec_clock u)_ _ E M)|split;[exact Pz|split;[exact Oz|split;[|split;[|split;[|split;[|split;[exact B0|split;[exact B1|lia]]]]]]]]].
+unfold Ya;rewrite(QaN.Ybg _ row Keeps_recs _ _ _ E Logic.I);exact R.
+pose proof(YhI(strlit "i")row 1 Stride(dec_clock u)i I)as Next;rewrite E in Next;exact Next.
+rewrite(QaN.Ybg _ row Keeps_lst _ _ _ E Logic.I);exact L.
+apply(descriptors_frame(dec_clock u)z arr(w2n cnt)lo hi D ltac:(lia));intros a A B;apply Mem;lia.
- destruct St as(? & ? & ? & ? & ? & ? & ? & (M&_));exact M.
Qed.
Definition YlNz:N:=YA YlNx+(list_flat+(20+(84+(20+(1+((2*YA YlNw+cheap)+YA YG7)))))).
Lemma YlO0(s:state 64 F)p len:mapped s ->has_heap s ->Ya s(strlit "p")p ->Ya s(strlit "len")len ->locals s=FEMPTY|++list.ZIP([strlit "p";strlit "len"],[ValWord p;ValWord len]) ->w2n len<=YDE ->YlNl rate YAk s(Yh guestFn_rlp_list_to_slices)list_flat.
Proof.
intros M H P L Ls Len;apply call_split;[vm_compute;reflexivity|exact M|exact H|];intros r t k E Nt W0.
pose proof(slices_price F _ _ _ _ M E Nt W0)as Any.
assert(Dr:slices_cost<=YAk)by(vm_compute;discriminate).
destruct r as[[]|];cbn[spared];try lia.
pose proof(run_paid F _ _ _ _ _ s t[ValWord p;ValWord len]_ k(fun _ k=>k<=list_flat)(YlNU F)slices_lookup M Ls eq_refl(fun w=>conj(fun _=>Logic.I)(fun a n w' k Hn Hk=>YlNv k n len Len Hn Hk))E W0)as Q;cbv beta in Q;lia.
Qed.
Lemma YlO1:forall ps body rt,FLOOKUP Yi(strlit "alloc")=Some(ps,(body,rt)) ->@Yb1 F YA body 84.
Proof. intros ps body rt D;refine(Yamv _ _ _ _ _ D _);vm_compute;reflexivity. Qed.
Lemma YlO2(s:state 64 F):mapped s ->has_heap s ->YKK rate YAk s YG7(YA YG7).
Proof.
intros M H;apply YlNo;[vm_compute;reflexivity|exact M|exact H|];intros r t k E Nt W0.
unfold YG7 in*;rewrite YaO in W0;cbn[work_layer]in W0;injection W0 as<-;lia.
Qed.
Theorem list_paid hp fp sp p len(s:state 64 F):mapped s ->YaH s hp fp sp ->YbD hp fp sp ->Ya s(strlit "p")p ->Ya s(strlit "len")len ->w2n p+w2n len<=w2n hp ->w2n len<=YDE ->has_heap s ->YKK rate YAk s YlNx YlNz.
Proof.
intros M P0 O0 Ps Ls Lim Len H.
assert(Arg:forall vs,extra.OPT_MMAP(eval s)[Var Local(strlit "p");Var Local(strlit "len")]=Some vs ->vs=[ValWord p;ValWord len]).
{ intros vs A;cbn[extra.OPT_MMAP eval]in A;unfold Ya in Ps,Ls;rewrite Ps,Ls in A;injection A as<-;reflexivity. }
refine(YV3 _ _ _ _ _ _(YlNt rate YAk(strlit "lst")_ _ _ _ list_flat(20+(84+(20+(1+((2*YA YlNw+cheap)+YA YG7)))))s _ _ M H)_);[| |unfold YlNz,YlNx;apply N.le_refl].
- intros vs pc ls rt A L;rewrite(Arg vs A)in L.
rewrite(proj1 M)in L;unfold lookup_code in L;rewrite slices_lookup in L;destruct(_&&_)%bool in L;[injection L as<- <- <-|discriminate L].
lazymatch goal with|-YlNl _ _ ?st _ _=>refine(YlO0 st p len M H _ _ eq_refl Len)end;unfold Ya;cbn[set_locals locals list.ZIP list.MAP List.map];rewrite FLOOKUP_FUPDATE_LIST;reflexivity.
- intros vs pc ls rt sl mid A L Call Mm Hm;rewrite(Arg vs A)in L;clear vs A Arg.
rewrite(proj1 M)in L;unfold lookup_code in L;rewrite slices_lookup in L;destruct(_&&_)%bool in L;[injection L as<- <- <-|discriminate L].
lazymatch type of Call with evaluate(_,?st)=_=>set(c0:=st)in Call end.
assert(Pc:Ya c0(strlit "p")p)by(unfold c0,Ya;cbn[set_locals locals list.ZIP list.MAP List.map];rewrite FLOOKUP_FUPDATE_LIST;reflexivity).
assert(Lc:Ya c0(strlit "len")len)by(unfold c0,Ya;cbn[set_locals locals list.ZIP list.MAP List.map];rewrite FLOOKUP_FUPDATE_LIST;reflexivity).
destruct(Ycmi c0 mid hp fp sp p len sl M P0 O0 Pc Lc Lim Call)as(n' &Sl&D0).
destruct(YbBo c0 mid _ _ _ _ M P0 O0 Call)as(n& -> &Bnd&Start&At&Ord&_).
injection Sl as<-.
lazymatch goal with|-YKK _ _ ?st _ _=>set(bound:=st)in*end.
assert(C:code bound=Yi)by exact(proj1 Mm).
assert(Cnt:eval bound YBf=Some(ValWord n))by(unfold bound,YBf;cbn[eval set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity).
assert(Arg:forall vs,extra.OPT_MMAP(eval bound)[Panop Mul[YBf;panLang.Const(n2w width)]]=Some vs ->vs=[ValWord(n*n2w width)%w]).
{ intros vs A;cbn[extra.OPT_MMAP eval]in A;rewrite Cnt in A;injection A as<-;reflexivity. }
refine(YV3 _ _ _ _ _ _(YlNu rate YAk(strlit "recs")_ _ _ _ 84(20+(1+((2*YA YlNw+cheap)+YA YG7)))bound _ _ _ Mm Hm)_); [| | |assert(YA(DecCall(strlit "recs")One(strlit "alloc")[Panop Mul[YBf;panLang.Const(n2w width)]](Dec(strlit "i")One(panLang.Const(n2w 0))(Seq YlNw YG7)))<=20)by(unfold YBf,YA;cbn[operand_steps List.fold_right];lia);lia].
+exact YlO1.
+exact Alloc_floor.
+intros vs pc ls rt rv z A L Alloc Mz Hz;rewrite(Arg vs A)in L;rewrite C in L.
set(q:=Yac hp(n2w(w2n n*16)))in*.
destruct(YAE _ _ _ _(dec_clock bound)z q fp sp rv C At Ord L Alloc)as(-> &Room&Ptr&Ok&AllocMem).
lazymatch goal with|-YKK _ _ ?st _ _=>set(st1:=st)in*end.
refine(YV3 _ _ _ _ _ _(YlNs rate YAk _ _ _ _(1+((2*YA YlNw+cheap)+YA YG7))st1 _ Mz Hz)_); [|assert(Sd:YA(Dec(strlit "i")One(panLang.Const(n2w 0))(Seq YlNw YG7))<=20)by(unfold YA;cbn[operand_steps];lia);lia].
intros v V;cbn[eval]in V;injection V as<-.
lazymatch goal with|-YKK _ _ ?st _ _=>set(entry:=st)in*end.
assert(Size:w2n(n*n2w width)%w=w2n n*width).
{ change(w2n n<=1944059872)in Bnd;assert(Wd:w2n(n2w width:word 64)=width)by(rewrite w2n_n2w;apply N.mod_small;change(dimword 64)with 18446744073709551616;lia).
unfold word_mul;rewrite Wd,w2n_n2w;apply N.mod_small;change(dimword 64)with 18446744073709551616;nia. }
rewrite Size in Room.
refine(seq_here rate YAk YlNw YG7 _ _ entry _ _ Mz Hz).
*refine(loop_paid(w2n p)(w2n p+w2n len)entry ltac:(lia)_ Hz).
exists(Yac q(n*n2w width)%w),fp,sp,hp,n,q,(n2w 0).
split;[exact Mz|split;[exact Ptr|split;[exact Ok|split;[|split;[|split;[|split;[|split;[exact Lim|split;[exact Start|exact Room]]]]]]]]].
-- unfold entry,st1,Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;reflexivity.
-- unfold entry,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity.
-- unfold entry,st1,bound;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;reflexivity.
-- unfold Yrp,descriptor in*;change(memory entry)with(memory z);rewrite AllocMem;exact D0.
*intros u _ Mu Hu;exact(YlO2 u Mu Hu).
Qed.
End ListLoop.
End QdfS.
Module QdfT.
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
Import QaP QeQ Qay QbM QT QN Qds Qg3 QrN QA0 QBr QCE QDr QdJK QdJJ QnR Q8A QdXz QdZ4 QdZ6 QdZA Qdar Qdas Qdag Q7j QdfN.
Open Scope N_scope.
Open Scope hol_string_scope.
Local Opaque evaluate Yi guestAst source_work.
  Definition YlO3 n:N:=6000+count_steps n+(540+key_step)*n.
Definition blob_spec:spec:=fun vs w kx kr=>match vs with[panSem.Val(Word p);panSem.Val(Word n)]=>(forall k,kx k) /\ forall v w' k,k<=YlO3(w2n n) ->kr v w' k|_=>False end.
Definition YlO4(E:env)n c a0(l:env)(_:world)(a:N):Prop:=exists j:word 64,w2n j<=w2n(n:word 64) /\l=upd(strlit "i")(ValWord j)E/\a<=a0+c*w2n j.
Theorem YlO5 F:@spec_ok F(strlit "decode_blob_hashes")blob_spec.
Proof.
apply(body_ok F row_specs 60 _ _ _ _ _(row_specs_ok F)hashes_decl eq_refl);intros vs w kx kr Sh H.
destruct vs as[|[[a0]|?|? ?][|[[n]|?|? ?][|? ?]]];try discriminate Sh;try contradiction;destruct H as(Hx&Hr).
unfold guestFn_decode_blob_hashes,row_specs;cbn[Yh body].
freed Hx.
match goal with|- goes _ _(While _ _) ?E _ ?a _ _ _ _=>match E with context[(strlit "lst",panSem.RStruct[_;panSem.Val(Word ?m)])]=>assert(Few:w2n m<=w2n n)by assumption;assert(Start:a<=2000+count_steps(w2n n)+540*w2n m)by(unfold after in*;lia);revert Start;generalize a;intros a1 Start;apply(Ye2(YlO4 E m key_step a1));[exists(n2w 0);split;[change(w2n(n2w 0:word 64))with 0;lia|split;[reflexivity|lia]]|]end end.
intros l u b(j&Lj& -> &Pay);match type of Lj with _<=w2n ?x=>rename x into m end;reduce;split;[apply Hx|split;intro G].
all:freed Hx.
1:{ tests;assert(E:w2n(j+n2w 1)%w=w2n j+1)by(apply YMP;pose proof(Yi8 m);lia).
exists(j+n2w 1)%w;split;[rewrite E;lia|split;[reflexivity|rewrite E;unfold after,key_step in*;lia]]. }
all:apply Hr;unfold after,YlO3,key_step in*;clear -Few Pay Start Lj;nia.
Qed.
End QdfT.
Module QdfU.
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
Import QaP QeQ Qay QbM Qao QT QN Qbn Qds Qg3 QrN QA0 QBr QCE QDr QdJK QdJJ QnR Q8A QdXz QdZ4 QdZ6 QdZA Qdar Qdas Qdag Q7j QdfN.
Open Scope N_scope.
Open Scope hol_string_scope.
Local Opaque evaluate Yi guestAst source_work.
  Local Transparent Yi guestAst.
Lemma YlO6:Yky(strlit "tx_to_item") [(strlit "arr",One);(strlit "i",One)] (Yh guestFn_tx_to_item)One.
Proof. look_up. Qed.
Lemma YlO7:Yky(strlit "tx_bytes_item") [(strlit "arr",One);(strlit "i",One)] (Yh guestFn_tx_bytes_item) (Comb[One;One]).
Proof. look_up. Qed.
Local Opaque Yi guestAst.
Theorem YlO8 F:@spec_ok F(strlit "tx_to_item") (field field_cost 2000(fun _=>True)).
Proof.
apply(body_ok F item_specs 60 _ _ _ _ _(item_specs_ok F)YlO6 eq_refl);intros vs w kx kr Sh(Hx&Hr).
destruct vs as[|[[a]|?|? ?] [|[[i]|?|? ?] [|? ?]]];try discriminate Sh;clear Sh.
unfold guestFn_tx_to_item,item_specs;cbn[Yh body].
iwalk;kinds;field_pay Hx Hr.
Qed.
Theorem YlO9 F:@spec_ok F(strlit "tx_bytes_item") (field field_cost 2000(fun _=>True)).
Proof.
apply(body_ok F item_specs 60 _ _ _ _ _(item_specs_ok F)YlO7 eq_refl);intros vs w kx kr Sh(Hx&Hr).
destruct vs as[|[[a]|?|? ?] [|[[i]|?|? ?] [|? ?]]];try discriminate Sh;clear Sh.
unfold guestFn_tx_bytes_item,item_specs;cbn[Yh body].
iwalk;kinds;field_pay Hx Hr.
Qed.
Lemma YlOA F:@Yb1 F YA(Yh guestFn_tx_list_item)field_cost.
Proof.
refine(Ypa F item_specs 60 _(List.map strlit["arr";"i"])_(item_specs_ok F)_).
intros vs w L;destruct vs as[|a0[|i0[|? ?]]];try discriminate L;clear L.
set(kx:=fun k:N=>k<=field_cost);set(kr:=fun(_:panSem.v 64) (_:world) (k:N)=>k<=field_cost).
assert(Hx:forall k,k<=field_cost ->kx k)by(intros z H;exact H).
assert(Hr:forall v w' k,k<=field_cost ->kr v w' k)by(intros ? ? k H;exact H).
change(fun(_:env) (_:world) (k:N)=>k<=field_cost)with(fun(_:env) (_:world)=>kx).
clearbody kx kr.
destruct a0 as[[a]|?|? ?];destruct i0 as[[i]|?|? ?].
all:unfold guestFn_tx_list_item,item_specs;cbn[Yh body].
all:iwalk;unfold after,field_cost in*;first[apply Hx;lia|apply Hr;lia].
Qed.
Definition YlOB:specs:=[(strlit "rlp_item",item_split);(strlit "rlp_fail",fails 10)].
Lemma YlOC F:@specs_ok F YlOB.
Proof. apply specs_cons;[apply item_split_ok|apply specs_cons;[exact(fail_ok F)|apply specs_nil]]. Qed.
Lemma YlOD F:@Yb1 F YA(Yh guestFn_rlp_decode_fully)field_cost.
Proof.
refine(Ypa F YlOB 60 _(List.map strlit["p";"len"])_(YlOC F)_).
intros vs w L;destruct vs as[|a0[|i0[|? ?]]];try discriminate L;clear L.
set(kx:=fun k:N=>k<=field_cost);set(kr:=fun(_:panSem.v 64) (_:world) (k:N)=>k<=field_cost).
assert(Hx:forall k,k<=field_cost ->kx k)by(intros z H;exact H).
assert(Hr:forall v w' k,k<=field_cost ->kr v w' k)by(intros ? ? k H;exact H).
change(fun(_:env) (_:world) (k:N)=>k<=field_cost)with(fun(_:env) (_:world)=>kx).
clearbody kx kr.
destruct a0 as[[a]|?|? ?];destruct i0 as[[i]|?|? ?].
all:unfold guestFn_rlp_decode_fully,YlOB;cbn[Yh body].
all:repeat first[progress iwalk|progress unfold fails];unfold after,field_cost in*;first[apply Hx;lia|apply Hr;lia].
Qed.
End QdfU.
Module QdfV.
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
Import QT Qao QQ QN QbM Qay.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import extra.
Import SourceSemantics.
Import list.
Import Qsx QoT Qhj Qem.
Import QaS QJ QeQ Qao QaN Qg2 QaP Qm0 Qag Qcz Qce.
Import Classical.
Import Qcg Qvu.
Import QdfQ QdfR QaM.
Open Scope N_scope.
Local Opaque evaluate Yi source_work.
  Section Walk.
Context {F:Type}.
Variables C Extra:N.
Local Abbreviation once:=(@YKK F C Extra).
Local Ltac settle c z:=lazymatch goal with|- ?l+owed _ _ _<= ?rhs=>change(l+c*room z<=rhs)end;cbn[spare];rewrite ?N.add_0_r;nia.
Lemma YlOE key sh e q n(s:state 64 F):(forall v,eval s e=Some v ->sh=shape_of v ->once(set_var key v s)q n) ->mapped s ->has_heap s ->once s(Dec key sh e q) (YA(Dec key sh e q)+n).
Proof.
intros Q M H r t k E Nt W;rewrite YaO in W;cbn[work_layer]in W.
rewrite evaluate_eqn in E;cbn[evaluate_body]in E.
destruct(eval s e)as[v|]eqn:V;[|injection W as<-;injection E as<- <-;split;[cbn[owed resumes spare spared];lia|discriminate]].
destruct(bool_decide _)eqn:Bs;[|injection W as<-;injection E as<- <-;split;[cbn[owed resumes spare spared];lia|discriminate]].
assert(Shp:sh=shape_of v)by(apply bool_decide_spec in Bs;congruence).
rewrite<-?YaO in W.
change(set_locals(locals s|+ (key,v))s)with(set_var key v s)in*.
destruct(evaluate(q,set_var key v s))as[o z]eqn:B;injection E as<- <-.
destruct(Yaz YA q(set_var key v s))as[j J];rewrite J in W;injection W as<-.
destruct(Q v eq_refl Shp o z j B Nt J)as(P&G).
change(room(set_var key v s))with(room s)in P.
split;[change(YA(Dec key sh e q)+j+owed C o z<=YA(Dec key sh e q)+n+spare Extra o+C*room s);lia|exact G].
Qed.
Lemma YlOF key sh f args q a b(s:state 64 F): (forall vs body ls rt,extra.OPT_MMAP(eval s)args=Some vs ->lookup_code(code s)f vs=Some(body,(ls,rt)) ->YlNl C Extra(set_locals ls(dec_clock s))body a) -> (forall vs body ls rt v z,extra.OPT_MMAP(eval s)args=Some vs ->lookup_code(code s)f vs=Some(body,(ls,rt)) ->evaluate(body,set_locals ls(dec_clock s))=(Some(panSem.Return v),z) ->shape_of v=sh ->shape_of v=rt ->clock s<>0 ->mapped z ->has_heap z ->once(set_var key v(set_locals(locals s)z))q b) ->mapped s ->has_heap s ->once s(DecCall key sh f args q) (YA(DecCall key sh f args q)+(a+b)).
Proof.
intros P Q M H r t k E good W.
rewrite YaO in W;cbn[work_layer]in W;unfold YgK in W.
rewrite evaluate_eqn in E;cbn[evaluate_body]in E.
destruct(extra.OPT_MMAP _ _)as[vs|]eqn:Args;[|injection W as<-;injection E as<- <-;split;[cbn[owed resumes spare spared];lia|discriminate]].
destruct(lookup_code _ _ _)as[[body[ls rt]]|]eqn:L;[|injection W as<-;injection E as<- <-;split;[cbn[owed resumes spare spared];lia|discriminate]].
destruct(clock s=?0)eqn:Z;[injection W as<-;injection E as<- <-;contradiction|]. rewrite ?fix_clock_evaluate in E.
apply N.eqb_neq in Z.
assert(En:QJ.entry_call s f args body ls rt)by(exists vs;auto).
pose proof(P vs body ls rt ltac:(first[exact Args|reflexivity])ltac:(first[exact L|reflexivity]))as Bd.
destruct(evaluate(body,set_locals ls(dec_clock s)))as[o z]eqn:B.
assert(Good:o<>Some TimeOut)by(intros ->;injection E as<- _;contradiction).
destruct(Yaz YA body(set_locals ls(dec_clock s)))as[j J];rewrite J in W.
destruct(Bd _ _ _ B Good J)as(X&Y);change(room(set_locals ls(dec_clock s)))with(room s)in X.
assert(Mz:mapped z)by exact(YI _ _ _ _ B M).
destruct o as[res|];[destruct res as[| | | |v|eid exn|ev]|];cbn beta iota in W;cbn[owed resumes spare spared]in X;try solve[injection W as<-;injection E as<- <-;split;[cbn[owed resumes spare spared];try change(room(empty_locals z))with(room z);nia|try discriminate;intros _;exact(Y eq_refl)]].
destruct(andb _ _)eqn:Sh;[|injection W as<-;injection E as<- <-;split;[cbn[owed resumes spare spared];lia|discriminate]].
apply Bool.andb_true_iff in Sh as[S1 S2];apply bool_decide_spec in S1;apply bool_decide_spec in S2.
lazymatch type of W with context[source_work _ q ?entry] =>destruct(Yaz YA q entry)as[h Hw];rewrite Hw in W;destruct(evaluate(q,entry))as[o2 y]eqn:Qe;destruct(Q vs body ls rt v z ltac:(first[exact Args|reflexivity])ltac:(first[exact L|reflexivity])ltac:(first[exact B|reflexivity])ltac:(congruence)ltac:(congruence)Z Mz(Y eq_refl)o2 y h Qe)as(X2&Y2); [injection E as<- _;exact good|exact Hw|];change(room entry)with(room z)in X2 end.
injection E as<- <-;injection W as<-;split;[lazymatch goal with|-context[owed C o2 ?w]=>change(owed C o2 w)with(owed C o2 y)end;nia|exact Y2].
Qed.
Lemma YlOG kind f args a(s:state 64 F): (forall vs body ls rt,extra.OPT_MMAP(eval s)args=Some vs ->lookup_code(code s)f vs=Some(body,(ls,rt)) ->YlNl C Extra(set_locals ls(dec_clock s))body a) ->Yg8(panLang.Call kind f args)=true ->(forall dst h,kind<>Some(dst,Some h)) ->mapped s ->has_heap s ->once s(panLang.Call kind f args) (YA(panLang.Call kind f args)+a).
Proof.
intros P Pure Hd M H r t k E good W.
rewrite YaO in W;cbn[work_layer]in W;unfold YgK in W.
rewrite evaluate_eqn in E;cbn[evaluate_body]in E.
destruct(extra.OPT_MMAP _ _)as[vs|]eqn:Args;[|injection W as<-;injection E as<- <-;split;[cbn[owed resumes spare spared];lia|discriminate]].
destruct(lookup_code _ _ _)as[[body[ls rt]]|]eqn:L;[|injection W as<-;injection E as<- <-;split;[cbn[owed resumes spare spared];lia|discriminate]].
destruct(clock s=?0)eqn:Z;[injection W as<-;injection E as<- <-;contradiction|]. rewrite ?fix_clock_evaluate in E.
apply N.eqb_neq in Z.
assert(En:QJ.entry_call s f args body ls rt)by(exists vs;auto).
pose proof(P vs body ls rt ltac:(first[exact Args|reflexivity])ltac:(first[exact L|reflexivity]))as Bd.
destruct(evaluate(body,set_locals ls(dec_clock s)))as[o z]eqn:B.
assert(Good:o<>Some TimeOut)by(intros ->;injection E as<- _;contradiction).
destruct(Yaz YA body(set_locals ls(dec_clock s)))as[j J];rewrite J in W.
destruct(Bd _ _ _ B Good J)as(X&Y);change(room(set_locals ls(dec_clock s)))with(room s)in X.
assert(Mz:mapped z)by exact(YI _ _ _ _ B M).
destruct o as[res|];[destruct res as[| | | |v|eid exn|ev]|];cbn beta iota in W,E;cbn[owed resumes spare spared]in X;try solve[injection W as<-;injection E as<- <-;split;[cbn[owed resumes spare spared];try change(room(empty_locals z))with(room z);nia|try discriminate;intros _;exact(Y eq_refl)]].
- assert(W0:Some(YA(panLang.Call kind f args)+(j+0))=Some k)by(destruct kind as[[? [[? [? ?]]|]]|];exact W);rewrite N.add_0_r in W0;injection W0 as<-;clear W.
destruct(negb _)in E;[injection E as<- <-;split;[cbn[owed resumes spare spared];lia|discriminate]|].
destruct kind as[[[[kd key]|]h]|];try solve[injection E as<- <-;split;[settle C z|intros _;exact(Y eq_refl)]].
destruct(is_valid_value _ _ _ _)in E;injection E as<- <-;[|split;[cbn[owed resumes spare spared];lia|discriminate]].
destruct(Y eq_refl)as(low&Al);destruct kd.
+split;[settle C z|intros _;exists low;exact Al].
+assert(Ne:key<>strlit "heap_ptr").
{ unfold Yg8 in Pure;cbn[keeps_key]in Pure;apply andb_true_iff in Pure as[_ Rest];apply andb_true_iff in Rest as[D _].
cbn[YazT]in D;apply bool_decide_spec in D;congruence. }
destruct(YkUp low z Al)as(hp&Hp&Rz).
lazymatch goal with|-context[owed C _ ?u]=>assert(Au:YaJ(w2n hp)(globals u))by(destruct Hp as(h0&H0&B0);exists h0;split;[change(FLOOKUP(globals z|+ (key,v))(strlit "heap_ptr")=Some(ValWord h0));rewrite FLOOKUP_UPDATE;destruct(decide _);[congruence|exact H0]|exact B0]);pose proof(YkUq _ u Au)as Ru end.
split;[cbn[owed resumes spare spared];nia|intros _;eexists;exact Au].
- destruct kind as[[dst[[label[binding handler]]|]]|];cbn beta iota in W,E;[exact(False_ind _(Hd _ _ eq_refl))| |].
all:injection W as<-;injection E as<- <-;split;[settle C z|intros _;exact(Y eq_refl)].
Qed.
Lemma YlOH e p q a b(s:state 64 F):(forall w,eval s e=Some(ValWord w) ->w<>n2w 0 ->once s p a) ->(eval s e=Some(ValWord(n2w 0)) ->once s q b) ->once s(If e p q) (YA(If e p q)+N.max a b).
Proof.
intros P Q r t k E Nt W;rewrite YaO in W;cbn[work_layer]in W.
rewrite evaluate_eqn in E;cbn[evaluate_body]in E.
destruct(eval s e)as[[[w]| |]|]eqn:G;try solve[injection W as<-;injection E as<- <-;split;[cbn[owed resumes spare spared];lia|discriminate]].
rewrite<-?YaO in W.
destruct(bool_decide(w=n2w 0))eqn:Z;cbn[negb]in*.
- destruct(Yaz YA q s)as[j J];rewrite J in W;injection W as<-.
destruct(Q ltac:(apply bool_decide_spec in Z;subst w;first[exact G|reflexivity])_ _ _ E Nt J)as(X&Y);split;[lia|exact Y].
- destruct(Yaz YA p s)as[j J];rewrite J in W;injection W as<-.
destruct(P w ltac:(first[exact G|reflexivity])ltac:(intro Zw;rewrite(proj2(bool_decide_spec _)Zw)in Z;discriminate Z)_ _ _ E Nt J)as(X&Y);split;[lia|exact Y].
Qed.
Definition leaf(p:prog 64):bool:=match p with panLang.Skip|panLang.Assign _ _ _|panLang.Store _ _|panLang.Raise _ _|panLang.Return _=>true|_=>false end.
Lemma leaf_here p(s:state 64 F):leaf p=true ->floor_ok p=true ->mapped s ->has_heap s ->once s p(YA p).
Proof.
intros L Ok M H;apply YlNo;[exact Ok|exact M|exact H|];intros r t k E Nt W.
rewrite YaO in W;destruct p;try discriminate L;cbn[work_layer]in W;injection W as<-;lia.
Qed.
Definition entry_env(T:mlstring ->option N):=forall f n,T f=Some n ->forall(s:state 64 F)vs body ls rt,mapped s ->has_heap s ->lookup_code Yi f vs=Some(body,(ls,rt)) ->YlNl C Extra(set_locals ls(dec_clock s))body n.
Variable T:mlstring ->option N.
Variable Env:entry_env T.
Fixpoint walk(p:prog 64):option N:=match p with|Dec _ _ _ q=>match walk q with Some n=>Some(YA p+n)|None=>None end|Seq a b=>match walk a,walk b with Some x,Some y=>Some(1+(x+y))|_,_=>None end|If _ a b=>match walk a,walk b with Some x,Some y=>Some(YA p+N.max x y)|_,_=>None end|DecCall _ _ f _ q=>match T f,walk q with Some x,Some y=>Some(YA p+(x+y))|_,_=>None end|panLang.Call(Some(_,None))f _=>if Yg8 p then match T f with Some x=>Some(YA p+x)|None=>None end else None|_=>if leaf p&&floor_ok p then Some(YA p)else None end.
Theorem walk_ok p:forall n(s:state 64 F),walk p=Some n ->mapped s ->has_heap s ->once s p n.
Proof.
induction p;intros n0 st Q M H;cbn[walk]in Q;try solve[destruct(_&&_)%bool eqn:B in Q;[|discriminate Q];apply andb_true_iff in B as(B1&B2);injection Q as<-;exact(leaf_here _ st B1 B2 M H)].
- destruct(walk p)as[x|]eqn:W;[|discriminate Q];injection Q as<-;apply YlNs;[|exact M|exact H];intros v _;exact(IHp x(set_var _ v st)eq_refl M H).
- destruct(walk p1)as[x|]eqn:W1;[|discriminate Q];destruct(walk p2)as[y|]eqn:W2;[|discriminate Q];injection Q as<-.
apply seq_here;[exact(IHp1 x st eq_refl M H)|intros u _ Mu Hu;exact(IHp2 y u eq_refl Mu Hu)|exact M|exact H].
- destruct(walk p1)as[x|]eqn:W1;[|discriminate Q];destruct(walk p2)as[y|]eqn:W2;[|discriminate Q];injection Q as<-.
apply YlOH;[intros w _ _;exact(IHp1 x st eq_refl M H)|intros _;exact(IHp2 y st eq_refl M H)].
- destruct o as[[dst[h|]]|];try discriminate Q.
destruct(Yg8 _)eqn:Wr;[|discriminate Q];destruct(T m)as[x|]eqn:Tm;[|discriminate Q];injection Q as<-.
apply YlOG;[|exact Wr|intros d h Bad;discriminate Bad|exact M|exact H].
intros vs body ls rt _ L;rewrite(proj1 M)in L;exact(Env _ _ Tm st vs body ls rt M H L).
- destruct(T m0)as[x|]eqn:Tm;[|discriminate Q];destruct(walk p)as[y|]eqn:W;[|discriminate Q];injection Q as<-.
apply YlNt;[|intros vs body ls rt v z _ _ _ Mz Hz;apply(IHp y);[reflexivity|exact Mz|exact Hz]|exact M|exact H].
intros vs body ls rt _ L;rewrite(proj1 M)in L;exact(Env _ _ Tm st vs body ls rt M H L).
Qed.
Variable mk:prog 64 ->bool.
Fixpoint spine(n:N)(p:prog 64):option N:=if mk p then Some n else match p with|Dec _ _ _ q=>match spine n q with Some x=>Some(YA p+x)|None=>None end|Seq a b=>match walk a,spine n b with Some x,Some y=>Some(1+(x+y))|_,_=>None end|DecCall _ _ f _ q=>match T f,spine n q with Some x,Some y=>Some(YA p+(x+y))|_,_=>None end|_=>None end.
Theorem spine_ok n p:forall m(s:state 64 F),spine n p=Some m ->mapped s ->has_heap s -> (forall target u,caller_path mk target u p s ->mapped u ->has_heap u ->once u target n) ->once s p m.
Proof.
induction p;intros total st Q M H At;cbn[spine]in Q;match type of Q with context[mk ?q]=>destruct(mk q)eqn:Mk;[injection Q as<-;exact(At _ st(at_mark _ _ _ Mk)M H)|]end;try discriminate Q.
- destruct(spine n p)as[x|]eqn:W;[|discriminate Q];injection Q as<-;apply YlOE;[|exact M|exact H];intros v V Sh.
apply(IHp x);[reflexivity|exact M|exact H|];intros tg u Path Mu Hu;exact(At tg u(after_dec _ _ _ _ _ _ _ _ _ Mk V Sh Path)Mu Hu).
- destruct(walk p1)as[x|]eqn:W1;[|discriminate Q];destruct(spine n p2)as[y|]eqn:W2;[|discriminate Q];injection Q as<-.
apply seq_here;[exact(walk_ok p1 x st W1 M H)| |exact M|exact H];intros z E Mz Hz.
refine(IHp2 y z eq_refl Mz Hz _);intros tg u Path Mu Hu;exact(At tg u(Yxi _ _ _ _ _ _ _ Mk E Path)Mu Hu).
- destruct(T m0)as[x|]eqn:Tm;[|discriminate Q];destruct(spine n p)as[y|]eqn:W;[|discriminate Q];injection Q as<-.
apply YlOF;[| |exact M|exact H].
+intros vs body ls rt _ L;rewrite(proj1 M)in L;exact(Env _ _ Tm st vs body ls rt M H L).
+intros vs body ls rt v z A L E S1 S2 Ck Mz Hz;apply(IHp y);[reflexivity|exact Mz|exact Hz|];intros tg u Path Mu Hu.
exact(At tg u(after_bind _ _ _ _ _ _ _ _ _ _ _ _ _ _ Mk(ex_intro _ vs(conj A(conj L Ck)))E S1 S2 Path)Mu Hu).
Qed.
End Walk.
End QdfV.
Module QdfW.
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
Import QaZ QQ.
Import Parameters SourceSemantics.
Import ProtectedGlobal.
Import Q7j QWx Qa7.
Import Qa0Z QyP QcGH Qao Qay QbM QeQ QaP Qbn Qds Qg3 QdXz QdZ4 QdZ6 Qdar Qdas Qdag QdfN.
Import FrameIterationWork(YMn).
Import MappedSelectedCopy(normal_bind_grades).
Import Qcg QdW8 QdZA Qdat QdfP QdfQ.
Import QdfS QdfT QdfU QdfV QcGH Qa0a QCE Qdar Qk5.
Open Scope N_scope.
Open Scope hol_string_scope.
Local Opaque evaluate Yi guestAst source_work.
  Section Called.
Context {F:Type}.
Variable C:N.
Local Abbreviation called:=(@YlNl F C YAk).
Lemma field_low:field_cost<=YAk.
Proof. vm_compute;discriminate. Qed.
Lemma entry_facts f ps body sh vs b ls rt:FLOOKUP Yi f=Some(ps,(body,sh)) ->lookup_code Yi f vs=Some(b,(ls,rt)) ->b=body/\ls=FEMPTY|++list.ZIP(List.map fst ps,vs) /\List.map snd ps=List.map(shape_of(a:=64))vs.
Proof.
intros D L;unfold lookup_code in L;rewrite D in L;destruct(_&&_)%bool eqn:B in L;[|discriminate L];injection L as<- <- _.
apply andb_true_iff in B as(_&B);apply bool_decide_spec in B;split;[reflexivity|split;[reflexivity|]].
clear -B;induction B as[|x y l m H _ IH];[reflexivity|cbn[List.map];f_equal;[exact H|exact IH]].
Qed.
Lemma YlOI f ps body sh n:FLOOKUP Yi f=Some(ps,(body,sh)) ->@Yb1 F YA body n ->floor_ok body=true ->forall(s:state 64 F)vs b ls rt,mapped s ->has_heap s ->lookup_code Yi f vs=Some(b,(ls,rt)) ->called(set_locals ls(dec_clock s))b n.
Proof.
intros D Fine Fl s vs b ls rt M H L;destruct(entry_facts _ _ _ _ _ _ _ _ D L)as(-> & -> &_).
apply call_split;[exact Fl|exact M|exact H|];intros r t k E Nt W0;lazymatch type of E with evaluate(_,?st)=_=>pose proof(Fine st r t k M E Nt W0)as Any end;lia.
Qed.
Lemma YlOJ f ps body sh cheap:FLOOKUP Yi f=Some(ps,(body,sh)) ->@spec_ok F f(field field_cost cheap(fun _=>True)) ->floor_ok body=true ->cheap<=field_cost ->forall(s:state 64 F)vs b ls rt,mapped s ->has_heap s ->lookup_code Yi f vs=Some(b,(ls,rt)) ->called(set_locals ls(dec_clock s))b cheap.
Proof.
intros D Ok Fl Le s vs b ls rt M H L;destruct(entry_facts _ _ _ _ _ _ _ _ D L)as(-> & -> &Sh).
apply call_split;[exact Fl|exact M|exact H|];intros r t k E Nt W0;pose proof field_low as Low.
lazymatch type of E with evaluate(_,?st)=_=>pose proof(Ok _ _ _ D st _ vs(fun k=>k<=field_cost)(fun _ _ k=>k<=cheap)M(YB4 _ st)eq_refl Sh(conj(fun k Hk=>Hk)(fun v w' k Hk _ _=>Hk))_ _ _ E Nt W0)as Q end.
destruct r as[[]|];cbn[spared];cbv beta iota in Q;try lia;destruct Q as(? &_&Q);lia.
Qed.
Definition clear_cost:N:=2590459777786.
Definition YlOK:list(mlstring*N):=[(strlit "memzero",clear_cost);(strlit "tx_scalar_word",5000);(strlit "tx_scalar_u256",12000);(strlit "tx_fixed_bytes",2000); (strlit "tx_to_item",2000);(strlit "tx_bytes_item",2000)].
Definition fields(f:mlstring):option N:=match List.find(fun x=>bool_decide(fst x=f))YlOK with Some x=>Some(snd x)|None=>None end.
Local Transparent Yi guestAst.
Lemma clear_decl:exists ps body sh,FLOOKUP Yi(strlit "memzero")=Some(ps,(body,sh)) /\floor_ok body=true.
Proof. do 3 eexists;split;vm_compute;reflexivity. Qed.
Local Opaque Yi guestAst.
Theorem YlOL:@entry_env F C YAk fields.
Proof.
intros f n Q s vs b ls rt M H L;unfold fields,YlOK in Q;cbn[List.find fst snd]in Q.
repeat match type of Q with context[bool_decide(?x=f)]=>destruct(bool_decide(x=f))eqn:Eq;[apply bool_decide_spec in Eq;subst f;injection Q as<-|clear Eq]end;[..|discriminate Q].
- destruct clear_decl as(ps&body&sh&D&Fl);refine(YlOI _ _ _ _ _ D _ Fl s vs b ls rt M H L);refine(Yamv _ _ _ _ _ D _);vm_compute;reflexivity.
- refine(YlOJ _ _ _ _ _ scalar_word_decl(scalar_word_ok F)_ _ s vs b ls rt M H L);vm_compute;[reflexivity|discriminate].
- refine(YlOJ _ _ _ _ _ scalar_wide_decl(scalar_wide_ok F)_ _ s vs b ls rt M H L);vm_compute;[reflexivity|discriminate].
- refine(YlOJ _ _ _ _ _ fixed_item_decl(fixed_item_ok F)_ _ s vs b ls rt M H L);vm_compute;[reflexivity|discriminate].
- refine(YlOJ _ _ _ _ _ YlO6(YlO8 F)_ _ s vs b ls rt M H L);vm_compute;[reflexivity|discriminate].
- refine(YlOJ _ _ _ _ _ YlO7(YlO9 F)_ _ s vs b ls rt M H L);vm_compute;[reflexivity|discriminate].
Qed.
  Definition YlOM:N:=Eval vm_compute in 1300+count_steps YDE.
Definition YlON:N:=Eval vm_compute in YlO3 YDE.
Definition YlOO(v:panSem.v 64)(k:N):Prop:=match v with panSem.RStruct[panSem.Val(Word _);panSem.Val(Word n)]=>k<=1300+count_steps(w2n n)|_=>True end.
Definition YlOP(v:panSem.v 64)(k:N):Prop:=match v with panSem.RStruct[panSem.Val(Word f);panSem.Val(Word _);panSem.Val(Word n);panSem.Val(Word _)]=>k<=1100+YlFN f n|_=>True end.
Lemma YlOQ(s:state 64 F)arr idx p n lo hi vs b ls rt:mapped s ->has_heap s ->vs=[ValWord arr;ValWord idx] ->descriptor s arr idx p n ->lo<=w2n p ->w2n p+w2n n<=hi ->hi<dimword 64 ->hi-lo<=YDE ->lookup_code Yi(strlit "tx_list_item")vs=Some(b,(ls,rt)) ->called(set_locals ls(dec_clock s))b YlOM.
Proof.
intros M H ->Ds Lo Hi Top Len L;destruct(entry_facts _ _ _ _ _ _ _ _ list_item_decl L)as(-> & -> &Sh).
apply call_split;[vm_compute;reflexivity|exact M|exact H|];intros r t k E Nt W0.
lazymatch type of E with evaluate(_,?st)=_=>pose proof(YlOA F st r t k M E Nt W0)as Any end;pose proof field_low as Low;destruct r as[[]|];cbn[spared];try lia.
lazymatch type of E with evaluate(_,?st)=_=>set(entry:=st)in*end.
assert(A:Ya entry(strlit "arr")arr)by(unfold entry,Ya;cbn[set_locals locals list.ZIP list.MAP List.map];rewrite FLOOKUP_FUPDATE_LIST;reflexivity).
assert(I:Ya entry(strlit "i")idx)by(unfold entry,Ya;cbn[set_locals locals list.ZIP list.MAP List.map];rewrite FLOOKUP_FUPDATE_LIST;reflexivity).
destruct(Yhm6 entry t arr idx p n hi v M A I Ds Hi Top E)as(a&m& -> &P1&P2).
pose proof(run_paid F _ _ _ _ _ entry t[ValWord arr;ValWord idx]_ k YlOO(YlNf F)list_item_decl M eq_refl eq_refl(fun w=>conj(fun _=>Logic.I)(fun a n w' k Hk=>Hk))E W0)as Q;cbn[YlOO ValWord]in Q.
pose proof(count_mono(w2n m)YDE ltac:(lia))as Mo;assert(Eq:YlOM=1300+count_steps YDE)by(vm_compute;reflexivity);rewrite Eq;lia.
Qed.
Lemma YlOR(s:state 64 F)p n vs b ls rt:mapped s ->has_heap s ->vs=[ValWord p;ValWord n] ->w2n p+w2n n<dimword 64 ->w2n n<=YDE ->lookup_code Yi(strlit "rlp_decode_fully")vs=Some(b,(ls,rt)) ->called(set_locals ls(dec_clock s))b YlOM.
Proof.
intros M H ->Top Len L;pose proof L as L0;destruct(entry_facts _ _ _ _ _ _ _ _ YlFT L)as(-> &Els&Sh).
apply call_split;[vm_compute;reflexivity|exact M|exact H|];intros r t k E Nt W0.
lazymatch type of E with evaluate(_,?st)=_=>pose proof(YlOD F st r t k M E Nt W0)as Any end;pose proof field_low as Low;destruct r as[[]|];cbn[spared];try lia.
pose proof(YaAp p n _ _ _(dec_clock s)t v M L0 E)as Full.
destruct(YaAq _ _ _ Full Top)as(flag&a&m& -> &P1&P2).
pose proof(run_paid F _ _ _ _ _(set_locals ls(dec_clock s))t[ValWord p;ValWord n]_ k YlOP(YlFV F)YlFT M Els eq_refl(fun w=>conj(fun _=>Logic.I)(fun f a n t w' k Hk=>Hk))E W0)as Q;cbn[YlOP ValWord]in Q.
pose proof(YlNc flag m);pose proof(count_mono(w2n m)YDE ltac:(lia))as Mo;assert(Eq:YlOM=1300+count_steps YDE)by(vm_compute;reflexivity);rewrite Eq;lia.
Qed.
Lemma YlOS(s:state 64 F)p n vs b ls rt:mapped s ->has_heap s ->vs=[ValWord p;ValWord n] ->w2n n<=YDE ->lookup_code Yi(strlit "decode_blob_hashes")vs=Some(b,(ls,rt)) ->called(set_locals ls(dec_clock s))b YlON.
Proof.
intros M H ->Len L;destruct(entry_facts _ _ _ _ _ _ _ _ hashes_decl L)as(-> &Els&Sh).
apply call_split;[vm_compute;reflexivity|exact M|exact H|];intros r t k E Nt W0.
lazymatch type of E with evaluate(_,?st)=_=>pose proof(hashes_work F st r t k M E Nt W0)as Any end;assert(Low:hashes_price<=YAk)by(vm_compute;discriminate);destruct r as[[]|];cbn[spared];try lia.
pose proof(run_paid F _ _ _ _ _(set_locals ls(dec_clock s))t[ValWord p;ValWord n]_ k(fun _ k=>k<=YlO3(w2n n))(YlO5 F)hashes_decl M Els eq_refl(fun w=>conj(fun _=>Logic.I)(fun v w' k Hk=>Hk))E W0)as Q;cbv beta in Q.
assert(Mo:YlO3(w2n n)<=YlO3 YDE)by(pose proof(count_mono(w2n n)YDE Len);unfold YlO3;generalize dependent(count_steps YDE);generalize dependent YDE;intros;nia).
assert(Eq:YlON=YlO3 YDE)by(vm_compute;reflexivity);rewrite Eq;lia.
Qed.
End Called.
End QdfW.
Module QdfX.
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
Import QQ.
Import Parameters SourceSemantics.
Import ProtectedGlobal.
Import Q7j QWx Qa7.
Import Qa0Z QcGF Qao Qay QbM QeQ QaP Qds QdXz QdZ4 QdZ6 Qdar Qdas Qdag QdfN.
Import FrameIterationWork(YMn).
Import MappedSelectedCopy(normal_bind_grades).
Import Qcg QdW8 QdZA Qdat QdfP QdfQ.
Import QdfS QdfV Qa0a Qb3w QCE Qdar.
Open Scope N_scope.
Open Scope hol_string_scope.
Local Opaque evaluate Yi guestAst source_work.
  Import QdfW QaX5 QgX.
Section Slice.
Variable F:Type.
Lemma YlOT(s:state 64 F)db arr last count lo hi fp:YcoD s db arr last count lo hi fp ->sourceBase<=lo ->Ya s YeL(n2w 1) ->exists p n,Ya s(strlit "cur_p")p/\ Ya s(strlit "cur_n")n/\ w2n p+w2n n<dimword 64/\ w2n n<=YDE.
Proof.
intros(hp&sp&top&frames&mode&kinds&live& [_ _[_[Limit _]]_ Mode _ _ _ _ _ _ _ _ _ Cap Payload])Low One.
unfold Ya in Mode,One. rewrite One in Mode.
destruct Payload as[(-> &_)|[(-> &p&n&P&Nn&L&H)|(-> &_)]];try discriminate Mode.
exists p,n;split;[exact P|split;[exact Nn|]].
change(w2n hp<=2952790016)in Limit. change(2701131776<=lo)in Low.
change(w2n p+w2n n<18446744073709551616/\ w2n n<=251658240). lia.
Qed.
Lemma full_return(s t:state 64 F)p n b ls rt v k:mapped s ->w2n p+w2n n<dimword 64 ->w2n n<=YDE ->lookup_code Yi(strlit "rlp_decode_fully")[ValWord p;ValWord n]=Some(b,(ls,rt)) ->evaluate(b,set_locals ls(dec_clock s))=(Some(panSem.Return v),t) ->source_work YA b(set_locals ls(dec_clock s))=Some k ->k<=YlOM/\ exists flag a m,v=panSem.RStruct[ValWord flag;ValWord a;ValWord m;ValWord n] /\ w2n m<=YDE.
Proof.
intros M Top Len L E W0;pose proof L as L0;destruct(entry_facts _ _ _ _ _ _ _ _ YlFT L)as(-> &Els&Sh).
pose proof(YaAp p n _ _ _(dec_clock s)t v M L0 E)as Full.
destruct(YaAq _ _ _ Full Top)as(flag&a&m& -> &P1&P2).
split;[|exists flag,a,m;split;[reflexivity|lia]].
pose proof(run_paid F _ _ _ _ _(set_locals ls(dec_clock s))t[ValWord p;ValWord n]_ k YlOP(YlFV F)YlFT M Els eq_refl(fun w=>conj(fun _=>Logic.I)(fun f a n t w' k Hk=>Hk))E W0)as Q;cbn[YlOP ValWord]in Q.
pose proof(YlNc flag m);pose proof(count_mono(w2n m)YDE ltac:(lia))as Mo;assert(Eq:YlOM=1300+count_steps YDE)by(vm_compute;reflexivity);rewrite Eq;lia.
Qed.
Lemma YlOU(s t:state 64 F)p len v k:mapped s ->locals s=FEMPTY|++list.ZIP([strlit "p";strlit "len"],[ValWord p;ValWord len]) ->w2n len<=YDE ->evaluate(Yh guestFn_rlp_list_to_slices,s)=(Some(panSem.Return v),t) ->source_work YA(Yh guestFn_rlp_list_to_slices)s=Some k ->k<=list_flat.
Proof.
intros M Ls Len E W0.
exact(run_paid F _ _ _ _ _ s t[ValWord p;ValWord len]_ k(fun _ k=>k<=list_flat)(YlNU F)slices_lookup M Ls eq_refl(fun w=>conj(fun _=>Logic.I)(fun a n w' k Hn Hk=>YlNv k n len Len Hn Hk))E W0).
Qed.
End Slice.
Eval vm_compute in(YlOM,list_flat).
End QdfX.
Module QdfY.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import QN QQ QtU Qa12 Qa13.
Open Scope N_scope.
Local Opaque Yi evaluate.
Import asm.
Import QT Q53.
Import Ast.
Import Parameters.
Import Qf0 Qao Qay Qa8 Qcg.
Import Q7t QbM.
Import extra.
Import QdYH QdYG QdXz QdYF QkT QdfX QdfS QdfW QBQ Qa13 Q7t.
Import Qd1 QdfM.
Definition local_price(f:mlstring):option N:=if bool_decide(f=strlit "node_new_branch")then Some Qdah.YlFg else if bool_decide(f=strlit "scratch_alloc")then Yda YaaQ(Yh guestFn_scratch_alloc)else YlNP f.
Lemma YlOV {F}:@Ydq F local_price.
Proof.
intros f ps b sh n D Q;unfold local_price in Q.
destruct(bool_decide(f=strlit "node_new_branch"))eqn:B.
- apply bool_decide_spec in B;subst f;destruct Qdaj.YlFw as(_ps&L).
rewrite L in D;injection D as _<- _;injection Q as<-;apply Qdaj.YlFs.
- destruct(bool_decide(f=strlit "scratch_alloc"))eqn:S.
+apply bool_decide_spec in S;rewrite S in D.
assert(L:exists a r,FLOOKUP Yi(strlit "scratch_alloc")=Some(a,(Yh guestFn_scratch_alloc,r)))by(vm_compute;eexists;eexists;reflexivity).
destruct L as(a&r&L);rewrite L in D;injection D as _<- _.
exact(YdY _ YaaR _ _ Q).
+exact(YlNQ _ _ _ _ _ D Q).
Qed.
Definition after_slices:=match list_site with DecCall _ _ _ _ tail=>tail|_=>panLang.Skip end.
Definition branch_price:N:=Eval vm_compute in match region_quote tag_pair loop local_price after_slices with Some v=>v|None=>0 end.
Print branch_price.
Theorem after_paid F:@YlAl F after_slices branch_price.
Proof.
apply(YlAp tag_pair _ YlOV).
- assert(E:marked_regions tag_pair after_slices=[(pair_piece,light_fee)])by(vm_compute;reflexivity).
rewrite E;intros q n[Eq|[]];injection Eq as<- <-;apply pair_light.
- vm_compute;reflexivity.
Qed.
Definition field i:=RField i(Var Local(strlit "it")):exp 64.
Definition YlOW:=DecCall(strlit "sl") (Comb[One;One]) (strlit "rlp_list_to_slices") [field 1;field 2]after_slices.
Lemma list_paid {F} (s t:state 64 F)f p n z v k:mapped s ->w2n n<=YDE ->FLOOKUP(locals s)(strlit "it")=Some(panSem.RStruct[ValWord f;ValWord p;ValWord n;ValWord z]) ->evaluate(YlOW,s)=(Some(panSem.Return v),t) ->source_work YA YlOW s=Some k ->k<=100+list_flat+branch_price.
Proof.
intros M Len It E W. unfold YlOW in E,W.
destruct(YaZ8 _ _ _ _ _ _ _ _ _ E W)as(vs&b&ls&rt&val&mid&u&j&h&Args&Look&Call&J&Body&H& ->).
cbn[field extra.OPT_MMAP eval]in Args;rewrite It in Args;cbn in Args;injection Args as<-.
rewrite(proj1 M)in Look.
destruct(entry_facts _ _ _ _ _ _ _ _ Q7t.slices_lookup Look)as(-> &Loc&_).
pose proof(YlOU F(set_locals ls(dec_clock s))_ p n val j M Loc Len Call J)as L.
pose proof(YI _ _ _ _ Call(M:mapped(set_locals ls(dec_clock s))))as Mm.
pose proof(after_paid F(set_var(strlit "sl")val(set_locals(locals s)mid))_ _ _(Mm:mapped(set_var(strlit "sl")val(set_locals(locals s)mid)))Body I H)as A.
assert(S:YA YlOW<=100)by(vm_compute;discriminate).
unfold YlOW in S;lia.
Qed.
End QdfY.
Module QdfZ.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import QN QU QQ QtU Qa12.
Open Scope N_scope.
Local Opaque Yi evaluate.
Import asm.
Import QT Q53.
Import Ast.
Import Parameters.
Import Qf0 Qao Qay Qcg.
Import Q7t QbM.
Import extra.
Import QdXz QdfM QdfY QdfX QdfS QdfW Qdb9 Qdb4 QAE Qy1 Q7t.
Lemma YlOX {F} (s t:state 64 F)f p n z v k:mapped s ->w2n n<=YDE ->FLOOKUP(locals s)(strlit "it")=Some(panSem.RStruct[ValWord f;ValWord p;ValWord n;ValWord z]) ->evaluate(Seq guard YlOW,s)=(Some(panSem.Return v),t) ->source_work YA(Seq guard YlOW)s=Some k ->k<=1101+list_flat+branch_price.
Proof.
intros M Len It E W. rewrite YaO in W;cbn[work_layer]in W.
rewrite evaluate_eqn in E;cbn[evaluate_body]in E;rewrite fix_clock_evaluate in E.
destruct(evaluate(guard,s))as[r u]eqn:G;rewrite<-!YaO in W.
destruct(Yaz YA guard s)as[j J];rewrite J in W.
destruct r as[r|].
- injection E as -> ->. pose proof(YlNR s _ _ _ M G ltac:(discriminate)J)as Gc.
apply(grade_sum 1 j)in W;lia.
- pose proof(YlNR s _ _ _ M G ltac:(discriminate)J)as Gc. pose proof(guard_same _ _ M G);subst u.
destruct(Yaz YA YlOW s)as[h H];rewrite H in W.
pose proof(QdfY.list_paid _ _ _ _ _ _ _ _ M Len It E H).
apply(grade_sum 1(j+h))in W;lia.
Qed.
Definition start_step:=Seq(YagK 3(strlit "it")(strlit "rlp_decode_fully") [Var Local(strlit "p");Var Local(strlit "n")])(Seq guard YlOW).
Definition YlOY:=2000+YlOM+list_flat+branch_price.
Theorem YlOZ {F}(s t:state 64 F)p n v k:mapped s ->Ya s(strlit "p")p ->Ya s(strlit "n")n ->w2n p+w2n n<dimword 64 ->w2n n<=YDE ->evaluate(Yh guestFn__decode_step,s)=(Some(panSem.Return v),t) ->source_work YA(Yh guestFn__decode_step)s=Some k ->k<=YlOY.
Proof.
intros M P N Top Len E W.
change(evaluate(Dec(strlit "it") (Comb[One;One;One;One]) (panLang.RStruct[panLang.Const(n2w 0);panLang.Const(n2w 0);panLang.Const(n2w 0);panLang.Const(n2w 0)]) (Dec(strlit "e")One(panLang.Const(n2w 0))start_step),s)=(Some(panSem.Return v),t))in E.
destruct(YXL _ _ _ _ _ _ _ _ E W)as(it&z1&w1&_&Run1&W1& ->).
destruct(YXL _ _ _ _ _ _ _ _ Run1 W1)as(er&z2&w2&_&Run2&W2& ->).
lazymatch type of Run2 with evaluate(_,?x)=_=>set(start:=x)in*end.
unfold start_step in Run2,W2.
destruct(YlH9 _ _ _ _ _ _ _ _ _(proj1 M:code start=Yi)Run2 W2)as(vs&pc&ls&sh&value&parsed&j1&w3&Args&Look&Parse&J1&Run3&W3& ->).
assert(Vs:vs=[ValWord p;ValWord n]).
{ unfold start in Args;cbn[eval extra.OPT_MMAP set_var set_locals locals]in Args;rewrite !FLOOKUP_UPDATE in Args.
unfold Ya in P,N;change(extra.OPT_MMAP(fun x=>x)[FLOOKUP(locals s)(strlit "p");FLOOKUP(locals s)(strlit "n")]=Some vs)in Args.
rewrite P,N in Args;injection Args as<-;reflexivity. }
subst vs.
destruct(full_return F start parsed p n _ _ _ _ _ M Top Len Look Parse J1)as(Cost&flag&a&m& -> &Small).
pose proof(YI _ _ _ _ Parse(M:mapped(set_locals ls(dec_clock start))))as Mp.
lazymatch type of Run3 with evaluate(_,?st)=_=>set(u:=st)in*end.
assert(It:FLOOKUP(locals u)(strlit "it")=Some(panSem.RStruct[ValWord flag;ValWord a;ValWord m;ValWord n]))by(unfold u;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity).
pose proof(YlOX u _ _ _ _ _ _ _ Mp Small It Run3 W3)as Bill.
repeat match goal with| |-context[YA ?p0]=>let q:=eval vm_compute in(YA p0)in change(YA p0)with q| |-context[operand_steps ?e0]=>let q:=eval vm_compute in(operand_steps e0)in change(operand_steps e0)with q end.
unfold YlOY;lia.
Qed.
Eval vm_compute in YlOY.
End QdfZ.
Module Qdfa.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import QN QU QQ QtU Qa12.
Open Scope N_scope.
Local Opaque Yi evaluate.
Import asm.
Import QT Q53.
Import Ast.
Import Parameters.
Import Qa1C QgX Q7F Qf0 Qbn Qao Qay Qa8 Qcg QdXy QdYB.
Import Q7t QbM.
Import extra.
Import QdXz QdfZ QdfX QaX5 QdfW.
Lemma YlOa {F} db arr last count lo hi fp(s t:state 64 F)j:YcoD s db arr last count lo hi fp ->sourceBase<=lo ->Ya s YeL(n2w 1) ->mapped s ->evaluate(snd YhK,s)=(None,t) ->source_work YA(snd YhK)s=Some j ->j<=5127000000000.
Proof.
intros Build Low M Map E W.
destruct(YlOT F _ _ _ _ _ _ _ _ Build Low M)as(p&n&P&N&Top&Len).
destruct Build as(hp&sp&top&frames&mode&kinds&live& [_ _ _ _ _ _ Db _ _ _ _ _ _ _ _ _]).
rewrite(YaHY _ M)in E.
destruct(Yaz YA YRu s)as[k K].
assert(J:j=4+k).
{ change(source_work YA(If(Cmp Equal(Var Local YeL)(panLang.Const(n2w 1)))YRu other)s=Some j)in W.
rewrite YaO in W;cbn[work_layer]in W;rewrite(branch_guard _ _ _ _ M)in W.
rewrite YaO in K;change(Yix 4(work_layer YA(source_work YA)YRu s)=Some j)in W.
rewrite K in W;injection W;auto. }
destruct(MappedSelectedCopy.normal_bind_grades _ _ _ _ _ _ _ _ E K)as(vs&b&ls&sh&v&u&z&i&h&Args&L&R&I&T&H&B).
change(extra.OPT_MMAP(fun x=>x)[FLOOKUP(locals s)(strlit "db");FLOOKUP(locals s)(strlit "cur_p");FLOOKUP(locals s)(strlit "cur_n")]=Some vs)in Args.
unfold Ya in P,N,Db;rewrite Db,P,N in Args;injection Args as<-.
rewrite(proj1 Map)in L.
assert(D:FLOOKUP Yi(strlit "_decode_step")=Some([(strlit "db",One);(strlit "p",One);(strlit "n",One)],(Yh guestFn__decode_step,Comb[One;One])))by(vm_compute;reflexivity).
destruct(entry_facts _ _ _ _ _ _ _ _ D L)as(-> &Loc&_).
set(en:=set_locals ls(dec_clock s))in*.
assert(P1:Ya en(strlit "p")p/\Ya en(strlit "n")n).
{ unfold en,Ya;cbn[set_locals locals];rewrite Loc;split;reflexivity. }
pose proof(YlOZ en _ p n _ _ Map(proj1 P1) (proj2 P1)Top Len R I)as Cost.
assert(End:@Yb1 F YA decode_tail 1000).
{ assert(Q:exists n,Yda((fun _=>None))decode_tail=Some n/\ n<=1000)by(vm_compute;eexists;split;[reflexivity|discriminate]).
destruct Q as(price&Q&A);intros a r c k' Mp Run G X;exact(N.le_trans _ _ _(YdY _(ltac:(intros ? ? ? ? ? ? Bad;discriminate Bad):@Ydq F(fun _=>None))_ _ Q a r c k' Mp Run G X)A). }
pose proof(YI _ _ _ _ R(Map:mapped(set_locals ls(dec_clock s))))as U.
pose proof(End(set_var(strlit "d")v(set_locals(locals s)u))_ _ _ U T ltac:(discriminate)H)as Tail.
change(k=YA YRu+(i+h))in B.
assert(S:YA YRu<=100)by(vm_compute;discriminate).
assert(C:YlOY<=5126000000000)by(vm_compute;discriminate).
lia.
Qed.
End Qdfa.
Module Qdfb.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import QN QU Qad QtU Qa12.
Open Scope N_scope.
Local Opaque Yi evaluate.
Import asm.
Import QT Q53.
Import Ast.
Import Parameters.
Import QgX Q7F Qa0X Qf0 Qa1I Qbn Qao Qay QdKg QdKf QdKh Qcg Qcz QdXv QdXy.
Import QdXs QdfK QdfL Q7t QdYA QbM.
Definition exit_due(mode:N):N:=if mode=? 1 then 420 else 130.
Import QaX5 QaWb Qdfa.
Local Lemma witness_assembly_after_tick {F}(s:state 64 F)db arr end_db n lo hi fp:YcoD s db arr end_db n lo hi fp ->YcoD(dec_clock s)db arr end_db n lo hi fp.
Proof.
intros(hp&sp&top&frames&mode&kinds&live&Inv).
exists hp,sp,top,frames,mode,kinds,live.
destruct Inv as[M A O T Mode Go D C Trees Records Sep Db Range End Cap Payload].
constructor;try assumption.
- apply(Ycmt s(dec_clock s)hp hp lo hi kinds live kinds live top frames Records);[reflexivity|intros node In;auto|intros;reflexivity|intros;reflexivity].
Qed.
Import QdXs QdfK QdfL.
Lemma scan_floor:floor_ok(snd YhK)=true.
Proof. vm_compute;reflexivity. Qed.
Section Funding.
Context {F:Type}.
Variable C price:N.
Hypothesis Paid:@Yb1 F YA(snd YhK)price.
Hypothesis Fits:price<=41900000000000/\ 700000000000<=C.
Hypothesis Positive:0<C.
Definition bank(n:N):=C*(n+7)/7.
Definition funded_inv(s:state 64 F)n:=has_heap s/\ exists d,funded s d/\ n=bank d.
Lemma bank_room s n:funded_inv s n ->C*room s<=n.
Proof.
intros((lo&hp&H&B) &d&E& ->).
apply N.le_trans with(bank d);[|lia];unfold bank.
rewrite(Ytr s hp H(proj2 B));apply N.div_le_lower_bound;[discriminate|].
change(w2n Yy)with 2952790016.
destruct E as[((p&fp&sp& (P&_) & ->) &_)|(p&fp&sp&root&fs&mode& (_& (P&_) &_) & ->)];rewrite P in H;injection H as<-;unfold tally,residual;nia.
Qed.
Definition assembled(s:state 64 F):Prop:=Ya s go_key(n2w 0) \/exists db arr last count lo hi fp,YcoD s db arr last count lo hi fp/\ sourceBase<=lo.
Lemma funded_cost s n r t k:funded_inv s n ->assembled s ->evaluate(witness_scan,s)=(r,t) ->r<>Some TimeOut ->source_work YA witness_scan s=Some k ->k+owed C r t<=YA witness_scan+0+n.
Proof.
intros Start Valid E Nt W.
refine(Ykd8 C _ _(fun z m=>funded_inv z m/\ assembled z)0(fun z m A=>bank_room z m(proj1 A))_ n s r t(conj Start Valid)E Nt _ W).
intros z m v res u I Guard NZ Clock Body Good j J.
destruct I as(I&State).
destruct State as[Off|(db&arr&last&count&lo&hi&frame&Build&Low)].
{ change(eval z(Cmp NotEqual(Var Local go_key) (panLang.Const(n2w 0)))=Some(ValWord v))in Guard.
cbn[eval]in Guard;rewrite Off in Guard;injection Guard as<-;contradiction. }
pose proof(witness_assembly_after_tick _ _ _ _ _ _ _ _ Build)as Head.
pose proof(bank_room z m I)as Bound.
destruct I as(H&d&I& ->).
destruct I as[(_&Stopped)|(hp&fp&sp&root&frames&mode&Config& ->)].
- change(eval z(Cmp NotEqual(Var Local go_key) (panLang.Const(n2w 0)))=Some(ValWord v))in Guard.
cbn[eval]in Guard;rewrite Stopped in Guard;injection Guard as<-;contradiction.
- pose proof(Paid(dec_clock z)res u j(proj1 Config)Body Good J)as Cost.
pose proof(YdS _(dec_clock z)_ _ scan_floor(proj1 Config)H Body)as Room.
change(resumes res=true ->room u<=room z/\ has_heap u)in Room.
destruct Fits as(Max&High).
assert(Bill:j+YA witness_scan<=100000000000*exit_due mode).
{ assert(S:YA witness_scan<=100)by(vm_compute;discriminate).
unfold exit_due;destruct(mode=?1)eqn:Test;[lia|].
apply N.eqb_neq in Test.
destruct Config as(Map&_&_&_&Md&_&_&Kind).
assert(D:n2w mode<>(n2w 1:word 64)).
{ destruct Kind as[(-> &_)|[(-> &_)| ->]];try contradiction;intro Eq;vm_compute in Eq;discriminate. }
pose proof(QdYJ.other_exit res(dec_clock z)u j _ Md D Map Body Good J);lia. }
assert(Extra:j+C*room z<=bank(tally(residual hp)frames mode)).
{ pose proof Config as(_&Ptr&Ord&_).
rewrite(Ytr z hp(proj1 Ptr) (proj1(proj2 Ord))).
change(w2n Yy)with 2952790016.
unfold bank;apply N.div_le_lower_bound;[discriminate|].
assert(Due:exit_due mode<=pending mode+420)by(unfold exit_due,pending;destruct(mode=?1);lia).
pose proof(N.mul_le_mono_r _ _(exit_due mode)High).
pose proof(N.mul_le_mono_l _ _ C Due).
unfold tally,residual;nia. }
assert(Exit:j+owed C res u<=bank(tally(residual hp)frames mode)+0).
{ unfold owed;destruct(resumes res)eqn:R;[destruct(Room eq_refl)as(L&_);pose proof(N.mul_le_mono_l _ _ C L);lia|lia]. }
destruct res as[exit|].
+destruct exit;try exact Exit;exfalso;exact(YaHq _ _ Body).
+destruct(funded_progress(dec_clock z)u hp fp sp root frames mode Config Body)as(d&Lt&Next).
assert(S:0<YA witness_scan)by(vm_compute;reflexivity).
assert(Step:j+YA witness_scan<=100000000000*QdfK.charge mode u).
{ unfold QdfK.charge;unfold exit_due in Bill;destruct(mode=?1)eqn:One.
{ apply N.eqb_eq in One;subst mode.
destruct Config as(Map&_&_&_&Md&_).
pose proof(YlOa _ _ _ _ _ _ _(dec_clock z)u j Head Low Md Map Body J).
assert(Small:YA witness_scan<=100)by(vm_compute;discriminate);lia. }
destruct(mode=?0)eqn:Z;[|exact Bill].
destruct(bool_decide(Ya u YeL(n2w 2)))eqn:U;[|exact Bill].
apply N.eqb_eq in Z;subst mode;apply bool_decide_spec in U.
destruct Config as(Map&_&_&_&Md&_).
pose proof(YlAh(dec_clock z)u j Md U Map Body J).
assert(Small:YA witness_scan<=100)by(vm_compute;discriminate);lia. }
assert(Spend:bank d+(j+YA witness_scan)<=bank(tally(residual hp)frames mode)).
{ unfold bank;apply N.div_le_lower_bound;[discriminate|].
pose proof(N.mul_div_le(C*(d+7))7 ltac:(discriminate)).
pose proof(N.mul_le_mono_l _ _ C Lt).
pose proof(N.mul_le_mono_r _ _(QdfK.charge mode u)High);nia. }
exists(bank d);fold witness_scan;split;[lia|split].
*split;[split;[exact(proj2(Room eq_refl))|exists d;auto]|].
destruct(YcoF _ _ _ _ _ _ _ _ _ Head Body)as[More|Done].
-- right;exists db,arr,last,count,lo,hi,frame;auto.
-- destruct Done as(_&_&_&_&_&_&_&_&_&Off&_);left;exact Off.
*lia.
Qed.
End Funding.
End Qdfb.
Module Qdfc.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import QN QU QQ Qar Qad QtU Qa12.
Open Scope N_scope.
Local Opaque Yi evaluate.
Import asm.
Import QT Q53.
Import Ast.
Import Parameters.
Import QgX Q7F Qa0X QaZ Qf0 Qa1I Qbn Qao Qa8 QdKg QdKf Qcg Qcz.
Import panProps.
Import QaX5 Qa0X Qa1I Q7F QaWd Qar Qad Q53 QgX QaWu QaVs QAr QT QU QQ QdH QaZ Qg2 QdYL QdfK QdfL Qdfb.
Definition witness_rate:N:=700000000000.
Definition body_allowance C:=YA witness_scan+69*C.
Lemma witness_funded {F} C(s:state 64 F)hp fp sp db arr input size n lo hi:YoM s db arr n lo hi ->w2n arr+16*n<=w2n hp ->Ya s(strlit "db")db ->Ya s(strlit "p")input ->Ya s(strlit "n")size ->sourceBase<=lo ->lo<=w2n input ->w2n input+w2n size<=hi ->hi<=w2n hp ->witness_rate<=C ->mapped s ->has_heap s ->YaH s hp fp sp ->YbD hp fp sp ->YdR C s(Yh guestFn__decode_witness_node_body) (body_allowance C+100).
Proof.
intros Db Extent DB P0 N0 Base Low High Cap Big M H P O.
assert(Paid:@Yb1 F YA(snd YhK)decoder_row)by exact(YdY _(pair_env F)_ _ decoder_row_checked).
assert(Fits:(decoder_row<=41900000000000/\ 700000000000<=C) /\ 0<C).
{ unfold witness_rate in Big;split;[split;[vm_compute;discriminate|assumption]|lia]. }
assert(Goal:forall b,YdR C s(Yh guestFn__decode_witness_node_body)b ->b<=body_allowance C+100 ->YdR C s(Yh guestFn__decode_witness_node_body) (body_allowance C+100)).
{ intros b Q L r t k E Nt W;destruct(Q r t k E Nt W);split;[lia|assumption]. }
eapply Goal.
unfold Yh;cbn[guestFn__decode_witness_node_body body].
eapply here_dec;intros top[= <-];eapply here_dec;intros result[= <-];eapply here_dec;intros curp Pval;eapply here_dec;intros curn Nval;eapply here_dec;intros mode[= <-];eapply here_dec;intros slot[= <-];eapply here_dec;intros go[= <-].
cbn[eval set_var set_locals locals]in Pval,Nval.
rewrite !FLOOKUP_UPDATE,P0 in Pval;injection Pval as<-.
rewrite !FLOOKUP_UPDATE,N0 in Nval;injection Nval as<-.
eapply scan_return with(a:=body_allowance C).
match goal with|- YdR _ ?st _ _=>set(entry:=st)end.
assert(T:Ya entry YbB(n2w 0)).
{ unfold entry,Ya,YbB;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;reflexivity. }
assert(Mode:Ya entry YeL(n2w 1)).
{ unfold entry,Ya,YeL;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;reflexivity. }
assert(Build:YcoD entry db arr hp n lo hi fp).
{ exists hp,sp,(n2w 0),[],1,(fun _=>hashed_block),(fun _=>False).
constructor.
- exact M.
- exact P.
- exact O.
- exact T.
- exact Mode.
- reflexivity.
- unfold entry,Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;exact DB.
- reflexivity.
- split.
+split;[intros node[]|intros a b[]].
+split;[intros node[]|intros node off[]].
- exact Logic.I.
- exact Logic.I.
- apply(Ycno s entry db arr n lo hi hp(Ycnm s db arr n lo hi hp Db(proj1 P)Extent));reflexivity.
- intros node[].
- reflexivity.
- exact Cap.
- right;left;split;[reflexivity|exists input,size].
unfold entry,Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE.
exact(conj eq_refl(conj eq_refl(conj Low High))). }
assert(Rank:funded entry(tally(residual hp) []1)).
{ right;exists hp,fp,sp,(n2w 0),[],1;split;[|reflexivity].
unfold Yro;split;[exact M|split;[exact P|split;[exact O|]]].
assert(Keys:Ya entry YbB(n2w 0) /\ Ya entry YeL(n2w 1)).
{ unfold Ya,entry;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;split;reflexivity. }
split;[exact(proj1 Keys)|split;[exact(proj2 Keys)|split;[reflexivity|split;[exact I|right;right;reflexivity]]]]. }
intros r t k E Nt W.
assert(I:funded_inv C entry(bank C(tally(residual hp) []1)))by(split;[exact H|eexists;split;[exact Rank|reflexivity]]).
split.
- assert(Init:assembled entry)by(right;exists db,arr,hp,n,lo,hi,fp;auto).
pose proof(funded_cost C decoder_row Paid(proj1 Fits) (proj2 Fits)_ _ _ _ _ I Init E Nt W)as L.
change(room entry)with(room s).
rewrite(Ytr s hp(proj1 P) (proj1(proj2 O))).
change(w2n Yy)with 2952790016.
unfold body_allowance;unfold bank,tally,residual in L;cbn[stack_due]in L;change(pending 1)with 52 in L;nia.
- exact(fun R=>proj2(YdS witness_scan entry t r ltac:(vm_compute;reflexivity)M H E R)).
- repeat match goal with|- context[YA ?p] =>let x:=eval vm_compute in(YA p)in change(YA p)with x end;lia.
Qed.
End Qdfc.
Module Qdfd.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import QN QU Qar Qad QtU Qa12.
Open Scope N_scope.
Local Opaque Yi evaluate.
Import asm.
Import QT Q53.
Import Ast.
Import Parameters.
Import Qf0 Qbx Qcg.
Import panProps.
Import QbM Qff Q7t Qdfc.
Import words alignment.
Import lemmas.
Import extra.
Import asm.
Import Base Classical.
Import string.
Import Qcy Qaw Qb6.
Import finite_map.
Import mlstring.
Import panLang.
Import panSem panProps.
Import ffi.
Import Challenge SourceSemantics NatE SubmissionModel Observations.
Import Ast GasLimit HostMemory.
Import QG QT QN QY Qcc Qar Qcg QdYM Qcl Qcn QcR.
Open Scope N_scope. Open Scope hol_string_scope.
Local Opaque evaluate Yi guestAst panSem.evaluate evaluate_decls.
Import Qae QaVs QJ Qdfc.
  Definition YlOb {F} (s:state 64 F) (hp:word 64):Prop:=exists db arr input size n lo hi,YoM s db arr n lo hi/\ w2n arr+16*n<=w2n hp/\ Ya s(strlit "db")db/\ Ya s(strlit "p")input/\ Ya s(strlit "n")size/\ sourceBase<=lo/\ lo<=w2n input/\ w2n input+w2n size<=hi/\ hi<=w2n hp.
Definition Y9Q {F} root(st:state 64 F):Prop:=forall s,reached root st funded_body s ->forall hp,Yn s hp ->w2n hp<=w2n Yy ->YlOb s hp.
Theorem body_paid C:witness_rate<=C ->covered_starts(fun _ _ s0 k=>forall root st,reached QG.entry_call(set_clock k s0)root st ->Y9Q root st ->Ybt C root st funded_body(body_allowance C+100)).
Proof.
intro Big;refine(Ya8 _ _ _(Yab _ _ Ye5 Ycn)).
intros input ctxt s0 k(D&Facts).
unfold start_setup in D;unfold Yef in Facts;cbv zeta in Facts;destruct Facts as(M&Sites&_).
pose proof(Yaa _ _ _ D)as B.
destruct(Yfa(set_clock k s0)M B(Yfb _(proj1 M)Sites))as(U&P).
intros root st Root Scope u Loc Mu H;pose proof(reached_trans _ _ _ _ _ _ Root Loc)as Site;set(start:=set_clock k s0)in*.
assert(A:YZ u).
{ refine(Yld scan_mark start u funded_body 0 _ _ eq_refl eq_refl _ _ _ M B U P eq_refl Site(N.le_0_l _)).
- vm_compute;reflexivity.
- vm_compute;reflexivity.
- vm_compute;reflexivity.
- destruct tag;reflexivity.
- intros tag tail;destruct tag;vm_compute;reflexivity. }
destruct A as(h&fp&sp&Ptr&O).
destruct(Scope u Loc h(proj1 Ptr) (proj1(proj2 O)))as(db&arr&p0&size&n&lo&hi&Db&Fit&DB&P0&N0&Base&Low&High&Cap).
exact(witness_funded C u h fp sp db arr p0 size n lo hi Db Fit DB P0 N0 Base Low High Cap Big Mu H Ptr O).
Qed.
Definition core_name:=strlit "_decode_witness_node_body".
Definition chain_names:=List.map strlit["_decode_witness_node_mpt";"_decode_witness_node";"decode_witness_to_mpt";"mpt_from_witness"].
Definition decoder_table:=paid_table(YaI capped_prices) [(core_name,body_allowance witness_rate+100)]chain_names.
Definition from_base:N:=54470446031453.
Definition decode_base:N:=54470446031347.
Definition funded_prices:=[(strlit "mpt_from_witness",from_base);(strlit "decode_witness_to_mpt",decode_base); (strlit "_decode_witness_node",48300000000158);(strlit "_decode_witness_node_mpt",48300000000125); (core_name,48300000000104)].
Lemma core_lookup:FLOOKUP Yi core_name=Some([(strlit "db",One);(strlit "p",One);(strlit "n",One)],(funded_body,One)).
Proof. vm_compute;reflexivity. Qed.
Lemma funded_reflection:decoder_table=Some funded_prices.
Proof. vm_compute;reflexivity. Qed.
Theorem funded_environment:covered_starts(fun _ _ s0 k=>forall root st,reached QG.entry_call(set_clock k s0)root st ->Y9Q root st ->YcM witness_rate root st(Ybh funded_prices)).
Proof.
refine(Ya8 _ _ _(body_paid witness_rate(N.le_refl _))).
intros input ctxt s0 k B root st R S.
refine(Y53 witness_rate _ _ _ chain_names _ _ _ _ funded_reflection).
- intros f ps p sh m L Q;apply Ydr;exact(capped_prices_sound _ f ps p sh m L Q).
- apply Ywp.
+intros f ps p sh m L Q;discriminate Q.
+intros ps p sh L;rewrite core_lookup in L;injection L as _<- _;exact(B root st R S).
Qed.
End Qdfd.
Module Qdfe.
Import Base.
Import words.
Import finite_map.
Import string.
Import extra.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QbX QJ QaM Qab QZH QN QT Qa0x QtU.
Open Scope N_scope.
Local Opaque evaluate Yi.
Local Definition witness_root_body:=Yh guestFn_decode_witness_to_mpt.
Local Definition decode_root_body:=Yh guestFn__decode_witness_node.
Import QaWi Qoj Qav Qbs QdYM QbN.
Definition quiet:=Eval vm_compute in YjQ(Seq(Call None(strlit "memeq") []) (Seq(Call None(strlit "nodedb_lookup") []) (Seq(Call None(strlit "mpt_fail") [])YcnD))).
Lemma quiet_closed:forallb(YaD scan_mark(in_list quiet))(functions guestAst)=true.
Proof. vm_compute;reflexivity. Qed.
Lemma no_decoder {F} p(s t:state 64 F):code s=Yi ->excludes_site scan_mark(in_list quiet)p=true ->reached p s funded_body t ->False.
Proof. intros C X R;pose proof(YaR _ _ quiet_closed _ _ _ _ C X R)as Bad;discriminate Bad. Qed.
Lemma before_decoder {F} key sh f args rest(s t:state 64 F):code s=Yi ->in_list quiet f=true ->reached(DecCall key sh f args rest)s funded_body t ->exists vs b ls rt v z,extra.OPT_MMAP(eval s)args=Some vs/\lookup_code(code s)f vs=Some(b,(ls,rt)) /\ evaluate(b,set_locals ls(dec_clock s))=(Some(panSem.Return v),z) /\ reached rest(set_var key v(set_locals(locals s)z))funded_body t.
Proof.
intros C Q R;destruct(Ya3 _ _ _ _ R)as[(Bad&_)|(q&u&E&Next)];[discriminate Bad|].
pose proof(YfE _ _ _ _ C E)as Cu.
inversion E;subst.
- exfalso;refine(no_decoder _ _ _ Cu _ Next).
match goal with H:QJ.entry_call _ _ _ _ _ _|- _=>exact(YeI _ _ quiet_closed _ _ _ _ _ _ C H Q)end.
- match goal with H:QJ.entry_call _ _ _ _ _ _|- _=>destruct H as(vs&Args&Look&Tick)end.
do 6 eexists;split;[exact Args|split;[exact Look|split;[eassumption|exact Next]]].
Qed.
Lemma after_guard {F} g body(s t:state 64 F):code s=Yi ->excludes_site scan_mark(in_list quiet)g=true ->reached(Seq g body)s funded_body t ->exists u,evaluate(g,s)=(None,u) /\reached body u funded_body t.
Proof.
intros C Q R;destruct(Ya3 _ _ _ _ R)as[(Bad&_)|(q&u&E&Next)];[discriminate Bad|].
inversion E;subst;[exfalso;exact(no_decoder _ _ _ C Q Next)|eexists;split;[eassumption|exact Next]].
Qed.
Lemma enter_decoder {F} key sh f args rest(s t:state 64 F):code s=Yi ->excludes_site scan_mark(in_list quiet)rest=true ->reached(DecCall key sh f args rest)s funded_body t ->exists vs b ls rt,extra.OPT_MMAP(eval s)args=Some vs/\lookup_code(code s)f vs=Some(b,(ls,rt)) /\ reached b(set_locals ls(dec_clock s))funded_body t.
Proof.
intros C Q R;destruct(Ya3 _ _ _ _ R)as[(Bad&_)|(q&u&E&Next)];[discriminate Bad|].
pose proof(YfE _ _ _ _ C E)as Cu.
inversion E;subst;[|exfalso;exact(no_decoder _ _ _ Cu Q Next)].
match goal with H:QJ.entry_call _ _ _ _ _ _|- _=>destruct H as(vs&Args&Look&Tick)end.
do 4 eexists;split;[exact Args|split;[exact Look|exact Next]].
Qed.
End Qdfe.
Module Qdff.
Import words alignment.
Import lemmas.
Import extra.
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
Import QG QT QN Qcg.
Open Scope N_scope. Open Scope hol_string_scope.
Local Opaque evaluate Yi guestAst panSem.evaluate evaluate_decls.
Import QJ QSs QcK Qav Qoj QdYM.
Definition YlOc:=Eval vm_compute in YjQ funded_body.
Local Abbreviation is_core:=(fun p=>Yj2 p funded_body).
Lemma YlOd:forallb(YaD is_core(in_list YlOc))(functions guestAst)=true.
Proof. vm_compute;reflexivity. Qed.
Lemma YlOe:forallb(excludes_site is_core(in_list YlOc))(YBP funded_body)=true.
Proof. vm_compute;reflexivity. Qed.
Lemma YlOf:forallb(in_list YlOc)(ep_callees funded_body)=true.
Proof. vm_compute;reflexivity. Qed.
Lemma YlOg {F}(s t:state 64 F):panSem.code s=Yi ->reached funded_body s funded_body t ->t=s.
Proof.
intros C At.
exact(proj2(YmM YlOc funded_body s funded_body t YlOd YlOe YlOf C At eq_refl)).
Qed.
Import Base.
Import words.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qad QaVs QaVt Qae QaWd QU QT QN.
Open Scope N_scope.
Local Opaque evaluate Yi.
Local Lemma witness_database_same_frame {F}(s t:state 64 F)hp db arr n lo hi:Yn s hp ->w2n hp<=w2n Yy ->w2n arr+16*n<=w2n hp ->memory t=memory s ->globals t=globals s ->memaddrs t=memaddrs s ->be t=be s ->YoM s db arr n lo hi ->YoM t db arr n lo hi.
Proof.
intros Hp Limit Fits Mem G D B Db.
apply(Yckz s t db arr n lo hi hp Db Hp).
- exists hp;split;[rewrite G;exact Hp|split;[reflexivity|exact Limit]].
- exact D.
- exact B.
- intros;rewrite Mem;reflexivity.
- exact(Ycl0 s t arr hp n lo hi Fits(proj2(Yckw s db arr n lo hi Db)) (fun a _ _=>f_equal(fun m=>m a)Mem)).
Qed.
Import Qdfd QdYM QJ QbN Qbs Qav.
Definition YlOh(f:mlstring):=bool_decide(f=strlit "scratch_release").
Lemma YlOi:forallb(YaD scan_mark YlOh)(functions guestAst)=true.
Proof. vm_compute;reflexivity. Qed.
Lemma YlOj {F} p(s t:state 64 F):code s=Yi ->excludes_site scan_mark YlOh p=true ->reached p s funded_body t ->False.
Proof. intros C X R;pose proof(YaR _ _ YlOi _ _ _ _ C X R)as Bad;discriminate Bad. Qed.
Lemma YlOk {F}(s:state 64 F)hp:code s=Yi ->Yn s hp ->w2n hp<=w2n Yy ->YlOb s hp ->Y9Q(Yh guestFn__decode_witness_node_mpt)s.
Proof.
intros C Hp Limit(db&arr&input&size&n&lo&hi&Db&Extent&DB&P&N&Base&Low&High&Cap)t Site.
do 2(destruct(Ya3 _ _ _ _ Site)as[(Bad&_)|(q&u&E&Next)];[discriminate Bad|];inversion E;subst;clear E;clear Site;rename Next into Site).
destruct(Ya3 _ _ _ _ Site)as[(Bad&_)|(q&u&E&Next)];[discriminate Bad|].
assert(Cu:panSem.code u=Yi)by(eapply QbN.YfE;[|exact E];exact C).
inversion E;subst;[|exfalso;refine(YlOj _ _ _ Cu _ Next);reflexivity].
destruct(Ya3 _ _ _ _ Next)as[(Bad&_)|(q' &u' &E' &Tail)];[discriminate Bad|].
assert(Cu':panSem.code u'=Yi)by(eapply QbN.YfE;[|exact E'];exact Cu).
inversion E';subst;[|exfalso;refine(YlOj _ _ _ Cu' _ Tail);reflexivity].
match goal with H:QJ.entry_call _ _ _ _ _ _|- _=>destruct H as(args&Args&Look&Tick)end.
cbn[extra.OPT_MMAP eval set_var set_locals locals]in Args;rewrite !FLOOKUP_UPDATE,DB,P,N in Args;injection Args as<-.
unfold lookup_code in Look;cbn[set_var set_locals code]in Look;pose proof Qdfd.core_lookup as Fn;unfold Qdfd.core_name in Fn;rewrite C,Fn in Look.
destruct(_&&_)%bool in Look;[injection Look as<- <- <-|discriminate Look].
rewrite(YlOg _ _ Cu' Tail).
intros h Hh Hlim.
change(Yn s h)in Hh;unfold Yn in Hh,Hp;rewrite Hp in Hh;injection Hh as<-.
exists db,arr,input,size,n,lo,hi;split.
- eapply(witness_database_same_frame s _ hp _ _ _ _ _ Hp Limit Extent);try reflexivity;exact Db.
- split;[exact Extent|].
unfold Ya;cbn[set_locals locals].
do 3(split;[try rewrite !FLOOKUP_UPDATE;reflexivity|]).
auto.
Qed.
End Qdff.
Module Qdfg.
Import words alignment.
Import lemmas.
Import extra.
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
Import QG QT QN Qcg.
Open Scope N_scope. Open Scope hol_string_scope.
Local Opaque evaluate Yi guestAst panSem.evaluate evaluate_decls.
Import Base.
Import words.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qad QaVs QaVt Qae QaWd QU QT QN QaA.
Open Scope N_scope.
Local Opaque evaluate Yi.
Local Lemma witness_database_same_frame {F}(s t:state 64 F)hp db arr n lo hi:Yn s hp ->w2n hp<=w2n Yy ->w2n arr+16*n<=w2n hp ->memory t=memory s ->globals t=globals s ->memaddrs t=memaddrs s ->be t=be s ->YoM s db arr n lo hi ->YoM t db arr n lo hi.
Proof.
intros Hp Limit Fits Mem G D B Db.
apply(Yckz s t db arr n lo hi hp Db Hp).
- exists hp;split;[rewrite G;exact Hp|split;[reflexivity|exact Limit]].
- exact D.
- exact B.
- intros;rewrite Mem;reflexivity.
- exact(Ycl0 s t arr hp n lo hi Fits(proj2(Yckw s db arr n lo hi Db)) (fun a _ _=>f_equal(fun m=>m a)Mem)).
Qed.
Import Qdfd QJ QbN Qbs Qdff.
Lemma YlOl {F}(s:state 64 F)hp sp:code s=Yi ->Yn s hp ->w2n hp<=w2n Yy ->FLOOKUP(globals s)(strlit "scratch_ptr")=Some(ValWord sp) ->YlOb s hp ->Y9Q(Yh guestFn__decode_witness_node)s.
Proof.
intros C Hp Limit Sp(db&arr&input&size&n&lo&hi&Db&Extent&DB&P&N&Base&Low&High&Cap)t Site.
destruct(Ya3 _ _ _ _ Site)as[(Bad&_)|(q0&u0&E0&Next0)];[discriminate Bad|].
inversion E0;subst;clear E0 Site.
- match goal with H:QJ.entry_call _ _ _ _ _ _|- _=>destruct H as(vs& [= <-] &Look&Tick)end.
assert(Fn:FLOOKUP Yi(strlit "scratch_mark")=Some([], (Yh guestFn_scratch_mark,One)))by(vm_compute;reflexivity).
unfold lookup_code in Look;rewrite C,Fn in Look;destruct(_&&_)%bool in Look;[injection Look as<- <- <-|discriminate Look].
exfalso;refine(YlOj _ _ _ _ _ Next0);[exact C|reflexivity].
- match goal with H:QJ.entry_call _ _ _ _ _ _|- _=>destruct H as(vs& [= <-] &Look&Tick)end.
rewrite C in Look.
match goal with Run:evaluate _=_|- _=>destruct(mark_result _ _ _ s _ sp _ Look Sp Run)as[-> ->]end.
clear Look Tick;rename Next0 into Site.
do 2(destruct(Ya3 _ _ _ _ Site)as[(Bad&_)|(q&u&E&Next)];[discriminate Bad|];inversion E;subst;clear E;clear Site;rename Next into Site).
destruct(Ya3 _ _ _ _ Site)as[(Bad&_)|(q&u&E&Next)];[discriminate Bad|].
assert(Cu:panSem.code u=Yi)by(eapply QbN.YfE;[|exact E];exact C).
inversion E;subst;[|exfalso;refine(YlOj _ _ _ Cu _ Next);reflexivity].
destruct(Ya3 _ _ _ _ Next)as[(Bad&_)|(q' &u' &E' &Tail)];[discriminate Bad|].
assert(Cu':panSem.code u'=Yi)by(eapply QbN.YfE;[|exact E'];exact Cu).
inversion E';subst;[|exfalso;refine(YlOj _ _ _ Cu' _ Tail);reflexivity].
match goal with H:QJ.entry_call _ _ _ _ _ _|- _=>destruct H as(args&Args&Look&Tick)end.
cbn[extra.OPT_MMAP eval set_var set_locals empty_locals locals]in Args;rewrite !FLOOKUP_UPDATE,DB,P,N in Args;injection Args as<-.
assert(Fn:FLOOKUP Yi(strlit "_decode_witness_node_mpt")=Some([(strlit "db",One);(strlit "p",One);(strlit "n",One);(strlit "mark",One)], (Yh guestFn__decode_witness_node_mpt,One)))by(vm_compute;reflexivity).
unfold lookup_code in Look;rewrite Cu,Fn in Look.
destruct(_&&_)%bool in Look;[injection Look as<- <- <-|discriminate Look].
refine(YlOk _ hp Cu' Hp Limit _ t Tail).
exists db,arr,input,size,n,lo,hi;split.
+eapply(witness_database_same_frame s _ hp _ _ _ _ _ Hp Limit Extent);try reflexivity;exact Db.
+split;[exact Extent|].
unfold Ya;cbn[set_locals locals].
do 3(split;[try rewrite !FLOOKUP_UPDATE;reflexivity|]).
auto.
Qed.
End Qdfg.
Module Qdfh.
Import Base.
Import words.
Import finite_map.
Import string.
Import extra.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QaVb QaVY QbX QJ QaM Qab QsX Qsg QZH QU QN QT Qa0x QtU Qar QQ.
Open Scope N_scope.
Local Opaque evaluate Yi.
Local Definition witness_root_body:=Yh guestFn_decode_witness_to_mpt.
Local Definition decode_root_body:=Yh guestFn__decode_witness_node.
Local Example decode_root_lookup_names:FLOOKUP Yi(strlit "memeq")=Some([(strlit "a",One);(strlit "b",One);(strlit "n",One)], (Yh guestFn_memeq,One)) /\ FLOOKUP Yi(strlit "nodedb_lookup")=Some([(strlit "db",One);(strlit "hash",One)], (Yh guestFn_nodedb_lookup,Comb[One;One;One])) /\ FLOOKUP Yi(strlit "_decode_witness_node")=Some([(strlit "db",One);(strlit "p",One);(strlit "n",One)],(decode_root_body,One)).
Proof. vm_compute;repeat split;reflexivity. Qed.
Import Parameters.
Import QaVs QaWm Qdfd Qdfe Qdfg.
Lemma YlOm {F} g(s u:state 64 F):evaluate(If g(panLang.Return(Const(n2w 0)))panLang.Skip,s)=(None,u) ->u=s.
Proof.
rewrite evaluate_eqn;cbn[evaluate_body];destruct(eval s g)as[[[test]| |]|];try discriminate.
destruct(negb _).
- rewrite evaluate_eqn;cbn[evaluate_body eval];destruct(_<=?_);discriminate.
- rewrite evaluate_eqn;cbn[evaluate_body];intros[= ->];reflexivity.
Qed.
Theorem YlOn {F}(s:state 64 F) (hp fp sp db hash arr:word 64)count lo hi:mapped s ->YaH s hp fp sp ->YbD hp fp sp ->YoM s db arr count lo hi ->w2n arr+16*count<=w2n hp ->hi<=w2n hp ->Parameters.sourceBase<=lo ->Ya s(strlit "db")db ->Ya s(strlit "root_hash")hash ->Y9Q witness_root_body s.
Proof.
intros M A O Own Extent Cap Base DB H t Site.
pose proof(proj1 M)as C.
pose proof(Yckw s db arr count lo hi Own)as Owned.
destruct(decode_root_lookup_names)as(EqualDecl&LookupDecl&DecodeDecl).
unfold witness_root_body in Site.
destruct((fun H=>before_decoder _ _ _ _ _ _ _ C H Site)ltac:(vm_compute;reflexivity))as(args&body&ls&shape&eq&compared&_&Found&Compare&Rest).
unfold lookup_code in Found;rewrite C,EqualDecl in Found.
destruct(_&&_)%bool in Found;[injection Found as<- <- <-|discriminate Found].
lazymatch type of Compare with evaluate(_,?st)=_=>pose proof(YVr st compared _ C Compare)as Frame end.
lazymatch type of Rest with reached _ ?st _ _=>set(comp:=st)in*end.
assert(Ccomp:code comp=Yi)by exact(eq_trans(evaluate_code_invariant _ _ _ _ Compare)C).
destruct((fun H=>after_guard _ _ _ _ Ccomp H Rest)ltac:(vm_compute;reflexivity))as(u&Gu&Query).
pose proof(YlOm _ _ _ Gu)as ->.
assert(DbComp:Ya comp(strlit "db")db)by(unfold comp,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact DB).
assert(Hcomp:Ya comp(strlit "root_hash")hash)by(unfold comp,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact H).
destruct((fun H=>before_decoder _ _ _ _ _ _ _ Ccomp H Query)ltac:(vm_compute;reflexivity))as(vs&qb&qls&qsh&result&found&Args&Look&Read&Tail).
cbn[extra.OPT_MMAP eval]in Args;rewrite DbComp,Hcomp in Args;injection Args as<-.
rewrite Ccomp in Look;pose proof Look as LookupFrame.
unfold lookup_code in Look;rewrite LookupDecl in Look.
destruct(_&&_)%bool in Look;[injection Look as<- <- <-|discriminate Look].
lazymatch type of Read with evaluate(_,?st)=_=>set(entry:=st)in*end.
lazymatch type of Tail with reached _ ?st _ _=>set(near_decode:=st)in*end.
assert(Cnear:code near_decode=Yi)by exact(eq_trans(evaluate_code_invariant _ _ _ _ Read)Ccomp).
destruct((fun H=>after_guard _ _ _ _ Cnear H Tail)ltac:(vm_compute;reflexivity))as(guarded&Guard&Decode).
pose proof(YIy _ _ _ _ Cnear Guard)as Same;subst guarded.
destruct(Ycjr entry found result Read)as[Miss|(vp&vn&Hit)].
{ subst result.
lazymatch type of Guard with context[evaluate(If ?g _ _,_)] =>assert(Yes:eval near_decode g=Some(ValWord(n2w 1)))by(unfold near_decode;cbn[eval set_var set_locals locals Y0Z];rewrite FLOOKUP_UPDATE;reflexivity)end.
rewrite evaluate_eqn in Guard;cbn[evaluate_body]in Guard;rewrite Yes in Guard.
exfalso;exact(Y5S _ _ _ _ Cnear Guard I). }
subst result.
destruct((fun H=>enter_decoder _ _ _ _ _ _ _ Cnear H Decode)ltac:(vm_compute;reflexivity))as(vs&dbd&dls&dsh&DArgs&DLook&DRun).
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
destruct(YfI vp(proj1 Shapes))as(p& ->).
destruct(YfI vn(proj2 Shapes))as(n& ->).
assert(Rows:Ycjm entry db arr count lo hi).
{ change(Ycjm(Yj entry)db arr count lo hi).
change(Yj compared=Yj s)in Frame.
change(Ycjm(Yj compared)db arr count lo hi).
rewrite Frame;exact Owned. }
destruct(Ycjo entry found db hash arr count lo hi p n Ccomp eq_refl eq_refl Rows Read)as(_&_&_&Bounds).
lazymatch type of DRun with reached _ ?st _ _=>set(en:=st)in*end.
assert(Orig:Yj entry=Yj s)by(change(Yj compared=Yj s);exact Frame).
assert(EntryFrame:forall hp0 fp0 sp0,mapped s ->YaH s hp0 fp0 sp0 ->YbD hp0 fp0 sp0 ->QtU.framed s en hp0 fp0 sp0).
{ intros hp0 fp0 sp0 Map Arena Order.
pose proof(f_equal(@memory _ _)Orig)as Mem;change(memory entry=memory s)in Mem.
pose proof(f_equal(@globals _ _)Orig)as G;change(globals entry=globals s)in G.
pose proof(f_equal(@memaddrs _ _)Orig)as Dom;change(memaddrs entry=memaddrs s)in Dom.
pose proof(f_equal(@be _ _)Orig)as Endian;change(be entry=be s)in Endian.
assert(E:QtU.framed s entry hp0 fp0 sp0).
{ split;[exact(conj Ccomp(eq_trans Dom(proj2 Map)))|split;[exact Order|]].
split;[unfold YaH;rewrite G;exact Arena|].
split;[exact(conj Dom(conj Endian(fun a _=>f_equal(fun m=>m a)Mem)))|intros a _;exact(f_equal(fun m=>m a)Mem)]. }
exact(YaFf _ _ _ _ LookupFrame s entry found hp0 fp0 sp0 _ E Read). }
pose proof(EntryFrame hp fp sp M A O)as Fr.
pose proof(YcnL s en hp fp sp db arr count lo hi(proj1 A)(proj1(proj2 O))Extent Own Fr)as Dbc.
destruct Fr as(Map&Ord&Ptr&_).
refine(YlOl en hp sp(proj1 Map)(proj1 Ptr)(proj1(proj2 Ord))(proj2(proj2 Ptr))_ t DRun).
exists db,arr,p,n,count,lo,hi;split;[exact Dbc|split;[exact Extent|]].
unfold en,Ya;cbn[set_locals locals].
do 3(split;[try rewrite !FLOOKUP_UPDATE;reflexivity|]).
tauto.
Qed.
End Qdfh.
Module Qdfi.
Import QC5.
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
Import QbV0 QT QEW Qx5 Qeu FirstDirectRows QwW Qap QJy QQ Qba Qhl Qab QaJ QN Qat Qaz Qbz QIJ QaT.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import asm.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qk2 Qlc Qav.
Import Parameters.
Import alignment.
Import lemmas.
Import list.
Import alist.
Import panSem.
Import SourceSemantics Parameters.
Import SourceSemantics.
Import Base.
Import QT QN QaQ Qap.
Import QeG QaH FrameIterationWork QJ Qab QaD.
Import Qby QQ ProtectedGlobal.
Import Qaq Qba Qac.
Import Qvw PlacedSites.
Import Qa7 RunInvCont.
Import SiteEm Qjy.
Import Qq3 QiZ.
Import Qs9 HandlerFam3 CoreSites2 QpM CoreSites3.
Import Qbe SiteTracker.
Import QvR QkO Qe0 QsI QxC Qqf Qdc QLM QhA Qef QgV Qow QiB QaJ QJZ QLT QLE QbX QtK QEM Qx4 QEg QIQ.
Import QBf Qke LowCells QKU.
Import QLq QMj QfS Qas Qaz QLA Qbz QFD QdO QEC Qau Qbm QaT Qat QMa QaM QaX QhI QbY Qa9 QMb Qr5 QLL QgJ.
Import panProps.
Import finite_map alist.
Import extra.
Import words alignment.
Import QL8 QMN QNy QN3 QN4 QNH QOg QOq QjJ Qg2 QMA QgM Qwt QCF Quj QAR Qa3 QCl QCy QDk QCu QOb Qkm QOo Qkz Qa2 QOF QNV QOp QOL.
Import Parameters SourceSemantics.
Import option.
Import QxR QeQ QiF Qnj Qha Qkb QiP.
Import Qqb LinRel LinDom.
Import QFt QBR.
Import ZArith.
Import Qf9 QJ0 QFE QKJ QLB.
Import QEr RmdEffect ShaEffect.
Import QPe QJ7 QOR QDq QJf.
Import Qk2 SiteTracker Qke.
Import Qef Qav.
Import Classical.
Import QnC.
Import QN QQ SiteTracker QJ Qaq QaJ QiN Qbe Qeu QbX QjJ Qkm Qe0 QC5 Qqb.
Import alignment.
Import QaQ QD2 Qwr Qqf Qbe Qbm QEW.
Import Qmz QaD Qap QpM Qav QME QCJ QN FirstDirectRows Qhl QaT Qas Qba Qbz.
Import Qaz5 Qfo QeC Qhf QM3.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import Parameters.
Import Qaz QT QN QQ Qap QaJ.
Import SourceSemantics.
Import Qba Qac QJ QbF QbYl.
Import BBCopy.
Import Qab Qq1 QoF QqG Qoz.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics.
Import QaD Qas FrameIterationWork Qa3 QaP QQ QaH QJ QnZ Qlj Qne QhK QgQ Qh4 Qn6 QqK QpB QcG QN Qa2 Qaz.
Import QpX Qn4 QcJ QfI Qn8 QgZ Qbp Qac QT QaJ Qq6 QhO.
Import ffi.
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
Import Qap.
Import SiteTracker.
Import Qf9 Qbu QdH Qcs QaX QhD Qjc QcG Qke QcJ Qug Qh4 Qrs QhO Qqc Qp7 Qp5 Qp6 Qaz.
Import Qas.
Import FrameIterationWork.
Import Qa3 QmW QdJ Qkh QfW Qfp Ql5 QfY Qa2 QoP Qbp QaP Qjv QgZ.
Import QT Qil QiK QnN QmD Qn2 QbF QaH Qac QmV QjF Qna QJ Qab Qng QQ QN.
Import BBPc BBJump BBSwap BBCopy Qee Qj5.
Import Qsu Qrn Qrt Qrk Qqg.
Import panSem.
Import QtX QsG QeW Qmz Qav.
Import QQ QgJ.
Import FrameIterationWork.
Import Qu0 QuX.
Import IRBackCapBuilderShift QiA Qcg Qhf.
Import Qsz QnC.
Import QaT FirstDirectRows QdJ Qaq Qoj QSs QcK QAM QuF QhE.
Import QT QaM Q6S QJ Qab Qalc QN Qaz5 QdcO QTD.
Open Scope N_scope.
Open Scope hol_string_scope.
Import ListNotations.
Local Opaque evaluate Yi guestAst.
  Local Abbreviation setb:=(Yh guestFn_htab_set).
Local Abbreviation wskb:=(Yh guestFn_warm_storage_key).
Local Abbreviation recb:=(Yh guestFn_record_pre_state_read).
Example storage_scopes:excludes_site set_mark(fun f=>YlJo f||YlJn f)wskb=true/\excludes_site set_mark(fun f=>YlJo f||YlJn f)recb=true.
Proof. vm_compute;split;reflexivity. Qed.
  Theorem YlOo {F}(e u:state 64 F)ev bs pl rows n bo arr tx log builder msg fence first:mapped e ->FLOOKUP(globals e)(strlit "ev")=Some(ValWord ev) ->FLOOKUP(globals e)sk_key=Some(ValWord(YE bs)) ->Yaj bs tx ->YH ev -> (exists a b,Ydk e bs pl rows n bo arr tx log builder msg fence first ev a b) ->reached wskb e setb u ->set_ok u.
Proof.
intros M Ev Sk Order Fr(a&b&Rx& (fl&Car) &Links)At.
pose proof(proj1 M)as C.
destruct(YlJp wskb e u C(proj1 storage_scopes)At)as(c&x&args&p&ls&rt&L&Here&En& ->).
cbn[Yh guestFn_warm_storage_key body]in L.
apply Yfy in L;destruct L as[[E0 _]|(b1&ls1&rt1&v1&z1&En1&Run1&_&_&L)].
{ rewrite E0 in Here;cbn[YJ]in Here;destruct Here as[Q _];vm_compute in Q;discriminate Q. }
pose proof(QgJ.lookup_body e _ _ _ _ _ _ _ _ C En1 YCn)as ->.
set(c1:=set_locals ls1(dec_clock e))in*.
assert(Sk1:FLOOKUP(globals c1)sk_key=Some(ValWord(YE bs)))by exact Sk.
assert(Fit:w2n(YE bs)+52<=dimword 64)by(destruct Order;pose proof(w2n_lt tx);lia).
pose proof(YGf c1 z1 _ v1 C Sk1 Fit Run1)as ->.
destruct(YjU c1 z1 _ _ C Sk1 Fit Run1)as(G1&U1).
destruct(evaluate_invariants _ _ _ _ Run1)as(D1&_&B1&_).
assert(C1:code z1=Yi)by exact(eq_trans(evaluate_code_invariant _ _ _ _ Run1)C).
pose proof(YgW e c1 _ _ _ _ _ _ _ _ _ _ _ _ Rx eq_refl eq_refl eq_refl eq_refl)as Rc1.
pose proof(YIL c1 z1 bs pl rows n bo arr tx log builder msg fence first _ C Sk1 Order Rc1 Run1)as Rz1.
destruct(YdBt c1 z1 bs pl rows n bo arr tx log builder msg fence first ev fl a b Rc1(Yi5 e c1 fl ev a b eq_refl Car)Links Fr Order D1 B1 U1)as(_&Lz1).
match type of L with lreach _ ?w _ _=>set(x1:=w)in*end.
assert(M1:mapped x1)by(split;[exact C1|change(memaddrs z1=ordinaryDomain);rewrite D1;exact(proj2 M)]).
assert(Ev1:FLOOKUP(globals x1)(strlit "ev")=Some(ValWord ev))by(change(FLOOKUP(globals z1)(strlit "ev")=Some(ValWord ev));rewrite G1;exact Ev).
destruct(YeWE _ x1 x _ _ c _ args L Here ltac:(vm_compute;reflexivity))as(-> &_&Ea).
rewrite<-Ea in En.
exact(YlJl x1 176(Build_record_table 160 52 56 4)ev _ p ls rt bs pl rows n bo arr tx log builder msg fence first M1(YgW z1 x1 _ _ _ _ _ _ _ _ _ _ _ _ Rz1 eq_refl eq_refl eq_refl eq_refl)Ev1 Lz1(or_intror eq_refl)En).
Qed.
  Theorem YlOp {F}(e u:state 64 F)bs pl rows n bo arr tx log builder msg fence first:mapped e ->Yak e bs pl rows n bo arr tx log builder msg fence first ->reached recb e setb u ->set_ok u.
Proof.
intros M Rx At;pose proof(proj1 M)as C.
destruct(YlJp recb e u C(proj2 storage_scopes)At)as(c&x&args&p&ls&rt&L&Here&En& ->).
cbn[Yh guestFn_record_pre_state_read body]in L.
destruct(YeWE _ e x _ _ c _ args L Here ltac:(vm_compute;reflexivity))as(-> &_&Ea).
rewrite<-Ea in En.
pose proof Rx as(hp&old&fresh&warm&_&_&_&_&_&_&_&_&Bs&_).
destruct(YeWC e(strlit "htab_set") (strlit "bs")bs 72 _ p ls rt C(or_introl eq_refl)Bs En)as(tab&T&Slot).
set(en:=set_locals ls(dec_clock e)).
assert(Rn:Yak en bs pl rows n bo arr tx log builder msg fence first)by exact(YgW e en _ _ _ _ _ _ _ _ _ _ _ _ Rx eq_refl eq_refl eq_refl eq_refl).
assert(Own:YS bs pl rows n bo arr tx log builder fence first bs 80)by(left;left;left;split;reflexivity).
assert(In0:YD bs 80 bs)by(split;[apply N.le_refl|lia]).
destruct(YeVW en bs pl rows n bo arr tx log builder msg fence first block_fields YaL tab bs 80 bs Rn(List.in_or_app block_rows[YaL]_(or_intror(or_introl eq_refl)))Slot Own In0 M T)as(hp' &r&Rd&_).
exists hp',r;exact Rd.
Qed.
Local Abbreviation origb:=(Yh guestFn_get_storage_original).
Definition YlOq(p:prog 64):bool:=Yj2 p recb.
Definition YlOr:list funname:=Eval vm_compute in Nat.iter 24 more_users[strlit "record_pre_state_read"].
Definition YlOs f:=negb(in_list YlOr f).
Definition YlOt(f:funname):bool:=bool_decide(f=strlit "record_pre_state_read").
Example rec_closed:forallb(YaD YlOq YlOs)(functions guestAst)=true.
Proof. vm_compute;reflexivity. Qed.
Example rec_scopes:YlOq recb=true/\YJ1 recb=true/\excludes_site YlOq(fun f=>YlOt f||YlOs f)origb=true.
Proof. vm_compute;repeat split;reflexivity. Qed.
Lemma YWh {F} g r(s m:state 64 F):evaluate(panLang.If g(panLang.Return r)panLang.Skip,s)=(None,m) ->m=s.
Proof.
intro H;destruct(if_none s m g _ _ H)as[R|R].
- rewrite evaluate_eqn in R;cbn[evaluate_body]in R;destruct(eval s r)as[v|]in R;[|discriminate R];destruct(_<=? _)in R;discriminate R.
- rewrite evaluate_eqn in R;cbn[evaluate_body]in R;injection R as<-;reflexivity.
Qed.
  Theorem YlOu {F}(e x:state 64 F)c args:code e=Yi ->lreach origb e c x ->YJ c(strlit "record_pre_state_read")args ->Yj x=Yj e.
Proof.
intros C L Here.
cbn[Yh guestFn_get_storage_original body]in L.
apply Yfy in L;destruct L as[[E0 _]|(b1&ls1&rt1&v1&z1&En1&Run1&_&_&L)].
{ rewrite E0 in Here;cbn[YJ]in Here;destruct Here as[Q _];vm_compute in Q;discriminate Q. }
destruct En1 as(vs1&_&Lk1&_);rewrite C in Lk1.
pose proof(ProofBatch0064.Qalc.YdhD(strlit "htab_has")eq_refl vs1 b1 ls1 rt1 Lk1(set_locals ls1(dec_clock e))z1(Some(panSem.Return v1))C Run1)as First.
match type of L with lreach _ ?w _ _=>set(x1:=w)in*end.
assert(F1:Yj x1=Yj e)by exact First.
assert(C1:code x1=Yi)by(change(code z1=Yi);rewrite(evaluate_code_invariant _ _ _ _ Run1);exact C).
apply YdW in L;destruct L as[[E0 _]|[L|(m1&S1&L)]].
{ rewrite E0 in Here;destruct Here. }
{ exfalso;refine(Yjh _ _ _ _ _ _ _ L Here);vm_compute;reflexivity. }
pose proof(YWh _ _ _ _ S1)as ->.
apply Yfy in L;destruct L as[[E0 _]|(b2&ls2&rt2&v2&z2&En2&Run2&_&_&L)].
{ rewrite E0 in Here;cbn[YJ]in Here;destruct Here as[Q _];vm_compute in Q;discriminate Q. }
assert(D:FLOOKUP Yi(strlit "stor_lookup")=Some([(strlit "outer",One);(strlit "addr",One);(strlit "key",One)],(Yh guestFn_stor_lookup,Comb[One;One])))by(vm_compute;reflexivity).
pose proof(QgJ.lookup_body x1 _ _ _ _ _ _ _ _ C1 En2 D)as ->.
match type of L with lreach _ ?w _ _=>set(x2:=w)in*end.
assert(F2:Yj x2=Yj e)by exact(eq_trans(Ydzr(set_locals ls2(dec_clock x1))z2 v2 C1 Run2)F1).
apply YdW in L;destruct L as[[E0 _]|[L|(m2&S2&L)]].
{ rewrite E0 in Here;destruct Here. }
{ exfalso;refine(Yjh _ _ _ _ _ _ _ L Here);vm_compute;reflexivity. }
pose proof(YWh _ _ _ _ S2)as ->.
destruct(YeWE _ x2 x _ _ c _ args L Here ltac:(vm_compute;reflexivity))as(-> &_&_).
exact F2.
Qed.
  Theorem YlOv {F}(e m u:state 64 F)bs pl rows n bo arr tx log builder msg fence first:mapped e ->Yak e bs pl rows n bo arr tx log builder msg fence first ->reached origb e recb m ->reached recb m setb u ->set_ok u.
Proof.
intros M Rx At Un;pose proof(proj1 M)as C.
destruct rec_scopes as(Rm&Own&Sc).
destruct(Yh9 YlOq YlOt YlOs rec_closed origb e _ m C Sc At Rm)as(f&c&x&args&b&ls&rt&N&L&Here&En&In).
unfold YlOt in N;apply bool_decide_spec in N;subst f.
pose proof(YlOu e x c args C L Here)as Eq.
pose proof(path_mapped _ _ _ _ M(Y8 _ _ _ _ L))as Mx.
assert(D:FLOOKUP Yi(strlit "record_pre_state_read")=Some([(strlit "addr",One)],(recb,One)))by(vm_compute;reflexivity).
pose proof(QgJ.lookup_body x _ _ _ _ _ _ _ _(proj1 Mx)En D)as ->.
pose proof(Yor recb(set_locals ls(dec_clock x))m Own Rm(proj1 Mx)In)as ->.
refine(YlOp(set_locals ls(dec_clock x))u bs pl rows n bo arr tx log builder msg fence first Mx _ Un).
exact(YgW e(set_locals ls(dec_clock x))_ _ _ _ _ _ _ _ _ _ _ _ Rx(f_equal(@memory 64 _)Eq)(f_equal(@globals 64 _)Eq) (f_equal(@memaddrs 64 _)Eq)(f_equal(@be 64 _)Eq)).
Qed.
End Qdfi.
Module QWE.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import QbdR QSf Qas QT Qav Qap QQ QJ QN QbdT Qac QY Qab Qaj QcLW QCO QbdS Qah Qba QG QbF.
Import SourceSemantics Parameters.
Import extra.
Import QaJ QJg QcLY QKi QcLZ QbSV QcLa QaF QbF.
Import QcM8 Qpf QIF QbSU ReachKey Q1c.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import SourceSemantics Parameters.
Import extra.
Import alignment.
Import lemmas.
Import Ast.
Import Parameters.
Import SourceSemantics.
Import QfZ QaG QYI Qll QZX QZP Q0V.
Import QIF Q0B Q0A QZO QUq QYe QXG QZw QWj Q0b Q1l QO0 Qhl Qaj QaT Q0Q QR6 QEF Qra QSr QL7 Qsv Qa7 QkF QiM Qat QHf QT QdM QaF QbJ QbD Qah Qpf QbF Qbu Qac Qec Qab QX7 QlZ Q09 Qfb QY QaJ Qaz Qas QWb Qap QQ QJ QyE QoQ QN QG QC0 QQ0 Qc5 Q1i QXf QTK QPE Q1o Q1n Q1m QyF.
Import QLQ QuF QaM SiteTracker QJg QOk Qsz QYH QXF QSU Qdl QlS QKi.
Import Qav Q0n QcMS QKE.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import SourceSemantics Parameters.
Import extra.
Import alignment.
Import lemmas.
Import Ast.
Import Parameters.
Import SourceSemantics.
Import QfZ QaG QYI Qll QZX QZP Q0V.
Import QIF Q0B Q0A QZO Qav QUq QYe QXG QZw QWj Q0b Q1l QO0 Qhl Qaj QaT Q0Q QR6 QEF Qra QSr QL7 Qsv Qa7 QkF QiM Qat QHf QT QdM QaF QbJ QbD Qah Qpf QbF Qbu Qac Qec Qab QX7 QlZ Q09 Qfb QY QaJ Qaz Qas QWb Qap QQ QJ QyE QoQ QN QG QC0 QQ0 Qc5 Q1i QXf QTK QPE Q1o Q1n Q1m QyF.
Import QLQ QuF QaM SiteTracker QJg QOk Qsz QYH QXF QSU Qdl QlS QKi.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics.
Import HostMemory.
Import SourceSemantics.
Import ffi.
Import Base.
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
Import Classical_Prop FunctionalExtensionality PropExtensionality.
Import list rich_list.
Import FunctionalExtensionality PropExtensionality.
Import List.
Import SourceSemantics Parameters.
Import QpG Qno Qdl QhH QdM Qap QbJ QbD Qbu Qhb QhV QoY Qd3 Qqv Qll QrK QrJ QrB QrO Qk4 Qfb QkK.
Import QuQ QrQ.
Import QfL Qec Qc5 QdE QhE Qf1 QkQ Qv9 QrG Qoo Qlp QfJ Qol.
Import BBCopy.
Import QY Qab Qq1 QoF QqG Qoz.
Import Qas QaF FrameIterationWork Qa3 QaG QaP QQ QaH QJ Qaj Qqt QnZ Qlj Qne QhK QgQ Qh4 Qn6 QqK QpB Qi4 QcG QN QG Qa2 Qaz Qcp.
Import QpX Qo7 QcJ QfI QqC Qn8 Qah QgZ Qbp Qac QT QaJ QnK Qoi QoJ Qq6 QiV QhO.
Import Qap.
Import SiteTracker.
Import Qf9 QdH Qcs QaX QhD Qcp Qjc QcG Qke QcJ Qh4 Qrs QhO Qqc Qp7 Qp5 Qp6 Qaz.
Import Qa3 QmW Qkh QfW Qfp Ql5 QfY Qa2 Qbp QaP Qjv QhH QgZ.
Import QT Qca Qil QiK QaG QnN QmD Qn2 QbF QaH Qac QmV QjF Qna QY Qng Qpd Qgs.
Import BBPc BBJump BBSwap BBCopy Qee Qj5.
Import Qrn Qrt Qrk Qqg QtX QsG QeW Qmz.
Import QcK QkQ Qcl Qcn Qd6 QgJ Qnn Qu0 Quv QvX QuX QuO.
Import QvT IRBackCapBuilderShift Qf1 QhE.
Import Qvc.
Import Qdl Qas QdM QaF FrameIterationWork QbJ QbD Qah QQ Qbu QhV QJ Qab Qd3 Qvk Qru QfI QfJ Qfb Qpn QN QG QkK.
Import QkF Qat Qux QdE QdJ QiM QtY QtI Qc5 QyF QAO QxZ QPL Qav QlM Quo QEm.
Import byte.
Import QE4 QDe QpI Qdx Qba Qbz QlS QAL Qwz Qby QGk QGl QDs QGL Qy3 QlZ QIC QID QIz QIK Qoj QD3 QFj QH8 Qxd QCp QoQ Qsv Qzv.
Import QCi QJu MessageFields.
Import Qa7 QFf Qyi QIU QFY QyV QHw QC1 QHr QJj Qw7 Qzi QJC QjJ QS4 QiZ QK4 QaM QgI Qra QfZ QD9 QDQ Qpf QFd QyE QEI.
Import string.
Import mlstring.
Import panLang.
Import ffi.
Import Base.
Import extra.
Import GasLimit.
Import Submission.
Import Relations.
Import panSem.
Import lemmas.
Import asm.
Import finite_map alist.
Import panProps.
Import words alignment.
Import option.
Import ZArith.
Import Classical.
Import SourceAllocation.
Import Ast HostMemory.
Import Challenge NatE Observations SubmissionModel.
Import pan_commonProps.
Import Classical_Prop.
Import list rich_list.
Import FunctionalExtensionality PropExtensionality.
Import List.
Import SourceSemantics Parameters.
Import QpG Qno Qhb QoY Qqv Qll QrK QrJ QrB QrO Qk4 QuQ QrQ QfL Qec Qc5 Qv9 Qaj Qqt QnZ Qlj Qne QhK QgQ Qn6 QqK QpB Qi4 QpX Qo7 QqC Qn8 QaJ QnK Qoi QoJ Qq6 QiV Qap.
Import SiteTracker Qf9 QdH Qcs QaX.
Import QhD Qcp Qjc QcG Qke QcJ Qh4 Qrs QhO Qqc Qp7 Qp5 Qp6 Qaz Qa3 QmW Qkh QfW Qfp Ql5 QfY Qa2 Qbp QaP Qjv QhH QgZ QT Qca Qil QiK QaG QnN QmD Qn2 QbF QaH Qac QmV QjF Qna Qng Qpd Qgs.
Import BBPc BBJump BBSwap Qee Qj5.
Import Qrn Qrt Qrk Qqg QtX QsG QeW Qmz QcK QkQ Qcl Qcn Qd6 QgJ.
Import Qnn Qu0 Quv QvX QuO QvT IRBackCapBuilderShift.
Import Qf1 QhE Qvc Qdl Qas.
Import QdM QaF FrameIterationWork QbJ QbD Qah QQ Qbu QhV.
Import QJ Qd3 Qvk Qru QfI Qfb Qpn QN QG QkK QkF Qat Qux QdE QdJ QiM QtI QuF Qkm QuX QtY.
Import QAM QxZ QRW QlM Qsz Quo Qav QMw QCC QrG Qoo Qlp QfJ Qol.
Import BBCopy.
Import QY Qab Qq1 QoF QqG Qoz.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics.
Import Qas QaF FrameIterationWork Qa3 QaG QaP QQ QaH QJ Qaj Qqt QnZ Qlj Qne QhK QgQ Qh4 Qn6 QqK QpB Qi4 QcG QN QG Qa2 Qaz Qcp.
Import QpX Qo7 QcJ QfI QqC Qn8 Qah QgZ Qbp Qac QT QaJ QnK Qoi QoJ Qq6 QiV QhO.
Import ffi.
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
Import Qap.
Import SiteTracker.
Import Qf9 Qbu QbJ QdH Qcs QaX QhD Qcp Qjc QcG Qke QcJ Qh4 Qrs QhO Qqc Qp7 Qp5 Qp6 Qaz.
Import Qas.
Import FrameIterationWork.
Import Qa3 QmW QdJ Qkh QaF QfW Qfp Ql5 QfY Qa2 Qbp QaP Qjv QhH QgZ.
Import QT Qca Qil QiK QaG QbD QnN QmD Qn2 QbF QaH Qac QmV QjF Qna QJ Qab QY Qng Qah Qpd QQ QN Qgs QG.
Import BBPc BBJump BBSwap BBCopy Qee Qj5.
Import Qrn Qrt Qrk Qqg.
Import panSem.
Import QtX QsG QeW Qmz Qav QcK QkQ Qcl Qcn Qd6.
Import FrameIterationWork Qnn.
Import Qu0 Quv QvX QuX QuO QvT QhE.
Import QtY Qf1 Qoj IRBackCapBuilderShift QPE QiA Qcg Qhf.
Import QdcM QSs QAM Qsz QSk QMw QKE QQv QCC QXN Q0n QcMU QOk QdcN.
Import QhH QBS FirstDirectRows QaF Qah Qyf QcKS QJ Qaj QY QG.
Import QD4 Qju QT QwW Qap QgJ QdJ QQ Qba Qac Qab QN SiteTracker Qaz Qbz.
Import QoX QcKD QcKF Qdfi Q7c QTD.
Open Scope N_scope.
Open Scope hol_string_scope.
Import ListNotations.
Local Opaque evaluate Yi guestAst.
  Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Local Abbreviation setb:=(Yh guestFn_htab_set).
Local Abbreviation wskb:=(Yh guestFn_warm_storage_key).
Local Abbreviation recb:=(Yh guestFn_record_pre_state_read).
Local Abbreviation origb:=(Yh guestFn_get_storage_original).
Local Abbreviation storeb:=(Yh guestFn_op_sstore).
Definition YlOw(p:prog 64):bool:=Yj2 p wskb.
Definition YlOx:list funname:=Eval vm_compute in Nat.iter 24 more_users[strlit "warm_storage_key";strlit "destroy_storage"].
Definition YlOy f:=negb(in_list YlOx f).
Definition YlOz(f:funname):bool:=bool_decide(f=strlit "warm_storage_key").
Definition orig_mark(p:prog 64):bool:=Yj2 p origb.
Definition orig_users:list funname:=Eval vm_compute in Nat.iter 24 more_users[strlit "get_storage_original"].
Definition orig_safe f:=negb(in_list orig_users f).
Definition orig_only(f:funname):bool:=bool_decide(f=strlit "get_storage_original").
Example key_closed:forallb(YaD YlOw YlOy)(functions guestAst)=true.
Proof. vm_compute;reflexivity. Qed.
Example orig_closed:forallb(YaD orig_mark orig_safe)(functions guestAst)=true.
Proof. vm_compute;reflexivity. Qed.
Example store_scopes:(YlOw wskb=true/\YJ1 wskb=true/\excludes_site YlOw(fun f=>YlOz f||YlOy f)storeb=true) /\ (orig_mark origb=true/\YJ1 origb=true/\excludes_site orig_mark(fun f=>orig_only f||orig_safe f)storeb=true).
Proof. vm_compute;repeat split;reflexivity. Qed.
Definition YlP0 {F} root(s:state 64 F):Prop:= (forall e u,reached root s wskb e ->reached wskb e setb u ->set_ok u) /\ (forall e m u,reached root s origb e ->reached origb e recb m ->reached recb m setb u ->set_ok u).
Theorem YlP1 {F}(h:state 64 F)bs pl rows n bo arr tx log builder msg fence first ev kb a b ws cache:mapped h ->Ydk h bs pl rows n bo arr tx log builder msg fence first ev a b ->FLOOKUP(globals h)(strlit "ev")=Some(ValWord ev) ->YH ev ->FLOOKUP(globals h)(strlit "evm_key_buf")=Some(ValWord kb) ->88<=w2n kb ->w2n kb+128<=w2n bs ->Yaj bs tx -> (forall q u,lreach storeb h q u ->FLOOKUP(globals u)sk_key=Some(ValWord(YE bs))) ->YbV h ws cache kb bs pl rows n bo arr tx log builder msg fence first ->YlP0 storeb h.
Proof.
intros M Links Ev Fr Kb Low Fit Order All Cache.
destruct store_scopes as((K1&K2&K3) & (O1&O2&O3)).
assert(Dk:FLOOKUP Yi(strlit "warm_storage_key")=Some([(strlit "addr",One);(strlit "key",One)],(wskb,One)))by(vm_compute;reflexivity).
assert(Do:FLOOKUP Yi(strlit "get_storage_original")=Some([(strlit "addr",One);(strlit "key",One)],(origb,Comb[One;One;One;One])))by(vm_compute;reflexivity).
split.
- intros e u At Un.
destruct(Yh9 YlOw YlOz YlOy key_closed storeb h _ e(proj1 M)K3 At K1)as(f&c&x&args&p&ls&rt&N&L&Here&En&In).
unfold YlOz in N;apply bool_decide_spec in N;subst f.
pose proof(path_mapped _ _ _ _ M(Y8 _ _ _ _ L))as Mx.
pose proof(QgJ.lookup_body x _ _ _ _ _ _ _ _(proj1 Mx)En Dk)as ->.
pose proof(Yor wskb(set_locals ls(dec_clock x))e K2 K1(proj1 Mx)In)as ->.
destruct(proj1(Yhze h bs pl rows n bo arr tx log builder msg fence first ev kb a b ws cache M Links Ev Fr Kb Low Fit Order All Cache)x c args L Here)as(Ex&_&c1&d1&Lx).
refine(YlOo(set_locals ls(dec_clock x))u ev bs pl rows n bo arr tx log builder msg fence first Mx Ex(All c x L)Order Fr _ Un).
exists c1,d1.
exact(Ynt x(set_locals ls(dec_clock x))bs pl rows n bo arr tx log builder msg fence first ev c1 d1 eq_refl eq_refl eq_refl Lx).
- intros e m u At Am Un.
destruct(Yh9 orig_mark orig_only orig_safe orig_closed storeb h _ e(proj1 M)O3 At O1)as(f&c&x&args&p&ls&rt&N&L&Here&En&In).
unfold orig_only in N;apply bool_decide_spec in N;subst f.
pose proof(path_mapped _ _ _ _ M(Y8 _ _ _ _ L))as Mx.
pose proof(QgJ.lookup_body x _ _ _ _ _ _ _ _(proj1 Mx)En Do)as ->.
pose proof(Yor origb(set_locals ls(dec_clock x))e O2 O1(proj1 Mx)In)as ->.
refine(YlOv(set_locals ls(dec_clock x))m u bs pl rows n bo arr tx log builder msg fence first Mx _ Am Un).
exact(Yhzh h bs pl rows n bo arr tx log builder msg fence first ev kb a b ws cache M Links Ev Fr Kb Low Fit Order All Cache x c args ls L Here _(proj1 Links)).
Qed.
Theorem YlP2 input ctxt s0 k(x s h:S)bs pl rows n bo arr tx log buf msg fence first floor:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in YkL start x bs pl rows n bo arr tx log buf msg fence first floor ->reached QG.entry_call start Yz s ->Yj s=Yj x ->reached Yz s storeb h ->Yj h=Yj s ->YlP0 storeb h.
Proof.
intros D start(Geo&Bank&Keys& (Full&Stack&Owned&Order) &Journal0&Store)Site Begin Hit Eq.
pose proof Bank as(ev&rec&tail&root&stack&Exec&Nest&Spill&_&_&Bf&_).
pose proof Journal0 as(Runtime0&_&Before&After& (e&rr&aa&ak&_&_&_&L0) &Core0&Links0&Names0).
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YQ _ _ _ D)).
assert(Eg:globals s=globals x)by exact(f_equal(@globals 64 _)Begin).
assert(Em:memory s=memory x)by exact(f_equal(@memory 64 _)Begin).
pose proof L0 as(Start0&Runtime1& (hq&Rows0) &Child0).
pose proof(proj1 Exec)as(Ev&Cur&_).
assert(e=ev)as ->by(pose proof(proj1 Start0)as E0;unfold YF in E0,Ev;rewrite E0 in Ev;now injection Ev).
assert(rr=rec)as ->by(pose proof(proj1(proj2 Start0))as E0;rewrite E0 in Cur;now injection Cur).
assert(Chain:YaC x ev rec tail)by exact(conj Ev(conj Cur Spill)).
destruct(proj2 Full ev rec tail Chain)as((l&X0) &_).
pose proof(YfR x s root stack ev rec tail l Nest(f_equal(@Yx _)Begin)(f_equal(@memaddrs 64 _)Begin)X0)as X.
assert(Buf:Yad s ev)by(change(Yad(Yj s)ev);rewrite Begin;exact Bf).
pose proof(Yf0 bs pl rows n bo arr tx log buf msg fence first x s _ Begin(Store ev rec tail Chain))as Old.
destruct(YaK _ _ _ Nest)as((Fr&Gap&_) &_).
pose proof(Ygt start x bs tx msg fence first Full Stack Owned)as(AllRes&Logs).
pose proof(Yib x s bs tx msg fence first _ Em Eg(f_equal(@memaddrs 64 _)Begin)(f_equal(@be 64 _)Begin)(proj2 AllRes ev rec tail Chain))as Res.
  assert(Runtime:Yak s bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first).
{ exact(YjR s bs pl rows n bo arr tx log buf msg fence first _ Old). }
assert(Core:YkS s)by exact(Ykf x s Begin Core0).
assert(Links:Yav s)by exact(Ycc x s Begin Links0).
pose proof Runtime as(hp&old&fresh&warm&Ptr&_&Lim&Fit&Thp&Fm&Size&First&Bs&Ts&_).
pose proof(Yi2 input ctxt s0 k s bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first D Site(Ygw s _ _ _ _ _ _ _ _ _ _ _ _ Runtime Core))as Layout.
assert(Ca:YaC s ev rec tail).
{ unfold YaC;rewrite Eg;exact(conj Ev(conj Cur(Yhj x s ev rec _ Em Spill))). }
assert(Reads:Yb0 s bs tx).
{ destruct Core as(b1&t1&B1&T1&_&Rd);rewrite Bs in B1;injection B1 as<-;rewrite Ts in T1;injection T1 as<-;exact Rd. }
destruct(Links bs tx Bs Ts)as(Tf&Tl&_).
assert(Indexed:Ybu s bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first)by exact(conj Runtime(conj Reads(conj Tf Tl))).
assert(Jn:FLOOKUP(globals s)(strlit "journal")=Some(ValWord log))by(rewrite Eg;exact(proj1 Names0)).
assert(Ls:Ygl s ev rec bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first aa ak).
{ exact(YgQ x s ev rec _ _ _ _ _ _ _ _ _ _ _ _ _ _ Begin L0). }
destruct(Yhm input ctxt s0 k s D Site)as(block&kb&Lo&_&B&Key&Space).
rewrite Bs in B;injection B as<-.
destruct(Yje input ctxt s0 k s bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first kb D Site(proj1 Old)Key)as(Ord&ws&item&Wb&_&Kw&_&_&Cache&_).
pose proof(path_mapped _ _ _ _ M Site)as Ms.
pose proof(path_mapped _ _ _ _ Ms Hit)as Mh.
assert(Gh:globals h=globals s)by exact(f_equal(@globals 64 _)Eq).
refine(YlP1 h bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first ev kb aa ak ws item Mh _ _ Fr _ _ _ Ord _ _).
- exact(Ynt s h _ _ _ _ _ _ _ _ _ _ _ _ _ _ _(f_equal(@Yx _)Eq) (f_equal(@memaddrs _ _)Eq)(f_equal(@be _ _)Eq)(proj2 Ls)).
- rewrite Gh;exact(proj1 Ca).
- rewrite Gh;exact Key.
- change sourceBase with 2701131776 in Lo;lia.
- lia.
- intros q u H;pose proof(reached_trans _ _ _ _ _ _ Hit(Y8 _ _ _ _ H))as Path.
destruct(Ykt input ctxt s0 k s q u D Site Path)as(bl&Bh&Sk).
rewrite(Yvm s u _(proj1 Ms)Path),Bs in Bh;injection Bh as<-;exact Sk.
- exact(YcV s h ws item kb bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first Eq Cache).
Qed.
Example store_check:(let f:=strlit "op_sstore" in round_check f 85&&forallb(YqG[f](YlQ f)(YmW f))(functions guestAst) &&Qav.excludes_site(YlQ f)(YmW f)YR&&forallb(YaD(fun p=>Yj2 p(bodyof f))(in_list(YY8(bodyof f))))(functions guestAst) &&forallb(Qav.excludes_site(fun p=>Yj2 p(bodyof f))(in_list(YY8(bodyof f))))(YBP(bodyof f)) &&forallb(in_list(YY8(bodyof f)))(ep_callees(bodyof f)) &&YlQ f(bodyof f))=true.
Proof. vm_compute;reflexivity. Qed.
Theorem YlP3:covered_starts(fun _ _ s0 r=>Yfi 3 s0 r ->forall head x s h,opcode_place(set_clock r s0)head x s h storeb 85 ->YlP0 storeb h).
Proof.
unfold opcode_place.
refine(Ya8 _ _ _(Yab _ _ covered_ground_holds YmJ)).
intros input ctxt s0 r((D&_) &Targets)E head x s h(Hd&Open&Pre&On&Late&Site&Begin&_&Hit&Eq).
destruct(Targets head x Hd Open Pre On Late)as(bs&pl&rows&n&bo&arr&tx&log&buf&msg&fence&first&floor&O&_).
exact(YlP2 input ctxt s0 r x s h bs pl rows n bo arr tx log buf msg fence first floor D O Site Begin Hit Eq).
Qed.
Theorem YlP4:covered_starts(fun _ _ s0 k=>Yfi 3 s0 k ->forall h,reached QG.entry_call(set_clock k s0)YR h ->forall z,reached YR h storeb z ->YlP0 storeb z).
Proof.
refine(Ya8 _ _ _(Yab _ _ covered_ground_holds(Yab _ _ stopped_rounds YlP3))).
intros input ctxt s0 r((D&C0&_) &Stopped&Codes)E h At z Rz.
set(start:=set_clock r s0)in*.
destruct(Yrc start h C0 At)as(head&x&Hd&Pre&On&Eh).
assert(Ch:code h=Yi)by exact(Ygh start _ _ h C0 At).
assert(Late:2<=clock x).
{ pose proof(late_start _ _ _(late_everywhere 3 s0 r E _ h At))as L;rewrite Eh in L;change(3<=clock x-1)in L;lia. }
pose proof store_check as Ck;cbv zeta beta in Ck;set(f:=strlit "op_sstore")in*;set(k:=85)in*;change storeb with(bodyof f)in*.
repeat rewrite andb_true_iff in Ck;destruct Ck as((((((Ck&Th) &Ex) &F1) &F2) &F3) &F4).
destruct(YmO[f](YlQ f)(YmW f)Th YR h _ z Ch Ex Rz F4)as(g&c&y&args&b&ls&rt&N&Ac&Here&En&In).
assert(g=f)as ->.
{ unfold named in N;cbn[existsb]in N;apply orb_true_iff in N as[N|N];[apply bool_decide_spec in N;exact N|discriminate N]. }
assert(Cy:code y=Yi)by exact(Ygh h _ _ y Ch Ac).
pose proof(entry_code y f args b ls rt Cy En)as ->.
pose proof(proj2(YmM _(bodyof f)(set_locals ls(dec_clock y))(bodyof f)z F1 F2 F3 Cy In(Ysw _ _ F4)))as ->.
destruct(opcode_from_round f k h y c args(bodyof f)ls rt Ck Ch Ac Here En)as(pc&Site&Stop&Fetch&Hit&Eq).
refine(Codes E head x _ _ _).
split;[exact Hd|split].
{ intro Done;refine(stopped_no_dispatch head h Done _ Stop);rewrite Eh,(Stopped head x Hd Done Pre On Late);reflexivity. }
split;[exact Pre|split;[exact On|split;[exact Late|split;[exact(reached_trans _ _ _ _ _ _ At Site)|split;[|split;[exact Fetch|split;[exact Hit|exact Eq]]]]]]].
rewrite Eh;reflexivity.
Qed.
End QWE.
Module Qdfj.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import QbdR QSf Qas QT QU Qap Qf8 QQ Qaq QJ QN QbdT Qac QY Qab QcLW QCO QbdS Qai Qba QG QbF.
Import SourceSemantics Parameters.
Import extra.
Import QJg QcLY QKi QcLZ QbSV QcLa QaF QbF.
Import QcM8 Qpf QIF QbSU ReachKey Q1c.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import SourceSemantics Parameters.
Import extra.
Import alignment.
Import lemmas.
Import Ast.
Import Parameters.
Import SourceSemantics.
Import QfZ QaG Qf8 QYI Qll QZX Qnu QZP Q0V.
Import QIF Q0B Q0A QZO QUq QYe QXG QZw QWj Q0b Q1l QO0 QqS Qhl QaT Q0Q QR6 QEF Qra QSr QL7 Qsv Qa7 QkF QiM Qat QHf QT QU QaF Qpf QbF Qbu Qac Qai QbR Qec Qab QX7 QlZ Q09 Qfb QY Qaz Qas QWb QZ Qap QaE QQ Qaq QJ QyE QoQ QN QG QC0 QQ0 Q1i QXf QTK QPE Q1o Q1n Q1m QyF.
Import QLQ QaM SiteTracker QJg QOk Qsz QYH QXF QSU Qdl QlS QKi.
Import Q0n QcMS QKE.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import SourceSemantics Parameters.
Import extra.
Import alignment.
Import lemmas.
Import Ast.
Import Parameters.
Import SourceSemantics.
Import QfZ QaG Qf8 QYI Qll QZX Qnu QZP Q0V.
Import QIF Q0B Q0A QZO QUq QYe QXG QZw QWj Q0b Q1l QO0 QqS Qhl QaT Q0Q QR6 QEF Qra QSr QL7 Qsv Qa7 QkF QiM Qat QHf QT QU QaF Qpf QbF Qbu Qac Qai QbR Qec Qab QX7 QlZ Q09 Qfb QY Qaz Qas QWb QZ Qap QaE QQ Qaq QJ QyE QoQ QN QG QC0 QQ0 Q1i QXf QTK QPE Q1o Q1n Q1m QyF.
Import QLQ QaM SiteTracker QJg QOk Qsz QYH QXF QSU Qdl QlS QKi.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics.
Import HostMemory.
Import SourceSemantics.
Import ffi.
Import Base.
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
Import Classical_Prop FunctionalExtensionality PropExtensionality.
Import list rich_list.
Import FunctionalExtensionality PropExtensionality.
Import List.
Import SourceSemantics Parameters.
Import QpG Qno Qdl QhH Qap Qbu QhV Qd3 Qqv Qll QrK QrJ QrB QrO QvC Qfb.
Import QuQ QrQ.
Import QfL Qec QdE QhE QkQ Qv9 QrG Qoo Qlp Qol.
Import BBCopy.
Import QY Qab Qq1 QoF QqG Qoz.
Import Qas QU QaF FrameIterationWork Qa3 QaG QaP QQ QaH Qai QJ Qqt QnZ Qlj Qne QhK QgQ Qh4 Qn6 QqK QpB Qi4 QcG QN QG Qa2 Qaz Qcp.
Import QpX Qo7 Qn4 QcJ QfI QqC Qn8 QgZ Qbp Qac QT QnK Qoi QaE QoJ Qq6 QiV QhO.
Import Qap.
Import SiteTracker.
Import Qf9 QdH Qcs QaX QhD Qcp Qjc QcG Qke QcJ Qug Qh4 Qrs QhO Qqc Qp7 Qp5 Qp6 Qaz QaE.
Import QU.
Import Qa3 Qiq QmW Qkh QfW Qfp Ql5 QfY Qa2 QoP QmB Qbp QaP Qjv QbR QhH QgZ.
Import QZ QT Qil QiK QaG QnN QmD Qn2 QbF QaH Qac QmV QjF Qna QY Qng Qpd Qgs.
Import BBPc BBJump BBSwap BBCopy Qee Qj5.
Import Qsu Qrn Qrt Qrk Qqg QtX QsG QeW Qmz.
Import QcK QkQ Qu0 Quv QvX QuX.
Import QvT IRBackCapBuilderShift QhE.
Import Qvc.
Import QgA Qe5 Qdl Qas QaF FrameIterationWork QQ Qbu QhV Qai QJ Qab Qd3 Qvk Qru QfI Qfb Qpn QN QG.
Import QkF Qat Qux QdE QiM QaU QtI QyF QAO QxZ QPL QlM Quo QEm.
Import byte.
Import QE4 QDe QAC QpI Qdx Qba Qbz QlS QAL Qwz Qby QGk QGl QDs QqS QGL Qy3 QlZ QIC QID QIz QIK Qa0 QD3 QFj QH8 Qxd QCp Qaq QoQ Qsv Qzv.
Import QCi QJu MessageFields.
Import Qa7 QFf Qyi QIU QFY QyV QHw QC1 QHr QJj Qw7 Qzi QjJ QS4 QiZ QK4 QaM QgI Qra QfZ QD9 QDQ Qpf QFd QyE QEI.
Import string.
Import mlstring.
Import panLang.
Import ffi.
Import Base.
Import extra.
Import GasLimit.
Import Submission.
Import Relations.
Import panSem.
Import lemmas.
Import asm.
Import finite_map alist.
Import panProps.
Import words alignment.
Import option.
Import ZArith.
Import Classical.
Import SourceAllocation.
Import Ast HostMemory.
Import Challenge NatE Observations SubmissionModel.
Import pan_commonProps.
Import Classical_Prop.
Import list rich_list.
Import FunctionalExtensionality PropExtensionality.
Import List.
Import SourceSemantics Parameters.
Import QpG Qno Qqv Qll QrK QrJ QrB QrO QvC QuQ QrQ QfL Qec Qv9 Qqt QnZ Qlj Qne QhK QgQ Qn6 QqK QpB Qi4 QpX Qo7 Qn4 QqC Qn8 QnK Qoi QoJ Qq6 QiV Qap.
Import SiteTracker Qf9 QdH Qcs QaX.
Import QhD Qcp Qjc QcG Qke QcJ Qug Qh4 Qrs QhO Qqc Qp7 Qp5 Qp6 Qaz QaE QU Qa3 Qiq QmW Qkh QfW Qfp Ql5 QfY Qa2 QoP QmB Qbp QaP Qjv QbR QhH QgZ QZ QT Qil QiK QaG QnN QmD Qn2 QbF QaH Qac QmV QjF Qna Qng Qpd Qgs.
Import BBPc BBJump BBSwap Qee Qj5.
Import Qsu Qrn Qrt Qrk Qqg QtX QsG QeW Qmz QcK QkQ.
Import Qu0 Quv QvX QvT IRBackCapBuilderShift.
Import QhE Qvc QgA Qe5 Qdl Qas.
Import QaF FrameIterationWork QQ Qbu QhV Qai.
Import QJ Qd3 Qvk Qru QfI Qfb Qpn QN QG QkF Qat Qux QdE QiM QaU QtI Qkm QuX.
Import QAM QxZ QRW QlM Qsz Quo QMw QCC QrG Qoo Qlp Qol.
Import BBCopy.
Import QY Qab Qq1 QoF QqG Qoz.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics.
Import Qas QU QaF FrameIterationWork Qa3 QaG QaP QQ QaH Qai QJ Qqt QnZ Qlj Qne QhK QgQ Qh4 Qn6 QqK QpB Qi4 QcG QN QG Qa2 Qaz Qcp.
Import QpX Qo7 Qn4 QcJ QfI QqC Qn8 QgZ Qbp Qac QT QnK Qoi QaE QoJ Qq6 QiV QhO.
Import ffi.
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
Import Qap.
Import SiteTracker.
Import Qf9 Qbu QdH Qcs QaX QhD Qcp Qjc QcG Qke QcJ Qug Qh4 Qrs QhO Qqc Qp7 Qp5 Qp6 Qaz QaE.
Import QU Qas.
Import FrameIterationWork.
Import Qa3 Qiq QmW QgA Qkh QaF QfW Qfp Ql5 QfY Qa2 QoP QmB Qbp QaP Qjv QbR QhH QgZ.
Import QZ QT Qil QiK QaG QnN QmD Qn2 QbF QaH Qac QmV QjF Qna QJ Qab QY Qng Qpd QQ Qai QN Qgs QG.
Import BBPc BBJump BBSwap BBCopy Qee Qj5.
Import Qsu Qrn Qrt Qrk Qqg.
Import panSem.
Import QtX.
Import QsG QeW Qmz QcK QkQ.
Import FrameIterationWork.
Import Qu0 Quv QvX QuX QvT QhE.
Import IRBackCapBuilderShift QPE QiA Qcg Qhf.
Import QdcM QAM Qsz QSk QMw QKE QQv QCC Q0n QcMU QOk QdcN.
Import QbVo FirstDirectRows QcKS QcKU.
Import QcKR QbaM QbUy QwW Qba.
Import QcKD QcKF Q7c.
Import QD4 Qju Qhe QyT Q8D QZ QT QBS Qyf Qf8 QdE Qaq QbR QcKV Qap Qbz Qaz QbVf QcL3 Qec QaU Qzs Qat QcL6 QI5 Qa0 QcL7 Qe5 QU QqS QbUv QbUw QcLJ QcLA QcKY QgA Qdl QFa Qas Qgp QaF QaG QaE QQ Qbu Qac QhV Qai QJ Qab QiV QcKZ QcL4 Qi4 QkM QN QG QoX Qcp Qqn QhH Qd3.
Import SiteTracker.
Import QY.
Import Qfb QcKW QbaP QcKr QfZ QbUO QdGM QcLK QcLH QcLG QWE.
Open Scope N_scope.
Open Scope hol_string_scope.
Import ListNotations.
Local Opaque evaluate Yi guestAst.
  Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Local Abbreviation opcode:=(Yh guestFn_op_sstore).
Theorem YlP5 input ctxt s0 k lower(s:S)ev bs pl rows n bo arr tx log builder msg fence first(Gd:row_guard):evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in reached QG.entry_call start Yz s ->YF s ev ->Ym3 bs pl rows n bo arr tx log builder msg fence first s ->YkS s ->YcA bs tx msg fence first s ev ->mapped s ->FLOOKUP(globals s)(strlit "journal")=Some(ValWord log) ->lower<=clock(snd(evaluate(Yz,s))) ->Yi2p s bs pl rows n bo arr tx log builder msg fence first ->Yi3C s bs pl rows n bo arr tx log builder msg fence first Gd ->Yi3D s lower ev bs pl rows n bo arr tx log builder msg fence first Gd ->forall h,reached Yz s opcode h ->Yj h=Yj s ->forall site args x,lreach opcode h site x ->YJ site(strlit "set_storage")args ->exists kb cm target,(YH ev/\FLOOKUP(globals h)(strlit "ev")=Some(ValWord ev) /\FLOOKUP(globals h)(strlit "evm_key_buf")=Some(ValWord kb)) /\ (w2n kb+32<=scratchStart/\w2n kb+128<=w2n bs) /\(Yl h ev 112=Word cm/\Yl h cm 32=Word target) /\ YyG x bs pl rows n bo arr tx log builder msg fence first kb(h,target,Gd).
Proof.
intros D start Site Ev Warm Core Target M Journal Time Head(prior&old&address&lo&items&OK&Rows)Calls.
intros h At E site args x Lex Here.
destruct(Yi2q input ctxt s0 k s h ev bs pl rows n bo arr tx log builder msg fence first D Site At E Ev Warm Core Target Head)as(_&kb&cm&target&Fr&Name&Kb&Fit&_&Ptr&Cell&Query).
pose proof Rows as(_& (_&_&_&_&_& (hp&o&f&w&_&_&Max&BT&TF&FM&MF&FH&Bs&Ts&_) &_) &_).
destruct Core as(bs0&tx0&B&T&_&Reads).
rewrite Bs in B;injection B as<-;rewrite Ts in T;injection T as<-.
destruct(Yi2l input ctxt s0 k s bs tx D Site Bs Ts BT ltac:(lia))as(lg&J&_&Gap&Before&After).
rewrite Journal in J;injection J as<-.
pose proof(YfT input ctxt s0 k s bs tx D Site Bs Ts BT ltac:(lia))as Order.
destruct(Yhm input ctxt s0 k s D Site)as(block&buf&Low&_&BL&Buf&Room).
rewrite Bs in BL;injection BL as<-.
change(FLOOKUP(globals s)(strlit "evm_key_buf")=Some(ValWord buf))in Buf.
pose proof Kb as Kb0;rewrite(f_equal(@globals _ _)E:globals h=globals s)in Kb;rewrite Kb in Buf;injection Buf as<-.
assert(Init:YyG h bs pl rows n bo arr tx log builder msg fence first kb(h,target,Gd)).
{ refine(conj(conj(Yek s h bs tx E Reads)_) (conj(fun X R=>R)Query)).
exists prior,address,lo,items;split;[exact OK|].
exact(Yc2 s h bs pl rows n bo arr tx prior log kb address builder msg fence first lo items Before After E(YCQ s bs pl rows n bo arr tx prior log old kb address builder msg fence first lo items ltac:(lia)Rows)). }
assert(All:forall q u,lreach opcode h q u ->FLOOKUP(globals u)sk_key=Some(ValWord(YE bs))).
{ intros q u L.
pose proof(QY.reached_trans _ _ _ _ _ _ At(Y8 _ _ _ _ L))as Hit.
destruct(Ykt input ctxt s0 k s q u D Site Hit)as(b&Hb&Sk).
rewrite(Yvm s u _(proj1 M)Hit),Bs in Hb;injection Hb as<-;exact Sk. }
assert(Key:FLOOKUP(globals h)(strlit "evm_key_buf")=Some(ValWord kb))by(now rewrite(f_equal(@globals _ _)E:globals h=globals s)).
pose proof(YaP _ _ _ _ At)as Cut.
destruct(evaluate(opcode,h))as[r t]eqn:Run.
change(2701131776<=w2n kb)in Low.
destruct(Yi2o h t ev bs pl rows n bo arr tx log builder msg fence first kb(h,target,Gd)lower r site x args(path_mapped _ _ _ _ M At)Name Fr Key ltac:(lia)Room Fit Order Gap After All(Calls h At E kb cm target Key Ptr Cell)Init Run(N.le_trans _ _ _ Time Cut)Lex Here)as(Ready&Pass&Mode).
exists kb,cm,target;split;[exact(conj Fr(conj Name Key))|split;[split;[exact Fit|exact Room]|split;[exact(conj Ptr Cell)|exact(conj Ready(conj Pass Mode))]]].
Qed.
Theorem YlP6 input ctxt s0 k lower(s:S)ev bs pl rows n bo arr tx log builder msg fence first(Gd:row_guard):evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in reached QG.entry_call start Yz s ->YF s ev ->Ym3 bs pl rows n bo arr tx log builder msg fence first s ->YkS s ->Yav s ->YcA bs tx msg fence first s ev ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->lower<=clock(snd(evaluate(Yz,s))) ->mapped s ->FLOOKUP(globals s)(strlit "journal")=Some(ValWord log) ->Yi3I s bs pl rows n bo arr tx log builder msg fence first Gd ->forall h,reached Yz s opcode h ->Yj h=Yj s ->forall site args x body ls rt,lreach opcode h site x ->YJ site(strlit "get_storage")args ->QJ.entry_call x(strlit "get_storage")args body ls rt ->exists kb ws target,Yaj bs tx/\Yi30(set_locals ls(dec_clock x))bs pl rows n bo arr tx log builder msg fence first kb ws Gd/\ Ya(set_locals ls(dec_clock x))(strlit "addr")target/\YgC(set_locals ls(dec_clock x))tx/\ w2n(YE bs)+64<=w2n log/\w2n log+YP<=w2n tx/\ body=Yh guestFn_get_storage/\Ya1 start ws/\w2n ws<=w2n bs/\88<=w2n ws/\88<=w2n kb/\w2n kb+128<=w2n bs/\w2n bs+80<=w2n log/\ (exists seen,Ycm s ws bs/\YbV s ws seen kb bs pl rows n bo arr tx log builder msg fence first) /\ exists cm,Yl h ev 112=Word cm/\Yl h cm 32=Word target.
Proof.
intros D start Site Ev(child&rec&a&b&Fr&Lo&Gap&Stack&L)Core LinksAt Target U P Cut M Journal(Head&cw&item&old&Live&Log&floor&address&lo&items&OK&Rows&Apart)h At E site args x body ls rt Lex Call En.
pose proof(proj1 Stack)as Ch;unfold YF in Ev,Ch;rewrite Ev in Ch;injection Ch as<-.
pose proof(proj1 L)as(hp&o&f&w&H&Al&Max&BT&TF&FM&MF&FH&Bs&Ts&_).
destruct(Yi2l input ctxt s0 k s bs tx D Site Bs Ts BT ltac:(lia))as(lg&J&_&KeyGap&Before&After).
rewrite Journal in J;injection J as<-.
destruct(Yhm input ctxt s0 k s D Site)as(block&key&Low&_&BL&Key&Fit).
rewrite Bs in BL;injection BL as<-.
rename key into kb;pose proof Key as Ks;change(FLOOKUP(globals s)(strlit "evm_key_buf")=Some(ValWord kb))in Ks.
assert(Kb:FLOOKUP(globals h)(strlit "evm_key_buf")=Some(ValWord kb))by(rewrite(f_equal(@globals _ _)E:globals h=globals s);exact Ks).
change(2701131776<=w2n kb)in Low.
destruct(Yje input ctxt s0 k s bs pl rows n bo arr tx log builder msg fence first kb D Site Head Ks)as(Order&ws&cache&WS&Work&PW&Loc&Placed&Cache&_).
pose proof(YgQ s h ev rec bs pl rows n bo arr tx log builder msg fence first a b E(conj Stack L))as(St&Lh).
assert(All:forall q u,lreach opcode h q u ->FLOOKUP(globals u)sk_key=Some(ValWord(YE bs))).
{ intros q u Visit.
pose proof(QY.reached_trans _ _ _ _ _ _ At(Y8 _ _ _ _ Visit))as Hit.
destruct(Ykt input ctxt s0 k s q u D Site Hit)as(b0&Hb&Sk).
rewrite(Yvm s u _(proj1 M)Hit),Bs in Hb;injection Hb as<-;exact Sk. }
destruct(live_cache_unique s ws cache cw item(proj1 Cache)Live)as(-> & ->).
assert(Initial:Y6C h bs pl rows n bo arr tx log builder msg fence first kb cache Gd).
{ split;[exact Log|exists floor,address,lo,items;split;[exact OK|split;[|exact Apart]]].
exact(Yc2 s h bs pl rows n bo arr tx floor log kb address builder msg fence first lo items Before After E(YCQ s bs pl rows n bo arr tx floor log old kb address builder msg fence first lo items ltac:(lia)Rows)). }
pose proof(Yi2y h bs pl rows n bo arr tx log builder msg fence first ev kb a b ws cache Gd(path_mapped _ _ _ _ M At)Lh(proj1 St)Fr Kb ltac:(lia)Fit Order All(YcV s h ws cache kb bs pl rows n bo arr tx log builder msg fence first E Cache)Before KeyGap After Initial)as Reads.
destruct Core as(bs0&tx0&B&T&Code&Read).
rewrite Bs in B;injection B as<-;rewrite Ts in T;injection T as<-.
assert(Ix:Yd5 s bs pl rows n bo arr tx log builder msg fence first)by exact(conj(proj1 L)(conj Code Read)).
destruct(YES s ev bs pl rows n bo arr tx log builder msg fence first kb Fr ltac:(lia)Ix Target)as(cm&target&Ptr0&Cell0&Safe&Readable).
assert(Mem:memory h=memory s)by exact(f_equal(@memory _ _)E).
unfold Yl in Ptr0,Cell0;rewrite<-Mem in Ptr0,Cell0.
pose proof(YcV s h ws cache kb bs pl rows n bo arr tx log builder msg fence first E Cache)as ChCache.
destruct(LinksAt bs tx Bs Ts)as(_&Linked&_).
assert(HeadLinks:YgC h tx).
{ apply(proj2(YgX s h tx msg E)).
unfold YgC;split;apply Linked;cbn[tx_rows List.In];tauto. }
assert(Sep:forall u p ol ort v0 z0,lreach opcode h Yqv u ->QJ.entry_call u(strlit "get_storage_original")read_args p ol ort ->evaluate(p,set_locals ol(dec_clock u))=(Some(panSem.Return v0),z0) ->Y6C(set_locals ol(dec_clock u))bs pl rows n bo arr tx log builder msg fence first kb cache Gd).
{ intros u p ol ort v0 z0 Visit Ent R0.
assert(Here:YJ Yqv(strlit "get_storage_original")read_args)by(split;reflexivity).
exact(Reads u Yqv read_args ol Visit Here). }
destruct(Yi3B input ctxt s0 k lower s h x bs pl rows n bo arr tx log builder msg fence first ev kb a b ws cache cm target site args body ls rt Gd D Site At U P Cut Work WS Before After Loc(path_mapped _ _ _ _ M At)HeadLinks Lh(proj1 St)Fr Kb ltac:(lia)Fit Order All Safe Ptr0 Cell0(Yiy s h bs target E Readable)ChCache(Ypg s h ws bs E Placed)PW Sep Lex Call En)as(-> &Addr&Links&Transfer&Place&fresh&Prefix&Gaps&Clear).
exists kb,ws,target;split;[exact Order|split;[|refine(conj Addr(conj Links(conj KeyGap(conj After(conj eq_refl(conj Work(conj WS _)))))))]].
2:{ split;[lia|split;[lia|split;[exact Fit|split;[exact Before|split;[exists cache;exact(conj Placed Cache)|exists cm;exact(conj Ptr0 Cell0)]]]]]. }
split;[exact Place|exists fresh;exact(conj Prefix(conj Gaps Clear))].
Qed.
End Qdfj.
Module Qdfk.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import QbdR QSf Qas QT Qap Qf8 QQ Qaq QJ QN QbdT Qac Qab Qaj QcLW QCO QbdS Qah Qai QG QbF.
Import SourceSemantics Parameters.
Import extra.
Import QaJ QJg QcLY QKi QcLZ QbSV QcLa QaF QbF.
Import QcM8 Qpf QIF QbSU ReachKey Q1c.
Import alignment.
Import lemmas.
Import Ast.
Import Parameters.
Import SourceSemantics.
Import QfZ QaG Qf8 QYI Qll QZX Qnu QZP Q0V.
Import QIF Q0B Q0A QZO QUq QYe QXG QZw QWj Q0b Q1l QO0 Qhl Qaj QaT Q0Q QR6 QEF Qra QSr QL7 Qsv Qa7 QkF QiM Qat QHf QbZ QT QdM QaF QbJ QbD Qah Qpf QbF Qbu Qac Qai Qec QgY Qab QX7 QlZ Q09 Qfb QaJ Qas QWb QZ Qap QQ Qaq QJ QyE QoQ QN QG QC0 QQ0 Qc5 Q1i QXf QTK QPE Q1o Q1n Q1m QyF.
Import QLQ QaM SiteTracker QJg QOk Qsz QgD QYH QXF QSU Qdl QlS QKi.
Import Q0n QcMS QKE.
Import HostMemory.
Import SourceSemantics.
Import ffi.
Import Base.
Import list.
Import SourceSemantics SubmissionModel NatE Challenge Observations.
Import Ast GasLimit.
Import Submission.
Import Relations.
Import panSem.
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
Import Challenge NatE Observations SourceSemantics SubmissionModel.
Import pan_commonProps.
Import Classical_Prop FunctionalExtensionality PropExtensionality.
Import list rich_list.
Import FunctionalExtensionality PropExtensionality.
Import List.
Import QpG Qdl QbZ QhH QdM Qap QbJ QbD Qbu Qhb QhV QoY Qd3 Qqv Qll QrK QrJ QrB QrO Qk4 Qfb QkK QjV.
Import QuQ QrQ.
Import QfL Qec Qc5 QdE QhE QkQ Qv9 QrG Qoo Qlp QfJ Qol.
Import BBCopy.
Import Qab Qq1 QoF QqG Qoz.
Import Qas QaF FrameIterationWork Qa3 QaG QaP QQ QaH Qai QJ Qaj Qqt QnZ Qlj Qne QhK QgQ Qh4 Qn6 QqK QpB Qi4 QcG QN QG Qa2 Qcp.
Import QpX Qo7 QcJ QfI QqC Qn8 Qah QgZ Qbp Qac QT QaJ QnK Qoi QoJ Qq6 QiV QhO.
Import Qap.
Import SiteTracker.
Import QdH Qcs QaX QhD Qcp Qjc QcG Qke QcJ Qh4 Qrs QhO Qqc Qp7 Qp5 Qp6.
Import Qa3 Qiq Qkh QfW Qfp Ql5 QfY Qa2 Qbp QaP Qjv QhH QgZ.
Import QZ QT Qil QiK QaG QnN QmD Qn2 QbF QaH Qac QmV QjF Qna Qng Qpd Qgs.
Import BBPc BBJump BBSwap BBCopy Qee Qj5.
Import Qrn Qrt Qrk Qqg QtX QjV QsG QeW Qmz.
Import QcK QkQ Qcl Qd6 Qu0 QvX.
Import QvT IRBackCapBuilderShift QhE.
Import Qvc.
Import QgA Qdl QbZ Qas QdM QaF FrameIterationWork QbJ QbD Qah QQ Qbu QhV Qai QJ Qab Qd3 Qvk Qru QfI QfJ Qfb Qpn QN QG QkK.
Import Qux QdE QiM QtI Qc5 QyF QAO QxZ QPL QlM QgD Quo QEm.
Import byte.
Import QE4 QDe QpI Qdx QlS QAL Qwz Qby QGk QGl QDs QGL Qy3 QlZ QIC QID QIz QIK QD3 QFj QH8 Qxd QCp Qaq QoQ Qsv Qzv.
Import QCi QJu MessageFields.
Import Qa7 QFf Qyi QIU QFY QyV QHw QC1 QHr QJj Qw7 Qzi QJC QjJ QS4 QiZ QK4 QaM QgI Qra QfZ QD9 QDQ Qpf QFd QyE QEI.
Import GasLimit.
Import Challenge NatE Observations SubmissionModel.
Import Classical_Prop.
Import QpG Qhb QoY Qqv Qll QrK QrJ QrB QrO QuQ QrQ QfL Qc5 Qv9 QrG Qoo Qlp Qol Qq1 QoF QqG Qoz Qqt QnZ Qlj Qne QhK QgQ Qn6 QqK QpB QpX Qo7 QqC Qn8 QaJ QnK Qoi QoJ Qq6 QdH Qcs QaX QhD Qjc QcG Qke QcJ Qh4 Qrs QhO Qqc Qp7 Qp5 Qp6 Qa3 Qiq Qkh QfW Qfp Ql5 QfY Qa2 Qbp QaP Qjv QgZ Qil QiK QnN QmD Qn2 QbF QaH QmV QjF Qna Qng Qpd Qgs.
Import BBPc BBJump BBSwap BBCopy Qee Qj5.
Import Qrn Qrt Qrk Qqg QtX QsG QeW Qmz QcK QkQ Qcl Qd6 Qu0 QvX QvT QhE Qvc.
Import FrameIterationWork.
Import Qvk Qru QfI Qpn QkK QkF Qux QiM QtI Qkm.
Import QxZ QRW QlM Quo.
Import IRBackCapBuilderShift QPE QiA Qcg Qhf.
Import QdcM QAM Qsz QSk QMw QQv QCC Q0n QcMU QOk QdcN.
Import FirstDirectRows QcKS Qaj.
Import QwW.
Import Q7c.
Import Q8D QZ QT Qf8 QdE Qaq Qap Qec Qat QcKY QgA Qdl Qas Qgp QdM QaF QbJ QaG QbD Qah QQ Qbu Qac QhV Qai QJ Qab QiV Qk4 QjV QfJ Qi4 QN QG QoX Qcp QhH Qd3.
Import SiteTracker.
Import QbZ Qfb QcKW QbaP QcKr QfZ Qdfj QWE QKE QgD QcLK QdGN.
Open Scope N_scope.
Open Scope hol_string_scope.
Import ListNotations.
Local Opaque evaluate Yi guestAst.
  Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Local Abbreviation storeb:=(Yh guestFn_op_sstore).
Local Abbreviation putb:=(Yh guestFn_set_storage).
Theorem YlP7 input ctxt s0 k(x s h:S)bs pl rows n bo arr tx log buf msg fence first floor:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in YC QG.entry_call start 1 ->YB QG.entry_call start 1 ->1<=clock(snd(evaluate(Yz,s))) -> (forall ev rec tail,YaC x ev rec tail ->YiQ bs tx msg fence first x ev) ->YkL start x bs pl rows n bo arr tx log buf msg fence first floor ->reached QG.entry_call start Yz s ->Yj s=Yj x ->reached Yz s storeb h ->Yj h=Yj s ->forall site args y p ls rt,lreach storeb h site y ->YJ site(strlit "set_storage")args ->QJ.entry_call y(strlit "set_storage")args p ls rt ->p=putb/\YlIE(set_locals ls(dec_clock y)).
Proof.
intros D start U Pw Cut Targets(Geo&Bank&Keys& (Full&Stack&Owned&Order) &Journal0&Store)Site Begin Hit Eq.
pose proof Bank as(ev&rec&tail&root&stack&Exec&Nest&Spill&_&_&Bf&_).
pose proof Journal0 as(Runtime0&_&Before&After& (e&rr&aa&ak&_&_&_&L0) &Core0&Links0&Names0).
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YQ _ _ _ D)).
assert(Eg:globals s=globals x)by exact(f_equal(@globals 64 _)Begin).
assert(Em:memory s=memory x)by exact(f_equal(@memory 64 _)Begin).
pose proof L0 as(Start0&Runtime1& (hq&Rows0) &Child0).
pose proof(proj1 Exec)as(Ev&Cur&_).
assert(e=ev)as ->by(pose proof(proj1 Start0)as E0;unfold YF in E0,Ev;rewrite E0 in Ev;now injection Ev).
assert(rr=rec)as ->by(pose proof(proj1(proj2 Start0))as E0;rewrite E0 in Cur;now injection Cur).
assert(Chain:YaC x ev rec tail)by exact(conj Ev(conj Cur Spill)).
destruct(proj2 Full ev rec tail Chain)as((l&X0) &_).
pose proof(YfR x s root stack ev rec tail l Nest(f_equal(@Yx _)Begin)(f_equal(@memaddrs 64 _)Begin)X0)as X.
assert(Buf:Yad s ev)by(change(Yad(Yj s)ev);rewrite Begin;exact Bf).
pose proof(Yf0 bs pl rows n bo arr tx log buf msg fence first x s _ Begin(Store ev rec tail Chain))as Old.
destruct(YaK _ _ _ Nest)as((Fr&Gap&_) &_).
pose proof(Ygt start x bs tx msg fence first Full Stack Owned)as(AllRes&Logs).
pose proof(Yib x s bs tx msg fence first _ Em Eg(f_equal(@memaddrs 64 _)Begin)(f_equal(@be 64 _)Begin)(proj2 AllRes ev rec tail Chain))as Res.
  assert(Runtime:Yak s bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first).
{ exact(YjR s bs pl rows n bo arr tx log buf msg fence first _ Old). }
assert(Core:YkS s)by exact(Ykf x s Begin Core0).
assert(Links:Yav s)by exact(Ycc x s Begin Links0).
pose proof Runtime as(hp&old&fresh&warm&Ptr&_&Lim&Fit&Thp&Fm&Size&First&Bs&Ts&_).
pose proof(Yi2 input ctxt s0 k s bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first D Site(Ygw s _ _ _ _ _ _ _ _ _ _ _ _ Runtime Core))as Layout.
assert(Ca:YaC s ev rec tail).
{ unfold YaC;rewrite Eg;exact(conj Ev(conj Cur(Yhj x s ev rec _ Em Spill))). }
assert(Reads:Yb0 s bs tx).
{ destruct Core as(b1&t1&B1&T1&_&Rd);rewrite Bs in B1;injection B1 as<-;rewrite Ts in T1;injection T1 as<-;exact Rd. }
destruct(Links bs tx Bs Ts)as(Tf&Tl&_).
assert(Indexed:Ybu s bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first)by exact(conj Runtime(conj Reads(conj Tf Tl))).
assert(Jn:FLOOKUP(globals s)(strlit "journal")=Some(ValWord log))by(rewrite Eg;exact(proj1 Names0)).
assert(Ls:Ygl s ev rec bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first aa ak).
{ exact(YgQ x s ev rec _ _ _ _ _ _ _ _ _ _ _ _ _ _ Begin L0). }
destruct(Yhm input ctxt s0 k s D Site)as(block&kb&Lo&_&B&Key&Space).
rewrite Bs in B;injection B as<-.
destruct(Yje input ctxt s0 k s bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first kb D Site(proj1 Old)Key)as(Ord&ws&item&Wb&_&Kw&_&_&Cache&_).
pose proof(path_mapped _ _ _ _ M Site)as Ms.
pose proof(path_mapped _ _ _ _ Ms Hit)as Mh.
assert(Gh:globals h=globals s)by exact(f_equal(@globals 64 _)Eq).
intros site args y p ls rt Lex Here En.
assert(Target:YiQ bs tx msg fence first s ev)by exact(Yfh bs tx msg fence first x s ev Begin(Targets ev rec tail Chain)).
pose proof(Yoz bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first x s Begin(proj1(proj2(proj2(proj2(proj2 Journal0))))))as Warm.
pose proof(Y2y s bs pl rows n bo arr tx log buf msg fence first _ Old)as Source.
pose proof Source as(HeadS&wz&itz&oldz&_&_&fz&az&lz&iz&OKz&Rz&_).
destruct(YlP5 input ctxt s0 k 1 s ev bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first YG0 D Site(proj1 Ca)Warm Core Target Ms Jn Cut HeadS(ex_intro _ fz(ex_intro _ oldz(ex_intro _ az(ex_intro _ lz(ex_intro _ iz(conj OKz Rz))))))ltac:(intros h0 At0 E0 kb0 cm0 target0 K0 Ptr0 Cell0 I0 site0 fn0 args0 x0 body0 ls0 rt0 v0 z0 Cases0 Lex0 Call0 Pre0 En0 Run0 Time0;exact(proj1(Yi3K input ctxt s0 k 1 s ev bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first YG0 D Site(proj1 Ca)Warm Core Links Target U Pw Cut Ms Jn Source h0 At0 E0 kb0 cm0 target0 K0 Ptr0 Cell0 site0 fn0 args0 x0 body0 ls0 rt0 v0 z0 Cases0 Lex0 Call0 En0 Run0 Time0)Pre0))h Hit Eq site args y Lex Here)as(kb1&cm&target& (Fr1&Name&Kb) & (Room&Fk) & (Ptr1&Cell1) &Track).
assert(Ix:Yd5 s bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first).
{ split;[exact Runtime|split;[|exact Reads]].
destruct Core as(b1&t1&B1&T1&Hcode&_);rewrite Bs in B1;injection B1 as<-;rewrite Ts in T1;injection T1 as<-;exact Hcode. }
destruct(YES s ev bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first kb1 Fr ltac:(lia)Ix Target)as(cm0&target0&P0&C0&Safe&_).
assert(Mem:memory h=memory s)by exact(f_equal(@memory _ _)Eq).
unfold Yl in P0,C0;rewrite<-Mem in P0,C0.
unfold Yl in Ptr1,Cell1;rewrite Ptr1 in P0;injection P0 as<-;rewrite Cell1 in C0;injection C0 as<-.
destruct(YRS h y ev cm target kb1 site args p ls rt Mh Fr Name Kb Room Safe Ptr1 Cell1 Lex Here En)as(-> &Addr&_).
split;[reflexivity|].
destruct Track as((Rix&f1&a1&l1&i1&_&Rw) &Mode).
pose proof Rw as(pr& (rn&_&_&_&_&Rt&_) &_).
pose proof(proj2(Yi1y y(set_locals ls(dec_clock y))bs tx msg fence first(h,target,YG0) (Ya0 y(set_locals ls(dec_clock y))bs tx msg fence first eq_refl)Mode))as Query.
pose proof(Ycu y(set_locals ls(dec_clock y))_ _ _ _ _ _ _ _ _ _ _ _ eq_refl Rt)as Rt2.
pose proof(Yek y(set_locals ls(dec_clock y))bs tx eq_refl Rix)as Rix2.
exact(YlIQ(set_locals ls(dec_clock y))bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first target Rt2 Rix2 Query Addr).
Qed.
End Qdfk.
Module Qdfl.
Import QC5.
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
Import QeO QbV0 QT QU Qeu FirstDirectRows QwW Qap QQ Qba Qhl Qab QaJ QN Qat Qaz Qbz QIJ QaT.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import asm.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qk2 Qlc Qav.
Import Parameters.
Import alignment.
Import lemmas.
Import list.
Import alist.
Import panSem.
Import SourceSemantics Parameters.
Import SourceSemantics.
Import Base.
Import QT QN QU QaQ Qap.
Import QeG QaH FrameIterationWork QJ Qab QaD.
Import Qby QQ ProtectedGlobal.
Import Qaq Qba Qac.
Import Qvw PlacedSites.
Import Qa7 RunInvCont.
Import SiteEm Qjy.
Import Qq3 QiZ.
Import Qs9 HandlerFam3 CoreSites2 QpM CoreSites3.
Import Qbe SiteTracker.
Import QvR QkO Qe0 QsI QxC Qqf QoD Qdc QG QLM QhA Qbg Qef QgV Qow QiB QaJ QJZ QLT QLE QbX QtK QEM Qx4 QEg QIQ.
Import QBf Qke LowCells QKU.
Import QLq QMj QfS Qas Qaz QLA Qbz QFD QdO QEC QeO Qau QaT Qat QMa QaM QaX QhI QbY QaE Qa9 QMb Qr5 QLL QgJ.
Import panProps.
Import finite_map alist.
Import extra.
Import words alignment.
Import QL8 QMN QNy QN3 QN4 QNH QOg QOq QjJ Qg2 QMA QgM Qwt QCF Quj QAR Qa3 QCl QCy QDk QCu QOb Qkm QOo Qkz Qa2 QOF QNV QOp QOL.
Import Parameters SourceSemantics.
Import option.
Import QxR QeQ QiF Qnj Qha Qkb QiP.
Import Qqb LinRel LinDom.
Import QFt QBR.
Import ZArith.
Import Qf9 QJ0 QFE QKJ QLB.
Import QEr RmdEffect ShaEffect.
Import QPe QJ7 QOR QDq QJf.
Import Qk2 SiteTracker Qke.
Import Qef Qav.
Import Classical.
Import QnC.
Import QN QQ SiteTracker QJ Qaq QU QaJ QiN QaE Qbe Qeu QbX QjJ Qkm Qe0 QC5 Qqb.
Import alignment.
Import QaQ QD2 Qwr Qqf Qbe.
Import Qmz QaD Qap QpM Qav QME QCJ QN FirstDirectRows Qhl QaT Qas Qba Qbz QaE.
Import Qaz5 Qfo QeC Qhf QM3.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import Parameters.
Import Qaz QT QN QQ Qap QaJ.
Import SourceSemantics.
Import QG Qba QU Qac QJ QbF QbYl.
Import BBCopy.
Import Qab Qq1 QoF QqG Qoz.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics.
Import QaD Qas QU FrameIterationWork Qa3 QaP QQ QaH QJ QnZ Qlj Qne QhK QgQ Qh4 Qn6 QqK QpB QcG QN QG Qa2 Qaz.
Import QpX Qn4 QcJ QfI Qn8 QgZ Qbp Qac QT QaJ QaE Qq6 QhO.
Import ffi.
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
Import Qap.
Import SiteTracker.
Import Qf9 Qbu QdH Qcs QaX QhD Qjc QcG Qke QcJ Qug Qh4 Qrs QhO Qqc Qp7 Qp5 Qp6 Qaz QaE.
Import QU Qas.
Import FrameIterationWork.
Import Qa3 QmW Qkh QfW Qfp Ql5 QfY Qa2 QoP Qbp QaP Qjv QgZ.
Import QT Qil QiK QnN QmD Qn2 QbF QaH Qac QmV QjF Qna QJ Qab Qng QQ QN QG.
Import BBPc BBJump BBSwap BBCopy Qee Qj5.
Import Qsu Qrn Qrt Qrk Qqg.
Import panSem.
Import QtX QsG QeW Qmz Qav.
Import QQ QgJ.
Import FrameIterationWork.
Import Qu0 QuX.
Import IRBackCapBuilderShift QiA Qcg Qhf.
Import Qsz QnC.
Import QaT FirstDirectRows Qaq QcK QAM QuF QhE.
Import QT QU QaM Q6S QJ Qab QN Qaz5 QTD.
Open Scope N_scope.
Open Scope hol_string_scope.
Import ListNotations.
Local Opaque evaluate Yi guestAst.
Import Qdfi QeO QbO5 QqS Qvo QcLC FirstDirectRows QIJ Q6S QwW QpZ QoD QbaB Qeu.
Local Opaque evaluate Yi guestAst.
  Local Abbreviation setb:=(Yh guestFn_htab_set).
Local Abbreviation recb:=(Yh guestFn_record_pre_state_read).
Local Abbreviation getb:=(Yh guestFn_get_storage).
Example get_scope:excludes_site YlOq(fun f=>YlOt f||YlOs f)getb=true.
Proof. vm_compute;reflexivity. Qed.
Definition get_tail:prog 64:=match getb with DecCall _ _ _ _(Seq _ q)=>q|_=>panLang.Skip end.
Example Yl4m:exists k args,getb=DecCall k One(strlit "sk_make")args(Seq(Yep 24 "k")get_tail).
Proof. do 2 eexists;vm_compute;reflexivity. Qed.
Lemma YlP8 {F}(x z:state 64 F)args b ls rt v:code x=Yi ->QJ.entry_call x(strlit "stor_lookup")args b ls rt ->evaluate(b,set_locals ls(dec_clock x))=(Some(panSem.Return v),z) ->Yj z=Yj x.
Proof.
intros C En Run.
assert(D:FLOOKUP Yi(strlit "stor_lookup")=Some([(strlit "outer",One);(strlit "addr",One);(strlit "key",One)],(Yh guestFn_stor_lookup,Comb[One;One])))by(vm_compute;reflexivity).
pose proof(QgJ.lookup_body x _ _ _ _ _ _ _ _ C En D)as ->.
exact(Ydzr(set_locals ls(dec_clock x))z v C Run).
Qed.
Lemma YlP9 {F}(x m:state 64 F)dst args:code x=Yi ->evaluate(panLang.Call(Some(Some(Local,dst),None))(strlit "stor_lookup")args,x)=(None,m) ->Yj m=Yj x.
Proof.
intros C Run;destruct(YdhJ _ _ _ _ _ Run)as(b&ls&rt&v&z&En&Body& ->).
exact(YlP8 x z args b ls rt v C En Body).
Qed.
  Definition YlPA {F}(e:state 64 F)bs pl rows n bo arr tx log builder msg fence first:=mapped e/\FLOOKUP(globals e)sk_key=Some(ValWord(YE bs)) /\Yaj bs tx/\YgC e tx/\ w2n(YE bs)+64<=w2n log/\w2n log+YP<=w2n tx/\ exists prior kbuf address lo items,YbN e bs pl rows n bo arr tx prior log kbuf address builder msg fence first lo items.
Lemma YlPB {F}(e z:state 64 F)bs pl rows n bo arr tx log builder msg fence first args b ls rt v:YlPA e bs pl rows n bo arr tx log builder msg fence first ->QJ.entry_call e(strlit "sk_make")args b ls rt ->evaluate(b,set_locals ls(dec_clock e))=(Some(panSem.Return v),z) ->let x:=set_var(strlit "k")v(set_locals(locals e)z)in YlPA x bs pl rows n bo arr tx log builder msg fence first/\Ya x(strlit "k")(YE bs).
Proof.
intros(M&Sk&Order&Links&Gap&After&prior&kbuf&address&lo&items&Rows)En Run1 x.
pose proof(proj1 M)as C.
pose proof Rows as(_& (_&_&_&_&_&Rc0&_) &_).
pose proof(QgJ.lookup_body _ _ _ _ _ _ _ _ _ C En YCn)as ->.
set(c1:=set_locals ls(dec_clock e))in*.
assert(Sk1:FLOOKUP(globals c1)sk_key=Some(ValWord(YE bs)))by exact Sk.
assert(Fit:w2n(YE bs)+52<=dimword 64)by(destruct Order;pose proof(w2n_lt tx);lia).
pose proof(YGf c1 z _ v C Sk1 Fit Run1)as ->.
destruct(YjU c1 z _ _ C Sk1 Fit Run1)as(G1&U1).
destruct(evaluate_invariants _ _ _ _ Run1)as(D1&_&B1&_).
pose proof(YgU2 e x bs pl rows n bo arr tx log builder msg fence first(proj1 Order)(proj2 Order)G1 D1 B1 U1 Rc0)as Keep.
split;[|exact(YaS _ _ _)].
split;[exact(YI _ _ _ _ Run1 M)|split;[change(FLOOKUP(globals z)sk_key=Some(ValWord(YE bs)));rewrite G1;exact Sk|]].
split;[exact Order|split;[exact(proj2 Keep Links)|split;[exact Gap|split;[exact After|]]]].
exists prior,kbuf,address,lo,items.
exact(YD2 e x bs pl rows n bo arr tx prior log kbuf address builder msg fence first lo items(proj1 Order)Gap After G1 D1 B1 U1 Rows).
Qed.
Lemma mark_ready {F}(x:state 64 F)bs pl rows n bo arr tx log builder msg fence first b ls rt:YlPA x bs pl rows n bo arr tx log builder msg fence first ->QJ.entry_call x(strlit "htab_set")[YcQV(strlit "ts")24;Var Local(strlit "k");panLang.Const(n2w 1)]b ls rt ->set_ok(set_locals ls(dec_clock x)).
Proof.
intros(M&_&_&_&_&_&prior&kbuf&address&lo&items&Rows)En.
pose proof Rows as(_& (_&_&_&_&_&Rx&_) &_).
pose proof Rx as(hp&old&fresh&warm&_&_&_&_&_&_&_&_&_&Ts&_).
destruct(YeWC x(strlit "htab_set") (strlit "ts")tx 24 _ b ls rt(proj1 M)(or_introl eq_refl)Ts En)as(tab&T&Slot).
set(en:=set_locals ls(dec_clock x)).
assert(Rn:Yak en bs pl rows n bo arr tx log builder msg fence first)by exact(YgW x en _ _ _ _ _ _ _ _ _ _ _ _ Rx eq_refl eq_refl eq_refl eq_refl).
assert(Own:YS bs pl rows n bo arr tx log builder fence first bs 80)by(left;left;left;split;reflexivity).
assert(In0:YD bs 80 bs)by(split;[apply N.le_refl|lia]).
destruct(YeVW en bs pl rows n bo arr tx log builder msg fence first transaction_fields(Build_record_table 24 52 56 32)tab bs 80 bs Rn ltac:(cbn;auto 8)Slot Own In0 M T)as(hp' &r&Rd&_).
exists hp',r;exact Rd.
Qed.
Lemma mark_kept {F}(x m:state 64 F)bs pl rows n bo arr tx log builder msg fence first:YlPA x bs pl rows n bo arr tx log builder msg fence first ->Ya x(strlit "k")(YE bs) ->evaluate(Yep 24 "k",x)=(None,m) ->mapped m/\Yak m bs pl rows n bo arr tx log builder msg fence first.
Proof.
intros(M&_&Order&Links&_&After&prior&kbuf&address&lo&items&Rows)K Run.
split;[exact(YI _ _ _ _ Run M)|].
pose proof(Yi36 x m bs pl rows n bo arr tx log builder msg fence first prior kbuf address lo items M After Order(proj1 Links)Rows K Run)as Out.
destruct Out as(_& (_&_&_&_&_&Rx&_) &_);exact Rx.
Qed.
  Lemma YlPC {F}(m x:state 64 F)c args:code m=Yi ->lreach get_tail m c x ->YJ c(strlit "record_pre_state_read")args ->Yj x=Yj m.
Proof.
intros C L Here.
unfold get_tail in L;cbn[Yh guestFn_get_storage body]in L.
apply Yfy in L;destruct L as[[E0 _]|(b1&ls1&rt1&v1&z1&En1&Run1&_&_&L)].
{ rewrite E0 in Here;cbn[YJ]in Here;destruct Here as[Q _];vm_compute in Q;discriminate Q. }
pose proof(YlP8 _ _ _ _ _ _ _ C En1 Run1)as F1.
match type of L with lreach _ ?w _ _=>set(x1:=w)in*end.
assert(E1:Yj x1=Yj m)by exact F1.
assert(C1:code x1=Yi)by exact(eq_trans(evaluate_code_invariant _ _ _ _ Run1)C).
apply YdW in L;destruct L as[[E0 _]|[L|(m1&S1&L)]].
{ rewrite E0 in Here;destruct Here. }
{ exfalso;refine(Yjh _ _ _ _ _ _ _ L Here);vm_compute;reflexivity. }
pose proof(YWh _ _ _ _ S1)as ->.
apply YdW in L;destruct L as[[E0 _]|[L|(m2&S2&L)]].
{ rewrite E0 in Here;destruct Here. }
{ exfalso;refine(Yjh _ _ _ _ _ _ _ L Here);vm_compute;reflexivity. }
assert(E2:Yj m2=Yj x1/\code m2=Yi).
{ split;[|exact(eq_trans(evaluate_code_invariant _ _ _ _ S2)C1)].
exact(YlP9 x1 m2 _ _ C1 S2). }
destruct E2 as(E2&C2).
apply YdW in L;destruct L as[[E0 _]|[L|(m3&S3&L)]].
{ rewrite E0 in Here;destruct Here. }
{ exfalso;refine(Yjh _ _ _ _ _ _ _ L Here);vm_compute;reflexivity. }
pose proof(YWh _ _ _ _ S3)as ->.
destruct(YeWE _ m2 x _ _ c _ args L Here ltac:(vm_compute;reflexivity))as(-> &_&_).
exact(eq_trans E2 E1).
Qed.
Definition YlPD {F}(e:state 64 F):Prop:= (forall z x args b ls rt v,QJ.entry_call e(strlit "sk_make")args b ls rt ->evaluate(b,set_locals ls(dec_clock e))=(Some(panSem.Return v),z) ->x=set_var(strlit "k")v(set_locals(locals e)z) ->forall b2 ls2 rt2,QJ.entry_call x(strlit "htab_set")[YcQV(strlit "ts")24;Var Local(strlit "k");panLang.Const(n2w 1)]b2 ls2 rt2 ->set_ok(set_locals ls2(dec_clock x))) /\ (forall m u,reached getb e recb m ->reached recb m setb u ->set_ok u).
Theorem YlPE {F}(e:state 64 F)bs pl rows n bo arr tx log builder msg fence first:YlPA e bs pl rows n bo arr tx log builder msg fence first ->YlPD e.
Proof.
intro Seed;pose proof(proj1 Seed)as M;pose proof(proj1 M)as C;split.
- intros z x args b ls rt v En Run ->b2 ls2 rt2 En2.
exact(mark_ready _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _(proj1(YlPB e z _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Seed En Run))En2).
- intros m u At Un.
destruct rec_scopes as(Rm&Own&_).
destruct(Yh9 YlOq YlOt YlOs rec_closed getb e _ m C get_scope At Rm)as(f&c&x&args&b&ls&rt&N&L&Here&En&In).
unfold YlOt in N;apply bool_decide_spec in N;subst f.
pose proof(path_mapped _ _ _ _ M(Y8 _ _ _ _ L))as Mx.
destruct Yl4m as(k&sargs&Sh).
assert(Kn:k=strlit "k")by(vm_compute in Sh;congruence);subst k.
rewrite Sh in L.
apply Yfy in L;destruct L as[[E0 _]|(b1&ls1&rt1&v1&z1&En1&Run1&_&_&L)].
{ rewrite E0 in Here;cbn[YJ]in Here;destruct Here as[Q _];vm_compute in Q;discriminate Q. }
destruct(YlPB e z1 _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Seed En1 Run1)as(Seed1&K1).
match type of L with lreach _ ?w _ _=>set(x1:=w)in*end.
apply YdW in L;destruct L as[[E0 _]|[L|(m1&S1&L)]].
{ rewrite E0 in Here;destruct Here. }
{ exfalso;refine(Yjh _ _ _ _ _ _ _ L Here);vm_compute;reflexivity. }
destruct(mark_kept x1 m1 _ _ _ _ _ _ _ _ _ _ _ _ Seed1 K1 S1)as(M1&R1).
pose proof(YlPC m1 x c args(proj1 M1)L Here)as Eq.
assert(D:FLOOKUP Yi(strlit "record_pre_state_read")=Some([(strlit "addr",One)],(recb,One)))by(vm_compute;reflexivity).
pose proof(QgJ.lookup_body x _ _ _ _ _ _ _ _(proj1 Mx)En D)as ->.
pose proof(Yor recb(set_locals ls(dec_clock x))m Own Rm(proj1 Mx)In)as ->.
refine(YlOp(set_locals ls(dec_clock x))u bs pl rows n bo arr tx log builder msg fence first Mx _ Un).
exact(YgW m1(set_locals ls(dec_clock x))_ _ _ _ _ _ _ _ _ _ _ _ R1(f_equal(@memory 64 _)Eq)(f_equal(@globals 64 _)Eq) (f_equal(@memaddrs 64 _)Eq)(f_equal(@be 64 _)Eq)).
Qed.
End Qdfl.
Module Qdfm.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import QbdR QSf Qas QT Qap QQ Qaq QJ QN QbdT Qac QY Qab Qaj QcLW QCO QbdS Qah Qai QG QbF.
Import SourceSemantics Parameters.
Import extra.
Import QaJ QJg QcLY QKi QcLZ QbSV QcLa QaF QbF.
Import QcM8 Qpf QIF QbSU ReachKey Q1c.
Import alignment.
Import lemmas.
Import Ast.
Import Parameters.
Import SourceSemantics.
Import QfZ QaG QYI Qll QZX QZP Q0V.
Import QIF Q0B Q0A QZO QUq QYe QXG QZw QWj Q0b Q1l QO0 Qhl Qaj QaT Q0Q QR6 QEF Qra QSr QL7 Qsv Qa7 QkF QiM Qat QHf QT QdM QaF QbJ QbD Qah Qpf QbF Qbu Qac Qai Qec Qab QX7 QlZ Q09 Qfb QY QaJ Qaz Qas QWb Qap QQ Qaq QJ QyE QoQ QN QG QC0 QQ0 Qc5 Q1i QXf QTK QPE Q1o Q1n Q1m QyF.
Import QLQ QaM SiteTracker QJg QOk Qsz QYH QXF QSU Qdl QlS QKi.
Import Q0n QcMS QKE.
Import HostMemory.
Import SourceSemantics.
Import ffi.
Import Base.
Import list.
Import SourceSemantics SubmissionModel NatE Challenge Observations.
Import Ast GasLimit.
Import Submission.
Import Relations.
Import panSem.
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
Import Challenge NatE Observations SourceSemantics SubmissionModel.
Import pan_commonProps.
Import Classical_Prop FunctionalExtensionality PropExtensionality.
Import list rich_list.
Import FunctionalExtensionality PropExtensionality.
Import List.
Import QpG Qdl QhH QdM Qap QbJ QbD Qbu Qhb QhV QoY Qd3 Qqv Qll QrK QrJ QrB QrO Qk4 Qfb QkK QjV.
Import QuQ QrQ.
Import QfL Qec Qc5 QdE QhE QkQ Qv9 QrG Qoo Qlp QfJ Qol.
Import BBCopy.
Import QY Qab Qq1 QoF QqG Qoz.
Import Qas QaF FrameIterationWork Qa3 QaG QaP QQ QaH Qai QJ Qaj Qqt QnZ Qlj Qne QhK QgQ Qh4 Qn6 QqK QpB Qi4 QcG QN QG Qa2 Qaz Qcp.
Import QpX Qo7 QcJ QfI QqC Qn8 Qah QgZ Qbp Qac QT QaJ QnK Qoi QoJ Qq6 QiV QhO.
Import Qap.
Import SiteTracker.
Import QdH Qcs QaX QhD Qcp Qjc QcG Qke QcJ Qh4 Qrs QhO Qqc Qp7 Qp5 Qp6 Qaz.
Import Qa3 Qkh QfW Qfp Ql5 Qa2 Qbp QaP Qjv QhH QgZ.
Import QT Qil QiK QaG QnN QmD Qn2 QbF QaH Qac QmV QjF Qna QY Qng Qpd Qgs.
Import BBPc BBJump BBSwap BBCopy Qee Qj5.
Import Qrn Qrt Qrk Qqg QtX QjV QsG QeW Qmz.
Import QcK QkQ Qcl Qd6 QgJ Qu0 QvX.
Import QvT IRBackCapBuilderShift QhE.
Import Qvc.
Import QgA Qdl Qas QdM QaF FrameIterationWork QbJ QbD Qah QQ Qbu QhV Qai QJ Qab Qd3 Qvk Qru QfI QfJ Qfb Qpn QN QG QkK.
Import Qux QdE QiM QtI Qc5 QyF QAO QxZ QPL QlM Quo QEm.
Import byte.
Import QE4 QDe QpI Qdx Qbz QlS QAL Qwz Qby QGk QGl QDs QGL Qy3 QlZ QIC QID QIz QIK QD3 QFj QH8 Qxd QCp Qaq QoQ Qsv Qzv.
Import QCi QJu MessageFields.
Import Qa7 QFf Qyi QIU QFY QyV QHw QC1 QHr QJj Qw7 Qzi QJC QjJ QS4 QiZ QK4 QaM QgI Qra QfZ QD9 QDQ Qpf QFd QyE QEI.
Import GasLimit.
Import Challenge NatE Observations SubmissionModel.
Import Classical_Prop.
Import QpG Qhb QoY Qqv Qll QrK QrJ QrB QrO QuQ QrQ QfL Qc5 Qv9 QrG Qoo Qlp Qol Qq1 QoF QqG Qoz Qqt QnZ Qlj Qne QhK QgQ Qn6 QqK QpB QpX Qo7 QqC Qn8 QaJ QnK Qoi QoJ Qq6 QdH Qcs QaX QhD Qjc QcG Qke QcJ Qh4 Qrs QhO Qqc Qp7 Qp5 Qp6 Qa3 Qkh QfW Qfp Ql5 Qa2 Qbp QaP Qjv QgZ Qil QiK QnN QmD Qn2 QbF QaH QmV QjF Qna Qng Qpd Qgs.
Import BBPc BBJump BBSwap BBCopy Qee Qj5.
Import Qrn Qrt Qrk Qqg QtX QsG QeW Qmz QcK QkQ Qcl Qd6 Qu0 QvX QvT QhE Qvc.
Import FrameIterationWork.
Import Qvk Qru QfI Qpn QkK QkF Qux QiM QtI Qkm.
Import QxZ QRW QlM Quo.
Import IRBackCapBuilderShift QPE QiA Qcg Qhf.
Import QdcM QAM Qsz QSk QMw QQv QCC Q0n QcMU QOk QdcN.
Import FirstDirectRows QcKS Qaj.
Import QwW.
Import Q7c.
Import QT QBS Qyf QdE Qaq Qap Qbz Qaz Qec Qat QgJ QcKY QgA Qdl Qas Qgp QdM QaF QbJ QaG QbD Qah QQ Qbu Qac QhV Qai QJ Qab QiV Qk4 QjV QfJ Qi4 QN QG QoX Qcp QhH Qd3.
Import SiteTracker.
Import QY.
Import Qfb QcKW QfZ Qdfj QWE QKE QdGN.
Open Scope N_scope.
Open Scope hol_string_scope.
Import ListNotations.
Local Opaque evaluate Yi guestAst.
Import Qdfj QWE Qdfl.
  Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Local Abbreviation storeb:=(Yh guestFn_op_sstore).
Local Abbreviation getb:=(Yh guestFn_get_storage).
Theorem YlPF input ctxt s0 k(x s h:S)bs pl rows n bo arr tx log buf msg fence first floor:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in YC QG.entry_call start 1 ->YB QG.entry_call start 1 ->1<=clock(snd(evaluate(Yz,s))) -> (forall ev rec tail,YaC x ev rec tail ->YiQ bs tx msg fence first x ev) ->YkL start x bs pl rows n bo arr tx log buf msg fence first floor ->reached QG.entry_call start Yz s ->Yj s=Yj x ->reached Yz s storeb h ->Yj h=Yj s ->forall site args y p ls rt,lreach storeb h site y ->YJ site(strlit "get_storage")args ->QJ.entry_call y(strlit "get_storage")args p ls rt ->p=getb/\YlPD(set_locals ls(dec_clock y)).
Proof.
intros D start U Pw Cut Targets(Geo&Bank&Keys& (Full&Stack&Owned&Order) &Journal0&Store)Site Begin Hit Eq.
pose proof Bank as(ev&rec&tail&root&stack&Exec&Nest&Spill&_&_&Bf&_).
pose proof Journal0 as(Runtime0&_&Before&After& (e&rr&aa&ak&_&_&_&L0) &Core0&Links0&Names0).
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YQ _ _ _ D)).
assert(Eg:globals s=globals x)by exact(f_equal(@globals 64 _)Begin).
assert(Em:memory s=memory x)by exact(f_equal(@memory 64 _)Begin).
pose proof L0 as(Start0&Runtime1& (hq&Rows0) &Child0).
pose proof(proj1 Exec)as(Ev&Cur&_).
assert(e=ev)as ->by(pose proof(proj1 Start0)as E0;unfold YF in E0,Ev;rewrite E0 in Ev;now injection Ev).
assert(rr=rec)as ->by(pose proof(proj1(proj2 Start0))as E0;rewrite E0 in Cur;now injection Cur).
assert(Chain:YaC x ev rec tail)by exact(conj Ev(conj Cur Spill)).
destruct(proj2 Full ev rec tail Chain)as((l&X0) &_).
pose proof(YfR x s root stack ev rec tail l Nest(f_equal(@Yx _)Begin)(f_equal(@memaddrs 64 _)Begin)X0)as X.
assert(Buf:Yad s ev)by(change(Yad(Yj s)ev);rewrite Begin;exact Bf).
pose proof(Yf0 bs pl rows n bo arr tx log buf msg fence first x s _ Begin(Store ev rec tail Chain))as Old.
destruct(YaK _ _ _ Nest)as((Fr&Gap&_) &_).
pose proof(Ygt start x bs tx msg fence first Full Stack Owned)as(AllRes&Logs).
pose proof(Yib x s bs tx msg fence first _ Em Eg(f_equal(@memaddrs 64 _)Begin)(f_equal(@be 64 _)Begin)(proj2 AllRes ev rec tail Chain))as Res.
  assert(Runtime:Yak s bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first).
{ exact(YjR s bs pl rows n bo arr tx log buf msg fence first _ Old). }
assert(Core:YkS s)by exact(Ykf x s Begin Core0).
assert(Links:Yav s)by exact(Ycc x s Begin Links0).
pose proof Runtime as(hp&old&fresh&warm&Ptr&_&Lim&Fit&Thp&Fm&Size&First&Bs&Ts&_).
pose proof(Yi2 input ctxt s0 k s bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first D Site(Ygw s _ _ _ _ _ _ _ _ _ _ _ _ Runtime Core))as Layout.
assert(Ca:YaC s ev rec tail).
{ unfold YaC;rewrite Eg;exact(conj Ev(conj Cur(Yhj x s ev rec _ Em Spill))). }
assert(Reads:Yb0 s bs tx).
{ destruct Core as(b1&t1&B1&T1&_&Rd);rewrite Bs in B1;injection B1 as<-;rewrite Ts in T1;injection T1 as<-;exact Rd. }
destruct(Links bs tx Bs Ts)as(Tf&Tl&_).
assert(Indexed:Ybu s bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first)by exact(conj Runtime(conj Reads(conj Tf Tl))).
assert(Jn:FLOOKUP(globals s)(strlit "journal")=Some(ValWord log))by(rewrite Eg;exact(proj1 Names0)).
assert(Ls:Ygl s ev rec bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first aa ak).
{ exact(YgQ x s ev rec _ _ _ _ _ _ _ _ _ _ _ _ _ _ Begin L0). }
destruct(Yhm input ctxt s0 k s D Site)as(block&kb&Lo&_&B&Key&Space).
rewrite Bs in B;injection B as<-.
destruct(Yje input ctxt s0 k s bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first kb D Site(proj1 Old)Key)as(Ord&ws&item&Wb&_&Kw&_&_&Cache&_).
pose proof(path_mapped _ _ _ _ M Site)as Ms.
pose proof(path_mapped _ _ _ _ Ms Hit)as Mh.
assert(Gh:globals h=globals s)by exact(f_equal(@globals 64 _)Eq).
intros site args y p ls rt Lex Here En.
assert(Target:YiQ bs tx msg fence first s ev)by exact(Yfh bs tx msg fence first x s ev Begin(Targets ev rec tail Chain)).
pose proof(Yoz bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first x s Begin(proj1(proj2(proj2(proj2(proj2 Journal0))))))as Warm.
pose proof(Y2y s bs pl rows n bo arr tx log buf msg fence first _ Old)as Source.
destruct(YlP6 input ctxt s0 k 1 s ev bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first YG0 D Site(proj1 Ca)Warm Core Links Target U Pw Cut Ms Jn Source h Hit Eq site args y p ls rt Lex Here En)as(kb1&ws1&target&Ord1&Res1&Addr&Rem&Gap1&After1&_).
pose proof(path_mapped _ _ _ _ Mh(Y8 _ _ _ _ Lex))as My.
assert(Dg:FLOOKUP Yi(strlit "get_storage")=Some([(strlit "addr",One);(strlit "key",One)],(getb,Comb[One;One;One;One])))by(vm_compute;reflexivity).
pose proof(QgJ.lookup_body y _ _ _ _ _ _ _ _(proj1 My)En Dg)as ->.
split;[reflexivity|].
assert(Sk:FLOOKUP(globals y)sk_key=Some(ValWord(YE bs))).
{ pose proof(reached_trans _ _ _ _ _ _ Hit(Y8 _ _ _ _ Lex))as Path.
destruct(Ykt input ctxt s0 k s site y D Site Path)as(bl&Bh&Sk).
rewrite(Yvm s y _(proj1 Ms)Path),Bs in Bh;injection Bh as<-;exact Sk. }
destruct Res1 as(_&next&_&_&_&prior&address&lo&items&_&Rows&_).
refine(YlPE _ bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first _).
exact(conj My(conj Sk(conj Ord1(conj Rem(conj Gap1(conj After1(ex_intro _ prior(ex_intro _ kb1(ex_intro _ address(ex_intro _ lo(ex_intro _ items Rows))))))))))).
Qed.
End Qdfm.
Module Qdfn.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import asm.
Import panLang.
Import panSem panProps.
Import Ast.
Import Parameters.
Import alignment.
Import lemmas.
Import list.
Import alist.
Import panSem.
Import SourceSemantics Parameters.
Import SourceSemantics.
Import Base.
Import panProps.
Import finite_map alist.
Import extra.
Import words alignment.
Import Parameters SourceSemantics.
Import option.
Import ZArith.
Import Classical.
Import alignment.
Import QT Qjy FirstDirectRows QJ QN Qat SiteTracker Qa9.
Open Scope N_scope.
Local Opaque Yi guestAst evaluate.
Import QdcP QbTu QnC QTD.
Local Abbreviation code:=panSem.code.
Local Abbreviation setb:=(Yh guestFn_htab_set).
  Local Lemma seq_child_cases {F} a b(u:state 64 F)q x:lchild(Seq a b)u q x ->(q=a/\x=u) \/(q=b/\evaluate(a,u)=(None,x)).
Proof. intros St;inversion St;subst;[left|right];split;auto. Qed.
End Qdfn.
Module Qdfo.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import Parameters.
Import panLang.
Import QT Qjy FirstDirectRows Qb9v QCJ QwW Qbe Qkm Qk2 QjJ QN Qat SiteTracker QaT QgM.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import extra.
Import ListNotations.
Import alignment.
Import Q1K QdcP QTD Qdfn QAM.
Local Abbreviation code:=panSem.code.
Local Abbreviation setb:=(Yh guestFn_htab_set).
Local Abbreviation worldb:=(Yh guestFn_ws_get_storage).
Local Abbreviation getb:=(Yh guestFn_get_storage).
Local Abbreviation origb:=(Yh guestFn_get_storage_original).
  End Qdfo.
Module Qdfp.
Import byte.
Import Qll QDe QpG QpI Qdx Qav QkF Qat QAL Qwz QiK Qby Qra.
Import lemmas.
Import alignment.
Import SourceSemantics Parameters.
Import QDs Qas Qil Qy3 QlZ QIC QID QIz QIK.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import QFf Qdl QT QJj Qap QJ Qab QN QFj QH8 QcK Qxd QjJ Qkm.
Import SiteTracker QoQ QbF.
Import QJu QAM Qav QlM Q76 Qoj QhE Qsz.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import QbdR QSf Qas QT Qav Qap QJ QN QbdT Qab QCO QbdS QbF.
Import SourceSemantics Parameters.
Import extra.
Import QbSV QbF.
Import QbSU ReachKey Q1c.
Import alignment.
Import lemmas.
Import Ast.
Import Parameters.
Import SourceSemantics.
Import QYI Qll QZP Q0V.
Import QZO QYe QXG Q0b QO0 Qhl QaT Q0Q QR6 QEF Qra QSr QL7 Qa7 QkF Qat QHf QT QbF Qbu Qab QX7 QlZ Q09 Qas Qap QJ QyE QoQ QN Q1i QXf QTK Q1o Q1n Q1m QyF.
Import QLQ QaM SiteTracker Qsz Qdl.
Import Qav.
Import HostMemory.
Import SourceSemantics.
Import ffi.
Import Base.
Import list.
Import SourceSemantics SubmissionModel NatE Challenge Observations.
Import Ast GasLimit.
Import Submission.
Import Relations.
Import panSem.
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
Import Challenge NatE Observations SourceSemantics SubmissionModel.
Import pan_commonProps.
Import Classical_Prop FunctionalExtensionality PropExtensionality.
Import list rich_list.
Import FunctionalExtensionality PropExtensionality.
Import List.
Import QpG Qdl Qap Qbu Qll QrK QrJ QrB QrO.
Import QhE.
Import BBCopy.
Import Qab Qq1 QoF QqG Qoz.
Import Qas FrameIterationWork Qa3 QaP QaH QJ QnZ Qlj Qne QhK QgQ Qh4 Qn6 QqK QpB QcG QN Qa2.
Import QpX QcJ QfI Qn8 QgZ Qbp QT Qq6 QhO.
Import Qap.
Import SiteTracker.
Import Qf9 QdH Qcs QaX QhD Qjc QcG Qke QcJ Qh4 Qrs QhO Qqc Qp7 Qp5 Qp6.
Import Qa3 Qkh QfW Qfp Ql5 Qa2 Qbp QaP Qjv QgZ.
Import QT Qil QiK QnN QmD Qn2 QbF QaH QmV QjF Qna Qng.
Import BBPc BBJump BBSwap BBCopy Qee Qj5.
Import Qrn Qrt Qrk Qqg QtX QsG QeW Qmz.
Import QcK Qu0.
Import IRBackCapBuilderShift QhE.
Import Qvc.
Import Qdl Qas FrameIterationWork Qbu QJ Qab Qvk QfI QN.
Import QtI QyF QAO QxZ Qav QlM Quo QEm.
Import byte.
Import QDe QpI Qdx QAL Qwz Qby QDs Qy3 QlZ QIC QID QIz QIK Qoj QFj QH8 Qxd QoQ.
Import QJu MessageFields.
Import Qa7 QFf QJj QjJ QiZ QK4 QaM QgI Qra QFd QyE.
Import GasLimit.
Import Challenge NatE Observations SubmissionModel.
Import Classical_Prop.
Import QpG Qll QrK QrJ QrB QrO Qq1 QoF QqG Qoz QnZ Qlj Qne QhK QgQ Qn6 QqK QpB QpX Qn8 Qq6 Qf9 QdH Qcs QaX QhD Qjc QcG Qke QcJ Qh4 Qrs QhO Qqc Qp7 Qp5 Qp6 Qa3 Qkh QfW Qfp Ql5 Qa2 Qbp QaP Qjv QgZ Qil QiK QnN QmD Qn2 QbF QaH QmV QjF Qna Qng.
Import BBPc BBJump BBSwap BBCopy Qee Qj5.
Import Qrn Qrt Qrk Qqg QtX QsG QeW Qmz QcK Qu0 QhE Qvc.
Import FrameIterationWork.
Import Qvk QfI QkF QtI Qkm.
Import QxZ QlM Quo Qav.
Import Qoj IRBackCapBuilderShift QiA Qcg Qhf.
Import QSs QAM Qsz.
Import FirstDirectRows.
Import QwW.
Import Qdfi Q7c QTD.
Import QT Qap Qat Qdl Qas Qgp Qbu QJ Qab QN.
Import SiteTracker.
Import QWE.
Open Scope N_scope.
Open Scope hol_string_scope.
Import ListNotations.
Local Opaque evaluate Yi guestAst.
Import Qdfl Qdfm.
Local Opaque evaluate Yi guestAst.
Import Q1K Qav QdcP QTD Qdfn QAM.
Local Abbreviation code:=panSem.code.
Local Abbreviation setb:=(Yh guestFn_htab_set).
Local Abbreviation worldb:=(Yh guestFn_ws_get_storage).
Local Abbreviation getb:=(Yh guestFn_get_storage).
Local Abbreviation origb:=(Yh guestFn_get_storage_original).
Import Qdfo.
  Definition world_mark(p:prog 64):bool:=Yj2 p worldb.
Definition YlPG:list funname:=Eval vm_compute in Nat.iter 24 more_users[strlit "ws_get_storage"].
Definition YlPH f:=negb(in_list YlPG f).
Definition world_only(f:funname):bool:=bool_decide(f=strlit "ws_get_storage").
Example world_closed:forallb(YaD world_mark YlPH)(functions guestAst)=true.
Proof. vm_compute;reflexivity. Qed.
Example world_scopes:world_mark worldb=true/\YJ1 worldb=true/\excludes_site world_mark(fun f=>world_only f||YlPH f)getb=true/\ excludes_site world_mark(fun f=>world_only f||YlPH f)origb=true.
Proof. vm_compute;repeat split;reflexivity. Qed.
  End Qdfp.
Module Qdfq.
Import Base.
Import words.
Import finite_map.
Import string.
Import extra.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QbX QJ Qaf QaM Qab QZH QN QT Qa0x QtU.
Open Scope N_scope.
Local Opaque evaluate Yi.
Local Definition witness_root_body:=Yh guestFn_decode_witness_to_mpt.
Local Definition decode_root_body:=Yh guestFn__decode_witness_node.
Import QaWi Qoj Qav QdYM.
Import QAM QuF Qdfp QbIZ SiteTracker QgJ Qaq.
Local Abbreviation getb:=(Yh guestFn_get_storage).
Local Abbreviation origb:=(Yh guestFn_get_storage_original).
Definition YlPI:=Eval vm_compute in Nat.iter 24 more_users[strlit "_decode_witness_node_body"].
Definition YlPJ f:=negb(Qoj.in_list YlPI f).
Example decoder_closed:forallb(YaD scan_mark YlPJ)(functions guestAst)=true.
Proof. vm_compute;reflexivity. Qed.
Lemma YlPK {F} B(e w:state 64 F):code e=Yi ->B=getb \/B=origb ->reached B e funded_body w ->exists c x args u,lreach B e c x/\YJ c(strlit "ws_get_storage")args/\ reached B e YuV u/\Yj u=Yj x/\reached YuV u funded_body w.
Proof.
intros C Bs At.
assert(Sc:excludes_site scan_mark(fun f=>world_only f||YlPJ f)B=true)by(destruct Bs as[->| ->];vm_compute;reflexivity).
destruct(Yh9 scan_mark world_only YlPJ decoder_closed B e _ w C Sc At eq_refl)as(f&c&x&args&p&ls&rt&N&L&Here&En&Inside).
unfold world_only in N;apply bool_decide_spec in N;subst f.
pose proof(Y8 _ _ _ _ L)as Visit.
pose proof(YN _ _ C _ _ Visit)as Cx.
assert(D:exists ps sh,FLOOKUP Yi(strlit "ws_get_storage")=Some(ps,(YuV,sh)))by(do 2 eexists;vm_compute;reflexivity).
destruct D as(ps&sh&D);pose proof(QgJ.lookup_body x _ _ _ _ _ _ _ _ Cx En D)as ->.
exists c,x,args,(set_locals ls(dec_clock x));split;[exact L|split;[exact Here|split;[|exact(conj eq_refl Inside)]]].
eapply reached_child;[exact Visit|].
destruct c;cbn[YJ]in Here;try contradiction;destruct Here as[-> ->]; [eapply called_run|eapply bound_run];exact En.
Qed.
End Qdfq.
Module Qdfr.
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
Import QaVs QaM QJ QQ QN QT QU Qar.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QbN Qbs Qdfd Qdfh Qdfq Qav QdYM.
Local Abbreviation mpt_in:=(Yh guestFn_mpt_from_witness).
Lemma YlPL {F} key sh f args rest(s t:state 64 F):code s=Yi ->excludes_site scan_mark YlPJ rest=true ->reached(DecCall key sh f args rest)s funded_body t ->exists vs b ls rt,extra.OPT_MMAP(eval s)args=Some vs/\lookup_code(code s)f vs=Some(b,(ls,rt)) /\ reached b(set_locals ls(dec_clock s))funded_body t.
Proof.
intros C Q R;destruct(Ya3 _ _ _ _ R)as[(Bad&_)|(q&u&E&Next)];[discriminate Bad|].
pose proof(YfE _ _ _ _ C E)as Cu.
inversion E;subst;[|exfalso;pose proof(YaR _ _ decoder_closed _ _ _ _ Cu Q Next)as Bad;discriminate Bad].
match goal with H:QJ.entry_call _ _ _ _ _ _|- _=>destruct H as(vs&Args&Look&Tick)end.
do 4 eexists;split;[exact Args|split;[exact Look|exact Next]].
Qed.
Lemma YlPM {F}(s:state 64 F) (hp fp sp db hash arr:word 64)count lo hi:mapped s ->YaH s hp fp sp ->YbD hp fp sp ->YoM s db arr count lo hi ->w2n arr+16*count<=w2n hp ->hi<=w2n hp ->Parameters.sourceBase<=lo ->Ya s(strlit "db")db ->Ya s(strlit "root_hash")hash ->Y9Q mpt_in s.
Proof.
intros M A O Own Extent Cap Base DB H w W.
change(reached(DecCall(strlit "root")One(strlit "decode_witness_to_mpt") [Var Local(strlit "db");Var Local(strlit "root_hash")] (Call None(strlit "mpt_new") [Var Local(strlit "root");Var Local(strlit "secured")]))s funded_body w)in W.
destruct((fun Q=>YlPL _ _ _ _ _ _ _(proj1 M)Q W)ltac:(vm_compute;reflexivity))as(vals&body&ls&sh&Args&Look&Inside).
unfold Ya in DB,H;cbn[extra.OPT_MMAP eval]in Args;rewrite DB,H in Args;injection Args as<-.
assert(Fn:FLOOKUP Yi(strlit "decode_witness_to_mpt")=Some([(strlit "db",One);(strlit "root_hash",One)],(Yh guestFn_decode_witness_to_mpt,One)))by(vm_compute;reflexivity).
unfold lookup_code in Look;rewrite(proj1 M),Fn in Look.
destruct(_&&_)%bool in Look;[injection Look as<- <- <-|discriminate Look].
lazymatch type of Inside with reached _ ?entry _ _=>set(en:=entry)in*end.
exact(YlOn en hp fp sp db hash arr count lo hi M A O Own Extent Cap Base eq_refl eq_refl w Inside).
Qed.
End Qdfr.
Module Qdfs.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import QN QU QQ Qar QtU Qa12.
Open Scope N_scope.
Local Opaque Yi evaluate.
Import asm.
Import QT Q53.
Import Ast.
Import Parameters.
Import Qa18 Qa0Y QgX Q7F QaC Qa17 Qa7 Qa1C QdXt QdXs.
Definition due(mode:N):N:=if mode=? 1 then 52 else 130.
Definition charge {F} (mode:N)(t:state 64 F):N:=if mode=? 1 then 52 else if mode=? 0 then if bool_decide(Ya t YeL(n2w 2))then 1 else 130 else 15.
Lemma charge_zero {F}(t:state 64 F):charge 0 t<=130.
Proof. unfold charge;destruct(bool_decide _);cbn;lia. Qed.
Definition pending(mode:N):N:=if mode=? 1 then 52 else if mode=? 2 then 67 else 0.
Definition residual(hp:word 64):N:=(2952790016-w2n hp).
  Definition frame_due f:=match f with ExtensionFrame=>0|BranchFrame i=>68*(15-i)+130 end.
Fixpoint stack_due(fs:list witness_frame):N:=match fs with[]=>0|f::rest=>frame_due f+stack_due rest end.
Definition tally bytes fs mode:=3*bytes+stack_due fs+pending mode+420.
Lemma funded_frame(hp next:word 64)f fs fp sp:YbD next fp sp ->w2n hp+(match f with ExtensionFrame=>32|BranchFrame _=>448 end)<=w2n next ->tally(residual next) (f::fs)2+52<=tally(residual hp)fs 1.
Proof.
intros(_&H&_)Fund;change(w2n next<=2952790016)in H.
unfold tally,residual;change(pending 2)with 67;change(pending 1)with 52;destruct f;cbn[stack_due frame_due];lia.
Qed.
Theorem paid_iteration_decreases {F} (s t:state 64 F)hp fp sp root fs:mapped s ->YaH s hp fp sp ->YbD hp fp sp ->Ya s YbB root ->Ya s YeL(n2w 1) ->witness_chain(memory s) (w2n sp)scratchEnd root fs ->branch_owners(memory s)root fs(w2n hp) ->evaluate(snd YhK,s)=(None,t) ->exists hp' sp' root' fs' mode,w2n hp<=w2n hp' /\ YaH t hp' fp sp' /\ YbD hp' fp sp' /\ Ya t YbB root' /\ Ya t YeL(n2w mode) /\ witness_chain(memory t) (w2n sp')scratchEnd root' fs' /\ branch_owners(memory t)root' fs' (w2n hp') /\ ((mode=2/\ fs'<>[]) \/YaH8 t mode hp') /\ tally(residual hp')fs' mode+52<=tally(residual hp)fs 1.
Proof.
intros M Ptr O Top Mode Chain Owners E;rewrite(YaHY s Mode)in E.
destruct(Yhn _ _ _ _ _ _ _ E)as(args&pc&ls&rt&val&z&u&Args&L&Run&Tail& ->).
rewrite(proj1 M)in L.
destruct(paid_step_call _ _ _ _(dec_clock s)z hp fp sp root fs val L M Ptr O Chain Owners Run)as(next&Rise&Post).
set(entry:=set_var(strlit "d")val(set_locals(locals s)z))in*.
assert(D:FLOOKUP(locals entry) (strlit "d")=Some val)by(unfold entry;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity).
assert(T:Ya entry YbB root)by(unfold entry,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact Top).
match goal with|- ?goal=>assert(Child:forall child,val=panSem.RStruct[ValWord(n2w 0);ValWord child] ->w2n child+32<=w2n next ->YaH z next fp sp ->YbD next fp sp ->witness_chain(memory z) (w2n sp)scratchEnd root fs ->branch_owners(memory z)root fs(w2n next) ->goal)end.
{ intros child Val Bound Pt Ot Ch Own;rewrite Val in D.
pose proof(YaHZ entry u child D Tail)as ->.
exists next,sp,root,fs,0;split;[exact Rise|split;[exact Pt|split;[exact Ot|]]].
assert(Done:forall k w,strlit "d"<>k ->Ya(set_var YeL(ValWord(n2w 0)) (set_var(strlit "result") (ValWord child)entry))k w ->Ya(YcX s(set_var YeL(ValWord(n2w 0)) (set_var(strlit "result") (ValWord child)entry)) (strlit "d"))k w)by(intros;apply YcJ;assumption).
split;[apply Done;[discriminate|unfold Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;exact T]|].
split;[apply Done;[discriminate|unfold Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity]|split;[exact Ch|split;[exact Own|split]]].
- right;left;split;[reflexivity|exists child;split;[apply Done;[discriminate|unfold Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;reflexivity]|exact Bound]].
- unfold tally,residual;change(pending 0)with 0;change(pending 1)with 52;lia. }
destruct Post as[(Val&Pt&Ot&Ch&Own)|[(child&Val&Room&Pt&Ot&Ch&Own)|(f&Fund&New&q0&V0&Owner&Own)]].
- apply(Child(n2w 0)Val);try assumption;change(32<=w2n next);destruct Ot as(Floor&_);change(2701131776<=w2n next)in Floor;lia.
- apply(Child child Val);try assumption;lia.
- destruct New as(q&Val&NZ&Floor&Room&Pt&Ot&Fields&Ch).
rewrite Val in V0;injection V0 as<-;rewrite Val in D.
pose proof(YaHa entry u q D Tail)as Install.
assert(Lim:w2n sp<=scratchEnd)by(destruct O as(_&_&_&_&B&_);exact B).
destruct(YaAE entry u(ValWord(n2w 1))q root(w2n fp) (w2n sp)scratchEnd fs f D T NZ Floor Room Lim ltac:(vm_compute;discriminate)Fields Ch Install)as(Live&Top' &Mode' &Slot&G&Rank).
pose proof(YaHF entry u(ValWord(n2w 1))q root(w2n sp)scratchEnd fs f(w2n next)D T NZ Room Lim ltac:(vm_compute;discriminate)Fields Owner Ch Own Install)as Owners'.
exists next,q,q,(f::fs),2;split;[exact Rise|split;[change(YaH u next fp q);unfold YaH;rewrite G;exact Pt|split;[exact Ot|]]].
split;[apply YcJ;[discriminate|exact Top']|split;[apply YcJ;[discriminate|exact Mode']|split;[exact Live|split;[exact Owners'|split;[left;split;[reflexivity|discriminate]|exact(funded_frame _ _ _ _ _ _ Ot Fund)]]]]].
Qed.
End Qdfs.
Module Qdft.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import QN QU QQ Qar Qad QtU Qa12.
Open Scope N_scope.
Local Opaque Yi evaluate.
Import asm.
Import QT Q5o Q53.
Import Ast.
Import Parameters.
Import Qa0z QbC Qa1H Qa1D QgX Q7F Qa18 Qf0 Qa1I QdXv QdXs Qdfs.
  Definition funded {F} (s:state 64 F)rank:= ((exists hp fp sp,YaH s hp fp sp/\ rank=3*residual hp) /\ Ya s go_key(n2w 0)) \/exists hp fp sp root fs mode,Yro s hp fp sp root fs mode/\ rank=tally(residual hp)fs mode.
Lemma funded_branch {F} (s t:state 64 F)hp fp sp root rv slot fs:Yro s hp fp sp root(BranchFrame slot::fs)0 ->Ya s(strlit "result")rv ->w2n rv+32<=w2n hp ->evaluate(snd YhK,s)=(None,t) ->exists rank,rank+Qdfs.charge 0 t<=tally(residual hp) (BranchFrame slot::fs)0/\ funded t rank.
Proof.
intros(M&P&O&Top&Md&Ch&Own&_)Child Bound Run.
destruct(proj1 Own)as(br&Br&Room).
assert(Space:w2n hp<=w2n sp)by(destruct O as(_&H&L&R&_);lia).
assert(Cap:scratchEnd<=dimword 64)by(vm_compute;discriminate).
destruct(YaFq s t hp fp sp scratchEnd br root rv slot fs(residual hp)M P O Top Child Md Br ltac:(lia)ltac:(lia)Cap Ch Run)as(newtop&frames&mode&T&Mode&Pt&Live&Rank&Cases).
destruct(YaHo s t hp fp sp scratchEnd br root rv slot fs M P O Top Child Md Br ltac:(lia)ltac:(lia)Cap Ch Own Run)as(owner&H&Kept).
unfold Ya in H;rewrite T in H;injection H as<-.
exists(tally(residual hp)frames mode);split;[|right;exists hp,fp,sp,newtop,frames,mode;split;[|reflexivity]].
{ destruct Cases as[(Lt&_& -> & ->)|(_&_& -> & ->)];unfold tally;cbn[stack_due frame_due];change(pending 0)with 0.
- change(pending 2)with 67.
assert(Z:Qdfs.charge 0 t=1)by(unfold Qdfs.charge;rewrite(proj2(bool_decide_spec _)Mode);reflexivity).
lia.
- pose proof(Qdfs.charge_zero t);lia. }
split;[exact(YI _ _ _ _ Run M)|split;[exact Pt|split;[exact O|split;[exact T|split;[exact Mode|split;[exact Live|]]]]]].
unfold YaHk in Kept;destruct Cases as[(Lt&_& -> & ->)|(-> &Result& -> & ->)].
- rewrite(proj2(N.ltb_lt _ _)Lt)in Kept;split;[exact Kept|left;split;[reflexivity|discriminate]].
- split;[exact Kept|right;left;split;[reflexivity|exists br;split;[exact Result|lia]]].
Qed.
Lemma funded_progress {F} (s t:state 64 F)hp fp sp root fs mode:Yro s hp fp sp root fs mode ->evaluate(snd YhK,s)=(None,t) ->exists rank,rank+Qdfs.charge mode t<=tally(residual hp)fs mode/\ funded t rank.
Proof.
intros Config Run;pose proof Config as(M&P&O&Top&Md&Ch&Own&Kind).
assert(Mt:mapped t)by exact(YI _ _ _ _ Run M).
assert(Cap:scratchEnd<=dimword 64)by(vm_compute;discriminate).
destruct Kind as[(-> &Nonempty)|[(-> &child&Res&Room)| ->]].
- destruct fs as[|f fs];[contradiction|].
destruct(YaHD s t hp fp sp scratchEnd root f fs(residual hp)M P O Top Md Cap Ch Own Run)as(next&mode&Rise&Pt&Ot&T&Mode&Ct&Ow&Pending&Rank).
exists(tally(residual next) (f::fs)mode);split;[unfold Yph in Rank;assert(D:mode=0 \/mode=1)by lia;destruct D as[->| ->];unfold tally,residual;change(Qdfs.charge 2 t)with 15;change(pending 2)with 67;try change(pending 1)with 52;try change(pending 0)with 0;lia|right;exists next,fp,sp,root,(f::fs),mode;split;[|reflexivity]].
unfold Yro;repeat first[assumption|split];right;exact Pending.
- destruct fs as[|f fs].
+change(root=n2w 0)in Ch;subst root;rewrite(YaA7 s Md Top)in Run.
destruct(Yc5 _ _ _ _ Run)as(w& [= <-] & ->).
exists(3*residual hp);split;[unfold tally;match goal with|- context[Qdfs.charge 0 ?u]=>pose proof(Qdfs.charge_zero u)end;lia|left;split;[exists hp,fp,sp;split;[exact P|reflexivity]|unfold Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity]].
+destruct f as[|slot];[|exact(funded_branch s t hp fp sp root child slot fs Config Res Room Run)].
assert(Safe:w2n child+32<=w2n sp)by(destruct O as(_&H&L&R&_);lia).
destruct(YaFy s t hp fp sp scratchEnd root child fs(residual hp)M P O Top Res Md Safe Cap Ch Run)as(prev&T&R&Mode&Pt&Ot&Size&Ct&Rank).
pose proof(YaHe s t hp fp sp scratchEnd root child fs M P O Top Res Md Safe Cap Ch Own Run prev T)as Kept.
exists(tally(residual(Yac hp(n2w 56)))fs 0);split;[pose proof(proj1(proj2 Ot))as Upper;change(w2n(Yac hp(n2w 56))<=2952790016)in Upper;unfold tally,residual;cbn[stack_due frame_due];match goal with|- context[Qdfs.charge 0 ?u]=>pose proof(Qdfs.charge_zero u)end;lia|right;exists(Yac hp(n2w 56)),fp,sp,prev,fs,0;split;[|reflexivity]].
unfold Yro;repeat first[assumption|split];right;left;split;[reflexivity|exists hp;split;[exact R|lia]].
- destruct(paid_iteration_decreases s t hp fp sp root fs M P O Top Md Ch Own Run)as(next&sp' &top&fs' &mode&_&Pt&Ot&T&Mode&Ct&Ow&Next&Rank).
eexists;split;[exact Rank|right;exists next,fp,sp',top,fs',mode;split;[|reflexivity]].
unfold Yro;repeat first[assumption|split].
Qed.
End Qdft.
Module Qdfu.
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
Import Q7j QWx Qa7.
Import Qa0Z Qao Qay QbM QeQ QaP Qds QdXz QdZ4 QdZ6 Qdar Qdas Qdag QdfN.
Import FrameIterationWork(YMn).
Import MappedSelectedCopy(normal_bind_grades).
Import Qcg QdW8 QdZA Qdat QdfP QdfQ.
Import QdfS QdfV QCE Qdar.
Open Scope N_scope.
Open Scope hol_string_scope.
Local Opaque evaluate Yi guestAst source_work.
  Import QdfW QaX5.
Section Slice.
Variable F:Type.
Lemma YlPN(s t:state 64 F)p n b ls rt v k:mapped s ->w2n p+w2n n<dimword 64 ->w2n n<=YDE ->lookup_code Yi(strlit "rlp_item")[ValWord p;ValWord n]=Some(b,(ls,rt)) ->evaluate(b,set_locals ls(dec_clock s))=(Some(panSem.Return v),t) ->source_work YA b(set_locals ls(dec_clock s))=Some k ->k<=YlOM.
Proof.
intros M Top Len Look Call J.
destruct(YaAl p n v(w2n p+w2n n)(YaAk p n b ls rt(dec_clock s)t v M Look Call)(N.le_refl _)Top)as(tag&payload&size&total& -> &Above&_&_&_&Fit).
pose proof Look as Known;unfold lookup_code in Known;rewrite item_known in Known;destruct(_&&_)%bool in Known;[injection Known as<- <- <-|discriminate Known].
lazymatch type of Call with evaluate(_,?st)=_=>set(c1:=st)in Call,J end.
pose proof(run_paid F _ _ _ _ _ c1 t[ValWord p;ValWord n]_ k(fun v k=>exists f a n x,v=panSem.RStruct[ValWord f;ValWord a;ValWord n;ValWord x] /\k<=1000+YlFN f n) (YlFS F)item_known M eq_refl eq_refl(fun w=>conj(fun _=>Logic.I)(fun f a n x w' k Hk=>ex_intro _ f(ex_intro _ a(ex_intro _ n(ex_intro _ x(conj eq_refl Hk))))))Call J)as(f0&a0&n0&x0&Result&Jb).
injection Result as<- <- <- <-.
pose proof(YlNc tag size).
pose proof(count_mono(w2n size)YDE ltac:(lia)).
assert(Eq:YlOM=1300+count_steps YDE)by(vm_compute;reflexivity).
lia.
Qed.
End Slice.
End Qdfu.
Module Qdfv.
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
Import QaP QeQ Qay QbM Qao QT QN Qbn Qds Qk7 Qbx Qa8 QrN Q8A QdXz QdY5 QdY4.
Open Scope N_scope.
Local Opaque evaluate Yi source_work affine_prices.
Import QdY7 QdYE QdY9.
Definition YlPO:=match Yh guestFn__resolve_step with|Dec _ _ _(Dec _ _ _(Seq _ q))=>q|_=>panLang.Skip end.
Definition after_cost:N:=Eval vm_compute in match Yda(YaI capped_prices)YlPO with Some n=>n|None=>0 end.
Print after_cost.
Lemma after_paid F:@Yb1 F YA YlPO after_cost.
Proof.
apply(YdY _(capped_prices_sound F)).
vm_compute;reflexivity.
Qed.
End Qdfv.
Module Qdfw.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import QN QU QQ QtU Qa12.
Open Scope N_scope.
Local Opaque Yi evaluate.
Import asm.
Import QT Q53.
Import Ast.
Import Parameters.
Import Qf0 Qao Qay Qcg.
Import Q7t QbM.
Import extra.
Import QdXz QdfY QdfS QdfW Qdb9 QAE Qy1 Q7t.
Import Qdfu Qdfv.
Definition start_step:=Seq(YagK 3(strlit "it")(strlit "rlp_item") [Var Local(strlit "p");Var Local(strlit "n")])YlPO.
Definition YlPP:=1420000000000.
Theorem YlPQ {F}(s t:state 64 F)p n v k:mapped s ->Ya s(strlit "p")p ->Ya s(strlit "n")n ->w2n p+w2n n<dimword 64 ->w2n n<=YDE ->evaluate(Yh guestFn__resolve_step,s)=(Some(panSem.Return v),t) ->source_work YA(Yh guestFn__resolve_step)s=Some k ->k<=YlPP.
Proof.
intros M P N Top Len E W.
change(evaluate(Dec(strlit "it") (Comb[One;One;One;One]) (panLang.RStruct[panLang.Const(n2w 0);panLang.Const(n2w 0);panLang.Const(n2w 0);panLang.Const(n2w 0)]) (Dec(strlit "e")One(panLang.Const(n2w 0))start_step),s)=(Some(panSem.Return v),t))in E.
destruct(YXL _ _ _ _ _ _ _ _ E W)as(it&z1&w1&_&Run1&W1& ->).
destruct(YXL _ _ _ _ _ _ _ _ Run1 W1)as(er&z2&w2&_&Run2&W2& ->).
lazymatch type of Run2 with evaluate(_,?x)=_=>set(start:=x)in*end.
unfold start_step in Run2,W2.
destruct(YlH9 _ _ _ _ _ _ _ _ _(proj1 M:code start=Yi)Run2 W2)as(vs&pc&ls&sh&value&parsed&j1&w3&Args&Look&Parse&J1&Run3&W3& ->).
assert(Vs:vs=[ValWord p;ValWord n]).
{ unfold start in Args;cbn[eval extra.OPT_MMAP set_var set_locals locals]in Args;rewrite !FLOOKUP_UPDATE in Args.
unfold Ya in P,N;change(extra.OPT_MMAP(fun x=>x)[FLOOKUP(locals s)(strlit "p");FLOOKUP(locals s)(strlit "n")]=Some vs)in Args.
rewrite P,N in Args;injection Args as<-;reflexivity. }
subst vs.
pose proof(YlPN F start parsed p n _ _ _ _ _ M Top Len Look Parse J1)as Cost.
pose proof(YI _ _ _ _ Parse(M:mapped(set_locals ls(dec_clock start))))as Mp.
pose proof(after_paid F(set_var(strlit "it")value(set_locals(locals start)parsed))_ _ _ Mp Run3 ltac:(discriminate)W3)as Bill.
assert(I:YlOM<=163000000000)by(vm_compute;discriminate).
repeat match goal with| |-context[YA ?p0]=>let q:=eval vm_compute in(YA p0)in change(YA p0)with q| |-context[operand_steps ?e0]=>let q:=eval vm_compute in(operand_steps e0)in change(operand_steps e0)with q end.
unfold after_cost in Bill;unfold YlPP;lia.
Qed.
End Qdfw.
Module Qdfx.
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
Import QaWa Qa17 Qa0m QgX QyP QQ QN QT QU Qbg Qda QZ Qdd QhC Qab.
Open Scope N_scope.
Local Opaque evaluate Yi.
Local Definition slot_row_index:exp 64:=Panop Mul[loc "slot";Const(n2w 16)].
Local Definition slot_row_address:=Op Add[loc "arr";slot_row_index].
Local Definition slot_size_address:=Op Add[loc "arr";slot_row_index;Const(n2w 8)].
Local Definition resolve_slot_args:=[loc "db";panLang.Load One slot_row_address;panLang.Load One slot_size_address].
Local Definition resolve_slot_call:=DecCall(strlit "r")(Comb[One;One;One;One]) (strlit "_resolve_step")resolve_slot_args YaCZ.
Local Lemma resolution_arm_shape:YaH3=Dec(strlit "arr")One(panLang.Load One(increment YbB(n2w 24)))resolve_slot_call.
Proof. reflexivity. Qed.
Local Lemma slot_rows_eval {F}(s:state 64 F)arr j:Ya s(strlit "arr")arr ->Ya s(strlit "slot")(n2w j) ->eval s slot_row_address=Some(ValWord(YmG arr(n2w j))) /\ eval s slot_size_address=Some(ValWord(YmG arr(n2w j)+n2w 8)%w).
Proof.
intros A J;unfold slot_row_address,slot_size_address,slot_row_index.
cbn[loc eval extra.OPT_MMAP];rewrite !A,!J;unfold YmG,Yg1.
change(Some(ValWord(arr+(n2w j*n2w 16+n2w 0))%w)=Some(ValWord(arr+n2w j*n2w 16)%w) /\ Some(ValWord(arr+(n2w j*n2w 16+(n2w 8+n2w 0)))%w)=Some(ValWord((arr+n2w j*n2w 16)+n2w 8)%w)).
rewrite !(proj1 WORD_ADD_0),WORD_ADD_ASSOC;split;reflexivity.
Qed.
Import QaP Qao Qay QbM Qbn Qa8 Qdfw QdfS.
Local Opaque source_work.
Lemma YlPR {F} key sh e q(s t:state 64 F)k:evaluate(Dec key sh e q,s)=(None,t) ->source_work YA(Dec key sh e q)s=Some k ->exists v u j,eval s e=Some v/\ evaluate(q,set_var key v s)=(None,u) /\ source_work YA q(set_var key v s)=Some j/\ k=1+operand_steps e+j.
Proof.
intros E W;rewrite evaluate_eqn in E;cbn[evaluate_body]in E;rewrite YaO in W;cbn[work_layer]in W.
destruct(eval s e)as[v|];[|discriminate E];destruct(bool_decide _);[|discriminate E].
set(entry:=set_locals _ s)in*;rewrite<-YaO in W.
destruct(Yaz YA q entry)as(j&J);rewrite J in W.
destruct(evaluate(q,entry))as[r u]eqn:R;injection E as ->_;injection W as<-.
exists v,u,j;auto.
Qed.
Lemma YlPS {F}(s t:state 64 F) (db record descriptors:word 64)dcount j lo hi k:mapped s ->2701131776<=lo ->hi<=2952790016 ->Ycmo s record descriptors dcount lo hi ->j<dcount ->Ya s YbB record ->Ya s(strlit "slot")(n2w j) ->Ya s(strlit "db")db ->evaluate(YaH3,s)=(None,t) ->source_work YA YaH3 s=Some k ->k<=1421000000000.
Proof.
intros M Low High(Descriptor&Rows)Index TopLocal Slot Db Run W.
rewrite resolution_arm_shape in W.
rewrite resolution_arm_shape in Run.
destruct(YlPR _ _ _ _ _ _ _ Run W)as(v&u&g&Read&Body&G&K).
destruct(YgT _ _ _ Read)as(a& ->).
pose proof(YlY _ _ _ _(Ybj _ _ _ _ TopLocal)Read)as Cell.
rewrite Descriptor in Cell;injection Cell as<-.
set(entry:=set_var(strlit "arr")(ValWord descriptors)s)in*.
change(evaluate(resolve_slot_call,entry)=(None,u))in Body.
change(k=YA YaH3+g)in K.
destruct(MappedSelectedCopy.normal_bind_grades _ _ _ _ _ _ _ _ Body G)as(args&pc&ls&rt&value&mid&finish&i&h&Args&Look&Call&I&Tail&H0&Eq).
assert(DbE:Ya entry(strlit "db")db)by(apply Yat;[discriminate|exact Db]).
assert(SlotE:Ya entry(strlit "slot")(n2w j))by(apply Yat;[discriminate|exact Slot]).
destruct(slot_rows_eval entry descriptors j(YaS _ _ _)SlotE)as(A&B).
cbn[resolve_slot_args extra.OPT_MMAP loc]in Args.
change(eval entry(loc "db"))with(FLOOKUP(locals entry)(strlit "db"))in Args.
rewrite DbE in Args;cbn[option.OPTION_BIND]in Args.
destruct(eval entry(panLang.Load One slot_row_address))as[x|]eqn:X in Args;[|discriminate Args].
destruct(eval entry(panLang.Load One slot_size_address))as[y|]eqn:Y in Args;[|discriminate Args].
destruct(YgT _ _ _ X)as(input& ->).
destruct(YgT _ _ _ Y)as(size& ->).
injection Args as<-.
pose proof(YlY _ _ _ _ A X)as PX.
pose proof(YlY _ _ _ _ B Y)as PY.
destruct(Rows j Index)as(q&n0&Old&Span).
destruct Old as(OldP&OldN).
change(memory s(YmG descriptors(n2w j))=panSem.Word input)in PX.
change(memory s(YmG descriptors(n2w j)+n2w 8)%w=panSem.Word size)in PY.
rewrite OldP in PX;injection PX as EqP;subst q.
rewrite OldN in PY;injection PY as EqN;subst n0.
assert(Fn:FLOOKUP Yi(strlit "_resolve_step")=Some([(strlit "db",One);(strlit "p",One);(strlit "n",One)], (Yh guestFn__resolve_step,Comb[One;One;One;One])))by(vm_compute;reflexivity).
unfold lookup_code in Look;change(code entry)with(code s)in Look.
rewrite(proj1 M),Fn in Look;destruct(_&&_)%bool in Look; [injection Look as<- <- <-|discriminate Look].
lazymatch type of Call with evaluate(_,?st)=_=>set(callee:=st)in*end.
destruct Span as(L&_&H).
pose proof(YlPQ callee mid input size value i M eq_refl eq_refl ltac:(change(w2n input+w2n size<18446744073709551616);lia)ltac:(change(w2n size<=251658240);lia)Call I)as Cost.
assert(End:@Yb1 F YA YaCZ 1000).
{ assert(Q:exists n,Yda((fun _=>None))YaCZ=Some n/\ n<=1000)by(vm_compute;eexists;split;[reflexivity|discriminate]).
destruct Q as(price&Q&A0);intros a0 r c k' Mp Run0 G0 Z;exact(N.le_trans _ _ _(YdY _(ltac:(intros ? ? ? ? ? ? Bad;discriminate Bad):@Ydq F(fun _=>None))_ _ Q a0 r c k' Mp Run0 G0 Z)A0). }
pose proof(YI _ _ _ _ Call(M:mapped callee))as Mp.
pose proof(End(set_var(strlit "r")value(set_locals(locals entry)mid))_ _ _ Mp Tail ltac:(discriminate)H0)as Last.
change(g=YA resolve_slot_call+(i+h))in Eq.
assert(St:YA YaH3+YA resolve_slot_call<=1000)by(vm_compute;discriminate).
unfold YlPP in Cost;lia.
Qed.
End Qdfx.
Module Qdfy.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import QN QU QtU Qa12.
Open Scope N_scope.
Local Opaque Yi evaluate.
Import asm.
Import QT Q53.
Import Ast.
Import Parameters.
Import Qa1C Qa17 QgX Q7F Qf0 Qao Qay Qcg QdXy QdYB.
Import Q7t QbM.
Definition exit_due(mode:N):N:=if mode=? 1 then 420 else 130.
Import QaX5 QaWb.
Import Qdfx QaWq.
Lemma YlPT {F} db arr last count lo hi fp(s t:state 64 F)j:YcoD s db arr last count lo hi fp ->sourceBase<=lo ->Ya s YeL(n2w 2) ->evaluate(snd YhK,s)=(None,t) ->source_work YA(snd YhK)s=Some j ->j<=1422000000000.
Proof.
intros(hp&sp&top&frames&mode&kinds&live& [M Arena Ord Top Mode Go DbWord Chain Forest Records Ranges Db DbRange End Cap Payload])Low Md Run W.
unfold Ya in Mode;rewrite Md in Mode.
destruct Payload as[(-> &_)|[(-> &_)|(-> &frame&rest& -> &Slot)]];try discriminate Mode.
pose proof Records as(rec_array&prev&_&Descriptor&_&_&_).
assert(Small:YcnU frame<YWA frame).
{ destruct frame as[|slot];[cbn;lia|].
destruct Chain as(_&_&_& (Fits&_) &_);cbn;lia. }
rewrite(YaH4 _ Md)in Run.
destruct(Yaz YA YaH3 s)as[k K].
assert(J:j=4+(4+k)).
{ change(source_work YA(If(Cmp Equal(Var Local YeL)(panLang.Const(n2w 1)))YRu other)s=Some j)in W.
rewrite YaO in W;cbn[work_layer]in W;rewrite(branch_guard _ _ _ _ Md)in W.
change(Yix 4(work_layer YA(source_work YA)other s)=Some j)in W.
unfold other in W;cbn[snd YhK Yh guestFn__decode_witness_node_body body work_layer]in W.
rewrite(branch_guard _ _ _ _ Md)in W.
rewrite YaO in K.
change(Yix 4(Yix 4(work_layer YA(source_work YA)YaH3 s))=Some j)in W.
rewrite K in W;injection W;auto. }
pose proof(proj1(proj2 Ord))as Bound;change(w2n hp<=2952790016)in Bound.
pose proof(YlPS s t db top rec_array(YWA frame) (YcnU frame)lo hi k M Low ltac:(lia)Descriptor Small Top Slot DbWord Run K).
lia.
Qed.
End Qdfy.
Module Qdfz.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import QN QU Qad QtU Qa12.
Open Scope N_scope.
Local Opaque Yi evaluate.
Import asm.
Import QT Q53.
Import Ast.
Import Parameters.
Import QgX Q7F Qa0X Qf0 Qa1I Qbn Qao Qay QdKg QdKf QdKh Qcg Qcz QdXv QdXy.
Import QdXs Qdfs Qdft Q7t QdYA QbM.
Definition exit_due(mode:N):N:=if mode=? 1 then 420 else 130.
Import QaX5 QaWb Qdfa Qdfy.
Local Lemma witness_assembly_after_tick {F}(s:state 64 F)db arr end_db n lo hi fp:YcoD s db arr end_db n lo hi fp ->YcoD(dec_clock s)db arr end_db n lo hi fp.
Proof.
intros(hp&sp&top&frames&mode&kinds&live&Inv).
exists hp,sp,top,frames,mode,kinds,live.
destruct Inv as[M A O T Mode Go D C Trees Records Sep Db Range End Cap Payload].
constructor;try assumption.
- apply(Ycmt s(dec_clock s)hp hp lo hi kinds live kinds live top frames Records);[reflexivity|intros node In;auto|intros;reflexivity|intros;reflexivity].
Qed.
Import QdXs Qdfs Qdft.
Lemma scan_floor:floor_ok(snd YhK)=true.
Proof. vm_compute;reflexivity. Qed.
Section Funding.
Context {F:Type}.
Variable C price:N.
Hypothesis Paid:@Yb1 F YA(snd YhK)price.
Hypothesis Fits:price<=41900000000000/\ 300000000000<=C.
Hypothesis Positive:0<C.
Definition bank(n:N):=C*(n+3)/3.
Definition funded_inv(s:state 64 F)n:=has_heap s/\ exists d,funded s d/\ n=bank d.
Lemma bank_room s n:funded_inv s n ->C*room s<=n.
Proof.
intros((lo&hp&H&B) &d&E& ->).
apply N.le_trans with(bank d);[|lia];unfold bank.
rewrite(Ytr s hp H(proj2 B));apply N.div_le_lower_bound;[discriminate|].
change(w2n Yy)with 2952790016.
destruct E as[((p&fp&sp& (P&_) & ->) &_)|(p&fp&sp&root&fs&mode& (_& (P&_) &_) & ->)];rewrite P in H;injection H as<-;unfold tally,residual;nia.
Qed.
Definition assembled(s:state 64 F):Prop:=Ya s go_key(n2w 0) \/exists db arr last count lo hi fp,YcoD s db arr last count lo hi fp/\ sourceBase<=lo.
Lemma funded_cost s n r t k:funded_inv s n ->assembled s ->evaluate(witness_scan,s)=(r,t) ->r<>Some TimeOut ->source_work YA witness_scan s=Some k ->k+owed C r t<=YA witness_scan+0+n.
Proof.
intros Start Valid E Nt W.
refine(Ykd8 C _ _(fun z m=>funded_inv z m/\ assembled z)0(fun z m A=>bank_room z m(proj1 A))_ n s r t(conj Start Valid)E Nt _ W).
intros z m v res u I Guard NZ Clock Body Good j J.
destruct I as(I&State).
destruct State as[Off|(db&arr&last&count&lo&hi&frame&Build&Low)].
{ change(eval z(Cmp NotEqual(Var Local go_key) (panLang.Const(n2w 0)))=Some(ValWord v))in Guard.
cbn[eval]in Guard;rewrite Off in Guard;injection Guard as<-;contradiction. }
pose proof(witness_assembly_after_tick _ _ _ _ _ _ _ _ Build)as Head.
pose proof(bank_room z m I)as Bound.
destruct I as(H&d&I& ->).
destruct I as[(_&Stopped)|(hp&fp&sp&root&frames&mode&Config& ->)].
- change(eval z(Cmp NotEqual(Var Local go_key) (panLang.Const(n2w 0)))=Some(ValWord v))in Guard.
cbn[eval]in Guard;rewrite Stopped in Guard;injection Guard as<-;contradiction.
- pose proof(Paid(dec_clock z)res u j(proj1 Config)Body Good J)as Cost.
pose proof(YdS _(dec_clock z)_ _ scan_floor(proj1 Config)H Body)as Room.
change(resumes res=true ->room u<=room z/\ has_heap u)in Room.
destruct Fits as(Max&High).
assert(Bill:j+YA witness_scan<=100000000000*exit_due mode).
{ assert(S:YA witness_scan<=100)by(vm_compute;discriminate).
unfold exit_due;destruct(mode=?1)eqn:Test;[lia|].
apply N.eqb_neq in Test.
destruct Config as(Map&_&_&_&Md&_&_&Kind).
assert(D:n2w mode<>(n2w 1:word 64)).
{ destruct Kind as[(-> &_)|[(-> &_)| ->]];try contradiction;intro Eq;vm_compute in Eq;discriminate. }
pose proof(QdYJ.other_exit res(dec_clock z)u j _ Md D Map Body Good J);lia. }
assert(Extra:j+C*room z<=bank(tally(residual hp)frames mode)).
{ pose proof Config as(_&Ptr&Ord&_).
rewrite(Ytr z hp(proj1 Ptr) (proj1(proj2 Ord))).
change(w2n Yy)with 2952790016.
unfold bank;apply N.div_le_lower_bound;[discriminate|].
assert(Due:exit_due mode<=pending mode+420)by(unfold exit_due,pending;destruct(mode=?1);lia).
pose proof(N.mul_le_mono_r _ _(exit_due mode)High).
pose proof(N.mul_le_mono_l _ _ C Due).
unfold tally,residual;nia. }
assert(Exit:j+owed C res u<=bank(tally(residual hp)frames mode)+0).
{ unfold owed;destruct(resumes res)eqn:R;[destruct(Room eq_refl)as(L&_);pose proof(N.mul_le_mono_l _ _ C L);lia|lia]. }
destruct res as[exit|].
+destruct exit;try exact Exit;exfalso;exact(YaHq _ _ Body).
+destruct(funded_progress(dec_clock z)u hp fp sp root frames mode Config Body)as(d&Lt&Next).
assert(S:0<YA witness_scan)by(vm_compute;reflexivity).
assert(Step:j+YA witness_scan<=100000000000*Qdfs.charge mode u).
{ unfold Qdfs.charge;unfold exit_due in Bill;destruct(mode=?1)eqn:One.
{ apply N.eqb_eq in One;subst mode.
destruct Config as(Map&_&_&_&Md&_).
pose proof(YlOa _ _ _ _ _ _ _(dec_clock z)u j Head Low Md Map Body J).
assert(Small:YA witness_scan<=100)by(vm_compute;discriminate);lia. }
destruct(mode=?0)eqn:Z.
2:{ destruct Config as(Map&_&_&_&Md&_&_&Kind).
apply N.eqb_neq in One;apply N.eqb_neq in Z.
assert(Two:mode=2)by(destruct Kind as[(-> &_)|[(-> &_)| ->]];lia).
subst mode.
pose proof(YlPT _ _ _ _ _ _ _(dec_clock z)u j Head Low Md Body J).
assert(Small:YA witness_scan<=100)by(vm_compute;discriminate);lia. }
destruct(bool_decide(Ya u YeL(n2w 2)))eqn:U;[|exact Bill].
apply N.eqb_eq in Z;subst mode;apply bool_decide_spec in U.
destruct Config as(Map&_&_&_&Md&_).
pose proof(YlAh(dec_clock z)u j Md U Map Body J).
assert(Small:YA witness_scan<=100)by(vm_compute;discriminate);lia. }
assert(Spend:bank d+(j+YA witness_scan)<=bank(tally(residual hp)frames mode)).
{ unfold bank;apply N.div_le_lower_bound;[discriminate|].
pose proof(N.mul_div_le(C*(d+3))3 ltac:(discriminate)).
pose proof(N.mul_le_mono_l _ _ C Lt).
pose proof(N.mul_le_mono_r _ _(Qdfs.charge mode u)High);nia. }
exists(bank d);fold witness_scan;split;[lia|split].
*split;[split;[exact(proj2(Room eq_refl))|exists d;auto]|].
destruct(YcoF _ _ _ _ _ _ _ _ _ Head Body)as[More|Done].
-- right;exists db,arr,last,count,lo,hi,frame;auto.
-- destruct Done as(_&_&_&_&_&_&_&_&_&Off&_);left;exact Off.
*lia.
Qed.
End Funding.
End Qdfz.
Module Qdg0.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import QN QU QQ Qar Qad QtU Qa12.
Open Scope N_scope.
Local Opaque Yi evaluate.
Import asm.
Import QT Q53.
Import Ast.
Import Parameters.
Import QgX Q7F Qa0X QaZ Qf0 Qa1I Qbn Qao Qa8 QdKg QdKf Qcg Qcz.
Import panProps.
Import QaX5 Qa0X Qa1I Q7F QaWd Qar Qad Q53 QgX QaWu QaVs QAr QT QU QQ QdH QaZ Qg2 QdYL Qdfs Qdft Qdfz.
Definition witness_rate:N:=300000000000.
Definition body_allowance C:=YA witness_scan+159*C.
Lemma witness_funded {F} C(s:state 64 F)hp fp sp db arr input size n lo hi:YoM s db arr n lo hi ->w2n arr+16*n<=w2n hp ->Ya s(strlit "db")db ->Ya s(strlit "p")input ->Ya s(strlit "n")size ->sourceBase<=lo ->lo<=w2n input ->w2n input+w2n size<=hi ->hi<=w2n hp ->witness_rate<=C ->mapped s ->has_heap s ->YaH s hp fp sp ->YbD hp fp sp ->YdR C s(Yh guestFn__decode_witness_node_body) (body_allowance C+100).
Proof.
intros Db Extent DB P0 N0 Base Low High Cap Big M H P O.
assert(Paid:@Yb1 F YA(snd YhK)decoder_row)by exact(YdY _(pair_env F)_ _ decoder_row_checked).
assert(Fits:(decoder_row<=41900000000000/\ 300000000000<=C) /\ 0<C).
{ unfold witness_rate in Big;split;[split;[vm_compute;discriminate|assumption]|lia]. }
assert(Goal:forall b,YdR C s(Yh guestFn__decode_witness_node_body)b ->b<=body_allowance C+100 ->YdR C s(Yh guestFn__decode_witness_node_body) (body_allowance C+100)).
{ intros b Q L r t k E Nt W;destruct(Q r t k E Nt W);split;[lia|assumption]. }
eapply Goal.
unfold Yh;cbn[guestFn__decode_witness_node_body body].
eapply here_dec;intros top[= <-];eapply here_dec;intros result[= <-];eapply here_dec;intros curp Pval;eapply here_dec;intros curn Nval;eapply here_dec;intros mode[= <-];eapply here_dec;intros slot[= <-];eapply here_dec;intros go[= <-].
cbn[eval set_var set_locals locals]in Pval,Nval.
rewrite !FLOOKUP_UPDATE,P0 in Pval;injection Pval as<-.
rewrite !FLOOKUP_UPDATE,N0 in Nval;injection Nval as<-.
eapply scan_return with(a:=body_allowance C).
match goal with|- YdR _ ?st _ _=>set(entry:=st)end.
assert(T:Ya entry YbB(n2w 0)).
{ unfold entry,Ya,YbB;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;reflexivity. }
assert(Mode:Ya entry YeL(n2w 1)).
{ unfold entry,Ya,YeL;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;reflexivity. }
assert(Build:YcoD entry db arr hp n lo hi fp).
{ exists hp,sp,(n2w 0),[],1,(fun _=>hashed_block),(fun _=>False).
constructor.
- exact M.
- exact P.
- exact O.
- exact T.
- exact Mode.
- reflexivity.
- unfold entry,Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;exact DB.
- reflexivity.
- split.
+split;[intros node[]|intros a b[]].
+split;[intros node[]|intros node off[]].
- exact Logic.I.
- exact Logic.I.
- apply(Ycno s entry db arr n lo hi hp(Ycnm s db arr n lo hi hp Db(proj1 P)Extent));reflexivity.
- intros node[].
- reflexivity.
- exact Cap.
- right;left;split;[reflexivity|exists input,size].
unfold entry,Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE.
exact(conj eq_refl(conj eq_refl(conj Low High))). }
assert(Rank:funded entry(tally(residual hp) []1)).
{ right;exists hp,fp,sp,(n2w 0),[],1;split;[|reflexivity].
unfold Yro;split;[exact M|split;[exact P|split;[exact O|]]].
assert(Keys:Ya entry YbB(n2w 0) /\ Ya entry YeL(n2w 1)).
{ unfold Ya,entry;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;split;reflexivity. }
split;[exact(proj1 Keys)|split;[exact(proj2 Keys)|split;[reflexivity|split;[exact I|right;right;reflexivity]]]]. }
intros r t k E Nt W.
assert(I:funded_inv C entry(bank C(tally(residual hp) []1)))by(split;[exact H|eexists;split;[exact Rank|reflexivity]]).
split.
- assert(Init:assembled entry)by(right;exists db,arr,hp,n,lo,hi,fp;auto).
pose proof(funded_cost C decoder_row Paid(proj1 Fits) (proj2 Fits)_ _ _ _ _ I Init E Nt W)as L.
change(room entry)with(room s).
rewrite(Ytr s hp(proj1 P) (proj1(proj2 O))).
change(w2n Yy)with 2952790016.
unfold body_allowance;unfold bank,tally,residual in L;cbn[stack_due]in L;change(pending 1)with 52 in L;nia.
- exact(fun R=>proj2(YdS witness_scan entry t r ltac:(vm_compute;reflexivity)M H E R)).
- repeat match goal with|- context[YA ?p] =>let x:=eval vm_compute in(YA p)in change(YA p)with x end;lia.
Qed.
End Qdg0.
Module Qdg1.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import QN Qar QtU Qa12.
Open Scope N_scope.
Local Opaque Yi evaluate.
Import asm.
Import QT Q53.
Import Ast.
Import Parameters.
Import Qf0 Qbx Qcg.
Import panProps.
Import QbM Qff Q7t Qdfd Qdg0.
Import words alignment.
Import lemmas.
Import extra.
Import asm.
Import Base Classical.
Import string.
Import Qcy Qaw Qb6.
Import finite_map.
Import mlstring.
Import panLang.
Import panSem panProps.
Import ffi.
Import Challenge SourceSemantics NatE SubmissionModel Observations.
Import Ast GasLimit HostMemory.
Import QG QT QN QY Qcc Qar Qcg QdYM Qcl Qcn QcR.
Open Scope N_scope. Open Scope hol_string_scope.
Local Opaque evaluate Yi guestAst panSem.evaluate evaluate_decls.
Import QJ Qdg0.
  Theorem body_paid C:witness_rate<=C ->covered_starts(fun _ _ s0 k=>forall root st,reached QG.entry_call(set_clock k s0)root st ->Y9Q root st ->Ybt C root st funded_body(body_allowance C+100)).
Proof.
intro Big;refine(Ya8 _ _ _(Yab _ _ Ye5 Ycn)).
intros input ctxt s0 k(D&Facts).
unfold start_setup in D;unfold Yef in Facts;cbv zeta in Facts;destruct Facts as(M&Sites&_).
pose proof(Yaa _ _ _ D)as B.
destruct(Yfa(set_clock k s0)M B(Yfb _(proj1 M)Sites))as(U&P).
intros root st Root Scope u Loc Mu H;pose proof(reached_trans _ _ _ _ _ _ Root Loc)as Site;set(start:=set_clock k s0)in*.
assert(A:YZ u).
{ refine(Yld scan_mark start u funded_body 0 _ _ eq_refl eq_refl _ _ _ M B U P eq_refl Site(N.le_0_l _)).
- vm_compute;reflexivity.
- vm_compute;reflexivity.
- vm_compute;reflexivity.
- destruct tag;reflexivity.
- intros tag tail;destruct tag;vm_compute;reflexivity. }
destruct A as(h&fp&sp&Ptr&O).
destruct(Scope u Loc h(proj1 Ptr) (proj1(proj2 O)))as(db&arr&p0&size&n&lo&hi&Db&Fit&DB&P0&N0&Base&Low&High&Cap).
exact(witness_funded C u h fp sp db arr p0 size n lo hi Db Fit DB P0 N0 Base Low High Cap Big Mu H Ptr O).
Qed.
Definition core_name:=strlit "_decode_witness_node_body".
Definition chain_names:=List.map strlit["_decode_witness_node_mpt";"_decode_witness_node";"decode_witness_to_mpt";"mpt_from_witness"].
Definition decoder_table:=paid_table(YaI capped_prices) [(core_name,body_allowance witness_rate+100)]chain_names.
Definition from_base:N:=53870446031453.
Definition decode_base:N:=53870446031347.
Definition funded_prices:=[(strlit "mpt_from_witness",from_base);(strlit "decode_witness_to_mpt",decode_base); (strlit "_decode_witness_node",47700000000158);(strlit "_decode_witness_node_mpt",47700000000125); (core_name,47700000000104)].
Lemma core_lookup:FLOOKUP Yi core_name=Some([(strlit "db",One);(strlit "p",One);(strlit "n",One)],(funded_body,One)).
Proof. vm_compute;reflexivity. Qed.
Lemma funded_reflection:decoder_table=Some funded_prices.
Proof. vm_compute;reflexivity. Qed.
Theorem funded_environment:covered_starts(fun _ _ s0 k=>forall root st,reached QG.entry_call(set_clock k s0)root st ->Y9Q root st ->YcM witness_rate root st(Ybh funded_prices)).
Proof.
refine(Ya8 _ _ _(body_paid witness_rate(N.le_refl _))).
intros input ctxt s0 k B root st R S.
refine(Y53 witness_rate _ _ _ chain_names _ _ _ _ funded_reflection).
- intros f ps p sh m L Q;apply Ydr;exact(capped_prices_sound _ f ps p sh m L Q).
- apply Ywp.
+intros f ps p sh m L Q;discriminate Q.
+intros ps p sh L;rewrite core_lookup in L;injection L as _<- _;exact(B root st R S).
Qed.
End Qdg1.
Module Qdg2.
Import words alignment.
Import lemmas.
Import extra.
Import asm.
Import Base Classical.
Import string.
Import Qcy Qaw Qb6.
Import finite_map.
Import mlstring.
Import panLang.
Import panSem panProps.
Import ffi.
Import Challenge SourceSemantics NatE SubmissionModel Observations.
Import Ast GasLimit HostMemory.
Import QG QT QN QQ QY Qcc Qar Qcg QdZC Qcl Qcn QcR.
Open Scope N_scope. Open Scope hol_string_scope.
Local Opaque evaluate Yi guestAst panSem.evaluate evaluate_decls.
Import QdZE QyO QJ.
Import QdZF QdfH QdfI QdfJ Qdfr Qdg0 Qdg1 Qac.
Local Abbreviation replay:=(Yh guestFn_compute_state_root).
Theorem YlPU C:Qdg0.witness_rate<=C ->covered_starts(fun _ _ s0 k=>let start:=set_clock k s0 in forall en,reached QG.entry_call start replay en ->1<=clock en ->forall s,reached replay en mpt_in s ->mapped s ->YdR C s mpt_in Qdg1.from_base).
Proof.
intro Big;refine(Ya8 _ _ _(Yab _ _ Ye5(Yab _ _ Ycn(Yab _ _ YlNJ Qdg1.funded_environment)))).
intros input ctxt s0 k(D&Facts&Seed&Prices).
unfold start_setup in D;unfold Yef in Facts;cbv zeta in Facts;destruct Facts as(M&Sites&_).
pose proof(Yaa _ _ _ D)as B.
destruct(Yfa(set_clock k s0)M B(Yfb _(proj1 M)Sites))as(U&P).
intros start en At Cut u As Mu.
pose proof(reached_trans _ _ _ _ _ _ At As)as Site.
assert(A:YZ u).
{ refine(Yld mpt_mark start u mpt_in 0 _ _ eq_refl eq_refl _ _ _ M B U P eq_refl Site(N.le_0_l _)).
- vm_compute;reflexivity.
- vm_compute;reflexivity.
- vm_compute;reflexivity.
- destruct tag;reflexivity.
- intros tag tail;destruct tag;vm_compute;reflexivity. }
destruct(Seed en At Cut)as(ws&lo&hi&upper&cache&Ready&Heap&Limit&Older&Gap&Ws&Quiet).
destruct A as(h&fp&sp&Ptr&Ord).
destruct(YlNN start en u ws lo hi upper cache h(path_mapped _ _ _ _ M At)Ready Heap Limit Older Gap Ws Quiet As(proj1 Ptr))as(db&hash&arr&count&Own&Room&Cap&Low0&DB&Hsh).
pose proof(YlPM u h fp sp db hash arr count lo hi Mu Ptr Ord Own Room Cap Low0 DB Hsh)as Scope.
destruct Ptr as(Ph&_);destruct Ord as(Low&High&_).
assert(H:has_heap u)by(exists(w2n h);exists h;split;[exact Ph|split;[lia|exact High]]).
pose proof(Prices mpt_in u Site Scope _ _ _ _ Qdg1.from_base witness_decl eq_refl u(reached_root _ _)Mu H)as Pay.
intros r t j E Nt W;destruct(Pay _ _ _ E Nt W)as(L&G).
split;[|exact G].
unfold owed in*;destruct(resumes r)eqn:R;[|nia].
pose proof(proj1(YdS mpt_in u t r ltac:(vm_compute;reflexivity)Mu H E R));nia.
Qed.
End Qdg2.
Module Qdg3.
Import Qo6 Qaf7.
Import QahP Qafl Qafp.
Import QafR Qgr QmN QafS Qafk.
Import Qaf8 SiteTracker QT Qab QQ Qaw Qah.
Import Qcl QxJ Qcn QpE Qbp QaX Qf9 Qa3 QaP Qcs QG QN Qap QaH QJ.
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
Import QahP QDK.
Import Qar0 QafS QeG Qfy Qa2 QaH.
Import QT QN QQ Qah Qaw Qar Qa3 QaN5 QJ QG Qgr QmN.
Import Submission.
Import Ast GasLimit.
Import Challenge SourceSemantics NatE SubmissionModel Observations.
Import ffi.
Import QCY.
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
Import QT QN Qbe Qar QQ.
Import alist.
Import QJ QgM Qjb QQ Qay QoR QbM Qa6P Qms QG Qcl Qcn Qfl QdKF QdKK Qo6 QeC Qaw Qah.
Import panSem.
Import QN QQ QT Qms QJ Qjb Qa7f QG QaM.
Import Qaf5 Qo6 Qa8Q QsV Qar.
Import panProps.
Import Qap Qbe Qms Qjl Qa7 QgM.
Import Parameters.
Import ProtectedGlobal Qo6.
Import Qar Qwh QdKK Qa8Q Qaf7 Qaf5 Qaf8 QsV Qa6P Qf0.
Import Qj2 QkT QdYs QdYQ.
Open Scope N_scope.
Local Opaque evaluate.
  Definition walk_facts {F}(start:state 64 F):Prop:=mapped start/\(forall st,reached QG.entry_call start(Yh guestFn__node_rlp_fill)st ->YZ st) /\ YdP2 QG.entry_call start/\YbIf QG.entry_call start/\YbGL QG.entry_call start.
Theorem covered_walk_facts:covered_starts(fun _ _ s0 k=>walk_facts(set_clock k s0)).
Proof.
refine(Ya8 _ _ _(Yab _ _ Ye5 YkLD)).
intros input ctxt s0 k(D&Funds&Output&Next&Steps&Writers&Arrays&Withdrawals&Layout).
unfold start_setup in D;cbv zeta.
set(start:=set_clock k s0)in*.
assert(Roots:YdYT start)by(intros lower U P h T At;destruct(Funds lower U P h T At)as(n&Pot&_);exists n;exact Pot).
pose proof(Ydz2 input ctxt s0 k D Roots Next)as Records.
destruct(YhsN input ctxt s0 k D Output Layout Records)as(Sites&Zero).
destruct(YdxP input ctxt s0 k D Sites Writers)as(Setters&Pools).
assert(P:YdQQ(set_clock k s0)).
{ intros node h en q caller args At Path Here Case Cell NZ _ _ _.
exact(Pools node h en q caller args At Path Here Case Cell NZ). }
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YQ guestAst _ s0 D)).
pose proof(Yaa _ _ _ D)as B;change(base_addr start=n2w 2701131776)in B.
assert(Entries:Y7y start).
{ apply(YdWa input ctxt s0 k D Sites(Arrays Sites)).
exact(Withdrawals Sites). }
pose proof(YdRA input ctxt s0 k D Sites(initialized_execution_index_rows input ctxt s0 k D)Entries P)as Measured.
pose proof(YdQN start M B Sites)as Fill;pose proof(YdP3 QG.entry_call start M Measured)as Pres.
split;[exact M|split;[exact Fill|split;[exact Measured|split;[exact Pres|exact(YdP1 start M Fill Pres)]]]].
Qed.
Local Opaque Yi source_work.
Definition rate:N:=470000000000.
Lemma use_larger {F} (s:state 64 F)p:pays QdYs.rate s p 4 ->pays rate s p 4.
Proof.
intros P r t k E Nt W;pose proof(P r t k E Nt W)as X.
assert(T:4<QdYs.rate/\ QdYs.rate<=rate)by(vm_compute;split;[reflexivity|discriminate]).
destruct r as[r|];[destruct r|];cbn[left]in X|-*;try nia;assert(B:room t<=room s)by nia;nia.
Qed.
Definition full:=over(trie_tops++trie_layers).
Definition paid_everywhere p n:Prop:=covered_starts(fun _ _ s0 k=>paid rate QG.entry_call(set_clock k s0)p n).
Definition tail_after:prog 64:=match YC5 with Seq _ b=>b|_=>panLang.Skip end.
Lemma tail_shape:YC5=Seq(While Yig YhW)tail_after.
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
Lemma quotes_checked:heap_quote rate full no_marks no_bodies tail_after=Some(tail_price-5) /\heap_quote rate full fill_marks no_bodies(Yh guestFn__node_rlp_fill)=Some fill_paid/\ heap_quote rate full no_marks fill_only(Yh guestFn_node_rlp)=Some rlp_paid/\heap_quote rate full no_marks rlp_only(Yh guestFn_node_hash)=Some hash_paid/\ heap_quote rate full no_marks hash_only(Yh guestFn_mpt_root)=Some root_paid/\tail_price=1+(4+(tail_price-5)) /\0<fill_paid/\0<rlp_paid/\0<hash_paid/\0<root_paid.
Proof. vm_compute;repeat split;reflexivity. Qed.
Lemma fill_regions:marked_regions fill_marks(Yh guestFn__node_rlp_fill)=[(YC5,tail_price)].
Proof. vm_compute;reflexivity. Qed.
Lemma no_regions p:marked_regions no_marks p=[].
Proof.
assert(N0:forall p q m,List.In(q,m)(marked_regions no_marks p) ->False).
{ fix rec 1;intros p0 q m In;destruct p0;cbn[marked_regions no_marks]in In;try exact In;try exact(rec _ _ _ In);try(apply in_app_or in In as[In|In];exact(rec _ _ _ In)).
destruct o as[[dst[[tag[key h]]|]]|];try exact In;exact(rec _ _ _ In). }
destruct(marked_regions no_marks p)as[|[q m]l]eqn:E;[reflexivity|destruct(N0 p q m);rewrite E;left;reflexivity].
Qed.
Lemma bodies_named:FLOOKUP Yi(strlit "node_rlp")=Some([(strlit "node",One)],(Yh guestFn_node_rlp,Comb[One;One])) /\ FLOOKUP Yi(strlit "node_hash")=Some([(strlit "node",One)],(Yh guestFn_node_hash,One)).
Proof. vm_compute;split;reflexivity. Qed.
Local Opaque full rate heap_quote fill_paid rlp_paid hash_paid root_paid tail_price.
Lemma one_body {F} root(start:state 64 F)g args q sh u:FLOOKUP Yi g=Some(args,(q,sh)) ->paid rate root start q u ->forall f ps p sh n s,FLOOKUP Yi f=Some(ps,(p,sh)) ->(if bool_decide(f=g)then Some u else None)=Some n ->reached root start p s ->mapped s ->pays rate s p n.
Proof.
intros D P f ps p sh' n s Df B R M;destruct(bool_decide(f=g))eqn:E;[|discriminate B];apply bool_decide_spec in E;subst f;injection B as<-.
rewrite D in Df;injection Df as _ ->_;exact(P s R M).
Qed.
Theorem root_heap_paid:paid_everywhere(Yh guestFn_mpt_root)root_paid.
Proof.
refine(Ya8 _ _ _(Yab _ _ trie_env_covered covered_walk_facts)).
intros input ctxt s0 k(Env&Map&Arena&Sites&Protect&Size);change(over(trie_tops++trie_layers))with full in Env.
set(start:=set_clock k s0)in*.
destruct quotes_checked as(Q0&Q1&Q2&Q3&Q4&Tp&_);destruct bodies_named as(D1&D2).
assert(None0:forall f ps p sh n s,FLOOKUP Yi f=Some(ps,(p,sh)) ->no_bodies f=Some n ->reached QG.entry_call start p s ->mapped s ->pays rate s p n)by(intros;discriminate).
assert(P0:paid rate QG.entry_call start YC5 tail_price).
{ intros s R M;destruct(YdOk start s Map Arena R)as(Ar&q&Packed);rewrite tail_shape in R|- *;rewrite Tp.
apply pays_seq;[apply use_larger;exact(walk_pays QG.entry_call start Protect Sites s q(reached_child _ _ _ _ _ _ R(seq_left_run _ _ _))M Ar Packed)|].
intros u E;refine(quote_marks rate QG.entry_call start full Env no_marks no_bodies None0 tail_after _ _ Q0 u(reached_child _ _ _ _ _ _ R(seq_right_run _ _ _ _ E))(YI _ _ _ _ E M)).
intros q0 m I0;rewrite no_regions in I0;destruct I0. }
assert(P1:paid rate QG.entry_call start(Yh guestFn__node_rlp_fill)fill_paid).
{ refine(quote_marks rate QG.entry_call start full Env fill_marks no_bodies None0 _ _ _ Q1).
intros q0 m I0;rewrite fill_regions in I0;destruct I0 as[I0|[]];injection I0 as<- <-;exact P0. }
assert(P2:paid rate QG.entry_call start(Yh guestFn_node_rlp)rlp_paid).
{ refine(quote_marks rate QG.entry_call start full Env no_marks fill_only(one_body _ _ _ _ _ _ _ Yb26 P1)_ _ _ Q2);intros q0 m I0;rewrite no_regions in I0;destruct I0. }
assert(P3:paid rate QG.entry_call start(Yh guestFn_node_hash)hash_paid).
{ refine(quote_marks rate QG.entry_call start full Env no_marks rlp_only(one_body _ _ _ _ _ _ _ D1 P2)_ _ _ Q3);intros q0 m I0;rewrite no_regions in I0;destruct I0. }
refine(quote_marks rate QG.entry_call start full Env no_marks hash_only(one_body _ _ _ _ _ _ _ D2 P3)_ _ _ Q4);intros q0 m I0;rewrite no_regions in I0;destruct I0.
Qed.
Print root_paid.
End Qdg3.
Module Qdg4.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map alist.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import asm.
Import Qns QaM QaN QJ QU QoM QN.
Import Ast.
Import QT QaN Qa3C.
Import list.
Import Qa6H QaZ QgX QaP QQ Qao Qay.
Import finite_map.
Import QN QT Qns QU QQ QJ Qao QaZ QaN QgX QoM QZH QaFs Qab Qay QaP.
Import FunctionalExtensionality.
Import QG.
Import QdJ2 QrN QbN Qa8 QbC QbM Qay Qpq Qm3 Qbx.
Import extra.
Open Scope N_scope.
Local Opaque evaluate Yi source_work.
  Definition go_key:=strlit "go".
Definition stepped(n:N) (o:option N):=match o with Some m=>Some(n+m)|None=>None end.
Definition larger(a b:option N):=match a,b with Some x,Some y=>Some(N.max x y)|_,_=>None end.
Definition joined(a b:option N):=match a,b with Some x,Some y=>Some(1+(x+y))|_,_=>None end.
Section Live.
Variable all:prog 64->option N.
Variable callee:mlstring->option N.
Fixpoint live(p:prog 64):option N:=if framed go_key p then Some 0 else match p with|Dec k _ e q=>if bool_decide(k=go_key)then None else stepped(1+operand_steps e)(live q) |Seq a b=>if framed go_key b then joined(live a)(all b)else if framed go_key a then joined(all a)(live b)else None|If g a b=>stepped(YA(If g a b))(larger(live a)(live b)) |DecCall k sh f args q=>if bool_decide(k=go_key)then None else match callee f,live q with Some a,Some b=>Some(YA(DecCall k sh f args q)+(a+b))|_,_=>None end|Assign l k e=>Some(YA(Assign l k e)) |_=>None end.
Context {F:Type} (root:prog 64) (start:state 64 F).
Hypothesis all_ok:forall p n,all p=Some n ->YbZ root start p n.
Hypothesis YYt:Yhi root start callee.
Definition live_at(s:state 64 F)p n:=forall t k,evaluate(p,s)=(None,t) ->~inactive go_key t ->source_work YA p s=Some k ->k<=n.
Lemma framed_dead p s n:framed go_key p=true ->inactive go_key s ->live_at s p n.
Proof. intros Fr Off t k E On _;exfalso;apply On;unfold inactive,Ya in*;rewrite(Ybg go_key p Fr _ _ _ E Logic.I);exact Off. Qed.
Lemma other_slot key v(s:state 64 F):bool_decide(key=go_key)=false ->inactive go_key s ->inactive go_key(set_var key v s).
Proof.
intros D Off;unfold inactive,Ya;cbn[set_var set_locals locals];refine(eq_trans(Y4u _ _ _ _ _)Off).
apply Bool.negb_true_iff,not_true_is_false;intro E;apply bool_decide_spec in E;symmetry in E;apply(proj2(bool_decide_spec _))in E;congruence.
Qed.
Lemma restored_off key(s u:state 64 F):bool_decide(key=go_key)=false ->inactive go_key u ->inactive go_key(set_locals(res_var(locals u)(key,FLOOKUP(locals s)key))u).
Proof.
intros D Off;unfold inactive,Ya;cbn[set_locals locals];rewrite FLOOKUP_pan_res_var_thm;destruct(decide _)as[E|_];[|exact Off].
symmetry in E;apply(proj2(bool_decide_spec _))in E;congruence.
Qed.
Theorem live_sound p:forall n s,live p=Some n ->reached root start p s ->mapped s ->inactive go_key s ->live_at s p n.
Proof.
induction p;intros n st Q At M Off;cbn[live]in Q;lazymatch type of Q with(if ?b then _ else _)=_=>destruct b eqn:Fr end;try solve[apply framed_dead;assumption];try discriminate Q.
-   destruct(bool_decide _)eqn:Kd in Q;[discriminate Q|]. destruct(live p)as[y|]eqn:L;[|discriminate Q];injection Q as<-.
intros t k E On W.
rewrite YaO in W;cbn[work_layer]in W;rewrite evaluate_eqn in E;cbn[evaluate_body]in E.
destruct(eval st e)as[v|]eqn:V;[|discriminate E];destruct(bool_decide _)eqn:Sh in E,W;[|discriminate E].
destruct(evaluate(p,set_locals(locals st|+(m,v))st))as[res u]eqn:R;injection E as -> <-.
rewrite<-YaO in W;change(set_locals(locals st|+(m,v))st)with(set_var m v st)in*.
destruct(Yaz YA p(set_var m v st))as[j J];rewrite J in W;injection W as<-.
assert(Sub:j<=y).
{ refine(IHp y(set_var m v st)eq_refl _ M _ u j R _ J).
- refine(reached_child _ _ _ _ _ _ At(dec_run _ _ _ _ _ _ V _));exact(proj1(bool_decide_spec _)Sh).
- exact(other_slot _ _ _ Kd Off).
- exact(fun Z=>On(restored_off _ _ _ Kd Z)). }
change((1+operand_steps e)+j<=(1+operand_steps e)+y);lia.
-   injection Q as<-;intros t k _ _ W;rewrite YaO in W;cbn[work_layer]in W;injection W as<-;lia.
-   intros t k E On W;destruct(Ya5 _ _ _ _ E)as(u&A&B).
rewrite YaO in W;cbn[work_layer]in W;rewrite A in W;rewrite<-?YaO in W.
destruct(Yaz YA p1 st)as[i I];destruct(Yaz YA p2 u)as[j J];rewrite I,J in W;injection W as<-.
pose proof(reached_child _ _ _ _ _ _ At(seq_left_run p1 p2 st))as At1.
pose proof(reached_child _ _ _ _ _ _ At(seq_right_run p1 p2 st u A))as At2.
pose proof(YI _ _ _ _ A M)as Mu.
change(YA(Seq p1 p2))with 1;change(1+(i+j)<=n).
destruct(framed go_key p2)eqn:F2.
+destruct(live p1)as[x|]eqn:L1;[|discriminate Q];destruct(all p2)as[y|]eqn:L2;[|discriminate Q];injection Q as<-.
assert(Sub:i<=x).
{ refine(IHp1 x st eq_refl At1 M Off u i A _ I);intro Z;apply On;unfold inactive,Ya in*.
rewrite(Ybg go_key p2 F2 _ _ _ B Logic.I);exact Z. }
pose proof(all_ok p2 y L2 u _ _ j At2 Mu B ltac:(discriminate)J);change(1+(i+j)<=1+(x+y));lia.
+destruct(framed go_key p1)eqn:F1;[|discriminate Q].
destruct(all p1)as[x|]eqn:L1;[|discriminate Q];destruct(live p2)as[y|]eqn:L2;[|discriminate Q];injection Q as<-.
pose proof(all_ok p1 x L1 st _ _ i At1 M A ltac:(discriminate)I).
assert(Sub:j<=y).
{ refine(IHp2 y u eq_refl At2 Mu _ t j B On J);unfold inactive,Ya in*.
rewrite(Ybg go_key p1 F1 _ _ _ A Logic.I);exact Off. }
change(1+(i+j)<=1+(x+y));lia.
-   destruct(live p1)as[x|]eqn:L1;[|discriminate Q];destruct(live p2)as[y|]eqn:L2;[|discriminate Q];injection Q as<-.
intros t k E On W;rewrite YaO in W;cbn[work_layer]in W;rewrite evaluate_eqn in E;cbn[evaluate_body]in E.
destruct(eval st e)as[[[w]|?|? ?]|]eqn:V;try discriminate E.
pose proof(reached_child _ _ _ _ _ _ At(branch_run e p1 p2 st w V))as Child.
destruct(negb _);rewrite<-YaO in W;match type of E with evaluate(?q,_)=_=>destruct(Yaz YA q st)as[j J];rewrite J in W;injection W as<- end;first[pose proof(IHp1 x st eq_refl Child M Off t j E On J)|pose proof(IHp2 y st eq_refl Child M Off t j E On J)];lia.
-   destruct(bool_decide _)eqn:Kd in Q;[discriminate Q|].
destruct(callee m0)as[x|]eqn:L1;[|discriminate Q];destruct(live p)as[y|]eqn:L2;[|discriminate Q];injection Q as<-.
intros t k E On W;rewrite YaO in W;cbn[work_layer]in W;unfold YgK in W;rewrite evaluate_eqn in E;cbn[evaluate_body]in E.
destruct(OPT_MMAP _ _)as[vs|]eqn:Args;[|discriminate E];unfold lookup_code in W,E;rewrite(proj1 M)in W,E.
destruct(FLOOKUP Yi m0)as[[ps[body ret]]|]eqn:D;[|discriminate E];destruct(andb _ _)eqn:Ok in E,W;[|discriminate E].
destruct(clock st=?0)eqn:Clock;[discriminate E|];rewrite ?fix_clock_evaluate in E.
lazymatch type of W with context[evaluate(?b,?entry)]=>destruct(evaluate(b,entry))as[res u]eqn:R;destruct(Yaz YA b entry)as[i I];rewrite I in W;assert(Enter:QJ.entry_call st m0 l b(FEMPTY|++list.ZIP(map fst ps,vs))ret)by(exists vs;split;[exact Args|split;[unfold lookup_code;rewrite(proj1 M),D,Ok;reflexivity|apply N.eqb_neq;exact Clock]]);pose proof(reached_child _ _ _ _ _ _ At(bound_run _ _ _ _ _ _ _ _ _ Enter))as AtB end.
destruct res as[res|];[destruct res|];try discriminate E;cbn beta iota in W.
lazymatch type of W with context[if ?test then _ else _]=>destruct test eqn:Shapes in E,W end;[|discriminate E].
pose proof(YYt _ _ _ _ _ D L1 _ _ _ i AtB M R ltac:(discriminate)I)as Body.
apply Bool.andb_true_iff in Shapes as(S1&S2);apply bool_decide_spec in S1,S2.
match type of W with context[source_work _ p ?entry]=>destruct(Yaz YA p entry)as[j J];rewrite J in W;destruct(evaluate(p,entry))as[o fin]eqn:T end.
injection E as -> <-;injection W as<-.
assert(Sub:j<=y).
{ refine(IHp y _ eq_refl(reached_child _ _ _ _ _ _ At(continuation_run _ _ _ _ _ _ _ _ _ _ _ Enter R S1 S2)) (YI _ _ _ _ R M)_ fin j T _ J).
- exact(other_slot _ _ _ Kd Off).
- exact(fun Z=>On(restored_off _ _ _ Kd Z)). }
lia.
Qed.
End Live.
  Definition helpers:=List.map strlit["nibbles_concat";"_delete_ext_finish";"node_new_branch";"_create_branch_from_two_leaves";"_split_extension"].
Definition fast_table:=List.fold_left YQm helpers(Yb0u|+ (strlit "memcpy",QdVN.copy) |+ (strlit "memzero",QdVN.zero)).
Definition insert_base_table:=fast_table|+ (strlit "common_prefix_length",YkP2) |+ (strlit "memeq",YhwS).
Definition insert_row_table:=YQm insert_base_table(strlit "_insert_into_leaf").
Definition row_callee:=YaI insert_row_table.
Definition row_all:=normal_quote_using(fun _ _=>None)row_callee.
Definition last_row:=Eval vm_compute in match row_all Ydi with Some n=>n|None=>0 end.
Lemma last_row_checked:row_all Ydi=Some last_row.
Proof. vm_compute;reflexivity. Qed.
Fixpoint live_row(p:prog 64):option N:=match p with|Dec k _ e q=>if bool_decide(k=go_key)then None else stepped(1+operand_steps e)(live_row q) |Seq(Assign Local k(panLang.Const w))q=>if bool_decide(k=go_key) &&bool_decide(w=n2w 0)then match live row_all row_callee q with Some n=>Some(1+(2+n))|None=>None end else None|_=>None end.
Definition next_row:=Eval vm_compute in match live_row Ydi with Some n=>n|None=>0 end.
Print next_row. Print last_row.
Lemma next_row_checked:live_row Ydi=Some next_row.
Proof. vm_compute;reflexivity. Qed.
Local Opaque insert_row_table YaI row_callee row_all.
Section Row.
Context {F:Type} (start:state 64 F).
Let root:=QG.entry_call.
Hypothesis M0:mapped start.
Hypothesis B0:base_addr start=n2w 2701131776.
Local Transparent insert_row_table row_callee row_all.
Lemma YlPV:Yhi root start(YaI fast_table).
Proof.
unfold fast_table,helpers;cbn[List.map List.fold_left];do 5 apply Yary.
assert(C:exists ps sh,FLOOKUP Yi(strlit "memcpy")=Some(ps,(Yh guestFn_memcpy,sh)))by(do 2 eexists;vm_compute;reflexivity).
assert(Z:exists ps sh,FLOOKUP Yi(strlit "memzero")=Some(ps,(Yh guestFn_memzero,sh)))by(do 2 eexists;vm_compute;reflexivity).
destruct C as(ps&sh&C);destruct Z as(qs&th&Z).
refine(YXE root start _ _ _ _ _ _(YXE root start _ _ _ _ _ _(Yb12 root start)C _)Z _).
- exact(Ydr root start _ _(QdVN.YZS _ _ _ _ C)).
- exact(Ydr root start _ _(QdVN.zero_bound _ _ _ _ Z)).
Qed.
Theorem insert_row_env:Yhi root start row_callee.
Proof.
unfold row_callee,insert_row_table;apply Yary;unfold insert_base_table.
refine(YXE root start _ _ _ _ _ _(YXE root start _ _ _ _ _ _ YlPV prefix_decl _)YhwR _).
- exact(YkP3 start M0 B0).
- exact(Ydr root start _ _ Ya5A).
Qed.
Lemma row_all_ok p n:row_all p=Some n ->YbZ root start p n.
Proof.
refine(YUL root start(fun _ _=>None)row_callee insert_row_env p n _).
revert p;fix IH 1;intro p;destruct p;cbn[reached_loops];try exact I;try solve[apply IH|split;apply IH|intros ? Bad;discriminate Bad].
destruct o as[[dst[[tag[var h]]|]]|];try exact I;apply IH.
Qed.
Local Opaque insert_row_table row_callee row_all.
Lemma live_row_sound p:forall n s,live_row p=Some n ->reached root start p s ->mapped s ->live_at s p n.
Proof.
induction p;intros n st Q At M;cbn[live_row]in Q;try discriminate Q.
- destruct(bool_decide _)eqn:Kd in Q;[discriminate Q|]. destruct(live_row p)as[y|]eqn:L;[|discriminate Q];injection Q as<-.
intros t k E On W.
rewrite YaO in W;cbn[work_layer]in W;rewrite evaluate_eqn in E;cbn[evaluate_body]in E.
destruct(eval st e)as[v|]eqn:V;[|discriminate E];destruct(bool_decide _)eqn:Sh in E,W;[|discriminate E].
destruct(evaluate(p,set_locals(locals st|+(m,v))st))as[res u]eqn:R;injection E as -> <-.
rewrite<-YaO in W;change(set_locals(locals st|+(m,v))st)with(set_var m v st)in*.
destruct(Yaz YA p(set_var m v st))as[j J];rewrite J in W;injection W as<-.
assert(Sub:j<=y).
{ refine(IHp y(set_var m v st)eq_refl _ M u j R _ J).
- refine(reached_child _ _ _ _ _ _ At(dec_run _ _ _ _ _ _ V _));exact(proj1(bool_decide_spec _)Sh).
- exact(fun Z=>On(restored_off _ _ _ Kd Z)). }
change((1+operand_steps e)+j<=(1+operand_steps e)+y);lia.
- destruct p1;try discriminate Q;match type of Q with context[match ?l with Local=>_|Global=>_ end]=>destruct l;try discriminate Q end;match type of Q with context[match ?x with panLang.Const _=>_|_=>_ end]=>destruct x;try discriminate Q end.
lazymatch type of Q with(if bool_decide(?k=_) &&bool_decide(?w=_)then _ else _)=_=>set(key:=k)in*;set(word:=w)in*end.
destruct(bool_decide(key=go_key) &&bool_decide(word=n2w 0))%bool eqn:Off;[|discriminate Q].
apply Bool.andb_true_iff in Off as[O1 O2];apply bool_decide_spec in O1,O2;clearbody key word;subst key word.
destruct(live row_all row_callee p2)as[y|]eqn:L;[|discriminate Q];injection Q as<-.
intros t k E On W;destruct(Ya5 _ _ _ _ E)as(u&A&B).
rewrite YaO in W;cbn[work_layer]in W;rewrite A in W;rewrite<-?YaO in W.
destruct(Yaz YA p2 u)as[j J];rewrite J in W;injection W as<-.
pose proof(reached_child _ _ _ _ _ _ At(seq_right_run _ p2 st u A))as At2.
pose proof(YI _ _ _ _ A M)as Mu.
assert(Off:inactive go_key u).
{ destruct(Yc5 _ _ _ _ A)as(v&V& ->);injection V as<-;unfold inactive,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity. }
pose proof(live_sound row_all row_callee root start row_all_ok insert_row_env p2 y u L At2 Mu Off t j B On J)as Sub.
change(1+(2+j)<=1+(2+y));lia.
Qed.
Theorem next_row_price s:reached root start Ydi s ->mapped s ->live_at s Ydi next_row.
Proof. exact(live_row_sound Ydi next_row s next_row_checked). Qed.
Theorem last_row_price:YbZ root start Ydi last_row.
Proof. exact(row_all_ok Ydi last_row last_row_checked). Qed.
End Row.
End Qdg4.
Module Qdg5.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map alist.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import asm.
Import QaM QJ QU QN.
Import Ast.
Import QT Qda Qa3C.
Import list.
Import Qa6G QaP QQ Qao Qay.
Import finite_map.
Import QN QT QU QbT QQ QJ Qao QZH QaFs Qab Qay QaP.
Import FunctionalExtensionality.
Import Qu6 Qir Qa8 QdJ1 QbM Qay.
Import extra.
Open Scope N_scope.
Local Opaque evaluate Yi source_work.
  Import QdJ2.
Theorem YlPW {F} bound(s:state 64 F)al bl:mapped s ->Ya s(strlit "al")al ->Ya s(strlit "bl")bl ->w2n al<=bound ->QbT.Ybq s(Yh guestFn_common_prefix_length) (21+(4+prefix_round)*bound).
Proof.
intros M Al Bl Small;rewrite YkOz.
assert(Bound:QbT.Ybq s(DecCall(strlit "n")One(strlit "min") [Var Local(strlit "al");Var Local(strlit "bl")] (Dec(strlit "i")One(panLang.Const(n2w 0)) (Seq(While Yb1I Yb1J) (panLang.Return(Var Local(strlit "n")))))) (YA(Yh guestFn_common_prefix_length)
+(9+((1+operand_steps(panLang.Const(n2w 0:word 64)))+(1+((4+(4+prefix_round)*bound)+(1+operand_steps(Var Local(strlit "n"):exp 64)))))))).
{ apply(YkOx(strlit "n")One(strlit "min")_ _ _ _ s[ValWord al;ValWord bl]);[cbn[extra.OPT_MMAP eval];rewrite Al,Bl;reflexivity|].
intros p ls rt Look;unfold lookup_code in Look;rewrite(proj1 M),Yb1N in Look;destruct(_&&_)%bool in Look;[injection Look as<- <- <-|discriminate Look].
split.
- intros r t k E NT W;exact(YdY(F:=F)(fun _=>None)ltac:(intros f ps p sh n _ Q;discriminate Q)_ _ YkOy _ r t k(M:mapped(set_locals _(dec_clock s)))E NT W).
- intros v u Run;lazymatch type of Run with evaluate(_,?en)=_=>assert(En:Ya en(strlit "a")al/\Ya en(strlit "b")bl)by(split;unfold Ya;cbn[set_locals locals list.ZIP list.MAP List.map];rewrite FLOOKUP_FUPDATE_LIST;reflexivity)end.
pose proof(eq_trans(eq_sym Run)(Yadk _ al bl(proj1 En)(proj2 En)))as Same;injection Same as -> ->.
apply YaPX;intros z[= <-]_.
apply Yxw.
+apply(prefix_scan_work bound _(YSh true al bl)).
*exact M.
*unfold Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity.
*unfold Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;reflexivity.
*unfold YSh;destruct(N.ltb_spec(w2n al)(w2n bl));lia.
+intros w _ r t k _ _ W;rewrite YaO in W;cbn[work_layer]in W;injection W as<-;vm_compute;discriminate. }
intros r t k E NT W;refine(N.le_trans _ _ _(Bound r t k E NT W)_).
assert(A1:YA(Yh guestFn_common_prefix_length)<=3)by(vm_compute;discriminate).
assert(A2:operand_steps(panLang.Const(n2w 0:word 64))<=1)by(vm_compute;discriminate).
assert(A3:operand_steps(Var Local(strlit "n"):exp 64)<=1)by(vm_compute;discriminate).
set(x:=(4+prefix_round)*bound);lia.
Qed.
End Qdg5.
Module Qdg6.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map alist.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import asm.
Import QaM QaC QJ QU QoM QN.
Import Ast.
Import QT Qa3C.
Import list.
Import Qa6H QgX Qa6I QaP Qbg Qa6J Quu QQ Qa6N Qay.
Import finite_map.
Import QN QT Qa6J QU QQ QJ QgX Qa6I QaC QoM QZH QaFs Qab Qay QaP.
Import FunctionalExtensionality.
Import QG.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QbM Qdg5 QdKC.
Local Opaque source_work.
Import QdZQ.
Lemma prefix_zero {F}(s u:state 64 F)pc ls rt val seg key level klen:mapped s ->Ya s(strlit "seg")seg ->Ya s(strlit "sl")(n2w 0) ->Ya s(strlit "key")key ->Ya s(strlit "level")level ->Ya s(strlit "klen")klen ->QJ.entry_call s(strlit "common_prefix_length")Yb1P pc ls rt ->evaluate(pc,set_locals ls(dec_clock s))=(Some(panSem.Return val),u) ->bill(set_locals ls(dec_clock s))pc<=21.
Proof.
intros M Seg Sl Key Level Len(vs&Args&L&Clock)Run.
unfold Yb1P in Args;cbn[extra.OPT_MMAP eval]in Args;rewrite Seg,Sl,Key,Level,Len in Args.
change(Some[ValWord seg;ValWord(n2w 0);ValWord(key+(level+n2w 0))%w;ValWord(klen-level)%w]=Some vs)in Args.
rewrite(proj1 WORD_ADD_0)in Args;injection Args as<-.
unfold lookup_code in L;rewrite(proj1 M),prefix_decl in L;destruct(_&&_)%bool in L;[injection L as<- <- <-|discriminate].
lazymatch type of Run with evaluate(_,?st)=_=>set(en:=st)in*end.
refine(YlPW 0 en(n2w 0)(klen-level)%w M _ _(N.le_refl _)_ _ _ Run ltac:(discriminate)(billed _ _)).
all:unfold en,Ya;cbn[set_locals locals ZIP MAP List.map];rewrite FLOOKUP_FUPDATE_LIST;reflexivity.
Qed.
Theorem narrow_extension {F}(s t:state 64 F)level:mapped s ->Ya s(strlit "level")level ->inactive(strlit "go")s ->evaluate(Yb1S,s)=(None,t) ->Y3U t \/(empty_step s t/\ bill s Yb1S<=65).
Proof.
intros M Level Off E;pose proof(proj1 M)as Code.
destruct(classical_dec(Yb1t s))as[Pos|Zero];[left;exact(Yb1w s t Code Pos E(or_introl Off))|].
destruct(Yd3 _ _ _ _ _ _ E)as(x&u&Read&B& ->).
destruct(Yb1u s 32 x Read)as(node&seg&Node&Seg& ->).
set(a:=set_var(strlit "seg")(ValWord seg)s)in*.
assert(Na:Ya a(strlit "node")node)by(unfold a,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact Node).
destruct(Yd3 _ _ _ _ _ _ B)as(y&v&Read2&Call& ->).
destruct(memory s(node+n2w 40)%w)as[sl]eqn:Len;pose proof(YxK a node 40 sl y Na Len Read2)as Vy;subst y.
assert(Z:sl=n2w 0).
{ destruct(classical_dec(sl=n2w 0))as[Yes|No];[exact Yes|exfalso;apply Zero;intros node' len N' M'].
unfold Ya in N',Node;rewrite Node in N';injection N' as<-;rewrite Len in M';injection M' as<-.
destruct(N.eq_dec(w2n sl)0)as[W|W];[|lia];exfalso;apply No;rewrite<-(n2w_w2n sl),W;reflexivity. }
subst sl;set(b:=set_var(strlit "sl")(ValWord(n2w 0))a)in*.
pose proof(YHU _ _ _ _ _ b v Call)as Clock.
destruct(Yhn _ _ _ _ _ _ _ Call)as(vs&pc&ls&rt&val&z&done0&Args&Look&Run&Tail& ->).
assert(S:Ya b(strlit "seg")seg)by(unfold b,a,Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;reflexivity).
assert(L:Ya b(strlit "sl")(n2w 0))by apply YaS.
destruct(Yb1v b vs seg _ S L Args)as(key&lv&klen&K&Lv&Kl).
assert(Site:QJ.entry_call b(strlit "common_prefix_length")Yb1P pc ls rt).
{ exists vs;auto. }
destruct(Yb1Q b z pc ls rt val seg _ key lv klen Code S L K Lv Kl Site Run)as(w& -> &Small&_).
assert(W:w=n2w 0).
{ change(w2n(n2w 0:word 64))with 0 in Small;rewrite<-(n2w_w2n w);f_equal;lia. }
subst w;set(after:=set_var(strlit "pl")(ValWord(n2w 0))(set_locals(locals b)z))in*.
assert(Has:Ya after(strlit "pl")(n2w 0) /\Ya after(strlit "sl")(n2w 0) /\Ya after(strlit "level")level/\Ya after(strlit "node")node).
{ unfold after,b,a,Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;auto. }
destruct Has as(Pl&Sl&Current&Nd).
pose proof(Yb1Y after _ _ _ _ Pl Sl)as Guard.
rewrite(proj2(bool_decide_spec(n2w 0=n2w 0))eq_refl)in Guard.
rewrite(Yrw _ _ _ _ Guard)in Tail.
destruct(Yka4 after done0 node level Nd Current Pl Tail)as[Nl Ns].
right;split.
2:{ pose proof(prefix_zero b z pc ls rt _ seg key lv klen M S L K Lv Kl Site Run)as Price.
eapply N.le_trans;[eapply YlD0;exact Read|].
apply N.le_trans with(5+60);[apply N.add_le_mono;[vm_compute;discriminate|]|exact(N.le_refl _)].
eapply N.le_trans;[eapply YlD0;exact Read2|].
apply N.le_trans with(5+55);[apply N.add_le_mono;[vm_compute;discriminate|]|exact(N.le_refl _)].
eapply N.le_trans;[eapply YlD2;[exact Args|exact Look|exact Run]|].
eapply N.le_trans with(9+(21+25));[apply N.add_le_mono;[vm_compute;discriminate|apply N.add_le_mono;[exact Price|]]|exact(N.le_refl _)].
rewrite(YlD1 _ _ _ _ _ Guard).
eapply N.le_trans with(4+21);[apply N.add_le_mono;[vm_compute;discriminate|]|exact(N.le_refl _)].
assert(Ma:mapped after)by exact(YI _(set_locals ls(dec_clock b))_ _ Run M).
eapply N.le_trans;[eapply YlD4;[exact Ma|exact Tail|vm_compute;reflexivity]|vm_compute;discriminate]. }
exists node,level;split;[exact Node|split;[exact Level|]].
split;repeat(eapply YcJ;[discriminate|]);assumption.
Qed.
End Qdg6.
Module Qdg7.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map alist.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import asm.
Import QaM QaN QaC QJ Qf6 QU QoM QN.
Import Ast.
Import QT QaN Qa3C.
Import list.
Import Qa6E QgX QaP Qa6J Qa6K QQ Qay.
Import finite_map.
Import QN QT Qa6J QU QQ QJ Qf6 Qa6E QaN QgX QaC QoM QI2 QZH QaFs Qab Qay QaP.
Import FunctionalExtensionality.
Import QaKE.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QbM QdKC.
Local Opaque source_work.
Import QdZQ Qdg6.
Theorem narrow_choice {F}(s t:state 64 F)level:mapped s ->Ya s(strlit "level")level ->inactive(strlit "go")s ->evaluate(Yqt,s)=(None,t) ->Y3U t \/(empty_step s t/\ bill s Yqt<=117).
Proof.
intros M Level Off E;pose proof(proj1 M)as Code.
assert(Keep:forall p(u v:state 64 F),framed(strlit "go")p=true ->inactive(strlit "go")u ->evaluate(p,u)=(None,v) ->inactive(strlit "go")v).
{ intros p u v Fr O R;unfold inactive,Ya in*;rewrite(Ybg(strlit "go")p Fr u v None R I);exact O. }
let p:=eval hnf in Yqt in change(evaluate(p,s)=(None,t))in E.
destruct(YcCx s t E)as(node&N).
pose proof(branch_guard s _ node(n2w 0)N)as Guard;destruct(bool_decide(node=n2w 0))eqn:Null.
- rewrite(Yrw _ _ _ _ Guard)in E;left;left;eapply Keep;[|exact Off|exact E];reflexivity.
- rewrite(Ynk _ _ _ _ Guard)in E;destruct(Yd3 _ _ _ _ _ _ E)as(val&fin&Read&Run& ->).
set(entry:=set_var(strlit "k")val s)in*;destruct(Ypv _ _ _ _ Run)as(u&Check&Tail).
pose proof(YIy _ _ entry u Code Check)as ->;destruct(Ypv _ _ _ _ Tail)as(z&Inval&Choose).
assert(En:Ya entry(strlit "node")node)by(unfold entry,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact N).
destruct(Ybiu entry z node Code En Inval)as[Loc _].
assert(Same:forall k,k<>strlit "k" ->FLOOKUP(locals z)k=FLOOKUP(locals s)k).
{ intros k D;rewrite Loc;unfold entry;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide _);congruence. }
assert(Cz:code z=Yi)by exact(eq_trans(evaluate_code_invariant _ _ _ _ Inval)Code).
assert(Oz:inactive(strlit "go")z)by(unfold inactive,Ya;rewrite Same by discriminate;exact Off).
assert(Lz:Ya z(strlit "level")level)by(unfold Ya;rewrite Same by discriminate;exact Level).
assert(Mz:mapped z)by exact(YI _ entry _ _ Inval M).
lazymatch type of Choose with evaluate(?q,_)=_=>set(actions:=q)in*end.
assert(Step:Y3U fin \/(empty_step z fin/\ bill z actions<=73)).
{ pose proof Choose as Split1;unfold actions in Split1;rewrite evaluate_eqn in Split1;cbn[evaluate_body]in Split1.
destruct(eval z _)as[[[w]| |]|]eqn:G1 in Split1;try discriminate Split1;destruct(negb _)eqn:B1 in Split1.
- left;left;eapply Keep;[|exact Oz|exact Split1];reflexivity.
- pose proof Split1 as Split2;rewrite evaluate_eqn in Split2;cbn[evaluate_body]in Split2.
destruct(eval z _)as[[[w2]| |]|]eqn:G2 in Split2;try discriminate Split2;destruct(negb _)eqn:B2 in Split2.
+destruct(narrow_extension z fin level Mz Lz Oz Split2)as[P|[F0 Cost]];[left;exact P|right;split;[exact F0|]].
unfold actions;rewrite(YlD1 _ _ _ _ _ G1),B1,(YlD1 _ _ _ _ _ G2),B2.
eapply N.le_trans with(4+(4+65));[apply N.add_le_mono;[vm_compute;discriminate|apply N.add_le_mono;[vm_compute;discriminate|exact Cost]]|exact(N.le_refl _)].
+left;exact(Yb1i z fin Split2(or_introl Oz)). }
destruct Step as[P|[(n&l&Nz&Lv&Nl&Ns)Price]].
+left;exact(Yb1e(strlit "k")s fin eq_refl P).
+right;split.
2:{ let p:=eval hnf in Yqt in change(bill s p<=117).
rewrite(YlD1 _ _ _ _ _ Guard).
eapply N.le_trans with(4+113);[apply N.add_le_mono;[vm_compute;discriminate|]|exact(N.le_refl _)].
eapply N.le_trans;[eapply YlD0;exact Read|].
eapply N.le_trans with(5+(1+107));[apply N.add_le_mono;[vm_compute;discriminate|]|exact(N.le_refl _)].
fold entry;rewrite(YlCz _ _ _ _ Check),(YlCz _ _ _ _ Inval).
apply N.add_le_mono_l.
eapply N.le_trans with(11+(1+(22+73)));[apply N.add_le_mono;[|apply N.add_le_mono_l,N.add_le_mono;[|exact Price]]|exact(N.le_refl _)].
- eapply N.le_trans;[eapply YlD4;[exact M|exact Check|vm_compute;reflexivity]|vm_compute;discriminate].
- eapply N.le_trans;[eapply YlD4;[exact M|exact Inval|vm_compute;reflexivity]|vm_compute;discriminate]. }
exists n,l;unfold Ya in Nz,Lv;rewrite Same in Nz,Lv by discriminate.
split;[exact Nz|split;[exact Lv|split;(eapply YcJ;[discriminate|assumption])]].
Qed.
End Qdg7.
Module Qdg8.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map alist.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import asm.
Import Qns QaM QaN QaC QJ Qf6 QYC QU QoM QN.
Import Ast.
Import QT QaN Qa3C.
Import list.
Import Qa6E Qa6F QgX QaP Qbg Qa6J QQ Qa6L Qay.
Import finite_map.
Import QN QT Qns Qa6J QU QQ QJ Qf6 Qa6F Qa6E QaN QgX QaFj QYC QaC QoM QZH QaFs Qab Qay QaP.
Import FunctionalExtensionality.
Import QbC.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QbM.
Local Opaque source_work.
Import QdZQ Qdg7.
Theorem narrow_row {F}(s t:state 64 F)level:mapped s ->Ya s(strlit "level")level ->evaluate(Ydi,s)=(None,t) ->~inactive(strlit "go")t -> (Yp6 t "level"<Yp6 s "level" \/ (bill s Ydi<=145/\ exists node,Ya s(strlit "node")node/\Ya t(strlit "level")level/\Ya t(strlit "slot")(node+n2w 48)%w)) /\ (forall slot,Ya s(strlit "slot")slot ->slot<>n2w 0 ->FLOOKUP(locals t)(strlit "result")=FLOOKUP(locals s)(strlit "result")).
Proof.
intros M Level Run On;pose proof(proj1 M)as Code.
destruct(Yd3 _ _ _ _ _ _ Run)as(x1&u1&R1&Run1& ->).
destruct(Yd3 _ _ _ _ _ _ Run1)as(x2&u2&R2&Run2& ->).
destruct(Yd3 _ _ _ _ _ _ Run2)as(x3&u3&R3&Run3& ->).
destruct(Yd3 _ _ _ _ _ _ Run3)as(x4&u4&R4&Run4& ->).
lazymatch type of Run4 with evaluate(_,?st)=_=>set(entry:=st)in*end.
destruct(Ypv _ _ _ _ Run4)as(v&Reset&Rest).
destruct(Ypv _ _ _ _ Rest)as(z&Choose&Last).
pose proof Reset as Reset0;destruct(Yc5 _ _ _ _ Reset)as(zero& [= <-] & ->).
set(mid:=set_var(strlit "go")(ValWord(n2w 0))entry)in*.
assert(Keep:forall k,~List.In k(map strlit["r";"next_node";"next_slot";"next_level";"go"]) ->FLOOKUP(locals mid)k=FLOOKUP(locals s)k).
{ intros k Out;cbn in Out;unfold mid,entry;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;repeat(destruct(decide _);[exfalso;subst;tauto|]);reflexivity. }
assert(Out:forall k,~List.In k(map strlit["r";"next_node";"next_slot";"next_level"]) ->FLOOKUP(locals(YcX s(YcX(set_var(strlit "r")x1 s)(YcX(set_var(strlit "next_node")x2(set_var(strlit "r")x1 s))(YcX(set_var(strlit "next_slot")x3(set_var(strlit "next_node")x2(set_var(strlit "r")x1 s)))u4(strlit "next_level"))(strlit "next_slot"))(strlit "next_node"))(strlit "r")))k=FLOOKUP(locals u4)k).
{ intros k O;cbn in O;rewrite !Yb18 by(intros<-;tauto);reflexivity. }
assert(Lm:Ya mid(strlit "level")level)by(unfold Ya;rewrite Keep by(cbn;intuition discriminate);exact Level).
assert(Om:inactive(strlit "go")mid)by(unfold inactive,mid;apply YaS).
assert(Go:~inactive(strlit "go")u4).
{ intro O;apply On;unfold inactive,Ya in*;rewrite Out by(cbn;intuition discriminate);exact O. }
pose proof(narrow_choice mid z level M Lm Om Choose)as Step.
change(evaluate(YUl,z)=(None,u4))in Last.
pose proof Last as Tail;rewrite insertion_tail_shape in Tail;destruct(Ypv _ _ _ _ Tail)as(w&Parent&Rotate).
split.
- destruct Step as[Fall|[(node&lv&Nm&Lv&Nl&Ns)Price]].
+destruct(Yb1n z u4 Fall Last)as[O|Less];[contradiction|left].
rewrite(remaining_frame u4 _ "level")by(apply Out;cbn;intuition discriminate).
assert(Sz:Yp6 z "level"=Yp6 s "level").
{ apply remaining_frame;[rewrite(Ybg(strlit "klen")Yqt eq_refl mid z None Choose I)|rewrite(Ybg(strlit "level")Yqt eq_refl mid z None Choose I)];apply Keep;cbn;intuition discriminate. }
rewrite<-Sz;exact Less.
+right;split.
{ eapply N.le_trans;[eapply YlD0;exact R1|].
eapply N.le_trans with(2+143);[apply N.add_le_mono;[exact(N.le_refl _)|]|exact(N.le_refl _)].
eapply N.le_trans;[eapply YlD0;exact R2|].
eapply N.le_trans with(2+141);[apply N.add_le_mono;[exact(N.le_refl _)|]|exact(N.le_refl _)].
eapply N.le_trans;[eapply YlD0;exact R3|].
eapply N.le_trans with(2+139);[apply N.add_le_mono;[exact(N.le_refl _)|]|exact(N.le_refl _)].
eapply N.le_trans;[eapply YlD0;exact R4|].
eapply N.le_trans with(2+137);[apply N.add_le_mono;[exact(N.le_refl _)|]|exact(N.le_refl _)].
fold entry;rewrite(YlCz _ _ _ _ Reset0);fold mid;rewrite(YlCz _ _ _ _ Choose).
eapply N.le_trans with(1+(2+(1+(117+16))));[|exact(N.le_refl _)].
apply N.add_le_mono_l,N.add_le_mono.
- unfold bill;rewrite YaO;exact(N.le_refl _).
- apply N.add_le_mono_l,N.add_le_mono;[exact Price|].
assert(Mz:mapped z)by exact(YI _ mid _ _ Choose M).
eapply N.le_trans;[eapply YlD4;[exact Mz|exact Last|vm_compute;reflexivity]|vm_compute;discriminate]. }
exists node.
assert(Lv':lv=level)by(unfold Ya in*;rewrite Lm in Lv;injection Lv as EqL;exact(eq_sym EqL));subst lv.
split;[unfold Ya in*;rewrite Keep in Nm by(cbn;intuition discriminate);exact Nm|].
assert(Nw:Ya w(strlit "next_level")level/\Ya w(strlit "next_slot")(node+n2w 48)%w).
{ unfold Ya;rewrite(Ybg(strlit "next_level")Y02 eq_refl z w None Parent I),(Ybg(strlit "next_slot")Y02 eq_refl z w None Parent I);exact(conj Nl Ns). }
destruct(Ypv _ _ _ _ Rotate)as(a&A&Ra);destruct(Ypv _ _ _ _ Ra)as(b&B&C).
destruct(Yc5 _ _ _ _ A)as(va&Va& ->);destruct(Yc5 _ _ _ _ B)as(vb&Vb& ->);destruct(Yc5 _ _ _ _ C)as(vc&Vc& ->).
destruct Nw as[Nw1 Nw2];unfold Ya in Nw1,Nw2;cbn[eval set_var set_locals locals]in Vb,Vc.
rewrite !FLOOKUP_UPDATE in Vb,Vc;cbn in Vb,Vc;rewrite Nw2 in Vb;rewrite Nw1 in Vc;injection Vb as<-;injection Vc as<-.
split;unfold Ya;rewrite Out by(cbn;intuition discriminate);cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;reflexivity.
- intros slot Sl Nz;rewrite Out by(cbn;intuition discriminate).
rewrite(Ybg(strlit "result")Y6w eq_refl w u4 None Rotate I).
assert(Sz:Ya z(strlit "slot")slot).
{ unfold Ya;rewrite(Ybg(strlit "slot")Yqt eq_refl mid z None Choose I),Keep by(cbn;intuition discriminate);exact Sl. }
assert(Rz:FLOOKUP(locals z)(strlit "result")=FLOOKUP(locals s)(strlit "result")).
{ rewrite(Ybg(strlit "result")Yqt eq_refl mid z None Choose I);apply Keep;cbn;intuition discriminate. }
rewrite<-Rz;unfold Y02 in Parent.
pose proof(branch_guard z _ slot(n2w 0)Sz)as Guard;destruct(bool_decide(slot=n2w 0))eqn:Eq;[apply bool_decide_spec in Eq;contradiction|].
rewrite(Ynk _ _ _ _ Guard)in Parent;lazymatch type of Parent with evaluate(?q,z)=_=>exact(Ybg(strlit "result")q eq_refl z w None Parent I)end.
Qed.
End Qdg8.
Module Qdg9.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map alist.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import asm.
Import Qns QaM QaN QJ QU QoM Qjb QN.
Import Ast.
Import QT QaN Qa3C.
Import list.
Import QaP Qa6J Qao Qay.
Import finite_map.
Import QN QT Qns Qjb Qa6J Qa6O QU QJ Qao QaN QoM QZH QaFs Qab Qay QaP.
Import FunctionalExtensionality.
Import QaKI QdKB QdKD.
Import SourceSemantics.
Open Scope N_scope.
Local Opaque evaluate Yi source_work.
  Import QdKE QdZQ Qdg8 QdZU QdZV QdZc.
Section Count.
Context {F:Type} (entry:state 64 F) (extra:state 64 F->Prop) (top last cheap:N).
Let loop:=While Yd1 Ydi.
Local Abbreviation walking:=(QdKE.walking entry extra).
Hypothesis extra_next:forall s u,walking s ->0<clock s ->evaluate(Ydi,dec_clock s)=(None,u) ->YZo entry u ->extra u.
Hypothesis price_last:forall s res u k,walking s ->0<clock s ->evaluate(Ydi,dec_clock s)=(res,u) ->res<>Some TimeOut ->source_work YA Ydi(dec_clock s)=Some k ->k<=last.
Hypothesis price_next:forall s u k,walking s ->0<clock s ->evaluate(Ydi,dec_clock s)=(None,u) ->walking u ->source_work YA Ydi(dec_clock s)=Some k ->k<=cheap.
Theorem priced_descent s r t k:walking s ->Yp6 s "level"<=top ->evaluate(loop,s)=(r,t) ->r<>Some TimeOut ->source_work YA loop s=Some k ->k<=4+(4+last)+(top+1)*(triple_limit+four_limit+3)*(4+145)+top*cheap.
Proof.
intros V Top E NT W.
destruct(YlD5 Yd1 Ydi walking last 145(fun z=>Yp6 z "level"*cheap))with(s:=s)(r:=r)(t:=t)(k:=k)as(m&f&Zero&Rounds&Cost);try assumption.
- intros a res u A Pos Run Rep;pose proof(YkaI _ _ _ Run Rep);subst res.
destruct(YkaJ entry a u(proj1 A)Run)as[U|Off];[left;split;[exact U|exact(extra_next a u A Pos Run U)]|right;exact Off].
- intros a res u j A Pos Run Rep U J;pose proof(YkaI _ _ _ Run Rep);subst res;pose proof(price_next a u j A Pos Run U J)as Full.
destruct(proj1 A)as[(Map&Link&Slots&Fr)Flag].
destruct(Slots(strlit "level")ltac:(cbn;tauto))as(level&Lv).
assert(On:~inactive(strlit "go")u).
{ destruct(proj1 U)as(_&Go);unfold inactive,Ya in*;rewrite Go;intro B;injection B as B;vm_compute in B;discriminate B. }
destruct(narrow_row(dec_clock a)u level Map Lv Run On)as[[Step|[Low(node&_&Future&_)]]_].
+change(Yp6 u "level"<Yp6 a "level")in Step;nia.
+rewrite(billed _ _)in J;injection J as<-.
assert(Eq:Yp6 u "level"=Yp6 a "level").
{ apply remaining_frame;[exact(Ybg(strlit "klen")Ydi eq_refl _ _ _ Run I)|].
unfold Ya in*;rewrite Future,Lv;reflexivity. }
rewrite Eq;lia.
- rewrite<-Zero in Top,Cost;pose proof(triple_rounds entry extra top f m r t Rounds NT Top)as M.
change(YA(While Yd1 Ydi))with 4 in Cost;nia.
Qed.
End Count.
End Qdg9.
Module QdgA.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map alist.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import asm.
Import Qns QoO QaM QJ QcQ QU QoM Qjb QN.
Import Ast.
Import QT Qa3C.
Import list.
Import QgX QaP QQ Qao Qay.
Import finite_map.
Import QN QT Qns Qjb QoO Qa6O QcQ QU QbT QMo QQ QJ Qao QgX QoM QZH QaFp QaFs QaFt Qab Qay QaP.
Import FunctionalExtensionality.
Import QaG0 QaKE QaKI Qa7n QG Qbn QdKE Qdg4 QdJ1 QaR7 Qir QbM Qay.
Open Scope N_scope.
Local Opaque evaluate Yi source_work Ydi.
  Import Qdg9 QdZV Qdaj.
Definition capped_loop:=4+(4+last_row)+(64+1)*(triple_limit+four_limit+3)*(4+145)+64*next_row.
Section Insertion.
Context {F:Type} (start:state 64 F).
Let root:=QG.entry_call.
Hypothesis M0:mapped start.
Hypothesis B0:base_addr start=n2w 2701131776.
Lemma running_guard(s u:state 64 F):YZo s u ->exists w,eval u Yd1=Some(ValWord w) /\w<>n2w 0.
Proof.
intros(_&G);exists(n2w 1);unfold Ya in G;cbn[Yd1 Yvt eval];rewrite G;split;[reflexivity|].
intro E;apply(f_equal w2n)in E;vm_compute in E;discriminate E.
Qed.
Theorem capped_loop_work s:reached root start(While Yd1 Ydi)s ->mapped s ->YZo s s ->QbT.Ybq s(While Yd1 Ydi)capped_loop.
Proof.
intros At M Run r t k E NT W.
set(extra:=fun u=>reached root start(While Yd1 Ydi)u/\mapped u).
assert(Row:forall u,walking s extra u ->0<clock u ->reached root start Ydi(dec_clock u) /\mapped(dec_clock u)).
{ intros u(R&A&Mu)Pos;destruct(running_guard s u R)as(w&G&Nz);split;[|exact Mu].
exact(reached_child _ _ _ _ _ _ A(while_body_run Yd1 Ydi u w G Nz ltac:(lia))). }
refine(Qdg9.priced_descent s extra 64 last_row next_row _ _ _ s r t k _ _ E NT W).
- intros a u(R&A&Ma)Pos Rn U;destruct(running_guard s a R)as(w&G&Nz);split.
+exact(reached_child _ _ _ _ _ _ A(while_next_run Yd1 Ydi a w None u G Nz ltac:(lia)Rn(or_introl eq_refl))).
+exact(YI _ _ _ _ Rn(Ma:mapped(dec_clock a))).
- intros a res u j A Pos Rn Ok J;destruct(Row a A Pos)as(Ra&Ma);exact(last_row_price start M0 B0 _ _ _ _ Ra Ma Rn Ok J).
- intros a u j A Pos Rn(U&_)J;destruct(Row a A Pos)as(Ra&Ma);refine(next_row_price start M0 B0 _ Ra Ma u j Rn _ J).
intro Off;destruct U as(_&G);unfold inactive,Ya,go_key in*;rewrite G in Off;injection Off as Off;vm_compute in Off;discriminate Off.
- split;[exact Run|split;[exact At|exact M]].
- destruct(Ycaf start s M0 B0 At)as[Off|Rest].
+exfalso;destruct Run as(_&G);unfold inactive,Ya in*;rewrite G in Off;injection Off as Off;vm_compute in Off;discriminate Off.
+destruct(YkOd start s(proj1 M0)At)as(len&L&Small).
unfold YMh at 1 in Rest;unfold YvP in Rest;unfold Ya in L;rewrite L in Rest;cbn[ValWord]in Rest;lia.
Qed.
Lemma declared_step key sh e q s n:reached root start(Dec key sh e q)s -> (forall v,eval s e=Some v ->reached root start q(set_var key v s) ->QbT.Ybq(set_var key v s)q n) ->QbT.Ybq s(Dec key sh e q)((1+operand_steps e)+n).
Proof.
intros R Step;apply YaPX;intros v V Sh;apply(Step v V);refine(reached_child _ _ _ _ _ _ R(dec_run _ _ _ _ _ _ V _));symmetry;exact Sh.
Qed.
Theorem broken_loop_work s:reached root start(While Yd1 Ydi)s ->mapped s ->(~exists n,Ya s(strlit "node")n) ->QbT.Ybq s(While Yd1 Ydi) (8+last_row).
Proof.
intros At M Bad r t k E NT W.
assert(B:k<=YA(While Yd1 Ydi)+(YA(While Yd1 Ydi)+last_row)*1).
{ eapply(Yos YA Yd1 Ydi(fun st j=>st=s/\j=1)last_row);[|split;reflexivity|exact E|exact NT|exact W].
intros st j x res u[-> ->]G NZ Pos Rn Ok;split.
- intros h H;refine(last_row_price start M0 B0(dec_clock s)_ _ _ _(M:mapped(dec_clock s))Rn Ok H).
exact(reached_child _ _ _ _ _ _ At(while_body_run Yd1 Ydi s x G NZ ltac:(lia))).
- destruct res as[o|];[destruct o|];try reflexivity;exfalso;first[exact(YbwA _ _ Rn)|exact(Bad(YcCz(dec_clock s)u Rn))]. }
change(YA(While Yd1 Ydi))with 4 in B;lia.
Qed.
Definition capped_insertion:=3*2+(1+capped_loop+(1+1)).
Lemma insertion_shape:Yh guestFn__mpt_insert_node=Dec(strlit "result")One(panLang.Const(n2w 0)) (Dec(strlit "slot")One(panLang.Const(n2w 0)) (Dec(strlit "go")One(panLang.Const(n2w 1)) (Seq(While Yd1 Ydi) (panLang.Return(Var Local(strlit "result")))))).
Proof. reflexivity. Qed.
Theorem capped_insert_budget:YbZ root start(Yh guestFn__mpt_insert_node)capped_insertion.
Proof.
intros s r t k At M;revert r t k;change(QbT.Ybq s(Yh guestFn__mpt_insert_node)capped_insertion).
destruct(YbH5 start s(proj1 M0)At)as(len&K&Level&Bound).
rewrite insertion_shape in At|-*.
change capped_insertion with((1+1)+((1+1)+((1+1)+(1+capped_loop+(1+1))))).
apply(declared_step _ _ _ _ s _ At);intros x X R1;injection X as<-.
apply(declared_step _ _ _ _ _ _ R1);intros y Y R2;injection Y as<-.
apply(declared_step _ _ _ _ _ _ R2);intros z Z R3;injection Z as<-.
lazymatch type of R3 with reached _ _ _ ?st=>set(entry:=st)in*end.
assert(Loop:reached root start(While Yd1 Ydi)entry)by exact(reached_child _ _ _ _ _ _ R3(seq_left_run _ _ _)).
intros r t k E NT W;refine(YaIR(While Yd1 Ydi) (Var Local(strlit "result"))entry t r k capped_loop _ E NT W).
destruct(classical_dec(exists node,Ya s(strlit "node")node))as[[node Node]|Bad].
- refine(capped_loop_work entry Loop M _).
assert(Scalars:YbvR Y9A entry).
{ intros key In;cbn[Y9A List.map List.In]in In;destruct In as[<-|[<-|[<-|[<-|[<-|[]]]]]];unfold Ya,entry;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;first[exists node;exact Node|exists(n2w 0);exact Level|eexists;reflexivity]. }
assert(Link:Ybv6 entry).
{ left;exists(n2w 0),node;unfold Ya,entry;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;split;[reflexivity|split;[exact Node|congruence]]. }
split;[exact(conj M(conj Link(conj Scalars(fun k _=>eq_refl))))|unfold Ya,entry;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity].
- intros o u h Eo No Ho;refine(N.le_trans _ _ _(broken_loop_work entry Loop M _ o u h Eo No Ho)_);[|unfold capped_loop;lia].
intros(n&N);apply Bad;exists n;unfold Ya in*;unfold entry in N;cbn[set_var set_locals locals]in N;rewrite !FLOOKUP_UPDATE in N;exact N.
Qed.
End Insertion.
Definition insertion_literal:=Eval vm_compute in capped_insertion.
Eval vm_compute in(insertion_literal,N.log2 insertion_literal).
Print insertion_literal.
End QdgA.
Module QdgB.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map alist.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import asm.
Import QaM QJ QU QoM Qjb QN.
Import Ast.
Import QT Qa3C.
Import list.
Import QaZ QgX QaP QQ Qnm Qao Qay.
Import finite_map.
Import QN QT Qjb QU QbT QQ QJ Qao QaZ QgX QoM QZH QaFs Qab Qlv Qnm Qay QaP.
Import FunctionalExtensionality.
Import QG Qdg4 QrN Qj2 QdKD QdJ1 Qa8 QbC QbM Qay Qpq Qbx QqL Qlm QoR QaJQ QaJO.
Open Scope N_scope.
Local Opaque evaluate Yi source_work.
  Definition collapse_body:=Yh guestFn__collapse_branch.
Definition collapse_rest:=match collapse_body with Dec _ _ _(Dec _ _ _(Dec _ _ _(Seq _ q)))=>q|_=>panLang.Skip end.
Definition child_step:=Eval vm_compute in match row_all Yb9c with Some n=>n|None=>0 end.
Definition rest_step:=Eval vm_compute in match row_all collapse_rest with Some n=>n|None=>0 end.
Lemma collapse_parts:row_all Yb9c=Some child_step/\row_all collapse_rest=Some rest_step/\framed_stride(strlit "i")Yb9c=Some 1.
Proof. vm_compute;repeat split;reflexivity. Qed.
Lemma collapse_body_shape:collapse_body=Dec(strlit "count")One(panLang.Const(n2w 0)) (Dec(strlit "idx")One(panLang.Const(n2w 0)) (Dec(strlit "i")One(panLang.Const(n2w 0)) (Seq(While(below(strlit "i") (panLang.Const(n2w 16)))Yb9c)collapse_rest))).
Proof. reflexivity. Qed.
Definition collapse_price:=Eval vm_compute in 2+(2+(2+(1+(scan_cost(below(strlit "i") (panLang.Const(n2w 16)))Yb9c child_step 16+rest_step)))).
Section Rows.
Context {F:Type} (start:state 64 F).
Let root:=QG.entry_call.
Hypothesis M0:mapped start.
Hypothesis B0:base_addr start=n2w 2701131776.
Theorem collapse_budget:YbZ root start collapse_body collapse_price.
Proof.
intros s r t k At M;revert r t k;change(QbT.Ybq s collapse_body collapse_price).
destruct collapse_parts as(Q1&Q2&Stride).
rewrite collapse_body_shape in At|-*.
change collapse_price with((1+1)+((1+1)+((1+1)+(1+(scan_cost(below(strlit "i") (panLang.Const(n2w 16)))Yb9c child_step 16+rest_step))))).
apply(YSF root start _ _ _ _ _ _ At);intros x X R1;injection X as<-.
apply(YSF root start _ _ _ _ _ _ R1);intros y Y R2;injection Y as<-.
apply(YSF root start _ _ _ _ _ _ R2);intros z Z R3;injection Z as<-.
refine(counted_seq root start _(strlit "i") (panLang.Const(n2w 16))Yb9c collapse_rest(n2w 16)child_step rest_step 16 Stride ltac:(vm_compute;reflexivity)_ _ _ R3 M _ eq_refl ltac:(vm_compute;discriminate)_).
- intros;reflexivity.
- intros;reflexivity.
- exact(row_all_ok start M0 B0 _ _ Q1).
- unfold Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity.
- intros u _ Ru Mu;intros r t k;exact(row_all_ok start M0 B0 _ _ Q2 u r t k Ru Mu).
Qed.
End Rows.
Definition delete_row_table:=insert_row_table|+ (strlit "_collapse_branch",collapse_price).
Definition delete_callee:=YaI delete_row_table.
Definition delete_all:=normal_quote_using(fun _ _=>None)delete_callee.
Definition live_from(all:prog 64->option N)callee(p:prog 64):option N:=match p with|Seq(Assign Local k(panLang.Const w))q=>if bool_decide(k=go_key) &&bool_decide(w=n2w 0)then match live all callee q with Some n=>Some(1+(2+n))|None=>None end else None|_=>None end.
Definition last_erase:=Eval vm_compute in match delete_all YiF with Some n=>n|None=>0 end.
Definition next_erase:=Eval vm_compute in match live_from delete_all delete_callee YiF with Some n=>n|None=>0 end.
Definition unwind_row:=Eval vm_compute in match delete_all YoJ with Some n=>n|None=>0 end.
Lemma erase_prices_checked:delete_all YiF=Some last_erase/\live_from delete_all delete_callee YiF=Some next_erase/\delete_all YoJ=Some unwind_row.
Proof. vm_compute;repeat split;reflexivity. Qed.
Local Opaque insert_row_table row_callee row_all.
Section Prices.
Context {F:Type} (start:state 64 F).
Let root:=QG.entry_call.
Hypothesis M0:mapped start.
Hypothesis B0:base_addr start=n2w 2701131776.
Lemma collapse_decl:FLOOKUP Yi(strlit "_collapse_branch")=Some([(strlit "node",One)],(Yh guestFn__collapse_branch,One)).
Proof. vm_compute;reflexivity. Qed.
Local Transparent row_callee.
Theorem delete_env:Yhi root start delete_callee.
Proof. unfold delete_callee,delete_row_table;pose proof(insert_row_env start M0 B0)as Env;unfold row_callee in Env.
exact(YXE root start _ _ _ _ _ _ Env collapse_decl(collapse_budget start M0 B0)). Qed.
Local Opaque row_callee delete_row_table delete_callee delete_all YaI.
Lemma delete_all_ok p n:delete_all p=Some n ->YbZ root start p n.
Proof.
refine(YUL root start(fun _ _=>None)delete_callee delete_env p n _).
revert p;fix IH 1;intro p;destruct p;cbn[reached_loops];try exact I;try solve[apply IH|split;apply IH|intros ? Bad;discriminate Bad].
destruct o as[[dst[[tag[var h]]|]]|];try exact I;apply IH.
Qed.
Lemma live_from_sound p n s:live_from delete_all delete_callee p=Some n ->reached root start p s ->mapped s ->live_at s p n.
Proof.
intros Q At M;destruct p;try discriminate Q;cbn[live_from]in Q.
destruct p1;try discriminate Q;match type of Q with context[match ?l with Local=>_|Global=>_ end]=>destruct l;try discriminate Q end;match type of Q with context[match ?x with panLang.Const _=>_|_=>_ end]=>destruct x;try discriminate Q end.
lazymatch type of Q with(if bool_decide(?k=_) &&bool_decide(?w=_)then _ else _)=_=>set(key:=k)in*;set(word:=w)in*end.
destruct(bool_decide(key=go_key) &&bool_decide(word=n2w 0))%bool eqn:Off;[|discriminate Q].
apply Bool.andb_true_iff in Off as[O1 O2];apply bool_decide_spec in O1,O2;clearbody key word;subst key word.
destruct(live delete_all delete_callee p2)as[y|]eqn:L;[|discriminate Q];injection Q as<-.
intros t k E On W;destruct(Ya5 _ _ _ _ E)as(u&A&B).
rewrite YaO in W;cbn[work_layer]in W;rewrite A in W;rewrite<-?YaO in W.
destruct(Yaz YA p2 u)as[j J];rewrite J in W;injection W as<-.
pose proof(reached_child _ _ _ _ _ _ At(seq_right_run _ p2 s u A))as At2.
pose proof(YI _ _ _ _ A M)as Mu.
assert(Off:inactive go_key u).
{ destruct(Yc5 _ _ _ _ A)as(v&V& ->);injection V as<-;unfold inactive,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity. }
pose proof(live_sound delete_all delete_callee root start delete_all_ok delete_env p2 y u L At2 Mu Off t j B On J)as Sub.
change(1+(2+j)<=1+(2+y));lia.
Qed.
Theorem last_erase_price:YbZ root start YiF last_erase.
Proof. exact(delete_all_ok _ _(proj1 erase_prices_checked)). Qed.
Theorem next_erase_price s:reached root start YiF s ->mapped s ->live_at s YiF next_erase.
Proof. exact(live_from_sound _ _ s(proj1(proj2 erase_prices_checked))). Qed.
Theorem unwind_row_price:YbZ root start YoJ unwind_row.
Proof. exact(delete_all_ok _ _(proj2(proj2 erase_prices_checked))). Qed.
  Print next_erase. Print last_erase. Print unwind_row.
Definition capped_down:=8+last_erase+YcAe*(4+next_erase).
Let loop:=While Yd1 YiF.
Theorem capped_down_work s:reached root start loop s ->mapped s ->QbT.Ybq s loop capped_down.
Proof.
intros At M r t k E NT W.
destruct(Yam Yd1 s)eqn:Live.
2:{ rewrite YaO in W;cbn[loop work_layer]in W;rewrite Live in W;injection W as<-;change(4<=capped_down);unfold capped_down;lia. }
set(Inv:=fun u:state 64 F=>reached root start loop u/\mapped u/\Yam Yd1 u=true).
assert(Guard:forall u:state 64 F,Yam Yd1 u=true ->exists w,eval u Yd1=Some(ValWord w) /\w<>n2w 0).
{ intros u L;unfold Yam in L;destruct(eval u Yd1)as[[[w]|?|? ?]|];try discriminate L;exists w;split;[reflexivity|].
intros ->;rewrite(proj2(bool_decide_spec _)eq_refl)in L;discriminate L. }
assert(In:forall u,Inv u ->0<clock u ->reached root start YiF(dec_clock u) /\mapped(dec_clock u)).
{ intros u(A&Mu&L)Pos;destruct(Guard u L)as(w&G&Nz);split;[|exact Mu].
exact(reached_child _ _ _ _ _ _ A(while_body_run Yd1 YiF u w G Nz ltac:(lia))). }
assert(Next:forall u res z,Inv u ->0<clock u ->evaluate(YiF,dec_clock u)=(res,z) ->Ykh res=true ->res=None/\reached root start loop z/\mapped z).
{ intros u res z(A&Mu&L)Pos Run Rep;assert(res=None)as ->.
{ destruct res as[o|];[destruct o;try discriminate Rep;exfalso;exact(YD6 YiF eq_refl _ _ Run)|reflexivity]. }
destruct(Guard u L)as(w&G&Nz);split;[reflexivity|split;[|exact(YI _ _ _ _ Run(Mu:mapped(dec_clock u)))]].
exact(reached_child _ _ _ _ _ _ A(while_next_run Yd1 YiF u w None z G Nz ltac:(lia)Run(or_introl eq_refl))). }
destruct(unroll Yd1 YiF Inv last_erase next_erase)with(s:=s)(r:=r)(t:=t)(k:=k)as(m&f&Zero&Rounds&Cost);try assumption.
- intros u res z V Pos Run Rep;destruct(Next u res z V Pos Run Rep)as(_&A&Mz);destruct(Yam Yd1 z)eqn:L;[left;split;[exact A|split;[exact Mz|exact L]]|right;reflexivity].
- intros u res z j V Pos Run Ok J;destruct(In u V Pos)as(A&Mu);exact(last_erase_price _ _ _ _ A Mu Run Ok J).
- intros u res z j V Pos Run Rep(_&_&L)J;destruct(In u V Pos)as(A&Mu);destruct(Next u res z V Pos Run Rep)as(-> &_).
refine(next_erase_price _ A Mu z j Run _ J);intro Off.
destruct(Guard z L)as(w&G&Nz);unfold inactive,Ya,go_key in Off;cbn[Yd1 Yvt eval]in G;rewrite Off in G;injection G as<-;contradiction.
- split;[exact At|split;[exact M|exact Live]].
- assert(Rows:forall i,(i<=m)%nat ->N.of_nat i+YcAi(f i)<=YcAe).
{ induction i as[|i IH];intro Hi;[apply N.le_min_l|].
specialize(IH ltac:(lia));destruct Rounds as[All Step];destruct(Step i ltac:(lia))as(Pos&res&Run&Rep).
destruct(proj1(All i ltac:(lia)))as(A&Mi&L);destruct(Guard _ L)as(w&G&Nz).
destruct(Next _ _ _(proj1(All i ltac:(lia)))Pos Run Rep)as(-> &_).
pose proof(YcAj(f i) (f(S i))w None Mi G Nz Pos Run ltac:(discriminate))as Drop;cbn in Drop.
unfold YcAi in*;lia. }
specialize(Rows m(Nat.le_refl m));change(YA(While Yd1 YiF))with 4 in Cost.
assert(Le:N.of_nat m<=YcAe)by lia.
pose proof(N.mul_le_mono_r _ _(4+next_erase)Le);unfold capped_down;lia.
Qed.
End Prices.
End QdgB.
Module QdgC.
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
Import QT QU QN Qbe QcQ.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import Qar QQ QgX.
Import alist.
Import QJ QU QcQ QgM Qjb Qnm Qrh QQ Qao QoO QaDc QaKC QaQ.
Import extra.
Import QaKQ QaDb Qao QQT QdgB Qdg4 QoR QbM Qay QaP QdKU.
Definition spare {F}(s:state 64 F):N:=match FLOOKUP(globals s)(strlit "heap_ptr")with Some(Val(Word w))=>2952790016-w2n w|_=>0 end.
Definition unwind_base:N:=10000.
Definition unwind_fuel {F}(s:state 64 F)frames:=(4+unwind_base)*possible_pops frames+20*spare s.
Definition small_up:=4+unwind_row+(4+unwind_base)*YcCt+20*2952790016.
Section Up.
Context {F:Type} (root:prog 64) (start:state 64 F).
Hypothesis Price:YbZ root start YoJ unwind_row.
Hypothesis Paid:forall(st u:state 64 F)hp fp sp next j,mapped st ->YaH st hp fp sp ->YbD hp fp sp ->evaluate(YoJ,st)=(None,u) ->source_work YA YoJ st=Some j ->YaH u next fp sp ->j+20*w2n hp<=unwind_base+20*w2n next.
Theorem small_up_work(s t:state 64 F)fs limit r k:reached root start(While Yig YoJ)s ->mapped s ->YcE5 s fs limit ->evaluate(While Yig YoJ,s)=(r,t) ->r<>Some TimeOut ->source_work YA(While Yig YoJ)s=Some k ->k<=small_up.
Proof.
intros At M Start E NT W.
assert(Cap:possible_pops fs<=YcCt).
{ destruct Start as(hp&fp&sp&low&rv&P&O&Low&Ceiling&T&R&Stack&Layout).
pose proof(Ybj7 _ _ _ Stack)as Count;change(possible_pops fs<=1+(33806089704+39-low)/40)in Count.
change(possible_pops fs<=1+(33806089704+39-YcCr)/40).
destruct O as(_&_&B&_).
assert(YcCr<=low)by(change(2952790016<=w2n fp)in B;change(2701131768<=low);lia).
assert(D:(33806089704+39-low)/40<=(33806089704+39-YcCr)/40)by(apply N.Div0.div_le_mono;lia).
lia. }
set(inv:=fun st:state 64 F=>fun n:N=>reached root start(While Yig YoJ)st/\mapped st/\exists frames,YcE5 st frames limit/\n=unwind_fuel st frames).
set(price:=unwind_row).
assert(B:k<=YA(While Yig YoJ)+price+unwind_fuel s fs).
{ eapply(Ykbu YA Yig YoJ inv price); [|exact(conj At(conj M(ex_intro _ fs(conj Start eq_refl))))|exact E|exact NT|exact W].
intros st n v out u(As&Ms&frames&Ready& ->)G Nz Clock Run Good j J.
destruct Ready as(hp&fp&sp&low&rv&P&O&Low&Ceiling&Top&Result&Stack&Layout).
destruct frames as[|q tail].
- unfold Yig,Yvt in G;cbn[eval]in G;rewrite Top in G;change(Some(ValWord(n2w 0))=Some(ValWord v))in G;injection G as<-;contradiction.
- pose proof(Price(dec_clock st)out u j(reached_child _ _ _ _ _ _ As(while_body_run Yig YoJ st v G Nz ltac:(lia)))Ms Run Good J)as Last.
assert(Pos:0<possible_pops(q::tail))by(cbn[possible_pops];destruct(_<? _);lia).
destruct out as[exit|];[destruct exit|];try solve[unfold price;lia];try solve[exfalso;exact(Yb1l YoJ eq_refl F _ _ Run)].
pose proof(Ybj2(dec_clock st)u Ms Run)as Dom.
change(Ya st YbB q)in Top;change(YMh st "top"<33806089704)in Dom;unfold YMh in Dom;fold YbB in Dom;rewrite(YxL w2n _ _ _ Top)in Dom.
destruct(YcE4(dec_clock st)u q tail hp fp sp low limit rv Ms P O Low Ceiling Top Result Stack Layout Run)as(next&val&Ptr&Ord&Next&Res&Rest&Layout').
pose proof(Paid(dec_clock st)u hp fp sp next j Ms P O Run J Ptr)as A.
assert(Pay:4+j+unwind_fuel u tail<=unwind_fuel st(q::tail)).
{ unfold unwind_fuel,spare;rewrite(proj1 P),(proj1 Ptr).
cbn[possible_pops];apply N.ltb_lt in Dom;match goal with|-context[N.ltb ?a ?b]=>change(N.ltb a b)with(N.ltb a 33806089704)end;rewrite Dom.
pose proof(proj1(proj2 O))as Hi;pose proof(proj1(proj2 Ord))as Hi'.
change(w2n hp<=2952790016)in Hi;change(w2n next<=2952790016)in Hi'.
unfold unwind_base in*;clear -Hi Hi' A. cbn[ValWord];lia. }
exists(unwind_fuel u tail);split;[lia|split;[|exact Pay]].
split;[exact(reached_child _ _ _ _ _ _ As(while_next_run Yig YoJ st v None u G Nz ltac:(lia)Run(or_introl eq_refl)))|].
split;[exact(YI _ _ _ _ Run Ms)|exists tail;split;[|reflexivity]].
exists next,fp,sp,(w2n q+40),val;split;[exact Ptr|split;[exact Ord|]].
destruct Stack as(Q&_);split;[lia|split;[exact Ceiling|split;[exact Next|split;[exact Res|exact(conj Rest Layout')]]]]. }
change(YA(While Yig YoJ))with 4 in B;unfold price,unwind_fuel in B;unfold small_up.
assert(U:spare s<=2952790016)by(unfold spare;repeat match goal with|- context[match ?x with _=>_ end]=>destruct x end;lia).
unfold unwind_base in*;lia.
Qed.
End Up.
End QdgC.
Module QdgD.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import QN QU QkU.
Open Scope N_scope.
Definition frame_units(gs:fmap mlstring(panSem.v 64)) :=match FLOOKUP gs(strlit "scratch_ptr"),FLOOKUP gs(strlit "frame_mem_ptr")with|Some(Val(Word p)),Some(Val(Word low))=>if w2n low<=?w2n p then 1+(w2n p-w2n low)/40 else 2+dimword 64/40|_,_=>2+dimword 64/40 end.
Lemma YlPX gs:0<frame_units gs<dimword 64.
Proof.
assert(Closed:0<2+dimword 64/40<dimword 64)by(vm_compute;split;discriminate||reflexivity).
unfold frame_units;destruct(FLOOKUP gs(strlit "scratch_ptr"))as[[[p]| | ]|],(FLOOKUP gs(strlit "frame_mem_ptr"))as[[[low]| | ]|];try exact Closed.
destruct(N.leb_spec(w2n low) (w2n p));[|exact Closed].
pose proof(w2n_lt p);assert((w2n p-w2n low)/40<=dimword 64/40)by(apply N.Div0.div_le_mono;lia).
change(dimword 64/40)with 461168601842738790 in*;change(dimword 64)with 18446744073709551616 in*;lia.
Qed.
Lemma YlPY {F} bytes pc ls sh(s t:state 64 F)value:code s=Yi ->40<=w2n bytes ->lookup_code Yi(strlit "scratch_alloc") [ValWord bytes]=Some(pc,(ls,sh)) ->evaluate(pc,set_locals ls s)=(Some(panSem.Return value),t) ->frame_units(globals t)<frame_units(globals s).
Proof.
intros C Size L E;unfold lookup_code in L;rewrite YAx in L;destruct(_&&_)%bool;[injection L as<- <- <-|discriminate L].
apply(YzG bytes _ _ _)in E;[|exact C|unfold Ya;change(FLOOKUP(FEMPTY|+ (strlit "n",ValWord bytes)) (strlit "n")=Some(ValWord bytes));rewrite FLOOKUP_UPDATE;reflexivity].
destruct E as(p&low&P&Low&Above&Room&_&_&G).
change(FLOOKUP(globals s) (strlit "scratch_ptr")=Some(ValWord p))in P;change(FLOOKUP(globals s) (strlit "frame_mem_ptr")=Some(ValWord low))in Low.
unfold frame_units;cbn[globals set_locals]in G;rewrite G,!FLOOKUP_UPDATE;rewrite P,Low;change((if w2n low<=?w2n(Yp9 bytes p)then 1+(w2n(Yp9 bytes p)-w2n low)/40 else 2+dimword 64/40) < (if w2n low<=?w2n p then 1+(w2n p-w2n low)/40 else 2+dimword 64/40));destruct(N.leb_spec(w2n low) (w2n(Yp9 bytes p)));[|lia].
destruct(N.leb_spec(w2n low) (w2n p))as[Ord|Bad].
- specialize(Room Ord).
assert(Div:((w2n(Yp9 bytes p)-w2n low)+1*40)/40<=(w2n p-w2n low)/40)by(apply N.Div0.div_le_mono;lia).
rewrite(N.div_add(w2n(Yp9 bytes p)-w2n low)1 40)in Div by lia;lia.
- pose proof(w2n_lt(Yp9 bytes p));assert((w2n(Yp9 bytes p)-w2n low)/40<=dimword 64/40)by(apply N.Div0.div_le_mono;lia);lia.
Qed.
End QdgD.
Module QdgE.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import QN QU.
Open Scope N_scope.
Import QT.
Import Ast.
Import Ql3 QaC QaN QaZ QT QoM QdgD.
Definition YlPZ {F} key(s t:state 64 F) :=inactive key t \/frame_units(globals t)<frame_units(globals s).
Definition YlPa {F} key p:=forall(s t:state 64 F),code s=Yi ->inactive key s ->evaluate(p,s)=(None,t) ->YlPZ key s t.
Definition YlPb(args:list(exp 64)) :=match args with[Const w]=>40<=?w2n w|_=>false end.
Fixpoint frame_progress allow key(p:prog 64) :=match p with|Seq a b=>YaEj allow key a&&frame_progress allow key b|If _ a b=>frame_progress allow key a&&frame_progress allow key b|Dec name _ _ b=>bool_decide(name<>key) &&frame_progress allow key b|DecCall name _ f args b=>if bool_decide(f=strlit "scratch_alloc")then YlPb args&&globals_check allow b else bool_decide(name<>key) &&allow f&&frame_progress allow key b|_=>QaN.framed key p end.
Lemma YlPc {F} args(s:state 64 F)vs:YlPb args=true ->extra.OPT_MMAP(eval s)args=Some vs ->exists bytes,vs=[ValWord bytes] /\ 40<=w2n bytes.
Proof.
destruct args as[|e[|e2 es]];try discriminate;destruct e;try discriminate;cbn[YlPb extra.OPT_MMAP eval];intros Size[= <-];exists w;split;[reflexivity|apply N.leb_le,Size].
Qed.
Local Opaque Yi evaluate.
Theorem YlPd {F} allow key: @global_env F allow ->forall p,frame_progress allow key p=true -> @YlPa F key p.
Proof.
intros Env p;induction p;cbn[frame_progress];try solve[intros C s t Code I E;left;unfold inactive,Ya;rewrite(Ybg key _ C s t None E Logic.I);exact I].
- intros C st t Code I E;apply Bool.andb_true_iff in C as[D C];apply bool_decide_spec in D.
destruct(Yd3 _ _ _ _ _ _ E)as(v&u&_&B& ->).
destruct(IHp C(set_var m v st)u Code(YaEl _ _ _ st st D I)B)as[H|H]; [left;apply YaEm;assumption|right;exact H].
- intros C st t Code I E;apply Bool.andb_true_iff in C as[Ca Cb];destruct(Ya5 _ _ _ _ E)as(u&A&B).
destruct(YaEn _ _ _ Env Ca _ _ Code I A)as[Old G];destruct(IHp2 Cb u t(eq_trans(evaluate_code_invariant _ _ _ _ A)Code)Old B)as[H|H]; [left;exact H|right;rewrite<-G;exact H].
- intros C st t Code I E;apply Bool.andb_true_iff in C as[Ca Cb];rewrite evaluate_eqn in E;cbn[evaluate_body]in E;destruct(eval st e)as[[[w]| | ]|];try discriminate E;destruct(negb _);[apply(IHp1 Ca st t Code I E)|apply(IHp2 Cb st t Code I E)].
- intros C st t Code I E;destruct(Yhn _ _ _ _ _ _ _ E)as(vs&pc&ls&rt&v&u&z&Args&L&Run&B& ->);rewrite Code in L.
pose proof(eq_trans(evaluate_code_invariant _ _ _ _ Run)Code)as Cu.
destruct(bool_decide _)eqn:Alloc.
+apply bool_decide_spec in Alloc;subst;apply Bool.andb_true_iff in C as[Size G];destruct(YlPc _ _ _ Size Args)as(w& -> &W).
right;change(frame_units(globals z)<frame_units(globals st)).
rewrite(globals_check_sound _ Env _ G(set_var m v(set_locals(locals st)u))_ _ Cu B).
exact(YlPY _ _ _ _(dec_clock st)_ _ Code W L Run).
+repeat rewrite Bool.andb_true_iff in C;destruct C as[[D Safe]Tail];apply bool_decide_spec in D.
pose proof(Env _ Safe _ _ _ _ L(set_locals ls(dec_clock st))_ _ Code Run)as G.
match type of B with evaluate(_,?entry)=_=>destruct(IHp Tail entry z Cu(YaEl _ _ _ st u D I)B)as[H|H]end.
*left;apply YaEm;assumption.
*right;change(frame_units(globals z)<frame_units(globals st));change(frame_units(globals z)<frame_units(globals u))in H;rewrite G in H;exact H.
Qed.
End QdgE.
Module QdgF.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import QN QU.
Open Scope N_scope.
Import QT.
Import Ast.
Import QaZ QT QoM Qs0 Qjb.
Import asm.
Import panLang.
Import QQ Qlv QdgE QdgD.
Example tail_progress40:frame_progress YaEt(strlit "go")YaHx=true.
Proof. vm_compute;reflexivity. Qed.
Lemma YlPe {F} (s t:state 64 F) :code s=Yi ->evaluate(YiF,s)=(None,t) ->YlPZ(strlit "go")s t.
Proof.
intros C E;rewrite erase_reset_site in E;destruct(Ya5 _ _ _ _ E)as(u&Reset&Tail).
rewrite evaluate_eqn in Reset;cbn[evaluate_body eval]in Reset;destruct(is_valid_value _ _ _ _);[injection Reset as<-|discriminate Reset].
match type of Tail with evaluate(_,?st)=_=>refine(YlPd _ _(@YaEv F)YaHx tail_progress40 st t C _ Tail)end.
unfold inactive,Ya;cbn[set_kvar set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity.
Qed.
Definition YlPf {F} (s:state 64 F) :=if classical_dec(inactive(strlit "go")s)then 0 else frame_units(globals s).
Lemma YlPg {F} (s:state 64 F)v r t:mapped s ->eval s Yd1=Some(ValWord v) ->v<>n2w 0 ->0<clock s ->evaluate(YiF,dec_clock s)=(r,t) ->r<>Some TimeOut ->match r with None|Some panSem.Continue=>YlPf t<YlPf s|_=>0<YlPf s end.
Proof.
intros M G NZ Pos Run Good.
assert(Active:~inactive(strlit "go")s).
{ intro Z;unfold inactive,Ya in Z;cbn[Yd1 Yvt eval]in G;rewrite Z in G;injection G as<-;apply NZ;reflexivity. }
assert(Credit:YlPf s=frame_units(globals s))by(unfold YlPf;destruct(classical_dec _);[contradiction|reflexivity]).
pose proof(YlPX(globals s))as Bound.
destruct r as[exit|];[destruct exit|];rewrite Credit;try lia.
+exfalso;exact(YD6 YiF eq_refl _ _ Run).
+destruct(YlPe(dec_clock s)t(proj1 M)Run)as[Stop|Spent];unfold YlPf;destruct(classical_dec _);try contradiction;cbn[dec_clock set_clock globals]in Spent||idtac;lia.
Qed.
End QdgF.
Module QdgG.
Import Base.
Import words.
Import panLang.
Import panSem panProps.
Import QbM QaP.
Open Scope N_scope.
Import Qlv Qjb QQ.
Import Classical.
Import mlstring.
Import QaJP QaJO Qrw.
Import QdgF QdgD.
Import string.
Import finite_map.
Import words.
Definition YlPh:N:=845152244.
Lemma YlPi gs:YaEe gs<YcAe ->frame_units gs<YlPh.
Proof.
unfold YaEe,frame_units,YcAe,YlPh.
destruct(FLOOKUP gs(strlit "scratch_ptr"))as[[[p]| | ]|], (FLOOKUP gs(strlit "frame_mem_ptr"))as[[[low]| | ]|];try solve[intro H;change(2+dimword 64/8<4225761215)in H;discriminate H].
destruct(w2n low<=? w2n p);[lia|intros H;discriminate H].
Qed.
Definition YlPj {F}(s:state 64 F):=N.min YlPh(YlPf s).
Lemma YlPk {F}(s t:state 64 F)v r:mapped s ->eval s Yd1=Some(ValWord v) ->v<>n2w 0 ->0<clock s ->evaluate(YiF,dec_clock s)=(r,t) ->r<>Some TimeOut ->match r with None|Some panSem.Continue=>YlPj t<YlPj s|_=>0<YlPj s end.
Proof.
intros M G NZ P E Good;pose proof(YlPg _ _ _ _ M G NZ P E Good)as Drop.
assert(L:0<YlPh)by reflexivity.
destruct r as[exit|];[destruct exit|];unfold YlPj;try lia.
- exfalso;exact(YD6 YiF eq_refl _ _ E).
- destruct(YcAh(dec_clock s)t M E)as[Stop|Bound];unfold YlPf at 1;destruct(classical_dec _)as[Off|On];try contradiction;try lia.
apply YlPi in Bound;unfold YlPf at 1 in Drop;destruct(classical_dec _)as[Off|Ok];try contradiction;lia.
Qed.
End QdgG.
Module QdgH.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map alist.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import asm.
Import QaM QJ QU QoM Qjb.
Import Ast.
Import QT Qa3C.
Import list.
Import QgX QaP QQ Qao Qay.
Import finite_map.
Import QT Qjb QU QbT QQ QJ Qao QgX QoM QZH QaFs Qab Qlv Qay QaP.
Import FunctionalExtensionality.
Import QG Qdg4 QrN QdKD QdJ1 QbM Qay QoR QdgB QdgG.
Open Scope N_scope.
Section Prices.
Context {F:Type} (start:state 64 F).
Let root:=QG.entry_call.
Hypothesis M0:mapped start.
Hypothesis B0:base_addr start=n2w 2701131776.
Definition YlPl:=8+last_erase+YlPh*(4+next_erase).
Let loop:=While Yd1 YiF.
Theorem YlPm s:reached root start loop s ->mapped s ->QbT.Ybq s loop YlPl.
Proof.
intros At M r t k E NT W.
destruct(Yam Yd1 s)eqn:Live.
2:{ rewrite YaO in W;cbn[loop work_layer]in W;rewrite Live in W;injection W as<-;change(4<=YlPl);unfold YlPl;lia. }
set(Inv:=fun u:state 64 F=>reached root start loop u/\mapped u/\Yam Yd1 u=true).
assert(Guard:forall u:state 64 F,Yam Yd1 u=true ->exists w,eval u Yd1=Some(ValWord w) /\w<>n2w 0).
{ intros u L;unfold Yam in L;destruct(eval u Yd1)as[[[w]|?|? ?]|];try discriminate L;exists w;split;[reflexivity|].
intros ->;rewrite(proj2(bool_decide_spec _)eq_refl)in L;discriminate L. }
assert(In:forall u,Inv u ->0<clock u ->reached root start YiF(dec_clock u) /\mapped(dec_clock u)).
{ intros u(A&Mu&L)Pos;destruct(Guard u L)as(w&G&Nz);split;[|exact Mu].
exact(reached_child _ _ _ _ _ _ A(while_body_run Yd1 YiF u w G Nz ltac:(lia))). }
assert(Next:forall u res z,Inv u ->0<clock u ->evaluate(YiF,dec_clock u)=(res,z) ->Ykh res=true ->res=None/\reached root start loop z/\mapped z).
{ intros u res z(A&Mu&L)Pos Run Rep;assert(res=None)as ->.
{ destruct res as[o|];[destruct o;try discriminate Rep;exfalso;exact(YD6 YiF eq_refl _ _ Run)|reflexivity]. }
destruct(Guard u L)as(w&G&Nz);split;[reflexivity|split;[|exact(YI _ _ _ _ Run(Mu:mapped(dec_clock u)))]].
exact(reached_child _ _ _ _ _ _ A(while_next_run Yd1 YiF u w None z G Nz ltac:(lia)Run(or_introl eq_refl))). }
destruct(unroll Yd1 YiF Inv last_erase next_erase)with(s:=s)(r:=r)(t:=t)(k:=k)as(m&f&Zero&Rounds&Cost);try assumption.
- intros u res z V Pos Run Rep;destruct(Next u res z V Pos Run Rep)as(_&A&Mz);destruct(Yam Yd1 z)eqn:L;[left;split;[exact A|split;[exact Mz|exact L]]|right;reflexivity].
- intros u res z j V Pos Run Ok J;destruct(In u V Pos)as(A&Mu);exact(last_erase_price start M0 B0 _ _ _ _ A Mu Run Ok J).
- intros u res z j V Pos Run Rep(_&_&L)J;destruct(In u V Pos)as(A&Mu);destruct(Next u res z V Pos Run Rep)as(-> &_).
refine(next_erase_price start M0 B0 _ A Mu z j Run _ J);intro Off.
destruct(Guard z L)as(w&G&Nz);unfold inactive,Ya,go_key in Off;cbn[Yd1 Yvt eval]in G;rewrite Off in G;injection G as<-;contradiction.
- split;[exact At|split;[exact M|exact Live]].
- assert(Rows:forall i,(i<=m)%nat ->N.of_nat i+YlPj(f i)<=YlPh).
{ induction i as[|i IH];intro Hi;[apply N.le_min_l|].
specialize(IH ltac:(lia));destruct Rounds as[All Step];destruct(Step i ltac:(lia))as(Pos&res&Run&Rep).
destruct(proj1(All i ltac:(lia)))as(A&Mi&L);destruct(Guard _ L)as(w&G&Nz).
destruct(Next _ _ _(proj1(All i ltac:(lia)))Pos Run Rep)as(-> &_).
pose proof(YlPk(f i) (f(S i))w None Mi G Nz Pos Run ltac:(discriminate))as Drop;cbn in Drop.
unfold YlPj in*;lia. }
specialize(Rows m(Nat.le_refl m));change(YA(While Yd1 YiF))with 4 in Cost.
assert(Le:N.of_nat m<=YlPh)by lia.
pose proof(N.mul_le_mono_r _ _(4+next_erase)Le);unfold YlPl;lia.
Qed.
End Prices.
Eval vm_compute in(YlPl,last_erase,next_erase).
End QdgH.
Module QdgI.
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
Import QT QN Qbe.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QQ.
Import alist.
Import QmU QJ QgM Qjb Qnm QQ QaQ.
Import extra.
Import QbT QdgB Qdg4 QG Qu6 Qir QKS QoR Qlv QbM Qay QaP QdgC QdKc QdgH.
Definition YlPn:=2+(2+(2+(1+(YlPl+(1+(small_up+2)))))).
Theorem YlPo {F}(start:state 64 F):mapped start ->base_addr start=n2w 2701131776 ->YcE7 QG.entry_call start ->YbZ QG.entry_call start(Yh guestFn__mpt_delete_node_body)YlPn.
Proof.
intros M0 B0 Descent s r t k At M;set(root:=QG.entry_call)in*.
assert(B:QbT.Ybq s(Yh guestFn__mpt_delete_node_body)YlPn).
{ pose proof At as Enter;enter_delete_prefix Enter.
unfold YlPn;do 3(apply YaPX;intros ? [= <-]_).
change(QbT.Ybq(delete_start s) (Seq(While Yd1 YiF) (Seq(While Yig YoJ)(panLang.Return(named "res")))) (1+(YlPl+(1+(small_up+2))))).
change(reached root start(Seq(While Yd1 YiF)(Seq(While Yig YoJ)(panLang.Return(named "res"))))(delete_start s))in Enter.
apply Yxw.
- exact(YlPm start M0 B0(delete_start s) (reached_child _ _ _ _ _ _ Enter(seq_left_run _ _ _))M).
- intros mid Down.
pose proof(reached_child _ _ _ _ _ _ Enter(seq_right_run _ _ _ _ Down))as After.
apply Yxw.
+intros o u h;destruct(Yam Yig mid)eqn:Guard.
*destruct(Descent s mid At M Down Guard)as(fs&Ready).
exact(small_up_work root start(unwind_row_price start M0 B0)normal_paid mid u fs _ o h(reached_child _ _ _ _ _ _ After(seq_left_run _ _ _)) (YI _ _ _ _ Down M)Ready).
*intros Run NT Work;rewrite YaO in Work;cbn[work_layer]in Work;rewrite Guard in Work;injection Work as<-.
change(4<=small_up);unfold small_up;lia.
+intros u _ o z h _ _ W;rewrite YaO in W;cbn[work_layer]in W;injection W as<-;reflexivity. }
exact(B r t k).
Qed.
Definition YlPp:=Eval vm_compute in YlPn.
Print YlPp.
End QdgI.
Module QdgJ.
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
Import QT QN Qbe.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import alist.
Import QJ QgM QoR QbM Qa6P Qe4 Qcn QhS Qfl QdKH QdKF QdKK QeC Qaw QcR.
Open Scope N_scope.
Import Qwh.
Import QdgA.
Theorem insert_covered:YjL(Yh guestFn__mpt_insert_node)insertion_literal.
Proof.
refine(Ya8 _ _ _(Yab _ _ Ye5 Ycn));intros input ctxt s0 k(D&M&_);unfold start_setup in D.
pose proof(Yaa _ _ _ D)as B;change(base_addr(set_clock k s0)=n2w 2701131776)in B.
exact(capped_insert_budget(set_clock k s0)M B).
Qed.
Import QdgI.
Definition insert_table:=(strlit "mpt_nibble_key",Qdb0.nibble_price)::(strlit "_mpt_insert_node",insertion_literal)::(QdZf.trie_tops++QdZf.trie_layers).
Lemma YlPq:YYE insert_table.
Proof. refine(YL3 _ _ _ _ _ _(YL3 _ _ _ _ _ _ QdZf.trie_env_covered Yb24 insert_covered)_ Qdb0.nibble_budget). vm_compute;reflexivity. Qed.
Theorem deletion_covered:YjL(Yh guestFn__mpt_delete_node_body)YlPp.
Proof.
refine(Ya8 _ _ _(Yab _ _ Ye5(Yab _ _ Ycn YkaN)));intros input ctxt s0 k(D& (M&_) &Descent);unfold start_setup in D.
set(start:=set_clock k s0)in*.
pose proof(Yaa _ _ _ D)as B;change(base_addr start=n2w 2701131776)in B.
change YlPp with YlPn;exact(YlPo start M B Descent).
Qed.
Definition YlPr:=(strlit "_mpt_delete_node_body",YlPp)::insert_table.
Definition YlPs:=[(strlit "_mpt_delete_node",YlPp+33)].
Definition small_table:=YlPs++YlPr.
Lemma short_keys_ok:YYE small_table.
Proof.
refine(Ykam _ _ _ _).
- exact(YL3 _ _ _ _ _ _ YlPq Yb25 deletion_covered).
- vm_compute;reflexivity.
Qed.
Definition set_price:N:=Eval vm_compute in match Ym4(over small_table)2(Yh guestFn_mpt_set)with Some k=>k|None=>0 end.
Print set_price.
Definition top:=[(strlit "mpt_set",set_price)].
Lemma check:layered top small_table=true.
Proof. vm_compute;reflexivity. Qed.
Theorem sharp_set:YjL YkKb set_price.
Proof.
refine(Ya8 _ _ _(Ykam _ short_keys_ok _ check)).
intros input ctxt s0 k Env;exact(Env _ _ _ _ _ Yb27 eq_refl).
Qed.
End QdgJ.
Module QdgK.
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
Import QG Qgr QN QT QJ QbY QwD QpE Qhj Qa3 QaH.
Import FrameIterationWork Qsy Qa2 Qem.
Import Qcl Qcn Qfl QcR QxJ Qj2 Qyl QaP QbM.
Import Qys Qzl QJ QyO Qzt QcR Qwh Qzw QdZI Qcg QdYu QdYy.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst panSem.evaluate evaluate_decls.
Local Abbreviation replay:=(Yh guestFn_compute_state_root).
Import QcR QdZN.
Theorem covered_pool_counts:covered_starts(fun _ _ s0 k=>let start:=set_clock k s0 in forall en,reached QG.entry_call start replay en ->1<=clock en ->YUS replay en QdZO.YlCx).
Proof.
refine(Ya8 _ _ _(Yab _ _ Ye5(Yab _ _ Ycn(Yab _ _ YkMA YkLD)))).
intros input ctxt s0 k(D& (_&Sites&_) &Arch& (_&_&_&_&Frames&_)).
exact(QdZO.root_counts_at_entry input ctxt s0 k D Arch Sites Frames).
Qed.
Definition YlPt:=(strlit "htab_set",QdVR.YJ9)::(strlit "mpt_set",QdgJ.set_price)::(strlit "mpt_root",QdZf.root_price)::cached.
Lemma YlPu:YYE YlPt.
Proof.
refine(YL3 _ _ _ _ _ _ _ QdXh.set_declared _).
2:{ unfold YjL,covered_starts;intros;apply Ydr,QdVR.YWs. }
refine(YL3 _ _ _ _ _ _ _ _ QdgJ.sharp_set).
2:{ vm_compute;reflexivity. }
refine(YL3 _ _ _ _ _ _ cached_prices_ok _ QdZf.sharp_root).
vm_compute;reflexivity.
Qed.
End QdgK.
Module QdgL.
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
Import QT Qao QQ QN QbM Qay.
Import extra.
Import SourceSemantics.
Import list.
Import Qsx QoT Qhj Qem Qzm Qj2 QJ QeQ Qao Qg2 QaP QkT Qm0 QdYQ QdYu Qcg QyO QAf QdYx.
Open Scope N_scope.
Local Opaque evaluate Yi.
Local Opaque root_lookup.
Local Abbreviation replay:=(Yh guestFn_compute_state_root).
Import QdYy QdZM QdZN Qdeq Qder Qdez Qdf0 Qaq.
  Section Quote.
Variable C extra:N.
Variable marks:prog 64 ->option N.
Variables base:prog 64 ->option N.
Variables callee price bodies:mlstring ->option N.
Variable sharp:mlstring ->list(exp 64) ->option grade.
Definition call_rate f args:option grade:=match sharp f args with Some g=>Some g|None=>if bool_decide(f=strlit "mpt_set")then if set_bytes args=?0 then None else match callee f with Some u=>Some(u,C*set_bytes args,0)|None=>None end else match bodies f with Some u=>Some(u,0,0)|None=>if QdYQ.heap_checked f then match price f with Some u=>Some(u,C*QdYQ.alloc_bytes f args,extra)|None=>None end else None end end.
Fixpoint sharp_quote(p:prog 64):option grade:=match marks p with Some n=>Some(n,0,0)|None=>match p with|Dec _ _ _ q=>option_map(YlN7(YA p))(sharp_quote q) |DecCall _ _ f args q=>YlNA(YlN8(YA p))(call_rate f args)(sharp_quote q) |Seq a b=>YlNA(YlN8 1)(sharp_quote a)(sharp_quote b) |If _ a b=>YlNA(YlN9(YA p))(sharp_quote a)(sharp_quote b) |panLang.Call(Some(dst,None))f args=>if YlMt dst then option_map(YlN7(YA p))(call_rate f args)else None|_=>match base p with Some n=>Some(n,0,0)|None=>None end end end.
Context {F:Type}.
Variable root:prog 64.
Variable start:state 64 F.
Hypothesis Env:Yhi root start callee.
Hypothesis Plain:forall p a,base p=Some a ->paid C root start p a.
Hypothesis Bodies:forall p s f args body ls rt u,reached root start p s ->mapped s ->bodies f=Some u ->child_run p s body(set_locals ls(dec_clock s)) ->QJ.entry_call s f args body ls rt ->pays C(set_locals ls(dec_clock s))body u.
Hypothesis Calls:forall p s f args body ls rt a,reached root start p s ->mapped s ->price f=Some a ->child_run p s body(set_locals ls(dec_clock s)) ->QJ.entry_call s f args body ls rt ->forall r t k,evaluate(body,set_locals ls(dec_clock s))=(r,t) ->r<>Some TimeOut ->source_work YA body(set_locals ls(dec_clock s))=Some k ->k<=a+match r with Some(panSem.Return _)=>0|_=>extra end.
Hypothesis Sharp:forall p s f args a d x,reached root start p s ->mapped s ->YJ p f args ->sharp f args=Some(a,d,x) ->YlMv C s f args a d x.
Lemma rate_sound p s f args a d x:YJ p f args ->reached root start p s ->mapped s ->call_rate f args=Some(a,d,x) -> (forall body ls rt,QJ.entry_call s f args body ls rt ->child_run p s body(set_locals ls(dec_clock s))) ->YlMv C s f args a d x.
Proof.
intros Here R M Q Step body ls rt En r t k E Nt W;unfold call_rate in Q.
destruct(sharp f args)as[[[b y]z]|]eqn:Sq;[injection Q as<- <- <-;exact(Sharp p s f args _ _ _ R M Here Sq body ls rt En r t k E Nt W)|].
destruct(bool_decide _)eqn:Fe.
- apply bool_decide_spec in Fe;subst f.
destruct(N.eqb_spec(set_bytes args)0)as[|Nz];[discriminate Q|].
destruct(callee _)as[u|]eqn:Cu;[|discriminate Q];injection Q as<- <- <-.
pose proof(call_cost root start callee Env p _ args s u body ls rt R M Cu(Step _ _ _ En)En r t k E Nt W)as Le.
destruct r as[[]|];try lia.
pose proof(set_room s args M Nz body ls rt _ t En E)as Up.
pose proof(N.mul_le_mono_l _ _ C Up);lia.
- destruct(bodies f)as[u|]eqn:Bu.
+injection Q as<- <- <-.
pose proof(Bodies p s f args body ls rt u R M Bu(Step _ _ _ En)En r t k E Nt W)as Le.
change(room(set_locals ls(dec_clock s)))with(room s)in Le;destruct r as[[]|];cbn[left]in Le;lia.
+destruct(QdYQ.heap_checked f)eqn:Hc;[|discriminate Q];destruct(price f)as[u|]eqn:Pu;[|discriminate Q];injection Q as<- <- <-.
pose proof(Calls p s f args body ls rt u R M Pu(Step _ _ _ En)En r t k E Nt W)as Le.
destruct r as[[]|];try lia.
pose proof(Qdew.args_take s f args M Hc body ls rt _ t En E)as Up.
pose proof(N.mul_le_mono_l _ _ C Up);lia.
Qed.
Lemma sharp_sound p:(forall q m,List.In(q,m)(marked_regions marks p) ->paid C root start q m) ->forall a d x,sharp_quote p=Some(a,d,x) ->forall s,reached root start p s ->mapped s ->gains C s p a d x.
Proof.
revert p;fix rec 1;intros p Mk a d x Q s R M.
assert(Holes:match marks p with Some m=>paid C root start p m|None=>True end).
{ destruct(marks p)eqn:E;[|exact I];apply Mk;destruct p;cbn[marked_regions];rewrite E;left;reflexivity. }
destruct p;cbn[sharp_quote]in Q;destruct(marks _)as[mk0|]eqn:Em;try(injection Q as<- <- <-;exact(YlMx C s _ _(Holes s R M))).
all:clear Holes;cbn[marked_regions]in Mk;rewrite Em in Mk.
all:try solve[destruct(base _)as[n|]eqn:B;[injection Q as<- <- <-;exact(YlMx C s _ _(Plain _ _ B s R M))|discriminate Q]].
- destruct(sharp_quote p)as[[[b y]z]|]eqn:B;[|discriminate Q];injection Q as<- <- <-.
apply YlN0;intros v V Sh;refine(rec p Mk _ _ _ B _ _ _).
+exact(reached_child _ _ _ _ _ _ R(dec_run _ _ _ _ _ _ V Sh)).
+exact M.
- destruct(sharp_quote p1)as[[[a1 d1]x1]|]eqn:B1;[|discriminate Q];destruct(sharp_quote p2)as[[[a2 d2]x2]|]eqn:B2;[|discriminate Q];injection Q as<- <- <-.
apply YlN1.
+exact(rec p1(fun q m In=>Mk q m(List.in_or_app _ _ _(or_introl In)))_ _ _ B1 s(reached_child _ _ _ _ _ _ R(seq_left_run _ _ _))M).
+intros u Run;exact(rec p2(fun q m In=>Mk q m(List.in_or_app _ _ _(or_intror In)))_ _ _ B2 u(reached_child _ _ _ _ _ _ R(seq_right_run _ _ _ _ Run))(YI _ _ _ _ Run M)).
- destruct(sharp_quote p1)as[[[a1 d1]x1]|]eqn:B1;[|discriminate Q];destruct(sharp_quote p2)as[[[a2 d2]x2]|]eqn:B2;[|discriminate Q];injection Q as<- <- <-.
apply YlN2.
+intros w W Nz;apply YlMz;refine(rec p1(fun q m In=>Mk q m(List.in_or_app _ _ _(or_introl In)))_ _ _ B1 s _ M).
pose proof(branch_run e p1 p2 s w W)as Step;destruct(bool_decide(w=n2w 0))eqn:Z in Step;[exfalso;apply Nz,(proj1(bool_decide_spec _)Z)|];cbn[negb]in Step;exact(reached_child _ _ _ _ _ _ R Step).
+intros W;apply YlMz;refine(rec p2(fun q m In=>Mk q m(List.in_or_app _ _ _(or_intror In)))_ _ _ B2 s _ M).
pose proof(branch_run e p1 p2 s _ W)as Step;destruct(bool_decide(_=n2w 0))eqn:Z in Step;[|exfalso;pose proof(proj2(bool_decide_spec _)(eq_refl(n2w 0:word 64)))as Z';congruence];cbn[negb]in Step;exact(reached_child _ _ _ _ _ _ R Step).
- destruct o as[[dst[h|]]|];try solve[destruct(base _)as[n|]eqn:B;[injection Q as<- <- <-;exact(YlMx C s _ _(Plain _ _ B s R M))|discriminate Q]].
destruct(YlMt dst)eqn:Loc;[|discriminate Q];destruct(call_rate _ _)as[[[b y]z]|]eqn:B;[|discriminate Q];injection Q as<- <- <-.
apply YlN4;[exact Loc|];refine(rate_sound _ s _ _ _ _ _ _ R M B(fun body ls rt En=>called_run _ _ _ _ _ _ _ En));split;reflexivity.
- destruct(call_rate _ _)as[[[a1 d1]x1]|]eqn:B1;[|discriminate Q];destruct(sharp_quote p)as[[[a2 d2]x2]|]eqn:B2;[|discriminate Q];injection Q as<- <- <-.
eapply YlN3;[refine(rate_sound _ s _ _ _ _ _ _ R M B1(fun body ls rt En=>bound_run _ _ _ _ _ _ _ _ _ En));split;reflexivity| |exact M].
intros u z v Eq Step Mz;refine(rec p Mk _ _ _ B2 u(reached_child _ _ _ _ _ _ R Step)_);rewrite Eq;exact Mz.
Qed.
Lemma sharp_row p a d x:stays p=true ->(forall q m,List.In(q,m)(marked_regions marks p) ->paid C root start q m) ->sharp_quote p=Some(a,d,x) ->row_bound C root start p(a-d) (x+d).
Proof. intros Nc Mk Q;apply YlN5;[exact Nc|intros s R M;apply YlMz;exact(sharp_sound p Mk a d x Q s R M)]. Qed.
End Quote.
End QdgL.
Module QdgM.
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
Import QT Qao QQ QN QbM Qay.
Import extra.
Import SourceSemantics.
Import list.
Import Qsx QoT Qhj Qem Qzm Qj2 QJ QeQ Qao Qbq Qg2 QaP QkT Qm0 QdYQ QdYu Qcg QdZF QyO QAf QdYx.
Open Scope N_scope.
Local Opaque evaluate Yi.
Local Opaque root_lookup.
Local Abbreviation replay:=(Yh guestFn_compute_state_root).
Import QdYy QdZM QdZN Qdeq Qder Qdez Qdf0 Qdf1 Qdf2.
  Definition root_with(g3:grade)price extra available L c za callee w:=bind(root_grades price extra L c za callee w) (fun g=>let '(g1,_,g4,e):=g in region_quote(mark_at "cap" (exit_cost(risk g1) (N.max(risk g3)(risk g4))available(spent g1) (spent g3) (spent g4)w e L c))no_loops callee replay).
Section Composition.
Context {F:Type}.
Variable root:prog 64.
Variable start:state 64 F.
Variables L C w za available:N.
Variable callee:mlstring ->option N.
Hypothesis small:L<2^63.
Hypothesis Counts:YUS root start L.
Hypothesis Env:Yhi root start callee.
Hypothesis Alloc:callee(strlit "alloc")=Some 84.
Hypothesis Min:callee(strlit "u256_to_be_min")=Some 10000.
Hypothesis Rootp:paid C root start(Yh guestFn_mpt_root)za.
Let Paying:=root_body_pays root start C za Rootp.
Variable witness_flat:N.
Hypothesis Fund:forall s,reached root start mpt_in s ->mapped s ->pays C s mpt_in witness_flat.
Hypothesis Space:forall s,reached root start YG5 s ->room s<=available.
Variable price:mlstring ->option N.
Variable extra:N.
Hypothesis Calls:forall p s f args body ls rt a,reached root start p s ->mapped s ->price f=Some a ->child_run p s body(set_locals ls(dec_clock s)) ->QJ.entry_call s f args body ls rt ->forall r t k,evaluate(body,set_locals ls(dec_clock s))=(r,t) ->r<>Some TimeOut ->source_work YA body(set_locals ls(dec_clock s))=Some k ->k<=a+match r with Some(panSem.Return _)=>0|_=>extra end.
Lemma bodies_pay p s f args body ls rt u:reached root start p s ->mapped s ->YlNC za witness_flat f=Some u ->child_run p s body(set_locals ls(dec_clock s)) ->QJ.entry_call s f args body ls rt ->pays C(set_locals ls(dec_clock s))body u.
Proof.
intros R M Q Step En;unfold YlNC in Q.
pose proof(reached_child _ _ _ _ _ _ R Step)as Rb.
destruct(bool_decide(f=strlit "mpt_root"))eqn:A.
- apply bool_decide_spec in A;subst f;injection Q as<-.
pose proof(Yte _ _ _ _ _ _ _ M En root_code)as ->;exact(Rootp _ Rb M).
- destruct(bool_decide(f=strlit "mpt_from_witness"))eqn:B;[|discriminate Q];apply bool_decide_spec in B;subst f;injection Q as<-.
pose proof(Yte _ _ _ _ _ _ _ M En mpt_code)as ->;exact(Fund _ Rb M).
Qed.
Variable touched:grade.
Hypothesis Touched:row_bound C root start YEU(spent touched) (risk touched).
Lemma split_with_row n:root_with touched price extra available L C za callee witness_flat=Some n ->YbZ root start replay n.
Proof.
intros Q;unfold root_with in Q;apply bind_some in Q as([[[g1 g3]g4]e] &G&Q);unfold root_grades in G.
pose proof(fun p m=>YP2 root start no_marks callee p m Env(unmarked _ p))as Plain.
assert(None1:forall p q m,List.In(q,m)(marked_regions no_marks p) ->False).
{ fix rec 1;intros p q m In;destruct p;cbn[marked_regions no_marks]in In;try exact In;try exact(rec _ _ _ In);try(apply in_app_or in In as[In|In];exact(rec _ _ _ In)).
destruct o as[[dst[[tag[key h]]|]]|];try exact In;exact(rec _ _ _ In). }
apply bind_some in G as(d&Qd&G);apply bind_some in G as(r&Q0&G);apply bind_some in G as(t&Qt&G).
apply bind_some in G as(h1&Q1&G);apply bind_some in G as(h3&Q3&G);apply bind_some in G as(h4&Q4&G);apply bind_some in G as(h5&Qe&G);injection G as<- <- <- <-.
assert(Copy:paid C root start copy_slot d)by exact(quote_marks C root start callee Env no_marks(paying za)Paying _ _(fun q m In=>False_ind _(None1 _ _ _ In))Qd).
assert(Slot:paid C root start slot_row r).
{ refine(quote_marks C root start callee Env _(paying za)Paying _ _ _ Q0);intros q m In.
rewrite slot_marks in In;destruct In as[[= <- <-]|[]];exact(slot_paid root start C callee Env Alloc Min d Copy). }
assert(Pass:paid C root start YY9(pass_cost r L t)).
{ refine(heap_pass root start L C small Counts r t _ _);[exact Slot|exact(quote_marks C root start callee Env no_marks(paying za)Paying _ _(fun q m In=>False_ind _(None1 _ _ _ In))Qt)]. }
assert(Cheap:forall p a,Qdew.ordinary callee p=Some a ->paid C root start p a).
{ intros p a H s R M;unfold Qdew.ordinary in H;destruct(arena_check heap_checked p)eqn:Chk;[|discriminate H].
refine(pays_flat C heap_checked s p a(fun j=>Qdew.growing_env j)Chk M _);intros o fin k;exact(Plain _ _ H s o fin k R M). }
destruct root_shapes as(N1&N3&N4).
assert(Row1:row_bound C root start storage_row(spent h1) (risk h1)).
{ destruct h1 as[[a1 d1]x1];refine(gain_row C extra _ _ _ _ _ root start Env Cheap bodies_pay Calls _ _ _ _ N1 _ Q1).
rewrite YlND;intros q m In;destruct In as[[= <- <-]|[]];exact Pass. }
assert(Row4:row_bound C root start account_row(spent h4) (risk h4)).
{ destruct h4 as[[a1 d1]x1];exact(gain_row C extra _ _ _ _ _ root start Env Cheap bodies_pay Calls _ _ _ _ N4(fun q m In=>False_ind _(None1 _ _ _ In))Q4). }
assert(End:paid C root start YSI h5)by exact(quote_marks C root start callee Env no_marks(paying za)Paying _ _(fun q m In=>False_ind _(None1 _ _ _ In))Qe).
pose proof(YlNB root start L C witness_flat available small Counts Fund Space(risk h1) (N.max(risk touched)(risk h4))_ _ _ h5 Row1(YlN6 C root start _ _ _ _(N.le_max_l _ _)Touched) (YlN6 C root start _ _ _ _(N.le_max_r _ _)Row4)End)as Cap.
refine(YP2 root start _ _ replay n Env _ Q);apply YS4;intros q m In.
rewrite(proj2(heap_root_marks 0(exit_cost(risk h1) (N.max(risk touched)(risk h4))available(spent h1) (spent touched) (spent h4)witness_flat h5 L C)))in In;destruct In as[[= <- <-]|[]].
intros s x y k R M;exact(Cap s x y k R M).
Qed.
End Composition.
End QdgM.
Module QdgN.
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
Import Qb8 QT QJ QY QG.
Import words.
Import QG QaiF Qag QQ QJ QT QU Qby QaH QY QgW QaX Qae Qad Qac Qah QaT QaL Qaw QhI QaI QbY Qb8 Qab Qat QfS QaE Qa9 Qau QbX QtT QfF Qgk Qbk Qap.
Import Qee.
Import option.
Import QbM QaQ Q9v Qas Qt5 Qazy Qazz.
Import SiteTracker.
Import asm.
Import list.
Import alist.
Import QcK Q5r.
Import QiB Qa2 Qa7 Qbe Qha.
Import Qb6 Qcy.
Import Qf0 QgI QgM QzZ Qww.
Import QUk QaYS QaZ QgV.
Import ffi.
Import Qwt Qlc.
Import Qg2 QtU Qpy.
Import QiF Qef Qnj.
Import Qkb Qox QiP Qkk.
Import QaI QNI QKL Qas QQf Qbk QaE Qau Qat Qby QT QJ Qag QU QG QQ QY QaX Qae Qac Qah QaT Qaw Qab QbX QtT.
Import finite_map alist.
Import panSem.
Import QT QJ.
Import panProps.
Import QG QbX QU QaX.
Import QaI QNI Qb1F Qbk QaL QQ QaH Qgk Qac QJ Qab QfF QY Qae Qby.
Import Base.
Import Qaw Qas Qbk QaM Qgk QfF Qat Qad QU Qby QiB QcYc QcYd QT Qah QQ QaH Qac QJ Qab QY QG Qae.
Import HostMemory.
Import pan_commonProps.
Import QZg Qcoi QNI QdO QlO.
Import Qceo Qcep Qne QiV Qq1 QoF QqG Qoz Q6T QtP QM1 Qcfd Qcfc Qcfb QcfT Qti QcY3 Qcfg Qcff Qcfa QrO QcfY QrK QcfX QrJ QcfW QrB QcTd QBs QBj QpH QmH Q8h Qas Qn8 Q1a Qlj QgQ Qh4 QcJ Qi4 QcG QfF Q0O QnZ QaJ Qcfk Qcd4 Qcd1 Qcd2 Qcd3 Qcd6 Qcfl Qlp.
Import QcWv Q60 QfI QcXB Qau Qcft Qcfs Qcg1 Qcg9 QcgG QJK QcYI Qol Qoo QcYv Q7R QlT Qoi QnK QhK QhO QcZT QqH QmO QYX QcYH Q7Y.
Import Qx4 Qwz QiB.
Import QmD.
Import QaE.
Import QbES QbBM QbBJ QbBL.
Import Qil SiteTracker.
Import Qdx Q8R QbR5 QQi.
Import Qf9 QZE Q8x QbBr QbBs QbBu QbBz QBR Qk2 QaQ Qq3 SiteEm.
Import QVF QmV QbR0 QbR1 QbR2 QbR3 QbR4 Qna Qng Qn2 QnN QjF QiK.
Import QbF.
Import QEx QwK QPT.
Import Qkz.
Import QAa Q4J.
Import Qj5 Qgr Qgy Qot QdG Qb6.
Import Q17 Qgk Q0u QcK QHK QyN Q8y.
Import Qcy QeG QdH QoT.
Import QtL QF7 Qcs QPW QAJ.
Import Qpy Qbk Qat Qa9.
Import QMs QKr QCO.
Import Qbp.
Import Qac QmN Qsx Qhj QbY Qem QSF Qww QAw QaP Qf0 Qa2.
Import QgM.
Import ProtectedGlobal.
Import QaM Qah Qaw Qlc QCF Quj Qag QAR QaI Qa3 QCl QCy QDk QkO QbX QtK QmZ.
Import MessageFields.
Import QIY.
Import QG2 QHj QG Qb8 QaH QT QU Qap QQ QaL Qum QbM QiZ Qab QaZ.
Import FrameIterationWork.
Import QJ QY Qee QR7.
Import Qad Qae Qby QV0 Qvj Qgp Qbu QBh Qbe Qa7.
Import BBPc.
Import BBJump.
Import BBSwap.
Import QfW QXc.
Import Qar1 Qx4.
Import Qlc QhD Qb6 QaX QaI QgV.
Import QIY.
Import Q4G.
Import QAw Qww.
Import QP5 QnC.
Import QEx QwK Qgp Qvj Q8G.
Import Qkz QP2 Qtl QF4 QUo Quw.
Import QA1 QbOs Qbgz Qbse Qbst.
Import Q2X QE1 QRk QbRq Qsm Qbp QiV QoX QgQ Qee Qbu.
Import BBCopy.
Import QaJ Qat Qfp.
Import BBPc Q5Q QUa QXY.
Import Qwa.
Import Qow QOD Qcy Qha QhA Qkb QzZ Qah Qaw QfF QUk QgM QbX Qr7 Qhl Qa9 Qau Qef.
Import QcZW Qbsv.
Import Qbsg Qbh0 Q9a QbjE QbS4 QPW Qa2 Q9o QAJ Qbsu Qbsh QcX0 Qbh1 QcQv QbF Qup Q9b Q7X QhV QaT QdG Qk2 Qdx QpI QSu QyS QaE Qas QaL Qb5y Q9X Q9y Qb5z Qb60 QaM QtL QDq.
Import ProtectedGlobal.
Import RunInvCont.
Import SiteEm QiZ PlacedSites Qs9 HandlerFam3 Qvw CoreSites2 SiteTracker Qjy QvR QkO QpM Qa7 Qe0 QsI QxC QaQ Qqf Qbe Qq3 CoreSites3.
Import QG QT QQ Qgk QaH QJ Qa3 QaP Qab QU.
Import Qap FrameIterationWork.
Import QY QaZ QeG Qag Qcs Qjc QcG Qby Qae Qad Q2V QRp QcK Qac Qbk.
Import QRp.
Import QUo Qlc.
Import RunInvCont.
Import Qdc QLM QhA QaI QAl QgV QiB QJZ QLT QLE QtK QEM Qx4 QEg QIQ.
Import QBf LowCells QKU.
Import QLq QMj QfS QLA QFD QdO QEC QMa QaM QgW QhI QbY Qb8 Qa9 QMb Qr5 QLL QL8 QMN QNy QN3 QN4 QNH QOg QOq QNF Qg2 QMA QgM Qwt QCF QAR QCl QCy QDk QOb QOo QtT QOF QNV QOp QOL QxR QeQ QiF Qnj Qha Qkb Qox QiP Qkk.
Import QBR QFE QKJ QLB.
Import QEr RmdEffect ShaEffect.
Import QPe QJ7 QOR QDq QJf Qke.
Import Qkm.
Import Qwr QD2 QME QaE QC5.
Import QwW Qmz FirstDirectRows QnC Qas Qhl.
Import Qat QEH Qau QaL.
Import QiN QTA QaT QjJ QRY QSu QcK Qdx Qby.
Import QbM Qum QF4.
Import SiteEm QiZ PlacedSites HandlerFam3 Qvw CoreSites2 Qjy QvR QkO QpM Qa7 Qe0 QsI QxC Qqf Qbe Qq3 CoreSites3 Qs9 Qk2 Qf9.
Import QJ0 LinDom LinRel QIS.
Import QFt.
Import QP2 SiteTracker QbRO ProtectedGlobal.
Import QaQ Qtl QRk QhD QaJ.
Import Qef.
Import Qcy Qb6 Qaw.
Import Q7l Qbk Qae QbRy Qac Qah Qag QU.
Import QPP QQh Qow Quj QbX QCu.
Import QtL Qkz QVW QF7 Qadj Qab QeG QaZ QaX QT Qqb QaMp QAJ QQ QCJ Qcs QzL QbLt QcZX Qbu Qup Qap Qad Qvj.
Import Qgp FrameIterationWork Qa3 Qbp QaP QaH QJ Qa2.
Import QoJ Q2X QAv QY Qgs QG QkV.
Import Qag Qil QiK QnN QmD Qn2 QbF QmV QjF Qna Qng Qpd Qgs QaI QaE QT.
Import QU Qas QG QaH QJ.
Import FrameIterationWork.
Import Qa3 QY Qkh Qab Qac QfW Qfp Ql5 Qae Qa2 QoP Qbp QaP Qjv Qah Qaw QQ QgZ.
Import BBPc BBJump BBSwap BBCopy Qee Qj5.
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
Import Qgr Qsm QdG Qb6 Qgy Qgs QoX QmN QS7.
Import QcoA QcoB QrQ QcoD QcoE.
Import FrameIterationWork Qa3 QaP Qqt QhK Qn6 QqK Qi4.
Import QpX Qo7 Qoz Qpn QgQ Qbu Qa2 QAZ Qrs QcJ Q1a Qlj QnZ QcSW Q0O Qne Qh4 QcU5 QpB Qcs QrG Qoo Qlp Qol.
Import BBCopy.
Import QoF QqC Qn8 QgZ Qbp QaJ QnK Qoi QoJ Qq6 QiV QhO Qrn Qrk Qrt Qqc Qp7 Qp5 Qp6 Qyp QfI QcG Q4Z Q7Y.
Import Qc3z QJc QqO QuY QcII QXX QcIL QcIP Q6K Q1J Qc3y QkV Qh5 Q5d QUh.
Import Qcpy Qq5 QciK Qcqh.
Import Qcpk Qcpl.
Import QeN QYj QBZ QKV QV6 Qef QYk Qy0 QXB QUI QaM Qdc ProtectedGlobal QgW QaX QhI Qb8 QfS Qbe QlT QCf QlO QiF Qnj Qha QgV Qkb Qox QiP Qkk.
Import Qah Qaw.
Import QXL QX6.
Import QYm.
Import QM4 QYB QYO Qac QaI QdO Qab QaQ QT Qag QU QQ QJ QED Qat Qau QaL QiN QaE Qas QG QY Qae QaT QH7 Qad QDm Qt5 QNq QWZ QYJ QUL QPq QEc QWm Q0D Q0M Qyj Qa9 Qqh QQb Qchn QmO QpH QJK QmH QaH.
Import Qq2 Q7r Q5P Qhv QSB QbY QfA QKn Qcpr QXq QPz QcqK Qsj Q9C.
Import QQb QcqP QaE QG QJ QT QU QQ Qac QY Qaw Qah QaI QbY Qae Qad Qh5.
Import QY9 QcqI QaX.
Import QaZc QaYF.
Import QQb.
Import QgW.
Import Qpl Qa9.
Import QcK QaQ QU Qah QED QY Qdc Qlc Qot QdO Qqh QJ QaI Qab QQ QG QT Qac Qad QaT QaJ QcvS QcvU Qctd QC6 Q5P Q1J Qat Qae QdE8 Qc3r Q4Z Qr5 QaE QKn QcqK QPz QcqJ QcJ QdEE QcvM QcvY QcvZ QdDs QdDt QdDu QdE4.
Import Qh5 Qb8 QeN Qau ProtectedGlobal.
Import SiteTracker Q9C Qq2 QXq.
Import QTO QTi Qyj Qsj Qhv QdE9 QdDo QdEF Qaw QdG QaM QrM Qao1 QaoC Qao4 Qao2 Qao3 Qao7 Qgy QaL QdE7 QdEB QdEC QdEG QdEH QdEA Qag QdEe QdF0 QdEy QdFw.
Import QdG0 QdIb Qj2 QdIc QdBz Qaqw Qot Qat QaJ Qpl QH7 Qap2 Qaqq Qaog.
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
Import QG Qgr QT QQ QJ Qah QbY QwD QpE Qhj Qa3 QaH.
Import FrameIterationWork Qsy Qa2 Qem.
Import Qcl Qcn Qfl QcR QxJ Qj2 Qyl QaP Qot Qgy QdG QbM QY.
Import Qyl Qys QdIc QdIb Qaqr Qaqq Qanv QalV Qanw Qaot Qae Qnc.
Open Scope N_scope.
Local Opaque evaluate.
Local Abbreviation replay:=(Yh guestFn_compute_state_root).
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Local Abbreviation listbody:=(Yh guestFn_build_block_access_list_rlp).
Definition YlPv:=match Yqj with Dec _ _ _ p=>p|_=>Skip end.
  Definition row_tables(en:S):Prop:=forall p caller,p<>replay ->p<>YCu ->p<>Yqj ->p<>YlPv ->lreach replay en p caller ->exists hp cr ar,Yn caller hp/\w2n hp<=w2n Yy/\Ya caller(strlit "cache")(Yo cr) /\Ybl caller hp cr/\ Ya caller(strlit "aw")(Yo ar) /\Ybl caller hp ar.
Lemma YlPw {F}(s t:state 64 F)hp hq r:memaddrs t=memaddrs s ->be t=be s ->YkLk s t r ->w2n hp<=w2n hq ->Ybl s hp r ->Ybl t hq r.
Proof.
intros D B Keep Le(Base&Key&Wide&Content);split;[exact Base|split;[exact Key|split;[exact Wide|]]].
exact(Ymt s t hp hq _ _ _(table_lanes r)_ Content Le Key eq_refl D B Keep).
Qed.
Lemma ready_segments_above {F}(s:state 64 F)hp r c k:Ybl s hp r ->YV r c k ->w2n(Yo r)<=w2n c.
Proof.
intros(_&_&Wide& (_&_&_&_&End&pos&next&live&slots&Lay&_))Seg.
pose proof Lay as((TR&NR&OR) &KF&KN&_).
unfold YV,YIi,Yr5 in Seg;destruct Seg as[(-> & ->)|[(-> & ->)|[(-> & ->)|(-> & ->)]]];unfold Qat.table_stride in*;lia.
Qed.
Lemma YlPx(en:S)cache upper bs sw hi hp row ac:mapped en ->Yn en cache ->aligned 3 cache ->w2n cache<=w2n Yy ->Ybl en cache row ->FLOOKUP(globals en)(strlit "bs")=Some(ValWord bs) ->Yan en bs 72(Yo row) ->w2n bs+80<=w2n cache ->Yan en bs 32 sw ->Yan en bs 16(Yo ac) ->YkLu en upper hi ->Ybl en hp ac ->w2n hp<=w2n upper ->hi<=w2n(Yo ac) -> (forall p here,p<>replay ->p<>YCu ->lreach replay en p here ->exists roots protect,Ya here(strlit "cache")cache/\ YBp cache roots protect here) ->row_tables en.
Proof.
intros Men H Al Lim Row Bs Slot72 F9 Sw Sa Quiet Rda Lup Low Pairs p here D1 D2 D3 D4 Vis.
destruct(Pairs p here D1 D2 Vis)as(roots&protect&Cw& (hq&cr&peer&Hq&Lq&Ca&_&_&_& (Rcr&_) &_)).
destruct(YkLy en here cache row bs sw(Yo ac)p Men H Al Lim Row Bs Slot72 F9 Sw Sa D1 D2 D3 D4 Vis)as(_&Aw).
destruct(Quiet p here D1 D2 Vis)as((hz&Hz&Uz&_) &Keep).
assert(hz=hq)by(unfold Yn in Hq;rewrite Hq in Hz;injection Hz as X;congruence);subst hz.
exists hq,cr,ac;split;[exact Hq|split;[exact Lq|split;[rewrite Ca;exact Cw|split;[exact Rcr|split;[exact Aw|]]]]].
pose proof(path_mapped _ _ _ _ Men(Y8 _ _ _ _ Vis))as Mh.
refine(YlPw en here hp hq ac _ _ _(N.le_trans _ _ _ Lup Uz)Rda).
- rewrite(proj2 Mh),(proj2 Men);reflexivity.
- exact(QUd.reached_byte_order _ _ _ _(Y8 _ _ _ _ Vis)).
- intros b0 n0 a Seg Con.
pose proof(ready_segments_above en hp ac b0 n0 Rda Seg)as Lo0;pose proof(YSc en hp ac b0 n0 Rda Seg)as Hi0.
clear -Lo0 Hi0 Con Keep Lup Low;unfold YD in Con;pose proof(w2n_lt hp);apply Keep;lia.
Qed.
Theorem YlPy input ctxt s0 k:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in YjyO start(1+1) ->Yhl start -> (forall b,reached QG.entry_call start YaM b ->YlE YaM b(YjA start)Y8g) ->forall en,reached QG.entry_call start replay en ->1<=clock en ->row_tables en.
Proof.
intros D start Arch Pairs Frames en Re Cut.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YQ guestAst _ s0 D)).
pose proof(Yaa _ _ _ D)as Base.
destruct(Yfa start M Base(Yfb _(proj1 M)Pairs))as(U&P).
pose proof(path_mapped _ _ _ _ M Re)as Men.
  destruct(Yds6 start en(proj1 M)Re)as(e&site&caller&args&ls&rt&Block&At&Here&Enter&Een).
destruct(Yds2 e caller site args(path_mapped _ _ _ _ M Block)At Here)as(b&sys&before0&Beacon&Rs&Prefix0&End0).
pose proof(reached_trans _ _ _ _ _ _ Block Beacon)as Rb.
pose proof(path_mapped _ _ _ _ M Rb)as Mb.
assert(L:lreach YaM b site caller)by exact(ProofBatch0064.Qan0.lreach_compose _ _ _ _ _ _(YAH _ _ _ _ _ Prefix0)End0).
destruct before_root_checked as(Mark1&Mark2&Checked&Phrase).
destruct(YsW list_mark(strlit "compute_state_root")YaM list_site b caller site args Mark1 L Here)as(y&PathY&Ly).
pose proof(YAH _ _ _ _ _ PathY)as Lb.
pose proof(reached_trans _ _ _ _ _ _ Rb(Y8 _ _ _ _ Lb))as Ry.
pose proof(path_mapped _ _ _ _ M Ry)as My.
assert(Alive:1<=clock caller).
{ destruct Enter as(vs&_&_&A);lia. }
assert(Tc:1+1<=clock caller)by(rewrite Een in Cut;change(1<=clock caller-1)in Cut;lia).
assert(Ty:1+1<=clock y)by(pose proof(Yas _ _ _ _(Y8 _ _ _ _ Ly));lia).
  destruct(YdxL input ctxt s0 k en D Re U P Frames)as(ws&lo&hi&bs&storage&upper&cache&H&Al&Lim&Out&Placed&Gap&Layout).
pose proof Layout as(F1&F2&F3&F4&F5&Ws&F7&Bs&F9& (hc&row&Hc&Slot72&Row&Size) &Sw&Ready&Width&Floor).
assert(hc=cache)by(unfold Yn in Hc,H;rewrite Hc in H;injection H as X;exact X);subst hc.
destruct location_keys_checked as(_&_&CBs&_).
assert(BsY:FLOOKUP(globals y)(strlit "bs")=Some(ValWord bs)).
{ rewrite<-Bs,Een;change(FLOOKUP(globals y)(strlit "bs")=FLOOKUP(globals caller)(strlit "bs"));symmetry.
exact(proj2(Yaf _ _ CBs _ _ _ _(proj1 My)(proj1 YPM)(Y8 _ _ _ _ Ly))). }
  assert(WsBs:w2n ws+8<=w2n bs).
{ destruct(Yk4H input ctxt s0 k b sys 0 D U P Rb Rs ltac:(lia))as(w0&b0&lo0&hi0&Ws0&Bs0&Room&_).
assert(E1:FLOOKUP(globals en)(strlit "ws")=FLOOKUP(globals b)(strlit "ws")).
{ rewrite Een;exact(proj2(Yaf _ _ QdFw.witness_name_kept_here _ _ _ _(proj1 Mb)(proj1(proj2 YPM))(Y8 _ _ _ _ L))). }
assert(E2:FLOOKUP(globals en)(strlit "bs")=FLOOKUP(globals b)(strlit "bs")).
{ rewrite Een;exact(proj2(Yaf _ _ CBs _ _ _ _(proj1 Mb)(proj2(proj2 YPM))(Y8 _ _ _ _ L))). }
rewrite Ws,Ws0 in E1;injection E1 as ->;rewrite Bs,Bs0 in E2;injection E2 as ->;lia. }
  destruct(YsW Yds0(strlit "compute_state_root")list_site Yds1 y caller site args Mark2 Ly Here)as(before&Path&End).
pose proof(reached_trans _ _ _ _ _ _ Ry(Y8 _ _ _ _(YAH _ _ _ _ _ Path)))as Rbefore.
pose proof(path_mapped _ _ _ _ M Rbefore)as Mbefore.
assert(Entered:exists ll lt,QJ.entry_call y(strlit "build_block_access_list_rlp")[]listbody ll lt).
{ destruct YkB4 as(kk&sh&q&Es&_).
destruct(QdDo.lreach_first _ _ _ _ Ly)as[(E&_)|(r&u&Step&_)].
- rewrite E,Es in Here;destruct Here as(Bad&_);discriminate Bad.
- rewrite Es in Step;inversion Step as[| | | | | | |k1 s1 f1 a1 q1 st1 bd ll lt v1 u1 Enter1 _ _ _];subst.
exists ll,lt.
pose proof(QdF0.YXr y _[]bd ll lt listbody My Enter1 ltac:(vm_compute;do 2 eexists;reflexivity))as ->.
exact Enter1. }
destruct Entered as(ll&lt&Eq0).
pose proof(Ybz _ _ _ _ _ _ _ _ _ Ry YkB5 Eq0)as Rl.
destruct(Arch y[]ll lt bs Rl Eq0 Ty BsY)as(bo&arr&pl&rows&n&cell&Cat&Room&Reads).
pose proof Cat as(_& (idx&hj&key&log&owner&tab&Hj&_&Jy&_&_&_&LogBo&BoArr&_) &_).
set(low:=n2w(w2n log+YP):word 64).
assert(Lw:w2n low=w2n log+YP)by(unfold low;rewrite w2n_n2w;apply N.mod_small;pose proof(w2n_lt bo);lia).
pose proof(YjyM y bs bo arr pl rows n cell log low Reads Cat Room Jy Lw)as Band.
destruct(YkLp y bs bo arr pl rows n cell log low Reads Cat Room Jy Lw)as(hp&st&ac&Hy&Ty0&Rst&Rac).
set(J:=spared y bs low arr)in*.
set(P0:=fun s:S=>YkLm s hp bs st ac J).
assert(Frame:forall s t:S,Yj t=Yj s ->P0 s ->P0 t)by(intros s t E;exact(YkLo s t hp bs st ac J E)).
assert(Calls:YlE list_site y P0 YkB3).
{ intros q u f xs body ls1 rt1 Lq Hq Allowed Eq z r Body Own.
unfold YkB3 in Allowed;apply Bool.orb_true_iff in Allowed as[G|G];apply bool_decide_spec in G;subst f.
- destruct(YkB6 y q u xs Lq Hq)as(-> & -> & ->).
assert(Own1:P0 y)by exact(Frame(Yj y)y eq_refl Own).
apply(Frame z(Yj z)eq_refl).
pose proof(QdF0.YXr y _[]body ls1 rt1 listbody My Eq ltac:(vm_compute;do 2 eexists;reflexivity))as ->.
pose proof(Ybz _ _ _ _ _ _ _ _ _ Ry Hq Eq)as Rl1.
exact(YkLs start y z ls1 r bo arr pl rows n bs cell low hp st ac M Base Rl1 Body Cat Band Hy Rst Rac Own1).
- exact(Ydrw list_site y P0 _ q u _ xs body ls1 rt1(proj1 My) (YdsI list_site y P0 8(proj1 My))Lq Hq validation_preserves_block_state Eq z r Body Own). }
assert(Before:P0 before).
{ apply(Frame(Yj before)before eq_refl).
refine(Y70 list_site y P0(fun _=>false)Yds0 YkB3 _ _ _ _(proj1 My)_ Calls Path Checked(lr0 _ _)_).
- intros p No;discriminate No.
- exact(Frame y(Yj y)eq_refl Ty0). }
rewrite Phrase in End.
destruct(Yds5 before caller site args replay ls rt Mbefore End Here Enter)as(upper0&Hp&_&Out0&Heap&Mem&Dom&Byte&Glob&Grow&Cap).
rewrite<-Een in Out0,Heap,Mem,Dom,Byte,Glob.
unfold Ya in Out0,Out;rewrite Out in Out0;injection Out0 as<-.
pose proof Before as((h1&Hh1&Lh1&Lim1) &_).
assert(h1=upper)by(unfold Yn in Hp;rewrite Hh1 in Hp;injection Hp as X;exact X);subst h1.
assert(NotHeap:strlit "bs"<>strlit "heap_ptr")by discriminate.
assert(Ten:YkLm en hp bs st ac J).
{ refine(YkLn before en hp bs st ac J J Dom Byte _(Glob(strlit "bs")NotHeap)_ _ _ _ Before).
- exists(Yac upper(n2w 32));split;[exact Heap|specialize(Grow Lim1);lia].
- intros;now rewrite Mem.
- intros ? ? ? _ _;now rewrite Mem.
- intros ? ? ? _ _;now rewrite Mem.
- intros x Jx;split;[intros ? ? ? _ _;now rewrite Mem|exact Jx]. }
destruct Ten as(_&_&Bs88&Ss&Sa&Os&Oa&Rds&Rda&_).
pose proof(YXh input ctxt s0 k D)as Constants.
assert(Lup:w2n hp<=w2n upper)by exact Lh1.
destruct(YdxD start en cache upper bs storage ws lo hi M Base Constants U P Pairs Re H Al Lim Out Placed Gap Layout)as((bs2&row2&Row2&Size2&Bs2&Slot2&Items) &Fr&_).
rewrite Bs in Bs2;injection Bs2 as<-.
pose proof(replay_is_quiet start en cache upper bs storage ws lo hi M Base Constants U P Pairs Re H Al Lim Out Placed Gap Layout)as Quiet.
assert(Low:hi<=w2n(Yo ac))by lia.
refine(YlPx en cache upper bs(Yo storage)hi hp row ac Men H Al Lim(proj1 Row)Bs Slot72(N.le_trans _ _ _ F9(N.le_trans _ _ _(N.le_add_r _ 32)Gap))Sw Sa Quiet Rda Lup Low _).
intros p here D1 D2 Vis.
destruct(YduG start en here cache row2 bs ws lo hi p M Base Constants U P Re H Al Lim Row2 Size2 Bs Slot2 F7 ltac:(lia)Items Fr D1 D2 Vis)as(roots&Cw&_&_&Pr).
exists roots;eexists;exact(conj Cw Pr).
Qed.
Theorem YlPz:covered_starts(fun _ _ s0 k=>forall en,reached QG.entry_call(set_clock k s0)replay en ->1<=clock en ->row_tables en).
Proof.
refine(Ya8 _ _ _(Yab _ _ Ye5(Yab _ _ Ycn(Yab _ _ YkMA YkLD)))).
intros input ctxt s0 k(D& (_&Sites&_) &Arch& (_&_&_&_&Frames&_)).
exact(YlPy input ctxt s0 k D Arch Sites Frames).
Qed.
End QdgN.
Module QdgO.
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
Import QQ Qay QT QN QdH QaP Qab QeQ QbM Qr7 Qap Qbe QgI Qa7 Qa3F Qt2.
Import words alignment.
Import extra.
Import list.
Import SourceSemantics.
Import QaP QeQ Qay QbM QT QN Qds QeC Qm0 QGO QFy Qhc QGt QQ Qfo Qcg Qvu QJ.
Import alist.
Import Qhf.
Import QpU QeC Qeg Qat QiA.
Import QdKT Qa3F QM3 QdUr QnC.
Open Scope N_scope.
Open Scope hol_string_scope.
Import ListNotations.
Local Opaque evaluate Yi source_work.
Import QdIl.
Local Opaque evaluate Yi source_work.
  Definition has_60:N:=Eval vm_compute in match YafG 60(n2w 1)with Some p=>p|None=>0 end.
Lemma YlQ0 size(root:word 64):(size=20 \/size=28 \/size=32 \/size=52 \/size=60) ->exists p,YafG size root=Some p/\p<=has_60.
Proof.
intro Width;unfold YafG,YMj,YaYa;destruct(bool_decide(root=n2w 0));destruct Width as[->|[->|[->|[->| ->]]]];vm_compute;eexists;(split;[reflexivity|discriminate]).
Qed.
Example has_body_shape:loose(Yh guestFn_htab_has)=false/\settles(Yh guestFn_htab_has)=true/\quiet table_names(Yh guestFn_htab_has)=true/\ Qcg.floor_ok(Yh guestFn_htab_has)=true.
Proof. vm_compute;repeat split;reflexivity. Qed.
Lemma YlQ1 {F}(s t:state 64 F)r:mapped s ->evaluate(Yh guestFn_htab_has,s)=(r,t) ->alive r=true ->exists v,r=Some(panSem.Return v).
Proof.
intros M E A;destruct has_body_shape as(L&St&Q&_).
destruct(YkbR _ L _ _ _ E)as[Nb Nc];pose proof(YkbS _ St s t)as Nn.
destruct r as[[]|];cbn in A;try discriminate A;try contradiction;try congruence;try(eexists;reflexivity).
match type of A with Ydc ?a ?b=true=>destruct(Yc8 a b)as[->|];[|discriminate A]end.
destruct(quiet_ok(clock s)_ s t _(N.le_refl _)M Q E).
Qed.
Theorem YlQ2 {F} C(s:state 64 F)hp r:YGP s hp r ->has_heap s ->Ycl C s(Yh guestFn_htab_has)has_60.
Proof.
intros Rd Hp o t k E Nt W A.
pose proof Rd as(M&T&_&_& (_&Width&_&Data)).
destruct(YlQ1 s t o M E A)as[v ->].
destruct(YdS _ s t _(proj2(proj2(proj2 has_body_shape)))M Hp E eq_refl)as[Room Ht];split;[|exact Ht].
destruct Data as(_&_&_&_&_&pos&next&live&slots&Lay&Head&_&_&_&_&Shape).
pose proof Lay as(_&_&_&_&_&Len&_&_&Nodes&_).
assert(Sizes:Yaw r=20 \/Yaw r=28 \/Yaw r=32 \/Yaw r=52 \/Yaw r=60)by(unfold YlI in Width;tauto).
assert(Le:k<=has_60).
{ assert(Fit:Yaw r+32<dimword 64)by(destruct Sizes as[->|[->|[->|[->| ->]]]];vm_compute;reflexivity).
destruct Shape as[(_&Empty&_)|(_&root&tag& (Index&_))].
- destruct(YlQ0(Yaw r) (n2w 0)Sizes)as(p&Q&Lp);refine(N.le_trans _ _ _ _ Lp).
refine(YkMW s t _ _(n2w 0)live(fun x=>x)_ v k p M T Len Nodes _ _ Fit Q E W);[|intro Z;contradiction].
split;[|exact Empty].
destruct Lay as(_&_&_&_&_&_&_&_&_&_&S48).
pose proof(proj1 S48)as D48;pose proof(proj1(Head 64 next ltac:(cbn;auto)))as D64;rewrite(proj2 M)in*;exact(YkbL _ D48 D64).
- destruct Index as(_&_&_&_&_&_&Root& (Tree&Top&_) &_).
destruct(YlQ0(Yaw r)root Sizes)as(p&Q&Lp);refine(N.le_trans _ _ _ _ Lp).
exact(YkMW s t _ _ root live tag _ v k p M T Len Nodes Root(fun _=>conj Tree Top)Fit Q E W). }
pose proof(N.mul_le_mono_l _ _ C Room);lia.
Qed.
Print has_60.
End QdgO.
Module QdgP.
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
Import QT QJ QN QG.
Import words.
Import QG QQ QJ QN QT QU Qby QaH QaX Qad Qaq QaT QhI QbY Qab Qat QfS Qa9 QbX QfF Qgk Qap.
Import Qee.
Import option.
Import Qay QbM QaQ Q9v Qas Qt5 Qazy Qazz.
Import SiteTracker.
Import asm.
Import list.
Import alist.
Import QcK Q5r.
Import QiB QgE Qa2 Qa7 Qbe Qha.
Import Qf0 QgI QgM QzZ Qww.
Import QUk QgV.
Import ffi.
Import Qet Qwt Qlc.
Import Qg2 QtU Qpy.
Import QiF Qef Qnj.
Import Qkb QiP.
Import QNI QKL Qas QQf Qav Qat Qby QN QT QJ QU QG QQ QaX QaT Qab QbX.
Import finite_map alist.
Import panSem.
Import QN QT QJ.
Import panProps.
Import QG QbX QU QaX.
Import QNI QYN Qb1F QQ QaH Qgk QJ Qab QfF QN Qby.
Import Base.
Import Qas QaM Qgk QfF Qat Qad QU Qay Qby QiB QcYc QcYd QT QQ QaH QJ Qab QN QG.
Import HostMemory.
Import pan_commonProps.
Import QZg Qcoi QNI QdO QlO.
Import Qceo Qcep Qne Qq1 QoF QqG Qoz QM1 Qcfd Qcfc Qcfb QcfT Qcfg Qn4 Qcff Qcfa QrO QcfY QrK QcfX QrJ QcfW QrB QcTd Q8h Qas Qn8 Q1a Qlj QgQ Qh4 QcJ QcG QfF Q0O QnZ QaJ Qcfk Qcd4 Qcd1 Qcd2 Qcd3 Qcd6 Qcfl.
Import QcWv Q60 QfI QcXB Qcft Qcfs Qcg1 Qcg9 QcgG QlT QhK QhO QcZT QcYH.
Import Qx4 Qwz QiB.
Import QmD.
Import QbES QbBM QbBJ QbBL.
Import Qil SiteTracker.
Import Qdx Q8R QbR5 QQi.
Import Qf9 QZE Q8x QbBr QbBs QbBu QbBz QBR Qk2 QaQ Qq3 SiteEm.
Import QVF QmV QbR0 QbR1 QbR2 QbR3 QbR4 Qna Qng Qn2 QnN QjF QiK.
Import QbF.
Import QEx QwK QPT.
Import Qkz.
Import Q4J.
Import Qj5 Qgr.
Import Q17 Qgk Q0u QcK QHK QyN Q8y.
Import QeG QdH QoT.
Import QtL QF7 Qcs QPW QAJ QoL.
Import Qpy Qat Qa9.
Import QMs QKr QCO.
Import Qbp.
Import QmN Qsx Qhj QbY Qem QSF Qww QAw QaP Qf0 Qa2 QgE QbT.
Import Qet.
Import QgM.
Import ProtectedGlobal.
Import QaM Qlc Qaq QCF Quj QAR Qa3 QCl QCy QDk QkO QbX QtK QmZ.
Import MessageFields.
Import QIY.
Import Qav QG2 QHj QG QaH QT QU Qap QN QQ Qay Qum QbM QiZ Qab.
Import FrameIterationWork.
Import QJ Qee QR7.
Import Qad Qby QV0 Qvj Qgp Qbu QBh Qbe Qa7.
Import BBPc.
Import BBJump.
Import BBSwap.
Import QfW QXc.
Import Qar1 Qx4.
Import Qlc QhD QaX QgV.
Import QIY.
Import Q4G.
Import QAw QgE Qww.
Import QP5 QnC.
Import QEx QwK Qgp Qvj Q8G.
Import Qkz QP2 QF4 QUo.
Import QA1 QbOs Qbse.
Import QE1 QRk QbRq QfY Qbp QgQ Qee Qbu.
Import BBCopy.
Import QaJ Qat Qfp.
Import BBPc QXY.
Import Qwa.
Import Qow QOD Qha QhA Qkb QzZ QfF QUk QgM QbX Qr7 Qhl Qa9 Qef.
Import QcZW Qbsv.
Import Qbsg Qbh0 Q9a QbS4 QPW Qa2 Q9o QAJ QoL Qbsu Qbsh Qbh1 QbF Qup QcQM Q5F QcQk QcQN QaT QTR Qk2 Qdx QpI QSu Qas Qb5y Q9X Q9y Qb5z Qb60 QaM QtL QDq.
Import ProtectedGlobal.
Import RunInvCont.
Import SiteEm QiZ Qav PlacedSites Qs9 HandlerFam3 Qvw CoreSites2 SiteTracker Qjy QvR QkO QpM Qa7 Qe0 QsI QxC QaQ Qqf Qbe Qq3 CoreSites3.
Import QG QT QN QQ Qgk QaH QJ Qa3 Qay QaP Qab QU.
Import Qap FrameIterationWork.
Import QeG Qcs Qjc QcG Qby Qad Q2V QRp QcK Qaq.
Import QRp.
Import QUo Qlc.
Import RunInvCont.
Import Qdc QLM QhA QgV QiB QJZ QLT QLE QtK QEM Qx4 QEg QIQ.
Import QBf LowCells QKU.
Import QLq QMj QfS QLA QFD QdO QEC QMa QaM QhI QbY Qa9 QMb Qr5 QLL QL8 QMN QNy QN3 QN4 QNH QOg QOq Qg2 QMA Qet QgM Qwt QCF QAR QCl QCy QDk QOb QOo QgE QOF QNV QOp QOL QxR QeQ QiF Qnj Qha Qkb QiP.
Import QBR QFE QKJ QLB Qr8.
Import QEr RmdEffect ShaEffect.
Import QPe QJ7 QOR QDq QJf Qke.
Import Qkm.
Import Qwr QD2 QME QC5.
Import QwW Qmz FirstDirectRows QnC Qas Qhl.
Import Qat QEH.
Import QiN QTA QaT QjJ QRY QSu QcK Qdx Qby.
Import QbM Qum QF4.
Import SiteEm QiZ PlacedSites HandlerFam3 Qvw CoreSites2 Qjy QvR QkO QpM Qa7 Qe0 QsI QxC Qqf Qbe Qq3 CoreSites3 Qs9 Qk2 Qf9.
Import QJ0 LinDom LinRel.
Import QFt.
Import QP2 SiteTracker QbRO ProtectedGlobal.
Import QaQ QRk QhD QaJ Qav.
Import Qef.
Import Q7l QbRy QU.
Import QPP QQh Qow Qaq Quj QbX QCu.
Import QtL Qkz QVW QF7 Qadj Qab QeG Qay QaX QT Qqb QaMp QAJ QQ QCJ Qcs QzL QbLt Qbu Qup Qap Qad Qvj.
Import Qgp FrameIterationWork Qa3 Qbp QaP QaH QJ Qa2.
Import QAv QN QG QkV.
Import Qil QiK QnN QmD Qn2 QbF QmV QjF Qna Qng QT.
Import QU Qas QG QN QaH QJ.
Import FrameIterationWork.
Import Qa3 Qiq Qkh Qab QfW Qfp Ql5 QfY Qa2 QoP Qbp Qay QaP Qjv QQ QgZ.
Import BBPc BBJump BBSwap BBCopy Qee Qj5.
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
Import Qgr QmN QS7.
Import QcXW.
Import FrameIterationWork Qa3 QaP QhK Qn6 QqK.
Import QpX Qn4 Qoz QcQK QcRB QgQ Qay Qbu Qa2 Qrs QcJ Q1a Qlj QnZ QcSW Q0O Qne Qh4 QcU5 QpB Qcs.
Import BBCopy.
Import QoF Qn8 QgZ Qbp QaJ Qq6 QhO Qrn Qrk Qrt Qqc Qp7 Qp5 Qp6 Qyp QfI QcG.
Import Qc3z QJc QqO QuY QcII QXX QcIL QcIP Q6K Q1J Qc3y QkV Qh5 Q5d QUh.
Import Qcpy QciK Qcqh.
Import Qcpk Qcpl.
Import QeN QYj QBZ QKV QV6 Qef QYk QXB QUI QaM Qdc ProtectedGlobal QaX Qaq QhI QfS Qbe QlT QCf QlO QiF Qnj Qha QgV Qkb QiP.
Import QXL QX6.
Import QYm.
Import QM4 QYB QYO QdO Qab QaQ QT QU QQ QJ QN QED Qat QiN Qas QG QaT Qav Qad QDm Qt5 QNq QYJ QUL QPq QEc QWm Q0D Q0M Qyj Qa9 Qqh QQb Qchn QaH.
Import Q7r Q5P Qhv QSB QbY QfA QKn Qcpr QXq QPz QcqK Qsj Q9C.
Import QQb QcqP QG QJ QN QT QU QQ QbY Qad Qav Qh5.
Import QY9 QcqI QaX.
Import QaZc QaYF.
Import QQb.
Import Qa9.
Import QcK QaQ QU QED Qaq Qav Qdc Qlc QdO Qqh QJ Qab QQ QG QN QT Qad QaT QaJ QcvS QcvU Qctd QC6 Q5P Q1J Qat QdE8 Qc3r Qr5 QKn QcqK QPz QcqJ QcJ QdEE QcvM QcvY QcvZ QdDs QdDt QdDu QdE4.
Import Qh5 QeN ProtectedGlobal.
Import SiteTracker Q9C QXq.
Import QTO QTi Qyj Qsj Qhv QdE9 QdDo QaM Qao4 Qao3 Qao7 QdE7 QdEB QdEC QdEG QdEA QdEe QdF0 QdEy QdFw.
Import Qj2 QdIc QdBz Qaqw Qat QaJ Qap2 Qaqq Qaog.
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
Import QG Qgr Qay QN QT QQ QJ QbY QwD QpE Qhj Qa3 QaH.
Import FrameIterationWork Qsy Qa2 Qem.
Import Qfl Qj2 Qyl QaP QbT QbM.
Import Qyl Qys QdIc Qaqr Qaqq QalV Qanw Qaot.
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
Import QU QT QbT QQ QN QbM Qay.
Import extra.
Import SourceSemantics.
Import list.
Import Qsx QoT Qhj Qem Qzm QbT Qj2 Qet Qav QJ QeQ Qg2 QaP Qad Qm0 QdYQ QdYu Qcg QyO QAf QdYx.
Open Scope N_scope.
Local Opaque evaluate Yi.
Local Opaque root_lookup.
Local Abbreviation replay:=(Yh guestFn_compute_state_root).
Import QdYy QdZM QdZN Qder Qaq.
Import Qr8 QTR Qcg Qdez Qdf0 Qdf1 Qdf2 QdgL QdgN.
Open Scope N_scope.
  Definition YlQ3(YlQ4 YlQ5:N)f(args:list(exp 64)):option grade:=match args with| [Var Local t;RField 1 _;panLang.Const _]=>if bool_decide(f=strlit "htab_set")&&bool_decide(t=strlit "cache")then Some(QM3.YmN,0,YlQ4)else None| [Var Local t;RField 1 _]=>if bool_decide(f=strlit "htab_has")&&bool_decide(t=strlit "aw")then Some(QdgO.has_60,0,YlQ5)else None|_=>None end.
Definition YlQ6(p:prog 64):bool:=match p with panLang.Call _ f args|DecCall _ _ f args _=>match YlQ3 0 0 f args with Some _=>true|None=>false end|_=>false end.
Example sharp_scope:List.filter(fun d=>negb(YaD YlQ6 YfjD d))(functions guestAst)=[] /\ YlQ6 replay=false/\YlQ6 YCu=false/\YlQ6 Yqj=false/\YlQ6 YlPv=false.
Proof. vm_compute;repeat split;reflexivity. Qed.
Example set_proto:FLOOKUP Yi(strlit "htab_set")=Some([(strlit "t",One);(strlit "key",One);(strlit "value",One)],(Yh guestFn_htab_set,One)).
Proof. vm_compute;reflexivity. Qed.
Example has_proto:FLOOKUP Yi(strlit "htab_has")=Some([(strlit "t",One);(strlit "key",One)],(Yh guestFn_htab_has,One)).
Proof. vm_compute;reflexivity. Qed.
Lemma YlQ7 a b f args g:YlQ3 a b f args=Some g ->exists h,YlQ3 0 0 f args=Some h.
Proof.
unfold YlQ3;intro Q;repeat match type of Q with context[match ?y with _=>_ end]=>destruct y;try discriminate Q end;eexists;reflexivity.
Qed.
Lemma YlQ8 {F}(t:state 64 F):has_heap t ->room t=Qcz.room t+depth.
Proof.
intros(low&H);destruct(YkUp low t H)as(hp& (hq&Hq&Lo&Hi) &R).
pose proof(Ytr t hq Hq Hi)as Eq;unfold Qcz.room,room,lift in*;destruct(N.ltb_spec(w2n Yy)(YoG(globals t)));lia.
Qed.
Lemma YlQ9 {F}C(s:state 64 F)f args a x:(forall body ls rt,QJ.entry_call s f args body ls rt ->has_heap(set_locals ls(dec_clock s)) /\ QiA.Ycl C(set_locals ls(dec_clock s))body a/\QbT.Ybq(set_locals ls(dec_clock s))body x) ->YlMv C s f args a 0 x.
Proof.
intros All body ls rt En r t k E Nt W;destruct(All body ls rt En)as(Hh&Al&Flat).
change(room s)with(room(set_locals ls(dec_clock s))).
destruct r as[[]|];try(pose proof(Flat _ _ _ E Nt W);lia).
destruct(Al _ _ _ E Nt W eq_refl)as(Le&Ht).
rewrite(YlQ8 _ Hh),(YlQ8 _ Ht),!N.mul_add_distr_l;lia.
Qed.
Section Site.
Variable en:state 64 HostMemory.HostMemory.
Variable C:N.
Variable callee:mlstring ->option N.
Variables YlQ4 YlQ5:N.
Hypothesis Men:mapped en.
Hypothesis Tables:row_tables en.
Hypothesis Rate:12<=C.
Hypothesis Env:Yhi replay en callee.
Hypothesis Fset:callee(strlit "htab_set")=Some YlQ4.
Hypothesis Fhas:callee(strlit "htab_has")=Some YlQ5.
Lemma YlQA p s f args g:reached replay en p s ->YJ p f args ->YlQ3 YlQ4 YlQ5 f args=Some g ->lreach replay en p s/\p<>replay/\p<>YCu/\p<>Yqj/\p<>YlPv.
Proof.
intros R Here Q.
assert(Mark:YlQ6 p=true).
{ destruct(YlQ7 _ _ _ _ _ Q)as(h&Qh);destruct p;cbn[YJ]in Here;try contradiction;destruct Here as[-> ->];cbn[YlQ6];rewrite Qh;reflexivity. }
destruct sharp_scope as(Scope&N1&N2&N3&N4).
split;[|repeat split;intros ->;congruence].
refine(YMt YlQ6 YfjD replay en p s _(proj1 root_member_scope)(proj2 root_member_scope)(proj1 Men)R Mark).
apply forallb_forall;intros d Id;destruct(YaD YlQ6 YfjD d)eqn:E;[reflexivity|].
assert(Bad:List.In d(List.filter(fun d=>negb(YaD YlQ6 YfjD d))(functions guestAst)))by(apply filter_In;split;[exact Id|now rewrite E]).
rewrite Scope in Bad;destruct Bad.
Qed.
Theorem YlQB p s f args a d x:reached replay en p s ->mapped s ->YJ p f args ->YlQ3 YlQ4 YlQ5 f args=Some(a,d,x) ->YlMv C s f args a d x.
Proof.
intros R M Here Q;destruct(YlQA p s f args _ R Here Q)as(Vis&D1&D2&D3&D4).
destruct(Tables p s D1 D2 D3 D4 Vis)as(hp&cr&ar&Hp&Lim&Cw&Rcr&Aw&Rar).
assert(Step:forall body ls rt,QJ.entry_call s f args body ls rt ->child_run p s body(set_locals ls(dec_clock s))).
{ clear -Here;intros body ls rt En;destruct p;cbn[YJ]in Here;try contradiction;destruct Here as[-> ->];[exact(called_run _ _ _ _ _ _ _ En)|exact(bound_run _ _ _ _ _ _ _ _ _ En)]. }
pose proof(fun u body ls rt Cu En=>call_cost replay en callee Env p f args s u body ls rt R M Cu(Step body ls rt En)En)as Flat.
assert(Heap:has_heap s)by exact(ex_intro _ 0(ex_intro _ hp(conj Hp(conj(N.le_0_l _)Lim)))).
assert(Ready:forall ls r,Ybl s hp r ->Ya(set_locals ls(dec_clock s))(strlit "t")(Yo r) ->QnC.YGP(set_locals ls(dec_clock s))hp r)by(intros ls r Rr T;split;[exact M|split;[exact T|split;[exact Hp|split;[exact Lim|exact(YlPw s(set_locals ls(dec_clock s))hp hp r eq_refl eq_refl(fun _ _ _ _ _=>eq_refl)(N.le_refl _)Rr)]]]]).
pose proof(proj1 M)as Code.
unfold YlQ3 in Q.
destruct args as[|[] [|[] [|[] [|]]]];try discriminate Q;repeat match type of Q with context[match ?y with _=>_ end]=>is_var y;destruct y;try discriminate Q end.
- destruct(bool_decide(f=strlit "htab_has"))eqn:A1;[|discriminate Q];destruct(bool_decide(_=strlit "aw"))eqn:A2;[|discriminate Q].
apply bool_decide_spec in A1,A2;subst;injection Q as<- <- <-.
apply YlQ9;intros body ls rt En.
destruct(YdG s _ _ body ls rt _ _ _ 0%nat _ _ Code En has_proto eq_refl eq_refl)as(tb&Eb&Ev&T);subst body.
change(Ya s(strlit "aw")tb)in Ev;unfold Ya in Ev,Aw;rewrite Aw in Ev;injection Ev as<-.
split;[exact Heap|split;[exact(QdgO.YlQ2 C _ hp ar(Ready ls ar Rar T)Heap)|exact(Flat _ _ _ _ Fhas En)]].
- destruct(bool_decide(f=strlit "htab_set"))eqn:A1;[|discriminate Q];destruct(bool_decide(_=strlit "cache"))eqn:A2;[|discriminate Q].
apply bool_decide_spec in A1,A2;subst;injection Q as<- <- <-.
apply YlQ9;intros body ls rt En.
destruct(YdG s _ _ body ls rt _ _ _ 0%nat _ _ Code En set_proto eq_refl eq_refl)as(tb&Eb&Ev&T);subst body.
destruct(YdG s _ _ _ ls rt _ _ _ 2%nat _ _ Code En set_proto eq_refl eq_refl)as(v&_&_&V).
change(Ya s(strlit "cache")tb)in Ev;unfold Ya in Ev,Cw;rewrite Cw in Ev;injection Ev as<-.
split;[exact Heap|split;[exact(QM3.YkbU C _ hp cr _ Rate(Ready ls cr Rcr T)Heap V)|exact(Flat _ _ _ _ Fset En)]].
Qed.
End Site.
End QdgP.
Module QdgQ.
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
Import QT Qa8 Qao QQ QN QbM.
Import extra.
Import SourceSemantics.
Import list.
Import Qsx QoT Qhj Qem Qzm Qj2 QJ QeQ Qao Qg2 QaP Qm0 QdYQ QdYu Qcg QyO QAf QdYx.
Open Scope N_scope.
Local Opaque evaluate Yi.
Local Opaque root_lookup.
Local Abbreviation replay:=(Yh guestFn_compute_state_root).
Import QdYy QdZM QdZN Qder.
Import Qdev.
Import Qdez.
Import Qwh.
  Definition zero_price:N:=11200000000000.
Section Zero.
Context {F:Type} (root:prog 64)(start:state 64 F).
Let tariff:=over QdgJ.small_table.
Hypothesis Env:Yhi root start tariff.
Lemma YlQC p s f args n:reached root start p s ->mapped s ->tariff f=Some n -> (forall body ls rt,QJ.entry_call s f args body ls rt ->child_run p s body(set_locals ls(dec_clock s))) ->YlMv 0 s f args n 0 0.
Proof.
intros R M Q Step body ls rt En r t k E Nt W.
pose proof(call_cost root start tariff Env p _ args s n body ls rt R M Q(Step _ _ _ En)En r t k E Nt W).
destruct r as[[]|];lia.
Qed.
Lemma YlQD p(s:state 64 F)a b:reached root start p s ->mapped s ->let args:=[a;b;panLang.Const(n2w 20);panLang.Const(n2w 0);panLang.Const(n2w 0)]in(forall body ls rt,QJ.entry_call s(strlit "mpt_set")args body ls rt ->child_run p s body(set_locals ls(dec_clock s))) ->YlMv 0 s(strlit "mpt_set")args zero_price 0 0.
Proof.
intros R M args Step body ls rt En r t k E Nt W.
pose proof(reached_child _ _ _ _ _ _ R(Step _ _ _ En))as At.
destruct En as(vs&Args&L&Ck).
rewrite(proj1 M)in L;unfold lookup_code in L.
assert(D:FLOOKUP Yi(strlit "mpt_set")=Some([(strlit "m",One);(strlit "key",One);(strlit "klen",One);(strlit "vptr",One);(strlit "vlen",One)],(Yh guestFn_mpt_set,One)))by(vm_compute;reflexivity).
rewrite D in L;destruct(andb _ _)in L;[injection L as<- <- <-|discriminate L].
unfold args in Args;cbn[extra.OPT_MMAP]in Args.
destruct(eval s a)as[va|];[|discriminate Args];destruct(eval s b)as[vb|];[|discriminate Args];injection Args as<-.
set(en:=set_locals _(dec_clock s))in E,W,At.
assert(Me:mapped en)by exact M.
assert(G:gains 0 en(Yh guestFn_mpt_set)zero_price 0 0).
{ cbn[Yh guestFn_mpt_set]in At|-*.
eapply YlMy with(a:=YA(Yh guestFn_mpt_set)+(56156+11100000000000))(x:=0);[vm_compute;discriminate|lia|].
eapply YlN3 with(a:=56156)(b:=11100000000000)(d:=0)(e:=0)(x:=0)(y:=0);[| |exact Me].
- refine(YlQC _ _ _ _ _ At Me _(fun body ls rt En=>bound_run _ _ _ _ _ _ _ _ _ En));vm_compute;reflexivity.
- intros u z v Eq Step0 Mz;subst u.
pose proof(reached_child _ _ _ _ _ _ At Step0)as A.
lazymatch type of A with reached _ _ ?q _=>eapply YlMy with(a:=YA q+(1+(11050000000000+100)))(x:=0);[vm_compute;discriminate|lia|]end.
apply YlN0;intros y Y Sh.
pose proof(reached_child _ _ _ _ _ _ A(dec_run _ _ _ _ _ _ Y Sh))as B.
eapply YlN1 with(a:=11050000000000)(b:=100)(d:=0)(e:=0)(x:=0)(y:=0).
+pose proof(reached_child _ _ _ _ _ _ B(seq_left_run _ _ _))as I.
lazymatch type of I with reached _ _(If ?g ?j ?l) ?st=>assert(Test:eval st g=Some(ValWord(n2w 1)))by(unfold en;vm_compute;reflexivity);eapply YlMy with(a:=YA(If g j l)+N.max 11040000000000 0)(x:=0);[vm_compute;discriminate|lia|]end.
eapply YlN2 with(a:=11040000000000)(b:=0)(x:=0)(y:=0);[|rewrite Test;intro Bad;injection Bad as Bad;vm_compute in Bad;discriminate].
intros w U Nz;lazymatch type of I with reached _ _(If ?g ?j ?l) ?st=>pose proof(branch_run g j l st w U)as H end.
destruct(bool_decide(w=n2w 0))eqn:Z in H;[apply bool_decide_spec in Z;contradiction|];cbn[negb]in H.
pose proof(reached_child _ _ _ _ _ _ I H)as J.
eapply YlMy with(a:=YA(match Yh guestFn_mpt_set with DecCall _ _ _ _(Dec _ _ _(Seq(If _ j _)_))=>j|_=>panLang.Skip end)+11023306451319)(x:=0);[vm_compute;discriminate|lia|].
apply YlN4;[reflexivity|].
refine(YlQC _ _ _ _ _ J Mz _(fun body ls rt En=>called_run _ _ _ _ _ _ _ En));vm_compute;reflexivity.
+intros u Run;pose proof(reached_child _ _ _ _ _ _ B(seq_right_run _ _ _ _ Run))as T.
intros o fin n Run2 Ok Nw.
lazymatch type of T with reached _ _ ?q ?st=>let z:=eval vm_compute in(normal_quote_using(fun _ _=>None)tariff q)in lazymatch z with Some ?sz=>assert(Q:normal_quote_using(fun _ _=>None)tariff q=Some sz)by(vm_compute;reflexivity)end;pose proof(YMu root start _ _ Env q _ ltac:(cbn;auto)Q st o fin n T(YI _ _ _ _ Run Mz)Run2 Ok Nw)end.
destruct o as[[]|];cbn[left];lia. }
specialize(G r t k E Nt W);destruct r as[[]|];cbn[left]in*;lia.
Qed.
End Zero.
End QdgQ.
Module QdgR.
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
Import QT Qao QQ QN QbM Qay.
Import extra.
Import SourceSemantics.
Import list.
Import Qsx QoT Qhj Qem Qzm Qj2 QJ QeQ Qao Qg2 QaP QkT Qm0 QdYQ QdYu Qcg QyO QAf QdYx.
Open Scope N_scope.
Local Opaque evaluate Yi.
Local Opaque root_lookup.
Local Abbreviation replay:=(Yh guestFn_compute_state_root).
Import QdYy QdZM QdZN Qdeq Qder Qdev.
Import Qdey Qdez Qdf0 QdgQ.
Definition zap(args:list(exp 64)):bool:=match args with|[_;_;panLang.Const k;panLang.Const a;panLang.Const b]=>bool_decide(k=n2w 20/\ a=n2w 0/\ b=n2w 0) |_=>false end.
Lemma YlQE args:zap args=true ->exists a b,args=[a;b;panLang.Const(n2w 20);panLang.Const(n2w 0);panLang.Const(n2w 0)].
Proof.
unfold zap;repeat match goal with|-context[match ?y with _=>_ end]=>is_var y;destruct y;try discriminate end.
intro H;apply bool_decide_spec in H as[-> [-> ->]];eauto.
Qed.
Section Quote.
Variable C extra win:N.
Variable marks:prog 64 ->option N.
Variables base:prog 64 ->option N.
Variables callee price bodies:mlstring ->option N.
Definition set_bytes(args:list(exp 64)):N:=match args with[_;_;panLang.Const k;_;_]=>if w2n k=?32 then 64 else if w2n k=?20 then 40 else 0|_=>0 end.
Definition call_rate f args:option grade:=if bool_decide(f=strlit "mpt_set")then if set_bytes args=?0 then None else match callee f with Some u=>Some((if zap args then zero_price else u),C*set_bytes args,0)|None=>None end else match bodies f with Some u=>if bool_decide(f=strlit "mpt_from_witness")then Some(win,0,u)else Some(u,0,0)|None=>if QdYQ.heap_checked f then match price f with Some u=>Some(u,C*QdYQ.alloc_bytes f args,extra)|None=>None end else None end.
Fixpoint gain_quote(p:prog 64):option grade:=match marks p with Some n=>Some(n,0,0)|None=>match p with|Dec _ _ _ q=>option_map(YlN7(YA p))(gain_quote q) |DecCall _ _ f args q=>YlNA(YlN8(YA p))(call_rate f args)(gain_quote q) |Seq a b=>YlNA(YlN8 1)(gain_quote a)(gain_quote b) |If _ a b=>YlNA(YlN9(YA p))(gain_quote a)(gain_quote b) |panLang.Call(Some(dst,None))f args=>if YlMt dst then option_map(YlN7(YA p))(call_rate f args)else None|_=>match base p with Some n=>Some(n,0,0)|None=>None end end end.
Context {F:Type}.
Variable root:prog 64.
Variable start:state 64 F.
Hypothesis Env:Yhi root start callee.
Hypothesis Erase:Yhi root start(Qwh.over QdgJ.small_table).
Hypothesis Plain:forall p a,base p=Some a ->paid C root start p a.
Hypothesis Bodies:forall p s f args body ls rt u,reached root start p s ->mapped s ->bodies f=Some u ->child_run p s body(set_locals ls(dec_clock s)) ->QJ.entry_call s f args body ls rt ->pays C(set_locals ls(dec_clock s))body u.
Hypothesis Wins:forall p s args body ls rt,reached root start p s ->mapped s ->child_run p s body(set_locals ls(dec_clock s)) ->QJ.entry_call s(strlit "mpt_from_witness")args body ls rt ->forall v t k,evaluate(body,set_locals ls(dec_clock s))=(Some(panSem.Return v),t) ->source_work YA body(set_locals ls(dec_clock s))=Some k ->k+C*room t<=win+C*room s.
Hypothesis Calls:forall p s f args body ls rt a,reached root start p s ->mapped s ->price f=Some a ->child_run p s body(set_locals ls(dec_clock s)) ->QJ.entry_call s f args body ls rt ->forall r t k,evaluate(body,set_locals ls(dec_clock s))=(r,t) ->r<>Some TimeOut ->source_work YA body(set_locals ls(dec_clock s))=Some k ->k<=a+match r with Some(panSem.Return _)=>0|_=>extra end.
Lemma set_room(s:state 64 F)args:mapped s ->set_bytes args<>0 ->takes s(strlit "mpt_set")args(set_bytes args).
Proof.
intros M Nz;unfold set_bytes in*.
repeat match goal with|-context[match ?y with _=>_ end]=>is_var y;destruct y;try contradiction end.
match goal with|-context[w2n ?k=?32]=>destruct(N.eqb_spec(w2n k)32)as[E|_];[assert(k=n2w 32)as->by(rewrite<-(n2w_w2n k),E;reflexivity);exact(set_takes s _ _ _ _ M)|];destruct(N.eqb_spec(w2n k)20)as[E|_];[assert(k=n2w 20)as->by(rewrite<-(n2w_w2n k),E;reflexivity);exact(YlMs s _ _ _ _ M)|contradiction]end.
Qed.
Lemma rate_sound p s f args a d x:reached root start p s ->mapped s ->call_rate f args=Some(a,d,x) -> (forall body ls rt,QJ.entry_call s f args body ls rt ->child_run p s body(set_locals ls(dec_clock s))) ->YlMv C s f args a d x.
Proof.
intros R M Q Step body ls rt En r t k E Nt W;unfold call_rate in Q.
destruct(bool_decide _)eqn:Fe.
- apply bool_decide_spec in Fe;subst f.
destruct(N.eqb_spec(set_bytes args)0)as[|Nz];[discriminate Q|].
destruct(callee _)as[u|]eqn:Cu;[|discriminate Q];injection Q as<- <- <-.
assert(Le:k<=(if zap args then zero_price else u)).
{ destruct(zap args)eqn:Z.
- apply YlQE in Z as(b1&b2& ->).
pose proof(YlQD root start Erase p s b1 b2 R M Step body ls rt En r t k E Nt W)as L;destruct r as[[]|];lia.
- exact(call_cost root start callee Env p _ args s u body ls rt R M Cu(Step _ _ _ En)En r t k E Nt W). }
destruct r as[[]|];try lia.
pose proof(set_room s args M Nz body ls rt _ t En E)as Up.
pose proof(N.mul_le_mono_l _ _ C Up);lia.
- destruct(bodies f)as[u|]eqn:Bu.
+pose proof(Bodies p s f args body ls rt u R M Bu(Step _ _ _ En)En r t k E Nt W)as Le.
change(room(set_locals ls(dec_clock s)))with(room s)in Le.
destruct(bool_decide(f=strlit "mpt_from_witness"))eqn:Which;injection Q as<- <- <-.
*apply bool_decide_spec in Which;subst f.
destruct r as[[| | | |v| | ]|];cbn[left]in Le;try lia.
pose proof(Wins p s args body ls rt R M(Step _ _ _ En)En v t k E W);lia.
*destruct r as[[]|];cbn[left]in Le;lia.
+destruct(QdYQ.heap_checked f)eqn:Hc;[|discriminate Q];destruct(price f)as[u|]eqn:Pu;[|discriminate Q];injection Q as<- <- <-.
pose proof(Calls p s f args body ls rt u R M Pu(Step _ _ _ En)En r t k E Nt W)as Le.
destruct r as[[]|];try lia.
pose proof(Qdew.args_take s f args M Hc body ls rt _ t En E)as Up.
pose proof(N.mul_le_mono_l _ _ C Up);lia.
Qed.
Lemma gain_sound p:(forall q m,List.In(q,m)(marked_regions marks p) ->paid C root start q m) ->forall a d x,gain_quote p=Some(a,d,x) ->forall s,reached root start p s ->mapped s ->gains C s p a d x.
Proof.
revert p;fix rec 1;intros p Mk a d x Q s R M.
assert(Holes:match marks p with Some m=>paid C root start p m|None=>True end).
{ destruct(marks p)eqn:E;[|exact I];apply Mk;destruct p;cbn[marked_regions];rewrite E;left;reflexivity. }
destruct p;cbn[gain_quote]in Q;destruct(marks _)as[mk0|]eqn:Em;try(injection Q as<- <- <-;exact(YlMx C s _ _(Holes s R M))).
all:clear Holes;cbn[marked_regions]in Mk;rewrite Em in Mk.
all:try solve[destruct(base _)as[n|]eqn:B;[injection Q as<- <- <-;exact(YlMx C s _ _(Plain _ _ B s R M))|discriminate Q]].
- destruct(gain_quote p)as[[[b y]z]|]eqn:B;[|discriminate Q];injection Q as<- <- <-.
apply YlN0;intros v V Sh;refine(rec p Mk _ _ _ B _ _ _).
+exact(reached_child _ _ _ _ _ _ R(dec_run _ _ _ _ _ _ V Sh)).
+exact M.
- destruct(gain_quote p1)as[[[a1 d1]x1]|]eqn:B1;[|discriminate Q];destruct(gain_quote p2)as[[[a2 d2]x2]|]eqn:B2;[|discriminate Q];injection Q as<- <- <-.
apply YlN1.
+exact(rec p1(fun q m In=>Mk q m(List.in_or_app _ _ _(or_introl In)))_ _ _ B1 s(reached_child _ _ _ _ _ _ R(seq_left_run _ _ _))M).
+intros u Run;exact(rec p2(fun q m In=>Mk q m(List.in_or_app _ _ _(or_intror In)))_ _ _ B2 u(reached_child _ _ _ _ _ _ R(seq_right_run _ _ _ _ Run))(YI _ _ _ _ Run M)).
- destruct(gain_quote p1)as[[[a1 d1]x1]|]eqn:B1;[|discriminate Q];destruct(gain_quote p2)as[[[a2 d2]x2]|]eqn:B2;[|discriminate Q];injection Q as<- <- <-.
apply YlN2.
+intros w W Nz;apply YlMz;refine(rec p1(fun q m In=>Mk q m(List.in_or_app _ _ _(or_introl In)))_ _ _ B1 s _ M).
pose proof(branch_run e p1 p2 s w W)as Step;destruct(bool_decide(w=n2w 0))eqn:Z in Step;[exfalso;apply Nz,(proj1(bool_decide_spec _)Z)|];cbn[negb]in Step;exact(reached_child _ _ _ _ _ _ R Step).
+intros W;apply YlMz;refine(rec p2(fun q m In=>Mk q m(List.in_or_app _ _ _(or_intror In)))_ _ _ B2 s _ M).
pose proof(branch_run e p1 p2 s _ W)as Step;destruct(bool_decide(_=n2w 0))eqn:Z in Step;[|exfalso;pose proof(proj2(bool_decide_spec _)(eq_refl(n2w 0:word 64)))as Z';congruence];cbn[negb]in Step;exact(reached_child _ _ _ _ _ _ R Step).
- destruct o as[[dst[h|]]|];try solve[destruct(base _)as[n|]eqn:B;[injection Q as<- <- <-;exact(YlMx C s _ _(Plain _ _ B s R M))|discriminate Q]].
destruct(YlMt dst)eqn:Loc;[|discriminate Q];destruct(call_rate _ _)as[[[b y]z]|]eqn:B;[|discriminate Q];injection Q as<- <- <-.
apply YlN4;[exact Loc|];exact(rate_sound _ s _ _ _ _ _ R M B(fun body ls rt En=>called_run _ _ _ _ _ _ _ En)).
- destruct(call_rate _ _)as[[[a1 d1]x1]|]eqn:B1;[|discriminate Q];destruct(gain_quote p)as[[[a2 d2]x2]|]eqn:B2;[|discriminate Q];injection Q as<- <- <-.
eapply YlN3;[exact(rate_sound _ s _ _ _ _ _ R M B1(fun body ls rt En=>bound_run _ _ _ _ _ _ _ _ _ En))| |exact M].
intros u z v Eq Step Mz;refine(rec p Mk _ _ _ B2 u(reached_child _ _ _ _ _ _ R Step)_);rewrite Eq;exact Mz.
Qed.
Lemma gain_row p a d x:stays p=true ->(forall q m,List.In(q,m)(marked_regions marks p) ->paid C root start q m) ->gain_quote p=Some(a,d,x) ->row_bound C root start p(a-d) (x+d).
Proof. intros Nc Mk Q;apply YlN5;[exact Nc|intros s R M;apply YlMz;exact(gain_sound p Mk a d x Q s R M)]. Qed.
End Quote.
End QdgR.
Module QdgS.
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
Import QT Qao QQ QN QbM Qay.
Import extra.
Import SourceSemantics.
Import list.
Import Qsx QoT Qhj Qem Qzm Qj2 QJ QeQ Qao Qbq Qg2 QaP QkT Qm0 QdYQ QdYu Qcg QdZF QyO QAf QdYx.
Open Scope N_scope.
Local Opaque evaluate Yi.
Local Opaque root_lookup.
Local Abbreviation replay:=(Yh guestFn_compute_state_root).
Import QdYy QdZM QdZN Qdeq Qder Qdez Qdf0 Qdf1 Qdf2.
  Import QdgR.
Section Short.
Variable win:N.
Definition row_quote c extra callee price za w marks p:=gain_quote c extra win marks(Qdew.ordinary callee)callee price(YlNC za w)p.
Definition root_grades price extra L c za callee w:=bind(heap_quote c callee no_marks(paying za)copy_slot) (fun d=>bind(heap_quote c callee(mslot(slot_fee c d)) (paying za)slot_row) (fun r=>bind(heap_quote c callee no_marks(paying za)YkLR) (fun t=>bind(row_quote c extra callee price za w(mark_at "pass" (pass_cost r L t))storage_row) (fun g1=>bind(row_quote c extra callee price za w no_marks YEU) (fun g3=>bind(row_quote c extra callee price za w no_marks account_row) (fun g4=>bind(heap_quote c callee no_marks(paying za)YSI) (fun e=>Some(g1,g3,g4,e)))))))).
Definition root_with(g3:grade)price extra available L c za callee w:=bind(root_grades price extra L c za callee w) (fun g=>let '(g1,_,g4,e):=g in region_quote(mark_at "cap" (exit_cost(risk g1) (N.max(risk g3)(risk g4))available(spent g1) (spent g3) (spent g4)w e L c))no_loops callee replay).
Section Composition.
Context {F:Type}.
Variable root:prog 64.
Variable start:state 64 F.
Variables L C w za available:N.
Variable callee:mlstring ->option N.
Hypothesis small:L<2^63.
Hypothesis Counts:YUS root start L.
Hypothesis Env:Yhi root start callee.
Hypothesis Erase:Yhi root start(Qwh.over QdgJ.small_table).
Hypothesis Alloc:callee(strlit "alloc")=Some 84.
Hypothesis Min:callee(strlit "u256_to_be_min")=Some 10000.
Hypothesis Rootp:paid C root start(Yh guestFn_mpt_root)za.
Let Paying:=root_body_pays root start C za Rootp.
Variable witness_flat:N.
Hypothesis Fund:forall s,reached root start mpt_in s ->mapped s ->pays C s mpt_in witness_flat.
Hypothesis Space:forall s,reached root start YG5 s ->room s<=available.
Variable price:mlstring ->option N.
Variable extra:N.
Hypothesis Calls:forall p s f args body ls rt a,reached root start p s ->mapped s ->price f=Some a ->child_run p s body(set_locals ls(dec_clock s)) ->QJ.entry_call s f args body ls rt ->forall r t k,evaluate(body,set_locals ls(dec_clock s))=(r,t) ->r<>Some TimeOut ->source_work YA body(set_locals ls(dec_clock s))=Some k ->k<=a+match r with Some(panSem.Return _)=>0|_=>extra end.
Lemma bodies_pay p s f args body ls rt u:reached root start p s ->mapped s ->YlNC za witness_flat f=Some u ->child_run p s body(set_locals ls(dec_clock s)) ->QJ.entry_call s f args body ls rt ->pays C(set_locals ls(dec_clock s))body u.
Proof.
intros R M Q Step En;unfold YlNC in Q.
pose proof(reached_child _ _ _ _ _ _ R Step)as Rb.
destruct(bool_decide(f=strlit "mpt_root"))eqn:A.
- apply bool_decide_spec in A;subst f;injection Q as<-.
pose proof(Yte _ _ _ _ _ _ _ M En root_code)as ->;exact(Rootp _ Rb M).
- destruct(bool_decide(f=strlit "mpt_from_witness"))eqn:B;[|discriminate Q];apply bool_decide_spec in B;subst f;injection Q as<-.
pose proof(Yte _ _ _ _ _ _ _ M En mpt_code)as ->;exact(Fund _ Rb M).
Qed.
Hypothesis Fast:forall s,reached root start mpt_in s ->mapped s ->forall v t j,evaluate(mpt_in,s)=(Some(panSem.Return v),t) ->source_work YA mpt_in s=Some j ->j+C*room t<=win+C*room s.
Lemma YlQF p s args body ls rt:reached root start p s ->mapped s ->child_run p s body(set_locals ls(dec_clock s)) ->QJ.entry_call s(strlit "mpt_from_witness")args body ls rt ->forall v t k,evaluate(body,set_locals ls(dec_clock s))=(Some(panSem.Return v),t) ->source_work YA body(set_locals ls(dec_clock s))=Some k ->k+C*room t<=win+C*room s.
Proof.
intros R M Step En.
pose proof(Yte _ _ _ _ _ _ _ M En mpt_code)as ->.
exact(Fast _(reached_child _ _ _ _ _ _ R Step)M).
Qed.
Variable touched:grade.
Hypothesis Touched:row_bound C root start YEU(spent touched) (risk touched).
Lemma split_with_row n:root_with touched price extra available L C za callee witness_flat=Some n ->YbZ root start replay n.
Proof.
intros Q;unfold root_with in Q;apply bind_some in Q as([[[g1 g3]g4]e] &G&Q);unfold root_grades in G.
pose proof(fun p m=>YP2 root start no_marks callee p m Env(unmarked _ p))as Plain.
assert(None1:forall p q m,List.In(q,m)(marked_regions no_marks p) ->False).
{ fix rec 1;intros p q m In;destruct p;cbn[marked_regions no_marks]in In;try exact In;try exact(rec _ _ _ In);try(apply in_app_or in In as[In|In];exact(rec _ _ _ In)).
destruct o as[[dst[[tag[key h]]|]]|];try exact In;exact(rec _ _ _ In). }
apply bind_some in G as(d&Qd&G);apply bind_some in G as(r&Q0&G);apply bind_some in G as(t&Qt&G).
apply bind_some in G as(h1&Q1&G);apply bind_some in G as(h3&Q3&G);apply bind_some in G as(h4&Q4&G);apply bind_some in G as(h5&Qe&G);injection G as<- <- <- <-.
assert(Copy:paid C root start copy_slot d)by exact(quote_marks C root start callee Env no_marks(paying za)Paying _ _(fun q m In=>False_ind _(None1 _ _ _ In))Qd).
assert(Slot:paid C root start slot_row r).
{ refine(quote_marks C root start callee Env _(paying za)Paying _ _ _ Q0);intros q m In.
rewrite slot_marks in In;destruct In as[[= <- <-]|[]];exact(slot_paid root start C callee Env Alloc Min d Copy). }
assert(Pass:paid C root start YY9(pass_cost r L t)).
{ refine(heap_pass root start L C small Counts r t _ _);[exact Slot|exact(quote_marks C root start callee Env no_marks(paying za)Paying _ _(fun q m In=>False_ind _(None1 _ _ _ In))Qt)]. }
assert(Cheap:forall p a,Qdew.ordinary callee p=Some a ->paid C root start p a).
{ intros p a H s R M;unfold Qdew.ordinary in H;destruct(arena_check heap_checked p)eqn:Chk;[|discriminate H].
refine(pays_flat C heap_checked s p a(fun j=>Qdew.growing_env j)Chk M _);intros o fin k;exact(Plain _ _ H s o fin k R M). }
destruct root_shapes as(N1&N3&N4).
assert(Row1:row_bound C root start storage_row(spent h1) (risk h1)).
{ destruct h1 as[[a1 d1]x1];refine(gain_row C extra win _ _ _ _ _ root start Env Erase Cheap bodies_pay YlQF Calls _ _ _ _ N1 _ Q1).
rewrite YlND;intros q m In;destruct In as[[= <- <-]|[]];exact Pass. }
assert(Row4:row_bound C root start account_row(spent h4) (risk h4)).
{ destruct h4 as[[a1 d1]x1];exact(gain_row C extra win _ _ _ _ _ root start Env Erase Cheap bodies_pay YlQF Calls _ _ _ _ N4(fun q m In=>False_ind _(None1 _ _ _ In))Q4). }
assert(End:paid C root start YSI h5)by exact(quote_marks C root start callee Env no_marks(paying za)Paying _ _(fun q m In=>False_ind _(None1 _ _ _ In))Qe).
pose proof(YlNB root start L C witness_flat available small Counts Fund Space(risk h1) (N.max(risk touched)(risk h4))_ _ _ h5 Row1(YlN6 C root start _ _ _ _(N.le_max_l _ _)Touched) (YlN6 C root start _ _ _ _(N.le_max_r _ _)Row4)End)as Cap.
refine(YP2 root start _ _ replay n Env _ Q);apply YS4;intros q m In.
rewrite(proj2(heap_root_marks 0(exit_cost(risk h1) (N.max(risk touched)(risk h4))available(spent h1) (spent touched) (spent h4)witness_flat h5 L C)))in In;destruct In as[[= <- <-]|[]].
intros s x y k R M;exact(Cap s x y k R M).
Qed.
End Composition.
End Short.
End QdgS.
Module QdgT.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import Qgc Qaso QJ QY.
Import finite_map alist.
Import Ast.
Import QN QT QJ Qaf Qav.
Import asm.
Import QeN Qgc QaX Qab Qav QN QT Qaf QJ QY QG.
Import Base.
Import panSem panProps.
Import Qef QT.
Import Qki QeN QRC Qayd Qaf Qab QN QG QaW Qgc QayN QTW QY QJ Qav Qfc QdIo QdIr.
Import List.
Open Scope N_scope.
Local Opaque Yi guestAst evaluate.
  Definition YlQG(p:prog 64):bool:=match p with|Dec k _ _(Seq _(Seq _(Seq _ _)))=>bool_decide(k=strlit "kb") |DecCall k _ f _(Dec _ _ _(DecCall _ _ g _ _))=>(bool_decide(k=strlit "ad") &&bool_decide(f=strlit "bal_ensure_account") &&bool_decide(g=strlit "htab_get"))%bool|DecCall k _ f(Var Global g::_)(Seq _(Dec _ _ _ _))=>(bool_decide(k=strlit "m") &&bool_decide(f=strlit "htab_get") &&bool_decide(g=strlit "bal_accounts"))%bool|_=>false end.
Definition YtO:=[Yh guestFn_idx_start_storage;Yh guestFn_add_storage_write;Yh guestFn_remove_storage_write].
Definition YlQH:=List.map strlit["main";"verify_stateless_new_payload";"attempt_l7";"attempt_l6";"attempt_l5";"attempt_l4";
"attempt_l3";"attempt_l2";"attempt_l1";"run_attempt";"execute_block";"process_general_purpose_requests";"process_withdrawals";
"process_transaction";"process_checked_system_transaction";"process_unchecked_system_transaction";"incorporate_tx_into_block";"update_builder_from_tx";
"idx_start_storage";"add_storage_write";"remove_storage_write"].
Definition quiet f:=negb(List.existsb(fun k=>bool_decide(f=k))YlQH).
Definition YlQI(mark:prog 64->bool)closure(p:prog 64):bool:=match p with Dec _ _ _ b=>excludes_site mark closure b|DecCall _ _ f _ b=>(closure f&&excludes_site mark closure b)%bool|_=>false end.
Definition item_mark(p:prog 64):bool:=match p with DecCall _ _ _ _(Seq(If _(DecCall _ _ g _ _)_)_)=>bool_decide(g=strlit "idx_start_storage")|_=>false end.
Definition nothing(f:mlstring):=false.
Example entry_marks: (forallb(YaD YlQG quiet)(functions guestAst)=true/\forallb(YlQI YlQG quiet)YtO=true) /\ (item_mark Yg6=true/\YlQI item_mark YRm Yg6=true/\forallb(YaD item_mark YRm)(functions guestAst)=true/\ forallb(YaD item_mark nothing)(functions guestAst)=true) /\ (checked_frame_control YeN8(Ysy YeMD)Ybf=true/\checked_frame_control item_mark nothing YgN=true/\ forallb(fun q=>(YlQG q&&negb(checked_frame_control YeN8(Ysy YeMD)q) &&negb(checked_frame_control item_mark nothing q))%bool)YtO=true/\ checked_frame_control(fun _=>false)YeME Yg6=true).
Proof. vm_compute;repeat split;reflexivity. Qed.
Example scan_items:Ye1 item_mark YgN=[Yg6;Yg6].
Proof. vm_compute;reflexivity. Qed.
  Lemma YlQJ {F}mark closure p(s:state 64 F)q u:forallb(YaD mark closure)(functions guestAst)=true ->code s=Yi ->YlQI mark closure p=true ->child_run p s q u ->excludes_site mark closure q=true.
Proof.
intros T C In Step;destruct p;try discriminate In;cbn[YlQI]in In;inversion Step;subst;try exact In.
all:apply andb_true_iff in In as(Cf&Cb);try exact Cb.
all:eapply YeI;[exact T|exact C|eassumption|exact Cf].
Qed.
  Section Routed.
Context {F:Type}(mark bad:prog 64->bool)(allow closure:mlstring->bool)(root:prog 64)(start:state 64 F).
Hypothesis Table:forallb(YaD bad closure)(functions guestAst)=true.
Hypothesis Subs:forall f,allow f=true ->closure f=true.
Hypothesis Code:code start=Yi.
Lemma routed target s:checked_frame_control mark allow root=true ->reached root start target s ->bad target=true ->checked_frame_control mark allow target=false ->exists p u,mark p=true/\reached root start p u/\reached p u target s.
Proof.
intros Checked Reach Bad Out.
assert(Path:(exists p u,mark p=true/\reached root start p u/\reached p u target s) \/excludes_site bad closure target=true \/checked_frame_control mark allow target=true).
{ clear Bad Out;induction Reach as[|p x q y Visit IH Step];[right;right;exact Checked|].
pose proof(YN _ _ Code _ _ Visit)as C.
destruct IH as[(m&u&Mk&Rm&In)|[Closed|Check]];[left;exists m,u;split;[exact Mk|split;[exact Rm|exact(reached_child _ _ _ _ _ _ In Step)]]|right;left;exact(Yy5 _ _ Table _ _ _ _ C Step Closed)|].
destruct(mark p)eqn:Mk;[left;exists p,x;split;[exact Mk|split;[exact Visit|exact(reached_child _ _ _ _ _ _(reached_root _ _)Step)]]|].
right;destruct Step;cbn[checked_frame_control]in Check;rewrite Mk in Check;repeat rewrite andb_true_iff in Check.
all:try solve[right;tauto].
all:try solve[right;destruct(negb _);tauto].
all:try solve[right;cbn[checked_frame_control];rewrite Mk;exact Check].
all:try solve[left;eapply YeI;[exact Table|exact C|eassumption|apply Subs;first[tauto|destruct kind as[[[[kind k]|][handler|]]|];try destruct kind;try discriminate Check;exact Check]]].
all:destruct dst as[[kind k]|];try destruct kind;discriminate Check. }
destruct Path as[X|[Ex|Ck]];[exact X| |congruence].
pose proof(YaR _ _ Table target s target s(YN _ _ Code _ _ Reach)Ex(reached_root _ _));congruence.
Qed.
End Routed.
  Section Entered.
Context {F:Type}(lower:N)(bad:prog 64->bool)(allow closure:mlstring->bool)(root:prog 64)(start:state 64 F)(P:state 64 F->Prop).
Hypothesis Table:forallb(YaD bad closure)(functions guestAst)=true.
Hypothesis Code:code start=Yi.
Hypothesis Calls:YkNW lower root start P allow.
Hypothesis Bodies:forall f(s:state 64 F)args b ls rt,code s=Yi ->allow f=true ->QJ.entry_call s f args b ls rt ->excludes_site bad closure b=true \/YlQI bad closure b=true.
Lemma YlQK target s:checked_frame_control(fun _=>false)allow root=true ->P(Yj start) ->reached root start target s ->bad target=true ->checked_frame_control(fun _=>false)allow target=false ->lower<=clock s ->P(Yj s).
Proof.
intros Checked Initial Reach Bad Out.
pose proof(checked_timed_frame lower root start P Code(fun _=>false)allow Calls ltac:(intros p X;discriminate X))as Normal.
assert(Path:excludes_site bad closure target=true \/(YlQI bad closure target=true/\(lower<=clock s ->P(Yj s))) \/(checked_frame_control(fun _=>false)allow target=true/\(lower<=clock s ->P(Yj s)))).
{ clear Bad Out;induction Reach as[|p x q y Visit IH Step];[right;right;auto|].
pose proof(YN _ _ Code _ _ Visit)as C.
destruct IH as[Closed|[(In&_)|(Check&Bound)]];[left;exact(Yy5 _ _ Table _ _ _ _ C Step Closed)|left;exact(YlQJ _ _ _ _ _ _ Table C In Step)|].
assert(Enter:forall f args ls rt,allow f=true ->QJ.entry_call x f args q ls rt ->y=set_locals ls(dec_clock x) ->excludes_site bad closure q=true \/(YlQI bad closure q=true/\(lower<=clock y ->P(Yj y)))).
{ intros f args ls rt Al En ->;destruct(Bodies f x args q ls rt C Al En)as[E|E];[left;exact E|right;split;[exact E|]].
intro Cut;exact(Bound(N.le_trans _ _ _ Cut(YkNY _ _))). }
destruct Step;cbn[checked_frame_control]in Check;repeat rewrite andb_true_iff in Check.
- right;right;split;assumption.
- right;right;tauto.
- right;right;split;[tauto|]. intro Cut;eapply Normal;[exact(proj1 Check)|eapply reached_child;[exact Visit|apply seq_left_run]|exact H|exact I|exact Cut|apply Bound;pose proof(evaluate_clock _ _ _ _ H);lia].
- destruct(negb _);right;right;tauto.
- assert(Al:allow f=true)by(destruct kind as[[[[kind k]|][handler|]]|];try destruct kind;try discriminate Check;exact Check).
destruct(Enter _ _ _ _ Al ltac:(eassumption)eq_refl)as[E|E];auto.
- destruct(Enter _ _ _ _(proj1 Check)ltac:(eassumption)eq_refl)as[E|E];auto.
- right;right;split;[assumption|]. intro Cut;exact(Bound(N.le_trans _ _ _ Cut(YkNX _))).
- right;right;split;[exact Check|]. intro Cut.
eapply Normal;[exact Check|eapply reached_child;[exact Visit|eapply while_body_run;eassumption]|exact H2|destruct H3 as[->| ->];exact I|exact Cut|exact(Bound(N.le_trans _ _ _ Cut(N.le_trans _ _ _(evaluate_clock _ _ _ _ H2)(YkNX _))))].
- destruct dst as[[kind k]|];try destruct kind;discriminate Check.
- right;right;split;[tauto|]. intro Cut. pose proof H as Entry;destruct H as(vs&Args&Look&Clock);rewrite C in Look.
exact(Calls _ _ _ _ _(proj1 Check)Look _ _ _(reached_child _ _ _ _ _ _ Visit(bound_run _ _ _ _ _ _ _ _ _ Entry))H0 Cut(Bound(N.le_trans _ _ _ Cut(N.le_trans _ _ _(evaluate_clock _ _ _ _ H0)(YkNY _ _))))). }
intro Cut;destruct Path as[Ex|[(_&Safe)|(Ck&_)]];[|exact(Safe Cut)|congruence].
pose proof(YaR _ _ Table target s target s(YN _ _ Code _ _ Reach)Ex(reached_root _ _));congruence.
Qed.
End Entered.
Lemma YlQL f:YeME f=true ->List.In f(YeMD++YeMC).
Proof.
unfold YeME,Ysy;intro H;apply List.in_or_app;apply orb_true_iff in H as[H|H];[left|right];apply existsb_exists in H as(n&In&E);apply bool_decide_spec in E;subst;exact In.
Qed.
Lemma YlQM {F}f(s:state 64 F)args b ls rt:code s=Yi ->YeME f=true ->QJ.entry_call s f args b ls rt ->excludes_site YlQG quiet b=true \/YlQI YlQG quiet b=true.
Proof.
intros C Al(vs&_&L&_);apply YlQL in Al;unfold lookup_code in L;rewrite C in L.
assert(T:forallb(fun f=>match FLOOKUP Yi f with Some(_,(b,_))=>(excludes_site YlQG quiet b||YlQI YlQG quiet b)%bool|None=>true end)(YeMD++YeMC)=true)by(vm_compute;reflexivity).
pose proof(proj1(List.forallb_forall _ _)T f Al)as X;cbv beta in X.
destruct(FLOOKUP Yi f)as[[ps[b0 r0]]|];[|discriminate L];destruct(_&&_)%bool in L;[injection L as<- _ _|discriminate L].
apply orb_true_iff in X;exact X.
Qed.
  Lemma YlQN {F}(s x:state 64 F)p:code s=Yi ->reached YgN s p x ->item_mark p=true ->p=Yg6.
Proof.
intros C R Mk;pose proof(Yc7 item_mark YgN s x p C R Mk)as In;rewrite scan_items in In.
destruct In as[<-|[<-|[]]];reflexivity.
Qed.
Lemma YlQO {F}lower(s x:state 64 F)P:code s=Yi ->timed_frame lower YgN s P Yg6 ->P(Yj s) ->reached YgN s Yg6 x ->lower<=clock x ->P(Yj x).
Proof.
intros C Body Start At Cut;destruct entry_marks as(_& (Mk&In&T&_) & (_&Ck&_)).
refine(YkNZ lower item_mark nothing YRm YgN s P T _ C _ _ _ Yg6 x Ck Start At Mk Cut).
- intros f Bad;discriminate Bad.
- intros f vs p ls rt Bad;discriminate Bad.
- intros p Mp y t r Ay;pose proof(YlQN s y p C Ay Mp);subst p;exact(Body y t r Ay).
- intros p y q u Mp Ay Step;pose proof(YlQN s y p C Ay Mp);subst p.
exact(YlQJ _ _ _ _ _ _ T(YN _ _ C _ _ Ay)In Step).
Qed.
Lemma YlQP q:List.In q YtO ->YlQG q=true/\checked_frame_control YeN8(Ysy YeMD)q=false/\ checked_frame_control item_mark nothing q=false/\checked_frame_control(fun _=>false)YeME q=false.
Proof.
assert(T:forallb(fun q=>(YlQG q&&negb(checked_frame_control YeN8(Ysy YeMD)q) &&negb(checked_frame_control item_mark nothing q) &&negb(checked_frame_control(fun _=>false)YeME q))%bool)YtO=true)by(vm_compute;reflexivity).
intro In;pose proof(proj1(List.forallb_forall _ _)T q In)as X;cbv beta in X;rewrite !andb_true_iff,!negb_true_iff in X;tauto.
Qed.
Lemma YlQQ f:Ysy YeMD f=true ->quiet f=true.
Proof.
intro H;apply existsb_exists in H as(n&In&E);apply bool_decide_spec in E;subst;cbn[YeMD List.In]in In.
destruct In as[<-|[<-|[]]];vm_compute;reflexivity.
Qed.
Theorem YlQR {F}lower(initial s:state 64 F)P:code initial=Yi ->reached QG.entry_call initial Ybf s -> (forall inner,reached Ybf s YgN inner ->P(Yj inner) ->forall x,reached YgN inner Yg6 x ->P(Yj x) ->YkNW lower Yg6 x P(Ysy YeMC)) ->P(Yj s) ->forall q y,List.In q YtO ->reached Ybf s q y ->lower<=clock y ->P(Yj y).
Proof.
intros Code Root Writes Start q y Q At Cut;pose proof(YN _ _ Code _ _ Root)as C.
destruct(YlQP q Q)as(Bad&O1&O2&O3).
destruct entry_marks as((T&_) &_& (K1&K2&_&K3)).
destruct(routed YeN8 YlQG _ quiet Ybf s T YlQQ C q y K1 At Bad O1)as(m&inner&Mm&Ai&In).
pose proof(YeNG initial inner m Code(reached_trans _ _ _ _ _ _ Root Ai)Mm);subst m.
pose proof(YN _ _ C _ _ Ai)as Ci.
destruct(routed item_mark YlQG nothing quiet YgN inner T ltac:(intros f X;discriminate X)Ci q y K2 In Bad O2)as(m&x&Mm' &Ax&Iy).
pose proof(YlQN inner x m Ci Ax Mm');subst m.
pose proof(QaI.Yas _ _ _ _ Iy)as L1.
pose proof(QaI.Yas _ _ _ _ Ax)as L2.
assert(Pi:P(Yj inner)).
{ refine(YkNi lower initial s P Code Root _ Start inner Ai ltac:(lia)).
intros i Ri Pi;exact(YkNh lower i P(YN _ _ C _ _ Ri)(Writes i Ri Pi)). }
assert(Px:P(Yj x)).
{ refine(YlQO lower inner x P Ci _ Pi Ax ltac:(lia)).
intros z t r Rz Run Good Cz Pz.
refine(checked_timed_frame lower Yg6 z P(YN _ _ Ci _ _ Rz)(fun _=>false)YeME(YkNf lower Yg6 z P(YN _ _ Ci _ _ Rz)(Writes inner Ai Pi z Rz Pz))_ Yg6 K3 z t r(reached_root _ _)Run Good Cz Pz).
intros p X;discriminate X. }
pose proof(YN _ _ Ci _ _ Ax)as Cx.
exact(YlQK lower YlQG YeME quiet Yg6 x P T Cx(YkNf lower Yg6 x P Cx(Writes inner Ai Pi x Ax Px))YlQM q y K3 Px Iy Bad O3 Cut).
Qed.
Print Assumptions YlQR.
End QdgT.
Module QdgU.
Import QCj.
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
Import QaD QSi QF5 Qc9m Qbm Qb5 Qev Qc4w Qas Qki QayN QB8 QeN QZ QT Qag Qb7s QU Qaw Qb3 Qan Qaa QH9 Qah Qgo Qht QzC Qb6r QKz Qc57 Qc4x Qc58 QbpE QbpG Qc59 Qya Qboq QQ QnJ Qbi Qc5T Qai Qek QbO Qaf QJ Qab QcF QhN Qlq QqA QasG Qayi QY QaJ QN Qau Qat QG QBY Qaz QvS Qc5F QayO Qayc QlC Qyq QbpF QayT Qc5A QbqJ Qc5C Qtz Qr3 QuN Qgc Qc9q Qc5W Qt5 QuJ Qae QcC QSO Qd3F.
Open Scope N_scope.
Local Definition sourceBase:N:=2701131776.
Import Qd3G QdIo QdgT.
  Definition YSf {F}(y:state 64 F):Prop:=exists bs pl rows n bo arr tx log buf cell dir floor packet bytes msg fence first owns X,Yj9 y bs pl rows n bo arr tx log buf cell dir floor packet bytes msg fence first owns X/\Yjp y bs tx buf arr/\ FLOOKUP(globals y)Ybm=Some(ValWord buf) /\w2n buf+64<=dimword 64.
Theorem site_cut_tail_at_items {F}(lower:N)(cut:word 64)(initial scan baseline:state 64 F)bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop(wanted:word 64->Prop)lo(Carry:(word 64->N->Prop)->state 64 F->Prop):let owns:=Yai(YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop in let Tables:=fun X u=>Yj9 u bs pl rows n bo arr tx log buf cell dir floor packet(w2n stop-w2n packet)msg fence first owns X in let Inv:=fun u=>((exists X,Tables X u/\Yc3 u bs tx buf arr msg owns X/\Carry X u) /\YbA u msg) /\Ymf baseline u tx wanted/\YjN scan u tx in(forall X u v,Yj v=Yj u ->Carry X u ->Carry X v) -> (forall X u v,memaddrs v=memaddrs u ->be v=be u ->Ycf X u v ->Tables X u ->Tables X v ->Yc3 u bs tx buf arr msg owns X ->FLOOKUP(globals v)(Yag true)=FLOOKUP(globals u)(Yag true) ->Yjjr cut u v bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop X ->Carry X u ->Carry X v) ->mapped initial ->base_addr initial=n2w sourceBase ->reached QG.entry_call initial Ybf scan ->Inv scan ->w2n bs<=w2n arr+128 ->(forall a,wanted a ->Yew owns lo bs arr buf a) -> (forall inner x s X key slot,reached Ybf scan YgN inner ->Inv inner ->reached YgN inner Yg6 x ->Inv x ->reached Yg6 x(Yh guestFn_add_storage_write)s ->Inv s ->Tables X s ->Carry X s ->Yc3 s bs tx buf arr msg owns X ->Ya s(strlit "addr")key ->Ya s(strlit "slot")slot ->Ycg 32 X slot) -> (forall(vs:list(panSem.v 64))p ls rt,lookup_code Yi(strlit "idx_start_storage")vs=Some(p,(ls,rt)) ->forall s t v,reached Ybf scan p s ->evaluate(p,s)=(Some(panSem.Return v),t) ->lower<=clock t ->Inv s ->(forall a,Ya s(strlit "addr")a ->Ynr s tx a) ->Inv t) ->forall q inner,List.In q YtO ->reached Ybf scan q inner ->lower<=clock inner ->Inv inner.
Proof.
intros owns Tables Inv CarryFrame CarryKept M Base Root AtStart Order Selected Keys Index q0 y Q0 Ay Cy.
assert(Frames:forall u v,Yj v=Yj u ->Inv u ->Inv v).
{ intros u v E(((X&Ts&Work&Extra) &Sep) &Obs&Snap);split;[split|].
- exists X;split;[exact(YYZ u v bs pl rows n bo arr tx log buf cell dir floor packet(w2n stop-w2n packet)msg fence first owns X E Ts)|exact(conj(Yvh u v bs tx buf arr msg owns X E Work)(CarryFrame X u v E Extra))].
- exact(YmU u v msg E Sep).
- exact(conj(YtY baseline u v tx wanted Obs(YDd u v tx wanted E))(YER scan u v tx E Snap)). }
assert(Id:forall u:state 64 F,Yj(Yj u)=Yj u)by(intros[];reflexivity).
pose proof AtStart as(((X0&T0&_) &_) &_).
pose proof(proj1(proj1 T0))as Runtime.
assert(Writes:forall inner,reached Ybf scan YgN inner ->Inv(Yj inner) ->forall x,reached YgN inner Yg6 x ->Inv(Yj x) ->YkNW lower Yg6 x Inv(Ysy YeMC)).
{ intros inner Inner StartInner.
destruct(Frames(Yj inner)inner(eq_sym(Id inner))StartInner)as(_&_&SInner).
destruct(Yh3M initial scan inner bs tx msg fence first owns(proj1 M)Root Inner Runtime SInner)as(selected&Field&SelectedKey).
pose proof(reached_trans _ _ _ _ _ _ Root Inner)as InnerRoot.
intros x Item InvX.
intros f vs p ls rt Allow Look s t v InItem E Cu Pin;pose proof(reached_trans _ _ _ _ _ _ Item InItem)as InInner;apply(Frames t _(Id t)).
pose proof(reached_trans _ _ _ _ _ _ Inner InInner)as R.
pose proof(Frames(Yj s)s(eq_sym(Id s))Pin)as Live.
unfold Ysy,YeMC in Allow;cbn[existsb]in Allow.
pose proof Live as(((X&Ts&Work&Extra) &Sep) &Obs&Snap).
pose proof(Yh3L scan inner s bs tx msg fence first owns selected Runtime SInner Snap SelectedKey)as CurrentKey.
destruct(bool_decide(f=strlit "idx_start_storage"))eqn:E1.
{ apply bool_decide_spec in E1;subst f;apply(Index vs p ls rt Look s t v R E Cu Live).
intros a Arg;unfold lookup_code in Look;destruct Qayc.storage_index_caller_checked as(_&_&_&_&_&Decl).
rewrite Decl in Look;destruct(_&&_)%bool in Look;[injection Look as<- _ _|discriminate Look].
pose proof(YhTg initial inner s a(proj1 M)InnerRoot InInner Arg)as AtKey;rewrite Field in AtKey;now injection AtKey as<-. }
destruct(bool_decide(f=strlit "add_storage_write"))eqn:E2.
- apply bool_decide_spec in E2;subst f;destruct QayO.add_decl as(ps&sh&Decl).
unfold lookup_code in Look;rewrite Decl in Look;destruct(_&&_)%bool in Look;[injection Look as<- _ _|discriminate Look].
destruct(YeNQ initial scan s(proj1 M)Root R)as(caller&key&slot&idx&nv&_&_&_&A&K&I&V&Shape&_).
pose proof(Keys inner x s X key slot Inner(Frames _ inner(eq_sym(Id inner))StartInner)Item(Frames _ x(eq_sym(Id x))InvX)InItem Live Ts Extra Work A K)as Qs.
pose proof(YhTh initial inner s key(proj1 M)InnerRoot InInner A)as AtKey;rewrite Field in AtKey;injection AtKey as<-.
rename selected into key;destruct CurrentKey as(outer&SlotField&Indexed).
pose proof(YhTe s bs tx buf arr msg fence first owns X key outer(proj1(proj1 Ts))Work SlotField Indexed)as Q.
assert(O:exists outer,Yl s tx 32=Word outer/\YiB s outer key)by(exists outer;auto).
destruct(YhTc initial s t bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop key slot idx nv v X lo M Base(reached_trans _ _ _ _ _ _ Root R)Ts Sep Work Order A K I V Shape Q Qs O E)as((Post&Stable) &Wt& (Desc&Words) &Outer&Kept).
destruct(evaluate_invariants _ _ _ _ E)as(D&_&Byte&_).
destruct ProofBatch0112.Qc57.storage_add_keeps_true_index as(Checked&AtTrue).
pose proof(Yao _ _ Checked(_,s)(YN _ _(proj1 M)_ _(reached_trans _ _ _ _ _ _ Root R))AtTrue _ _ E)as Name.
assert(Effect:Yjjr cut s t bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop X).
{ refine(Yjjs cut s t bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop X Ts Work Order D Byte Kept _).
intros more Bound Reg;pose proof Work as(_&_&_&Ic&Cover).
destruct(Yhbe initial s t bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop key slot idx nv v X more(fun _=>False)M Base(reached_trans _ _ _ _ _ _ Root R)Bound Reg(proj1(proj2 Ts))Sep Cover(fun h ix H N R0=>Ic h ix H R0(or_intror N))ltac:(intros a Bad;contradiction)A K I V Shape Q Qs O E)as(Grow&Names& (End&_) &_).
exact(conj Grow(conj Names End)). }
split;[split;[exists X;exact(conj Post(conj Wt(CarryKept X s t D Byte Kept Ts Post Work Name Effect Extra)))|exact Stable]|exact(conj(YtY baseline s t tx wanted Obs(conj Desc(fun a W=>Words a(Selected a W))))(YIT scan s t _ _ tx Snap E Outer))].
- destruct(bool_decide(f=strlit "remove_storage_write"))eqn:E3;[|discriminate Allow];apply bool_decide_spec in E3;subst f.
destruct remove_decl_full as(ps&sh&Decl);unfold lookup_code in Look;rewrite Decl in Look;destruct(_&&_)%bool in Look;[injection Look as<- _ _|discriminate Look].
destruct(YhTd initial scan s t bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop v X lo M Root R Ts Sep Work Order E)as((Post&Stable) &Wt& (Desc&Words) &Outer&Kept).
destruct(evaluate_invariants _ _ _ _ E)as(D&_&Byte&_).
destruct ProofBatch0112.Qc58.storage_remove_keeps_true_index as(Checked&AtTrue).
pose proof(Yao _ _ Checked(_,s)(YN _ _(proj1 M)_ _(reached_trans _ _ _ _ _ _ Root R))AtTrue _ _ E)as Name.
assert(Effect:Yjjr cut s t bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop X).
{ refine(Yjjs cut s t bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop X Ts Work Order D Byte Kept _).
intros more Bound Reg;pose proof Work as(_&_&_&Ic&Cover).
destruct(Yhbf initial scan s t bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop v X more(fun _=>False)M Root R Bound Reg(proj1(proj2 Ts))Sep Cover(fun h ix H N R0=>Ic h ix H R0(or_intror N))ltac:(intros a Bad;contradiction)E)as(Grow&Names& (End&_) &_).
exact(conj Grow(conj Names End)). }
split;[split;[exists X;exact(conj Post(conj Wt(CarryKept X s t D Byte Kept Ts Post Work Name Effect Extra)))|exact Stable]|exact(conj(YtY baseline s t tx wanted Obs(conj Desc(fun a W=>Words a(Selected a W))))(YIT scan s t _ _ tx Snap E Outer))]. }
apply(Frames(Yj y)y(eq_sym(Id y))).
exact(YlQR lower initial scan Inv(proj1 M)Root Writes(Frames scan _(Id scan)AtStart)q0 y Q0 Ay Cy).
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
Theorem site_cut_stable_tail(lower:N)(cut:word 64)(initial scan baseline bentry:state 64 HostMemory.HostMemory)bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop(wanted:word 64->Prop)lo hp outer sources(wlo:N)(watched:word 64->N->Prop):let Carry:=fun X u=>Yhf u hp sources X/\Yll u bs bo buf(Yc9 sources) /\(Yp5 scan u bs tx sources/\mark_step scan u bs tx) /\(YbF scan msg ->YlA u msg) /\YNc cut scan u bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop X sources watched/\(YcB bentry bs ->YcB u bs) /\(YnK bentry bs bo arr tx buf wlo u/\(forall a,YD tx 72 a ->memory u a=memory bentry a))in let owns:=Yai(YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop in let Tables:=fun X u=>Yj9 u bs pl rows n bo arr tx log buf cell dir floor packet(w2n stop-w2n packet)msg fence first owns X in let Inv:=fun u=>((exists X,Tables X u/\Yc3 u bs tx buf arr msg owns X/\Carry X u) /\YbA u msg) /\Ymf baseline u tx wanted/\YjN scan u tx in mapped initial ->base_addr initial=n2w sourceBase ->reached QG.entry_call initial Ybf scan ->Inv scan ->w2n bs<=w2n arr+128 ->w2n arr+128<=floor ->88<=w2n bs ->w2n bs+80<=w2n bo ->w2n bo+72<=dimword 64 ->(forall a,wanted a ->Yew owns lo bs arr buf a) ->Yhu scan tx hp outer sources ->88<=w2n(YE bs) ->w2n bo+88<=w2n arr -> (forall(vs:list(panSem.v 64))p ls rt,lookup_code Yi(strlit "idx_start_storage")vs=Some(p,(ls,rt)) ->forall s t v,reached Ybf scan p s ->evaluate(p,s)=(Some(panSem.Return v),t) ->lower<=clock t ->Inv s ->(forall a,Ya s(strlit "addr")a ->Ynr s tx a) ->Inv t) ->forall q inner,List.In q YtO ->reached Ybf scan q inner ->lower<=clock inner ->Inv inner.
Proof.
intros Carry owns Tables Inv M Base Root Start Order Floor Low Before Fit Selected Dir K88 BoArr88 Index.
refine(site_cut_tail_at_items lower cut initial scan baseline bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop wanted lo Carry _ _ M Base Root Start Order Selected _ Index).
- intros X u v E(R&P& (St&Mark) &Hdr& (Payload&Includes&Past) &Link& (Q&Rw&Wy&W24) &Tx);split;[exact(YTC u v hp sources X E R)|split;[exact(YWN u v bs bo buf _ E P)|split;[exact(conj(Yhby scan u v bs tx sources E St)(YEy scan u v bs tx Mark(YJg u v bs tx E)))|]]].
split;[intro Seed;exact(Yh4f u v msg E(Hdr Seed))|split;[exact(conj(Yjjq cut scan u v bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop X sources watched E Payload) (conj Includes(fun p k a J C=>eq_trans(f_equal(fun z=>memory z a)E)(Past p k a J C))))|split;[intro I;exact(Yov u v bs E(Link I))|split]]].
2:{ intros a Ca;rewrite<-(Tx a Ca);exact(f_equal(fun z=>memory z a)E). }
split;[exact(YKS u v bs tx buf arr E Q)|split;[exact(YqR u v bs _ E Rw)|split]].
+intros y G Ly Ky;rewrite<-(Wy y G Ly Ky);exact(f_equal(fun z=>memory z y)E).
+intros off FitOff;rewrite<-(W24 off FitOff);exact(f_equal(fun z=>memory z(bo+n2w off)%w)E).
- intros X u v D B W Tu Tv Work Name Effect(R&P& (St&Mark) &Hdr& (Payload&Includes&Past) &Link& (Q&Rw&Wy&W24) &Tx);split;[exact(YgI3 u v hp sources X R D B W)|split].
+refine(YhTS u v bs pl rows n bo arr tx log buf cell dir floor packet(w2n stop-w2n packet)msg fence first owns X _(proj1 Tu)(proj1 Tv)Work Order Floor Low Before Fit(proj1(proj2 Tu))_ P W Name).
intros b len(row&Member&Width&Seg);exact(proj2(R row Member Width)b len Seg).
+assert(MarkV:mark_step scan v bs tx).
{ refine(YEy scan u v bs tx Mark _).
exact(YiRF u v bs pl rows n bo arr tx log buf cell dir floor packet(w2n stop-w2n packet)msg fence first owns X(YdV u _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _(proj1 Tu)) (proj2(proj2(proj2(proj2 Work))))W). }
split;[exact(conj(Yhbx scan u v bs tx msg fence first owns X sources(proj1(proj1 Tu)) (proj2(proj2(proj2(proj2 Work))))D B W St)MarkV)|].
split;[intro Seed;exact(Yh4i u v bs pl rows n bo arr tx log buf cell dir floor packet(w2n stop-w2n packet)msg fence first owns X W Tu Work Name(Hdr Seed))|split;[exact(conj(Effect scan sources watched Payload) (conj Includes(fun p k a J C=>eq_trans(W p k a(Includes p k J)C)(Past p k a J C))))|]].
split;[intro I;exact(Yhbl u v bs tx msg fence first owns X(proj1(proj1 Tu))(proj1(proj1 Tv))(proj2(proj2(proj2(proj2 Work))))W D B(Link I))|].
split;[|intros a Ca;rewrite(YhU4 u v bs pl rows n bo arr tx log buf cell dir floor packet(w2n stop-w2n packet)msg fence first owns X(YdV u _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _(proj1 Tu))Work W a Ca);exact(Tx a Ca)].
split;[exact(Yf0I u v bs pl rows n bo arr tx log buf cell dir floor packet(w2n stop-w2n packet)msg fence first owns X D B W Tu Work Name Q)|].
pose proof Work as(_&_&Prefix&_&_).
split;[exact(YhU3 u v bs pl rows n bo arr tx log buf cell dir floor packet(w2n stop-w2n packet)msg fence first owns X(YdV u _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _(proj1 Tu))Work D B W Rw)|split].
*intros y G Ly Ky;unfold YD in G.
rewrite(W _ _ y Prefix ltac:(unfold YD;change(w2n(n2w 88:word 64))with 88;lia));exact(Wy y ltac:(unfold YD;lia)Ly Ky).
*intros off FitOff;assert(Boff:w2n(bo+n2w off)%w=w2n bo+off)by(rewrite Yq by(pose proof(w2n_lt arr);lia);lia).
rewrite(W _ _(bo+n2w off)%w Prefix ltac:(unfold YD;change(w2n(n2w 88:word 64))with 88;lia));exact(W24 off FitOff).
- intros inner x en X key slot Inner Ii Item Ix At Live Ts RX Work Ad Sl.
destruct Start as(((X0&T0&_) &_) &_).
destruct Ii as(_&_&Snapshot).
destruct Ix as(((Xi&Ti&Wi&RowsI&_) &_) &_).
apply(YhTn initial scan inner x en bs tx msg fence first owns hp outer sources X slot(proj1 M)Root Inner Item At Sl(proj1(proj1 T0))Dir Snapshot).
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
Local Example directory_tail_index_entry:FLOOKUP Yi(strlit "idx_start_storage")=Some([(strlit "addr",One);(strlit "key",One)],(Yh guestFn_idx_start_storage,Comb[One;One;One;One])).
Proof. vm_compute;reflexivity. Qed.
    Import QcnJ QcnK QcnO QZ Qb9 QCj.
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
Import QaD QSi QF5 Qc9m Qbm Qb5 Qev Qc4w Qas Qki QayN QB8 QeN QZ QT Qag Qb7s QU Qaw Qb3 Qan Qaa QH9 Qah Qgo Qht QzC Qb6r QKz Qc57 Qc4x Qc58 QbpE QbpG Qc59 Qya Qboq QQ QnJ Qbi Qc5T Qai Qek QbO Qaf QJ Qab QcF QhN Qlq QqA QasG Qayi QY QaJ QN Qau Qat QG QBY Qaz QvS Qc5F QayO Qayc QlC Qyq QbpF QayT Qc5A QbqJ Qc5C Qtz Qr3 QuN Qgc Qc9q Qc5W Qt5 QuJ Qae QcC QSO Qd3F.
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
  Theorem site_initialized_cut_tail(cut:word 64)input ctxt s0 k sys scan baseline(bentry:state 64 HostMemory.HostMemory)bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop(wanted:word 64->Prop)lo lower hp0 outer sources(wlo:N)(watched:word 64->N->Prop):evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in reached QG.entry_call start(Yaq)sys ->reached(Yaq)sys Ybf scan ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->let owns:=Yai(YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop in let Tables:=fun X u=>Yj9 u bs pl rows n bo arr tx log buf cell dir floor packet(w2n stop-w2n packet)msg fence first owns X in let Inv:=fun u=>((exists X,Tables X u/\Yc3 u bs tx buf arr msg owns X/\Yhf u hp0 sources X/\Yll u bs bo buf(Yc9 sources) /\(Yp5 scan u bs tx sources/\mark_step scan u bs tx) /\(YbF scan msg ->YlA u msg) /\YNc cut scan u bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop X sources watched/\(YcB bentry bs ->YcB u bs) /\(YnK bentry bs bo arr tx buf wlo u/\(forall a,YD tx 72 a ->memory u a=memory bentry a))) /\YbA u msg) /\Ymf baseline u tx wanted/\YjN scan u tx in FLOOKUP(globals scan)Ybm=Some(ValWord buf) ->Inv scan ->w2n bs<=w2n arr+128 ->w2n arr+128<=floor ->sourceBase<=w2n bs ->w2n YG<=w2n bs ->w2n bs+80<=w2n bo ->w2n bo+72<=floor ->w2n bo+72<=dimword 64 ->w2n bs+80<=w2n buf ->w2n buf+64<=w2n tx ->aligned 3 buf -> (forall a,wanted a ->Yew owns lo bs arr buf a) ->Yhu scan tx hp0 outer sources ->88<=w2n(YE bs) ->w2n(YE bs)+52<=w2n bo ->w2n bo+88<=w2n arr ->w2n arr+128<=w2n buf ->w2n bs+80<=w2n(YE bs) -> (forall s X,reached Ybf scan(Yh guestFn_idx_start_storage)s ->lower<=clock(snd(evaluate(Yh guestFn_idx_start_storage,s))) ->Inv s ->Tables X s ->Yc3 s bs tx buf arr msg owns X ->YNc cut scan s bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop X sources watched ->FLOOKUP(globals s)Ybm=Some(ValWord buf) -> (forall addr,Ya s(strlit "addr")addr ->Ynr s tx addr) ->YP5 start s bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop wanted X(YuN s sources) /\ forall t v,evaluate(Yh guestFn_idx_start_storage,s)=(Some(panSem.Return v),t) ->Tables(Ygb s t X)t ->Yc3 t bs tx buf arr msg owns(Ygb s t X) ->Yhf t hp0 sources(Ygb s t X) ->YNc cut scan t bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop(Ygb s t X)sources watched) ->forall q inner,List.In q YtO ->reached Ybf scan q inner ->lower<=clock inner ->Inv inner.
Proof.
intros D start Sys At U Pair owns Tables Inv Key Entry Order Floor Low Front Before Bo Fit BsBuf BufTx Al Selected Directory K88 KBo52 BoArr88 ArrBuf BsKey Sites.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YQ guestAst _ s0 D)).
refine(site_cut_stable_tail lower cut start scan baseline bentry bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop wanted lo hp0 outer sources wlo watched M(Yaa _ _ _ D)(reached_trans _ _ _ _ _ _ Sys At)Entry Order Floor ltac:(unfold sourceBase in Low;lia)Before Fit Selected Directory K88 BoArr88 _).
intros vs p ls rt Look s t v Here E Time Live KeyAt.
unfold lookup_code in Look;rewrite directory_tail_index_entry in Look;destruct(_&&_)%bool in Look;[injection Look as<- _ _|discriminate Look].
pose proof Live as(((X&Ts&Work&Rows&G& (St&Mark) &Hdr&Cache&Link& ((Prot&Rws&Wy&W24) &TxS)) &Stable) &Obs&Snap).
assert(KB:FLOOKUP(globals s)Ybm=Some(ValWord buf))by(rewrite(proj2(Yaf _ _(proj1 builder_key_checks)Ybf scan _ _(YN _ _(proj1 M)_ _(reached_trans _ _ _ _ _ _ Sys At))ltac:(vm_compute;reflexivity)Here));exact Key).
pose proof(Sites s X Here(eq_ind_r(fun q=>lower<=clock(snd q)) (Time:lower<=clock(snd(Some(panSem.Return v),t)))E)Live Ts Work Cache KB KeyAt)as(S&NextData).
destruct Ts as(Reg&Cov&Sep&Header).
assert(Room:forall h,Yn s h ->w2n bo+72<=w2n h).
{ intros h Ptr;destruct Reg as(_&h0&parts&records&zones&old&fresh&ix&P&_&_&_&_&_&_&_&_&_&_&_&_&_&_&Bound&_).
unfold Yn in Ptr,P;rewrite P in Ptr;injection Ptr as<-;lia. }
pose proof(proj1(YdV _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Reg))as Runtime.
assert(BsLow:88<=w2n bs)by(unfold sourceBase in Low;lia).
assert(Pre:owns(n2w 88)(w2n bs+80-88)).
{ left;left;left;unfold YbE;right;right;right;right;right;split;reflexivity. }
assert(Scratch:owns buf 64).
{ left;left;left;unfold YbE;cbn[builder_base YqB];right;right;right;right;left;split;[reflexivity|rewrite Yq by(pose proof(w2n_lt tx);lia);lia]. }
assert(TxRec:owns tx 72)by(left;left;right;split;reflexivity).
destruct(Yh16 s bs tx buf arr msg fence first owns bo Runtime Pre Scratch TxRec BsLow BsBuf BufTx Prot)as(hu&os0&r72&fs&Hu&B0&B72&Tr&Rd&TxHu&Geometry).
set(GR:=fun(b:word 64)(len:N)=>b=YE bs/\len=Yds(YE bs)arr).
set(extra:=fun b len=>(Yc9 sources b len \/YQ5 bs tx(os0++fs)b len) \/GR b len).
assert(BlS:List.Forall2(YaU s bs)(block_rows++[YaL])(os0++[r72]))by(apply List.Forall2_app;[exact B0|constructor;[exact B72|constructor]]).
assert(RdS:forall r,List.In r(os0++[r72]) ->Ybl s hu r)by(intros r I;apply Rd;apply List.in_app_iff;now left).
assert(StrongS:forall r,List.In r(os0++[r72]) ->YaB s hu r).
{ pose proof(proj2(YdV _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Reg))as(hq&parts0&records0&zones0&old0&fresh0&ix0&Hq&_&Bp&_&Gp&StrongP&_).
assert(Ehq:hq=hu)by(unfold Yn in Hq,Hu;rewrite Hu in Hq;injection Hq as ->;reflexivity).
subst hq.
assert(EO:old0=os0++[r72]).
{ apply(Yif s hu hu bs _ _ _ Bp BlS);[intros r I;exact(proj1(proj1 Gp r(in_or_app _ _ _(or_introl I))))|exact RdS]. }
subst old0;intros r I;exact(StrongP r(in_or_app _ _ _(or_introl I))(or_introl I)). }
pose proof(Rws hu(os0++[r72])BlS StrongS)as SepS.
assert(Both:forall hp r ix,Yn s hp ->Ypu s hp bo bo bs r ->FLOOKUP(globals s)(Yag true)=Some(ValWord(Yo ix)) ->Yaw ix=60 ->YaB s hp ix -> (forall b len,extra b len ->88<=w2n b/\24<=len/\w2n b+len<=w2n hp/\w2n bs<=w2n b) /\ (forall b len,extra b len ->YU b len buf 64) /\Yau extra r/\Yau extra ix).
{ intros hp r ix H Ret Name Size Ready.
destruct(G hp r ix H Ret Name Size Ready)as(B1&A1&R1&I1).
destruct(Geometry hp r ix H Ret Name Size Ready)as(B2&A2&R2&I2).
assert(Ehp:hp=hu)by(unfold Yn in H,Hu;rewrite Hu in H;injection H as ->;reflexivity).
subst hp.
assert(Er:r=r72).
{ apply(Yba s hu hu r r72(proj1(proj2(proj2(proj2(proj2(proj2 Ret))))))(RdS r72 ltac:(apply in_or_app;right;left;reflexivity))).
destruct Ret as(_& (_&S1) &_);destruct B72 as((_&S2) &_);change(Yl s bs 72=Word(Yo r72))in S2;rewrite S1 in S2;injection S2 as EqAddr;exact EqAddr. }
subst r.
split;[intros b len[[C|C]|(-> & ->)];[exact(B1 b len C)|exact(B2 b len C)|unfold Yds;lia]|split;[intros b len[[C|C]|(-> & ->)];[exact(A1 b len C)|exact(A2 b len C)|left;unfold Yds;lia]|split]].
- intros b len c w[[C|C]|(-> & ->)]Sg;[exact(R1 b len c w C Sg)|exact(R2 b len c w C Sg)|].
exact(SepS r72 ltac:(apply in_or_app;right;left;reflexivity)c w Sg).
- intros b len c w[[C|C]|(-> & ->)]Sg;[exact(I1 b len c w C Sg)|exact(I2 b len c w C Sg)|].
destruct(Prot hu(os0++[r72])fs ix Hu BlS Tr(fun q I=>Rd q ltac:(apply List.in_app_iff in I as[I|I];apply List.in_app_iff;[left;exact I|right;exact I]))Name Ready)as(S1&_).
pose proof(ready_segments_above s hu ix Ready c w Sg)as Up;left;unfold Yds;lia. }
destruct(Yiyo input ctxt s0 k sys s t bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop lower v wanted X extra(YuN s sources)D Sys(reached_trans _ _ _ _ _ _ At Here)U Pair Reg Work Order Floor Low Front Before Fit BsBuf BufTx Al KB Stable(fun a W=>proj1(proj2(proj2(proj2(Selected a W))))) (fun a W=>proj2(proj2(proj2(proj2(Selected a W)))))Room Header Sep Cov KeyAt Both(ltac:(intros b0 len0 C0;destruct C0 as[[C0|C0]|C0];[left;left;exact C0|right;right;exists hu,os0,r72,fs;exact(conj Hu(conj B0(conj B72(conj Tr(conj Rd C0)))))|right;left;exact C0]))S E ltac:(lia))as((Wt&Post) &StableT&Observed&Outer&Kept&NewGeometry&Moved&Row72&MsgPeer).
destruct(evaluate_invariants _ _ _ _ E)as(Dom&_&Byte&_).
pose proof(YgI4 s t hp0 sources X(Ygb s t X)Rows Dom Byte(fun b len K=>or_introl K) (fun b len a C W=>Kept b len a(or_introl(or_introl C))W))as NextRows.
pose proof(Yh0x t bs bo buf extra(Yc9 sources)NewGeometry(fun _ _ C=>or_introl(or_introl C)))as NextPeers.
pose proof(Yh14 s t bs tx buf arr hu os0 r72 fs Dom Byte Hu B0 B72 Tr Rd BsBuf BufTx TxHu(fun b len a C W=>Kept b len a(or_introl(or_intror C))W)Moved Row72 Prot)as ProtT.
assert(GCell:forall y:word 64,w2n(YE bs)<=w2n y ->w2n y+8<=w2n arr+128 ->memory t y=memory s y).
{ intros y L1 L2;apply(Kept _ _ y(or_intror(conj eq_refl eq_refl)));unfold YD,Yds;lia. }
assert(WyT:forall y:word 64,YD(YE bs)(w2n bo-w2n(YE bs))y ->wlo<=w2n y ->w2n(YE bs)+52<=w2n y ->memory t y=memory bentry y).
{ intros y Gy Ly Ky;unfold YD in Gy;rewrite(GCell y ltac:(lia)ltac:(lia));exact(Wy y ltac:(unfold YD;lia)Ly Ky). }
assert(W24T:forall off,16<=off/\off+8<=72 ->memory t(bo+n2w off)%w=memory bentry(bo+n2w off)%w).
{ intros off FitOff;assert(Boff:w2n(bo+n2w off)%w=w2n bo+off)by(rewrite Yq by(pose proof(w2n_lt arr);lia);lia).
rewrite(GCell(bo+n2w off)%w ltac:(lia)ltac:(lia));exact(W24 off FitOff). }
assert(TxT:forall a,YD tx 72 a ->memory t a=memory bentry a).
{ intros a C;rewrite(Kept tx 72 a(or_introl(or_intror(or_intror(or_introl(conj eq_refl eq_refl)))))C);exact(TxS a C). }
destruct Moved as(Grow&MovedIx).
assert(KeepStart:Ycf(YQ5 bs tx(os0++fs))s t)by(intros b len a C W;exact(Kept b len a(or_introl(or_intror C))W)).
destruct(YVS t bs pl rows n bo arr tx log buf cell dir floor packet(w2n stop-w2n packet)msg fence first owns(Ygb s t X)(proj1 Post)Wt Order Floor BsLow Before Fit)as(origin&registry&Rr&ks&ns&ord&half&parts1&records1&zones1&hpt&row&st&NameT&SizeT& (LiveT&_) &Ht&_&_&_&_&_&SlotRow&ReadyRow&_&_&_&_&_&RetRow&_&_).
destruct(NewGeometry hpt row st Ht RetRow NameT SizeT LiveT)as(_&_&ApRow&_).
assert(Bt:List.Forall2(YaU t bs)block_rows os0).
{ apply(Y6r s t bs block_rows os0 72 Dom ltac:(pose proof(w2n_lt hu);lia)Yh12);[|exact B0].
intros a C;exact(KeepStart bs 72 a(or_introl(conj eq_refl eq_refl))C). }
assert(KeptR:forall r,List.In r os0 ->Ybl t hpt r).
{ intros r I;apply(Yh13 s t hu hpt bs tx(os0++fs)Dom Byte(Grow hu hpt Hu Ht)KeepStart);[|apply in_or_app;left;exact I].
intros q J;apply Rd;apply List.in_app_iff in J as[J|J];apply List.in_app_iff;[left;apply List.in_app_iff;left;exact J|right;exact J]. }
assert(RowsT:Ye3 t bs arr).
{ intros hp' items BindT ReadyT q Inq c kl Seg.
destruct(List.Forall2_app_inv_l _ _ BindT)as(o1&o2&B1' &B2' & ->).
inversion B2' as[|spec r' sl ol Br Bnil];subst.
inversion Bnil;subst.
assert(E1:o1=os0).
{ apply(YtW t hp' hpt bs block_rows o1 os0 B1' Bt);[|exact KeptR].
intros r I;exact(YaQ t hp' r(ReadyT r ltac:(apply in_or_app;left;exact I))). }
subst o1.
assert(Er:r'=row).
{ apply(Yba t hp' hpt r' row(YaQ t hp' r'(ReadyT r' ltac:(apply in_or_app;right;left;reflexivity)))(YaQ t hpt row ReadyRow)).
destruct Br as((_&S1) &_);destruct SlotRow as(_&S2);change(Yl t bs 72=Word(Yo r'))in S1;rewrite S1 in S2;injection S2 as EqAddr;exact EqAddr. }
subst r'.
apply in_app_or in Inq as[Iq|[<-|[]]].
- exact(SepS q ltac:(apply in_or_app;left;exact Iq)c kl Seg).
- exact(ApRow _ _ c kl(or_intror(conj eq_refl eq_refl))Seg). }
assert(MarkT:mark_step scan t bs tx).
{ refine(YEy scan s t bs tx Mark _).
exact(Yiyp input ctxt s0 k sys s t bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop lower v wanted X(YuN s sources)D Sys(reached_trans _ _ _ _ _ _ At Here)U Pair Reg Work Order Floor Low Front Before Fit BsBuf BufTx Al KB Stable(fun a W=>proj1(proj2(proj2(proj2(Selected a W))))) (fun a W=>proj2(proj2(proj2(proj2(Selected a W)))))Room KeyAt S E ltac:(lia)). }
assert(StT:Yp5 scan t bs tx sources).
{ refine(Yhbw scan s t bs tx sources hu os0 fs St B0 Tr _ _ _ Dom Byte KeepStart).
- intros r I;apply Rd;apply in_app_or in I as[J|J];apply in_or_app;[left;apply in_or_app;now left|now right].
- pose proof(w2n_lt hu);lia.
- pose proof(w2n_lt hu);lia. }
assert(HdrT:YbF scan msg ->YlA t msg).
{ intro Seed.
refine(Yh20 s t bs tx msg fence first owns buf Runtime(Hdr Seed) (conj Grow MovedIx)MsgPeer _).
pose proof Runtime as(hh0&oss&fss&wss&PtrR&_&_&_&_&_&MFR&FHR&_).
apply(Yh4h s t msg ltac:(pose proof(w2n_lt hh0);lia)).
intros a C;exact(MsgPeer msg 176 a(or_introl(or_intror(or_intror(or_introl(conj eq_refl eq_refl)))))C). }
assert(LinkT:YcB bentry bs ->YcB t bs).
{ intro InitialIndex.
pose proof(Yiyt input ctxt s0 k sys s t bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop lower v wanted X(YuN s sources)D Sys(reached_trans _ _ _ _ _ _ At Here)U Pair Reg Work Order Floor Low Front Before Fit BsBuf BufTx Al KB Stable(fun a W=>proj1(proj2(proj2(proj2(Selected a W))))) (fun a W=>proj2(proj2(proj2(proj2(Selected a W)))))Room Header Sep Cov KeyAt S E ltac:(lia)(proj1(proj1 Post))(Link InitialIndex))as FinishIndex. exact FinishIndex. }
exact(conj(conj(ex_intro _(Ygb s t X)(conj Post(conj Wt(conj NextRows(conj NextPeers(conj(conj StT MarkT)(conj HdrT(conj(NextData t v E Post Wt NextRows)(conj LinkT(conj(conj ProtT(conj RowsT(conj WyT W24T)))TxT))))))))))StableT)(conj(YtY baseline s t tx wanted Obs Observed)(YIT scan s t _ _ tx Snap E Outer))).
Qed.
End QdgU.
Module QdgV.
Import Qat QCj.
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
Import QaD QF5 Qbph Qev Qas QB8 QeN QT Qag Qb3 Qan QH9 Qah Qgo Qht QzC Qya QQ Qba QnJ Qai Qaf QJ QY QN Qau QG QBY Qo3 Qaz QvS Qayc Qtz Qr3 QuN QdZ Qd3D Qd3G Q3C.
Open Scope N_scope.
Local Definition sourceBase:N:=2701131776.
Local Opaque Yi guestAst evaluate.
Import QcnB Qd3G Qd3D QbR Qb9 Qat QCj.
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
Import QaD QF5 Qbph Qev Qas QB8 QeN QT Qag Qb3 Qan QH9 Qah Qgo Qht QzC Qya QQ Qba QnJ Qai Qaf QJ QY QN Qau QG QBY Qo3 Qaz QvS Qayc Qtz Qr3 QuN QdZ Qd3D Qd3G Q3C.
Open Scope N_scope.
Local Opaque Yi guestAst evaluate.
  Import Qd3G QdgT QdgU.
Theorem site_storage_loop(cut:word 64)input ctxt s0 k sys scan baseline(bentry:state 64 HostMemory.HostMemory)bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop lo lower hp0 outer sources(wlo:N)(watched:word 64->N->Prop):evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in reached QG.entry_call start(Yaq)sys ->reached(Yaq)sys Ybf scan ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->let wanted:=scan_words start pl bo in let owns:=Yai(YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop in let Tables:=fun X u=>Yj9 u bs pl rows n bo arr tx log buf cell dir floor packet(w2n stop-w2n packet)msg fence first owns X in let Inv:=fun u=>((exists X,Tables X u/\Yc3 u bs tx buf arr msg owns X/\Yhf u hp0 sources X/\Yll u bs bo buf(Yc9 sources) /\(Yp5 scan u bs tx sources/\mark_step scan u bs tx) /\(YbF scan msg ->YlA u msg) /\YNc cut scan u bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop X sources watched/\(YcB bentry bs ->YcB u bs) /\(YnK bentry bs bo arr tx buf wlo u/\(forall a,YD tx 72 a ->memory u a=memory bentry a))) /\YbA u msg) /\Ymf baseline u tx wanted/\YjN scan u tx in FLOOKUP(globals scan)Ybm=Some(ValWord buf) ->Inv scan ->w2n bs<=w2n arr+128 ->w2n arr+128<=floor ->sourceBase<=w2n bs ->w2n YG<=w2n bs ->w2n bs+80<=w2n bo ->w2n bo+72<=floor ->w2n bo+72<=dimword 64 ->w2n bs+80<=w2n buf ->w2n buf+64<=w2n tx ->aligned 3 buf -> (forall a,wanted a ->Yew owns lo bs arr buf a) ->Yhu scan tx hp0 outer sources ->88<=w2n(YE bs) ->w2n(YE bs)+52<=w2n bo ->w2n bo+88<=w2n arr ->w2n arr+128<=w2n buf ->w2n bs+80<=w2n(YE bs) ->Ybe start pl ->w2n YG<=w2n pl ->w2n pl+64<=w2n bs ->w2n bs<=w2n cut ->w2n cut+176<=w2n tx ->w2n msg+176<=w2n packet ->w2n packet+96<=w2n stop ->Yaj bs tx ->w2n(YE bs)+64<=w2n arr+128 ->YbF scan msg -> (forall w,FLOOKUP(globals scan)(strlit "ws")=Some(ValWord w) ->Ya1 start w) ->forall q inner,List.In q YtO ->reached Ybf scan q inner ->lower<=clock inner ->Inv inner.
Proof.
intros D start Sys At U Pair wanted owns Tables Inv Key Entry Order Floor Low Front Before Bo Fit BsBuf BufTx Al Selected Directory K88 KBo52 BoArr88 ArrBuf BsKey Nib SP PL Above Below Room Size Ord KeyBound Warm Space.
refine(site_initialized_cut_tail cut input ctxt s0 k sys scan baseline bentry bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop wanted lo lower hp0 outer sources wlo watched D Sys At U Pair Key Entry Order Floor Low Front Before Bo Fit BsBuf BufTx Al Selected Directory K88 KBo52 BoArr88 ArrBuf BsKey _).
intros u X Hit Time Live Ts Work((L&ws&item&W&Data& (Band&FromMid) &High&Watch) &Inc&Past)KB ScanIx.
destruct Live as(((Y&_&_&_&Peers&_&Hdr&_&_& ((Prot&_) &_)) &_) &_).
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YQ guestAst _ s0 D)).
pose proof(reached_trans _ _ _ _ _ _ Sys At)as ToMid.
pose proof(reached_trans _ _ _ _ _ _ At Hit)as Site.
destruct(YeN1 start scan u(proj1 M)ToMid Hit)as(call0&addr&slot&_&_&_&Addr&_).
assert(World:FLOOKUP(globals u)(strlit "ws")=Some(ValWord ws)).
{ rewrite(proj2(Yaf _ _(proj1 decoder_keeps_ws)Ybf scan _ _(YN _ _(proj1 M)_ _ ToMid)ltac:(vm_compute;reflexivity)Hit));exact W. }
split.
- refine(Yh22 start scan u bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop wanted X sources(proj1 M)ToMid Hit ltac:(lia)Ts Prot _).
exact(Yiyc cut input ctxt s0 k sys u lower bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop X sources ws item D Sys Site(Space ws W)Time U Pair Nib SP PL Before ltac:(lia)ArrBuf BufTx Floor Above Below Room Size Al Work KB(ex_intro _ addr(conj Addr(ScanIx addr Addr)))Prot Peers Ts(Hdr Warm)Data World Band Ord KeyBound High).
- intros t v RunIdx Post _ _.
destruct(Yjjo cut input ctxt s0 k sys u lower bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop X sources ws item v t watched D Sys Site(Space ws W)Time U Pair Nib SP PL Before ltac:(lia)ArrBuf BufTx Floor Above Below Room Size Al Work KB(ex_intro _ addr(conj Addr(ScanIx addr Addr)))Prot Peers Ts(Hdr Warm)Data World Band RunIdx High Post scan W FromMid Watch)as(Kept&New).
split;[exact New|split].
+intros p k0 J;left;exact(Inc p k0 J).
+intros p k0 a J C0;exact(eq_trans(Kept p k0 a J C0)(Past p k0 a J C0)).
Qed.
End QdgV.
Module QdgW.
Import QUF QCj.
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
Import QaD QqW QSi QF5 Qev Qas QB8 QeN QT Qb3 Qan QH9 Qgo Qht QzC Qya Qba QnJ Qai QJ Qab QGa QBY QG3 QaR QN Qau QG Qaz QvS Qtz Qr3 QuN QdZ QQS QGf Qat QaT Qd37 Qd3G Q3C.
Open Scope N_scope.
Local Definition sourceBase:N:=2701131776.
Local Opaque Yi guestAst evaluate.
Import QbR QqW Qb9 QUF QCj.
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
Import QaD QqW QSi QF5 Qev Qas QB8 QeN QT Qb3 Qan QH9 Qgo Qht QzC Qya Qba QnJ Qai QJ Qab QGa QBY QG3 QaR QN Qau QG Qaz QvS Qtz Qr3 QuN QdZ QQS QGf Qat QaT Qd37 Qd3G Q3C.
Open Scope N_scope.
Local Opaque Yi guestAst evaluate.
  Import Qd3G QdgV QdgT QdgU.
Theorem site_storage_from_accounts input ctxt s0 k sys scan ws(bentry:state 64 HostMemory.HostMemory)bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop lo lower hp0 outer sources(wlo:N)(watched:word 64->N->Prop):evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in reached QG.entry_call start(Yaq)sys ->reached(Yaq)sys Ybf scan ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->let cut:=Ydx arr in let wanted:=scan_words start pl bo in let owns:=Yai(YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop in let Tables:=fun X u=>Yj9 u bs pl rows n bo arr tx log buf cell dir floor packet(w2n stop-w2n packet)msg fence first owns X in let Inv:=fun u=>((exists X,Tables X u/\Yc3 u bs tx buf arr msg owns X/\Yhf u hp0 sources X/\Yll u bs bo buf(Yc9 sources) /\(Yp5 scan u bs tx sources/\mark_step scan u bs tx) /\(YbF scan msg ->YlA u msg) /\YNc cut scan u bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop X sources watched/\(YcB bentry bs ->YcB u bs) /\(YnK bentry bs bo arr tx buf wlo u/\(forall a,YD tx 72 a ->memory u a=memory bentry a))) /\YbA u msg) /\Ymf scan u tx wanted/\YjN scan u tx in FLOOKUP(globals scan)Ybm=Some(ValWord buf) ->forall reserve X,YoQ reserve scan bs pl rows n bo arr tx log buf cell dir floor packet(w2n stop-w2n packet)msg fence first owns X ->Yc3 scan bs tx buf arr msg owns X ->Yhf scan hp0 sources X ->Y7 scan bs tx msg fence first(fun b n=>owns b n \/Yc9 sources b n) -> (forall p k,Yc9 sources p k ->w2n fence<=w2n p) ->Y0M cut scan scan bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop X sources -> (YcB bentry bs ->YcB scan bs) ->YnK bentry bs bo arr tx buf wlo scan -> (forall a,YD tx 72 a ->memory scan a=memory bentry a) ->YbA scan msg ->w2n bs<=w2n dir ->w2n bs+80<=w2n buf ->w2n arr+128<=floor ->w2n bo+88<=w2n arr ->w2n arr+128<=w2n buf ->w2n buf+64<=w2n tx ->aligned 3 buf -> (forall a,wanted a ->Yew owns lo bs arr buf a) ->Yhu scan tx hp0 outer sources ->Yaj bs tx ->w2n(YE bs)+52<=w2n bo ->Ybe start pl ->w2n YG<=w2n pl ->w2n pl+64<=w2n bs ->w2n msg+176<=w2n packet ->w2n packet+96<=w2n stop ->YbF scan msg -> (forall w,FLOOKUP(globals scan)(strlit "ws")=Some(ValWord w) ->Ya1 start w) ->FLOOKUP(globals scan)(strlit "ws")=Some(ValWord ws) -> (forall p k,watched p k ->X p k) -> (forall item,YhF scan ws bs pl cut X item ->Yjjd scan bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop item watched) ->forall q inner,List.In q YtO ->reached Ybf scan q inner ->lower<=clock inner ->Inv inner.
Proof.
intros D start Sys Path U P cut wanted owns Tables Inv Key reserve X(Reg&Window&Sep&Read&Cover)Work Rows Rt Above Payload Link Carry Tx Stable DirFloor Before Floor Bo Arr Hi Align Words Directory Order BO Input Sponge PL Room Size Warm Space Name Inc Context.
pose proof(YiRK scan dir buf tx reserve Window)as Span.
assert(HeadFloor:YWv scan bs).
{ intros hp ix Pt Named Rd;pose proof(proj1(Span hp ix Pt Named Rd(Yo ix)88(or_introl(conj eq_refl eq_refl))));lia. }
pose proof(Yin7 scan bs tx msg fence first bo buf dir owns(Yc9 sources)Rt Span Before Hi Above)as Peers.
pose proof(Yhbz scan bs tx msg fence first owns sources Rt)as St.
assert(Hdr:YbF scan msg ->YlA scan msg).
{ destruct Rt as(h&os&fs&ws0&_&_&_&_&Bound&FM&_).
exact(Yh4g scan msg dir tx Span ltac:(lia)). }
assert(PayloadW:YNc cut scan scan bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop X sources watched).
{ split;[|split;[exact Inc|intros p len a J C;reflexivity]].
destruct Payload as(L&w&item&W&Data&Band&High).
rewrite Name in W;injection W as<-.
split;[exact L|exists ws,item;exact(conj Name(conj Data(conj Band(conj High(Context item Data)))))]. }
assert(Initial:Inv scan).
{ split;[split;[exists X|exact Stable]|].
- exact(conj(conj Reg(conj Cover(conj Sep HeadFloor)))(conj Work(conj Rows(conj Peers(conj(conj St(YJg scan scan bs tx eq_refl))(conj Hdr(conj PayloadW(conj Link(conj Carry Tx))))))))).
- exact(conj(YDd scan scan tx wanted eq_refl)(YQ7 scan tx)). }
pose proof Order as(BsKey&_).
assert(Min:sourceBase<=w2n bs)by(unfold sourceBase;change(w2n YG)with 2701132496 in Sponge;lia).
assert(End:w2n cut+176=w2n arr+128)by(apply Y7M;lia).
pose proof(site_storage_loop cut input ctxt s0 k sys scan scan bentry bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop lo lower hp0 outer sources wlo watched D Sys Path U P Key Initial ltac:(lia)Floor Min ltac:(lia)ltac:(lia)ltac:(lia)ltac:(pose proof(w2n_lt arr);lia)ltac:(lia)Hi Align Words Directory ltac:(lia)BO Bo Arr BsKey Input Sponge PL ltac:(lia)ltac:(lia)Room Size Order ltac:(lia)Warm Space)as Done.
exact Done.
Qed.
End QdgW.
Module QdgX.
Import QJ9 QtP QB0 Qzj Qau.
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
Import Qhr Qag Qaf QY QH0.
Import QUQ QWk.
Import QmO QdO QEc QtP.
Import Qb9 Qc1 QbR QpH Qd3 QQj QCc QuJ Qcv QbU QWc QPv QKQ QmH QBj QcD QlO QVm QUK QBs QqH Qlq QAW Qzj QV2 Qyq Qa9 QcC QJ9 Qla QKs QTs QB0 QaD Qev Qas QeN QT Qb3 Qan Qht QzC Qba QnJ Qai QJ Qab QGa QaR QN Qau QG Qaz QvS Qtz Qr3 QfA QdZ QGf QcF Qat QaT QU QWD Qbh QeK Q3C QSq Qd4.
Open Scope N_scope.
Local Definition sourceBase:N:=2701131776.
  Local Opaque Yi guestAst evaluate.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Import QVQ Qd2v Qd38 Qcnd Qcnc.
  Import Qd3J QdIq QdgW QdgT QdgU.
Theorem site_storage_finished input ctxt s0 fuel out en b first_head mid bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first lower nib ws item tailfin(seed:word 64->N->Prop) (Q:word 64->N->Prop):let retained:=fun p k=>seed p k \/Q p k in let reserve:=fun p k=>YdL(Ydx arr)item p k \/Q p k in let owns:=Yai(YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop in let Reg:=fun u X=>YoQ reserve u bs pl rows n bo arr tx log buf cell dir floor packet(w2n stop-w2n packet)msg fence first owns X in let Tables:=fun u=>exists X,(forall p k,retained p k ->X p k) /\Reg u X/\Yc3 u bs tx buf arr msg owns X in evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock fuel s0 in base_addr start=n2w sourceBase ->reached QG.entry_call start Yaq out ->reached Yaq out YaY en ->reached YaY en Ybb b ->w2n(YE bs)+52<=w2n dir ->w2n dir<=w2n buf ->Yaj bs tx ->w2n(YE bs)+52<=w2n arr+128 ->w2n pl+64<=w2n bs ->w2n(YE bs)+52<=w2n bo ->w2n bo+72<=dimword 64 ->sourceBase<=w2n msg ->Tables b ->FLOOKUP(globals b)Ybm=Some(ValWord buf) ->FLOOKUP(globals b)YaF=Some(ValWord nib) ->let lo:=N.max(w2n nib+64)(w2n YG)in lo<=w2n bs ->lo<=floor ->lo<=w2n arr+128 ->w2n bs+80<=w2n buf ->w2n buf+64<=w2n tx ->aligned 3 buf ->YbA b msg ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->lower<=clock mid ->Yjp b bs tx buf arr ->Ye3 b bs arr ->w2n bo+88<=w2n arr ->w2n arr+128<=w2n buf ->w2n arr+128<=floor ->w2n bs<=w2n arr ->Ya1 start ws ->YbF b msg ->Yj b=Yj en ->Yj1 en bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first -> (forall w q,Yay en w q ->Ylg bs arr tx packet q/\YhB bs buf q) ->YkY en dir ->Yay en ws item ->Ylu tailfin en bs pl rows n bo arr tx log buf msg fence first packet stop ->YnV en dir tx ->96<=w2n stop-w2n packet ->Ym6 tailfin en tx packet ->YBc item seed(w2n packet+96)tailfin en bs pl rows n bo arr tx log buf msg fence first ->Ya out(strlit "pl")pl ->w2n msg+176<=w2n packet ->reached Ybb b(While outer_guard YbX)first_head ->Yj first_head=Yj b ->evaluate(While outer_guard YbX,first_head)=(None,mid) ->reached Ybb b Ybf mid ->let High:=YdL(Ydx arr)item in Ybe start pl ->w2n YG<=w2n pl ->w2n bs<=w2n dir -> (forall a,Yf6 pl bo a ->Yew owns lo bs arr buf a) -> (forall c len,Q c len ->24<=len/\YLK arr buf tx packet msg c len) ->Yau Q item -> (forall p k,seed p k ->forall c len,Q c len ->YU c len p k) -> (forall c len,Q c len ->Yjo b b bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first c len(fun p k=>p=c/\k=len)) ->exists h0 outer sources,Yhu mid tx h0 outer sources/\ Y7 mid bs tx msg fence first(fun b n=>owns b n \/Yc9 sources b n) /\ forall q y,List.In q YtO ->reached Ybf mid q y ->lower<=clock y ->YSf y.
Proof.
intros retained reserve owns Reg Tables D start Base Root Sys Build KeyDir DirBuf Ord Low PL BO BOend Msg Init KB Nib lo L F I Before Hi Align Stable U P Cut Cb Rb BoArr88 ArrBuf ArrFloor Order Work Warm Frame Entry Bands Cache LiveEntry SourcePub Limits Size Published Iterator PLName FitPacket AV AE AL Site High.
intros Input Sponge DirFloor Words Each ItemQ SeedGap Seed.
assert(HighSeed:forall p k,High p k ->retained p k).
{ destruct Iterator as(_&_&chosen&_&_&_&_&Parts&_).
intros p k H;left;exact(proj2(Parts p k)(or_introl H)). }
pose proof(YN _ _(evaluate_decls_functions _ guestAst s0 D:code start=Yi)_ _(reached_trans _ _ _ _ _ _ Root(reached_trans _ _ _ _ _ _ Sys Build)))as CodeB.
destruct(YkNc input ctxt s0 fuel out en b first_head bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first lower nib ws item mid tailfin retained reserve seed(fun _ _ J=>or_introl J) (fun _ _ J=>or_introl J)D Base Root Sys Build KeyDir DirBuf Ord Low PL BO BOend Msg Init KB Nib L F I Before Hi Align Stable U P Cut Cb Rb BoArr88 ArrBuf ArrFloor Order Work Warm Frame Entry Bands Cache LiveEntry SourcePub Limits Size Published Iterator PLName FitPacket AV AE AL Site)as(Transport&StableB&_&SepMid&_&Link&Carry&Tx&KeepBlock&_&_&_&X&Ext&RegX&WorkX&h0&outer&sources&hp&old&fresh&warm&Ptr&Dir&Rows&Peer&Floor&Pair&Look&Sep&Directory&Use&MidData&_&_&Payload).
destruct Use as(Above&SeedOf&Use);pose proof(proj1 Use)as SrcUse;destruct Use as((_&Rt&_) &WarmMid&_&RowX).
assert(InFence:forall p k,Yc9 sources p k ->w2n fence<=w2n p).
{ pose proof Rt as(_&_&_&_&_&_&_&_&_&FM&_).
intros p k(r&J&W&Part);pose proof(Ymk tailfin h0 r p k(proj1(Rows r J W))Part).
pose proof(Above r J W);lia. }
assert(Name:FLOOKUP(globals mid)(strlit "ws")=Some(ValWord ws)).
{ pose proof LiveEntry as(_&_&_&_&_&Bind&_).
pose proof(YN _ _(evaluate_decls_functions _ guestAst s0 D:code start=Yi)_ _(reached_trans _ _ _ _ _ _ Root Sys))as C.
rewrite(proj2(Yaf _ _(proj1 ws_pointer_after_init)Ybb b _ _(YN _ _ C _ _ Build)eq_refl Site)).
change(FLOOKUP(globals(Yj b))(strlit "ws")=Some(ValWord ws));rewrite Frame;exact Bind. }
assert(PlLow:88<=w2n pl)by(change(w2n YG)with 2701132496 in Sponge;lia).
pose proof(YdV mid _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _(proj1 RegX))as Tabs.
assert(CarryQ:forall c len,Q c len ->Yjo b mid bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first c len(fun p k=>p=c/\k=len)).
{ intros c len J;exact(Transport c len(YjjE bs _ _ _ _ _ _ _(proj2(Each c len J))ltac:(lia)ltac:(lia)) (Seed c len J)). }
set(Src:=Yc9 sources)in*.
set(Both:=fun p k=>Q p k \/Src p k).
assert(SrcSpan:forall p k,Src p k ->w2n packet+96<=w2n p/\w2n p+k<=w2n h0).
{ intros p k(r&J&W&Part);destruct(Rows r J W)as((Base0&Key0&Wide0&Cont) &_).
pose proof(Ymk tailfin h0 r p k(proj1(Rows r J W))Part).
pose proof(Above r J W);split;[lia|].
exact(proj2(proj2(YcE tailfin h0(Yo r) (Yaw r) (table_stride r)_ Cont Base0 Wide0 p k Part))). }
assert(RtBoth:Y7 mid bs tx msg fence first(fun p k=>owns p k \/Both p k)).
{ refine(YHp mid bs tx msg fence first owns Q Src _ _).
- exact(Yiy2 mid bs tx msg fence first owns Q(proj1 Tabs)(fun p k J=>proj1(proj2(CarryQ p k J)))).
- exact(YeA mid bs tx msg fence first _ _ Rt(fun _ _ J=>or_intror J)). }
assert(ReadsBoth:Ydp mid dir(Ymo Both)).
{ pose proof Tabs as(_&hp1&parts&records&zones&_&_&_&_&Cat&_).
apply(Ys9 mid hp1 dir parts records zones Both Cat);intros p k[J|J].
- exact(Yiy1 b mid _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _(CarryQ p k J)).
- destruct(SrcSpan p k J)as(Lo1&Hi1).
exact(YiyQ b mid _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Src p k SrcUse J(InFence p k J)ltac:(lia)). }
exists h0,outer,sources.
split;[exact Directory|split;[exact Rt|]].
assert(NibOrigin:FLOOKUP(globals(YcC start))YaF=Some(ValWord nib)).
{ refine(eq_trans(eq_sym(YiY input ctxt s0 fuel out b _ D Root(reached_trans _ _ _ _ _ _ Sys Build)))_);exact Nib. }
assert(Down:forall a,scan_words start pl bo a ->YBR pl bo lo a).
{ intros a[E|(Top&Sp&Ni)];[now left|right;split;[exact Top|specialize(Ni nib NibOrigin);unfold lo;lia]]. }
assert(Up:forall a,YBR pl bo lo a ->scan_words start pl bo a).
{ intros a[E|(Top&Low0)];[now left|right;unfold lo in Low0;split;[exact Top|split;[lia|]]].
intros other Fetch;rewrite NibOrigin in Fetch;injection Fetch as<-;lia. }
assert(WordsAll:forall a,scan_words start pl bo a ->Yew owns lo bs arr buf a).
{ intros a J;refine(YiyS bs pl rows n bo arr tx log buf fence first packet stop lo _ PL _ Words a(Down a J)); [unfold lo;change(w2n YG)with 2701132496;lia|lia]. }
assert(KeyMid:FLOOKUP(globals mid)Ybm=Some(ValWord buf)).
{ rewrite(proj2(Yaf _ _(proj1 builder_key_checks)Ybb b _ _ CodeB ltac:(vm_compute;reflexivity)Site));exact KB. }
assert(Space:forall w,FLOOKUP(globals mid)(strlit "ws")=Some(ValWord w) ->Ya1 start w).
{ intros w Now;rewrite Name in Now;injection Now as<-;exact Work. }
unshelve epose proof(site_storage_from_accounts input ctxt s0 fuel out mid ws b bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop lo lower h0 outer sources lo Both D Root(reached_trans _ _ _ _ _ _ Sys(reached_trans _ _ _ _ _ _ Build Site))U P KeyMid reserve X RegX WorkX RowX Rt InFence(Payload PlLow HighSeed)Link Carry Tx SepMid DirFloor Before ArrFloor BoArr88 ArrBuf Hi Align WordsAll Directory Ord BO Input Sponge PL FitPacket ltac:(lia)WarmMid Space Name _ _)as Loop.
{ intros p k[J|(r&Ir&Wd&Part)];[exact(Ext p k(or_intror J))|exact(proj2(RowX r Ir Wd)p k Part)]. }
{ intros actual Now.
assert(actual=item).
{ pose proof MidData as(_&_& (_&Slot) &_&_& (top&Rd) &_).
pose proof Now as(_&_& (_&Slot') &_&_& (top' &Rd') &_).
apply(Yba mid top' top actual item(YaQ mid top' actual Rd') (YaQ mid top item Rd));rewrite Slot in Slot';now injection Slot'. }
subst actual.
pose proof(proj1 Tabs)as(_&_&_&_&_&_&_&_&TxF&FenceM&_).
refine(Yjjy mid bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first item Both Tabs RtBoth ReadsBoth _ _ _).
- intros h ix Pt Nm Good p k c l J Z.
destruct(proj1(proj2 RegX)h ix Pt Nm Good c l Z)as(Low0&Hi0&Buf0&Gap).
destruct J as[J|J].
+pose proof(Gap p k(or_intror J))as G;unfold YU in*;tauto.
+pose proof(InFence p k J);right;lia.
- intros p k z l[J|J]Z;[|exact(Peer ws item LiveEntry p k z l J Z)].
exact(ItemQ p k z l J Z).
- intros p k[J|J].
+exact(proj2(Each p k J)).
+pose proof(proj1(SrcSpan p k J));apply YjjB;lia. }
intros q y Q0 Ay Cy;destruct(Loop q y Q0 Ay Cy)as(((X1&Tb&_&_&_&_&_&_&_& ((Pr&_) &_)) &_) &_).
exists bs,pl,rows,n,bo,arr,tx,log,buf,cell,dir,floor,packet,(w2n stop-w2n packet),msg,fence,first,owns,X1.
split;[exact Tb|split;[exact Pr|split]].
- rewrite(proj2(Yaf _ _(proj1 builder_key_checks)Ybf mid _ _(YN _ _ CodeB _ _ Site)ltac:(vm_compute;reflexivity)Ay));exact KeyMid.
- pose proof(w2n_lt tx);lia.
Qed.
End QdgX.
Module QdgY.
Import Qcml Qcb QaI Qcn3 Q8k Qcmm Qcn2 QZv Qla Qcn4 QmO QlT Qbk Qak Qac QA2 QR3 Qtx QH0 QfA QSq Q7a Qe5 Qaj QQ QGg QGs QFx Qti Qcnd Qcne QFF Qq5 QVQ QJ9 QtP Qaa Qau.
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
Import QUQ QWk Qcr.
Import QdO QEc.
Import Qb9 Qc1 QpH QQj QCc QWc QPv QKQ QmH QBj QcD QlO QVm QUK QBs QqH Qlq QAW Qb5 QOH QV2 Qa9.
Import QKs QTs.
Import QaD Qev Qas QeN Qb3 Qan Qht QzC Qba Qai QaR QG Qaz Qtz QdZ Qat QaT Qae QWD QN QT QJ QaQ Qcv QbU Qap QY Qab Qef QeF Qcml Qcb QaI Qcn3 Q8k Qcmm Qcn2 QZv Qla Qcn4 QmO QlT Qbk Qak Qac QA2 QR3 Qtx QH0 Qaa QfA QSq Q7a Qe5 Qaj QQ QGg QGs QFx Qti Qcnd Qcne QFF Qq5 QtP QVQ QJ9 Qau.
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
Import QaD QcD Qb9 Qb5 Qev Qas QeN QT Qb3 Qan Qht QzC Qba Qc1 Qai QJ Qab QpH QqH QPv QBj QQj QKQ QBs QCc Qlq QN Qat QG Qaz QAW Qtz Qcv QbU Qae QdZ QG2 QHj QaX.
Import extra.
Import QWc QmH QlO QVm QUK QOH QV2 Qa9 QKs QdO Qcr.
Import QEc QUQ QTs QWk QaT QVg Qsj Qe5 QqH QtW QY Qab Qae Qat Qb5 Qlq QeF QH1 QEL Qcox Q7Z QWD QKQ QCD QaR QUM.
Open Scope N_scope.
Local Opaque Yi guestAst evaluate.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Local Definition sourceBase:N:=2701131776.
  Import Qtz QeN QdgX QdgT QdgU.
Theorem builder_directory packet input ctxt s0 fuel(sys en b first_head z:S)bs pl rows n bo arr lower:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock fuel s0 in mapped start ->base_addr start=n2w sourceBase ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->reached QG.entry_call start Yae sys ->reached Yae sys YaY en ->reached YaY en Ybb b ->Yj b=Yj en ->reached Ybb b(While outer_guard YbX)first_head ->Yj first_head=Yj b ->evaluate(While outer_guard YbX,first_head)=(None,z) ->lower<=clock z ->Ybe start pl ->w2n YG<=w2n pl ->w2n pl+64<=w2n bs ->w2n bs+80<=w2n(YE bs) ->w2n(YE bs)+52<=w2n bo ->w2n bs+80<=w2n bo ->w2n bo+88<=w2n arr -> (exists cell,YbR sys bo arr pl rows n bs cell) -> (forall out,reached QG.entry_call start Yaq out ->reached Yaq out YaY en ->YjXT packet sys out en b bs pl rows n bo arr) ->YdM start en bs arr ->reached Ybb b Ybf z ->exists tx msg fence first h0 outer sources,Yhu z tx h0 outer sources/\ (exists owns,Y7 z bs tx msg fence first owns) /\ forall q y,List.In q YtO ->reached Ybf z q y ->lower<=clock y ->YSf y.
Proof.
intros D start M Base U P TxPath ToEn Build Frame Visit Entry1 Loop Time NibOrder Sponge PL Key BO Bound BA Prior Sites Cached Site.
pose proof(w2n_lt arr);pose proof Sponge as Sp;change(w2n YG)with 2701132496 in Sp.
pose proof(reached_trans _ _ _ _ _ _ TxPath ToEn)as R.
destruct(YAq start en(proj1 M)R)as(out&Root&Sys).
pose proof Cached as(_&ws&_&_&Work& (W&_) &_).
assert(Span:w2n arr+128<=dimword 64).
{ pose proof Prior as(cell&_&_&_&top&dir&parts&records&zones&buf&floor&_&_&_&Span&_).
pose proof(w2n_lt top);lia. }
destruct(Y27 start en ws bs arr ltac:(lia)ltac:(lia)ltac:(lia)Cached W)as(hp&item&PtE&WC0&Seed0).
assert(Ptr:Yn b hp)by(change(Yn(Yj b)hp);rewrite Frame;exact PtE).
assert(WC:YbY b hp ws item)by(change(YbY(Yj b)hp ws item);rewrite Frame;exact WC0).
destruct(Sites out Root Sys)as(tx&log&buf&cell&dir&floor&stop&msg&fence&first&tailfin&prev&v&initialX&heap0&savedRows&savedRegions&Private&Inner&ArrFloor&Warm&Entry&Positions&Buffer&PrevReads&DirKeep&SourcePub&Size&Iterator&Archive&PrivateKeep&Move&Header&Limit&Name&Index&Workspace&RawInput&PLName&FitPacket&Watch&Snap&Keep&CellName&LogName).
destruct Archive as(Ksys&StRow&Saved&OldCache&Registry&Installed&Pair0&Archived&IndexGap).
pose proof(reached_trans _ _ _ _ _ _ ToEn Build)as ToB.
pose proof(reached_byte_order _ _ _ _ ToB)as Byte.
pose proof(path_mapped _ _ _ _ M TxPath)as Ms.
pose proof(eq_trans(proj2(path_mapped _ _ _ _ Ms ToB))(eq_sym(proj2 Ms)))as Dom.
assert(Tsys:lower<=clock sys).
{ pose proof(Yas _ _ _ _ ToEn);pose proof(Yas _ _ _ _ Build);pose proof(Yas _ _ _ _ Visit);pose proof(evaluate_clock _ _ _ _ Loop);lia. }
destruct(Y4H start sys lower M Base U P TxPath Tsys)as(setup&baseFloor&_&Route&Code).
assert(Names:forall key,List.In key Y2v ->FLOOKUP(globals en)key=FLOOKUP(globals sys)key).
{ intros key J;rewrite(YDD _ _ _ Code Route key J).
exact(YDD _ _ _ Code(reached_trans _ _ _ _ _ _ Route ToEn)key J). }
assert(DirName:FLOOKUP(globals sys)(strlit "bal_accounts")=Some(ValWord dir)).
{ pose proof RawInput as(_&h1&p1&r1&z1&o1&f1&i1&_& (_&Tab&_) &_).
rewrite<-(Names _(or_introl eq_refl)).
change(FLOOKUP(globals(Yj en))(strlit "bal_accounts")=Some(ValWord dir)).
rewrite<-Frame;exact Tab. }
pose proof Prior as(catalogCell0&Cat0).
destruct(Y32 sys en bo arr pl rows n bs catalogCell0 dir Cat0 DirName(Names _(or_introl eq_refl)) (Names _(or_intror(or_intror(or_intror(or_introl eq_refl)))))DirKeep)as(KeyDir&DirFrame).
destruct(Y6K start sys lower _ b dir buf M Base U P TxPath Tsys ToB DirName Ksys)as(DirBuf&IXLow&Keys).
assert(KB:FLOOKUP(globals b)Ybm=Some(ValWord buf)).
{ rewrite(Keys _(or_intror(or_introl eq_refl)));exact Ksys. }
destruct Prior as(catalogCell&_&_& (hcat&jcat&kcat&members&acct&Hcat&_&Kcat&Align&ArrBuf&EndBuf&_) &_).
change(FLOOKUP(globals sys)Ybm=Some(ValWord kcat))in Kcat.
rewrite Ksys in Kcat;injection Kcat as<-.
assert(Hi:w2n buf+64<=w2n tx)by exact(N.le_trans _ _ _ EndBuf(Limit hcat Hcat)).
pose proof(Y6z sys b hcat Hcat(StRow hcat Hcat) (Keys _(or_intror(or_intror(or_introl eq_refl))))Header)as Origin.
assert(IndexLow:forall h ix,Yn sys h ->FLOOKUP(globals sys)(Yag true)=Some(ValWord(Yo ix)) ->YaB sys h ix ->w2n dir<=w2n(Yo ix)).
{ intros h ix _ K _;pose proof(IXLow _ K);lia. }
set(Q:=fun(_:word 64)(_:N)=>False).
assert(GapPrivate:forall c l,Q c l ->forall p k,Private p k ->YU c l p k)by(intros c l[]).
pose proof(Y8E sys b bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first v prev heap0 savedRows savedRegions Private initialX Q Saved OldCache Limit GapPrivate DirName Dom Byte PrivateKeep FitPacket Size RawInput)as Input.
assert(Before:w2n bs+80<=w2n buf)by lia.
assert(Ord:Yaj bs tx)by(unfold Yaj;split;lia).
assert(Msg:sourceBase<=w2n msg).
{ pose proof Input as((h0&os&fs&ws0&_&_&_&_&EndTx&StartMsg&_) &_).
unfold sourceBase;lia. }
assert(Published:Ym6 tailfin en tx packet).
{ destruct SourcePub as(RunTabs&SameD&SameB&Words0&Keys0).
pose proof(w2n_lt stop).
exact(YUK tailfin en bs tx msg fence first _ packet(w2n stop-w2n packet)RunTabs(or_intror(conj eq_refl eq_refl))Size FitPacket ltac:(lia)SameD SameB Words0 Keys0). }
assert(Bands:forall w q,Yay en w q ->Ylg bs arr tx packet q/\YhB bs buf q).
{ intros w q Live;split;[exact(Positions w q Live)|].
intros p k Seg.
assert(Gap:YU bs(w2n buf+64-w2n bs)p k).
{ refine(Move v prev w q OldCache Live bs(w2n buf+64-w2n bs)ltac:(lia)ltac:(lia)ltac:(lia)_ p k Seg).
intros a l J;destruct(Buffer a l J);unfold YU;lia. }
unfold YU in Gap;lia. }
pose proof(YdV b _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Input)as Tabs.
pose proof(Y6A sys b bs pl rows n bo arr tx log buf cell dir floor packet(w2n stop-w2n packet)msg fence first _ Tabs Name Archived Origin Limit Snap)as Cb.
pose proof Tabs as(_&top&ps&rs&zs&old&fresh&accIndex&Htop&_&_&_&_&_&_&IName&_&_&IReady&_).
assert(TopTx:w2n tx<=w2n top).
{ pose proof Input as((h1&os&fs&ws1&Pt&_&_&_&TxEnd&StartMsg&MsgEnd&EndTop&_) &_).
pose proof Htop as TopHeap;unfold Yn in Pt,TopHeap;rewrite TopHeap in Pt;injection Pt as<-;lia. }
assert(HeadPtr:Yn en top).
{ change(Yn(Yj en)top);rewrite<-Frame;exact Htop. }
destruct(YZr sys en dir tx top DirFrame Ms HeadPtr Limit TopTx(eq_trans(proj2(path_mapped _ _ _ _ Ms ToEn))(eq_sym(proj2 Ms)))(reached_byte_order _ _ _ _ ToEn))as(AcOrigin&Transfer).
pose proof(YTP sys b(Yyw sys en b AcOrigin(YAG en b Frame))Origin Pair0)as Pair.
destruct(Y2o sys en b dir tx top accIndex v prev Frame Htop IName IReady(Transfer _ PrevReads)OldCache(fun w q=>Move v prev w q OldCache))as(Cache&Limits).
assert(ReadsB:forall c l,Q c l ->Ydp b dir(Yij c l))by(intros c l[]).
assert(Limit0:Ydp b dir(Ymo Q)).
{ pose proof Tabs as(_&hp1&parts&records&zones&_&_&_&_&Cat&_).
exact(Ys9 b hp1 dir parts records zones Q Cat ReadsB). }
assert(End0:forall h ix,Yn sys h ->FLOOKUP(globals sys)(Yag true)=Some(ValWord(Yo ix)) ->YaB sys h ix ->forall c k,YV ix c k ->(forall p0 k0,Q p0 k0 ->YU p0 k0 c k)).
{ intros h ix Hix Nm Rd c k Piece p0 k0[]. }
pose(Old:=fun h ix Hix Nm Rd=>conj(IndexLow h ix Hix Nm Rd)(IndexGap h ix Hix Nm Rd)).
assert(Stable:YbA b msg).
{ pose proof(Yti en b dir(w2n tx)Frame(proj1 Limits))as(h&parts&records&zones& (HeadP&_) &_&Reads).
pose proof Input as((h1&os&fs&ws1&_&_&_&_&TxEnd&Fence&_) &_).
intros hIndex index PtrI Nm Ri a len Seg.
unfold Yn in PtrI,HeadP;rewrite HeadP in PtrI;injection PtrI as<-.
pose proof(Reads index Nm Ri a len Seg)as End;split;[left;lia|].
intros warm r p k WarmRows In Rsite Piece;left.
pose proof(Yxf b msg warm WarmRows(proj1 Warm)(proj2 Warm)r In).
pose proof(Ymk b _ r p k Rsite Piece);lia. }
pose proof Work as(_&_&_&nib&N&_).
assert(Nib:FLOOKUP(globals b)YaF=Some(ValWord nib)).
{ rewrite(YiY input ctxt s0 fuel out b _ D Root(reached_trans _ _ _ _ _ _ Sys Build));exact N. }
pose proof(NibOrder nib N)as N0.
set(lo:=N.max(w2n nib+64)(w2n YG)).
assert(L:lo<=w2n bs)by(unfold lo;lia).
assert(LiveEntry:Yay en ws item).
{ pose proof Entry as(w0&i0&_&_&Live&_).
pose proof(Ypm en b w0 i0 Live(f_equal(@Yx _)Frame) (f_equal(@memaddrs 64 _)Frame)(f_equal(@be 64 _)Frame))as LiveB.
pose proof LiveB as(h&HeapB&Al&Cap&Low&Name0&_).
unfold Yn in HeapB,Ptr;rewrite Ptr in HeapB;injection HeapB as<-.
pose proof(proj1 WC)as Name1;rewrite Name0 in Name1;injection Name1 as<-.
assert(Same:Yay b w0 item)by(exists hp;exact(conj Ptr(conj Al(conj Cap(conj Low WC))))).
destruct(live_cache_unique b w0 i0 w0 item LiveB Same)as(_& ->);exact Live. }
assert(TxPacket:w2n tx<=w2n packet).
{ pose proof(proj1 Input)as(_&_&_&_&_&_&_&_&T&FM&_);lia. }
destruct(YIs item(w2n packet+96)tailfin en bs pl rows n bo arr tx log buf msg fence first Iterator)as(seed&Seed).
assert(Span0:forall p k,Q p k ->88<=w2n p/\24<=k/\w2n p+k<=w2n tx)by(intros p k[]).
pose proof(YLB sys tailfin en b prev v bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first _ initialX seed item ws Q Span0 Limit0 End0 Seed Frame LiveEntry SourcePub(proj1(Bands ws item LiveEntry))ltac:(lia)ltac:(lia)ltac:(lia)TxPacket(proj1 Cache)Limits OldCache Move Cb Pair Origin Limit Old Name Index Workspace Input)as Init.
set(region:=Yai(YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop).
assert(Words:forall a,Yf6 pl bo a ->Yew region lo bs arr buf a).
{ assert(PLFit:w2n pl+64<=dimword 64)by(pose proof(w2n_lt bs);lia).
assert(BEFit:w2n bo+72<=dimword 64)by(pose proof(w2n_lt arr);lia).
intros a Field;destruct(YvX bs pl rows n log bo arr(BuilderKeyBuffer buf)tx a PLFit BEFit Field)as(p&len&Rsite&Wsite).
assert(Cover:exists p len,region p len/\YD p len a)by(exists p,len;split;[left;left;left;exact Rsite|exact Wsite]).
unfold lo;change(w2n YG)with 2701132496 in*.
destruct Field as[<-|[<-|[<-|[<-|[]]]]];unfold Yew;rewrite Yq by lia;repeat split;try lia;try(left;lia);try(right;lia);exact Cover. }
pose proof(YQV sys b bs tx arr _ Inner Registry ltac:(lia)Snap)as Rb.
destruct(site_storage_finished input ctxt s0 fuel out en b first_head z bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first lower nib ws item tailfin seed Q D Base Root Sys Build KeyDir DirBuf Ord ltac:(lia)PL BO ltac:(lia)Msg Init KB Nib L ltac:(lia)ltac:(lia)Before Hi Align Stable U P Time Cb Rb BA ArrBuf ArrFloor ltac:(lia)Work Warm Frame Entry Bands Cache LiveEntry SourcePub Limits Size Published Seed PLName FitPacket Visit Entry1 Loop Site NibOrder Sponge ltac:(lia)Words(fun _ _ J=>match J with end) (fun _ _ _ _ J _=>match J with end) (fun _ _ _ _ _ J=>match J with end) (fun _ _ J=>match J with end))as(h0&outer&sources&Dir0&Rt&All).
exists tx,msg,fence,first,h0,outer,sources;split;[exact Dir0|split;[eexists;exact Rt|exact All]].
Qed.
End QdgY.
Module QdgZ.
Import Base Classical.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Basic Ast HostMemory.
Import SourceSemantics.
Import QN QT QG QQ QJ QY Qah Qaw Qcy Qb6 Qai Qak Qem QaI QbL QeN Qcl Qcn Qfl QrC Qso Qwq QsZ Quc QPV.
Open Scope N_scope.
Import Qdc QPM QaP QaX QWA QbY Qas QET Qow QOD Qcy Qha Qef QhA Qkb QzZ QaH Qap QfF QT Qqh Qai QeF Qa9 QaQ Qab QvP Qh5 QyK Qaf QaM QQ QbF QJ QN QG Qak QUY Qsj QQu QA2 QmO QpH QlT Qq2 Qyj Qq5 Qaw Qah Qti QmH QY QRP QGg QFF QaI QqH QGs QH1 QEL QEQ Q7Z QCD QeN QaT Qat Q3Y Qso Q3l QdIm QBf QdIw Q7s QUM QdPU QdPu QdPw QXS.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst panSem.evaluate evaluate_decls.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
  Import QdgT QdgU QdgY Qya Qyq.
  Lemma entry_facts_clock {F}c(y:state 64 F):YSf(Ycw c y) ->YSf y.
Proof.
intros(bs&pl&rows&n&bo&arr&tx&log&buf&cell&dir&floor&packet&bytes&msg&fence&first&owns&X&T&Pr&K&Fit).
exists bs,pl,rows,n,bo,arr,tx,log,buf,cell,dir,floor,packet,bytes,msg,fence,first,owns,X.
split;[exact(YYZ(Ycw c y)y _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ eq_refl T)|split;[exact(YKS(Ycw c y)y bs tx buf arr eq_refl Pr)|split;[exact K|exact Fit]]].
Qed.
Theorem entries_from_scans input ctxt s0 k lower:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in YC QG.entry_call start(lower+1) ->YB QG.entry_call start(lower+1) ->YkMx start lower ->forall sys(z:S),reached QG.entry_call start Yae sys ->reached Yae sys Ybf z ->forall q y,List.In q YtO ->reached Ybf z q y ->lower+1<=clock y ->YSf y.
Proof.
intros D start U P Scans sys z Root At q y Q Ry Ty.
assert(Tz:lower+1<=clock z)by(pose proof(Yas _ _ _ _ Ry);lia).
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YQ guestAst _ s0 D)).
pose proof(Yaa _ _ _ D)as Base.
destruct(YkvI sys z(YN _ _(proj1 M)_ _ Root)At)as(inc&b&fh&z1&Route&Build&Frame&Visit&Entry&Loop&Tail& ->).
pose proof(evaluate_clock _ _ _ _ Loop)as T1;pose proof(Yas _ _ _ _ Visit)as T2;pose proof(Yas _ _ _ _ Build)as T3;pose proof(Yas _ _ _ _ Route)as T4.
destruct(Scans sys inc Root Route ltac:(lia))as(out&bo&arr&pl&rows&n&bs&cell&Origins&State&Selected&Work).
pose proof(proj1 Origins)as Places.
destruct(YvL input ctxt s0 k(lower+1)sys bo arr pl rows n bs cell D U P Places Root ltac:(lia)State)as(((_&Nib&_) &_) &BO&_).
assert(Before:YdM start inc bs arr).
{ pose proof State as(((Cat&Cache&_) &_) &_).
destruct(YAq start inc(proj1 M) (reached_trans _ _ _ _ _ _ Root Route))as(o&Init&To).
refine(Y1p start sys o inc inc bs pl rows n bo arr M Root Route(ex_intro _ cell Cat)Cache _).
destruct(YJ4 out start sys o inc inc bo arr pl rows n bs cell M(Yaa _ _ _ D)Root State Places Init Route Selected Work)as(tx0&log0&buf0&cell0&dir0&floor0&stop0&msg0&fence0&first0&tailfin0&prev0&v0&initialX0&hp0&registry0&oldRegions0&private0&Inner0&All).
exists tx0,log0,buf0,cell0,dir0,floor0,out,stop0,msg0,fence0,first0,tailfin0,prev0,v0,initialX0,hp0,registry0,oldRegions0,private0,Inner0.
exact All. }
pose proof Places as(b0&_&_&_&_&_&_&Sponge&Key&Bound).
pose proof State as(((Cat&_) &_) &_).
pose proof Cat as((_&Low&PL&_) & (idx&h&key&log&bs0&tab&_&_&_&_&_&_&_&BA&_) &_).
destruct(QdgY.builder_directory out input ctxt s0 k sys inc b fh z1 bs pl rows n bo arr(lower+1)D M Base U P Root Route Build Frame Visit Entry Loop Tz Nib Sponge PL Key BO Bound BA(ex_intro _ cell Cat))as(tx&msg&fence&first&h0&outer&sources&Dir& (owns&Tabs) &All);[|exact Before|exact Tail|].
{ intros o Init To;exact(YJ4 out start sys o inc b bo arr pl rows n bs cell M(Yaa _ _ _ D)Root State Places Init Route Selected(YjXY out sys inc b bs pl rows n bo arr Frame Work)). }
exact(All q y Q Ry Ty).
Qed.
Section Facts.
Hypothesis Ycn:covered_starts Yef.
Hypothesis Yei:covered_starts Ywv.
Theorem transaction_entries:covered_starts(fun _ _ s0 k=>forall sys z,reached QG.entry_call(set_clock k s0)Yae sys ->reached Yae sys Ybf z ->forall q y,List.In q YtO ->reached Ybf z q y ->YSf y).
Proof.
refine(Ya8 _ _ _(Yab _ _ Ye5(Yab _ _(Yi9 1 _ Ycn)(Yi9 1 _ Yei)))).
intros input ctxt s0 k(D&Facts&Meter&Runs&_)sys z Root At q y Q Ry.
unfold start_setup in D;unfold Yef in Facts;cbv zeta in Facts;destruct Facts as(M&Sites&_).
pose proof(Yaa _ _ _ D)as B.
destruct(Yfa(set_clock(k+1)s0)M B(Yfb _(proj1 M)Sites))as(U&P).
destruct(Ycd _ _ _ U P)as(U1&P1).
pose proof(YkMz input ctxt s0(k+1)0 D Meter Runs(N.le_0_l _)U1 P1)as Scans.
exact(entry_facts_clock 1 y(entries_from_scans input ctxt s0(k+1)0 D U1 P1 Scans(Ycw 1 sys) (Ycw 1 z) (Yg3 1 _ _ _ _ Root) (Yg3 1 _ _ _ _ At)q(Ycw 1 y)Q(Yg3 1 _ _ _ _ Ry) (N.le_add_l _ _))).
Qed.
End Facts.
End QdgZ.
Module Qdga.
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
Import QN QT QU Qbe Q2j Qf0 QTP Q1d Qab QaQ QQ.
Import panSem.
Import panProps.
Import QU QT Qao QQ QN QbM Qay.
Import SourceSemantics.
Import list.
Import Qsx QoT Qhj Qem QJ QeQ Qao Qg2 QaP Qm0 Qcz.
Import Classical.
Import Qcg QAf QzV.
Import List.
Import Base.
Import Qay QbM QaP Qao QQ.
Import Q1d Q2j IRPreSettled Q83 QdVU.
Import Qm0 Qcz Qcg QzV.
Import extra.
Open Scope N_scope.
Local Opaque Yi evaluate source_work.
Import QdVV.
Lemma charged_once {F}(inv:state 64 F ->N ->Prop)(g:exp 64)(b:prog 64)(p q:N):floor_ok b=true -> (forall s m w,inv s m ->mapped s ->eval s g=Some(ValWord w) ->w<>n2w 0 ->calm(dec_clock s)b p/\ (forall u r j,evaluate(b,dec_clock s)=(r,u) ->Ykh r=true ->source_work YA b(dec_clock s)=Some j ->j<=q) /\ forall u r,evaluate(b,dec_clock s)=(r,u) ->Ykh r=true ->exists m',m'<m/\inv u m') ->forall m s,inv s m ->calm s(While g b)(p+YA(While g b)+(YA(While g b)+q)*(m+1)).
Proof.
intros Fb Step;induction m as[m IH]using(well_founded_induction N.lt_wf_0).
intros s I M H t r k E S R W.
rewrite YaO in W;cbn[work_layer]in W;unfold Yam in W.
rewrite evaluate_eqn in E;cbn[evaluate_body]in E;rewrite fix_clock_evaluate in E.
destruct(eval s g)as[[[v]|fs|nm fs]|]eqn:G;try solve[injection W as<-;lia].
destruct(bool_decide(v=n2w 0))eqn:Z;cbn[negb andb]in E,W;[injection W as<-;lia|].
destruct(clock s=?0)eqn:C;[injection W as<-;lia|apply N.eqb_neq in C].
cbn[negb andb]in W;destruct(evaluate(b,dec_clock s))as[res u]eqn:B.
destruct(Step s m v I M G ltac:(intro e;apply(proj2(bool_decide_spec _))in e;congruence))as(Pay&Cheap&Next).
destruct(Yaz YA b(dec_clock s))as[j J].
rewrite<-YaO,J in W.
pose proof(YI _ _ _ _ B M)as Mu.
set(c:=YA(While g b))in*.
assert(Close:settles res=true ->room s<=room u ->j<=p)by(intros A Rb;exact(Pay M H u res j B A Rb J)).
assert(Floor:settles res=true ->room u<=room s/\has_heap u)by(intro A;exact(YdS b(dec_clock s)u res Fb M H B(YGi res A))).
assert(Go:Ykh res=true ->evaluate(While g b,u)=(r,t) ->match source_work YA(While g b)u with Some h=>Some(c+(j+h))|None=>None end=Some k ->k<=p+c+(c+q)*(m+1)).
{ intros Rep E2 W2;destruct(Next u res B Rep)as(m' &Lt&Iu).
assert(Sr:settles res=true)by(destruct res as[[]|];try discriminate Rep;reflexivity).
destruct(Floor Sr)as(Ru&Hu);destruct(Yaz YA(While g b)u)as[h Hh];rewrite Hh in W2;injection W2 as<-.
assert(Fw:floor_ok(While g b)=true)by exact Fb.
destruct(YdS _ u t r Fw Mu Hu E2(YGi r S))as(Rt&_).
pose proof(Cheap u res j B Rep J);pose proof(IH m' Lt u Iu Mu Hu t r h E2 S ltac:(lia)Hh).
assert((c+q)*(m'+1)<=(c+q)*m)by(apply N.mul_le_mono_l;lia);lia. }
destruct res as[res|];[destruct res|];cbn[Ykh]in W;try(injection E as<- <-;try discriminate S;injection W as<-;pose proof(Close eq_refl R);nia).
all:refine(Go eq_refl E _);destruct(source_work YA(While g b)u);exact W.
Qed.
Lemma skip_fee {F}(s t:state 64 F)r j:evaluate(YLs,s)=(r,t) ->Ykh r=true ->source_work YA YLs s=Some j ->j<=20.
Proof.
intros E Rep W;unfold YLs in E,W;rewrite evaluate_eqn in E;cbn[evaluate_body]in E;rewrite fix_clock_evaluate in E.
rewrite(evaluate_eqn(If _ _ _))in E;cbn[evaluate_body]in E.
rewrite YaO in W;cbn[work_layer]in W.
rewrite(evaluate_eqn(If _ _ _))in W;cbn[evaluate_body]in W.
destruct(eval s Ye0A)as[[[w]| | ]|]eqn:G in E,W;try solve[injection E as<- <-;discriminate Rep].
destruct(negb _)eqn:D in E.
- destruct(evaluate(Ye07,s))as[[res|]u]eqn:R in E;[|contradiction(Ye0B _ _ _ R)].
injection E as<- <-;pose proof(Ye0B _ _ _ R)as X;destruct res;try discriminate Rep;contradiction.
- rewrite D in W;rewrite(evaluate_eqn Skip)in W;cbn[evaluate_body]in W.
injection W as<-;vm_compute;discriminate.
Qed.
Definition remove_fee(n:N):N:=step_fee+60+(5+20)*(n+1).
Lemma remove_calm {F}(s:state 64 F)l n:mapped s ->Ya s(strlit "l")l ->Ya s(strlit "esz")(n2w 40) ->listed s l n ->calm s(Yh guestFn_bal_list_remove_idx)(remove_fee list_top).
Proof.
intros M L E Li.
change(calm s(Dec(strlit "n")One(YjY(strlit "l")8)(Dec(strlit "p")One(YjY(strlit "l")0)(Dec(strlit "i")One(Const(n2w 0)) (Seq(While remove_guard YLs)(panLang.Return(Const(n2w 0)))))))(remove_fee list_top)).
by_dec(step_fee+50+(5+20)*(list_top+1));[unfold remove_fee;fee|].
intros v V _;pose proof(Yl6O s l n 8 v M L Li ltac:(lia)V)as Short.
destruct Li as(data&cap& (_&Nn&_) &_).
pose proof(YEN s l 8 _ v L Nn V)as ->.
by_dec(step_fee+40+(5+20)*(list_top+1));[fee|intros v2 _ _].
by_dec(step_fee+30+(5+20)*(list_top+1));[fee|intros v3 V3 _].
cbn[eval]in V3;injection V3 as<-.
by_seq(step_fee+20+(5+20)*(list_top+1))5;[lia| |intros;by_quote].
lazymatch goal with|-calm ?w _ _=>set(y:=w)end.
assert(I:walk_inv n l y n).
{ exists 0;split;[apply N.add_0_r|unfold y,Ya in*;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;split;[reflexivity|split;[reflexivity|exact E]]]. }
clearbody y.
refine(YYv _ _ _ _ _(charged_once(walk_inv n l)remove_guard YLs step_fee 20 eq_refl _ n y I)).
{ transitivity(step_fee+20+(5+20)*(n+1));[|apply N.add_le_mono_l,N.mul_le_mono_l;lia].
apply N.add_le_mono;[vm_compute;discriminate|apply N.mul_le_mono_r,N.add_le_mono_r;vm_compute;discriminate]. }
intros u m w(i&Eq&Ih&Nh&Eh)Mu G Nz;split;[exact(Yl6P(dec_clock u)Mu Eh)|].
split;[exact(skip_fee(dec_clock u))|].
intros z r Run Rep;pose proof(Ye0C(dec_clock u)z i r Ih Run)as Case.
assert(z=set_var(strlit "i")(ValWord(n2w(i+1)))(dec_clock u))as ->by(destruct r as[[]|];try discriminate Rep;[contradiction Case|exact Case]).
destruct(N.eq_dec m 0)as[->|Pm].
- exfalso;assert(i=n)as ->by lia;exact(Nz(less_self u _ _ _ w Ih Nh G)).
- exists(m-1);split;[lia|exists(i+1);split;[lia|]].
unfold Ya in*;cbn[set_var set_locals locals dec_clock set_clock];rewrite !FLOOKUP_UPDATE;split;[reflexivity|split;[exact Nh|exact Eh]].
Qed.
End Qdga.
Module Qdgb.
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
Import QQ Qay QT QU QN QdH QaP Qab QeQ QbM Qr7 Qap Qbe QgI Qa7.
Import words alignment.
Import extra.
Import alignment.
Import QG QQ QJ QN QT QU Qby QaH QaX QaT QhI QbY Qab Qat QfS Qa9 QbX QfF Qgk Qap.
Import Qee.
Import option.
Import Qay QbM QaQ Q9v Qas Qt5 Qazy Qazz.
Import SiteTracker.
Import list.
Import alist.
Import QcK Qks Q5r.
Import QiB Qa2 Qa7 Qbe Qha.
Import Qf0 QgI QgM QzZ Qww.
Import QUk QgV.
Import ffi.
Import Qwt Qlc.
Import Qg2 QtU Qpy.
Import QiF Qef Qnj.
Import Qkb QiP.
Import QNI QKL Qas QQf Qat Qby QN QT QJ QU QG QQ QaX QaT Qab QbX.
Import finite_map alist.
Import panSem.
Import QN QT QJ.
Import panProps.
Import QG QbX QU QaX.
Import QNI Qb1F QQ QaH Qgk QJ Qab QfF QN Qby.
Import Base.
Import Qas QaM Qgk QfF Qat QU Qay Qby QiB QcYc QcYd QT QQ QaH QJ Qab QN QG.
Import HostMemory.
Import pan_commonProps.
Import QZg Qcoi QNI QdO QlO.
Import Qceo Qcep Qne Qq1 QoF QqG Qoz QM1 Qcfd Qcfc Qcfb QcfT Qcfg Qn4 Qcff Qcfa QrO QcfY QrK QcfX QrJ QcfW QrB QcTd Q8h Qas Qn8 Q1a Qlj QgQ Qh4 QcJ QcG QfF Q0O QnZ Qcfk Qcd4 Qcd1 Qcd2 Qcd3 Qcd6 Qcfl.
Import QcWv Q60 QfI QcXB Qcft Qcfs Qcg1 Qcg9 QcgG QlT QhK QhO QcZT QcYH.
Import Qx4 Qwz QiB.
Import QmD.
Import QbES QbBM QbBJ QbBL.
Import Qil SiteTracker.
Import Qdx Q8R QbR5 QQi.
Import Qf9 QZE Q8x QbBr QbBs QbBu QbBz QBR Qk2 QaQ Qq3 SiteEm.
Import QVF QmV QbR0 QbR1 QbR2 QbR3 QbR4 Qna Qng Qn2 QnN QjF QiK.
Import QbF.
Import QEx QwK QPT.
Import Qkz.
Import Q4J.
Import Qj5 Qgr.
Import Q17 Qgk Q0u QcK QHK QyN Q8y.
Import QeG QdH QoT.
Import QtL QF7 Qcs QPW QAJ.
Import Qpy Qat Qa9.
Import QMs QKr QCO.
Import Qbp.
Import QmN Qsx Qhj QbY Qem QSF Qww QAw QaP Qf0 Qa2.
Import QgM.
Import ProtectedGlobal.
Import QaM Qlc QCF Quj QAR Qa3 QCl QCy QDk QkO QbX QtK QmZ.
Import MessageFields.
Import QIY.
Import QG2 QHj QG QaH QT QU Qap QN QQ Qay Qum QbM QiZ Qab.
Import FrameIterationWork.
Import QJ Qee QR7.
Import Qby QV0 Qvj Qgp Qbu QBh Qbe Qa7.
Import BBPc.
Import BBJump.
Import BBSwap.
Import QfW QXc.
Import Qar1 Qx4.
Import Qlc QhD QaX QgV.
Import QIY.
Import Q4G.
Import QAw Qww.
Import QP5 QnC.
Import QEx QwK Qgp Qvj Q8G.
Import Qkz QP2 QF4 QUo.
Import QA1 QbOs Qbse.
Import QE1 QRk QbRq Qbp QgQ Qee Qbu.
Import BBCopy.
Import Qat Qfp.
Import BBPc QXY.
Import Qwa.
Import Qow QOD Qha QhA Qkb QzZ QfF QUk QgM QbX Qr7 Qhl Qa9 Qef.
Import QcZW Qbsv.
Import Qbsg Qbh0 Q9a QbS4 QPW Qa2 Q9o QAJ Qbsu Qbsh Qbh1 QbF Qup QcQM Q5F QcQk QcQN QaT Qk2 Qdx QpI QSu Qas Qb5y Q9X Q9y Qb5z Qb60 QaM QtL QDq.
Import ProtectedGlobal.
Import RunInvCont.
Import SiteEm QiZ PlacedSites Qs9 HandlerFam3 Qvw CoreSites2 SiteTracker Qjy QvR QkO QpM Qa7 Qe0 QsI QxC QaQ Qqf Qbe Qq3 CoreSites3.
Import QG QT QN QQ Qgk QaH QJ Qa3 Qay QaP Qab QU.
Import Qap FrameIterationWork.
Import QeG Qcs Qjc QcG Qby Q2V QRp QcK.
Import QRp.
Import QUo Qlc.
Import RunInvCont.
Import Qdc QLM QhA QgV QiB QJZ QLT QLE QtK QEM Qx4 QEg QIQ.
Import QBf LowCells QKU.
Import QLq QMj QfS QLA QFD QdO QEC QMa QaM QhI QbY Qa9 QMb Qr5 QLL QL8 QMN QNy QN3 QN4 QNH QOg QOq Qg2 QMA QgM Qwt QCF QAR QCl QCy QDk QOb QOo QOF QNV QOp QOL QxR QeQ QiF Qnj Qha Qkb QiP.
Import QBR QFE QKJ QLB.
Import QEr RmdEffect ShaEffect.
Import QPe QJ7 QOR QDq QJf Qke.
Import Qkm.
Import Qwr QD2 QME QC5.
Import QwW Qmz FirstDirectRows QnC Qas Qhl.
Import Qks Qat QEH.
Import QiN QTA QaT QjJ QRY QSu QcK Qdx Qby.
Import QbM Qum QF4.
Import SiteEm QiZ PlacedSites HandlerFam3 Qvw CoreSites2 Qjy QvR QkO QpM Qa7 Qe0 QsI QxC Qqf Qbe Qq3 CoreSites3 Qs9 Qk2 Qf9.
Import QJ0 LinDom LinRel.
Import QFt.
Import QP2 SiteTracker QbRO ProtectedGlobal.
Import QaQ QRk QhD.
Import Qef.
Import Q7l QbRy QU.
Import QPP QQh Qow Quj QbX QCu.
Import QtL Qkz QVW QF7 Qadj Qab QeG Qay QaX QT Qqb QaMp QAJ QQ QCJ Qcs QzL QbLt Qbu Qup Qap Qvj.
Import Qgp FrameIterationWork Qa3 Qbp QaP QaH QJ Qa2.
Import QAv QN QG QkV.
Import Qil QiK QnN QmD Qn2 QbF QmV QjF Qna Qng QT.
Import QU Qas QG QN QaH QJ.
Import FrameIterationWork.
Import Qa3 Qkh Qab QfW Qfp Ql5 Qa2 QoP Qbp Qay QaP Qjv QQ QgZ.
Import BBPc BBJump BBSwap BBCopy Qee Qj5.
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
Import Qgr QmN QS7.
Import QcXW.
Import FrameIterationWork Qa3 QaP QhK Qn6 QqK.
Import QpX Qn4 Qoz QcQK QcRB QgQ Qay Qbu Qa2 Qrs QcJ Q1a Qlj QnZ QcSW Q0O Qne Qh4 QcU5 QpB Qcs.
Import BBCopy.
Import QoF Qn8 QgZ Qbp Qq6 QhO Qrn Qrk Qrt Qqc Qp7 Qp5 Qp6 Qyp QfI QcG.
Import Qc3z QJc QqO QuY QcII QXX QcIL QcIP Q6K Q1J Qc3y QkV Qh5 Q5d QUh.
Import Qcpy QciK Qcqh.
Import Qcpk Qcpl.
Import QeN QYj QBZ QKV QV6 Qef QYk QXB QUI QaM Qdc ProtectedGlobal QaX QhI QfS Qbe QlT QCf QlO QiF Qnj Qha QgV Qkb QiP Qks.
Import QXL QX6.
Import QYm.
Import QM4 QYB QYO QdO Qab QaQ QT QU QQ QJ QN QED Qat QiN Qas QG QaT QDm Qt5 QNq QYJ QUL QPq QEc QWm Q0D Q0M Qyj Qa9 Qqh QQb Qchn QaH.
Import Q7r Q5P Qhv QSB QbY QfA QKn Qcpr QXq QPz QcqK Qsj Q9C.
Import QQb QcqP QG QJ QN QT QU QQ QbY Qh5.
Import QY9 QcqI QaX.
Import QaZc QaYF.
Import QQb.
Import Qa9.
Import QcK QaQ QU QED Qdc Qlc QdO Qqh QJ Qab QQ QG QN QT QaT QcvS QcvU Qctd QC6 Q5P Q1J Qat QdE8 Qc3r Qr5 QKn QcqK QPz QcqJ QcJ QdEE QcvM QcvY QcvZ QdDs QdDt QdDu QdE4.
Import Qh5 QeN ProtectedGlobal.
Import SiteTracker Q9C QXq.
Import QTO QTi Qyj Qsj Qhv QdE9 QdDo QaM QdE7 QdEB QdEC QdEG QdEA QdEe QdF0 QdFw.
Import QdBz Qat.
Import QaP QeQ QU QT QN QQ Qds Qfl Qay QJ QbM QaT Qat QcJI QcJM QdF0 QcJw QNJ.
Import SiteTracker QJ QQ QdDo.
Import QcJg QcJq QdIf QdKM QrN QdKQ QdKS Q83 Qcz.
Import Parameters.
Import Qsx QoT Qhj Qem QeQ Qg2.
Import QAf QbM QaP.
Import IRPreSettled.
Import Qm0 Qbe Qf0 Q1d.
Import Qat Qa9 QHH QG.
Import QN QT QU QQ Qab QgM QJ QaQ QZ7 QWO Qks.
Import Qay QiF Qa7 Qap QgI QdH Qr7 Q6R Q8B QYL Qhl QaBh QaT Qef Qnj Qha QgV Qkb QiP.
Import QqU SiteTracker QR8 QaxO Qvg QFU Qjy QVI.
Import QdVY Qcz Qcg Q83 QdVU QdVV Qdga.
Import extra.
Open Scope N_scope.
Local Opaque Yi evaluate source_work.
  Lemma table_get_decl:FLOOKUP Yi(strlit "htab_get")=Some([(strlit "t",One);(strlit "key",One)],(Yh guestFn_htab_get,Comb[One;One])).
Proof. vm_compute;reflexivity. Qed.
Section Get.
Context {F:Type}.
Implicit Types s z x:state 64 F.
Lemma get_entry s args tab key body ls rt:mapped s ->extra.OPT_MMAP(eval s)args=Some[ValWord tab;key] ->QJ.entry_call s(strlit "htab_get")args body ls rt ->body=Yh guestFn_htab_get/\Ya(set_locals ls(dec_clock s))(strlit "t")tab/\FLOOKUP ls(strlit "key")=Some key.
Proof.
intros M A En;destruct(Y5h s _ _ body ls rt[ValWord tab;key]_ _ _ M En A table_get_decl)as(-> & ->).
split;[reflexivity|split;reflexivity].
Qed.
Lemma get_calm s args tab key size price:mapped s ->extra.OPT_MMAP(eval s)args=Some[ValWord tab;key] ->ripe s tab size -> (forall x,Ya x(strlit "t")tab ->ripe x tab size ->calm x(Yh guestFn_htab_get)price) ->Yl63 s(strlit "htab_get")args price.
Proof.
intros M A R Q body ls rt En;destruct(get_entry s args tab key body ls rt M A En)as(-> &T&_).
split;[apply stays_floor;vm_compute;reflexivity|exact(Q _ T(YIN s _ tab size eq_refl eq_refl R))].
Qed.
Lemma get_result s args tab key owns body ls rt v z:mapped s ->extra.OPT_MMAP(eval s)args=Some[ValWord tab;ValWord key] ->QJ.entry_call s(strlit "htab_get")args body ls rt ->evaluate(body,set_locals ls(dec_clock s))=(Some(panSem.Return v),z) ->YmE s tab owns ->Yj z=Yj s/\(v=panSem.RStruct[ValWord(n2w 0);ValWord(n2w 0)] \/exists w,v=panSem.RStruct[ValWord(n2w 1);w] /\forall p,w=ValWord p ->owns p).
Proof.
intros M A En B O;destruct(get_entry s args tab _ body ls rt M A En)as(-> &T&K).
split;[exact(Ysl(set_locals ls(dec_clock s))z v(proj1 M)B)|].
destruct(YHP _ _ _ B)as[Miss|(st&w&_&_&Hit)];[left;exact Miss|right;exists w;split;[exact Hit|intros p ->]].
rewrite Hit in B;exact(YJ0(set_locals ls(dec_clock s))z tab key p owns(proj1 M)T K O B).
Qed.
End Get.
Lemma formed_listed {F}(s:state 64 F)out l data used slots:YLA s out l data used slots 40 ->listed s l used.
Proof. intros(V&Le&_&_&Lo&_& (_&Hi));exists data,slots;split;[exact V|split;[exact Le|split;[exact Lo|exact Hi]]]. Qed.
Section Remove.
Context {F:Type}(X:word 64->N->Prop)(s0:state 64 F).
Definition remove_body_fee:N:=300+(get20+(get32+(remove_fee list_top+del32))).
Theorem remove_quick(s:state 64 F)rows heap R out acc addr key idx:Yd6 X s0 s heap rows R out ->mapped s ->FLOOKUP(globals s)(strlit "bal_accounts")=Some(ValWord acc) ->ripe s acc 20 ->YmE s acc(fun rec=>exists r,rows rec r) ->Ya s(strlit "addr")addr ->Ya s(strlit "slot")key ->FLOOKUP(locals s)(strlit "idx")=Some(ValWord idx) ->calm s(Yh guestFn_remove_storage_write)remove_body_fee.
Proof.
intros Inv M Acc Ra Outer A K I;rewrite remove_body_exact;unfold remove_body_fee.
assert(Args:extra.OPT_MMAP(eval s)[Var Global(strlit "bal_accounts");Var Local(strlit "addr")]=Some[ValWord acc;ValWord addr])by(cbn[extra.OPT_MMAP eval];rewrite Acc,A;reflexivity).
by_bind get20(270+(get32+(remove_fee list_top+del32)));[fee|exact(get_calm s _ acc _ 20 get20 M Args Ra(fun x=>quick20 x acc))|].
intros body ls rt v z En B Mz _.
destruct(get_result s _ acc addr _ body ls rt v z M Args En B Outer)as(Fr&Val);clear En B.
lazymatch goal with|-calm ?w _ _=>set(s1:=w)end.
assert(F1:Yj s1=Yj s)by exact Fr.
assert(M1:mapped s1)by exact Mz.
assert(Ms:FLOOKUP(locals s1)(strlit "m")=Some v)by(unfold s1;apply YnZ).
assert(Os1:forall k,k<>strlit "m" ->FLOOKUP(locals s1)k=FLOOKUP(locals s)k)by(intros k Nk;unfold s1;rewrite Yke by exact Nk;reflexivity).
clearbody s1.
by_seq 20(240+(get32+(remove_fee list_top+del32)));[lia|by_quote|].
intros u Eu _ _;destruct(Yl6E _ _ _ _ Eu)as(-> &G);clear Eu.
destruct Val as[->|(w& -> &Own)];[cbn[eval]in G;rewrite Ms in G;vm_compute in G;discriminate G|clear G].
by_dec(220+(get32+(remove_fee list_top+del32)));[fee|].
intros vt Vt _;cbn[eval extra.OPT_MMAP]in Vt;rewrite Ms in Vt;destruct w as[[rec]|vs'|nm fs];cbn in Vt;try discriminate Vt.
rewrite !(proj1 WORD_ADD_0)in Vt;destruct(Own rec eq_refl)as(r&Hr).
assert(I1:Yd6 X s0 s1 heap rows R out)by(apply(Yl0 X s0 s);[exact F1|exact Inv]).
pose proof I1 as(((Rows&_) &_) & (_&_&_&Formed&_)).
destruct(Rows rec r Hr)as(Gr&Mr& (B32&Row&_&Owned) &_).
destruct(classical_dec _)in Vt;[|discriminate Vt].
rewrite Gr in Vt;injection Vt as<-.
change(Val(Word(Yo r)))with(ValWord(Yo r)).
set(s2:=set_var(strlit "t")(ValWord(Yo r))s1).
assert(M2:mapped s2)by exact M1.
assert(I2:Yd6 X s0 s2 heap rows R out)by(apply(Yl0 X s0 s1);[reflexivity|exact I1]).
assert(R2:ripe s2(Yo r)32)by exact(YIN s1 s2 _ _ eq_refl eq_refl(Yl6A s1 heap r 32 M1 Row B32)).
assert(O2:YmE s2(Yo r)(fun l=>R l 24))by(change(YmE s1(Yo r)(fun l=>R l 24));refine(YXk s1 heap r(n2w 32*n2w 8)%w _ _ Row Owned);rewrite B32;reflexivity).
assert(L2:YeHm s2 out R)by exact Formed.
assert(T2:Ya s2(strlit "t")(Yo r))by(unfold Ya,s2;apply YnZ).
assert(K2:Ya s2(strlit "slot")key)by(unfold Ya,s2;rewrite Yke,Os1 by discriminate;exact K).
assert(I2':FLOOKUP(locals s2)(strlit "idx")=Some(ValWord idx))by(unfold s2;rewrite Yke,Os1 by discriminate;exact I).
clearbody s2;unfold YeIK.
assert(Args2:extra.OPT_MMAP(eval s2)[Var Local(strlit "t");Var Local(strlit "slot")]=Some[ValWord(Yo r);ValWord key])by(cbn[extra.OPT_MMAP eval];rewrite T2,K2;reflexivity).
by_bind get32(202+(remove_fee list_top+del32));[fee|exact(get_calm s2 _ _ _ 32 get32 M2 Args2 R2(fun x=>quick32 x _))|].
intros body2 ls2 rt2 v2 z2 En2 Bd2 Mz2 _.
destruct(get_result s2 _ _ key _ body2 ls2 rt2 v2 z2 M2 Args2 En2 Bd2 O2)as(Fr2&Val2);clear En2 Bd2.
lazymatch goal with|-calm ?w _ _=>set(s3:=w)end.
assert(F3:Yj s3=Yj s2)by exact Fr2.
assert(M3:mapped s3)by exact Mz2.
assert(Ss:FLOOKUP(locals s3)(strlit "sl")=Some v2)by(unfold s3;apply YnZ).
assert(Os3:forall k,k<>strlit "sl" ->FLOOKUP(locals s3)k=FLOOKUP(locals s2)k)by(intros k Nk;unfold s3;rewrite Yke by exact Nk;reflexivity).
assert(I3:Yd6 X s0 s3 heap rows R out)by(apply(Yl0 X s0 s2);[exact F3|exact I2]).
clearbody s3;unfold remove_guard.
by_seq 20(180+(remove_fee list_top+del32));[lia|by_quote|].
intros u Eu _ _;destruct(Yl6E _ _ _ _ Eu)as(-> &G);clear Eu.
destruct Val2 as[->|(w& -> &Own2)];[cbn[eval]in G;rewrite Ss in G;vm_compute in G;discriminate G|clear G].
by_seq(40+remove_fee list_top)(130+del32);[lia| |].
- unfold YeIJ;by_drop(remove_fee list_top);[fee|].
intros body3 ls3 rt3 En3;pose proof(Yte s3 "bal_list_remove_idx" _ body3 ls3 rt3 _ M3 En3 ltac:(vm_compute;reflexivity))as ->.
split;[apply stays_floor;vm_compute;reflexivity|].
destruct En3 as(vs&Args3&Look&_).
cbn[extra.OPT_MMAP eval]in Args3;rewrite Ss,Os3,I2' in Args3 by discriminate;cbn in Args3;injection Args3 as<-.
unfold lookup_code in Look;rewrite(proj1 M3),remove_decl in Look.
destruct w as[[lw]|vs''|nm fs];(lazymatch type of Look with context[if ?c then _ else _]=>destruct c eqn:Sh end);try discriminate Look; [injection Look as<- _|exfalso;apply bool_decide_spec in Sh;inversion Sh as[|? ? ? ? Hs _];cbn in Hs;discriminate Hs..].
destruct(L2 lw(Own2 lw eq_refl))as(data&used&slots&Form).
refine(remove_calm _ lw used _ _ _ _);[exact M3|reflexivity|reflexivity|].
refine(YXm s2 _ lw used _(formed_listed s2 out lw data used slots Form)).
exact(f_equal(@memory 64 F)F3).
- intros u Cl Mu _;unfold YeIJ in Cl.
destruct(call_none _ _ _ _ Cl)as(b2&ls3&rt3&v3&z3&Entry&Body& ->);clear Cl.
pose proof Entry as(vs2&Args3&Look2&_).
cbn[extra.OPT_MMAP eval]in Args3;rewrite Ss,Os3,I2' in Args3 by discriminate;cbn in Args3;injection Args3 as<-.
unfold lookup_code in Look2;rewrite(proj1 M3),remove_decl in Look2.
destruct w as[[lw]|vs''|nm fs];(lazymatch type of Look2 with context[if ?c then _ else _]=>destruct c eqn:Sh end);try discriminate Look2; [injection Look2 as<- <- _|exfalso;apply bool_decide_spec in Sh;inversion Sh as[|? ? ? ? Hs _];cbn in Hs;discriminate Hs..].
pose proof(Own2 lw eq_refl)as Rx.
lazymatch type of Body with evaluate(_,?y)=_=>set(en3:=y)in*end.
assert(Ie3:Yd6 X s0 en3 heap rows R out)by(apply(Yl0 X s0 s3);[reflexivity|exact I3]).
pose proof(YeLg X s0 en3 z3 heap rows R out lw v3 Ie3 Rx(proj1 M3)eq_refl eq_refl Body)as(((Rows4&_) &_) &_).
destruct(Rows4 rec r Hr)as(_&_& (_&Row4&_) &_).
set(w2:=set_locals(locals s3)z3)in*.
assert(R4:ripe w2(Yo r)32)by exact(YIN z3 w2 _ _ eq_refl eq_refl(Yl6A z3 heap r 32 Mu Row4 B32)).
assert(Tw:Ya w2(strlit "t")(Yo r))by(change(FLOOKUP(locals s3)(strlit "t")=Some(ValWord(Yo r)));rewrite Os3 by discriminate;exact T2).
assert(Kw:Ya w2(strlit "slot")key)by(change(FLOOKUP(locals s3)(strlit "slot")=Some(ValWord key));rewrite Os3 by discriminate;exact K2).
clearbody w2;unfold YeII.
by_seq(110+del32)10;[lia| |intros;by_quote].
by_if(80+del32)5;[fee|intros _ _ _|intros _;by_quote].
by_drop del32;[fee|].
intros b5 ls5 rt5 En5;pose proof(Yte w2 "htab_del" _ b5 ls5 rt5 _ Mu En5 ltac:(vm_compute;reflexivity))as ->.
split;[apply stays_floor;vm_compute;reflexivity|].
refine(drop32(set_locals ls5(dec_clock w2))(Yo r)_(YIN w2(set_locals ls5(dec_clock w2))_ _ eq_refl eq_refl R4)Mu).
destruct En5 as(vs&A5&Lk&_);cbn[extra.OPT_MMAP eval]in A5;unfold Ya in Tw,Kw;rewrite Tw,Kw in A5;injection A5 as<-.
assert(Dp:option_map(fun d=>fst d)(FLOOKUP Yi(strlit "htab_del"))=Some[(strlit "t",One);(strlit "key",One)])by(vm_compute;reflexivity).
unfold lookup_code in Lk;rewrite(proj1 Mu)in Lk;destruct(FLOOKUP Yi(strlit "htab_del"))as[[ps[b0 r0]]|];[|discriminate Dp];cbn in Dp;injection Dp as ->.
destruct(_&&_)%bool in Lk;[|discriminate Lk];injection Lk as _<- _;reflexivity.
Qed.
End Remove.
Eval vm_compute in remove_body_fee.
End Qdgb.
Module Qdgc.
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
Import QN QT QU Qda Qbe Q2j Qf0 QTP Q1d QaN Qab QsX Q5M QaQ QQ Qad Qax QarK.
Import panSem.
Import panProps.
Import QU QT Qao QQ QN QbM Qay.
Import SourceSemantics.
Import list.
Import Qsx QoT Qhj Qem QJ QeQ Qao QaN Qg2 QaP Qbt Qad Qax Qm0 Qcz.
Import Classical.
Import Qcg Qad Qbt QAf QzV.
Import List.
Import Base.
Import Qay QbM QaP Qao QQ.
Import Q1d Q2j IRPreSettled Q83 QdVU.
Import QaHg Q5M QarK QaN Qm0 Qcz Qcg QzV.
Import extra.
Open Scope N_scope.
Local Opaque Yi evaluate source_work.
Import QdVV.
Lemma with_heap_calm {F}(s:state 64 F)p b:(has_heap s->calm s p b)->calm s p b.
Proof. intros A M H;exact(A H M H). Qed.
Definition grow_fee:N:=Yl6K 0.
Definition push_fee:N:=39300+grow_fee.
Lemma push_calm {F}(s:state 64 F)l n:mapped s ->Ya s(strlit "l")l ->Ya s(strlit "esz")(n2w 40) ->listed s l n ->calm s(Yh guestFn_lst_push)push_fee.
Proof.
intros M L E Li;unfold Yh,guestFn_lst_push;cbn[panLang.body];unfold push_fee.
by_dec(39290+grow_fee);[fee|].
intros v V _;pose proof(Yl6O s l n 8 v M L Li ltac:(lia)V)as Short.
destruct Li as(data&cap& (_&Nn&Cp) &NC&Lo&Hi).
pose proof(YEN s l 8 _ v L Nn V)as ->.
by_dec(39280+grow_fee);[fee|intros v2 V2 _].
pose proof(YEN(set_var(strlit "n")(ValWord(n2w n))s)l 16 _ v2 ltac:(unfold Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide _);congruence)Cp V2)as ->.
lazymatch goal with|-calm ?w _ _=>set(y:=w)end.
assert(Cy:Ya y(strlit "cap")(n2w cap))by reflexivity.
assert(I:Ya y(strlit "n")(n2w n) /\Ya y(strlit "esz")(n2w 40)).
{ unfold y,Ya in*;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;split;[reflexivity|exact E]. }
assert(My:mapped y)by exact M;clearbody y;destruct I as(Ny&Ey).
by_seq(39240+grow_fee)30;[lia| |intros;by_quote].
by_if(39220+grow_fee)5;[fee|intros _ _ _|intros _;by_quote].
apply with_heap_calm;intro Hy.
by_bind Yl6Q(220+grow_fee);[unfold Yl6Q,Yc3O;fee|exact(Yl6R y _ My)|].
intros body ls rt v3 z En Run Mz Same.
assert(Z:n=0).
{ destruct En as(vs&A&Lk&_);rewrite(proj1 My)in Lk.
destruct(Yed _ _ _ _ _ _ _ _ Yey Lk)as(w& -> &Hw& ->).
destruct(YTL(set_locals ls(dec_clock y))z w v3 My Hy Hw Run)as(Drop&_).
change(room(set_locals ls(dec_clock y)))with(room y)in Drop.
cbn[extra.OPT_MMAP eval]in A;unfold Ya in Cy,Ey;rewrite Cy,Ey in A;cbn in A.
rewrite !word_mul_n2w in A;injection A as<-.
change(room z+w2n(n2w(40*cap*2):word 64)<=room y)in Drop.
rewrite w2n_n2w in Drop;change(w2n Yy)with 2952790016 in Hi;change(dimword 64)with 18446744073709551616 in Drop.
rewrite N.mod_small in Drop by nia;nia. }
by_seq(160+grow_fee)30;[lia| |intros;by_quote].
by_drop grow_fee;[fee|].
lazymatch goal with|-Yl63 ?x _[?d;?q;?e]_=>assert(G:eval x e=Some(ValWord(n2w(40*n))))end.
{ cbn[eval extra.OPT_MMAP set_var set_locals locals];rewrite !FLOOKUP_UPDATE;unfold Ya in Ny,Ey.
repeat(destruct(decide _);try congruence);rewrite Ny,Ey;cbn;rewrite word_mul_n2w;reflexivity. }
intros body2 ls2 rt2 En2.
lazymatch type of En2 with QJ.entry_call ?w _ _ _ _ _=>destruct(Yl6L w _ _ _(40*n)Mz G ltac:(unfold list_top in Short;change(dimword 64)with 18446744073709551616;lia)body2 ls2 rt2 En2)as(Fl&Ca)end.
split;[exact Fl|refine(YYv _ _ _ _ _ Ca);rewrite Z;apply N.le_refl].
Qed.
Import Qdga.
Lemma upsert_skip_fee {F}(s:state 64 F)data i width:Ya s(strlit "i")(n2w i) ->Ya s(strlit "p")data ->Ya s(strlit "esz")(n2w width) ->forall t r j,evaluate(Ye0J,s)=(r,t) ->Ykh r=true ->source_work YA Ye0J s=Some j ->j<=20.
Proof.
intros Id P Width t r j E Rep W;unfold Ye0J in E,W;rewrite evaluate_eqn in E;cbn[evaluate_body]in E;rewrite fix_clock_evaluate in E.
rewrite(evaluate_eqn(If _ _ _))in E;cbn[evaluate_body]in E.
rewrite YaO in W;cbn[work_layer]in W.
rewrite(evaluate_eqn(If _ _ _))in W;cbn[evaluate_body]in W.
destruct(eval s Ye0A)as[[[w]| | ]|]eqn:G in E,W;try solve[injection E as<- <-;discriminate Rep].
destruct(negb _)eqn:D in E.
- unfold Ye0I in E;rewrite(evaluate_eqn(panLang.Return _))in E;cbn[evaluate_body Ye04 loc eval extra.OPT_MMAP]in E;rewrite P,Id,Width in E.
injection E as<- <-;discriminate Rep.
- rewrite D in W;rewrite(evaluate_eqn Skip)in W;cbn[evaluate_body]in W.
injection W as<-;vm_compute;discriminate.
Qed.
Definition upsert_fee:N:=150+(25*(list_top+1)+push_fee).
Lemma upsert_calm {F}(s:state 64 F)l n:mapped s ->Ya s(strlit "l")l ->Ya s(strlit "esz")(n2w 40) ->listed s l n ->calm s(Yh guestFn_lst_upsert_idx)upsert_fee.
Proof.
intros M L E Li.
change(calm s(Dec(strlit "n")One(YjY(strlit "l")8)(Dec(strlit "p")One(YjY(strlit "l")0)(Dec(strlit "i")One(Const(n2w 0)) (Seq YwP Y86))))upsert_fee);unfold upsert_fee.
by_dec(140+(25*(list_top+1)+push_fee));[fee|].
intros v V _;pose proof(Yl6O s l n 8 v M L Li ltac:(lia)V)as Short.
pose proof Li as(data&cap& (D0&Nn&_) &_).
pose proof(YEN s l 8 _ v L Nn V)as ->.
by_dec(130+(25*(list_top+1)+push_fee));[fee|intros v2 V2 _].
assert(L1:Ya(set_var(strlit "n")(ValWord(n2w n))s)(strlit "l")l)by(unfold Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact L).
pose proof(YEN _ l 0 data v2 L1 D0 V2)as ->.
by_dec(120+(25*(list_top+1)+push_fee));[fee|intros v3 V3 _].
cbn[eval]in V3;injection V3 as<-.
lazymatch goal with|-calm ?w _ _=>set(y:=w)end.
assert(I:Ya y(strlit "l")l/\Ya y(strlit "p")data/\walk_inv n l y n).
{ unfold y,Ya in*;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;split;[exact L|split;[reflexivity|]].
exists 0;unfold Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;split;[apply N.add_0_r|split;[reflexivity|split;[reflexivity|exact E]]]. }
assert(My:mapped y)by exact M;pose proof(YXm s y l n eq_refl Li)as Ly;clearbody y;destruct I as(Lw&Py&I).
by_seq(60+25*(list_top+1))(40+push_fee);[lia| |].
- unfold YwP;refine(YYv _ _ _ _ _(charged_once(fun u m=>walk_inv n l u m/\Ya u(strlit "p")data)remove_guard Ye0J 50 20 eq_refl _ n y(conj I Py))).
{ transitivity(60+25*(n+1));[|apply N.add_le_mono_l,N.mul_le_mono_l;lia].
apply N.add_le_mono;[vm_compute;discriminate|apply N.mul_le_mono_r;vm_compute;discriminate]. }
intros u m w((i&Eq&Ih&Nh&Eh) &Ph)Mu G Nz;split;[by_quote|].
split;[exact(upsert_skip_fee(dec_clock u)data i 40 Ih Ph Eh)|].
intros z r Run Rep;pose proof(Ye0K(dec_clock u)z data i 40 r Ih Ph Eh Run)as Case.
assert(z=set_var(strlit "i")(ValWord(n2w(i+1)))(dec_clock u))as ->by(destruct r as[[]|];try discriminate Rep;[contradiction Case|exact Case]).
destruct(N.eq_dec m 0)as[->|Pm].
+exfalso;assert(i=n)as ->by lia;exact(Nz(less_self u _ _ _ w Ih Nh G)).
+exists(m-1);split;[lia|split;[exists(i+1);split;[lia|]|]];unfold Ya in*;cbn[set_var set_locals locals dec_clock set_clock];rewrite !FLOOKUP_UPDATE;[split;[reflexivity|split;[exact Nh|exact Eh]]|exact Ph].
- intros q R Mq _;destruct I as(i&_&_&_&Ey).
pose proof(YFJ YwP eq_refl y q _(proj1 My)R)as Fr.
assert(Mem:memory q=memory y)by exact(f_equal(@memory 64 F)Fr).
assert(Lq:Ya q(strlit "l")l)by(unfold Ya;rewrite(Ybg(strlit "l")YwP eq_refl _ _ _ R Logic.I);exact Lw).
assert(Wq:Ya q(strlit "esz")(n2w 40))by(unfold Ya;rewrite(Ybg(strlit "esz")YwP eq_refl _ _ _ R Logic.I);exact Ey).
pose proof(YXm y q l n Mem Ly)as Lq2;clear - Mq Lq Wq Lq2.
unfold Y86;by_bind push_fee 25;[fee| |intros;by_quote].
intros body ls rt En;pose proof(Yte q "lst_push" _ body ls rt _ Mq En ltac:(vm_compute;reflexivity))as ->.
split;[apply stays_floor;vm_compute;reflexivity|].
assert(Two:Ya(set_locals ls(dec_clock q))(strlit "l")l/\Ya(set_locals ls(dec_clock q))(strlit "esz")(n2w 40)).
{ destruct En as(vs&A&Lk&_);cbn[extra.OPT_MMAP eval loc]in A;unfold Ya in Lq,Wq;rewrite Lq,Wq in A;injection A as<-.
assert(Dp:option_map(fun d=>fst d)(FLOOKUP Yi(strlit "lst_push"))=Some[(strlit "l",One);(strlit "esz",One)])by(vm_compute;reflexivity).
unfold lookup_code in Lk;rewrite(proj1 Mq)in Lk;destruct(FLOOKUP Yi(strlit "lst_push"))as[[ps[b0 r0]]|];[|discriminate Dp];cbn in Dp;injection Dp as ->.
destruct(_&&_)%bool in Lk;[|discriminate Lk];injection Lk as _<- _;split;reflexivity. }
exact(push_calm(set_locals ls(dec_clock q))l n Mq(proj1 Two)(proj2 Two)(YXm q _ l n eq_refl Lq2)).
Qed.
End Qdgc.
Module Qdgd.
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
Import QN QT QU Qa7 QmZ QQ Qbe Qr7 QaQ QJ Qab.
Import alignment.
Import Parameters.
Import Qha QaT.
Import QQ QWq.
Import list.
Import Qvg.
Import QN QT QU Qbe Qf0 Qab QaQ QQ QJ QWq Qef.
Import panSem.
Import QeN QbX QJ QaX QQ Qay QT QU QN QdH QaP Qab QeQ QbM Qr7 Qap Qbe QgI Qa7.
Import words alignment.
Import QQ QJ QN QT QU Qby QaH QaX QaT QhI QbY Qab Qat QfS Qa9 QbX QfF Qgk Qap.
Import Qee.
Import option.
Import Qay QbM QaQ Q9v Qas Qt5 Qazy Qazz.
Import SiteTracker.
Import alist.
Import QcK Qks Q5r.
Import QiB Qa2 Qa7 Qbe Qha.
Import Qf0 QgI QgM QzZ Qww.
Import QUk QgV.
Import ffi.
Import Qwt Qlc.
Import Qg2 QtU Qpy.
Import QiF Qef Qnj.
Import Qkb QiP.
Import QNI QKL Qas QQf Qat Qby QN QT QJ QU QQ QaX QaT Qab QbX.
Import finite_map alist.
Import QN QT QJ.
Import panProps.
Import QbX QU QaX.
Import QNI Qb1F QQ QaH Qgk QJ Qab QfF QN Qby.
Import Base.
Import Qas QaM Qgk QfF Qat QU Qay Qby QiB QcYc QcYd QT QQ QaH QJ Qab QN.
Import HostMemory.
Import pan_commonProps.
Import QZg Qcoi QNI QdO QlO.
Import Qceo Qcep Qne Qq1 QoF QqG Qoz QM1 Qcfd Qcfc Qcfb QcfT Qcfg Qcff Qcfa QrO QcfY QrK QcfX QrJ QcfW QrB QcTd Q8h Qas Qn8 Q1a Qlj QgQ Qh4 QcJ QcG QfF Q0O QnZ Qcfk Qcd4 Qcd1 Qcd2 Qcd3 Qcd6 Qcfl.
Import QcWv Q60 QfI QcXB Qcft Qcfs Qcg1 Qcg9 QcgG QlT QhK QhO QcZT QcYH.
Import Qx4 Qwz QiB.
Import QmD.
Import QbES QbBM QbBJ QbBL.
Import Qil SiteTracker.
Import Qdx Q8R QbR5 QQi.
Import Qf9 QZE Q8x QbBr QbBs QbBu QbBz QBR Qk2 QaQ Qq3 SiteEm.
Import QVF QmV QbR0 QbR1 QbR2 QbR3 QbR4 Qna Qng Qn2 QnN QjF QiK.
Import QbF.
Import QEx QwK QPT.
Import Qkz.
Import Q4J.
Import Qj5 Qgr.
Import Q17 Qgk Q0u QcK QHK QyN Q8y.
Import QeG QdH QoT.
Import QtL QF7 Qcs QPW QAJ.
Import Qpy Qat Qa9.
Import QMs QKr QCO.
Import Qbp.
Import QmN Qsx Qhj QbY Qem QSF Qww QAw QaP Qf0 Qa2.
Import QgM.
Import ProtectedGlobal.
Import QaM Qlc QCF Quj QAR Qa3 QCl QCy QDk QkO QbX QtK QmZ.
Import MessageFields.
Import QIY.
Import QG2 QHj QaH QT QU Qap QN QQ Qay Qum QbM QiZ Qab.
Import FrameIterationWork.
Import QJ Qee QR7.
Import Qby QV0 Qvj Qgp Qbu QBh Qbe Qa7.
Import BBPc.
Import BBJump.
Import BBSwap.
Import QfW QXc.
Import Qar1 Qx4.
Import Qlc QhD QaX QgV.
Import QIY.
Import Q4G.
Import QAw Qww.
Import QP5 QnC.
Import QEx QwK Qgp Qvj Q8G.
Import Qkz QP2 QF4 QUo.
Import QA1 QbOs Qbse.
Import QE1 QRk QbRq Qbp QgQ Qee Qbu.
Import BBCopy.
Import Qat Qfp.
Import BBPc QXY.
Import Qwa.
Import Qow QOD Qha QhA Qkb QzZ QfF QUk QgM QbX Qr7 Qhl Qa9 Qef.
Import QcZW Qbsv.
Import Qbsg Qbh0 Q9a QbS4 QPW Qa2 Q9o QAJ Qbsu Qbsh Qbh1 QbF Qup QaT Qk2 Qdx QpI QSu Qas Qb5y Q9X Q9y Qb5z Qb60 QaM QtL QDq.
Import ProtectedGlobal.
Import RunInvCont.
Import SiteEm QiZ PlacedSites Qs9 HandlerFam3 Qvw CoreSites2 SiteTracker Qjy QvR QkO QpM Qa7 Qe0 QsI QxC QaQ Qqf Qbe Qq3 CoreSites3.
Import QT QN QQ Qgk QaH QJ Qa3 Qay QaP Qab QU.
Import Qap FrameIterationWork.
Import QeG Qcs Qjc QcG Qby Q2V QRp QcK.
Import QRp.
Import QUo Qlc.
Import RunInvCont.
Import Qdc QLM QhA QgV QiB QJZ QLT QLE QtK QEM Qx4 QEg QIQ.
Import QBf LowCells QKU.
Import QLq QMj QfS QLA QFD QdO QEC QMa QaM QhI QbY Qa9 QMb Qr5 QLL QL8 QMN QNy QN3 QN4 QNH QOg QOq Qg2 QMA QgM Qwt QCF QAR QCl QCy QDk QOb QOo QOF QNV QOp QOL QxR QeQ QiF Qnj Qha Qkb QiP.
Import QBR QFE QKJ QLB.
Import QEr RmdEffect ShaEffect.
Import QPe QJ7 QOR QDq QJf Qke.
Import Qkm.
Import Qwr QD2 QME QC5.
Import QwW Qmz FirstDirectRows QnC Qas Qhl.
Import Qks Qat QEH.
Import QiN QTA QaT QjJ QRY QSu QcK Qdx Qby.
Import QbM Qum QF4.
Import SiteEm QiZ PlacedSites HandlerFam3 Qvw CoreSites2 Qjy QvR QkO QpM Qa7 Qe0 QsI QxC Qqf Qbe Qq3 CoreSites3 Qs9 Qk2 Qf9.
Import QJ0 LinDom LinRel.
Import QFt.
Import QP2 SiteTracker QbRO ProtectedGlobal.
Import QaQ QRk QhD.
Import Qef.
Import Q7l QbRy QU.
Import QPP QQh Qow Quj QbX QCu.
Import QtL Qkz QVW QF7 Qadj Qab QeG Qay QaX QT Qqb QaMp QAJ QQ QCJ Qcs QzL QbLt Qbu Qup Qap Qvj.
Import Qgp FrameIterationWork Qa3 Qbp QaP QaH QJ Qa2.
Import QAv QN QkV.
Import Qil QiK QnN QmD Qn2 QbF QmV QjF Qna Qng QT.
Import QU Qas QN QaH QJ.
Import FrameIterationWork.
Import Qa3 Qkh Qab QfW Qfp Ql5 Qa2 QoP Qbp Qay QaP Qjv QQ QgZ.
Import BBPc BBJump BBSwap BBCopy Qee Qj5.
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
Import Qgr QmN QS7.
Import FrameIterationWork Qa3 QaP QhK Qn6 QqK.
Import QpX Qoz QgQ Qay Qbu Qa2 Qrs QcJ Q1a Qlj QnZ QcSW Q0O Qne Qh4 QcU5 QpB Qcs.
Import BBCopy.
Import QoF Qn8 QgZ Qbp Qq6 QhO Qrn Qrk Qrt Qqc Qp7 Qp5 Qp6 Qyp QfI QcG.
Import Qc3z QJc QqO QuY QcII QXX QcIL QcIP Q6K Q1J Qc3y QkV Qh5 Q5d QUh.
Import Qcpy QciK Qcqh.
Import Qcpk Qcpl.
Import QeN QYj QBZ QKV QV6 Qef QYk QXB QUI QaM Qdc ProtectedGlobal QaX QhI QfS Qbe QlT QCf QlO QiF Qnj Qha QgV Qkb QiP Qks.
Import QXL QX6.
Import QYm.
Import QM4 QYB QYO QdO Qab QaQ QT QU QQ QJ QN QED Qat QiN Qas QaT QDm Qt5 QNq QYJ QUL QPq QEc QWm Q0D Q0M Qyj Qa9 Qqh QQb Qchn QaH.
Import Q7r Q5P Qhv QSB QbY QfA QKn Qcpr QXq QPz QcqK Qsj Q9C.
Import QQb QcqP QJ QN QT QU QQ QbY Qh5.
Import QY9 QcqI QaX.
Import QaZc QaYF.
Import QQb.
Import Qa9.
Import QcK QaQ QU QED Qdc Qlc QdO Qqh QJ Qab QQ QN QT QaT QcvS QcvU Qctd QC6 Q5P Q1J Qat QdE8 Qc3r Qr5 QKn QcqK QPz QcqJ QcJ QdEE QcvM QcvY QcvZ QdDs QdDt QdDu QdE4.
Import Qh5 QeN ProtectedGlobal.
Import SiteTracker Q9C QXq.
Import QTO QTi Qyj Qsj Qhv QdE9 QdDo QaM QdE7 QdEB QdEC QdEG QdEA QdEe QdF0 QdFw.
Import QdBz Qat.
Import QaP QeQ QU QT QN QQ Qds Qfl Qay QJ QbM QaT Qat QcJI QcJM QdF0 QcJw QNJ.
Import QdDo QcJg QcJq QdIf QdKM QrN QdKQ QdKS.
Import Qsx QoT Qhj Qem QeQ Qg2.
Import QAf QbM QaP.
Import IRPreSettled.
Import Qm0 Qbe Qf0.
Import QN QgM QZ7 QWO Qks.
Import Qay QiF Qa7 Qap QgI QdH Qr7 Q6R Q8B QYL Qhl QaBh Qnj Qha QgV Qkb QiP.
Import QqU SiteTracker Qjy.
Import QJ Qef Qvg Qab QaM QT QU.
Import QaQ ProtectedGlobal.
Import QaT.
Import Q0l QSw Qa9 Qat QQ QVI Qatn QdVY Qcz Qcg QzV Q83 QdVU QdVV Qdgc Qdgb QdVb.
Import extra.
Open Scope N_scope.
Local Opaque Yi evaluate source_work.
  Definition add_hit:prog 64:=panLang.Assign Local(strlit "l")(RField 1(Var Local(strlit "m"))).
Definition add_miss:prog 64:=Seq(panLang.Call(Some(Some(Local,strlit "l"),None))(strlit "lst_new")[Const(n2w 40);Const(n2w 2)]) (panLang.Call(Some(None,None))(strlit "htab_set")[Var Local(strlit "t");Var Local(strlit "slot");Var Local(strlit "l")]).
Definition add_test:prog 64:=If(Cmp Equal(RField 0(Var Local(strlit "m")))(Const(n2w 0)))add_miss add_hit.
Definition add_store:prog 64:=Seq(panLang.Store(Op asm.Add[Var Local(strlit "e");Const(n2w 8)])(Var Local(strlit "new_value")))(panLang.Return(Const(n2w 0))).
Definition add_list:prog 64:=DecCall(strlit "e")One(strlit "lst_upsert_idx")[Var Local(strlit "l");Const(n2w 40);Var Local(strlit "idx")]add_store.
Definition add_slot:prog 64:=DecCall(strlit "m")(Comb[One;One])(strlit "htab_get")[Var Local(strlit "t");Var Local(strlit "slot")](Dec(strlit "l")One(Const(n2w 0))(Seq add_test add_list)).
Example add_body_exact:Yh guestFn_add_storage_write=DecCall(strlit "ad")One(strlit "bal_ensure_account")[Var Local(strlit "addr")] (Dec(strlit "t")One(panLang.Load One(Op asm.Add[Var Local(strlit "ad");Const(n2w 0)]))add_slot).
Proof. vm_compute;reflexivity. Qed.
Section Add.
Context {F:Type}(X:word 64->N->Prop)(s0:state 64 F).
Implicit Type s:state 64 F.
Lemma ensure_takes:@takes F YDp(40+0).
Proof.
change 40 with(w2n(n2w 40:word 64))at 1.
let q:=eval vm_compute in YDp in lazymatch q with DecCall ?k ?h _[panLang.Const _]?b=>exact(Yl6W k h(n2w 40)b ltac:(vm_compute;reflexivity))end.
Qed.
Lemma miss_takes:@takes F add_miss(24+0).
Proof.
unfold add_miss;apply Yl4F;[reflexivity|apply(Yl4K 12);vm_compute;reflexivity|apply Yl4C;vm_compute;reflexivity].
Qed.
Definition ensure_fee:N:=get20+200.
Lemma ensure_calm s acc addr:mapped s ->FLOOKUP(globals s)(strlit "bal_accounts")=Some(ValWord acc) ->Ya s(strlit "addr")addr ->ripe s acc 20 ->calm s(Yh guestFn_bal_ensure_account)ensure_fee.
Proof.
intros M Acc A Ra.
change(calm s(DecCall(strlit "m")(Comb[One;One])(strlit "htab_get")[Var Global(strlit "bal_accounts");Var Local(strlit "addr")] (Seq(If(Cmp NotEqual(RField 0(Var Local(strlit "m")))(Const(n2w 0)))(panLang.Return(RField 1(Var Local(strlit "m"))))panLang.Skip)YDp))ensure_fee).
unfold ensure_fee;by_bind get20 100;[fee| |].
- refine(get_calm s _ acc(ValWord addr)20 get20 M _ Ra(fun x=>quick20 x acc)).
cbn[extra.OPT_MMAP eval];rewrite Acc,A;reflexivity.
- intros b2 ls2 rt2 v2 z _ _ _ _.
by_seq 50 0;[lia|by_quote|intros;exact(Yl5z _ _ _ _ ensure_takes eq_refl)].
Qed.
Definition add_fee:N:=ensure_fee+(get32+(500+upsert_fee)).
Theorem add_quick s rows heap R out acc addr key idx:Yd6 X s0 s heap rows R out ->mapped s ->has_heap s ->FLOOKUP(globals s)(strlit "bal_accounts")=Some(ValWord acc) ->ripe s acc 20 ->YmE s acc(fun rec=>exists r,rows rec r) ->Ya s(strlit "addr")addr ->Ya s(strlit "slot")key ->FLOOKUP(locals s)(strlit "idx")=Some(ValWord idx) ->calm s(Yh guestFn_add_storage_write)add_fee.
Proof.
intros Inv M Hh Acc Ra Outer A K I;rewrite add_body_exact;unfold add_fee.
by_bind ensure_fee(400+(get32+upsert_fee));[fee| |].
{ intros body ls rt En.
destruct(Y5h s _ _ body ls rt[ValWord addr][(strlit "addr",One)](Yh guestFn_bal_ensure_account)One M En)as(-> & ->).
{ cbn[extra.OPT_MMAP eval];rewrite A;reflexivity. }
{ vm_compute;reflexivity. }
split;[apply stays_floor;vm_compute;reflexivity|].
lazymatch goal with|-calm ?w _ _=>exact(ensure_calm w acc addr M Acc eq_refl(YIN s w acc 20 eq_refl eq_refl Ra))end. }
intros body ls rt v z En B Mz Rm.
destruct(Y5h s _ _ body ls rt[ValWord addr][(strlit "addr",One)](Yh guestFn_bal_ensure_account)One M En)as(-> & ->).
{ cbn[extra.OPT_MMAP eval];rewrite A;reflexivity. }
{ vm_compute;reflexivity. }
clear En;lazymatch goal with|-calm ?w _ _=>set(s1:=w)end.
assert(Ms:FLOOKUP(locals s1)(strlit "ad")=Some v)by(unfold s1;apply YnZ).
assert(Os1:forall k,k<>strlit "ad" ->FLOOKUP(locals s1)k=FLOOKUP(locals s)k)by(intros k Nk;unfold s1;rewrite Yke by exact Nk;reflexivity).
assert(Fz:Yj s1=Yj z)by reflexivity.
assert(M1:mapped s1)by exact Mz.
clearbody s1.
by_dec(300+(get32+upsert_fee));[fee|].
intros vt Vt _;cbn[eval extra.OPT_MMAP]in Vt;rewrite Ms in Vt;destruct v as[[rec]|vs'|nm fs];cbn in Vt;try discriminate Vt.
rewrite !(proj1 WORD_ADD_0)in Vt.
lazymatch type of B with evaluate(_,?y)=_=>set(en:=y)in B end.
assert(Hit:(exists r,rows rec r) /\Yj z=Yj en).
{ destruct(Ye8r en z acc addr rec(fun rec=>exists r,rows rec r)M Acc eq_refl Outer B)as[Hit|(entry&fin&_&Run&Fe&_&Ft)];[exact Hit|exfalso].
assert(Me:mapped entry)by(change(mapped(Yj entry));rewrite Fe;exact M).
assert(He:has_heap entry)by(change(has_heap(Yj entry));rewrite Fe;exact Hh).
destruct(ensure_takes entry fin _ Me He Run eq_refl)as(Less&_).
assert(R1:room fin=room z)by(change(room(Yj fin)=room(Yj z));rewrite Ft;reflexivity).
assert(R2:room entry=room s)by(change(room(Yj entry)=room(Yj en));rewrite Fe;reflexivity).
lia. }
destruct Hit as((r&Hr) &Fr);clear B Rm.
assert(F1:Yj s1=Yj s)by(rewrite Fz,Fr;reflexivity);clear Fz Fr Mz;clearbody en;clear en z.
assert(H1:has_heap s1)by(change(has_heap(Yj s1));rewrite F1;exact Hh).
assert(I1:Yd6 X s0 s1 heap rows R out)by(apply(Yl0 X s0 s);[exact F1|exact Inv]).
pose proof I1 as(((Rows&_) &_) & (_&_&_&Formed&_)).
destruct(Rows rec r Hr)as(Gr&Mr& (B32&Row&_&Owned) &_).
destruct(classical_dec _)in Vt;[|discriminate Vt].
rewrite Gr in Vt;injection Vt as<-.
change(Val(Word(Yo r)))with(ValWord(Yo r)).
set(s2:=set_var(strlit "t")(ValWord(Yo r))s1).
assert(M2:mapped s2)by exact M1.
assert(H2:has_heap s2)by exact H1.
assert(R2:ripe s2(Yo r)32)by exact(YIN s1 s2 _ _ eq_refl eq_refl(Yl6A s1 heap r 32 M1 Row B32)).
assert(O2:YmE s2(Yo r)(fun l=>R l 24))by(change(YmE s1(Yo r)(fun l=>R l 24));refine(YXk s1 heap r(n2w 32*n2w 8)%w _ _ Row Owned);rewrite B32;reflexivity).
assert(L2:YeHm s2 out R)by exact Formed.
assert(T2:Ya s2(strlit "t")(Yo r))by(unfold Ya,s2;apply YnZ).
assert(K2:Ya s2(strlit "slot")key)by(unfold Ya,s2;rewrite Yke,Os1 by discriminate;exact K).
assert(I2':FLOOKUP(locals s2)(strlit "idx")=Some(ValWord idx))by(unfold s2;rewrite Yke,Os1 by discriminate;exact I).
clearbody s2;unfold add_slot.
assert(Args2:extra.OPT_MMAP(eval s2)[Var Local(strlit "t");Var Local(strlit "slot")]=Some[ValWord(Yo r);ValWord key])by(cbn[extra.OPT_MMAP eval];rewrite T2,K2;reflexivity).
by_bind get32(250+upsert_fee);[fee|exact(get_calm s2 _ _ _ 32 get32 M2 Args2 R2(fun x=>quick32 x _))|].
intros body2 ls2 rt2 v2 z2 En2 Bd2 Mz2 _.
destruct(get_result s2 _ _ key _ body2 ls2 rt2 v2 z2 M2 Args2 En2 Bd2 O2)as(Fr2&Val2);clear En2 Bd2.
lazymatch goal with|-calm ?w _ _=>set(s3:=w)end.
assert(F3:Yj s3=Yj s2)by exact Fr2.
assert(M3:mapped s3)by exact Mz2.
assert(Ss:FLOOKUP(locals s3)(strlit "m")=Some v2)by(unfold s3;apply YnZ).
assert(Os3:forall k,k<>strlit "m" ->FLOOKUP(locals s3)k=FLOOKUP(locals s2)k)by(intros k Nk;unfold s3;rewrite Yke by exact Nk;reflexivity).
clearbody s3;by_dec(230+upsert_fee);[fee|].
intros v0 V0 _;cbn[eval]in V0;injection V0 as<-.
lazymatch goal with|-calm ?w _ _=>set(s4:=w)end.
assert(F4:Yj s4=Yj s2)by exact F3.
assert(M4:mapped s4)by exact M3.
assert(H4:has_heap s4)by(change(has_heap(Yj s4));rewrite F4;exact H2).
assert(S4:FLOOKUP(locals s4)(strlit "m")=Some v2)by(unfold s4;rewrite Yke by discriminate;exact Ss).
assert(W4:FLOOKUP(locals s4)(strlit "l")=Some(ValWord(n2w 0)))by(unfold s4;apply YnZ).
clearbody s4;clear s3 F3 M3 Ss Os3.
by_seq 30(190+upsert_fee);[lia| |].
{ unfold add_test;by_if 0 10;[fee|intros _ _ _;exact(Yl5z _ _ _ _ miss_takes eq_refl)|intros _;unfold add_hit;by_quote]. }
intros u Eu Mu Ru.
assert(Got:exists lw,R lw 24/\Yj u=Yj s4/\Ya u(strlit "l")lw).
{ unfold add_test in Eu;rewrite evaluate_eqn in Eu;cbn[evaluate_body]in Eu.
destruct Val2 as[->|(w& -> &Own2)].
- exfalso;cbn[eval]in Eu;rewrite S4 in Eu;cbn in Eu.
lazymatch type of Eu with evaluate _=_=>idtac|_=>vm_compute(bool_decide _)in Eu end.
destruct(miss_takes s4 u None M4 H4 Eu eq_refl)as(Less&_);lia.
- cbn[eval]in Eu;rewrite S4 in Eu;cbn in Eu.
unfold add_hit in Eu;rewrite evaluate_eqn in Eu;cbn[evaluate_body eval]in Eu;rewrite S4 in Eu;cbn in Eu.
destruct(_:bool)eqn:Vd in Eu;[|discriminate Eu];injection Eu as<-.
unfold is_valid_value in Vd;cbn in Vd;rewrite W4 in Vd;apply bool_decide_spec in Vd.
destruct w as[[lw]|vs''|nm fs];try discriminate Vd.
exists lw;split;[exact(Own2 lw eq_refl)|split;[reflexivity|unfold Ya;apply YnZ]]. }
destruct Got as(lw&Rl&Fu&Lu);clear Eu Ru.
unfold add_list;by_bind upsert_fee 100;[fee| |intros;unfold add_store;by_quote].
intros b5 l5 r5 E5;pose proof(Yte u "lst_upsert_idx" _ b5 l5 r5 _ Mu E5 ltac:(vm_compute;reflexivity))as ->.
split;[apply stays_floor;vm_compute;reflexivity|].
destruct(L2 lw Rl)as(data&used&slots&Form).
pose proof E5 as(vs&A5&Lk&_);cbn[extra.OPT_MMAP eval]in A5;unfold Ya in Lu;rewrite Lu in A5.
destruct(FLOOKUP(locals u)(strlit "idx"))as[iv|];[|discriminate A5];injection A5 as<-.
assert(Dp:option_map(fun d=>fst d)(FLOOKUP Yi(strlit "lst_upsert_idx"))=Some[(strlit "l",One);(strlit "esz",One);(strlit "idx",One)])by(vm_compute;reflexivity).
unfold lookup_code in Lk;rewrite(proj1 Mu)in Lk;destruct(FLOOKUP Yi(strlit "lst_upsert_idx"))as[[ps[b0 r0]]|];[|discriminate Dp];cbn in Dp;injection Dp as ->.
destruct(_&&_)%bool in Lk;[|discriminate Lk];injection Lk as _<- _.
lazymatch goal with|-calm ?w _ _=>refine(upsert_calm w lw used Mu eq_refl eq_refl _)end.
refine(YXm s2 _ lw used _(formed_listed s2 out lw data used slots Form)).
exact(f_equal(@memory 64 F)(eq_trans Fu F4)).
Qed.
End Add.
Eval vm_compute in add_fee.
End Qdgd.
Module Qdge.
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
Import QN QT Qbe Qf0 Qae QaQ Qau QZ7.
Import alignment.
Import Qat Qa9 QG.
Import QN QT QQ Qae Qab QgM Qjy QJ QaQ Qau QZ7.
Import SourceSemantics.
Import extra.
Import Qjy.
Import Qay QiF Qa7 Qap QgI QdH Qr7 Q6R Q8B QYL Qhl QaBh QaT Qef Qnj Qha QgV Qkb QiP.
Import QdVY QtM SiteTracker.
Import QQ Qab QJ QN QT Qayi QeN Qac.
Import list.
Import alist.
Import panSem.
Import QeN QbX QG QJ QaX QQ Qay QT QN QdH QaP Qae Qab QeQ QbM Qr7 Qap Qbe QgI Qa7.
Import words alignment.
Import QG QQ QJ QN QT Qby QaH QaX Qae Qac QaT QhI QbY Qab Qat QfS Qa9 Qau QbX QfF Qgk Qap.
Import Qee.
Import option.
Import Qay QbM QaQ Qas Qt5.
Import SiteTracker.
Import QcK.
Import QiB Qa2 Qa7 Qbe Qha.
Import Qf0 QgI QgM QzZ Qww.
Import QUk QgV.
Import ffi.
Import Qwt Qlc.
Import Qg2 QtU Qpy.
Import QiF Qef Qnj.
Import Qkb QiP.
Import QNI QKL Qas Qau Qat Qby QN QT QJ QG QQ QaX Qae Qac QaT Qab QbX.
Import finite_map alist.
Import QN QT QJ.
Import panProps.
Import QG QbX QaX.
Import QNI Qb1F QQ QaH Qgk Qac QJ Qab QfF QN Qae Qby.
Import Base.
Import Qas QaM Qgk QfF Qat Qay Qby QiB QcYc QcYd QT QQ QaH Qac QJ Qab QN QG Qae.
Import HostMemory.
Import pan_commonProps.
Import QZg Qcoi QNI QdO QlO.
Import Qceo Qcep Qne QiV Qq1 QoF QqG Qoz Q6T QtP QM1 Qcfd Qcfc Qcfb QcfT Qti QcY3 Qcfg Qcff Qcfa QrO QcfY QrK QcfX QrJ QcfW QrB QcTd QBs QBj QpH QmH Qas Qn8 Q1a Qlj QgQ Qh4 QcJ Qi4 QcG QfF Q0O QnZ Qcd4 Qcd1 Qcd2 Qcd3 Qcd6 Qcfl Qlp.
Import QcWv Q60 QfI QcXB Qau Qcft Qcfs Qcg1 Qcg9 QcgG QJK QcYI Qol Qoo QcYv Q7R QlT Qoi QnK QhK QhO QcZT QqH QmO QYX Q7Y.
Import Qx4 Qwz QiB.
Import QmD.
Import QbES QbBM QbBJ QbBL.
Import Qil SiteTracker.
Import Qdx Q8R QbR5 QQi.
Import Qf9 QZE Q8x QbBr QbBs QbBu QbBz QBR Qk2 QaQ Qq3 SiteEm.
Import QVF QmV QbR0 QbR1 QbR2 QbR3 QbR4 Qna Qng Qn2 QnN QjF QiK.
Import QbF.
Import QEx QwK QPT.
Import Qkz.
Import Q4J.
Import Qj5 Qgr Qot.
Import Q17 Qgk Q0u QcK QHK QyN Q8y.
Import QeG QdH QoT.
Import QtL QF7 Qcs QPW QAJ.
Import Qpy Qat Qa9.
Import QMs QKr QCO.
Import Qbp.
Import Qac QmN Qsx Qhj QbY Qem QSF Qww QAw QaP Qf0 Qa2.
Import QgM.
Import ProtectedGlobal.
Import QaM Qlc QCF Quj QAR Qa3 QCl QCy QDk QkO QbX QtK QmZ.
Import MessageFields.
Import QIY.
Import QG2 QHj QG QaH QT Qap QN QQ Qay Qum QbM QiZ Qab.
Import FrameIterationWork.
Import QJ Qee QR7.
Import Qae Qby QV0 Qvj Qgp Qbu QBh Qbe Qa7.
Import BBPc.
Import BBJump.
Import BBSwap.
Import QfW QXc.
Import Qar1 Qx4.
Import Qlc QhD QaX QgV.
Import QIY.
Import Q4G.
Import QAw Qww.
Import QP5 QnC.
Import QEx QwK Qgp Qvj Q8G.
Import Qkz QP2 QF4 QUo.
Import QA1 QbOs Qbgz Qbse Qbst.
Import Q2X QE1 QRk QbRq Qsm Qbp QiV QoX QgQ Qee Qbu.
Import BBCopy.
Import Qat Qfp.
Import BBPc Q5Q QUa QXY.
Import Qwa.
Import Qow QOD Qha QhA Qkb QzZ QfF QUk QgM QbX Qr7 Qhl Qa9 Qau Qef.
Import Qbsg Qbh0 Q9a QbjE QbS4 QPW Qa2 Q9o QAJ Qbsu Qbsh QcX0 Qbh1 QcQv QbF Qup Q9b Q7X QhV QaT Qk2 Qdx QpI QSu Qas Qb5y Q9X Q9y Qb5z Qb60 QaM QtL QDq.
Import ProtectedGlobal.
Import RunInvCont.
Import SiteEm QiZ PlacedSites Qs9 HandlerFam3 Qvw CoreSites2 SiteTracker Qjy QvR QkO QpM Qa7 Qe0 QsI QxC QaQ Qqf Qbe Qq3 CoreSites3.
Import QG QT QN QQ Qgk QaH QJ Qa3 Qay QaP Qab.
Import Qap FrameIterationWork.
Import QeG Qcs Qjc QcG Qby Qae Q2V QRp QcK Qac.
Import QRp.
Import QUo Qlc.
Import RunInvCont.
Import Qdc QLM QhA QgV QiB QJZ QLT QLE QtK QEM Qx4 QEg QIQ.
Import QBf LowCells QKU.
Import QLq QMj QfS QLA QFD QdO QEC QMa QaM QhI QbY Qa9 QMb Qr5 QLL QL8 QMN QNy QN3 QN4 QNH QOg QOq Qg2 QMA QgM Qwt QCF QAR QCl QCy QDk QOb QOo QOF QNV QOp QOL QxR QeQ QiF Qnj Qha Qkb QiP.
Import QBR QFE QKJ QLB.
Import QEr RmdEffect ShaEffect.
Import QPe QJ7 QOR QDq QJf Qke.
Import Qkm.
Import Qwr QD2 QME QC5.
Import QwW Qmz FirstDirectRows QnC Qas Qhl.
Import Qat Qau.
Import QiN QTA QaT QjJ QRY QSu QcK Qdx Qby.
Import QbM Qum QF4.
Import SiteEm QiZ PlacedSites HandlerFam3 Qvw CoreSites2 Qjy QvR QkO QpM Qa7 Qe0 QsI QxC Qqf Qbe Qq3 CoreSites3 Qs9 Qk2 Qf9.
Import QJ0 LinDom LinRel.
Import QFt.
Import QP2 SiteTracker QbRO ProtectedGlobal.
Import QaQ QRk QhD.
Import Qef.
Import Q7l Qae QbRy Qac.
Import QPP QQh Qow Quj QbX QCu.
Import QtL Qkz QVW QF7 Qadj Qab QeG Qay QaX QT Qqb QaMp QAJ QQ QCJ Qcs QzL QbLt QcZX Qbu Qup Qap Qvj.
Import Qgp FrameIterationWork Qa3 Qbp QaP QaH QJ Qa2.
Import QoJ Q2X QAv QN Qgs QG.
Import Qil QiK QnN QmD Qn2 QbF QmV QjF Qna Qng Qpd Qgs QT.
Import Qas QG QN QaH QJ.
Import FrameIterationWork.
Import Qa3 Qkh Qab Qac QfW Qfp Ql5 Qae Qa2 Qbp Qay QaP Qjv QQ QgZ.
Import BBPc BBJump BBSwap BBCopy Qee Qj5.
Import Ast GasLimit.
Import Submission.
Import Relations.
Import Challenge SourceSemantics NatE SubmissionModel Observations.
Import ZArith.
Import Classical.
Import SourceAllocation.
Import Ast HostMemory.
Import Challenge NatE Observations SourceSemantics SubmissionModel.
Import Classical_Prop FunctionalExtensionality PropExtensionality.
Import list rich_list.
Import FunctionalExtensionality PropExtensionality.
Import List.
Import Qgr Qsm Qgs QoX QmN QS7.
Import QtW.
Import QcoA QcoB QrQ QcoD QcoE.
Import FrameIterationWork Qa3 QaP Qqt QhK Qn6 QqK Qi4.
Import QpX Qo7 Qoz Qpn QgQ Qay Qbu Qa2 QAZ Qrs QcJ Q1a Qlj QnZ QcSW Q0O Qne Qh4 QcU5 QpB Qcs QrG Qoo Qlp Qol.
Import BBCopy.
Import QoF QqC Qn8 QgZ Qbp QnK Qoi QoJ Qq6 QiV QhO Qrn Qrk Qrt Qqc Qp7 Qp5 Qp6 QfI QcG Q7Y.
Import QcII Qh5.
Import Qcpy Qq5.
Import Qcpk.
Import QeN Qef QaM Qdc ProtectedGlobal QaX QhI QfS Qbe QlT QCf QlO QiF Qnj Qha QgV Qkb QiP.
Import QXL QX6.
Import QYm.
Import QYB QYO Qac QdO Qab QaQ QT QQ QJ QN QED Qat Qau QiN Qas QG Qae QaT Qt5 QNq QWZ QYJ QUL QPq QEc QWm Q0D Q0M Qyj Qa9 Qqh QQb Qchn QmO QpH QJK QmH QaH.
Import Qq2 Q7r QSB QbY QXq QPz QcqK Qsj.
Import QQb QcqP QG QJ QN QT QQ Qac QbY Qae Qh5.
Import QY9 QcqI QaX.
Import QaZc QaYF.
Import QQb.
Import Qa9.
Import QcK QaQ QED QbQS Qdc Qlc Qot QaoD QdO Qqh QJ Qab QQ QG QN QT Qac QaT QcvS QcvU Qctd Qat Qae QdE8 Qr5 QcqK QPz QcqJ QcJ QdEE QcvM QdDs QdDt QdDu.
Import Qh5 QeN Qau ProtectedGlobal.
Import SiteTracker Qq2 QXq.
Import Qyj Qsj QdDo QdEF QaM QdE7 QdEB QdEC QdEG QdEH QdEe QdF0 QdFw.
Import QdG0 QdBz Qot Qat.
Import QaP QeQ QT QN QQ Qds Qfl Qyl Qay QJ QbM QaT Qat QcJI QcJM QdF0 QcJw Qae.
Import QdDo QdG0 QcJg QcJq QdIf QdKM QrN QdKQ QdKS Qf0.
Import Qsx QoT Qhj Qem QeQ Qg2.
Import QAf Qay QbM QaP.
Import IRPreSettled.
Import Qm0.
Import SiteTracker Qjy.
Import QaM.
Import ProtectedGlobal.
Import Q0l Qa9 Qat QN QT Qa7 QmZ Qbe Qr7 Qab Qha QaT.
Import Qau Qac QaQ QQ Qae QJ Qef QdVY Qcg Qayi QdgU QdVb Qdgb Qdgd Q83 QdVU.
Open Scope N_scope.
Local Opaque Yi guestAst evaluate source_work.
  Section Entry.
Context {F:Type}.
Implicit Types y z start:state 64 F.
Lemma index_at_entry y:mapped y ->YSf y ->calm y(Yh guestFn_idx_start_storage)Yl6Y.
Proof.
intros M(bs&pl&rows&n&bo&arr&tx&log&buf&cell&dir&floor&packet&bytes&msg&fence&first&owns&X&Ts&Pr&K&Fit).
destruct Ts as(RS&_).
pose proof RS as((h1&old&fresh&warm&H1&_&_&_&_&_&_&_&_&_&Old&Fresh&_& (Rdy&_) &_) &hp&parts0&records0&zones0&old0&fresh0&index0&H&_&_&_&_&_&_&_&_&_&_&_&_&_&_&_&_& (_& (_&ix&Name&Size& (Ready&_))) &_).
assert(h1=hp)as ->by(unfold Yn in H,H1;rewrite H in H1;injection H1 as ->;reflexivity).
refine(Yl6Z y hp ix buf M K Fit Name Ready Size _).
destruct(Pr hp old fresh ix H Old Fresh(fun r I=>proj1(Rdy r(List.in_or_app _ _ _(or_introl I))))Name Ready)as(_&_&Ap).
intros b k Seg;pose proof(Ap buf 64 b k(conj eq_refl eq_refl)Seg)as Q;unfold YU in*;tauto.
Qed.
Lemma remove_at_entry start z y:mapped start ->reached QG.entry_call start Ybf z ->reached Ybf z(Yh guestFn_remove_storage_write)y ->YSf y ->calm y(Yh guestFn_remove_storage_write)remove_body_fee.
Proof.
intros M0 Rz Ry(bs&pl&rows&n&bo&arr&tx&log&buf&cell&dir&floor&packet&bytes&msg&fence&first&owns&X&Ts&Pr&K&Fit).
destruct(YeNW start z y(proj1 M0)Rz Ry)as(_&addr&slot&idx&_&_&_&A&S&I&_).
pose proof(path_mapped _ _ _ _(path_mapped _ _ _ _ M0 Rz)Ry)as M.
destruct Ts as(RS&_).
pose proof RS as(_&hp&parts0&records0&zones0&old0&fresh0&index0&H&_&_&_&_&_&_&_&_&_&_&_&_&_&_&_&_& (_& ((origin&src&R&Before&AI&_) &_)) &_).
destruct AI as(Acc&_&AS).
exact(remove_quick X origin y src hp R packet dir addr slot idx Before M Acc(Yl6H y hp dir _ _ M AS)(YeM2 y hp dir src R X AS)A S I).
Qed.
Lemma add_at_entry start z y:mapped start ->reached QG.entry_call start Ybf z ->reached Ybf z(Yh guestFn_add_storage_write)y ->YSf y ->calm y(Yh guestFn_add_storage_write)add_fee.
Proof.
intros M0 Rz Ry(bs&pl&rows&n&bo&arr&tx&log&buf&cell&dir&floor&packet&bytes&msg&fence&first&owns&X&Ts&Pr&K&Fit).
destruct(YeNQ start z y(proj1 M0)Rz Ry)as(_&addr&slot&idx&nv&_&_&_&A&S&I&_).
intros M Hh;revert M Hh.
pose proof(path_mapped _ _ _ _(path_mapped _ _ _ _ M0 Rz)Ry)as M.
destruct Ts as(RS&_).
pose proof RS as(_&hp&parts0&records0&zones0&old0&fresh0&index0&H&_&_&_&_&_&_&_&_&_&_&_&_&_&_&_&_& (_& ((origin&src&R&Before&AI&_) &_)) &_).
destruct AI as(Acc&_&AS).
intros M' Hh;exact(add_quick X origin y src hp R packet dir addr slot idx Before M Hh Acc(Yl6H y hp dir _ _ M AS)(YeM2 y hp dir src R X AS)A S I M' Hh).
Qed.
End Entry.
End Qdge.
Module Qdgf.
Import Base Classical.
Import words alignment.
Import lemmas.
Import finite_map.
Import asm.
Import panLang.
Import panSem panProps.
Import SourceSemantics.
Import Qay.
Import string.
Import mlstring.
Import Ast.
Import Qay QT.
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
Import Qay Qbx FrameIterationWork QJ QbM.
Import QaM Qds QeC Qhc Qfo QmY Q7h Qkw QmX QjS Qcl Qcn Qfl.
Import list.
Import finite_map.
Import SourceSemantics.
Import Qcg Qvu.
Open Scope N_scope.
Import QbM QdKt Qgc QDY QAf.
Import QpK.
Open Scope N_scope.
Import QhT QdWr Qwc QvJ.
Import IRPreSettled QdKr QeC Qfo Q7h.
Local Opaque evaluate Yi guestAst source_work.
  Definition YlQS:N:=10000000000000000.
Definition stride_quote(p:prog 64):option N:=if floor_ok p then option_map rc(YHv trial_text changed 300 p[])else None.
Definition rate_part(p:prog 64):option N:=paid_quote witness_rate(Yrk Yma)(YaI Yma)(full_rate witness_rate)no_mark 60 p.
Definition row_quote(p:prog 64):option N:=smaller(rate_part p)(stride_quote p).
Definition row_open:list mlstring:=[strlit "idx_start_storage";strlit "add_storage_write";strlit "remove_storage_write";strlit "bal_ensure_account"].
Definition row_rows(f:mlstring):option N:=match full_rate witness_rate f with Some n=>Some n|None=>YaI Yma f end.
Definition YlQT:N:=Eval vm_compute in match squote YlQS row_quote row_open row_rows 60 Yg6 with Some n=>n|None=>0 end.
Print YlQT.
Local Opaque YoX sharp_rows Yea paid_quote YaI Yma full_rate YHv changed squote Yg6.
Lemma YlQU:match squote YlQS row_quote row_open row_rows 60 Yg6 with Some n=>n=?YlQT|None=>false end=true.
Proof. vm_cast_no_check(eq_refl true). Qed.
Section Row.
Context {F:Type}(root:prog 64)(start:state 64 F).
Hypothesis Dec:YaW root start YYI.
Hypothesis Env:Qff.YcM witness_rate root start(Qff.Ybh ws_layers).
Lemma stride_quote_ok p n:stride_quote p=Some n ->Ybt witness_rate root start p n.
Proof.
unfold stride_quote;destruct(floor_ok p)eqn:Fl;[|discriminate];destruct(YHv _ _ _ _ _)as[o|]eqn:B;[|discriminate];cbn[option_map];intros[= <-].
apply(Yri _ _ _ _ _ Fl),Ydr;intros s r t k M E Nt W;destruct(Ykg8 F)as(Nm&All).
exact(proj1(cost_sound(known(fst changed)(snd changed))_ 300 p s[]o(known_ok F(fst changed)(snd changed)Nm All)(Ykg0 F trial_text 300(fst changed)(snd changed)(trial_text_ok F)Nm All)M(knows_none F s)B r t k E Nt W)).
Qed.
Lemma row_quote_ok p n:row_quote p=Some n ->Ybt witness_rate root start p n.
Proof.
assert(A:forall m,rate_part p=Some m ->Ybt witness_rate root start p m)by(intros m Q;exact(quoted root start witness_rate Dec _ p m(full_valid root start witness_rate(N.le_refl _)Env Dec)Q)).
pose proof(stride_quote_ok p)as B;unfold row_quote;destruct(rate_part p)as[x|],(stride_quote p)as[y|];cbn[smaller];intros[= <-];[|exact(A _ eq_refl)|exact(B _ eq_refl)].
destruct(N.min_spec x y)as[[_ ->]|[_ ->]];[exact(A _ eq_refl)|exact(B _ eq_refl)].
Qed.
Lemma row_rows_ok f ps body rt n:FLOOKUP Yi f=Some(ps,(body,rt)) ->floor_ok body=true ->row_rows f=Some n ->Ybt witness_rate root start body n.
Proof.
intros D Fl Q;unfold row_rows in Q;destruct(full_rate witness_rate f)as[m|]eqn:R;[injection Q as<-;exact(full_valid root start witness_rate(N.le_refl _)Env Dec f ps body rt m D R)|].
exact(Yri _ _ _ _ _ Fl(entry_env root start Dec f ps body rt n D Q)).
Qed.
Theorem row_settled:settled root start witness_rate YlQS Yg6 YlQT.
Proof.
pose proof YlQU as X;destruct(squote _ _ _ _ _ _)as[n|]eqn:Q;[|discriminate X];apply N.eqb_eq in X;subst n.
exact(Yl5x root start witness_rate YlQS row_quote row_open row_quote_ok row_rows row_rows_ok 60 Yg6 _ Q).
Qed.
End Row.
  Theorem YlQV:covered_starts(fun _ _ s0 k=>settled QG.entry_call(set_clock k s0)witness_rate YlQS Yg6 YlQT).
Proof.
refine(Ya8 _ _ _(Yab _ _ YkOD ws_environment));intros input ctxt s0 k(D&Env).
refine(row_settled QG.entry_call(set_clock k s0)_ Env).
intros ps p sh E;change(fst YYI)with(strlit "decode_witness_to_mpt")in E.
assert(Y:option_map(fun d=>fst(snd d)) (FLOOKUP Yi(strlit "decode_witness_to_mpt"))=Some QhS.decoder_body)by(vm_compute;reflexivity).
rewrite E in Y;cbn in Y;injection Y as ->;exact D.
Qed.
End Qdgf.
Module Qdgg.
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
Import QU QT Qao QQ QN QcQ QbM Qay.
Open Scope N_scope.
Import extra.
Import SourceSemantics.
Import list.
Import Qsx QoT Qhj Qem Qdo QZ Qgc QJ QeQ Qao Qg2 QaP Qm0 Qcz.
Import Classical.
Import Qsy Qaso QaM QaL QeN QyL QNZ QRC Qcg.
Open Scope N_scope.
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
Import QU QT Qao QQ QN QcQ QbM Qay.
Open Scope N_scope.
Import extra.
Import SourceSemantics.
Import list.
Import Qsx QoT Qhj Qem Qdo QZ Qgc QJ QeQ Qao Qg2 QaP Qm0 Qcz.
Import Classical.
Import Qsy Qaso QaM QaL QeN QyL QNZ QRC Qcg Qac QdPt.
Open Scope N_scope.
Import QdPt Q8E.
Local Opaque evaluate Yi guestAst.
  Definition YlQW R m:N:=YA Ybf+(1+(YA Ye6L+(1+(YA Ye6M+(1+((YA outer_loop+(YA outer_loop+R)*m)+YA Ye6J)))))).
Section Loops.
Context {F:Type}(C terminal:N).
Definition normal_paid root(start:state 64 F)body price:=forall s r t k,reached root start body s ->mapped s ->has_heap s ->evaluate(body,s)=(r,t) ->(r=None \/r=Some panSem.Continue) ->source_work YA body s=Some k ->k+C*room t<=price+C*room s.
Lemma YlQX root(start s:state 64 F)i upper body price bound:nested_stride i body=Some 1 ->nested_stride upper body=Some 0 ->Ybt C root start body terminal ->normal_paid root start body price ->reached root start(While(Y6J i upper)body)s ->mapped s ->has_heap s ->Ya s i(n2w 0) ->Ya s upper bound ->YdR C s(While(Y6J i upper)body)(terminal+YA(While(Y6J i upper)body)+(YA(While(Y6J i upper)body)+price)*w2n bound).
Proof.
intros Adv Pres Pay Back Re M H Zero Up.
set(inv:=fun(st:state 64 F)(n:N)=>exists v,Ya st i v/\Ya st upper bound/\n=YeS bound-YeS v).
eapply YWJ;[|apply N.add_le_mono_l,N.mul_le_mono_l,(Ye63 bound)].
refine(QdLB.paid_early_exit C root start(Y6J i upper)body inv price terminal Pay Back _ _ s Re M H(ex_intro _(n2w 0)(conj Zero(conj Up eq_refl)))).
intros st n v r u Here Map(idx&Idx&Held0& ->)Test NZ Fuel Run OK.
pose proof(Ye62 _ _ _ _ _ _ Idx Held0 Test NZ)as Lt.
pose proof(YhI _ _ _ Adv(dec_clock st)idx Idx)as Next.
pose proof(YhI _ _ _ Pres(dec_clock st)bound Held0)as Held.
rewrite Run in Next,Held;rewrite(proj1 WORD_ADD_0)in Held.
assert(Step:YeS(idx+n2w 1)%w=YeS idx+1).
{ apply(YO9 _ 1(YeS bound));[exact Lt|].
assert(YeS bound<dimword 64)by(apply N.mod_lt;discriminate);lia. }
destruct r as[r|];[destruct r|];try solve[lia|contradiction].
all:exists(YeS bound-YeS(idx+n2w 1)%w);split;[rewrite Step;lia|exists(idx+n2w 1)%w;exact(conj Next(conj Held eq_refl))].
Qed.
Lemma YlQY root(start s:state 64 F)e tab c:Ybt C root start Yg6 terminal ->normal_paid root start Yg6 e ->reached root start YgN s ->mapped s ->has_heap s ->Ya s(strlit "inner")tab ->Yan s tab 24 c ->YdR C s YgN(terminal+Ykv1 e(w2n c)).
Proof.
intros Pay Back Re M H Tab Cell;apply(YWJ C s _(YA YgN+(YA(Dec(strlit "j")One(panLang.Const(n2w 0))YJy)+(terminal+YA YJy+(YA YJy+e)*w2n c)))_);[|unfold Ykv1;lia];rewrite storage_scan_shape in Re|-*.
apply at_dec;[exact M|];intros v V Sv;pose proof(YLq _ _ _ _ _ Tab Cell V)as ->.
pose proof(reached_child _ _ _ _ _ _ Re(dec_run _ _ _ _ _ _ V Sv))as R1.
apply at_dec;[exact M|];intros z Z Sz.
pose proof(reached_child _ _ _ _ _ _ R1(dec_run _ _ _ _ _ _ Z Sz))as R2.
cbn[eval]in Z;injection Z as<-.
refine(YlQX root start _(strlit "j")(strlit "icap")Yg6 e c(f_equal(fun x=>fst(fst x))storage_scan_checks)(f_equal(fun x=>snd(fst x))storage_scan_checks)Pay Back R2 M H _ _).
- unfold Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide _);congruence.
- unfold Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;vm_compute;reflexivity.
Qed.
Lemma YlQZ root(z:state 64 F)e c:Ybt C root z Yg6 terminal ->normal_paid root z Yg6 e -> (forall st,reached root z YgN st ->exists ptr d,Ya st(strlit "inner")ptr/\Yan st ptr 24 d/\w2n d<=c) ->Ybt C root z YEf(terminal+row_cost e c).
Proof.
intros Pay Back Counts.
assert(Scan:Ybt C root z YgN(terminal+Ykv1 e c)).
{ intros st At M H;destruct(Counts st At)as(ptr&d&P&Slot&Le).
refine(YWJ C st _ _ _(YlQY root z st e ptr d Pay Back At M H P Slot)_);apply N.add_le_mono_l,YkvC;exact Le. }
refine(Y1S C root z _ _ _(_:Ybt C root z YEf(YA YEf+(item_price+(1+(YA YeN3+N.max(YA YeN4+(terminal+Ykv1 e c))(YA(@panLang.Skip 64))+YA YeN5)))))_);[|unfold row_cost;lia].
rewrite YeNA;apply YkUt;[intros ps body rt D;exact(item_paid C root z ps body rt D)|].
rewrite YeNB;apply paid_seq;[|apply leaf_paid;vm_compute;reflexivity].
rewrite YeNC;apply paid_if;[|apply leaf_paid;reflexivity].
rewrite YeND;apply paid_dec;exact Scan.
Qed.
Theorem tail_rows(z:state 64 F)R tx out m:mapped z ->has_heap z ->Ybt C Ybf z YEf R ->FLOOKUP(globals z)(strlit "ts")=Some(ValWord tx) ->Yan z tx 32 out ->Yan z out 24 m ->YdR C z Ybf(YlQW R(w2n m)).
Proof.
intros M H Row Ts Slot Cell.
assert(R0:reached Ybf z(Dec(strlit "outer")One Ye6Q YtJ)z)by(rewrite<-storage_tail_shape;apply reached_root).
unfold YlQW;rewrite storage_tail_shape.
apply at_dec;[exact M|];intros v V Sv.
pose proof(reached_child _ _ _ _ _ _ R0(dec_run _ _ _ _ _ _ V Sv))as R1.
assert(Ev:v=ValWord out).
{ unfold Ye6Q in V;cbn[eval extra.OPT_MMAP]in V;rewrite Ts in V.
destruct Slot as(Ds&Gs);cbn in V;destruct(classical_dec _)in V;[|discriminate V];unfold Yl in Gs.
change(n2w 32+n2w 0)%w with(n2w 32:word 64)in V;rewrite Gs in V;injection V as<-;reflexivity. }
subst v;set(y:=set_var(strlit "outer")(ValWord out)z)in*.
assert(Oy:Ya y(strlit "outer")out)by(unfold Ya;cbn[y set_var set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide _);congruence).
assert(My:mapped y)by exact M.
assert(Hy:has_heap y)by exact H.
assert(Cy:Yan y out 24(m))by exact Cell.
rewrite prep_shape in R1|-*.
apply at_seq;[apply Ykv0;[reflexivity|exact My|exact Hy]|];intros u Eu Hu.
pose proof(reached_child _ _ _ _ _ _ R1(seq_right_run _ _ _ _ Eu))as R2.
destruct(assigned y u _ _ _ Eu eq_refl)as(w&Ew& ->).
pose proof(YLq y _ out m w Oy Cy Ew)as ->.
apply at_seq;[apply Ykv0;[reflexivity|exact My|exact Hu]|];intros q Eq Hq.
pose proof(reached_child _ _ _ _ _ _ R2(seq_right_run _ _ _ _ Eq))as R3.
destruct(assigned _ q _ _ _ Eq eq_refl)as(x&Ex& ->).
cbn[eval]in Ex;injection Ex as<-.
unfold Ye6N in R3|-*;change(While outer_guard YEf)with outer_loop in*.
apply at_seq;[|intros p Ep Hp;apply Ykv0;[reflexivity| |exact Hp]].
- refine(count_rounds C Ybf z _(strlit "i")(strlit "cap")YEf _ m(f_equal(fun a=>fst(fst(snd a)))builder_outer_controls)(f_equal(fun a=>snd(fst(snd a)))builder_outer_controls)Row(reached_child _ _ _ _ _ _ R3(seq_left_run _ _ _))My Hq _ _).
+unfold Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide _);congruence.
+unfold Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;vm_compute;reflexivity.
- refine(path_mapped _ _ _ _ _(reached_child _ _ _ _ _ _(reached_root(Seq outer_loop Ye6J)_)(seq_right_run _ _ _ _ Ep)));exact My.
Qed.
Definition YlQa e:N:=terminal*2097152+tail_joint e.
End Loops.
End Qdgg.
Module Qdgh.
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
Import QT Qao QQ QN QbM.
Open Scope N_scope.
Import extra.
Import SourceSemantics.
Import list.
Import Qsx QoT Qhj Qem Qgc QJ QeQ Qao Qg2 QaP Qm0 Qcz.
Import Classical.
Import Qsy Qaso QaM QeN Qcg QdPt QXS.
Open Scope N_scope.
Import QdTj Qcz Q8E.
Import QdWs IRPreSettled Qdgf Qdgg.
Local Opaque evaluate Yi guestAst.
  Definition scan_byte:N:=120000000000000000.
Definition scan_base:N:=Eval vm_compute in YlQW 0 0.
Lemma scan_unit:YA outer_loop+(economical_price+row_cost YlQT 1747626)<=scan_byte*120.
Proof. vm_compute;discriminate. Qed.
Lemma scan_affine n:YlQW(economical_price+row_cost YlQT 1747626)n<=scan_base+scan_byte*(120*n).
Proof.
pose proof(N.mul_le_mono_r _ _ n scan_unit)as H.
change scan_base with(YlQW 0 0).
rewrite N.mul_assoc;unfold YlQW;rewrite N.mul_0_r.
revert H;generalize((YA outer_loop+(economical_price+row_cost YlQT 1747626))*n).
generalize(scan_byte*120*n);intros;lia.
Qed.
Theorem tail_from_delta {F} C(sys z:state 64 F)d:mapped z ->has_heap z ->joint_counts z ->outer_delta sys z ->room sys<=room z+d ->Ybt C Ybf z Yg6 economical_price ->normal_paid C Ybf z Yg6 YlQT ->YdR C z Ybf(scan_base+scan_byte*d).
Proof.
intros M H(tx&out&m&Ts&Slot&Cell&Le&All) (tx' &out' &m' &Ts' &Slot' &Cell' &Bound)D Pay Back.
rewrite Ts in Ts';injection Ts' as<-.
destruct Slot' as(_&X);rewrite(proj2 Slot)in X;injection X as<-.
destruct Cell' as(_&Y);rewrite(proj2 Cell)in Y;injection Y as<-.
refine(YWJ C z _ _ _(tail_rows C z(economical_price+row_cost YlQT 1747626)tx out m M H(YlQZ C economical_price Ybf z YlQT 1747626 Pay Back _)Ts Slot Cell)_).
- intros st At;destruct(All st At(N.le_0_l _))as(ptr&a&P&Sd&Sum).
exists ptr,a;split;[exact P|split;[exact Sd|lia]].
- eapply N.le_trans;[apply scan_affine|apply N.add_le_mono_l,N.mul_le_mono_l;lia].
Qed.
End Qdgh.
Module Qdgi.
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
Import QT QN QJ QbY Qdc.
Import alignment.
Import QPM QaP QaX QWA QaM.
Import words alignment.
Import SourceSemantics.
Import QbY Qh5 Qas QET QaM QT QN QJ Qow QOD QaQ Qha Qef QhA Qkb QzZ QaH Qab Qap QfF.
Import finite_map alist.
Import QT Qqh QJ QN Qat.
Import HostMemory.
Import Qa9 QaQ Qab QvP Qh5 QyK QaM QbF QJ QN QUY Qsj QQu QA2 QmO QpH QlT Qq2 Qyj Qq5 Qti QmH QRP QFF QqH QGs QH1 QEL QEQ Q7Z QUM QCD Qgc QeN QaT Qat Q3Y Qso Q3l QdIm QBf QdIw Q7s QcJ QsZ QPV QdJ8 QdJB QdJC QdJD.
Import Basic Ast HostMemory.
Import QN QT QJ Qem Qgc QeN Qfl Qso Qwq QsZ QPV QdJE.
Import panSem.
Import panProps.
Import QT QN QbM.
Import list.
Import Qsx QoT Qhj Qem Qgc QJ QeQ Qg2 QaP Qm0.
Import Classical.
Import Qsy Qaso QaM QeN Qcg QXS QdPw.
Import Qfl IRBackCapBuilderShift.
Import Qab QdPy QdQ9 QCZ QdPx QdPz QdJF QdJE QdJC QdJB QdJ8 QdJD QsZ.
Open Scope N_scope.
Import QdQA QdTl QXS QdTm QdWs QvJ.
Import QdXK Qdgf IRPreSettled Qdgg.
Local Opaque evaluate Yi guestAst panSem.evaluate evaluate_decls.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Local Abbreviation sys_body:=(Yh guestFn_process_unchecked_system_transaction).
  Definition YlQb:N:=witness_rate+YlQS.
Definition system_tail:N:=YlQa economical_price YlQT.
Definition YlQc:N:=Eval vm_compute in YRn system_tail.
Lemma scan_floor:floor_ok Yg6=true.
Proof. vm_compute;reflexivity. Qed.
  Print YlQc.
End Qdgi.
Module Qdgj.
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
Import QN QT QU Qa7 QmZ QQ Qbe Qr7 QaQ QJ Qab.
Import alignment.
Import Parameters.
Import Qha QaT.
Import QQ QWq.
Import list.
Import Qvg.
Import QN QT QU Qbe Qf0 Qab QaQ QQ QJ QWq Qef.
Import panSem.
Import QeN QbX QJ QaX QQ Qay QT QU QN QdH QaP Qab QeQ QbM Qr7 Qap Qbe QgI Qa7.
Import words alignment.
Import QQ QJ QN QT QU Qby QaH QaX QaT QhI QbY Qab Qat QfS Qa9 QbX QfF Qgk Qap.
Import Qee.
Import option.
Import Qay QbM QaQ Q9v Qas Qt5 Qazy Qazz.
Import SiteTracker.
Import alist.
Import QcK Qks Q5r.
Import QiB Qa2 Qa7 Qbe Qha.
Import Qf0 QgI QgM QzZ Qww.
Import QUk QgV.
Import ffi.
Import Qwt Qlc.
Import Qg2 QtU Qpy.
Import QiF Qef Qnj.
Import Qkb QiP.
Import QNI QKL Qas QQf Qat Qby QN QT QJ QU QQ QaX QaT Qab QbX.
Import finite_map alist.
Import QN QT QJ.
Import panProps.
Import QbX QU QaX.
Import QNI Qb1F QQ QaH Qgk QJ Qab QfF QN Qby.
Import Base.
Import Qas QaM Qgk QfF Qat QU Qay Qby QiB QcYc QcYd QT QQ QaH QJ Qab QN.
Import HostMemory.
Import pan_commonProps.
Import QZg Qcoi QNI QdO QlO.
Import Qceo Qcep Qne Qq1 QoF QqG Qoz QM1 Qcfd Qcfc Qcfb QcfT Qcfg Qcff Qcfa QrO QcfY QrK QcfX QrJ QcfW QrB QcTd Q8h Qas Qn8 Q1a Qlj QgQ Qh4 QcJ QcG QfF Q0O QnZ Qcfk Qcd4 Qcd1 Qcd2 Qcd3 Qcd6 Qcfl.
Import QcWv Q60 QfI QcXB Qcft Qcfs Qcg1 Qcg9 QcgG QlT QhK QhO QcZT QcYH.
Import Qx4 Qwz QiB.
Import QmD.
Import QbES QbBM QbBJ QbBL.
Import Qil SiteTracker.
Import Qdx Q8R QbR5 QQi.
Import Qf9 QZE Q8x QbBr QbBs QbBu QbBz QBR Qk2 QaQ Qq3 SiteEm.
Import QVF QmV QbR0 QbR1 QbR2 QbR3 QbR4 Qna Qng Qn2 QnN QjF QiK.
Import QbF.
Import QEx QwK QPT.
Import Qkz.
Import Q4J.
Import Qj5 Qgr.
Import Q17 Qgk Q0u QcK QHK QyN Q8y.
Import QeG QdH QoT.
Import QtL QF7 Qcs QPW QAJ.
Import Qpy Qat Qa9.
Import QMs QKr QCO.
Import Qbp.
Import QmN Qsx Qhj QbY Qem QSF Qww QAw QaP Qf0 Qa2.
Import QgM.
Import ProtectedGlobal.
Import QaM Qlc QCF Quj QAR Qa3 QCl QCy QDk QkO QbX QtK QmZ.
Import MessageFields.
Import QIY.
Import QG2 QHj QaH QT QU Qap QN QQ Qay Qum QbM QiZ Qab.
Import FrameIterationWork.
Import QJ Qee QR7.
Import Qby QV0 Qvj Qgp Qbu QBh Qbe Qa7.
Import BBPc.
Import BBJump.
Import BBSwap.
Import QfW QXc.
Import Qar1 Qx4.
Import Qlc QhD QaX QgV.
Import QIY.
Import Q4G.
Import QAw Qww.
Import QP5 QnC.
Import QEx QwK Qgp Qvj Q8G.
Import Qkz QP2 QF4 QUo.
Import QA1 QbOs Qbse.
Import QE1 QRk QbRq Qbp QgQ Qee Qbu.
Import BBCopy.
Import Qat Qfp.
Import BBPc QXY.
Import Qwa.
Import Qow QOD Qha QhA Qkb QzZ QfF QUk QgM QbX Qr7 Qhl Qa9 Qef.
Import QcZW Qbsv.
Import Qbsg Qbh0 Q9a QbS4 QPW Qa2 Q9o QAJ Qbsu Qbsh Qbh1 QbF Qup QaT Qk2 Qdx QpI QSu Qas Qb5y Q9X Q9y Qb5z Qb60 QaM QtL QDq.
Import ProtectedGlobal.
Import RunInvCont.
Import SiteEm QiZ PlacedSites Qs9 HandlerFam3 Qvw CoreSites2 SiteTracker Qjy QvR QkO QpM Qa7 Qe0 QsI QxC QaQ Qqf Qbe Qq3 CoreSites3.
Import QT QN QQ Qgk QaH QJ Qa3 Qay QaP Qab QU.
Import Qap FrameIterationWork.
Import QeG Qcs Qjc QcG Qby Q2V QRp QcK.
Import QRp.
Import QUo Qlc.
Import RunInvCont.
Import Qdc QLM QhA QgV QiB QJZ QLT QLE QtK QEM Qx4 QEg QIQ.
Import QBf LowCells QKU.
Import QLq QMj QfS QLA QFD QdO QEC QMa QaM QhI QbY Qa9 QMb Qr5 QLL QL8 QMN QNy QN3 QN4 QNH QOg QOq Qg2 QMA QgM Qwt QCF QAR QCl QCy QDk QOb QOo QOF QNV QOp QOL QxR QeQ QiF Qnj Qha Qkb QiP.
Import QBR QFE QKJ QLB.
Import QEr RmdEffect ShaEffect.
Import QPe QJ7 QOR QDq QJf Qke.
Import Qkm.
Import Qwr QD2 QME QC5.
Import QwW Qmz FirstDirectRows QnC Qas Qhl.
Import Qks Qat QEH.
Import QiN QTA QaT QjJ QRY QSu QcK Qdx Qby.
Import QbM Qum QF4.
Import SiteEm QiZ PlacedSites HandlerFam3 Qvw CoreSites2 Qjy QvR QkO QpM Qa7 Qe0 QsI QxC Qqf Qbe Qq3 CoreSites3 Qs9 Qk2 Qf9.
Import QJ0 LinDom LinRel.
Import QFt.
Import QP2 SiteTracker QbRO ProtectedGlobal.
Import QaQ QRk QhD.
Import Qef.
Import Q7l QbRy QU.
Import QPP QQh Qow Quj QbX QCu.
Import QtL Qkz QVW QF7 Qadj Qab QeG Qay QaX QT Qqb QaMp QAJ QQ QCJ Qcs QzL QbLt Qbu Qup Qap Qvj.
Import Qgp FrameIterationWork Qa3 Qbp QaP QaH QJ Qa2.
Import QAv QN QkV.
Import Qil QiK QnN QmD Qn2 QbF QmV QjF Qna Qng QT.
Import QU Qas QN QaH QJ.
Import FrameIterationWork.
Import Qa3 Qkh Qab QfW Qfp Ql5 Qa2 QoP Qbp Qay QaP Qjv QQ QgZ.
Import BBPc BBJump BBSwap BBCopy Qee Qj5.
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
Import Qgr QmN QS7.
Import FrameIterationWork Qa3 QaP QhK Qn6 QqK.
Import QpX Qoz QgQ Qay Qbu Qa2 Qrs QcJ Q1a Qlj QnZ QcSW Q0O Qne Qh4 QcU5 QpB Qcs.
Import BBCopy.
Import QoF Qn8 QgZ Qbp Qq6 QhO Qrn Qrk Qrt Qqc Qp7 Qp5 Qp6 Qyp QfI QcG.
Import Qc3z QJc QqO QuY QcII QXX QcIL QcIP Q6K Q1J Qc3y QkV Qh5 Q5d QUh.
Import Qcpy QciK Qcqh.
Import Qcpk Qcpl.
Import QeN QYj QBZ QKV QV6 Qef QYk QXB QUI QaM Qdc ProtectedGlobal QaX QhI QfS Qbe QlT QCf QlO QiF Qnj Qha QgV Qkb QiP Qks.
Import QXL QX6.
Import QYm.
Import QM4 QYB QYO QdO Qab QaQ QT QU QQ QJ QN QED Qat QiN Qas QaT QDm Qt5 QNq QYJ QUL QPq QEc QWm Q0D Q0M Qyj Qa9 Qqh QQb Qchn QaH.
Import Q7r Q5P Qhv QSB QbY QfA QKn Qcpr QXq QPz QcqK Qsj Q9C.
Import QQb QcqP QJ QN QT QU QQ QbY Qh5.
Import QY9 QcqI QaX.
Import QaZc QaYF.
Import QQb.
Import Qa9.
Import QcK QaQ QU QED Qdc Qlc QdO Qqh QJ Qab QQ QN QT QaT QcvS QcvU Qctd QC6 Q5P Q1J Qat QdE8 Qc3r Qr5 QKn QcqK QPz QcqJ QcJ QdEE QcvM QcvY QcvZ QdDs QdDt QdDu QdE4.
Import Qh5 QeN ProtectedGlobal.
Import SiteTracker Q9C QXq.
Import QTO QTi Qyj Qsj Qhv QdE9 QdDo QaM QdE7 QdEB QdEC QdEG QdEA QdEe QdF0 QdFw.
Import QdBz Qat.
Import QaP QeQ QU QT QN QQ Qds Qfl Qay QJ QbM QaT Qat QcJI QcJM QdF0 QcJw QNJ.
Import QdDo QcJg QcJq QdIf QdKM QrN QdKQ QdKS.
Import Qsx QoT Qhj Qem QeQ Qg2.
Import QAf QbM QaP.
Import IRPreSettled.
Import Qm0 Qbe Qf0.
Import QN QgM QZ7 QWO Qks.
Import Qay QiF Qa7 Qap QgI QdH Qr7 Q6R Q8B QYL Qhl QaBh Qnj Qha QgV Qkb QiP.
Import QqU SiteTracker Qjy.
Import QJ Qef Qvg Qab QaM QT QU.
Import QaQ ProtectedGlobal.
Import QaT.
Import Q0l QSw Qa9 Qat QQ QVI Qatn QdVY Qcz Qcg QzV Q83 QdVU QdVV QdVa QdVb.
Import extra.
Open Scope N_scope.
Local Opaque Yi evaluate source_work.
  Definition add_hit:prog 64:=panLang.Assign Local(strlit "l")(RField 1(Var Local(strlit "m"))).
Definition add_miss:prog 64:=Seq(panLang.Call(Some(Some(Local,strlit "l"),None))(strlit "lst_new")[Const(n2w 40);Const(n2w 2)]) (panLang.Call(Some(None,None))(strlit "htab_set")[Var Local(strlit "t");Var Local(strlit "slot");Var Local(strlit "l")]).
Definition add_test:prog 64:=If(Cmp Equal(RField 0(Var Local(strlit "m")))(Const(n2w 0)))add_miss add_hit.
Definition add_store:prog 64:=Seq(panLang.Store(Op asm.Add[Var Local(strlit "e");Const(n2w 8)])(Var Local(strlit "new_value")))(panLang.Return(Const(n2w 0))).
Definition add_list:prog 64:=DecCall(strlit "e")One(strlit "lst_upsert_idx")[Var Local(strlit "l");Const(n2w 40);Var Local(strlit "idx")]add_store.
Definition add_slot:prog 64:=DecCall(strlit "m")(Comb[One;One])(strlit "htab_get")[Var Local(strlit "t");Var Local(strlit "slot")](Dec(strlit "l")One(Const(n2w 0))(Seq add_test add_list)).
Example add_body_exact:Yh guestFn_add_storage_write=DecCall(strlit "ad")One(strlit "bal_ensure_account")[Var Local(strlit "addr")] (Dec(strlit "t")One(panLang.Load One(Op asm.Add[Var Local(strlit "ad");Const(n2w 0)]))add_slot).
Proof. vm_compute;reflexivity. Qed.
Section Add.
Context {F:Type}(X:word 64->N->Prop)(s0:state 64 F).
Implicit Type s:state 64 F.
Lemma ensure_takes:@takes F YDp(40+0).
Proof.
change 40 with(w2n(n2w 40:word 64))at 1.
let q:=eval vm_compute in YDp in lazymatch q with DecCall ?k ?h _[panLang.Const _]?b=>exact(Yl6W k h(n2w 40)b ltac:(vm_compute;reflexivity))end.
Qed.
Lemma miss_takes:@takes F add_miss(24+0).
Proof.
unfold add_miss;apply Yl4F;[reflexivity|apply(Yl4K 12);vm_compute;reflexivity|apply Yl4C;vm_compute;reflexivity].
Qed.
Definition ensure_fee:N:=get20+200.
Lemma ensure_calm s acc addr:mapped s ->FLOOKUP(globals s)(strlit "bal_accounts")=Some(ValWord acc) ->Ya s(strlit "addr")addr ->ripe s acc 20 ->calm s(Yh guestFn_bal_ensure_account)ensure_fee.
Proof.
intros M Acc A Ra.
change(calm s(DecCall(strlit "m")(Comb[One;One])(strlit "htab_get")[Var Global(strlit "bal_accounts");Var Local(strlit "addr")] (Seq(If(Cmp NotEqual(RField 0(Var Local(strlit "m")))(Const(n2w 0)))(panLang.Return(RField 1(Var Local(strlit "m"))))panLang.Skip)YDp))ensure_fee).
unfold ensure_fee;by_bind get20 100;[fee| |].
- refine(get_calm s _ acc(ValWord addr)20 get20 M _ Ra(fun x=>quick20 x acc)).
cbn[extra.OPT_MMAP eval];rewrite Acc,A;reflexivity.
- intros b2 ls2 rt2 v2 z _ _ _ _.
by_seq 50 0;[lia|by_quote|intros;exact(Yl5z _ _ _ _ ensure_takes eq_refl)].
Qed.
Definition add_fee:N:=ensure_fee+(get32+(500+upsert_fee)).
Theorem add_quick s rows heap R out acc addr key idx:Yd6 X s0 s heap rows R out ->mapped s ->has_heap s ->FLOOKUP(globals s)(strlit "bal_accounts")=Some(ValWord acc) ->ripe s acc 20 ->YmE s acc(fun rec=>exists r,rows rec r) ->Ya s(strlit "addr")addr ->Ya s(strlit "slot")key ->FLOOKUP(locals s)(strlit "idx")=Some(ValWord idx) ->calm s(Yh guestFn_add_storage_write)add_fee.
Proof.
intros Inv M Hh Acc Ra Outer A K I;rewrite add_body_exact;unfold add_fee.
by_bind ensure_fee(400+(get32+upsert_fee));[fee| |].
{ intros body ls rt En.
destruct(Y5h s _ _ body ls rt[ValWord addr][(strlit "addr",One)](Yh guestFn_bal_ensure_account)One M En)as(-> & ->).
{ cbn[extra.OPT_MMAP eval];rewrite A;reflexivity. }
{ vm_compute;reflexivity. }
split;[apply stays_floor;vm_compute;reflexivity|].
lazymatch goal with|-calm ?w _ _=>exact(ensure_calm w acc addr M Acc eq_refl(YIN s w acc 20 eq_refl eq_refl Ra))end. }
intros body ls rt v z En B Mz Rm.
destruct(Y5h s _ _ body ls rt[ValWord addr][(strlit "addr",One)](Yh guestFn_bal_ensure_account)One M En)as(-> & ->).
{ cbn[extra.OPT_MMAP eval];rewrite A;reflexivity. }
{ vm_compute;reflexivity. }
clear En;lazymatch goal with|-calm ?w _ _=>set(s1:=w)end.
assert(Ms:FLOOKUP(locals s1)(strlit "ad")=Some v)by(unfold s1;apply YnZ).
assert(Os1:forall k,k<>strlit "ad" ->FLOOKUP(locals s1)k=FLOOKUP(locals s)k)by(intros k Nk;unfold s1;rewrite Yke by exact Nk;reflexivity).
assert(Fz:Yj s1=Yj z)by reflexivity.
assert(M1:mapped s1)by exact Mz.
clearbody s1.
by_dec(300+(get32+upsert_fee));[fee|].
intros vt Vt _;cbn[eval extra.OPT_MMAP]in Vt;rewrite Ms in Vt;destruct v as[[rec]|vs'|nm fs];cbn in Vt;try discriminate Vt.
rewrite !(proj1 WORD_ADD_0)in Vt.
lazymatch type of B with evaluate(_,?y)=_=>set(en:=y)in B end.
assert(Hit:(exists r,rows rec r) /\Yj z=Yj en).
{ destruct(Ye8r en z acc addr rec(fun rec=>exists r,rows rec r)M Acc eq_refl Outer B)as[Hit|(entry&fin&_&Run&Fe&_&Ft)];[exact Hit|exfalso].
assert(Me:mapped entry)by(change(mapped(Yj entry));rewrite Fe;exact M).
assert(He:has_heap entry)by(change(has_heap(Yj entry));rewrite Fe;exact Hh).
destruct(ensure_takes entry fin _ Me He Run eq_refl)as(Less&_).
assert(R1:room fin=room z)by(change(room(Yj fin)=room(Yj z));rewrite Ft;reflexivity).
assert(R2:room entry=room s)by(change(room(Yj entry)=room(Yj en));rewrite Fe;reflexivity).
lia. }
destruct Hit as((r&Hr) &Fr);clear B Rm.
assert(F1:Yj s1=Yj s)by(rewrite Fz,Fr;reflexivity);clear Fz Fr Mz;clearbody en;clear en z.
assert(H1:has_heap s1)by(change(has_heap(Yj s1));rewrite F1;exact Hh).
assert(I1:Yd6 X s0 s1 heap rows R out)by(apply(Yl0 X s0 s);[exact F1|exact Inv]).
pose proof I1 as(((Rows&_) &_) & (_&_&_&Formed&_)).
destruct(Rows rec r Hr)as(Gr&Mr& (B32&Row&_&Owned) &_).
destruct(classical_dec _)in Vt;[|discriminate Vt].
rewrite Gr in Vt;injection Vt as<-.
change(Val(Word(Yo r)))with(ValWord(Yo r)).
set(s2:=set_var(strlit "t")(ValWord(Yo r))s1).
assert(M2:mapped s2)by exact M1.
assert(H2:has_heap s2)by exact H1.
assert(R2:ripe s2(Yo r)32)by exact(YIN s1 s2 _ _ eq_refl eq_refl(Yl6A s1 heap r 32 M1 Row B32)).
assert(O2:YmE s2(Yo r)(fun l=>R l 24))by(change(YmE s1(Yo r)(fun l=>R l 24));refine(YXk s1 heap r(n2w 32*n2w 8)%w _ _ Row Owned);rewrite B32;reflexivity).
assert(L2:YeHm s2 out R)by exact Formed.
assert(T2:Ya s2(strlit "t")(Yo r))by(unfold Ya,s2;apply YnZ).
assert(K2:Ya s2(strlit "slot")key)by(unfold Ya,s2;rewrite Yke,Os1 by discriminate;exact K).
assert(I2':FLOOKUP(locals s2)(strlit "idx")=Some(ValWord idx))by(unfold s2;rewrite Yke,Os1 by discriminate;exact I).
clearbody s2;unfold add_slot.
assert(Args2:extra.OPT_MMAP(eval s2)[Var Local(strlit "t");Var Local(strlit "slot")]=Some[ValWord(Yo r);ValWord key])by(cbn[extra.OPT_MMAP eval];rewrite T2,K2;reflexivity).
by_bind get32(250+upsert_fee);[fee|exact(get_calm s2 _ _ _ 32 get32 M2 Args2 R2(fun x=>quick32 x _))|].
intros body2 ls2 rt2 v2 z2 En2 Bd2 Mz2 _.
destruct(get_result s2 _ _ key _ body2 ls2 rt2 v2 z2 M2 Args2 En2 Bd2 O2)as(Fr2&Val2);clear En2 Bd2.
lazymatch goal with|-calm ?w _ _=>set(s3:=w)end.
assert(F3:Yj s3=Yj s2)by exact Fr2.
assert(M3:mapped s3)by exact Mz2.
assert(Ss:FLOOKUP(locals s3)(strlit "m")=Some v2)by(unfold s3;apply YnZ).
assert(Os3:forall k,k<>strlit "m" ->FLOOKUP(locals s3)k=FLOOKUP(locals s2)k)by(intros k Nk;unfold s3;rewrite Yke by exact Nk;reflexivity).
clearbody s3;by_dec(230+upsert_fee);[fee|].
intros v0 V0 _;cbn[eval]in V0;injection V0 as<-.
lazymatch goal with|-calm ?w _ _=>set(s4:=w)end.
assert(F4:Yj s4=Yj s2)by exact F3.
assert(M4:mapped s4)by exact M3.
assert(H4:has_heap s4)by(change(has_heap(Yj s4));rewrite F4;exact H2).
assert(S4:FLOOKUP(locals s4)(strlit "m")=Some v2)by(unfold s4;rewrite Yke by discriminate;exact Ss).
assert(W4:FLOOKUP(locals s4)(strlit "l")=Some(ValWord(n2w 0)))by(unfold s4;apply YnZ).
clearbody s4;clear s3 F3 M3 Ss Os3.
by_seq 30(190+upsert_fee);[lia| |].
{ unfold add_test;by_if 0 10;[fee|intros _ _ _;exact(Yl5z _ _ _ _ miss_takes eq_refl)|intros _;unfold add_hit;by_quote]. }
intros u Eu Mu Ru.
assert(Got:exists lw,R lw 24/\Yj u=Yj s4/\Ya u(strlit "l")lw).
{ unfold add_test in Eu;rewrite evaluate_eqn in Eu;cbn[evaluate_body]in Eu.
destruct Val2 as[->|(w& -> &Own2)].
- exfalso;cbn[eval]in Eu;rewrite S4 in Eu;cbn in Eu.
lazymatch type of Eu with evaluate _=_=>idtac|_=>vm_compute(bool_decide _)in Eu end.
destruct(miss_takes s4 u None M4 H4 Eu eq_refl)as(Less&_);lia.
- cbn[eval]in Eu;rewrite S4 in Eu;cbn in Eu.
unfold add_hit in Eu;rewrite evaluate_eqn in Eu;cbn[evaluate_body eval]in Eu;rewrite S4 in Eu;cbn in Eu.
destruct(_:bool)eqn:Vd in Eu;[|discriminate Eu];injection Eu as<-.
unfold is_valid_value in Vd;cbn in Vd;rewrite W4 in Vd;apply bool_decide_spec in Vd.
destruct w as[[lw]|vs''|nm fs];try discriminate Vd.
exists lw;split;[exact(Own2 lw eq_refl)|split;[reflexivity|unfold Ya;apply YnZ]]. }
destruct Got as(lw&Rl&Fu&Lu);clear Eu Ru.
unfold add_list;by_bind upsert_fee 100;[fee| |intros;unfold add_store;by_quote].
intros b5 l5 r5 E5;pose proof(Yte u "lst_upsert_idx" _ b5 l5 r5 _ Mu E5 ltac:(vm_compute;reflexivity))as ->.
split;[apply stays_floor;vm_compute;reflexivity|].
destruct(L2 lw Rl)as(data&used&slots&Form).
pose proof E5 as(vs&A5&Lk&_);cbn[extra.OPT_MMAP eval]in A5;unfold Ya in Lu;rewrite Lu in A5.
destruct(FLOOKUP(locals u)(strlit "idx"))as[iv|];[|discriminate A5];injection A5 as<-.
assert(Dp:option_map(fun d=>fst d)(FLOOKUP Yi(strlit "lst_upsert_idx"))=Some[(strlit "l",One);(strlit "esz",One);(strlit "idx",One)])by(vm_compute;reflexivity).
unfold lookup_code in Lk;rewrite(proj1 Mu)in Lk;destruct(FLOOKUP Yi(strlit "lst_upsert_idx"))as[[ps[b0 r0]]|];[|discriminate Dp];cbn in Dp;injection Dp as ->.
destruct(_&&_)%bool in Lk;[|discriminate Lk];injection Lk as _<- _.
lazymatch goal with|-calm ?w _ _=>refine(upsert_calm w lw used Mu eq_refl eq_refl _)end.
refine(YXm s2 _ lw used _(formed_listed s2 out lw data used slots Form)).
exact(f_equal(@memory 64 F)(eq_trans Fu F4)).
Qed.
End Add.
Eval vm_compute in add_fee.
End Qdgj.
Module Qdgk.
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
Import QN QT Qbe Qf0 Qae QaQ Qau QZ7.
Import alignment.
Import Qat Qa9 QG.
Import QN QT QQ Qae Qab QgM Qjy QJ QaQ Qau QZ7.
Import SourceSemantics.
Import extra.
Import Qjy.
Import Qay QiF Qa7 Qap QgI QdH Qr7 Q6R Q8B QYL Qhl QaBh QaT Qef Qnj Qha QgV Qkb QiP.
Import QdVY QtM SiteTracker.
Import QQ Qab QJ QN QT Qayi QeN Qac.
Import list.
Import alist.
Import panSem.
Import QeN QbX QG QJ QaX QQ Qay QT QN QdH QaP Qae Qab QeQ QbM Qr7 Qap Qbe QgI Qa7.
Import words alignment.
Import QG QQ QJ QN QT Qby QaH QaX Qae Qac QaT QhI QbY Qab Qat QfS Qa9 Qau QbX QfF Qgk Qap.
Import Qee.
Import option.
Import Qay QbM QaQ Qas Qt5.
Import SiteTracker.
Import QcK.
Import QiB Qa2 Qa7 Qbe Qha.
Import Qf0 QgI QgM QzZ Qww.
Import QUk QgV.
Import ffi.
Import Qwt Qlc.
Import Qg2 QtU Qpy.
Import QiF Qef Qnj.
Import Qkb QiP.
Import QNI QKL Qas Qau Qat Qby QN QT QJ QG QQ QaX Qae Qac QaT Qab QbX.
Import finite_map alist.
Import QN QT QJ.
Import panProps.
Import QG QbX QaX.
Import QNI Qb1F QQ QaH Qgk Qac QJ Qab QfF QN Qae Qby.
Import Base.
Import Qas QaM Qgk QfF Qat Qay Qby QiB QcYc QcYd QT QQ QaH Qac QJ Qab QN QG Qae.
Import HostMemory.
Import pan_commonProps.
Import QZg Qcoi QNI QdO QlO.
Import Qceo Qcep Qne QiV Qq1 QoF QqG Qoz Q6T QtP QM1 Qcfd Qcfc Qcfb QcfT Qti QcY3 Qcfg Qcff Qcfa QrO QcfY QrK QcfX QrJ QcfW QrB QcTd QBs QBj QpH QmH Qas Qn8 Q1a Qlj QgQ Qh4 QcJ Qi4 QcG QfF Q0O QnZ Qcd4 Qcd1 Qcd2 Qcd3 Qcd6 Qcfl Qlp.
Import QcWv Q60 QfI QcXB Qau Qcft Qcfs Qcg1 Qcg9 QcgG QJK QcYI Qol Qoo QcYv Q7R QlT Qoi QnK QhK QhO QcZT QqH QmO QYX Q7Y.
Import Qx4 Qwz QiB.
Import QmD.
Import QbES QbBM QbBJ QbBL.
Import Qil SiteTracker.
Import Qdx Q8R QbR5 QQi.
Import Qf9 QZE Q8x QbBr QbBs QbBu QbBz QBR Qk2 QaQ Qq3 SiteEm.
Import QVF QmV QbR0 QbR1 QbR2 QbR3 QbR4 Qna Qng Qn2 QnN QjF QiK.
Import QbF.
Import QEx QwK QPT.
Import Qkz.
Import Q4J.
Import Qj5 Qgr Qot.
Import Q17 Qgk Q0u QcK QHK QyN Q8y.
Import QeG QdH QoT.
Import QtL QF7 Qcs QPW QAJ.
Import Qpy Qat Qa9.
Import QMs QKr QCO.
Import Qbp.
Import Qac QmN Qsx Qhj QbY Qem QSF Qww QAw QaP Qf0 Qa2.
Import QgM.
Import ProtectedGlobal.
Import QaM Qlc QCF Quj QAR Qa3 QCl QCy QDk QkO QbX QtK QmZ.
Import MessageFields.
Import QIY.
Import QG2 QHj QG QaH QT Qap QN QQ Qay Qum QbM QiZ Qab.
Import FrameIterationWork.
Import QJ Qee QR7.
Import Qae Qby QV0 Qvj Qgp Qbu QBh Qbe Qa7.
Import BBPc.
Import BBJump.
Import BBSwap.
Import QfW QXc.
Import Qar1 Qx4.
Import Qlc QhD QaX QgV.
Import QIY.
Import Q4G.
Import QAw Qww.
Import QP5 QnC.
Import QEx QwK Qgp Qvj Q8G.
Import Qkz QP2 QF4 QUo.
Import QA1 QbOs Qbgz Qbse Qbst.
Import Q2X QE1 QRk QbRq Qsm Qbp QiV QoX QgQ Qee Qbu.
Import BBCopy.
Import Qat Qfp.
Import BBPc Q5Q QUa QXY.
Import Qwa.
Import Qow QOD Qha QhA Qkb QzZ QfF QUk QgM QbX Qr7 Qhl Qa9 Qau Qef.
Import Qbsg Qbh0 Q9a QbjE QbS4 QPW Qa2 Q9o QAJ Qbsu Qbsh QcX0 Qbh1 QcQv QbF Qup Q9b Q7X QhV QaT Qk2 Qdx QpI QSu Qas Qb5y Q9X Q9y Qb5z Qb60 QaM QtL QDq.
Import ProtectedGlobal.
Import RunInvCont.
Import SiteEm QiZ PlacedSites Qs9 HandlerFam3 Qvw CoreSites2 SiteTracker Qjy QvR QkO QpM Qa7 Qe0 QsI QxC QaQ Qqf Qbe Qq3 CoreSites3.
Import QG QT QN QQ Qgk QaH QJ Qa3 Qay QaP Qab.
Import Qap FrameIterationWork.
Import QeG Qcs Qjc QcG Qby Qae Q2V QRp QcK Qac.
Import QRp.
Import QUo Qlc.
Import RunInvCont.
Import Qdc QLM QhA QgV QiB QJZ QLT QLE QtK QEM Qx4 QEg QIQ.
Import QBf LowCells QKU.
Import QLq QMj QfS QLA QFD QdO QEC QMa QaM QhI QbY Qa9 QMb Qr5 QLL QL8 QMN QNy QN3 QN4 QNH QOg QOq Qg2 QMA QgM Qwt QCF QAR QCl QCy QDk QOb QOo QOF QNV QOp QOL QxR QeQ QiF Qnj Qha Qkb QiP.
Import QBR QFE QKJ QLB.
Import QEr RmdEffect ShaEffect.
Import QPe QJ7 QOR QDq QJf Qke.
Import Qkm.
Import Qwr QD2 QME QC5.
Import QwW Qmz FirstDirectRows QnC Qas Qhl.
Import Qat Qau.
Import QiN QTA QaT QjJ QRY QSu QcK Qdx Qby.
Import QbM Qum QF4.
Import SiteEm QiZ PlacedSites HandlerFam3 Qvw CoreSites2 Qjy QvR QkO QpM Qa7 Qe0 QsI QxC Qqf Qbe Qq3 CoreSites3 Qs9 Qk2 Qf9.
Import QJ0 LinDom LinRel.
Import QFt.
Import QP2 SiteTracker QbRO ProtectedGlobal.
Import QaQ QRk QhD.
Import Qef.
Import Q7l Qae QbRy Qac.
Import QPP QQh Qow Quj QbX QCu.
Import QtL Qkz QVW QF7 Qadj Qab QeG Qay QaX QT Qqb QaMp QAJ QQ QCJ Qcs QzL QbLt QcZX Qbu Qup Qap Qvj.
Import Qgp FrameIterationWork Qa3 Qbp QaP QaH QJ Qa2.
Import QoJ Q2X QAv QN Qgs QG.
Import Qil QiK QnN QmD Qn2 QbF QmV QjF Qna Qng Qpd Qgs QT.
Import Qas QG QN QaH QJ.
Import FrameIterationWork.
Import Qa3 Qkh Qab Qac QfW Qfp Ql5 Qae Qa2 Qbp Qay QaP Qjv QQ QgZ.
Import BBPc BBJump BBSwap BBCopy Qee Qj5.
Import Ast GasLimit.
Import Submission.
Import Relations.
Import Challenge SourceSemantics NatE SubmissionModel Observations.
Import ZArith.
Import Classical.
Import SourceAllocation.
Import Ast HostMemory.
Import Challenge NatE Observations SourceSemantics SubmissionModel.
Import Classical_Prop FunctionalExtensionality PropExtensionality.
Import list rich_list.
Import FunctionalExtensionality PropExtensionality.
Import List.
Import Qgr Qsm Qgs QoX QmN QS7.
Import QtW.
Import QcoA QcoB QrQ QcoD QcoE.
Import FrameIterationWork Qa3 QaP Qqt QhK Qn6 QqK Qi4.
Import QpX Qo7 Qoz Qpn QgQ Qay Qbu Qa2 QAZ Qrs QcJ Q1a Qlj QnZ QcSW Q0O Qne Qh4 QcU5 QpB Qcs QrG Qoo Qlp Qol.
Import BBCopy.
Import QoF QqC Qn8 QgZ Qbp QnK Qoi QoJ Qq6 QiV QhO Qrn Qrk Qrt Qqc Qp7 Qp5 Qp6 QfI QcG Q7Y.
Import QcII Qh5.
Import Qcpy Qq5.
Import Qcpk.
Import QeN Qef QaM Qdc ProtectedGlobal QaX QhI QfS Qbe QlT QCf QlO QiF Qnj Qha QgV Qkb QiP.
Import QXL QX6.
Import QYm.
Import QYB QYO Qac QdO Qab QaQ QT QQ QJ QN QED Qat Qau QiN Qas QG Qae QaT Qt5 QNq QWZ QYJ QUL QPq QEc QWm Q0D Q0M Qyj Qa9 Qqh QQb Qchn QmO QpH QJK QmH QaH.
Import Qq2 Q7r QSB QbY QXq QPz QcqK Qsj.
Import QQb QcqP QG QJ QN QT QQ Qac QbY Qae Qh5.
Import QY9 QcqI QaX.
Import QaZc QaYF.
Import QQb.
Import Qa9.
Import QcK QaQ QED QbQS Qdc Qlc Qot QaoD QdO Qqh QJ Qab QQ QG QN QT Qac QaT QcvS QcvU Qctd Qat Qae QdE8 Qr5 QcqK QPz QcqJ QcJ QdEE QcvM QdDs QdDt QdDu.
Import Qh5 QeN Qau ProtectedGlobal.
Import SiteTracker Qq2 QXq.
Import Qyj Qsj QdDo QdEF QaM QdE7 QdEB QdEC QdEG QdEH QdEe QdF0 QdFw.
Import QdG0 QdBz Qot Qat.
Import QaP QeQ QT QN QQ Qds Qfl Qyl Qay QJ QbM QaT Qat QcJI QcJM QdF0 QcJw Qae.
Import QdDo QdG0 QcJg QcJq QdIf QdKM QrN QdKQ QdKS Qf0.
Import Qsx QoT Qhj Qem QeQ Qg2.
Import QAf Qay QbM QaP.
Import IRPreSettled.
Import Qm0.
Import SiteTracker Qjy.
Import QaM.
Import ProtectedGlobal.
Import Q0l Qa9 Qat QN QT Qa7 QmZ Qbe Qr7 Qab Qha QaT.
Import Qau Qac QaQ QQ Qae QJ Qef QdVY Qcg Qayi QdgU QdVb QdVa Qdgj Q83 QdVU.
Open Scope N_scope.
Local Opaque Yi guestAst evaluate source_work.
  Section Entry.
Context {F:Type}.
Implicit Types y z start:state 64 F.
Lemma index_at_entry y:mapped y ->YSf y ->calm y(Yh guestFn_idx_start_storage)Yl6Y.
Proof.
intros M(bs&pl&rows&n&bo&arr&tx&log&buf&cell&dir&floor&packet&bytes&msg&fence&first&owns&X&Ts&Pr&K&Fit).
destruct Ts as(RS&_).
pose proof RS as((h1&old&fresh&warm&H1&_&_&_&_&_&_&_&_&_&Old&Fresh&_& (Rdy&_) &_) &hp&parts0&records0&zones0&old0&fresh0&index0&H&_&_&_&_&_&_&_&_&_&_&_&_&_&_&_&_& (_& (_&ix&Name&Size& (Ready&_))) &_).
assert(h1=hp)as ->by(unfold Yn in H,H1;rewrite H in H1;injection H1 as ->;reflexivity).
refine(Yl6Z y hp ix buf M K Fit Name Ready Size _).
destruct(Pr hp old fresh ix H Old Fresh(fun r I=>proj1(Rdy r(List.in_or_app _ _ _(or_introl I))))Name Ready)as(_&_&Ap).
intros b k Seg;pose proof(Ap buf 64 b k(conj eq_refl eq_refl)Seg)as Q;unfold YU in*;tauto.
Qed.
Lemma remove_at_entry start z y:mapped start ->reached QG.entry_call start Ybf z ->reached Ybf z(Yh guestFn_remove_storage_write)y ->YSf y ->calm y(Yh guestFn_remove_storage_write)remove_body_fee.
Proof.
intros M0 Rz Ry(bs&pl&rows&n&bo&arr&tx&log&buf&cell&dir&floor&packet&bytes&msg&fence&first&owns&X&Ts&Pr&K&Fit).
destruct(YeNW start z y(proj1 M0)Rz Ry)as(_&addr&slot&idx&_&_&_&A&S&I&_).
pose proof(path_mapped _ _ _ _(path_mapped _ _ _ _ M0 Rz)Ry)as M.
destruct Ts as(RS&_).
pose proof RS as(_&hp&parts0&records0&zones0&old0&fresh0&index0&H&_&_&_&_&_&_&_&_&_&_&_&_&_&_&_&_& (_& ((origin&src&R&Before&AI&_) &_)) &_).
destruct AI as(Acc&_&AS).
exact(remove_quick X origin y src hp R packet dir addr slot idx Before M Acc(Yl6H y hp dir _ _ M AS)(YeM2 y hp dir src R X AS)A S I).
Qed.
Lemma add_at_entry start z y:mapped start ->reached QG.entry_call start Ybf z ->reached Ybf z(Yh guestFn_add_storage_write)y ->YSf y ->calm y(Yh guestFn_add_storage_write)add_fee.
Proof.
intros M0 Rz Ry(bs&pl&rows&n&bo&arr&tx&log&buf&cell&dir&floor&packet&bytes&msg&fence&first&owns&X&Ts&Pr&K&Fit).
destruct(YeNQ start z y(proj1 M0)Rz Ry)as(_&addr&slot&idx&nv&_&_&_&A&S&I&_).
intros M Hh;revert M Hh.
pose proof(path_mapped _ _ _ _(path_mapped _ _ _ _ M0 Rz)Ry)as M.
destruct Ts as(RS&_).
pose proof RS as(_&hp&parts0&records0&zones0&old0&fresh0&index0&H&_&_&_&_&_&_&_&_&_&_&_&_&_&_&_&_& (_& ((origin&src&R&Before&AI&_) &_)) &_).
destruct AI as(Acc&_&AS).
intros M' Hh;exact(add_quick X origin y src hp R packet dir addr slot idx Before M Hh Acc(Yl6H y hp dir _ _ M AS)(YeM2 y hp dir src R X AS)A S I M' Hh).
Qed.
End Entry.
End Qdgk.
Module Qdgl.
Import Base Classical.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Basic Ast HostMemory.
Import SourceSemantics.
Import Qem Qcl Qcn Qfl QhS Quc Qao Qdc QPM QaP QaX QWA QbY Qas QET Qow QOD Qha Qef QhA Qkb QzZ QaH Qap QfF QT Qqh Qa9 QaQ Qab QvP Qh5 QaM QQ QbF Qac QJ QN QG Qak QUY Qhv Qsj QA2 QlT Qyj QC6 QY QGg QFF QfA Qyp QeN QaT Qat Q3l QBf Q7s Qgc QdPw QXS QdgT.
Import words.
Import lemmas.
Import finite_map.
Import panSem.
Import asm.
Import Ast.
Import panProps.
Import QT Qao QQ QN Qbx QbM.
Import extra.
Import list.
Import Qsx QoT Qhj Qem Qgc QJ QY QeQ Qao Qg2 QaP Qm0 Qcz.
Import Classical.
Import Qbx Qsy Qaso QaM QeN Qcg Qac QdPt QXS QdTj Qcz QhT Q8E.
Import QdWs IRPreSettled Qdgf Qdgg.
Import words alignment.
Import QQ.
Import Qao QT.
Import option.
Import QN QT.
Import QQ Qao Qbx FrameIterationWork QY QJ Qak.
Import QaM Qds QeC Qhc Qfo QmY Q7h Qkw QmX QjS Qcl Qcn Qfl Qcz Qcg Qvu QbM QdKt Qgc QAf.
Import QpK QhT QdWr Qwc QvJ.
Import IRPreSettled QdWs QdKr QeC Qfo Q7h.
Import Qcg QAf QzV.
Import List.
Import Qbx.
Import QdgT QdgZ QdVb QdVa Qdgj Qdgk Q83 Qdgf IRPreSettled Qdgh.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
  Definition quick_call(f:mlstring):option N:=if bool_decide(f=strlit "idx_start_storage")then Some Yl6Y else if bool_decide(f=strlit "add_storage_write")then Some add_fee else if bool_decide(f=strlit "remove_storage_write")then Some remove_body_fee else None.
Definition low_price:N:=Eval vm_compute in match cquote YlQS row_quote row_open row_rows quick_call 60 Yg6 with Some n=>n|None=>0 end.
Print low_price.
Local Opaque YoX sharp_rows Yea paid_quote YaI Yma full_rate YHv changed squote cquote Yg6.
Lemma low_checked:match cquote YlQS row_quote row_open row_rows quick_call 60 Yg6 with Some n=>n=?low_price|None=>false end=true.
Proof. vm_cast_no_check(eq_refl true). Qed.
Definition YlQd:N:=1948857181402522.
Lemma YlQe:forallb(fun p=>match row_quote p with Some n=>n<=?YlQd|None=>false end)YtO=true.
Proof. vm_cast_no_check(eq_refl true). Qed.
Lemma YlQf:YlQd<=YlQS.
Proof. vm_compute;discriminate. Qed.
Lemma quick_cases f n:quick_call f=Some n ->(f=strlit "idx_start_storage" /\n=Yl6Y) \/(f=strlit "add_storage_write" /\n=add_fee) \/(f=strlit "remove_storage_write" /\n=remove_body_fee).
Proof.
unfold quick_call;destruct(bool_decide(f=strlit "idx_start_storage"))eqn:A;[apply bool_decide_spec in A;intros[= <-];auto|].
destruct(bool_decide(f=strlit "add_storage_write"))eqn:B;[apply bool_decide_spec in B;intros[= <-];auto|].
destruct(bool_decide(f=strlit "remove_storage_write"))eqn:C;[apply bool_decide_spec in C;intros[= <-];auto|discriminate].
Qed.
Section Facts.
Hypothesis Ycn:covered_starts Yef.
Hypothesis Yei:covered_starts Ywv.
Theorem covered_low_row:covered_starts(fun _ _ s0 k=>forall sys z,reached QG.entry_call(set_clock k s0)Yae sys ->reached Yae sys Ybf z ->settled Ybf z witness_rate YlQS Yg6 low_price).
Proof.
refine(Ya8 _ _ _(Yab _ _ Ycn(Yab _ _(transaction_entries Ycn Yei)(Yab _ _ YkOD ws_environment)))).
intros input ctxt s0 k(Facts&Entries&D&Env)sys z Root At.
unfold Yef in Facts;cbv zeta in Facts;destruct Facts as(M&_).
pose proof(reached_trans _ _ _ _ _ _ Root At)as Rz.
assert(Dec:YaW QG.entry_call(set_clock k s0)YYI).
{ intros ps p sh E;change(fst YYI)with(strlit "decode_witness_to_mpt")in E.
assert(Y:option_map(fun d=>fst(snd d)) (FLOOKUP Yi(strlit "decode_witness_to_mpt"))=Some QhS.decoder_body)by(vm_compute;reflexivity).
rewrite E in Y;cbn in Y;injection Y as ->;exact D. }
pose proof(row_quote_ok QG.entry_call(set_clock k s0)Dec Env)as Quote.
pose proof(row_rows_ok QG.entry_call(set_clock k s0)Dec Env)as Rows.
pose proof low_checked as X;destruct(cquote _ _ _ _ _ _ _)as[n|]eqn:Q;[|discriminate X];apply N.eqb_eq in X;subst n.
refine(Yl69 Ybf z witness_rate YlQS row_quote row_open _ row_rows _ quick_call _ 60 Yg6 _ Q).
- intros p n Qp;exact(YlS _ _ _ _ _ _ _ Rz(Quote p n Qp)).
- intros f ps body rt n L Fl Qf;exact(YlS _ _ _ _ _ _ _ Rz(Rows f ps body rt n L Fl Qf)).
- assert(Body:forall q b,List.In q YtO ->floor_ok q=true ->(forall y,reached Ybf z q y ->calm y q b) ->settled Ybf z witness_rate YlQS q b).
{ intros q b In Fl Calm;pose proof(proj1(List.forallb_forall _ _)YlQe q In)as Y;cbv beta in Y;destruct(row_quote q)as[n|]eqn:Qq;[|discriminate Y];apply N.leb_le in Y.
refine(Yl66 Ybf z witness_rate YlQS q n b(YlS _ _ _ _ _ _ _ Rz(Quote q n Qq))Fl _ Calm).
exact(N.le_trans n YlQd YlQS Y YlQf). }
pose proof(path_mapped _ _ _ _ M Rz)as Mz.
intros f ps body rt n L Sp;destruct(quick_cases f n Sp)as[(-> & ->)|[(-> & ->)|(-> & ->)]].
+assert(D1:coded(strlit "idx_start_storage")=Some(Yh guestFn_idx_start_storage))by(vm_compute;reflexivity).
rewrite(Yl4I _ _ _ _ L)in D1;injection D1 as ->.
assert(I:List.In(Yh guestFn_idx_start_storage)YtO)by(left;reflexivity).
refine(Body _ _ I ltac:(vm_compute;reflexivity)_);intros y Ry;exact(index_at_entry y(path_mapped _ _ _ _ Mz Ry)(Entries sys z Root At _ y I Ry)).
+assert(D1:coded(strlit "add_storage_write")=Some(Yh guestFn_add_storage_write))by(vm_compute;reflexivity).
rewrite(Yl4I _ _ _ _ L)in D1;injection D1 as ->.
assert(I:List.In(Yh guestFn_add_storage_write)YtO)by(right;left;reflexivity).
refine(Body _ _ I ltac:(vm_compute;reflexivity)_);intros y Ry;exact(add_at_entry _ z y M Rz Ry(Entries sys z Root At _ y I Ry)).
+assert(D1:coded(strlit "remove_storage_write")=Some(Yh guestFn_remove_storage_write))by(vm_compute;reflexivity).
rewrite(Yl4I _ _ _ _ L)in D1;injection D1 as ->.
assert(I:List.In(Yh guestFn_remove_storage_write)YtO)by(right;right;left;reflexivity).
refine(Body _ _ I ltac:(vm_compute;reflexivity)_);intros y Ry;exact(remove_at_entry _ z y M Rz Ry(Entries sys z Root At _ y I Ry)).
Qed.
End Facts.
  Definition low_scan_byte:N:=Eval vm_compute in(YA outer_loop+(economical_price+row_cost low_price 1747626))/120+1.
Print low_scan_byte.
Lemma low_unit:YA outer_loop+(economical_price+row_cost low_price 1747626)<=low_scan_byte*120.
Proof. vm_compute;discriminate. Qed.
Lemma low_affine n:YlQW(economical_price+row_cost low_price 1747626)n<=scan_base+low_scan_byte*(120*n).
Proof.
pose proof(N.mul_le_mono_r _ _ n low_unit)as H.
change scan_base with(YlQW 0 0).
rewrite N.mul_assoc;unfold YlQW;rewrite N.mul_0_r.
revert H;generalize((YA outer_loop+(economical_price+row_cost low_price 1747626))*n).
generalize(low_scan_byte*120*n);intros;lia.
Qed.
Theorem tail_from_low {F} C(sys z:state 64 F)d:mapped z ->has_heap z ->joint_counts z ->outer_delta sys z ->room sys<=room z+d ->Ybt C Ybf z Yg6 economical_price ->normal_paid C Ybf z Yg6 low_price ->YdR C z Ybf(scan_base+low_scan_byte*d).
Proof.
intros M H(tx&out&m&Ts&Slot&Cell&Le&All) (tx' &out' &m' &Ts' &Slot' &Cell' &Bound)D Pay Back.
rewrite Ts in Ts';injection Ts' as<-.
destruct Slot' as(_&X);rewrite(proj2 Slot)in X;injection X as<-.
destruct Cell' as(_&Y);rewrite(proj2 Cell)in Y;injection Y as<-.
refine(YWJ C z _ _ _(tail_rows C z(economical_price+row_cost low_price 1747626)tx out m M H(YlQZ C economical_price Ybf z low_price 1747626 Pay Back _)Ts Slot Cell)_).
- intros st At;destruct(All st At(N.le_0_l _))as(ptr&a&P&Sd&Sum).
exists ptr,a;split;[exact P|split;[exact Sd|lia]].
- eapply N.le_trans;[apply low_affine|apply N.add_le_mono_l,N.mul_le_mono_l;lia].
Qed.
End Qdgl.
Module Qdgm.
Import QSw Qcn3 Q8k Qcn2 Qla Qcn4 QmO QlT QA2 QR3 Qtx QH0 QfA Q7a QGg QGs QqO Qti Qcnd Qcne QFF Qq5 QVQ QJ9 QtP.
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
Import Qag QBZ.
Import QUQ QWk.
Import QdO QEc.
Import Qb9 QbR QpH QQj QWc QPv QKQ QmH QBj QlO QVm QUK QBs QqH Qlq QAW QV2 Qa9.
Import QKs QTs.
Import Qas QVt QeN Qan QH9 Qht Qai QGa QaR QG Qtz Qat QaT Qae QWD QN QT Qaf QJ QaQ Qcv QbU Qap QY Qab Qef QSw Qcn3 Q8k Qcn2 Qla Qcn4 QmO QlT QA2 QR3 Qtx QH0 QfA Q7a QGg QGs QqO Qti Qcnd Qcne QFF Qq5 QtP QVQ QJ9.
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
Import Qb9 Qas QeN QT Qan QH9 Qht Qai QJ QbR Qab QpH QqH QPv QBj QGa QQj QKQ QBs Qlq QN Qat QG QAW Qtz Qcv QbU Qae QG2 QHj Qyp QaX.
Import extra.
Import QWc QmH QlO QVm QUK QV2 Qa9 QKs QBZ QdO.
Import QEc QUQ QTs QWk QVt QaT QVg Qsj Qhv QqH Qag Qaf QY Qab Qae Qat Qlq QH1 QEL Qcox Q7Z QWD QKQ QCD QaR QUM.
Open Scope N_scope.
Local Opaque Yi guestAst evaluate.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Local Definition sourceBase:N:=2701131776.
  Import Qtz QeN QdgX Qo3 Qcnv QdJ8 Qcv.
Local Abbreviation body:=(Yh guestFn_process_unchecked_system_transaction).
  Import QdgT QdgU.
Theorem system_directory input ctxt s0 fuel(sys out en b first_head z:S)packet bs pl rows n bo arr lower:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock fuel s0 in base_addr start=n2w sourceBase ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->reached QG.entry_call start Yaq out ->reached Yaq out body sys ->reached body sys YaY en ->reached YaY en Ybb b ->Yj b=Yj en ->reached Ybb b(While outer_guard YbX)first_head ->Yj first_head=Yj b ->evaluate(While outer_guard YbX,first_head)=(None,z) ->lower<=clock z ->reached Ybb b Ybf z ->Y8b start sys out en packet bs pl rows n bo arr ->exists tx msg fence first h0 outer sources,Yhu z tx h0 outer sources/\ (exists owns,Y7 z bs tx msg fence first owns) /\ forall q y,List.In q YtO ->reached Ybf z q y ->lower<=clock y ->YSf y.
Proof.
intros D start Base U P Root To ToEn Build Frame Visit Entry1 Loop Time Site(tx&log&buf&cell&dir&floor&stop&msg&fence&first&nib&tailfin&prev&v&Facts).
cbv zeta in Facts.
destruct Facts as(Cache0&KeyDir&DirBuf&Ord&Low&PL&BO&BOend&Msg&KB&NB&L&F&I&Before&Hi&Align&BoArr88&ArrBuf&ArrFloor&Order&TxPacket&PacketStop&Entry&Bands&Cache&SourcePub&Limits&Published&Iterator&OldCache&Move&Limit&Old&PLName&FitPacket&Key&InputOrder&Sponge&DirFloor&Words&Builder).
destruct(Builder b Build Frame)as(Rb&Fields&initialX&Cb&Warm&Pair&Origin&Index&Workspace&Input).
pose proof(reached_trans _ _ _ _ _ _ Root To)as RootSys.
pose proof(reached_trans _ _ _ _ _ _ To ToEn)as Sys.
pose proof(YN _ _(evaluate_decls_functions _ guestAst s0 D:code start=Yi)_ _ RootSys)as Code.
assert(Small:88<=w2n bs)by(change(w2n YG)with 2701132496 in Sponge;lia).
pose proof Cache0 as(hpS&world&q0&_&WorkS& (NameS&_) &_).
pose proof Entry as(ws&item&_&Place&LiveEntry&_).
assert(Work:Ya1 start ws).
{ pose proof LiveEntry as(_&_&_&_&_&KeyW&_).
rewrite(proj2(Yaf _ _(proj1 decoder_keeps_ws)body sys _ _ Code ltac:(vm_compute;reflexivity)ToEn)),NameS in KeyW.
injection KeyW as<-;exact WorkS. }
assert(G:globals b=globals en)by exact(f_equal(@globals 64 HostMemory.HostMemory)Frame).
assert(Stable:YbA b msg).
{ pose proof(Yti en b dir(w2n tx)Frame(proj1 Limits))as(h&parts&records&zones& (H&_) &_&Reads).
pose proof Input as((h1&os&fs&ws1&_&_&_&_&TxEnd&Fence&_) &_).
intros hp index Ptr Nm Ri a len Seg.
unfold Yn in Ptr,H;rewrite H in Ptr;injection Ptr as<-.
pose proof(Reads index Nm Ri a len Seg)as End;split;[left;lia|].
intros warm r p k WarmRows In R Piece;left.
pose proof(Yxf b msg warm WarmRows(proj1 Warm)(proj2 Warm)r In).
pose proof(Ymk b _ r p k R Piece);lia. }
pose proof(YdV b _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Input)as Tabs.
set(Q:=fun(_:word 64)(_:N)=>False).
assert(Limit0:Ydp b dir(Ymo Q)).
{ pose proof Tabs as(_&hp1&parts&records&zones&_&_&_&_&Cat&_).
exact(Ys9 b hp1 dir parts records zones Q Cat(fun c l(J:Q c l)=>match J with end)). }
destruct(YIs item(w2n packet+96)tailfin en bs pl rows n bo arr tx log buf msg fence first Iterator)as(seed&Seed).
pose proof(YLB sys tailfin en b prev v bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first _ initialX seed item ws Q(fun p k(J:Q p k)=>match J with end)Limit0(fun _ _ _ _ _ _ _ _ p0 k0(J:Q p0 k0)=>match J with end)Seed Frame LiveEntry SourcePub(proj1(Bands ws item LiveEntry))ltac:(lia)ltac:(lia)ltac:(lia)TxPacket(proj1 Cache)Limits OldCache Move Cb Pair Origin Limit Old Fields Index Workspace Input)as Init.
destruct(site_storage_finished input ctxt s0 fuel out en b first_head z bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first lower nib ws item tailfin seed Q D Base Root Sys Build KeyDir DirBuf Ord Low PL BO BOend Msg Init ltac:(now rewrite G)ltac:(now rewrite G)L F I Before Hi Align Stable U P Time Cb Rb BoArr88 ArrBuf ArrFloor Order Work Warm Frame Entry Bands Cache LiveEntry SourcePub Limits ltac:(lia)Published Seed PLName FitPacket Visit Entry1 Loop Site InputOrder Sponge DirFloor Words(fun _ _ J=>match J with end) (fun _ _ _ _ J _=>match J with end) (fun _ _ _ _ _ J=>match J with end) (fun _ _ J=>match J with end))as(h0&outer&sources&Dir0&Rt&All).
exists tx,msg,fence,first,h0,outer,sources;split;[exact Dir0|split;[eexists;exact Rt|exact All]].
Qed.
End Qdgm.
Module Qdgn.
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
Import QT QJ QbY QQ Qai Qdc QY QG.
Import alignment.
Import QPM QaP QaI QaX QWA QaM.
Import words alignment.
Import SourceSemantics.
Import QaI QbY Qh5 Qas QET QaM QG QT QJ QQ QbU Qaf Qai Qow QOD QaQ Qcy Qha Qef QhA Qkb QY QzZ QaH Qab Qah Qaw Qap QfF.
Import finite_map alist.
Import QT Qqh QQ Qai Qaf QJ Qat QG.
Import HostMemory.
Import Qa9 QaQ Qab QvP Qh5 QyK Qaf QaM QQ QbF QJ QG QUY Qsj QQu QA2 QmO QpH QlT Qq2 Qyj Qq5 Qaw Qah Qti QmH QY QRP QGg QFF QaI QqH QGs QH1 QEL QEQ Q7Z QUM QCD QeN QaT Qat Q3Y Qso Q3l QdIm QBf QdIw Q7s QcJ Qhv Qai QbL QbU QsZ QPV QdJ8 QdJB QdJC QdJD.
Import Basic Ast HostMemory.
Import QT QG QQ QJ QY Qah Qaw Qcy Qb6 Qai Qem QaI QbL QeN Qcl Qcn Qfl QrC Qso Qwq QsZ QPV QdJE.
Import panSem.
Import panProps.
Import QT QQ QbM.
Import list.
Import Qsx QoT Qhj Qem QJ QY QeQ Qg2 QaP Qm0.
Import Classical.
Import Qsy Qaso QaM QeN Qcg QXS QbU QdPw.
Import Qcl Qcn Qfl IRBackCapBuilderShift QcR Qej.
Import Qab Qaf QdPy QdQ9 QdPx QdPz QdJF QdJE QdJC QdJB QdJ8 QdJD QrC QsZ Qcn Qcl Qej QcR QdQA QdTl QXS QdTm QdgT QdgU Qdgm QdgZ.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Local Abbreviation sys_body:=(Yh guestFn_process_unchecked_system_transaction).
  Section At.
Variables(input:InputBlob)(ctxt:list(stcname*struct_info))(s0:S)(k lower:N).
Let start:=set_clock k s0.
Hypothesis D:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0.
Hypothesis U:YC QG.entry_call start(lower+1).
Hypothesis P:YB QG.entry_call start(lower+1).
Hypothesis Seeds:YbI start(lower+1).
Hypothesis Txs:Yfe start(lower+1+1).
Let M:mapped start:=conj(evaluate_decls_functions _ guestAst s0 D)(YQ guestAst _ s0 D).
Theorem outer_entries sys0(z:S):reached QG.entry_call start sys_body sys0 ->reached sys_body sys0 Ybf z ->forall q y,List.In q YtO ->reached Ybf z q y ->lower+1+1<=clock y ->YSf y.
Proof.
intros Root0 At q y Q Ry Ty.
assert(Time:lower+1+1<=clock z)by(pose proof(Yas _ _ _ _ Ry);lia).
pose proof(Yaa _ _ _ D)as Base.
destruct(Ykve sys0 z(YN _ _(proj1 M)_ _ Root0)At)as(inc&b&fh&z1&Route&Build&Frame&Visit&Entry&Loop&Tail& ->).
pose proof(evaluate_clock _ _ _ _ Loop)as T1;pose proof(Yas _ _ _ _ Visit)as T2;pose proof(Yas _ _ _ _ Build)as T3.
destruct(YkPY input ctxt s0 k lower inc D U P Seeds Txs(reached_trans _ _ _ _ _ _ Root0 Route)ltac:(lia))as(sys&out&packet&bs&pl&rows&n&bo&arr&Root&To&Seen&Facts).
assert(ToEn:reached sys_body sys YaY inc).
{ rewrite system_incorporate_shape in Seen;eapply reached_child;[exact Seen|apply seq_left_run]. }
destruct(Qdgm.system_directory input ctxt s0 k sys out inc b fh z1 packet bs pl rows n bo arr(lower+1)D Base U P Root To ToEn Build Frame Visit Entry Loop ltac:(lia)Tail Facts)as(tx&msg&fence&first&h0&outer&sources&Dir& (owns&Tabs) &All).
exact(All q y Q Ry ltac:(lia)).
Qed.
End At.
Theorem system_entries:covered_starts(fun _ _ s0 k=>forall sys,reached QG.entry_call(set_clock k s0)sys_body sys ->forall z,reached sys_body sys Ybf z ->forall q y,List.In q YtO ->reached Ybf z q y ->YSf y).
Proof.
refine(Ya8 _ _ _(Yab _ _ Ye5(Yab _ _(Yi9 2 _ Ycn)(Yi9 2 _ Yei)))).
intros input ctxt s0 k(D&Facts&Meter&Runs&_)sys Root.
unfold start_setup in D;unfold Yef in Facts;cbv zeta in Facts;destruct Facts as(M&Sites&_).
pose proof(Yaa _ _ _ D)as B.
destruct(Yfa(set_clock(k+2)s0)M B(Yfb _(proj1 M)Sites))as(U&P).
destruct(Ycd _ _ _ U P)as(U1&P1).
assert(Seeds:YbI(set_clock(k+2)s0)(0+1)).
{ destruct(proj2 Meter 0 U1 P1)as((_&Facts) &_);destruct(Facts(N.le_0_l _))as((Seeds&_) &_).
intros h G;exact(Seeds h ltac:(lia)). }
destruct(Runs 0(N.le_0_l _)U1 P1)as(Txs&_).
intros z At q y Q Ry.
exact(entry_facts_clock 2 y(outer_entries input ctxt s0(k+2)0 D U1 P1 Seeds Txs(Ycw 2 sys)(Ycw 2 z) (Yg3 2 _ _ _ _ Root)(Yg3 2 _ _ _ _ At)q(Ycw 2 y)Q(Yg3 2 _ _ _ _ Ry)(N.le_add_l _ _))).
Qed.
Check Ycn. Check Yei.
End Qdgn.
Module Qdgo.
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
Import QT QQ QN QbM.
Open Scope N_scope.
Import extra.
Import SourceSemantics.
Import list.
Import Qsx QoT Qhj Qem Qet QJ QeQ Qg2 QaP Qm0 Qcz.
Import Classical.
Import Qcg.
Open Scope N_scope.
Import QAf.
Import List.
Import ListNotations.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QzV ProtectedGlobal Qet QdVb QHT Q83.
Section Gaps.
Context {F:Type}.
Definition gap(p:prog 64):=forall(s t:state 64 F)r,mapped s->has_heap s->evaluate(p,s)=(r,t)->settles r=true->room t=room s \/room t+32<=room s.
Lemma gap_dec key sh e q:gap q->gap(Dec key sh e q).
Proof.
intros Q s t r M H E S;rewrite evaluate_eqn in E;cbn[evaluate_body]in E.
destruct(eval s e)as[v|];[|injection E as<- <-;discriminate S].
destruct(bool_decide _);[|injection E as<- <-;discriminate S].
destruct(evaluate(q,_))as[o z]eqn:B;injection E as<- <-;match type of B with evaluate(_,?en)=_=>exact(Q en z o M H B S)end.
Qed.
Local Abbreviation key:=(strlit "heap_ptr").
Lemma same {s t:state 64 F}:FLOOKUP(globals t)key=FLOOKUP(globals s)key ->room t=room s/\(has_heap s->has_heap t).
Proof.
intros A;split;[unfold room,YoG;rewrite A;reflexivity|].
intros(low&hp&E&H);exists low,hp;rewrite A;auto.
Qed.
Lemma gap_seq p q:globals_check key(routine_keeps_global key 8)p=true ->gap q ->gap(Seq p q).
Proof.
intros O Q s t r M H E S;rewrite evaluate_eqn in E;cbn[evaluate_body]in E;rewrite fix_clock_evaluate in E.
destruct(evaluate(p,s))as[a u]eqn:L.
destruct(@same s u(globals_check_sound key _(Yuj key 8)p O s u _(proj1 M)L))as[A B].
destruct a;[injection E as<- <-;auto|].
rewrite<-A;exact(Q u t r(YI _ _ _ _ L M)(B H)E S).
Qed.
Lemma gap_bind x sh f args q:routine_keeps_global key 8 f=true->gap q->gap(DecCall x sh f args q).
Proof.
intros P Q s t r M H E S;rewrite evaluate_eqn in E;cbn[evaluate_body]in E.
destruct(extra.OPT_MMAP _ _)as[vs|]eqn:Args;[|injection E as<- <-;discriminate S].
destruct(lookup_code _ _ _)as[[body[ls rt]]|]eqn:L;[|injection E as<- <-;discriminate S].
destruct(clock s=?0)eqn:Z;[injection E as<- <-;discriminate S|];rewrite ?fix_clock_evaluate in E;apply N.eqb_neq in Z.
destruct(evaluate(body,_))as[o z]eqn:B;destruct o as[[]|];try(injection E as<- <-;discriminate S).
destruct(andb _ _);[|injection E as<- <-;discriminate S].
rewrite(proj1 M)in L.
destruct(@same s z(Yuj key 8 f P vs body ls rt L(set_locals ls(dec_clock s))z _(proj1 M)B))as[A Y].
match type of E with context[evaluate(q,?en)]=>destruct(evaluate(q,en))as[o y]eqn:Qe;injection E as<- <-;pose proof(Q en y o(YI _ _ _ _ B M)(Y H)Qe S)as X;change(room en)with(room z)in X;rewrite<-A;exact X end.
Qed.
Theorem YlQg:gap(Yh guestFn_idx_start_storage).
Proof.
apply gap_dec;do 3(apply gap_seq;[vm_compute;reflexivity|]).
apply gap_bind;[vm_compute;reflexivity|].
apply gap_seq;[vm_compute;reflexivity|].
change(gap(Yq7 true));intros s t r M H E S;right;exact(proj1(Yl6X s t r M H E S)).
Qed.
End Gaps.
End Qdgo.
Module Qdgp.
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
Import QG Qgr QN QT QJ QbY QwD QpE Qhj Qa3 QaH.
Import FrameIterationWork Qsy Qa2 Qem.
Import Qcl Qcn Qfl Qj2 Qyl QaP QbM.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst panSem.evaluate evaluate_decls.
Import Qys QzH Qwh QJ.
Local Abbreviation replay:=(Yh guestFn_compute_state_root).
Import QyO QzQ Qzt Qwh Qzw Qff Qdck Qdcm.
Import ListNotations.
Open Scope hol_string_scope.
Definition limb_set:=(strlit "htab_set",QdVR.YJ9)::Qwc.YkdY.
Lemma limb_set_ok:YYE limb_set.
Proof.
refine(YL3 _ _ _ _ _ _ Qwc.YkdZ QdXh.set_declared _).
unfold YjL,covered_starts;intros;apply Ydr,QdVR.YWs.
Qed.
  Definition ws_prices:=paid_table(over limb_set)funded_prices Qwc.Ykda.
Definition ws_layers:=Eval vm_compute in match ws_prices with Some l=>l|None=>[]end.
Lemma ws_checked:ws_prices=Some ws_layers.
Proof. vm_compute;reflexivity. Qed.
Theorem ws_environment:covered_starts(fun _ _ s0 k=>YcM witness_rate QG.entry_call(set_clock k s0) (Ybh ws_layers)).
Proof.
refine(Ya8 _ _ _(Yab _ _ limb_set_ok funded_environment)).
intros input ctxt s0 k(E&R).
exact(Y53 witness_rate _ _ _ Qwc.Ykda E _ _ R ws_checked).
Qed.
End Qdgp.
Module Qdgq.
Import Base Classical.
Import words alignment.
Import lemmas.
Import finite_map.
Import asm.
Import panLang.
Import panSem panProps.
Import SourceSemantics.
Import Qao Qay.
Import string.
Import mlstring.
Import Ast.
Import Qao Qay QT.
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
Import Qao Qay Qbx FrameIterationWork QJ QbM.
Import QaM QkT Qds QeC Qhc Qfo QmY Q7h Qkw QmX QjS Qfl.
Import list.
Import finite_map.
Import SourceSemantics.
Import Qjq Qcg Qvu.
Open Scope N_scope.
Import QbM QdKt Qgc QDY QAf.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst source_work.
Import Qdgp Qdck QhT QCZ QjS.
  Definition leaf_given:=[(strlit "trie_lookup",QI1.trie_lookup_price);(strlit "ws_account_leaf",QdUF.leaf_fee)].
Definition leaf_chain:=List.map strlit["ws_get_account_optional";"ws_storage_root_of"].
Definition leaf_rows:=List.fold_left(Ykdm leaf_given)leaf_chain(YBM leaf_given).
Definition rest_quote:=Qff.paid_quote(YaI leaf_rows)ws_layers read_rest.
Lemma leaf_holds {F} root(start:state 64 F):List.Forall(YaW root start)leaf_given.
Proof.
assert(T:List.Forall(YaW root start)QdUF.trie_given).
{ constructor;[refine(YdK _ _ "trie_lookup" _ _ _(Ydr _ _ _ _(QI1.trie_lookup_work F)));vm_compute;reflexivity|constructor]. }
constructor;[exact(List.Forall_inv T)|constructor;[|constructor]].
intros ps p sh D.
exact(YPk root start QdUF.trie_given(YBM QdUF.trie_given)(strlit "ws_account_leaf") (YMa root start QdUF.trie_given T)_ ps p sh QdUF.leaf_fee D QdUF.leaf_checked).
Qed.
Lemma leaf_env {F} root(start:state 64 F):Yhi root start(YaI leaf_rows).
Proof.
pose proof(leaf_holds root start)as G.
exact(YPk root start leaf_given _ _(YPk root start leaf_given _ _(YMa root start leaf_given G))).
Qed.
Definition read_flat:=(Yrk leaf_rows(Yh guestFn_ws_storage_root_of),YaI Yma(strlit "memeq"),rest_quote).
Definition read_price C:option N:=match read_flat with(Some a,Some n,Some m)=>let b:=N.max(YA read_rest+(n+100))(m-56*C)in Some(YA YQS+(a+b))|_=>None end.
Definition pre_name:=strlit "get_pre_tx_storage".
Definition read_name:=strlit "ws_get_storage".
Definition low_rate C f:option N:=if bool_decide(f=read_name)then read_price C else None.
Definition pre_price C:option N:=paid_quote C(Yrk Yma)(YaI Yma)(low_rate C)no_mark 60(Yh guestFn_get_pre_tx_storage).
Definition top_rate C f:option N:=if bool_decide(f=pre_name)then pre_price C else low_rate C f.
Definition start_name:=strlit "idx_start_storage".
Definition start_price C:option N:=paid_quote C(Yrk Yma)(YaI Yma)(top_rate C)no_mark 60(Yh guestFn_idx_start_storage).
Definition full_rate C f:option N:=if bool_decide(f=start_name)then start_price C else top_rate C f.
Definition entry_rate C:option N:=paid_quote C(Yrk Yma)(YaI Yma)(full_rate C)no_mark 60 Yg6.
Local Opaque YoX sharp_rows Yea paid_quote YaI Yma leaf_rows.
Section Entry.
Context {F:Type}(root:prog 64)(start:state 64 F)(C:N).
Hypothesis Rc:witness_rate<=C.
Hypothesis Env:Qff.YcM witness_rate root start(Qff.Ybh ws_layers).
Hypothesis Dec:YaW root start YYI.
Lemma entry_env:Yhi root start(YaI Yma).
Proof. exact(YkgD root start[YYI](List.Forall_cons _ Dec(List.Forall_nil _))). Qed.
Lemma no_marked p:forall q j,List.In(q,j)(marked_regions no_mark p) ->Ybt C root start q j.
Proof. intros q j In;destruct(no_regions _ _ _ In). Qed.
Lemma some_eq(a b:N):Some a=Some b ->a=b.
Proof. intros[=];assumption. Qed.
Lemma read_price_ok n:read_price C=Some n ->Ybt C root start YQS n.
Proof.
intro Q;unfold read_price in Q;destruct read_flat as[[[a|] [m|]] [r|]]eqn:Fl;try discriminate Q;unfold read_flat in Fl;cbv zeta in Q;apply some_eq in Q;subst n.
apply pair_equal_spec in Fl as(Fl&Q3);apply pair_equal_spec in Fl as(Q1&Q2).
refine(QdWq.read_paid root start C a m r _(YTh root start leaf_rows(leaf_env root start)_ _ Q1)_ _ _(N.le_max_l _ _));[| |match goal with|-_<=N.max ?x ?y+_=>pose proof(N.le_max_r x y);generalize dependent(N.max x y);intros;lia end].
exact(entry_env _ _ _ _ _ QrN.YhwR Q2).
intros s R M H;refine(YGH witness_rate C s read_rest r Rc _ M H _);[vm_compute;reflexivity|].
exact(Qff.paid_quote_ok _ _ _ _ _ _ _(leaf_env root start)Env Q3 s R M H).
Qed.
Lemma code_paid(f:string)p n:code_of f p ->Ybt C root start p n ->forall ps body rt,FLOOKUP Yi(strlit f)=Some(ps,(body,rt)) ->Ybt C root start body n.
Proof. intros D P ps body rt L;unfold code_of in D;rewrite L in D;cbn in D;injection D as ->;exact P. Qed.
Lemma read_code:code_of "ws_get_storage"YQS. Proof. vm_compute;reflexivity. Qed.
Lemma pre_code:code_of "get_pre_tx_storage"(Yh guestFn_get_pre_tx_storage). Proof. vm_compute;reflexivity. Qed.
Lemma start_code:code_of "idx_start_storage"(Yh guestFn_idx_start_storage). Proof. vm_compute;reflexivity. Qed.
Definition rate_valid(rate:mlstring ->option N):=forall f ps body rt n,FLOOKUP Yi f=Some(ps,(body,rt)) ->rate f=Some n ->Ybt C root start body n.
Lemma quoted rate p n:rate_valid rate ->paid_quote C(Yrk Yma)(YaI Yma)rate no_mark 60 p=Some n ->Ybt C root start p n.
Proof. intros R Q;exact(paid_quote_ok C(Yrk Yma)(YaI Yma)rate no_mark root start(YTh root start Yma entry_env)entry_env R 60 p n(no_marked p)Q). Qed.
Lemma low_valid:rate_valid(low_rate C).
Proof.
intros f ps body rt n D Q;unfold low_rate in Q;destruct(bool_decide _)eqn:E;[|discriminate Q];apply bool_decide_spec in E;subst f.
exact(code_paid _ _ _ read_code(read_price_ok n Q)_ _ _ D).
Qed.
Lemma top_valid:rate_valid(top_rate C).
Proof.
intros f ps body rt n D Q;unfold top_rate in Q;destruct(bool_decide _)eqn:E;[|exact(low_valid f ps body rt n D Q)];apply bool_decide_spec in E;subst f.
exact(code_paid _ _ _ pre_code(quoted _ _ _ low_valid Q)_ _ _ D).
Qed.
Lemma full_valid:rate_valid(full_rate C).
Proof.
intros f ps body rt n D Q;unfold full_rate in Q;destruct(bool_decide _)eqn:E;[|exact(top_valid f ps body rt n D Q)];apply bool_decide_spec in E;subst f.
exact(code_paid _ _ _ start_code(quoted _ _ _ top_valid Q)_ _ _ D).
Qed.
Theorem entry_rate_ok n:entry_rate C=Some n ->Ybt C root start Yg6 n.
Proof. intro Q;exact(quoted _ _ _ full_valid Q). Qed.
End Entry.
End Qdgq.
Module Qdgr.
Import Base Classical.
Import words alignment.
Import lemmas.
Import finite_map.
Import asm.
Import panLang.
Import panSem panProps.
Import SourceSemantics.
Import Qay.
Import string.
Import mlstring.
Import Ast.
Import Qay QT.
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
Import Qay Qbx FrameIterationWork QJ QbM.
Import QaM Qds QeC Qhc Qfo QmY Q7h Qkw QmX QjS Qfl.
Import list.
Import finite_map.
Import SourceSemantics.
Import Qcg Qvu.
Open Scope N_scope.
Import QbM QdKt Qgc QDY QAf.
Open Scope N_scope.
Import QhT Qdgq Qdgp Qdck.
Import IRPreSettled QdKr QeC Qfo Q7h.
Local Opaque evaluate Yi guestAst source_work.
  Definition stride_quote(p:prog 64):option N:=if floor_ok p then option_map rc(YHv trial_text changed 300 p[])else None.
Definition rate_part(p:prog 64):option N:=paid_quote witness_rate(Yrk Yma)(YaI Yma)(full_rate witness_rate)no_mark 60 p.
Definition row_quote(p:prog 64):option N:=smaller(rate_part p)(stride_quote p).
Definition row_open:list mlstring:=[strlit "idx_start_storage";strlit "add_storage_write";strlit "remove_storage_write";strlit "bal_ensure_account"].
Definition row_rows(f:mlstring):option N:=match full_rate witness_rate f with Some n=>Some n|None=>YaI Yma f end.
Local Opaque YoX sharp_rows Yea paid_quote YaI Yma full_rate YHv changed Yg6.
Section Row.
Context {F:Type}(root:prog 64)(start:state 64 F).
Hypothesis Dec:YaW root start YYI.
Hypothesis Env:Qff.YcM witness_rate root start(Qff.Ybh ws_layers).
Lemma stride_quote_ok p n:stride_quote p=Some n ->Ybt witness_rate root start p n.
Proof.
unfold stride_quote;destruct(floor_ok p)eqn:Fl;[|discriminate];destruct(YHv _ _ _ _ _)as[o|]eqn:B;[|discriminate];cbn[option_map];intros[= <-].
apply(Yri _ _ _ _ _ Fl),Ydr;intros s r t k M E Nt W;destruct(Ykg8 F)as(Nm&All).
exact(proj1(cost_sound(known(fst changed)(snd changed))_ 300 p s[]o(known_ok F(fst changed)(snd changed)Nm All)(Ykg0 F trial_text 300(fst changed)(snd changed)(trial_text_ok F)Nm All)M(knows_none F s)B r t k E Nt W)).
Qed.
Lemma row_quote_ok p n:row_quote p=Some n ->Ybt witness_rate root start p n.
Proof.
assert(A:forall m,rate_part p=Some m ->Ybt witness_rate root start p m)by(intros m Q;exact(quoted root start witness_rate Dec _ p m(full_valid root start witness_rate(N.le_refl _)Env Dec)Q)).
pose proof(stride_quote_ok p)as B;unfold row_quote;destruct(rate_part p)as[x|],(stride_quote p)as[y|];cbn[smaller];intros[= <-];[|exact(A _ eq_refl)|exact(B _ eq_refl)].
destruct(N.min_spec x y)as[[_ ->]|[_ ->]];[exact(A _ eq_refl)|exact(B _ eq_refl)].
Qed.
Lemma row_rows_ok f ps body rt n:FLOOKUP Yi f=Some(ps,(body,rt)) ->floor_ok body=true ->row_rows f=Some n ->Ybt witness_rate root start body n.
Proof.
intros D Fl Q;unfold row_rows in Q;destruct(full_rate witness_rate f)as[m|]eqn:R;[injection Q as<-;exact(full_valid root start witness_rate(N.le_refl _)Env Dec f ps body rt m D R)|].
exact(Yri _ _ _ _ _ Fl(entry_env root start Dec f ps body rt n D Q)).
Qed.
End Row.
Eval vm_compute in List.map row_quote QdgT.YtO.
End Qdgr.
Module Qdgs.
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
Import QT QN QbM.
Open Scope N_scope.
Import extra.
Import SourceSemantics.
Import list.
Import Qsx QoT Qhj Qem Qet QJ QeQ Qbq Qg2 QaP Qfs Qad Qm0 Qcz.
Import Classical.
Import Qcg.
Open Scope N_scope.
Import Qad QAf.
Import List.
Import ListNotations.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import ProtectedGlobal QdVb Q83.
Import QjR Qbq Qfs Qet Qad.
Import alignment.
  Lemma YlQh(p:word 64):aligned 3 p ->w2n p mod 8=0.
Proof. intro Al;apply aligned_iff in Al;exact Al. Qed.
Definition YlQi:=List.app Ybkz(List.map strlit["htab_set";"htab_get";"htab_new";"lst_new";"lst_push";"lst_upsert_idx";"bal_ensure_account"]).
Definition YlQj:=List.fold_left YrI YlQi YPq.
Lemma YlQk {F}(s:state 64 F):has_heap s ->YDl(globals s) ->exists m,room s=1+8*m.
Proof.
intros(low&hp&E&_&Le)(p&Ep&Al);rewrite E in Ep;injection Ep as<-.
assert(C:YoG(globals s)=w2n Yy-w2n hp).
{ unfold YoG;rewrite E;change((if w2n hp<=?w2n Yy then w2n Yy-w2n hp else 1+w2n Yy)=w2n Yy-w2n hp).
destruct(N.leb_spec(w2n hp)(w2n Yy));[reflexivity|lia]. }
unfold room;rewrite C.
pose proof(YlQh hp Al)as D.
exists((w2n Yy-w2n hp)/8);f_equal.
assert(X:w2n Yy=8*369098752)by(vm_compute;reflexivity);rewrite X in*.
pose proof(N.div_mod(w2n hp)8 ltac:(discriminate))as Y;rewrite D in Y.
replace(8*369098752-w2n hp)with(8*(369098752-w2n hp/8))by lia.
rewrite N.mul_comm,N.div_mul;lia.
Qed.
  End Qdgs.
Module Qdgt.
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
Import Qgr Qay QN QT QQ QJ QbY QwD QpE Qhj Qa3 QaH.
Import FrameIterationWork Qsy Qa2 Qem.
Import Qfl QaP QbM.
Import Qwb QJ QvJ Qff.
Import QjS Qjq QlB QeC FrameIterationWork.
Import QAt Qhf Qkw Qcg.
Import words.
Import lemmas.
Import asm.
Import Ast.
Import Qbe QT Qap QN QQ Qay Qa7 Qum Qbc QbM Qab.
Import Qds Qfo Qcg QEz QF2 QdbT QpU Qdc2.
Import QI1.
Import panSem.
Import panProps.
Import QT QQ QN QbM Qay.
Import extra.
Import SourceSemantics.
Import list.
Import Qsx QoT Qhj Qem QJ QeQ Qg2 QaP Qm0.
Import Classical.
Import Qcg QAf.
Import List.
Import words alignment.
Import QaP QeQ Qay QbM QT QN Qds QeC Qm0 QGO QFy Qhc QGt QQ Qfo Qcg Qvu QJ.
Import alist.
Import Qhf.
Import QpU QiA QhD Qgp Qcs QzL Qap QaX Qbp Qbu Qab QHs.
Import Qjc SiteTracker.
Import Basic.
Import Qem QeN.
Import finite_map alist.
Import alignment.
Import option.
Import SourceAllocation.
Import list rich_list.
Import Qjv QBv Qwa QT Qkz QeG Qa3 QaQ QQ QdH QFO QAv QAZ QfW Qee.
Import Lia.
Import pan_commonProps.
Import Ast HostMemory GasLimit.
Import QmN.
Import Challenge NatE Observations SourceSemantics SubmissionModel.
Import Qgr QeW QcJ QN QaH Qay.
Import QJ Qbc FrameIterationWork.
Import QaP Qzk Qfl Qa2 QjS Qjq Qdx Qcg Qff QlB.
Import QGP QeW Qff QKA QdbT.
Import Qdc2 QKB Qt1 Qhc QmY.
Import Base.
Import QN QT QQ Qds QeC Qhc Qfo QmY Qkw QnR Qrl Qqj.
Import Lia List.
Import Qds QA0 QCE QrN QDr Qrl QnR Qqj QBr Qt1 QiA QlQ QdcA.
Import QdcB QdcC.
Import Qay QbM Qbc QN QT QaP Qf0 QJ Qds Qhc QmY Qkw QjS Qfl QQ Qjq Qcg Qvu Qhf Qfo QeC.
Import FrameIterationWork Qab.
Import QlB.
Open Scope N_scope.
Open Scope hol_string_scope.
Import ListNotations.
Local Opaque evaluate Yi guestAst evaluate_decls source_work fixed fixed_rows sharp_rows known YbL walk awalk op_rows op_loops Yel YfW grow.
  Section Round.
Context {F:Type} (root:prog 64) (start:state 64 F).
Hypothesis Given:List.Forall(YaW root start)extras.
Hypothesis Pre:Yb2 lean_rate root start(Ydy pre_new).
Hypothesis Hot:YcM witness_rate root start(Qff.Ybh hot_layers).
Let skip:=[84;85;240;245].
Lemma mid_alive(s:state 64 F)a:List.In a paid_ranges ->reached root start dispatcher s ->mapped s ->has_heap s ->knows s[(strlit "op",a)] ->Ycl lean_rate s dispatcher mid_flat.
Proof.
intros Ia Site M H Kn.
destruct(YD4 _ _ _ a(YdT _ _ mid_checked)Ia)as(j&Q&Le).
exact(YiT _ _ _ _ _(YkZe _ _ _ _ _ root start(op_rows_hold root start extras Given) (op_loops_hold root start) (paid_hold root start Given Pre Hot) (mid_hold root start Given Pre Hot)200%nat _ _ _ s Q Site M H Kn)Le).
Qed.
End Round.
End Qdgt.
Module Qdgu.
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
Import Qgr Qay QN QT QJ QbY QwD QpE Qhj Qa3 QaH.
Import FrameIterationWork Qsy Qa2 Qem.
Import Qfl QaP QbM QY.
Import Qwb QJ QY QvJ Qff.
Import QjS QlB QeC FrameIterationWork.
Import QAt Qhf Qkw Qcg QhT.
Import words.
Import lemmas.
Import asm.
Import Ast.
Import Qbe QT Qap QN Qay Qa7 Qum QbM Qab.
Import QhT QIm Qsp.
Import Qds Qfo Qcg QEz QF2 QdbT QpU.
Import QI1.
Import panSem.
Import panProps.
Import QT QN QbM Qay.
Import extra.
Import SourceSemantics.
Import list.
Import Qsx QoT Qhj Qem QJ QY QeQ Qg2 QaP Qm0.
Import Classical.
Import Qcg QAf.
Import List.
Import words alignment.
Import QaP QeQ Qay QbM QT QN Qds QeC Qm0 QGO QFy Qhc QGt Qfo Qcg Qvu QJ QY.
Import alist.
Import Qhf.
Import QpU QiA QhD Qgp Qcs QzL Qap QaX Qbp Qbu Qab QHs.
Import Qjc SiteTracker.
Import Basic.
Import Qem QeN.
Import finite_map alist.
Import alignment.
Import option.
Import SourceAllocation.
Import list rich_list.
Import Qjv QBv Qwa QT Qkz QeG Qa3 QaQ QAa QdH QFO QAv QAZ QfW QyS Qee QCY.
Import Lia.
Import pan_commonProps.
Import Ast HostMemory GasLimit.
Import QmN.
Import Challenge NatE Observations SourceSemantics SubmissionModel.
Import Qgr Qhv QeW QcJ QkV QY QN QaH Qay.
Import QJ FrameIterationWork.
Import QaP Qzk Qfl Qa2 QjS Qdx Qcg Qff QlB.
Import QhT Qsp QGP QeW Qff QKA QdbT.
Import QKB Qt1 Qhc QmY.
Import Base.
Import QN QT Qds QeC Qhc Qfo QmY Qkw QnR Qrl Qqj.
Import Lia List.
Import Qds QA0 QCE QrN QDr Qrl QnR Qqj QBr Qt1 QiA QlQ QdcA.
Import QdcB.
Import QdcA QT3 QUT QWv QWP.
Import QiA QlQ QyD.
Import QdbT QdcG QdcH QdcI QM3 QlM Qca.
Import QdcP.
Import QrN Q8A.
Import IRBackCapDecoderItems Qab Q7t.
Import QaQ Q23 QAr QAT.
Import alist finite_map.
Import QdYX QnR Qqj Qbe.
Import QbIt Qbe QAT Q23 QdYX QJe.
Import Parameters.
Import HostMemory.
Import Qas QT QJ Qab Qnu QN QaT Qat QiA QlQ QM3 QVC QyD QnC Qhf QeC QdH.
Import QcK QAM QlM QdcQ QJe.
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
Import Qgr Qay QN QT QJ QbY QwD QpE Qhj Qa3 QaH.
Import FrameIterationWork Qsy Qa2 Qem.
Import Qfl QaP QbM QY.
Import Qwb QJ QY QvJ Qff.
Import QjS QlB QeC FrameIterationWork.
Import QAt Qhf Qkw Qcg QhT.
Import words.
Import lemmas.
Import asm.
Import Ast.
Import Qbe QT Qap QN Qay Qa7 Qum QbM Qab.
Import QhT QIm Qsp.
Import Qds Qfo Qcg QEz QF2 QdbT QpU.
Import QI1.
Import panSem.
Import panProps.
Import QT QN QbM Qay.
Import extra.
Import SourceSemantics.
Import list.
Import Qsx QoT Qhj Qem QJ QY QeQ Qg2 QaP Qm0.
Import Classical.
Import Qcg QAf.
Import List.
Import words alignment.
Import QaP QeQ Qay QbM QT QN Qds QeC Qm0 QGO QFy Qhc QGt Qfo Qcg Qvu QJ QY.
Import alist.
Import Qhf.
Import QpU QiA QhD Qgp Qcs QzL Qap QaX Qbp Qbu Qab QHs.
Import Qjc SiteTracker.
Import Basic.
Import Qem QeN.
Import finite_map alist.
Import alignment.
Import option.
Import SourceAllocation.
Import list rich_list.
Import Qjv QBv Qwa QT Qkz QeG Qa3 QaQ QAa QdH QFO QAv QAZ QfW QyS Qee QCY.
Import Lia.
Import pan_commonProps.
Import Ast HostMemory GasLimit.
Import QmN.
Import Challenge NatE Observations SourceSemantics SubmissionModel.
Import Qgr Qhv QeW QcJ QkV QY QN QaH Qay.
Import QJ FrameIterationWork.
Import QaP Qzk Qfl Qa2 QjS Qdx Qcg Qff QlB.
Import QhT Qsp QGP QeW Qff QKA QdbT.
Import QKB Qt1 Qhc QmY.
Import Base.
Import QN QT Qds QeC Qhc Qfo QmY Qkw QnR Qrl Qqj.
Import Lia List.
Import Qds QA0 QCE QrN QDr Qrl QnR Qqj QBr Qt1 QiA QlQ QdcA.
Import QdcB.
Import QdcA QT3 QUT QWv QWP.
Import QiA QlQ QyD.
Import QdbT QdcG QdcH QdcI QM3 QlM Qca.
Import QdcP QdcQ QdcR.
Open Scope N_scope.
Open Scope hol_string_scope.
Import ListNotations.
  Definition slab_table T X P:=fold_live lean_rate T X P 200 call_plan((gao,([top],slab_account_fee))::read_rows T X P).
Definition slab_set_table T X P:=fold_live lean_rate T X P 200 call_plan(List.app set_rows((gao,([top],slab_account_fee))::read_rows T X P)).
Definition slab_rows:list YbJ:=Eval vm_compute in(let T:=op_rows more_extras in let X:=op_loops in let P:=few_paid T X in let R:=slab_table T X P in let Q:=slab_set_table T X P in List.map(fun f=>(f,([],plain_fee(if List.existsb(Ydc f)set_ops then Q else R)f)))op_names).
Print slab_rows.
Lemma slab_checked:let T:=op_rows more_extras in let X:=op_loops in let P:=few_paid T X in let R:=slab_table T X P in let Q:=slab_set_table T X P in List.forallb(fun a:YbJ=>List.existsb(Ydc(fst a))op_names&&(match fst(snd a)with[]=>true|_=>false end&&has_row(if List.existsb(Ydc(fst a))set_ops then Q else R) (fst a) (snd(snd a))))slab_rows=true.
Proof. vm_cast_no_check(eq_refl true). Qed.
Local Opaque evaluate Yi guestAst source_work fixed fixed_rows sharp_rows known YbL walk awalk lwalk fold_live op_rows op_loops Yel YfW grow low_base low_mid low_high few_paid set_rows Yl6 ready_fee get_fee zero_fee test_fee witness_fee back_fee.
Section Under.
Context {F:Type} (root:prog 64) (start:state 64 F).
Hypothesis Given:List.Forall(YaW root start)more_extras.
Hypothesis Pre:Yb2 lean_rate root start(Ydy few_pre).
Hypothesis Hot:YcM witness_rate root start(Qff.Ybh hot_layers).
Local Abbreviation T:=(op_rows more_extras).
Local Abbreviation P:=(few_paid T op_loops).
Lemma slab_table_hold:slab_reads root start ->List.Forall(Ybs lean_rate root start) (slab_table T op_loops P).
Proof.
intro Rd;unfold slab_table;apply fold_live_ok;[exact(op_rows_hold root start more_extras Given)|apply op_loops_hold|exact(few_paid_hold root start Given Pre Hot)|].
constructor;[exact(slab_account_row root start Given Pre Hot Rd)|exact(read_rows_hold root start Given Pre Hot)].
Qed.
Lemma slab_set_table_hold:slab_reads root start ->Q7c.YkI root start ->List.Forall(Ybs lean_rate root start) (slab_set_table T op_loops P).
Proof.
intros Rd St;unfold slab_set_table;apply fold_live_ok;[exact(op_rows_hold root start more_extras Given)|apply op_loops_hold|exact(few_paid_hold root start Given Pre Hot)|].
apply List.Forall_app;split;[exact(set_rows_alive root start Given Pre Hot St)|].
constructor;[exact(slab_account_row root start Given Pre Hot Rd)|exact(read_rows_hold root start Given Pre Hot)].
Qed.
End Under.
Theorem slab_rows_alive {F} (root:prog 64) (start:state 64 F):List.Forall(YaW root start)more_extras ->Yb2 lean_rate root start(Ydy few_pre) ->YcM witness_rate root start(Qff.Ybh hot_layers) -> (forall f,List.In f op_names ->forall z,reached root start(bodyof f)z ->slab_reads(bodyof f)z) -> (forall f,List.In f set_ops ->forall z,reached root start(bodyof f)z ->Q7c.YkI(bodyof f)z) ->List.Forall(Ybs lean_rate root start)slab_rows.
Proof.
intros Given Pre Hot Rd St;apply List.Forall_forall;intros a Ia.
pose proof(proj1(List.forallb_forall _ _)slab_checked a Ia)as Q;cbv zeta beta in Q;apply andb_true_iff in Q as[Q1 Q];apply andb_true_iff in Q as[Q2 Q3].
destruct a as[f[l n]];cbn[fst snd]in*;destruct l;[|discriminate Q2].
apply List.existsb_exists in Q1 as(g&Ig&Eg);destruct(Yc8 f g)as[<-|];[|discriminate Eg].
intros ps body sh D s vs At M H Lo Sh Rg;cbn[fst snd]in*.
assert(Eb:body=bodyof f)by(unfold bodyof;rewrite D;reflexivity).
assert(Rs:slab_reads body s)by(rewrite Eb in At|- *;exact(Rd f Ig s At)).
assert(G2:List.Forall(YaW body s)more_extras)by(refine(List.Forall_impl _ _ Given);intros b G ps' p sh' D' x r t k Ax;exact(G ps' p sh' D' x r t k(reached_trans _ _ _ _ _ _ At Ax))).
assert(P2:Yb2 lean_rate body s(Ydy few_pre))by(intros ps' b sh' D' x vs' Ax;exact(Pre ps' b sh' D' x vs'(reached_trans _ _ _ _ _ _ At Ax))).
assert(H2:YcM witness_rate body s(Qff.Ybh hot_layers))by(intros f0 ps' b rt n0 D' Q;exact(YlS _ _ _ _ _ _ _ At(Hot f0 ps' b rt n0 D' Q))).
destruct(List.existsb(Ydc f)set_ops)eqn:K.
- assert(Ss:Q7c.YkI body s).
{ apply List.existsb_exists in K as(g&Ik&Ek);destruct(Yc8 f g)as[<-|];[|discriminate Ek].
rewrite Eb in At|- *;exact(St f Ik s At). }
exact(proj1(List.Forall_forall _ _)(slab_set_table_hold body s G2 P2 H2 Rs Ss)(f,([],n))(has_row_in _ _ _ Q3)ps body sh D s vs(reached_root _ _)M H Lo Sh Rg).
- exact(proj1(List.Forall_forall _ _)(slab_table_hold body s G2 P2 H2 Rs)(f,([],n))(has_row_in _ _ _ Q3)ps body sh D s vs(reached_root _ _)M H Lo Sh Rg).
Qed.
End Qdgu.
Module Qdgv.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import Qoa QCm QbYy QEF QbcH QKv QL7 QbYx QBV QZ QT QdX Qco Qaa Qap Qcf Qbl QbD Qfp QV1 QCM Qbo QtB Qql QQ QjM Qfx Qac Q3r Qaq QJ QbK QN Qak Qar.
Import Parameters.
Import SourceSemantics.
Import extra.
Import SourceSemantics Parameters.
Import alignment.
Import Ast.
Import lemmas.
Import Parameters SourceSemantics.
Import HostMemory.
Import QD9 QFd QEI QcWF QdNO.
Import QL7.
Import Qra Q18 QbK QcWC Qsv Q0m QgV QcRg QSI Q75 Q7n Q4t QcRZ QcRR QcTw QcTx.
Import QcW0 QWa QcN1 QcRe QcTz QcOs QcW1 QdMi QdMh QdMd QdMe QdMb QdMW QdMg QdMf QBV Q8U QcTy QcOg QcOt Q8j Q7K QyV QdMj QdMk QXZ Qyi QEF Q8V Qfp Qbo Q91 QcRM QcW2 Q1j QcW5 Q4P QpG Qa3 Qbp QaP QaH Qqv QrK QrJ QrB QrO QhK QgQ Qi4.
Import QuQ QrQ.
Import Qv9 Qvc.
Import FrameIterationWork QhV Qvk Qru QfI Qpn.
Import Qy3 QcOa Qzi Q0f QcK QdMo QdMr QdN0 QkQ QhE QdMl QdN8 QdNS QdNT QDQ Qkm QjJ Qe0 QtI.
Import Qhl QaT Q0Q QR6 QwK Qoa QHf QX7 QlZ Q09 Qfb.
Import QoQ QCm QWb QSf Qco Qa7 QcP QYI Qll QZX QZP QIF Qb1 Qap Q0B Q0A Qak QkF QZO QO0 QbYw Q0V Qas QZ QT Qaa Qcf QbD QaE QaV Qpf Qql QQ QbF QjM Qbu Qac QUq Qaq QJ Qab QYe QXG QZw QWj QyE QN QG Qar QiM Qat Q0b Q1l QC0 QQ0 Q1i QXf QTK QPE Q1o Q1n Q1m.
Import QLQ Qbl QaM SiteTracker QJg QOk Qsz QYH QXF QSU Qdl QKv QKi QCM QuM.
Import QSr QAO QKE QyF Qli.
Open Scope N_scope.
Import ListNotations.
Local Opaque evaluate guestAst Yi.
  Section Prefix.
Context {F:Type}(o:state 64 F)(bs tx msg fence first ev rec a:word 64).
Local Abbreviation Watch:=(fun x=>Ylt o x bs tx msg fence first ev rec a).
Hypotheses(Fr:YH ev)(Gap:w2n rec+104<=w2n ev)(Clear:Ye0 ev rec a) (Hand:Yfq ev rec a).
Context(P:state 64 F->Prop)(Move:forall x y,Ypn x y ev ->P x ->P y).
Local Abbreviation Q:=(fun x=>Watch x/\P x).
Local Abbreviation Live:=(fun x=>Q x/\Yad x ev/\YZ x).
Local Abbreviation Inv:=(fun x=>Live x/\record_words o x rec).
Theorem YlQl(e y:state 64 F)stmt r:Yjk Yns(effect_function YgSN 5)stmt=true ->mapped e -> (forall site f args,(Ydz Yh4 f=true \/f=strlit "is_account_alive") ->YJ site f args ->YcR stmt e Inv site f args) ->Inv e ->evaluate(stmt,e)=(r,y) ->YaX r ->Inv y.
Proof.
intros Check M Writers.
set(extra:=fun f=>bool_decide(f=strlit "is_account_alive")||bool_decide(f=strlit "charge_state_gas")).
refine(YgYN o bs tx msg fence first ev rec a Fr Gap Clear Hand P Move e y stmt YgSN extra Yns r Check _ M _ _).
- intros f B;unfold YgSN in B;apply andb_true_iff in B as[B Ne].
unfold YEm,cc_bnd in B;unfold extra;rewrite !orb_true_iff in*.
destruct B as[[[[[H|H]|H]|H]|H]|H];try tauto.
1,2:apply bool_decide_spec in H;subst f;right;left;vm_compute;reflexivity.
+apply bool_decide_spec in H;subst f;discriminate Ne.
- intros site f args[Wr|Ext]Here.
+exact(Writers site f args(or_introl Wr)Here).
+unfold extra in Ext;apply orb_true_iff in Ext as[A|C].
*apply bool_decide_spec in A;subst f;exact(Writers site _ args(or_intror eq_refl)Here).
*apply bool_decide_spec in C;subst f;intros x p ls rt r0 z At(Ix&W)En Body Flow.
split.
{ exact(setup_state_charge o bs tx msg fence first ev rec a Fr Gap Hand P Move _ e site args M Here x p ls rt r0 z At Ix En Body Flow). }
pose proof(path_mapped _ _ _ _ M At)as Mx.
pose proof(proj1(proj1(proj1(proj2(proj1(proj1 Ix))))))as Ev.
destruct En as(vs&_&Look&_).
pose proof(Yal _ _ _ _ _ _ _ _ _(proj1 Mx)QV1.charge_lookup Look)as ->.
destruct state_charge_writes_checked as(A&K&Fw).
pose proof(YHt(set_locals ls(dec_clock x))z ev _ _ r0(proj1 Mx)Ev A K Fw charge_cw Body)as Keep.
intros i I;rewrite<-(W i I);unfold Yl;apply Keep;intros j J Eq.
pose proof(record_low ev rec Gap i I)as Low.
pose proof(proj1(proj2 Fr))as Roof;change scratchEnd with 2965299200 in Roof.
rewrite Eq,Yq in Low by(change(dimword 64)with 18446744073709551616;cbn in J;intuition lia);lia.
- intros q Sp No;rewrite Sp in No;discriminate No.
Qed.
End Prefix.
Section TrackCache.
Context(cacheTag:YfQ).
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Theorem YlQm(h:S)(ev rec bs pl rows n bo arr tx log buf msg fence first ws kb:word 64)(X:word 64->N->Prop)op stmt pre r:let Layout:=fun x=>YcU cacheTag x bs pl rows n bo arr tx log buf msg fence first ws kb X in(op=241 \/op=242) ->Yjk Yns(effect_function YgSN 5)stmt=true ->(exists mark,stmt=before_mark mark(YeM op)) ->mapped h ->YH ev ->w2n rec+104<=w2n ev ->Qb1.YaE h ev rec ->w2n bs+80<=w2n log ->w2n log+YP<=w2n tx ->Yad h ev ->YZ h ->Layout h -> (forall site f args,(Ydz Yh4 f=true \/f=strlit "get_account" \/f=strlit "is_account_alive") ->YJ site f args -> (f=strlit "get_account" ->QKv.sender_site site=true) ->forall x p ls rt rv z,reached(YeM op)h site x ->YVn cacheTag h ev rec bs pl rows n bo arr tx log buf msg fence first ws kb X x ->YzJ x tx ->QJ.entry_call x f args p ls rt ->evaluate(p,set_locals ls(dec_clock x))=(rv,z) ->Yah rv ->YVn cacheTag h ev rec bs pl rows n bo arr tx log buf msg fence first ws kb X z/\QcP.account_snapshot x z bs tx/\YzJ z tx) ->YzJ h tx ->evaluate(stmt,h)=(r,pre) ->YaX r ->rjbL h ev rec pre/\Layout pre/\QcP.account_snapshot h pre bs tx/\Yl pre ev 88=Yl h ev 88/\YzJ pre tx.
Proof.
intros Layout Kind Check Cut M Fr Gap St Before After Buf Arena Seed Wr Lk0 Run Flow.
destruct(YiVj h ev rec 88 Fr Gap St eq_refl)as(K&Hand&Unt&Lev&Cell).
set(a:=(ev+n2w 88)%w)in*.
assert(Cls:Ye0 ev rec a).
{ refine(conj K(conj Unt(conj Lev _)));unfold a;split;intro Eq;apply Qa7.YdI in Eq;change(dimword 64)with 18446744073709551616 in*;lia. }
set(Tracked:=fun x=>(Layout x/\Yp3 h x ev) /\(QcP.account_snapshot h x bs tx/\YzJ x tx)).
assert(Move:forall x y,Ypn x y ev ->Tracked x ->Tracked y).
{ intros x y(Heap&_&Above) ((L&High) &Snap&Lk);split.
- split;[exact(YtI cacheTag x y bs pl rows n bo arr tx log buf msg fence first ws kb X Before After Heap L)|].
intros q B;exact(eq_trans(Above q B)(High q B)).
- destruct Heap as(Gl&Dom&Byte&Low).
split.
2:{ refine(Ykkk x y _ _ _ _ _ _ _ _ _ _ _ _(YHh cacheTag x _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ L)Lk _ Dom Byte Low).
intros g _;now rewrite Gl. }
exact(Ych h x y bs tx Snap(Y3W cacheTag bs pl rows n bo arr tx log buf msg fence first ws kb X x y L Dom Byte Low)). }
assert(Inv:((Ylt h pre bs tx msg fence first ev rec a/\Tracked pre) /\Yad pre ev/\YZ pre) /\ record_words h pre rec).
{ refine(YlQl h bs tx msg fence first ev rec a Fr Gap Cls Hand Tracked Move h pre stmt r Check M _ _ Run Flow).
- intros site f args Name Here x p ls rt rv z Visit0(((Watch&Ext&Snap&Lk) &BG) &Rec)Enter Body Good.
destruct Cut as(mark& ->).
destruct(Yg4 mark _ _ _ _ _ _ _ _(reached_root(YeM op)h)Visit0 Here)as(site0&Visit&Here0).
assert(No:f=strlit "get_account" ->sender_site site0=true)by(intros ->;destruct Name as[Nm|Nm];discriminate Nm).
assert(Nm3:Ydz Yh4 f=true \/f=strlit "get_account" \/f=strlit "is_account_alive")by tauto.
destruct(Wr site0 f args Nm3 Here0 No x p ls rt rv z Visit(conj(conj(conj Watch Ext)BG)Rec)Lk Enter Body Good)as((((Wz&ExtZ) &BGz) &RecZ) &Next&LkZ).
exact(conj(conj(conj Wz(conj ExtZ(conj(Ych h x z bs tx Snap Next)LkZ)))BGz)RecZ).
- split;[|intros i I;reflexivity].
split;[|exact(conj Buf Arena)].
split;[split;[intros own Own;exists own;auto|exact Cell]|].
split;[split;[exact Seed|intros q B;reflexivity]|exact(conj(Yjc h bs tx)Lk0)]. }
destruct Inv as((((_&Stack&_&Word) & (L&High) &Snap&Lk) &BG) &Record).
refine(conj(conj(conj Stack _)BG)(conj L(conj Snap(conj Word Lk)))).
intros q[[(i&I& ->)|Up]_];[apply Record;lia|exact(High q Up)].
Qed.
End TrackCache.
End Qdgv.
Module Qdgw.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics.
Import HostMemory.
Import SourceSemantics.
Import ffi.
Import Base.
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
Import Classical_Prop FunctionalExtensionality PropExtensionality.
Import list rich_list.
Import FunctionalExtensionality PropExtensionality.
Import List.
Import SourceSemantics Parameters.
Import QpG Qno Qdl Qb1 Qap QbD Qbu QhV Qqv Qll QrK QrJ QrB QrO Qfb.
Import QuQ QrQ.
Import QfL QhE QkQ Qv9 QrG Qoo Qlp Qol.
Import BBCopy.
Import Qab Qq1 QoF QqG Qoz.
Import Qas Qb2 QaF FrameIterationWork Qa3 QaP QQ QaH Qai QJ Qaj Qqt QnZ Qlj Qne QhK QgQ Qh4 Qn6 QqK QpB Qi4 QcG QN QG Qa2 Qaz.
Import QpX Qo7 QcJ QfI QqC Qn8 Qad Qah QgZ Qbp Qac QT QnK Qoi QaE QoJ Qq6 QiV QhO.
Import Qad Qap.
Import SiteTracker.
Import QdH Qcs QaX QhD Qjc QcG Qke QcJ Qh4 Qrs QhO Qqc Qp7 Qp5 Qp6 Qaz QaE.
Import Qa3 Qiq QmW Qkh QfW Qfp Ql5 QfY Qa2 Qbp QaP Qjv QbR QgZ.
Import QT Qil QiK QnN QmD Qn2 QbF QaH Qac QmV QjF Qna Qng Qak Qb1 Qpd Qgs.
Import BBPc BBJump BBSwap BBCopy Qee Qj5.
Import Qrn Qrt Qrk Qqg QtX QsG QeW Qmz.
Import QcK QkQ Qu0 QvX.
Import QvT IRBackCapBuilderShift QhE.
Import Qvc.
Import Qdl Qas QaF FrameIterationWork QbD Qah QQ Qbu QhV Qai QJ Qab Qvk Qru QfI Qfb Qpn QN QG QdU Qar.
Import QkF Qat Qux QiM QtI Qft Qb2 Qg7 QyF QAO QxZ QPL Qav QlM Quo QEm.
Import Parameters.
Import Parameters SourceSemantics.
Import QD9 QFd QEI Qbb QcWF QdNO.
Import Qra Q18 Qbk QcWC Qsv QdU Q0m Quw QgV QcRg QSI Q75 Q7n Q4t QcRZ QcRR QcTw QcTx.
Import QcW0 QWa QcN1 QcRe QcTz QcOs QcW1 QdMi QdMh QdMd QdMe QdMb QdMW QdMg QdMf Q8U QcTy QcOg QcOt Q8j Q7K QyV QdMj QdMk QXZ Qyi Q8V Q91 QcRM QcW2 Q1j QcW5 Qru Q4P Qy3 QcOa Qzi Q0f QcK QdMo QdMr QdN0 QkQ QhE QdMl QdN8 QdNS QdNT QDQ Qkm QjJ Qe0 QtI QlM Q76 Quo QbYy QEF QbcH QL7 QbYx QBV Qfp QtB Qfx.
Import Qhl QaT Q0Q QR6 QwK QHf QX7 QlZ Q09 Qfb Qaz.
Import QoQ QWb QSf Qa7 Qah QYI Qll QZX QZP QIF Qb1 Qap QbR Q0B Q0A Qak QkF QZO QO0 QbYv QbYw Q0V Qas Qb2 QT Qav QaF Qft QbD QaE Qpf QQ QbF Qbu Qac QUq Qai Qaq QJ Qab Qaj QYe QXG QZw QWj QyE QN QG Qg7 Qar Qad QiM Qat Q0b Q1l QC0 QQ0 Q1i QXf QTK QPE Q1o Q1n Q1m.
Import QLQ QuF Qbl QaM SiteTracker QJg QOk Qsz QYH QXF QSU Qdl QKv QKi QuM.
Import QrM QSr QAO QKE QyF QcA.
Import byte.
Import QE4 QDe QpI Qdx QAL Qwz Qby QGk QGl QDs QGL Qy3 QlZ QIC QID QIz QIK QD3 QFj QH8 Qxd QCp Qaq QoQ Qsv Qzv.
Import QCi QJu MessageFields.
Import Qa7 QFf Qyi QIU QFY QyV QHw QC1 QHr QJj Qw7 Qzi QjJ QS4 QiZ QK4 QaM Qbl QgI Qra QuM QD9 QDQ Qbk Qft Qpf QFd QyE QEI Qbb Qg7.
Import GasLimit.
Import Challenge NatE Observations SubmissionModel.
Import Classical_Prop.
Import QpG Qno Qqv Qll QrK QrJ QrB QrO QuQ QrQ QfL Qv9 QrG Qoo Qlp Qol Qq1 QoF QqG Qoz Qb2 Qqt QnZ Qlj Qne QhK QgQ Qn6 QqK QpB Qi4 QpX Qo7 QqC Qn8 QnK Qoi QoJ Qq6 QiV QdH Qcs QaX QhD Qjc QcG Qke QcJ Qh4 Qrs QhO Qqc Qp7 Qp5 Qp6 Qaz QaE Qa3 Qiq QmW Qkh QfW Ql5 QfY Qa2 Qbp QaP Qjv QgZ QT Qil QiK QnN QmD Qn2 QaH QmV QjF Qna Qng Qak Qpd Qgs.
Import BBPc BBJump BBSwap BBCopy Qee Qj5.
Import Qrn Qrt Qrk Qqg QtX QsG QeW Qmz QcK QkQ.
Import Qu0 QvX QvT IRBackCapBuilderShift.
Import QhE Qvc Qas.
Import FrameIterationWork QbD Qbu QhV.
Import Qab Qvk Qru QfI Qfb Qpn QdU Qar QkF Qat Qux QiM QtI QuF Qkm.
Import QAM QxZ QRW QlM Quo Qav QMw Qb1 QaF Qap Qah Qfp QQ QbF Qac Qai QJ Qaj QQz QN QG Qad QYd Qdl Qw7 QWL QC0 QQv QCC Qsz.
Import SiteTracker.
Import QSk QbR Qcs5 QEm Qdgv QdcS QdcT QdcR QJe QrM QcA QLQ QAO.
Open Scope N_scope.
Open Scope hol_string_scope.
Import ListNotations.
Local Opaque evaluate Yi guestAst.
  Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Definition site_mark(f:mlstring)(p:prog 64):bool:=YjC[f]p||match p with Seq(If _(DecCall _ _ g _ _)_)_=>bool_decide(g=f)|_=>false end.
Local Abbreviation body_of:=(fun op=>Yh(Yax op)).
  Definition cut_head(f:mlstring)(q:prog 64):bool:=match q with|DecCall _ _ g _ q'=>bool_decide(g=f)&&excludes_site(YjC[f])(fun _=>true)q' |Seq(If _(DecCall _ _ g _ q')r)q''=>bool_decide(g=f)&&(excludes_site(YjC[f])(fun _=>true)q'&&(excludes_site(YjC[f])(fun _=>true)r&&excludes_site(YjC[f])(fun _=>true)q'')) |_=>false end.
Definition cut_good op f:bool:=match first_mark_before_call(site_mark f)f(body_of op)with|Some q=>cut_head f q&&Yjk Yns(effect_function YgSN 5)(before_mark(site_mark f)(YeM op)) |None=>excludes_site(YjC[f])(fun _=>true)(body_of op)end.
Lemma cuts_good:forallb(fun op=>forallb(cut_good op)YMD)[241;242]=true.
Proof. vm_compute;reflexivity. Qed.
Lemma cuts_same:forall op,op=241 \/op=242 ->forall f,List.In f YMD ->first_mark_before_call(site_mark f)f(body_of op)<>None ->before_mark(site_mark f)(body_of op)=before_mark(site_mark f)(YeM op).
Proof. intros op Op f I N;destruct Op as[->| ->];destruct I as[<-|[<-|[<-|[<-|[]]]]];first[vm_compute;reflexivity|exfalso;apply N;vm_compute;reflexivity]. Qed.
Lemma no_site f(p:prog 64) (s:S)c x args:excludes_site(YjC[f])(fun _=>true)p=true ->lreach p s c x ->YJ c f args ->False.
Proof.
intros E L Here;pose proof(YUb(YjC[f]) (YjC[f])_(YUc(YjC[f]) (YjC[f])_ _ _ _ E L))as No.
rewrite(YrK[f]_ _ _ Here ltac:(cbn;rewrite bool_decide_eq_true_2 by reflexivity;reflexivity))in No;discriminate No.
Qed.
Lemma head_state f q(m:S)c x args:cut_head f q=true ->lreach q m c x ->YJ c f args ->x=m.
Proof.
intros H L Here;destruct q;cbn[cut_head]in H;try discriminate H.
- destruct q1;try discriminate H;destruct q1_1;try discriminate H.
apply andb_true_iff in H as[_ H];apply andb_true_iff in H as[H1 H];apply andb_true_iff in H as[H2 H3].
destruct(Y8P _ _ _ _ _ L)as[->|[In|(v&_&In)]];[contradiction Here| |exfalso;exact(no_site _ _ _ _ _ _ H3 In Here)].
destruct(YEw _ _ _ _ _ _ In)as[(-> &_)|(w&_&In')];[contradiction Here|].
destruct(negb _)in In';[|exfalso;exact(no_site _ _ _ _ _ _ H2 In' Here)].
destruct(Yfy _ _ _ _ _ _ _ _ In')as[(_&E)|(b0&ls0&rt0&val&t&_&_&_&_&Tail)];[exact E|exfalso;exact(no_site _ _ _ _ _ _ H1 Tail Here)].
- apply andb_true_iff in H as[_ H].
destruct(Yfy _ _ _ _ _ _ _ _ L)as[(_&E)|(b0&ls0&rt0&val&t&_&_&_&_&Tail)];[exact E|exfalso;exact(no_site _ _ _ _ _ _ H Tail Here)].
Qed.
Section TrackCache.
Context(cacheTag:YfQ).
Theorem small_layout {ow} input ctxt s0 k lower(s u h:S)op ev rec bs pl rows n bo arr tx log buf msg fence first ws kb X c x f args:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in reached QG.entry_call start Yz s ->reached Yz s(body_of op)h ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->evaluate(Yz,s)=(ow,u) ->lower<=clock u ->(op=241 \/op=242) ->Yj h=Yj s ->Ya1 start ws ->w2n(YE bs)+64<=w2n log ->w2n bs+80<=w2n log ->w2n log+YP<=w2n tx ->mapped s ->YH ev ->w2n rec+104<=w2n ev ->YaE s ev rec ->let Layout:=fun x=>YcU cacheTag x bs pl rows n bo arr tx log buf msg fence first ws kb X in Layout s ->Yad s ev ->YZ s ->let builder:=BuilderKeyBuffer buf in YfM s bs pl rows n bo arr tx log builder msg fence first ->Ybi s ev msg ->YbO s msg 152 ->YbO s msg 160 ->YcA bs tx msg fence first s ev ->YzJ s tx ->List.In f YMD ->lreach(body_of op)h c x ->YJ c f args ->Layout x.
Proof.
intros D start Site Hit U P Body Low Op Eq Work KeyGap Before After Ms Fr Gap Ex Layout Seed Buf Arena builder Lay Links W1 W2 Targ Lk If L Here.
pose proof(path_mapped _ _ _ _ Ms Hit)as Mh.
pose proof(f_equal(@Yx HostMemory.HostMemory)Eq:Yx h=Yx s)as MG.
pose proof(YHh cacheTag s _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Seed)as RM.
assert(Good:cut_good op f=true).
{ pose proof(proj1(forallb_forall _ _)cuts_good op ltac:(destruct Op as[->| ->];cbn;auto))as Q;exact(proj1(forallb_forall _ _)Q f If). }
unfold cut_good in Good.
destruct(first_mark_before_call(site_mark f)f(body_of op))as[q|]eqn:Fm;[|exfalso;exact(no_site _ _ _ _ _ _ Good L Here)].
apply andb_true_iff in Good as[Hd Check].
destruct(YsW(site_mark f)f _ q h x c args Fm L Here)as(mid&Path&Rest).
pose proof(head_state f q mid c x args Hd Rest Here)as ->.
destruct(YfS _ _ _ _ _ Path)as(pre&Run&Data).
pose proof(cuts_same op Op f If(fun Z=>eq_ind(Some q)(fun o=>match o with Some _=>True|None=>False end)I None(eq_trans(eq_sym Fm)Z)))as Same;cbv beta in Same;rewrite Same in Run.
assert(Ah:YZ h)by(unfold YZ,YaH;rewrite(f_equal snd MG:globals h=globals s);exact Arena).
pose proof(prefix_call cacheTag input ctxt s0 k lower s u h op ev rec bs pl rows n bo arr tx log buf msg fence first ws kb X D Site Hit U P Body Low Op Eq Work KeyGap Before After Ms Fr Gap Ex Seed Buf Arena RM Lay Links W1 W2 Targ)as Wr.
destruct(YlQm cacheTag h ev rec bs pl rows n bo arr tx log buf msg fence first ws kb X op _ pre None Op Check(ex_intro _ _ eq_refl)Mh Fr Gap(YeG s h ev rec MG Ex)Before After(Yem s h ev MG Buf)Ah(pinned_frame cacheTag s h bs pl rows n bo arr tx log buf msg fence first ws kb X Before After Eq Seed)Wr(YZA s h tx Lk MG(f_equal(@memaddrs 64 _)Eq)(f_equal(@be 64 _)Eq))Run Logic.I)as(_&Q&_).
destruct(evaluate_invariants _ _ _ _ Run)as(D0&_&B&_).
pose proof(Y8 _ _ _ _ L)as Rc.
refine(YtI cacheTag pre mid bs pl rows n bo arr tx log buf msg fence first ws kb X Before After _ Q).
refine(conj(f_equal snd(eq_sym Data))(conj _(conj _ _))).
- rewrite D0;exact(YbH _ _ _ _ Rc).
- rewrite B;exact(reached_byte_order _ _ _ _ Rc).
- intros;now rewrite(f_equal fst(eq_sym Data):memory mid=memory pre).
Qed.
  Theorem pinned_slab input ctxt s0 k(s u:S)p bs pl rows n bo arr tx log buf msg fence first ws kb X:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in reached QG.entry_call start Yz s ->reached Yz s p u ->Ya1 start ws ->YcU cacheTag s bs pl rows n bo arr tx log buf msg fence first ws kb X ->YcU cacheTag u bs pl rows n bo arr tx log buf msg fence first ws kb X ->slab_seen u.
Proof.
intros D start Site At Work Ps Pu.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YQ _ _ _ D)).
assert(Lim:w2n bs<=w2n Yy/\FLOOKUP(globals s)(strlit "bs")=Some(ValWord bs)).
{ pose proof(YHh cacheTag s _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Ps)as(hp&_&_&_&_&_&L&A1&A2&A3&A4&A5&Bs&_);split;[lia|exact Bs]. }
destruct Ps as(_&item&ad&inner& (Place&Pref) &_).
destruct Pu as(_&item2&ad2&inner2& (Place2&Pref2) &_).
pose proof(dispatch_ws _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Pref)as Ws.
destruct(dispatch_slab input ctxt s0 k s ws bs D Site(proj2 Lim) (proj1 Lim)Work Place Ws)as(b2&w2&ch&nb&ki&li&Gb&Fo).
pose proof(dispatch_keys s u p(proj1(path_mapped _ _ _ _ M Site))At)as Keys.
destruct Fo as(W&Nb& (Ka&Kb&Kr) &_&_&_&_&_&_&_&Fr&Nw).
rewrite Ws in W;injection W as<-.
refine(placed_slab u ws bs nb Place2 _ _ _ _ Fr Nw(proj1 Lim)).
- rewrite Keys by(left;reflexivity);exact(proj2 Lim).
- rewrite Keys by(right;left;reflexivity);exact Ws.
- rewrite Keys by(right;right;left;reflexivity);exact Nb.
- split;[rewrite Keys by(right;right;right;left;reflexivity);exact Ka|split;[rewrite Keys by(right;right;right;right;left;reflexivity);exact Kb|exact Kr]].
Qed.
Lemma small_body f(x:S)args b ls rt:mapped x ->List.In f YMD ->slab_seen x ->QJ.entry_call x f args b ls rt ->sees_slab b(set_locals ls(dec_clock x)).
Proof.
intros M I Sl En;pose proof(seen_frame x(set_locals ls(dec_clock x))Sl eq_refl)as Se.
pose proof En as(vs&_&Look&_).
destruct I as[<-|[<-|[<-|[<-|[]]]]].
- assert(Fn:FLOOKUP Yi(strlit "get_account")=Some([(strlit "addr",One)],(Yh guestFn_get_account,One)))by(vm_compute;reflexivity).
pose proof(Yal _ _ _ _ _ _ _ _ _(proj1 M)Fn Look)as ->;exact(get_account_seen(set_locals ls(dec_clock x)) (proj1 M)Se).
- assert(Fn:FLOOKUP Yi(strlit "is_account_alive")=Some([(strlit "addr",One)],(Yh guestFn_is_account_alive,One)))by(vm_compute;reflexivity).
pose proof(Yal _ _ _ _ _ _ _ _ _(proj1 M)Fn Look)as ->;exact(alive_seen(set_locals ls(dec_clock x)) (proj1 M)Se).
- assert(Fn:FLOOKUP Yi(strlit "ext_code_of")=Some([(strlit "addr",One)],(Yh guestFn_ext_code_of,Comb[One;One])))by(vm_compute;reflexivity).
pose proof(Yal _ _ _ _ _ _ _ _ _(proj1 M)Fn Look)as ->;exact(code_seen(set_locals ls(dec_clock x)) (proj1 M)Se).
- assert(Fn:FLOOKUP Yi(strlit "calculate_delegation_cost")=Some([(strlit "addr",One)],(Yh guestFn_calculate_delegation_cost,Comb[One;One;One])))by(vm_compute;reflexivity).
pose proof(Yal _ _ _ _ _ _ _ _ _(proj1 M)Fn Look)as ->;exact(cost_seen(set_locals ls(dec_clock x)) (proj1 M)Se).
Qed.
End TrackCache.
End Qdgw.
Module Qdgx.
Import Base.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import asm.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qtt Qab Qagp QT QDz QU QbMv Q6h QaE QaM QQ Qba Qac QdF Qaj Q2T Qaf Qaq QJ QbK QY QN Qc5 Qaz Qbz Qak QblN QbMt QajR Qby Qae Qad QcK Qf2.
Import alignment.
Import Qab QPD QcVb QVM QJE QcP.
Import Ast HostMemory.
Import SourceSemantics.
Import Qjr QblL QblM QzM Qbg4 QTg QyT QbZh QD8 QbZ QWt QblO QDl QEU Qas QT QDz QU Qan Qah Qtt QmG QaE Qf8 QQ QbF Qba Qf2 QtJ Qnz Qac Qai Qaf QJ QbR Qll QP0 QcVc Qnu QY QN Qc5 QG QlS QcJ2 Qaz Qbz Qae Qak QFq QbMu Q1B QG2 QHj QdF QcK QSs QD3 Qf1 QFj QAL Q06 QEp QhE QFk Q6t Q2T QbMz QbK Qav QlM.
Import Base Classical.
Import HostMemory.
Import SourceSemantics.
Import ffi.
Import extra.
Import list.
Import SourceSemantics SubmissionModel NatE Challenge Observations.
Import Ast GasLimit.
Import Submission.
Import Relations.
Import panSem.
Import lemmas.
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
Import Challenge NatE Observations SourceSemantics SubmissionModel.
Import pan_commonProps.
Import Classical_Prop FunctionalExtensionality PropExtensionality.
Import list rich_list.
Import FunctionalExtensionality PropExtensionality.
Import List.
Import SourceSemantics Parameters.
Import QpG QcP Qno Qdl QbZ Qap Qbu Qll QrK QrJ QrB QrO QvC.
Import QfL Qc5 QhE Qf1.
Import BBCopy.
Import QY Qab Qq1 QoF QqG Qoz.
Import Qas QU Qan FrameIterationWork Qa3 QaP QQ QaH Qai Qdm QJ Qaj QnZ Qlj Qne QhK QgQ Qh4 Qn6 QqK QpB QcG QN QG Qa2 Qaz.
Import QpX QcJ QfI Qn8 Qad Qah QgZ Qbp Qac QT QaE Qq6 QhO.
Import Qad Qap.
Import SiteTracker.
Import QdH Qcs QaX QhD Qjc QcG Qke QcJ Qh4 Qrs QhO Qqc Qp7 Qp5 Qp6 Qaz QaE.
Import QU.
Import Qa3 Qiq QmW Qkh QfW Qfp Ql5 Qae Qan QfY Qa2 QoP QmB Qbp QaP Qjv QbR QgZ.
Import QT Qil QiK Qls QnN QmD Qn2 QbF QaH Qac QmV QjF Qna Qdm Qaf QY Qng Qak.
Import BBPc BBJump BBSwap BBCopy Qee Qj5.
Import Qrn Qrt Qrk Qqg QtX QsG QeW Qmz.
Import QcK Qu0.
Import IRBackCapBuilderShift Qf1 QhE.
Import Qvc QcP.
Import Qdl QbZ Qas Qco FrameIterationWork Qah QQ Qbu Qai QJ Qab Qvk QfI QN QG.
Import QkF Qat Qux QtI Qc5 QyF QAO QxZ Qav QlM QgD Quo QEm.
Import byte.
Import QDe QpI Qdx QzM QGJ QDl Qba QdF QEp Qbz QlS QAL QFk Qwz Qby QGK QHP QDs Qy3 QlZ QIC QID QIz QIK QD3 QFj QH8 Qxd QCp Qaq QoQ.
Import QJu MessageFields.
Import Qa7 QFf QJj Qtt QmG QJC QjJ QiZ QK4 QaM QgI Qra QFd QyE.
Import GasLimit.
Import Challenge NatE Observations SubmissionModel.
Import Classical_Prop.
Import QpG Qno Qll QrK QrJ QrB QrO QvC QfL Qc5 Qq1 QoF QqG Qoz Qaj QnZ Qlj Qne QhK QgQ Qn6 QqK QpB QpX Qn8 Qq6 Qad Qap.
Import SiteTracker QdH Qcs QaX.
Import QhD Qjc QcG Qke QcJ Qh4 Qrs QhO Qqc Qp7 Qp5 Qp6 Qaz QaE QU Qa3 Qiq QmW Qkh QfW Qfp Ql5 Qae Qan QfY Qa2 QoP QmB Qbp QaP Qjv QbR QgZ QT Qil QiK Qls QnN QmD Qn2 QbF QaH Qac QmV QjF Qna Qdm Qaf QY Qng Qak.
Import BBPc BBJump BBSwap BBCopy Qee Qj5.
Import Qrn Qrt Qrk Qqg QtX QsG QeW Qmz QcK.
Import Qu0 IRBackCapBuilderShift.
Import Qf1 QhE Qvc QcP Qdl QbZ Qas.
Import Qco FrameIterationWork Qah QQ Qbu Qai.
Import QJ Qab Qvk QfI QN QG QkF Qat Qux QtI Qkm.
Import QAM QxZ QlM QgD Qsz Quo Qut Qav.
Import Parameters SourceSemantics.
Import Qan Qap Qah Qfp QQ QbF Qac Qai QJ Qaj QY QN QG Qad Qdl QWL Qf8 Qut Qsz.
Import SiteTracker.
Import QdcR QJe Qhe QbR Qcs5 QgD QdcS QVT.
Import Base.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import asm.
Import panLang.
Import panSem panProps.
Import Ast.
Import QT QU Qtt QQ Qac Qab Qaj Qaf QJ QN Qc5 Qae Qby Qak Qad.
Import Base.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qagp QT QDz QU QbMv Q6h QaE QaM QQ Qba Qac QdF Qaj Q2T Qaf Qaq QJ QbK QY QN Qc5 Qaz Qbz Qak QblN QbMt QajR Qby Qae Qad QcK Qf2.
Import alignment.
Import Qab QPD QcVb QVM QJE QcP.
Import Base.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import SourceSemantics.
Import Qjr QblL QblM QzM Qbg4 QTg QyT QbZh QD8 QbZ QWt QblO QDl QEU Qas QT QDz QU Qan Qah Qtt QmG QaE Qf8 QQ QbF Qba Qf2 QtJ Qnz Qac Qai Qaf QJ QbR Qll QP0 QcVc Qnu QY QN Qc5 QG QlS QcJ2 Qaz Qbz Qae Qak QFq QbMu Q1B QG2 QHj QdF QcK QSs QD3 Qf1 QFj QAL Q06 QEp QhE QFk Q6t Q2T QbMz QbK Qav QlM.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi.
  Local Abbreviation optional:=(Yh guestFn_get_account_optional).
  Definition all_reads {F} (Seen:state 64 F->Prop)root(s:state 64 F):Prop:=forall e,reached root s optional e ->Seen e.
Definition placed_at {F} ws bs(e:state 64 F):Prop:=Ycm e ws bs/\FLOOKUP(globals e)(strlit "ws")=Some(ValWord ws) /\FLOOKUP(globals e)(strlit "bs")=Some(ValWord bs) /\w2n bs<=w2n Yy.
Definition read_mark(p:prog 64):bool:=Yj2 p optional.
Theorem all_through {F} (Seen:state 64 F->Prop)names allow root(s:state 64 F):forallb(YqG names read_mark allow)(functions guestAst)=true ->excludes_site read_mark allow root=true ->code s=Yi -> (forall f c x args b ls rt,named names f=true ->reached root s c x ->YJ c f args ->QJ.entry_call x f args b ls rt ->all_reads Seen b(set_locals ls(dec_clock x))) ->all_reads Seen root s.
Proof.
intros Closed Ok C All e At.
destruct(YmO names read_mark allow Closed root s optional e C Ok At ltac:(vm_compute;reflexivity))as(f&c&x&args&b&ls&rt&N&Ac&Here&En&In).
exact(All f c x args b ls rt N Ac Here En e In).
Qed.
Section Move.
Local Abbreviation move:= (Yh guestFn_move_ether).
Local Abbreviation commit:=(Yh guestFn_modify_state_commit).
Local Abbreviation getting:= (strlit "get_account").
Theorem transfer_prefix_any {F}(en:state 64 F)(R:state 64 F->Prop):mapped en ->R en -> (forall u v,Yx v=Yx u ->memaddrs v=memaddrs u ->be v=be u ->R u ->R v) -> (forall u,R u ->exists hp,Yn u hp/\aligned 3 hp/\w2n hp<=w2n Yy) -> (forall u v hp top,mapped u ->mapped v ->R u ->table_heap_frame u v hp top ->(forall a,2952790016<=w2n a ->memory v a=memory u a) -> (forall key,key<>strlit "heap_ptr" ->FLOOKUP(globals v)key=FLOOKUP(globals u)key) ->R v) -> (forall p args,YJ p getting args ->YcR move en R p getting args) -> (forall u v value,reached move en commit u ->R u ->evaluate(commit,u)=(Some(panSem.Return value),v) ->R v) ->forall site x,reached move en site x ->YQc site=true ->R x.
Proof.
intros M Init Same Heap Carry Read Commit.
intros site x0 Vis Mk;refine(YdbM en x0 site R M Init Same _ _ Vis Mk).
- intros p Store x outcome y Site _ StoreRun Flow.
pose proof(fun pre At=>Ydbq en pre R M Init Same Read At)as Before.
destruct(Ydbr en x y p outcome M(fun pre At=>Heap _(Before pre At))Store Site StoreRun Flow)as(pre&hp&Entry&Gl&High&Frame).
apply(Carry pre y hp _(path_mapped _ _ _ _ M Entry) (YI _ _ _ _ StoreRun(path_mapped _ _ _ _ M Site)) (Before _ Entry)Frame High);intros name Diff;rewrite Gl,FLOOKUP_UPDATE;destruct(decide _);congruence.
- intros p f args Kind Here;unfold transfer_writer in Kind;repeat rewrite orb_true_iff in Kind.
destruct Kind as[[A|A]|A];apply bool_decide_spec in A;subst f;[exact(Read p args Here)| |].
all:intros x b ls rt r y Site Rx Enter Body Flow;pose proof(path_mapped _ _ _ _ M Site)as Mx.
+destruct(YcD x y _ args b ls rt r(proj1 Mx)(proj1(proj2(proj2 ProofBatch0156.QAL.move_writer_decls)))Enter Body Flow)as(v& ->).
pose proof Enter as(vs&_&L&_);pose proof(Yal x _ _ _ _ _ _ _ _(proj1 Mx)(proj1 ProofBatch0156.QAL.move_writer_decls)L)as ->.
set(u:=set_locals ls(dec_clock x))in*;assert(Ru:R u)by(exact(Same x u eq_refl eq_refl eq_refl Rx)).
destruct(Heap _ Ru)as(h&Ptr&Al&Max).
pose proof(Yftd u y h v Mx Ptr Al Max Body)as Frame.
destruct(Y9k u y h v Mx Ptr Max Body)as(_&Span&Gl&Range).
assert(High:forall a,2952790016<=w2n a ->memory y a=memory u a).
{ intros a A;apply Range;right;change(w2n Yy<=w2n a)in A;lia. }
apply(Carry u y h _ Mx(YI _ _ _ _ Body Mx)Ru Frame High);intros name Diff;rewrite Gl,FLOOKUP_UPDATE;destruct(decide _);congruence.
+destruct(YcD x y _ args b ls rt r(proj1 Mx)(proj2(proj2(proj2 ProofBatch0156.QAL.move_writer_decls)))Enter Body Flow)as(v& ->).
pose proof Enter as(vs&_&L&_);pose proof(Yal x _ _ _ _ _ _ _ _(proj1 Mx)(proj1(proj2 ProofBatch0156.QAL.move_writer_decls))L)as ->.
exact(Commit _ y v(Ybz _ _ _ _ _ _ _ _ _ Site Here Enter)(Same x(set_locals ls(dec_clock x))eq_refl eq_refl eq_refl Rx)Body).
Qed.
Local Abbreviation get:= (strlit "get_account").
Local Abbreviation account:= (Yh guestFn_get_account).
Local Example get_declaration:FLOOKUP Yi get=Some([(strlit "addr",One)],(account,One)) /\YeU get=true.
Proof. vm_compute;split;reflexivity. Qed.
Theorem transfer_reads_placed input ctxt initial k ws item L en lower buf address lo kb bs pl rows n bo arr tx log msg fence first sender recipient:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some initial ->let start:=set_clock k initial in let builder:=BuilderKeyBuffer buf in let Step:=@Yut HostMemory.HostMemory bs pl rows n bo arr tx log buf address msg fence first lo kb ws item L in let R:=fun s=>Ybu s bs pl rows n bo arr tx log builder msg fence first in reached QG.entry_call start move en ->Ya1 start ws ->YpC log L item ->w2n(YE bs)+64<=w2n log ->Step en ->R en ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->late_run lower move en ->w2n YG<=w2n bs ->Ya en(strlit "sender")sender ->Ya en(strlit "recipient")recipient -> (Ycv bs sender \/YgS en bs tx msg fence first sender) -> (Ycv bs recipient \/YgS en bs tx msg fence first recipient) ->Yaj bs tx ->FLOOKUP(globals en)sk_key=Some(ValWord(YE bs)) ->w2n bs+80<=w2n log ->w2n log+YP<=w2n tx ->FLOOKUP(globals en)(strlit "journal")=Some(ValWord log) ->FLOOKUP(globals en)(strlit "journal_cap")=Some(ValWord(n2w YbQ)) ->all_reads(placed_at ws bs)move en.
Proof.
intros D start builder Step R Root Work Gap High Initial Live Releases Saved Late Sponge Sender Recipient SenderRange RecipientRange Order Buffer Before After Log Cap.
assert(Map:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst initial D)|exact(Qah.YQ guestAst(set_structs ctxt(sourceInitialState input))initial D)]).
pose proof(path_mapped _ _ _ _ Map Root)as M.
set(P:=fun x=>(Step x/\account_snapshot en x bs tx) /\ R x/\ Ycb en x bs tx msg fence first).
assert(Range:forall addr,Ycv bs addr ->Ynu tx addr).
{ pose proof(proj1 Live)as(h&old&fresh&warm&Ptr&Al&Max&BsTx&_).
intros addr[Older|Upper];[left;lia|right;exact Upper]. }
assert(All:forall site x,reached move en site x ->YQc site=true ->P x).
{
apply(transfer_prefix_any en P M(conj(conj Initial(Yjc en bs tx))(conj Live(fun X V=>V))));[| | | |].
- intros x y Same Domain Byte((Old&Snap) &Tables&Word);split.
{ split;[|exact(Ych en x y bs tx Snap(YUY x y bs tx(f_equal fst Same)Domain Byte))].
apply(YTY bs pl rows n bo arr tx log buf address msg fence first lo kb ws item L Before After x y);[|exact Old].
exact(conj(f_equal snd Same)(conj Domain(conj Byte(fun a _=>f_equal(fun p=>fst p a)Same)))). }
split.
+exact(Yd0 x y bs pl rows n bo arr tx log builder msg fence first Same Domain Byte Tables).
+intros X V;exact(proj1(proj2(Yrx x y bs tx msg fence first Same Domain Byte)X(Word X V))).
- intros x(_& (Tables&_) &_);destruct Tables as(hp&old&fresh&warm&Ptr&Al&Max&_);exists hp;auto.
- intros x y hp top Mx My((Old&Snap) & (Tables&Idx&Floor&Links) &Word)Frame Upper Keys;split.
{ destruct Old as(Rows&Place&Cache).
destruct Frame as[Ptr Pt Al Span Bg Tg Dom Byte Below].
split.
2:{ refine(Ych en x y bs tx Snap(Y1A x y bs pl rows n bo arr tx log builder msg fence first _ Tables(fun _ _ W=>W)Dom Byte _)).
intros h a Hh _ End _ _;unfold Yn in Ptr,Hh;rewrite Ptr in Hh;injection Hh as<-;exact(Below a End). }
destruct(fresh_layout x y hp top bs pl rows n bo arr tx log buf msg fence first address lo L ws item kb(@Build_fresh_output _ _ _ _ _ Ptr Pt Al Span Keys Dom Byte(fun a _=>Below a)Upper)Sponge(proj1 Work)Before After Rows Cache)as(Ry&Cy).
refine(conj Ry(conj _ Cy)).
pose proof Cache as(_&_&_&h&_&_&_& (H&_&_&BT&TF&FM&MF&FH&_) &_).
unfold Yn in Ptr,H;rewrite Ptr in H;injection H as<-.
apply(Yhg x y ws bs item kb pl rows n bo arr tx log builder msg fence first Cache Place).
intros q _ Bound;apply Below;lia. }
split.
+exact(Yq1 x y bs pl rows n bo arr tx log builder msg fence first hp top Tables Idx Floor Links Frame).
+intros X V;exact(proj1(Yv4 x y bs tx msg fence first hp top Frame X(Word X V))).
- intros site args Here x body ls rt r y At((Old&Snap) &Tables&Word)Enter Run Flow.
pose proof(YN _ _(proj1 M)_ _ At)as C.
destruct(YcD x y get args body ls rt r C(proj2 get_declaration)Enter Run Flow)as[v ->].
pose proof Enter as(vs&_&Lookup&_);pose proof(Yal x _ _ _ _ _ _ _ _ C(proj1 get_declaration)Lookup)as ->.
set(z:=set_locals ls(dec_clock x))in*.
pose proof(Ybz _ _ _ _ _ _ _ _ _ At Here Enter)as Seen.
pose proof(reached_trans _ _ _ _ _ _ Root Seen)as Visit.
pose proof(late_reached _ _ _ _ _ Late Seen _ _ Run)as Time.
pose proof(Yd0 x z bs pl rows n bo arr tx log builder msg fence first eq_refl eq_refl eq_refl Tables)as Tz.
assert(Oz:Ycb en z bs tx msg fence first).
{ intros X V;exact(Ya0 x z _ _ _ _ _ eq_refl X(Word X V)). }
assert(Case:exists key,Ya z(strlit "addr")key/\ (Ycv bs key \/YgS z bs tx msg fence first key)).
{ destruct(YLI en z sender recipient(proj1 M)Seen Sender Recipient)as[From|To].
- exists sender;split;[exact From|].
destruct SenderRange as[K|K];[now left|right;exact(YmF en z _ _ _ _ _ _ Oz K)].
- exists recipient;split;[exact To|].
destruct RecipientRange as[K|K];[now left|right;exact(YmF en z _ _ _ _ _ _ Oz K)]. }
destruct Case as(key&Addr&Safe).
assert(Out:R y/\Ycb z y bs tx msg fence first).
{ destruct Safe as[K|K].
- split.
+exact(proj1(YP6 input ctxt initial k z y key lower bs pl rows n bo arr tx log builder msg fence first v D Visit Releases Saved Tz Addr K Sponge Run Time)).
+intros X V;exact(proj1(YZ4 input ctxt initial k z y v lower bs pl rows n bo arr tx log builder msg fence first key D Visit Releases Saved Run Time Sponge Addr K Tz X V)).
- destruct(YhsA input ctxt initial k z y key lower bs pl rows n bo arr tx log builder msg fence first v D Visit Releases Saved Tz Addr K Sponge Run Time)as(Post&Rel&_).
split;[exact Post|intros X V;exact(proj1(Rel X V))]. }
split.
{ destruct(YDS bs pl rows n bo arr tx log buf address msg fence first lo kb ws item L Before After x z eq_refl Old)as(Rows&Cache).
pose proof Tz as(Rm&Ix&_).
assert(Mode:account_key_phase true z tx key/\Yfv z bs key \/Yfp z tx 8 20 key/\Yfp z bs 72 20 key).
{ destruct Safe as[Sep|NewKey].
- assert(Look:Yet z bs tx key).
{ destruct Sep as[Small|Hi];[exact(QWt.transfer_low_key z bs pl rows n bo arr tx log builder msg fence first key(conj Rm Ix)Small)|now left]. }
left;exact(Ygo z bs tx key Ix Look).
- right;exact(Y2g z bs tx msg fence first key NewKey Ix). }
split.
2:{ exact(Ych en z y bs tx(Yej en x z bs tx eq_refl Snap) (YVO input ctxt initial k z y v lower bs pl rows n bo arr tx log builder msg fence first D Visit Releases Saved Run Time Sponge Rm key Mode Addr)). }
destruct(Y8H input ctxt initial k lower move en z y bs pl rows n bo arr tx first log(n2w 0)address builder msg fence first lo L key v ws item kb D(fun p u=>YiV5 input ctxt initial k en p u D Root)Map Root Seen Releases Saved(conj Cache Rows)Before After Sponge Work Mode Addr Run Time)as(Cy&Ry).
exact(conj Ry Cy). }
exact(conj(proj1 Out)(fun X V=>proj2 Out X(Oz X V))).
- intros u last rv Seen((Old&Snap) &Ready&Word)Run.
pose proof(Ym2 en u move(Yh guestFn_modify_state_commit) (or_intror(or_intror eq_refl))(proj1 M)Seen)as Bind.
assert(K:FLOOKUP(globals u)sk_key=Some(ValWord(YE bs)))by(rewrite Bind;[exact Buffer|cbn[sk_key transfer_table_bindings List.map List.In];tauto]).
assert(Addr:exists key,Ya u(strlit "addr")key/\(Ycv bs key \/YgS u bs tx msg fence first key)).
{ destruct(YId en u sender recipient(proj1 M)Sender Recipient Seen)as[From|To].
- exists sender;split;[exact From|];destruct SenderRange as[K0|K0];[now left|right;exact(YmF en u _ _ _ _ _ _(fun X V=>Word X V)K0)].
- exists recipient;split;[exact To|];destruct RecipientRange as[K0|K0];[now left|right;exact(YmF en u _ _ _ _ _ _(fun X V=>Word X V)K0)]. }
destruct Addr as(key&A&Read).
pose proof Old as(Rows&Placed&Cache).
assert(J:FLOOKUP(globals u)(strlit "journal")=Some(ValWord log))by(rewrite Bind;[exact Log|do 3 right;left;reflexivity]).
assert(C:FLOOKUP(globals u)(strlit "journal_cap")=Some(ValWord(n2w YbQ)))by(rewrite Bind;[exact Cap|do 4 right;left;reflexivity]).
assert(ReadTx:Ynu tx key \/YgS u bs tx msg fence first key).
{ destruct Read as[Small|Own];[left;exact(Range _ Small)|now right]. }
destruct Ready as(Rm&Ix&Floors&Links).
destruct(YgyI u last bs pl rows n bo arr tx log builder msg fence first rv key(path_mapped _ _ _ _ M Seen)Rm Ix Floors Links Order K Before After J C A ReadTx Run)as(Post&Idx&Order2&Links2&Pass&_&Early).
split.
{ destruct(Yk9 u ws bs item(proj1 Cache)Placed)as(Base&Span).
destruct(YiV4 bs pl rows n bo arr tx log buf address msg fence first lo start u last rv key L ws item kb Map(reached_trans _ _ _ _ _ _ Root Seen)Base Span Gap Order High After(conj Rm(conj Ix(conj Floors Links)))K Rows Cache A Read Run)as(Scommit&Rend&Cend).
split;[|exact(Ych en u last bs tx Snap Scommit)].
refine(conj Rend(conj _ Cend)).
apply(Yhg u last ws bs item kb pl rows n bo arr tx log builder msg fence first Cache Placed).
intros p LowP Top;assert(Min:88<=w2n p)by lia;exact(Early p(conj Min Top)). }
exact(conj(conj Post(conj Idx(conj Order2 Links2))) (fun X V=>Pass X(Word X V))). }
intros e At.
destruct(YfuA en e(proj1 M)At)as(site&caller&args&ls&rt&ols&ort&Ac&Here&En&Rd&Eq&Role).
assert(Pc:P caller).
{ destruct Role as[(-> &_)|(tail& -> &_)];[exact(conj(conj Initial(Yjc en bs tx))(conj Live(fun X V=>V)))|exact(All _ _ Ac eq_refl)]. }
destruct Pc as(((_&Place&Pref) &_) &Tables&_).
assert(Fe:Yj e=Yj caller)by(subst e;reflexivity).
destruct(YoN caller e ws item kb bs pl rows n bo arr tx log builder msg fence first Fe(conj Place Pref))as(Pe& (Q&_)).
split;[exact Pe|].
destruct Q as(q&_&_&_&_&W);split;[exact(proj1 W)|].
destruct Tables as((hp&_&_&_&_&_&Lm&A1&A2&A3&A4&A5&Bs&_) &_).
split;[|lia].
exact(eq_trans(f_equal(fun st:state 64 HostMemory.HostMemory=>FLOOKUP(globals st)(strlit "bs"))Fe)Bs).
Qed.
End Move.
End Qdgx.
Module Qdgy.
Import lemmas.
Import asm.
Import HostMemory.
Import Qdl Qll QDe.
Import SiteTracker Qab QpG QpI Qdx Qav.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics.
Import QBo Qdp QfZ QzM QGJ QbZ QDl QfK QeA Qas QZ QT Qag Qaw QcK Qap Qbk QaW QaG Qah Qa6 QmG QaE QvZ Qcd Qbd QQ QbF Qba Qac Qai Qbr Qdf QdI QyB Qaf Qsi QJ QbR QEp QY QN Qau Qc5 QG Qaz Qbz QkF QiM Qat Qra QlS QiX QGm Qoj QFj Qf1 QAL QFk QhE QJu Qav QlM QgD Q76 QdcS Qdgx.
Open Scope N_scope.
Import ListNotations.
Local Opaque evaluate Yi guestAst.
Local Abbreviation move:= (Yh guestFn_move_ether).
Definition read_prologue_users:list funname:=Eval vm_compute in List.filter(fun f=>negb(bool_decide(f=strlit "move_ether")))(Nat.iter 24(fun l=>List.map fst(List.filter(fun it=>in_list l(fst it) ||negb(Qav.excludes_site(fun _=>false)(fun f=>negb(in_list l f))(fst(snd(snd it)))))(functions guestAst)))[strlit "get_account_optional"]).
Definition read_prologue_reach f:=in_list prologue_family f&&negb(in_list read_prologue_users f).
Example prologue_read_table:forallb(YqG[strlit "move_ether"]read_mark read_prologue_reach)(functions guestAst)=true.
Proof. vm_compute;reflexivity. Qed.
Example prologue_read_root:Qav.excludes_site read_mark read_prologue_reach prologue=true.
Proof. vm_compute;reflexivity. Qed.
Theorem quiet_prologue_reads {F}{Seen:state 64 F->Prop}(en:state 64 F)ev msg:code en=Yi ->FLOOKUP(globals en)(strlit "ev")=Some(ValWord ev) ->memaddrs en(ev+n2w 112)%w ->Yl en ev 112=panSem.Word msg ->memaddrs en(msg+n2w 136)%w ->YiP en msg ->all_reads Seen prologue en.
Proof.
intros C Ev D Cell Dm Quiet.
refine(all_through Seen[strlit "move_ether"]read_prologue_reach prologue en prologue_read_table prologue_read_root C _).
intros f site s args body ls rt N0 Visit Here Enter.
unfold named in N0;cbn[existsb]in N0;apply orb_true_iff in N0 as[N0|N0];[|discriminate N0];apply bool_decide_spec in N0;subst f.
exfalso;exact(Y6f en s site args ev msg C Ev D Cell Dm Quiet Visit Here).
Qed.
Section TrackCache.
Context(cacheTag:YfQ).
Theorem prologue_reads buf ws X kb input ctxt s0 k lower en ev msg bs pl rows n bo arr tx log anchor fence first sender recipient:let builder:=BuilderKeyBuffer buf in let Step:=fun y=>YcU cacheTag y bs pl rows n bo arr tx log buf anchor fence first ws kb X in evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in YC QG.entry_call start lower ->YB QG.entry_call start lower ->reached QG.entry_call start prologue en ->Ya1 start ws ->Step en ->late_run lower prologue en ->YF en ev ->YH ev ->Yl en ev 112=panSem.Word msg ->Ybu en bs pl rows n bo arr tx log builder anchor fence first ->FLOOKUP(globals en)(strlit "journal")=Some(ValWord log) ->Yl en msg 16=panSem.Word sender ->Yl en msg 32=panSem.Word recipient -> (Ycv bs sender \/YgS en bs tx anchor fence first sender) -> (Ycv bs recipient \/YgS en bs tx anchor fence first recipient) ->all_reads(placed_at ws bs)prologue en.
Proof.
intros builder Step D start U P Pro Layout Old Late Ev Fr Msg Live Journal From To SR RR.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YQ _ _ _ D)).
destruct ProofBatch0087.Qsi.journal_entry_checks as(_&_&_&Closed&Good).
destruct(Yfu _ _ _ Closed _ _ _ _(proj1 M)Good Qdp.prologue_requires_initialization Pro)as(q&st&Q&Init&Path).
pose proof(Yc7 Yeg _ _ _ _(proj1 M)Init Q)as In;rewrite unique_initialized_tail in In;destruct In as[<-|[]].
pose proof(YN _ _(proj1 M)_ _ Init)as C.
pose proof(proj1 Live)as(h&old&fresh&warm&Ptr&_&Limit&Positive&Tx&Fence&Fits&Bound&B&T&_).
destruct(YyF input ctxt s0 k st prologue en bs tx D Init Path B T Positive)as(j&AfterKey&BeforeTx&J).
destruct journal_globals_fixed as((JStable&JK) & (CapStable&CK)).
rewrite(proj2(Yaf _ _ JK _ _ _ _ C JStable Path)),J in Journal;injection Journal as<-.
destruct(initialized_block_key_address input ctxt s0 k st D Init)as(block&BG&Key).
rewrite(proj2(Yaf _ _(proj1 block_pointer_after_init)_ _ _ _ C(proj2 block_pointer_after_init)Path)),BG in B;injection B as<-.
destruct initialized_tail_checked as(_&_&_&_&Stable&Keeps&_).
destruct(YDq input ctxt s0 k st D Init)as(sk&_&block' &table&B' &_&Sponge&_).
rewrite BG in B';injection B' as<-.
destruct(Yyj start st M(Yaa _ _ _ D)Init)as(buf' &log' &stop& (_&JJ&Cap&_) &_).
assert(Above:w2n block+80<=w2n(YE block))by(apply Yk3;lia).
assert(Order:Yaj block tx)by(split;lia).
assert(Buf:FLOOKUP(globals en)sk_key=Some(ValWord(YE block)))by(rewrite(proj2(Yaf _ _ Keeps _ _ _ _ C Stable Path));exact Key).
assert(Before:w2n block+80<=w2n j)by lia.
assert(Log:FLOOKUP(globals en)(strlit "journal")=Some(ValWord j))by(rewrite(proj2(Yaf _ _ JK _ _ _ _ C JStable Path));exact J).
assert(Cap0:FLOOKUP(globals en)(strlit "journal_cap")=Some(ValWord(n2w YbQ)))by(rewrite(proj2(Yaf _ _ CK _ _ _ _ C CapStable Path));exact Cap).
refine(all_through(placed_at ws block) [strlit "move_ether"]read_prologue_reach prologue en prologue_read_table prologue_read_root(YN _ _(proj1 M)_ _ Pro)_).
intros f site s args body ls rt N0 Visit Here Enter.
unfold named in N0;cbn[existsb]in N0;apply orb_true_iff in N0 as[N0|N0];[|discriminate N0];apply bool_decide_spec in N0;subst f.
pose proof(path_mapped _ _ _ _ M Pro)as Me;pose proof(path_mapped _ _ _ _ Me Visit)as Ms.
destruct(ProofBatch0090.QGJ.loaded_transfer_domains en s site args body ls rt ev msg Me Ev Fr Msg Visit Here Enter)as[Ds Dr].
destruct(YXB en s site args body ls rt ev msg sender recipient Me Visit Here Ev(Ycr en ev 112 Me Fr ltac:(lia)eq_refl)Msg Ds From Dr To Enter)as(-> &Same&Sender&Recipient).
set(m:=set_locals ls(dec_clock s))in*.
pose proof(Ybz _ _ _ _ _ _ _ _ _ Visit Here Enter)as Move.
pose proof(reached_trans _ _ _ _ _ _ Pro Move)as At.
assert(Dom:memaddrs m=memaddrs en)by(change(memaddrs s=memaddrs en);now rewrite(proj2 Ms),(proj2 Me)).
pose proof(Yd0 en m block pl rows n bo arr tx j builder anchor fence first Same Dom(reached_byte_order _ _ _ _ Visit)Live)as Initial.
assert(G:globals m=globals en)by exact(f_equal snd Same).
pose proof(Yrx en m block tx anchor fence first Same Dom(reached_byte_order _ _ _ _ Visit))as Pre.
assert(Preserve:Ycb en m block tx anchor fence first)by(intros O V;exact(proj1(proj2 Pre O V))).
assert(Lift:forall key,Ycv block key \/YgS en block tx anchor fence first key ->Ycv block key \/YgS m block tx anchor fence first key).
{ intros key[K|K];[now left|right;exact(YmF en m _ _ _ _ _ _ Preserve K)]. }
assert(Input:YcU cacheTag m block pl rows n bo arr tx j buf anchor fence first ws kb X).
{ apply(YtI cacheTag en m block pl rows n bo arr tx j buf anchor fence first ws kb X Before BeforeTx);[|exact Old].
exact(conj G(conj Dom(conj(reached_byte_order _ _ _ _ Visit)(fun a _=>f_equal(fun d=>fst d a)Same)))). }
destruct Input as(_&item&address&inner&Place&Gap0&JGap&High&Rows&Sep).
assert(Gap:YpC j inner item).
{ intros b0 len c size[(-> & ->)|(q0&I&Seg)]Cell.
- exact(JGap c size Cell).
- pose proof(proj1 Sep q0 I c size b0 len(or_intror(or_intror Cell))Seg)as Away.
unfold YU in*;tauto. }
exact(transfer_reads_placed input ctxt s0 k ws item inner m lower buf address(YpT tx cacheTag)kb block pl rows n bo arr tx j anchor fence first sender recipient D At Layout Gap AfterKey(conj Rows Place)Initial U P(late_reached _ _ _ _ _ Late Move)Sponge Sender Recipient(Lift _ SR) (Lift _ RR)Order ltac:(rewrite G;exact Buf)Before BeforeTx ltac:(rewrite G;exact Log)ltac:(rewrite G;exact Cap0)).
Qed.
End TrackCache.
End Qdgy.
Module Qdgz.
Import byte.
Import QE4 Qaj Qll QDe QpG Qqv QpI Qdx Qav QdI QkF QiM Qat QAL Qwz QiK Qby Qra.
Import lemmas.
Import alignment.
Import SourceSemantics Parameters.
Import QGk QGl QDs Qas Qil QbQ QaE QbR QGL Qy3 QlZ QIC QID QIz QIK Qfb.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import QFf Qyi QIU QFY QyV Qdl QZ QT QU QHw QC1 QHr QJj Qaa Qap Qbk QaG Qah QQ Qac Qw7 Qai QJ Qab Qzi QY QN Qc5 QG Qae Qbb Qoj QD3 QFj QJd QH8 Qag Qca QcK Qxd QbZ QCp Qaf Qhw QzN Qaq QjJ Qkm.
Import SiteTracker QoQ Qsv Qzv QCi Qar QiX QbF.
Import QuF QJC QJu Qf1 QhE QAM Qav QlM QgD Q76 Qsz QdcS Qdgx Qdgy.
Open Scope N_scope.
Import ListNotations.
Local Opaque evaluate Yi guestAst.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Local Abbreviation YfO:=(Yh guestFn_frame_start).
Definition account_users:list funname:=Eval vm_compute in Nat.iter 24 more_users[strlit "get_account_optional"].
Definition read_safe f:=negb(in_list account_users f).
Example read_safe_closed:forallb(YaD read_mark read_safe)(functions guestAst)=true.
Proof. vm_compute;reflexivity. Qed.
Theorem ready_lexical {F}{Seen:state 64 F->Prop}(names:list funname)(root:prog 64)(s:state 64 F):code s=Yi ->excludes_site read_mark(fun f=>named names f||read_safe f)root=true -> (forall f c x args b ls rt,named names f=true ->lreach root s c x ->YJ c f args ->QJ.entry_call x f args b ls rt ->all_reads Seen b(set_locals ls(dec_clock x))) ->all_reads Seen root s.
Proof.
intros C O All e At.
destruct(Yh9 read_mark(named names)read_safe read_safe_closed root s _ e C O At ltac:(vm_compute;reflexivity))as(f&c&x&args&b&ls&rt&N&L&Here&En&In).
exact(All f c x args b ls rt N L Here En e In).
Qed.
Lemma frame_start_ready {Seen:S->Prop}(entry:S):code entry=Yi -> (forall p,reached YfO entry prologue p ->Yj p=Yj entry ->all_reads Seen prologue p) ->all_reads Seen YfO entry.
Proof.
intros C All.
refine(ready_lexical[strlit "frame_prologue"]YfO entry C ltac:(vm_compute;reflexivity)_).
intros f c x args b ls rt N L Here En.
unfold named in N;cbn[existsb]in N;apply orb_true_iff in N as[N|N];[|discriminate N];apply bool_decide_spec in N;subst f.
destruct(prologue_walk entry x c args L Here)as(E& ->).
pose proof(Y8 _ _ _ _ L)as Rx.
pose proof(Ybz _ _ _ _ _ _ _ _ _ Rx Here En)as Ry.
assert(B:b=prologue)by(rewrite(Qca.entry_body x _ _ _ _ _(YN _ _ C _ _ Rx)En);reflexivity).
subst b;exact(All _ Ry E).
Qed.
Theorem open_ready {Seen:S->Prop}(z:S)m kd ev rec:mapped z ->Ya z(strlit "cm")m ->Ya z(strlit "kind")kd ->Yiz z(strlit "csnap"::YfL) ->FLOOKUP(globals z)(strlit "ev")=Some(ValWord ev) ->FLOOKUP(globals z)(strlit "cur_cont")=Some(ValWord rec) ->YZ z ->empty_word z ->YH ev ->FLOOKUP(globals z)(strlit "scratch_ptr")=Some(ValWord m) ->w2n m+176<=dimword 64 ->w2n m<=w2n ev -> (forall p child,reached YeQ z prologue p ->open_facts z p m child ->all_reads Seen prologue p) ->all_reads Seen YeQ z.
Proof.
intros M Cm Kind Sc Ev Cur Ar Em Fr Ptr Room Before All.
refine(ready_lexical[strlit "frame_start"]YeQ z(proj1 M)ltac:(vm_compute;reflexivity)_).
intros f c x args b ls rt N L Here En.
unfold named in N;cbn[existsb]in N;apply orb_true_iff in N as[N|N];[|discriminate N];apply bool_decide_spec in N;subst f.
destruct(open_walk z x m kd ev rec c args M Cm Kind Sc Ev Cur L Here)as(op&opened&child&cr&Path&E&Msg&Tag&Open&Mx&G& -> &Act&C&_&_&Keep).
assert(Mop:mapped op)by(change(mapped(Yj op));now rewrite E).
pose proof(f_equal globals E:globals op=globals z)as Ge.
pose proof(f_equal memory E:memory op=memory z)as Me.
destruct(open_geometry op opened x m kd ev rec child cr Mop ltac:(change(YZ(Yj op));now rewrite E)ltac:(unfold empty_word;rewrite Ge;exact Em)Fr ltac:(rewrite Ge;exact Ev)ltac:(rewrite Ge;exact Cur)ltac:(rewrite Ge;exact Ptr)Room Before Msg Tag Open G C Keep)as(Fc&_&_&_&Link&Upper&Lower&Hp&_).
rewrite Me in Upper,Lower;unfold Yn in Hp;rewrite Ge in Hp.
pose proof(Y8 _ _ _ _ L)as Rx.
pose proof(Ybz _ _ _ _ _ _ _ _ _ Rx Here En)as Ry.
assert(B:b=YfO)by(rewrite(Qca.entry_body x _ _ _ _ _(proj1 Mx)En);reflexivity).
subst b;apply frame_start_ready;[exact(proj1 Mx)|].
intros p Rp Ep.
change(Yj p=Yj x)in Ep.
refine(All p child(reached_trans _ _ _ _ _ _ Ry Rp)_).
pose proof(f_equal globals Ep:globals p=globals x)as Gp.
pose proof(f_equal memory Ep:memory p=memory x)as Mp.
split;[change(mapped(Yj p));rewrite Ep;exact Mx|].
split;[unfold YF;rewrite Gp;exact Act|split;[exact Fc|]].
split;[unfold Yl;rewrite Mp;exact Link|].
split;[rewrite Mp;exact Upper|split;[rewrite Mp;exact Lower|]].
split;[unfold Yn;rewrite Gp;exact Hp|].
exists op,opened;repeat split;try assumption;try exact(proj1 Mop);try exact(proj2 Mop);now rewrite Gp.
Qed.
Theorem open_quiet_ready {Seen:S->Prop}(z:S)m kd ev rec:mapped z ->Ya z(strlit "cm")m ->Ya z(strlit "kind")kd ->Yiz z(strlit "csnap"::YfL) ->FLOOKUP(globals z)(strlit "ev")=Some(ValWord ev) ->FLOOKUP(globals z)(strlit "cur_cont")=Some(ValWord rec) ->YZ z ->empty_word z ->YH ev ->FLOOKUP(globals z)(strlit "scratch_ptr")=Some(ValWord m) ->w2n m+176<=dimword 64 ->w2n m<=w2n ev ->memaddrs z(m+n2w 136)%w ->YiP z m ->all_reads Seen YeQ z.
Proof.
intros M Cm Kind Sc Ev Cur Ar Em Fr Ptr Room Before Dm(flag&Flag&Q).
refine(open_ready z m kd ev rec M Cm Kind Sc Ev Cur Ar Em Fr Ptr Room Before _).
intros p child R(Mp&Act&Fc&Link&Upper&_).
assert(D:memaddrs p=memaddrs z)by exact(YbH _ _ _ _ R).
refine(quiet_prologue_reads p child m(proj1 Mp)Act _ Link ltac:(rewrite D;exact Dm)_).
{ exact(Yg07 p child Mp Fc 112 ltac:(lia)ltac:(reflexivity)). }
exists flag;split.
- unfold Yl in*;rewrite Upper;[exact Flag|rewrite Yq by lia;lia].
- destruct Q as[->|Q];[now left|right].
rewrite D;refine(eq_trans(quad_same _ _ _ _ _ _ _)Q).
intros j J;rewrite<-WORD_ADD_ASSOC,word_add_n2w;apply Upper;rewrite Yq by lia;lia.
Qed.
Section Pins.
Context(cacheTag:YfQ).
Theorem open_site_ready ws kb X input ctxt s0 k lower(z:S)m kd ev rec bs pl rows n bo arr tx log buf msg fence first sender recipient:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in let builder:=BuilderKeyBuffer buf in YC QG.entry_call start lower ->YB QG.entry_call start lower ->reached QG.entry_call start YeQ z ->late_run lower YeQ z ->Ya1 start ws ->w2n bs+80<=w2n log ->w2n log+YP<=w2n tx ->Ya z(strlit "cm")m ->Ya z(strlit "kind")kd ->Yiz z(strlit "csnap"::YfL) ->FLOOKUP(globals z)(strlit "ev")=Some(ValWord ev) ->FLOOKUP(globals z)(strlit "cur_cont")=Some(ValWord rec) ->YZ z ->empty_word z ->YH ev ->FLOOKUP(globals z)(strlit "scratch_ptr")=Some(ValWord m) ->w2n m+176<=dimword 64 ->w2n m<=w2n ev ->YcU cacheTag z bs pl rows n bo arr tx log buf msg fence first ws kb X ->Ybu z bs pl rows n bo arr tx log builder msg fence first ->FLOOKUP(globals z)(strlit "journal")=Some(ValWord log) ->Yl z m 16=panSem.Word sender ->Yl z m 32=panSem.Word recipient ->Ycp bs tx msg fence first z sender ->Ycp bs tx msg fence first z recipient ->all_reads(placed_at ws bs)YeQ z.
Proof.
intros D start builder U P Site Late Work Before After Cm Kind Sc Ev Cur Ar Em Fr Ptr Room Low Bundle Tbl Journal From To Sender Recipient.
assert(Map:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YQ _ _ _ D)).
pose proof(path_mapped _ _ _ _ Map Site)as M.
refine(open_ready z m kd ev rec M Cm Kind Sc Ev Cur Ar Em Fr Ptr Room Low _).
intros p child R(Mp&Act&Fc&Link&Upper&Lower&Hp&op&opened&E&Mop&Open&G).
pose proof(f_equal globals E:globals op=globals z)as Ge.
pose proof(f_equal memory E:memory op=memory z)as Me.
assert(De:memaddrs p=memaddrs z)by exact(YbH _ _ _ _ R).
assert(Be:be p=be z)by exact(reached_byte_order _ _ _ _ R).
assert(Dop:memaddrs op=memaddrs z)by exact(f_equal memaddrs E).
assert(Bop:be op=be z)by exact(f_equal be E).
assert(Top:Ybu op bs pl rows n bo arr tx log builder msg fence first).
{ refine(Yd0 z op _ _ _ _ _ _ _ _ _ _ _ _ _ Dop Bop Tbl);unfold Yx;now rewrite Ge,Me. }
destruct(entry_tables op opened p child bs pl rows n bo arr tx log builder msg fence first Mop(eq_trans De(eq_sym Dop))(eq_trans Be(eq_sym Bop))Open G ltac:(rewrite Me;exact Lower)Top)as(Switch&Te&J).
assert(Pass:Ycb z p bs tx msg fence first).
{ exact(Yfr z op p _ _ _ _ _(Ya0 z op _ _ _ _ _ E)(proj1 Switch)). }
pose proof(proj1 Tbl)as(hp&old&fresh&warm&H&Al&Lim&_).
change(w2n hp<=scratchStart)in Lim.
assert(Placed:YcU cacheTag p bs pl rows n bo arr tx log buf msg fence first ws kb X).
{ refine(YGn cacheTag z p hp hp bs pl rows n bo arr tx log buf msg fence first ws kb X H(Hp hp H)Al(conj(N.le_refl _)Lim)De Be _ Before After _ Bundle).
- intros key I0.
pose proof(proj1(forallb_forall _ _)YVv key I0)as Pq;apply andb_true_iff in Pq as[Cl B].
rewrite G,(Yao _ _ Cl(Yh guestFn_frame_open,op) (proj1 Mop)B _ _ Open).
cbn[snd];now rewrite Ge.
- intros q _ Bound0;apply Lower;lia. }
assert(Cells:forall i,i<176 ->Yl p m i=Yl z m i).
{ intros i I;unfold Yl;apply Upper;rewrite Yq by lia;lia. }
exact(prologue_reads cacheTag buf ws X kb input ctxt s0 k lower p child m bs pl rows n bo arr tx log msg fence first sender recipient D U P(reached_trans _ _ _ _ _ _ Site R)Work Placed(late_reached _ _ _ _ _ Late R)Act Fc Link Te ltac:(rewrite J,Ge;exact Journal) (eq_trans(Cells 16 ltac:(lia))From) (eq_trans(Cells 32 ltac:(lia))To) (YBn _ _ _ _ _ _ _(YgB z p _ _ _ _ _ sender Pass Sender)) (YBn _ _ _ _ _ _ _(YgB z p _ _ _ _ _ recipient Pass Recipient))).
Qed.
End Pins.
End Qdgz.
Module Qdh0.
Import Base Classical.
Import words.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Qdx Qd0 QJ Qaf Qaq Qbo Qaj QN SiteTracker Qf0 QaV.
Import QQ Qac QY.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qac QQ QG Qaf QJ Qaq QY Qbf QN QT QaU Qbo QaV QcK.
Import QpI SiteTracker Qdx Qab Qaj.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics.
Import HostMemory.
Import SourceSemantics.
Import ffi.
Import Base.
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
Import Classical_Prop FunctionalExtensionality PropExtensionality.
Import list rich_list.
Import FunctionalExtensionality PropExtensionality.
Import List.
Import SourceSemantics Parameters.
Import QpG Qno Qdl QbZ QdM Qmj Qap QbJ QbD Qbu QhV Qqv Qll QrK QrJ QrB QrO QvC Qfb Qgv.
Import QuQ QrQ.
Import QfL Qc5 QhE Qf1 QkQ Qv9 QrG Qoo Qlp Qol.
Import BBCopy.
Import QY Qab Qq1 QoF QqG Qoz.
Import Qas Qb2 QU Qan QaF FrameIterationWork Qa3 QaP QQ QaH Qai QJ Qaj Qqt QnZ Qlj Qne QhK QgQ Qh4 Qn6 QqK QpB Qi4 QcG QN QG Qa2 Qaz.
Import QpX Qo7 Qn4 QcJ QfI QqC Qn8 Qad Qah QgZ Qbp Qac QT QaJ QnK Qoi QaE QoJ Qq6 QiV QhO.
Import Qad Qap.
Import SiteTracker.
Import Qf9 QdH Qcs QaX QhD Qjc QcG Qke QcJ Qug Qh4 Qrs QhO Qqc Qp7 Qp5 Qp6 Qaz QaE.
Import QU.
Import Qa3 Qiq QmW Qkh QfW Qfp Ql5 Qae Qan QfY Qa2 QoP QmB Qbp QaP Qjv QbR Qbd Qa6 QaW QgZ.
Import QT Qag Qca Qcu Qil QiK Qls QnN QmD Qn2 QaV QbF QaH Qac QmV QjF Qna Qaf QY Qng Qaw Qpd Qgs.
Import BBPc BBJump BBSwap BBCopy Qee Qj5.
Import Qsu Qrn Qrt Qrk Qqg QtX QsG QeW Qmz.
Import QcK QkQ Qu0 QvX QuX.
Import QvT IRBackCapBuilderShift Qf1 QhE.
Import Qvc.
Import Qdl QbZ Qas QdM QaF FrameIterationWork QbJ QbD Qah QQ Qbu QhV Qai QJ Qab Qvk Qru QfI Qfb Qpn Qey QN QG.
Import QkF Qat Qux QiM QaU QtI Qb2 Qc5 QyF QAO QxZ QPL QlM QgD Quo QEm.
Import Parameters.
Import Parameters SourceSemantics.
Import QD9 QFd QEI QcWF QdNO.
Import Qra Q18 QcWC Qsv Q0m Qaw QgV QcRg QSI Q75 Q7n Q4t QcRZ QcRR QcTw QcTx.
Import QcW0 QWa QeA QcN1 QcRe QcTz QcOs QcW1 QdMi QdMh QdMd QdMe QdMb QdMW QdMg QdMf Q8U QcTy QcOg QcOt Q8j Q7K QyV QdMj QdMk QXZ Qyi Q8V Q91 QcRM QcW2 Q1j QcW5 Qru Q4P Qey Qy3 QcOa Qzi Q0f QcK QdMo QdMr QdN0 QkQ Qf1 QhE QdMl QdN8 QdNS QdNT QDQ Qkm QjJ Qe0 QtI QlM Q76 Quo Qbf QbYy QMm QEF QbcH QL7 QbYx Qfp Qbo QiD Qba.
Import Qhl QaT Q0Q QR6 QwK QHf QU QX7 QlZ Q09 Qfb Qaz.
Import Qag QoQ QWb QSf Qa7 QfZ Qah QYI Qll QZX QZP QIF Qap Qaf QbR Q0B Q0A QkF QZO QO0 QbYw Q0V QbZ Qas Qb2 QT QdM Qan QaF Qcf QbJ QbD QaE QaV Qpf QQ QbF Qbu Qac QUq Qai Qaq QJ Qab Qaj QYe QXG QZw QWj QyE QY QaJ QN QG Qae Qad QiM Qat Q0b Q1l QC0 QQ0 Qc5 Q1i QXf QTK QPE Q1o Q1n Q1m.
Import QLQ QaM SiteTracker QJg QOk Qsz QgD QYH QXF QSU Qdl QlS QKi.
Import QSr QAO QKE QyF.
Import byte.
Import QiD QFg QE4 Qh0 QDe QAC QCS QpI Qdx Qbo Qbf QBo QzM QGJ QfK QvZ Qcd Qba Qdf QdF Qsi QEp Qau Qbz QlS QAL QFk Qwz Qby QGk QGK QGl QHP QDs QGL Qy3 QlZ QIC QID QIz QIK QD3 QFj QH8 Qxd QCp Qaq QoQ Qsv Qzv.
Import QCi QJu MessageFields.
Import Qa7 QFf Qyi QIU QFY QyV QeA QHw QC1 QHr QJj QmG Qw7 Qzi QJC QjJ QS4 QiZ QK4 QaM Qcf QgI Qra QfZ QD9 QDQ Qpf QFd QyE QEI.
Import GasLimit.
Import Challenge NatE Observations SubmissionModel.
Import Classical_Prop.
Import QpG Qno Qmj Qqv Qll QrK QrJ QrB QrO QvC Qgv QuQ QrQ QfL Qc5 Qv9 QrG Qoo Qlp Qol Qq1 QoF QqG Qoz Qb2 Qqt QnZ Qlj Qne QhK QgQ Qn6 QqK QpB Qi4 QpX Qo7 Qn4 QqC Qn8 QaJ QnK Qoi QoJ Qq6 QiV Qf9 QdH Qcs QaX QhD Qjc QcG Qke QcJ Qug Qh4 Qrs QhO Qqc Qp7 Qp5 Qp6 Qaz QaE QU Qa3 Qiq QmW Qkh QfW Ql5 Qae QfY Qa2 QoP QmB Qbp QaP Qjv Qbd Qa6 QaW QgZ QT Qca Qil QiK Qls QnN QmD Qn2 QaV QaH QmV QjF Qna Qaf Qng Qaw Qpd Qgs.
Import BBPc BBJump BBSwap BBCopy Qee Qj5.
Import Qsu Qrn Qrt Qrk Qqg QtX QsG QeW Qmz QcK QkQ.
Import Qu0 QvX QvT IRBackCapBuilderShift.
Import Qf1 QhE Qvc QbZ Qas.
Import QdM FrameIterationWork QbJ QbD Qbu QhV.
Import Qab Qvk Qru QfI Qfb Qpn Qey QkF Qat Qux QiM QaU QtI Qcu Qkm QuX.
Import QAM QxZ QRW QlM QgD Quo QMw Qan QaF Qap Qah Qfp QQ QbF Qac Qai QJ Qaj QQz QY QN Qau QG Qad Qzp QYd Qdl Qw7 QWL QC0 QQv QCC Qsz.
Import SiteTracker.
Import QSk Qag Qhe QbR Qcs5 QcD QEm Qdgv QdcS QdcT QdcR QJe QLQ QAO.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import SourceSemantics Parameters.
Import extra.
Import alignment.
Import Ast.
Import Parameters.
Import SourceSemantics.
Import lemmas.
Import Parameters SourceSemantics.
Import HostMemory.
Import QD9 Qb2 QFd QEI QcWF QdNO.
Import QSr QL7 Qa7.
Import QMm Qra Q18 Qcf QcWC QyE Qsv Qae Qad Q0m Qaw QaM QgV QcRg QSI Q75 Q7n Q4t QcRZ QcRR QcTw QcTx.
Import QcW0 QWa QeA QcN1 QbF QcRe QcTz QcOs Qat QcW1 QdMi QdMh QdMd QdMe QdMb QdMW QdMg QdMf Q8U QiM QcTy QcOg QcOt Q8j Q7K QyV QdMj QdMk QXZ QfZ Qyi QEF QHf QU Q8V QaV Qfp Qbo Qpf QbR Q91 QcRM QcW2 Q1j QcW5 QlZ Q4P QpG Qno Qan Qmj Qa3 Qap QaE Qbp QaP QaH Qac Qaj Qqv Qll QrK QrJ QrB QrO QvC QhK QgQ QY Qgv Qi4 QT QaJ QuQ QrQ QfL.
Import Qv9 Qvc.
Import Qdl QbZ Qas QdM QaF FrameIterationWork QbJ QbD Qah QQ Qbu QhV Qai QJ Qab Qvk Qru QfI Qfb Qpn Qey QN QG.
Import Qaf Qaq Qy3 QcOa Qzi Q0f Qaz SiteTracker QcK QdMo QdMr QdN0 QkQ Qf1 QhE.
Import QdMl QdN8 QdNS QdNT Qc5 QTK QkF QDQ Qkm QjJ Qe0 Qbf QtI QyF QLQ QAO QlM QgD Q76 Qsz Quo QKE QEm Qdgw Qdgx QdcS.
Import lemmas.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import QBo QiD QzM Qzv QFg QE4 Qdl QbZ Qh0 QfK QeA Qas QT Qag QU Qaw Qan QaF QaW Qah Qa6 QmG QaE QvZ Qcd Qbd QQ Qba Qac Qai Qdf Qaf Qsi QJ QbR Qaj Qll QDe QEp QY QN Qc5 SiteTracker QG Qaz Qbz.
Import QCp Qab QAC QpG Qqv QCS QaU QpI Qdx QaV Qbo QdF Qaq Qbf QbF Qf1 QAL QgD.
Import SourceSemantics.
Import extra.
Import QFk QhE QpG.
Import lemmas.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import QiD QcD QzM Qdl QI8 Qas Qb2 QdM Qmj QaF QbJ QbD Qgv Qpf Qac Qai QJ QbR QcVU QcVW Qll QcVd QDe Qey QN Qau Qc5 Qat QG Qae.
Import Qab QpG QCS QaU QpI Qdx QaV Qaq QbF SiteTracker QY QQ Qaf Qaw Qah QU QT QaE.
Import Qbf QAC QMm QbVI Qcu Qap Qcf Qbo Qzp Qbu QdF Qaj QcK Qqv Qf1 QAL QdLP.
Import SourceSemantics.
Import QhE QdLQ QdLR QdLS.
Import Parameters.
Import Qad QbZ Qzv Qsz QgD QKE QMw QdcJ QdcK QbYq Qca.
Import extra.
Import QdcL QdcJ QdcS QdcT Qdgx QVT.
Local Opaque evaluate Yi guestAst.
  Section Site.
Context {F:Type}(root:prog 64)(en:state 64 F)(P:state 64 F->Prop)(cut:N)(phrase:prog 64->bool)(callee:funname->bool).
Hypothesis M:mapped en.
Hypothesis Same:forall x y,mapped x ->Yx y=Yx x ->memaddrs y=memaddrs x ->be y=be x ->P x ->P y.
Hypothesis Atom:forall a s o t,phrase a=true ->lreach root en a s ->evaluate(a,s)=(o,t) ->YaX o ->cut<=clock t ->P s ->P t.
Hypothesis Calls:forall a f xs u b ls rt o t,callee f=true ->lreach root en a u ->YJ a f xs ->QJ.entry_call u f xs b ls rt ->let call:=set_locals ls(dec_clock u)in evaluate(b,call)=(o,t) ->Yah o ->cut<=clock t ->P call ->P t.
Lemma lexical_done p s o t:Yfm phrase callee p=true ->lreach root en p s ->evaluate(p,s)=(o,t) ->YaX o ->cut<=clock t ->P s ->P t.
Proof.
intros Ok At Run Flow Cut Ps.
pose proof(path_mapped _ _ _ _ M(Y8 _ _ _ _ At))as Ms.
refine(YEx p s P phrase callee Ms Same _ _ Ok o t Ps Run Flow).
- intros a Hit u r z Lex Pu E Fl;pose proof(YaP _ _ _ _(Y8 _ _ _ _ Lex))as Time.
rewrite Run,E in Time;cbn[snd]in Time;exact(Atom a u r z Hit(Yqu _ _ _ _ _ _ At Lex)E Fl ltac:(lia)Pu).
- intros a f xs Ok1 Here u b ls rt r z Lex Pu Enter E Fl.
pose proof(Ybz _ _ _ _ _ _ _ _ _(Y8 _ _ _ _ Lex)Here Enter)as Inside.
pose proof(YaP _ _ _ _ Inside)as Time;rewrite Run,E in Time;cbn[snd]in Time.
exact(Calls a f xs u b ls rt r z Ok1(Yqu _ _ _ _ _ _ At Lex)Here Enter E Fl ltac:(lia) (Same u(set_locals ls(dec_clock u))(path_mapped _ _ _ _ Ms(Y8 _ _ _ _ Lex))eq_refl eq_refl eq_refl Pu)).
Qed.
Lemma child_clock p(s:state 64 F)q u:child_run p s q u ->clock u<=clock s.
Proof.
destruct 1;cbn[set_var set_locals dec_clock set_clock clock];try lia;repeat match goal with E:evaluate _=_|-_=>apply evaluate_clock in E;cbn[set_var set_locals dec_clock set_clock clock]in E end;lia.
Qed.
  Theorem lexical_walk q u:Yfm phrase callee root=true ->P en ->lreach root en q u ->cut<=clock u -> (Yfm phrase callee q=true/\P u) \/exists a v,phrase a=true/\reached a v q u.
Proof.
intros Check Init At;induction At as[|p s q u At IH Step];intro Cut;[left;auto|].
pose proof(child_clock _ _ _ _(Ys6 _ _ _ _ Step))as Le.
destruct(IH ltac:(lia))as[(Ok&Ps)|(a&v&Hit&In)].
2:{ right;exists a,v;split;[exact Hit|exact(reached_child _ _ _ _ _ _ In(Ys6 _ _ _ _ Step))]. }
pose proof(path_mapped _ _ _ _ M(Y8 _ _ _ _ At))as Ms;pose proof At as Lex.
destruct(phrase p)eqn:Hit.
{ right;exists p,s;split;[exact Hit|exact(reached_child _ _ _ _ _ _(reached_root _ _)(Ys6 _ _ _ _ Step))]. }
left.
pose proof Step as Step0;destruct Step;cbn[Yfm]in Ok;rewrite Hit in Ok;repeat rewrite andb_true_iff in Ok.
- exact(conj Ok(Same s(set_var x val s)Ms eq_refl eq_refl eq_refl Ps)).
- exact(conj(proj1 Ok)Ps).
- exact(conj(proj2 Ok)(lexical_done _ _ _ _(proj1 Ok)(lrs _ _ _ _ _ _ Lex(l_seql _ _ _))H I Cut Ps)).
- destruct Ok as[A B];destruct(negb _);auto.
- exact(conj(proj2 Ok)(Same s(dec_clock s)Ms eq_refl eq_refl eq_refl Ps)).
- destruct Ok as[Ord Body];split;[cbn[Yfm];now rewrite Hit,Ord,Body|].
destruct H3 as[->|Next];[|subst r;pose proof(YfU p Ord _ _ _ H2)as Exit;contradiction].
exact(lexical_done _ _ _ _ Body(lrs _ _ _ _ _ _ Lex(l_wbody _ _ _ _ H H0 H1))H2 I Cut(Same s(dec_clock s)Ms eq_refl eq_refl eq_refl Ps)).
- discriminate.
- destruct Ok as[K B];split;[exact B|].
pose proof(Ybz _ _ _ _ f args _ _ _(Y8 _ _ _ _ At)(conj eq_refl eq_refl)H)as Inside.
refine(Same u(set_var key val(set_locals(locals s)u))(YI _ _ _ _ H0(path_mapped _ _ _ _ M Inside))eq_refl eq_refl eq_refl _).
exact(Calls _ f args s body ls rt _ u K Lex(conj eq_refl eq_refl)H H0 I Cut(Same s(set_locals ls(dec_clock s))Ms eq_refl eq_refl eq_refl Ps)).
Qed.
End Site.
Local Opaque evaluate Yi guestAst.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Local Abbreviation opcode:=(Yh guestFn_op_selfdestruct).
Local Abbreviation move:= (Yh guestFn_move_ether).
Theorem placed_dispatch input ctxt s0 k(s u:S)p ws bs item kb pl rows n bo arr tx log builder msg fence first:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in reached QG.entry_call start Yz s ->reached Yz s p u ->Ya1 start ws ->Yak s bs pl rows n bo arr tx log builder msg fence first ->YoV s ws item kb bs pl rows n bo arr tx log builder msg fence first ->Ycm u ws bs ->slab_seen u.
Proof.
intros D start Site At Work Ts(Place&Pref)Place2.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YQ _ _ _ D)).
assert(Lim:w2n bs<=w2n Yy/\FLOOKUP(globals s)(strlit "bs")=Some(ValWord bs)).
{ pose proof Ts as(hp&_&_&_&_&_&L&A1&A2&A3&A4&A5&Bs&_);split;[lia|exact Bs]. }
pose proof(dispatch_ws _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Pref)as Ws.
destruct(dispatch_slab input ctxt s0 k s ws bs D Site(proj2 Lim) (proj1 Lim)Work Place Ws)as(b2&w2&ch&nb&ki&li&Gb&Fo).
pose proof(dispatch_keys s u p(proj1(path_mapped _ _ _ _ M Site))At)as Keys.
destruct Fo as(W&Nb& (Ka&Kb&Kr) &_&_&_&_&_&_&_&Fr&Nw).
rewrite Ws in W;injection W as<-.
refine(placed_slab u ws bs nb Place2 _ _ _ _ Fr Nw(proj1 Lim)).
- rewrite Keys by(left;reflexivity);exact(proj2 Lim).
- rewrite Keys by(right;left;reflexivity);exact Ws.
- rewrite Keys by(right;right;left;reflexivity);exact Nb.
- split;[rewrite Keys by(right;right;right;left;reflexivity);exact Ka|split;[rewrite Keys by(right;right;right;right;left;reflexivity);exact Kb|exact Kr]].
Qed.
Theorem move_entry_placed input ctxt s0 k sys ws item items address lo kb lower en bs pl rows n bo arr tx log buf msg fence first sender recipient:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in let main:=Yz in let builder:=BuilderKeyBuffer buf in let Step:=@Yut HostMemory.HostMemory bs pl rows n bo arr tx log buf address msg fence first lo kb ws item items in reached QG.entry_call start main sys ->reached main sys move en ->Ya1 start ws ->YpC log items item ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->late_run lower move en ->Ybu en bs pl rows n bo arr tx log builder msg fence first ->FLOOKUP(globals en)(strlit "journal")=Some(ValWord log) ->Ya en(strlit "sender")sender ->Ya en(strlit "recipient")recipient ->Ycp bs tx msg fence first en sender ->Ycv bs recipient ->Step en ->all_reads(placed_at ws bs)move en.
Proof.
intros D start main builder Step Sys Site Work Gap U P Cut Live Journal Sender Recipient SR RR Old.
pose proof(reached_trans _ _ _ _ _ _ Sys Site)as Pro.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YQ _ _ _ D)).
destruct ProofBatch0087.Qsi.journal_entry_checks as(_&_&_&Closed&Good).
destruct(Yfu _ _ _ Closed _ _ _ _(proj1 M)Good move_initialized Pro)as(q&st&Q&Init&Path).
pose proof(Yc7 Yeg _ _ _ _(proj1 M)Init Q)as In;rewrite unique_initialized_tail in In;destruct In as[<-|[]].
pose proof(YN _ _(proj1 M)_ _ Init)as C.
pose proof(proj1 Live)as(h&old&fresh&warm&Ptr&_&Limit&Positive&Tx&Fence&Fits&Bound&B&T&_).
destruct(YyF input ctxt s0 k st move en bs tx D Init Path B T Positive)as(j&AfterKey&BeforeTx&J).
destruct journal_globals_fixed as((JStable&JK) & (CapStable&CK)).
rewrite(proj2(Yaf _ _ JK _ _ _ _ C JStable Path)),J in Journal;injection Journal as<-.
destruct(initialized_block_key_address input ctxt s0 k st D Init)as(block&BG&Key).
rewrite(proj2(Yaf _ _(proj1 block_pointer_after_init)_ _ _ _ C(proj2 block_pointer_after_init)Path)),BG in B;injection B as<-.
destruct initialized_tail_checked as(_&_&_&_&Stable&Keeps&_).
destruct(YDq input ctxt s0 k st D Init)as(sk&_&block' &table&B' &_&Sponge&_).
rewrite BG in B';injection B' as<-.
destruct(Yyj start st M(Yaa _ _ _ D)Init)as(buf' &log' &stop& (_&JJ&Cap&_) &_).
assert(Above:w2n block+80<=w2n(YE block))by(apply Yk3;lia).
assert(Order:Yaj block tx)by(split;lia).
assert(Buf:FLOOKUP(globals en)sk_key=Some(ValWord(YE block)))by(rewrite(proj2(Yaf _ _ Keeps _ _ _ _ C Stable Path));exact Key).
assert(Before:w2n block+80<=w2n j)by lia.
assert(Log:FLOOKUP(globals en)(strlit "journal")=Some(ValWord j))by(rewrite(proj2(Yaf _ _ JK _ _ _ _ C JStable Path));exact J).
assert(Cap0:FLOOKUP(globals en)(strlit "journal_cap")=Some(ValWord(n2w YbQ)))by(rewrite(proj2(Yaf _ _ CK _ _ _ _ C CapStable Path));exact Cap).
exact(transfer_reads_placed input ctxt s0 k ws item items en lower buf address lo kb block pl rows n bo arr tx j msg fence first sender recipient D Pro Work Gap AfterKey Old Live U P Cut Sponge Sender Recipient(YBn _ _ _ _ _ _ _ SR) (or_introl RR)Order Buf Before BeforeTx Log Cap0).
Qed.
Theorem destruct_move_placed input ctxt initial k address lo kb ws item items s root stack ev rec tail l bs pl rows n bo arr tx log buf msg fence first a b lower:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some initial ->let boot:=set_clock k initial in let main:=Yz in let builder:=BuilderKeyBuffer buf in let Step:=@Yut HostMemory.HostMemory bs pl rows n bo arr tx log buf address msg fence first lo kb ws item items in Ya1 boot ws ->YpC log items item ->reached QG.entry_call boot main s ->YC QG.entry_call boot lower ->YB QG.entry_call boot lower ->w2n bs+80<=w2n log ->w2n log+YP<=w2n tx ->mapped s ->eval s Yar=Some(ValWord(n2w 255)) ->Yco s root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b s ->YcA bs tx msg fence first s ev ->Yaj bs tx ->w2n YG<=w2n bs ->lower<=clock(snd(evaluate(main,s))) ->Ybu s bs pl rows n bo arr tx log builder msg fence first ->FLOOKUP(globals s)(strlit "journal")=Some(ValWord log) ->forall h site args x body ls rt,reached Yz s opcode h ->Yj h=Yj s ->lreach opcode h site x ->YJ site(strlit "move_ether")args ->Step x ->QJ.entry_call x(strlit "move_ether")args body ls rt ->late_run lower body(set_locals ls(dec_clock x)) ->all_reads(placed_at ws bs)body(set_locals ls(dec_clock x)).
Proof.
intros D boot main builder Step Work Gap Sys U P Before After M Fetch B Loc Order Floor Time Init Journal.
intros h site args x body ls rt Hit Eq At Here Old En Late.
pose proof(path_mapped _ _ _ _ M Hit)as Mh.
pose proof(Yd0 s h bs pl rows n bo arr tx log builder msg fence first(f_equal(@Yx _)Eq)(f_equal(@memaddrs 64 _)Eq)(f_equal(@be 64 _)Eq)Init)as Ih.
destruct(YgoF input ctxt initial k main s h x s root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b site args lower D Sys Hit U P Mh Eq(Ygj s s h root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b Eq B)Loc Floor Order Time Ih At Here)as(Ix&key&Sender&SR&Recipient&RR& ->).
pose proof(Y8 _ _ _ _ At)as Path.
pose proof(path_mapped _ _ _ _ Mh Path)as Mx.
pose proof(YeF _ _ _ _ _ _ _ _ _ Path Here En)as Into.
assert(Jx:FLOOKUP(globals x)(strlit "journal")=Some(ValWord log)).
{ assert(Keep:keeps_key(strlit "journal")YdE opcode=true)by(vm_compute;reflexivity).
rewrite(proj2(Yaf _ _(proj2(proj1 journal_globals_fixed))_ _ _ _(proj1 Mh)Keep Path)).
exact(eq_trans(f_equal(fun st=>FLOOKUP(globals st)(strlit "journal"))Eq)Journal). }
destruct En as(vs&Read&L&_).
cbn[extra.OPT_MMAP eval]in Read;unfold Ya in Sender,Recipient;rewrite Sender,Recipient in Read.
destruct(FLOOKUP(locals x)(strlit "bal"))as[amount|]eqn:A in Read;[injection Read as<-|discriminate Read].
assert(Fn:FLOOKUP Yi(strlit "move_ether")=Some([(strlit "sender",One);(strlit "recipient",One);(strlit "amount",Comb[One;One;One;One])],(Yh guestFn_move_ether,One)))by(vm_compute;reflexivity).
unfold lookup_code in L;rewrite(proj1 Mx),Fn in L;destruct(_&&_)%bool in L;[injection L as<- <- _|discriminate L].
lazymatch type of Late with late_run _ _ ?st=>set(y:=st)in*end.
exact(move_entry_placed input ctxt initial k s ws item items address lo kb lower y bs pl rows n bo arr tx log buf msg fence first key(ev+n2w 240)%w D Sys(reached_trans _ _ _ _ _ _ Hit Into)Work Gap U P Late(Yd0 x y bs pl rows n bo arr tx log builder msg fence first eq_refl eq_refl eq_refl Ix)Jx eq_refl eq_refl(YgB x y bs tx msg fence first key(Ya0 x y bs tx msg fence first eq_refl)SR)RR(YDS bs pl rows n bo arr tx log buf address msg fence first lo kb ws item items Before After x y eq_refl Old)).
Qed.
Theorem destruct_slab_any input ctxt s0 k(s h:S)ev rec lower bs pl rows n bo arr tx log buf msg fence first root stack tail l hp ws kb item address inner lo:let builder:=BuilderKeyBuffer buf in evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in YC QG.entry_call start lower ->YB QG.entry_call start lower ->reached QG.entry_call start Yz s ->eval s Yar=Some(ValWord(n2w 255)) ->late_run lower Yz s ->YfM s bs pl rows n bo arr tx log builder msg fence first ->Ybi s ev msg ->YcA bs tx msg fence first s ev ->FLOOKUP(globals s)(strlit "journal")=Some(ValWord log) ->Yt9 s ev rec ->w2n bs+80<=w2n log ->w2n log+YP<=w2n tx ->YaC s ev rec tail ->nested_frames root stack((ev,rec)::tail) ->xinv ev rec tail l s ->Yn s hp ->Yad s ev ->Ycx s bs tx msg fence first((ev,rec)::tail) ->Ykl s bs tx msg fence first ev ->Ya1 start ws -> (forall c k,YV item c k ->YU log YP c k) -> (forall q,List.In q inner ->Yau(fun b len=>YcF s ev b len \/YoH ws item b len)q) -> (forall b len,YcF s ev b len ->forall c k,YV item c k ->YU b len c k) -> @Yut HostMemory.HostMemory bs pl rows n bo arr tx log buf address msg fence first lo kb ws item inner s ->reached Yz s opcode h ->Yj h=Yj s ->sees_slab opcode h.
Proof.
intros builder D start U P Site Fetch Late0 Handler Links Target Journal Fields Before After Chain Nest X Hp Buf C Log Work JGap Sep SepCache Seed Hit Eq.
assert(Cut:lower<=clock(snd(evaluate(Yz,s))))by(destruct(evaluate(Yz,s))as[o0 z0]eqn:E0;exact(Late0 _ _ E0)).
pose proof(late_reached _ _ _ _ _ Late0 Hit)as Late.
pose proof(YkiX input ctxt s0 k s ev rec lower bs pl rows n bo arr tx log buf msg fence first root stack tail l hp ws kb item address inner lo D U P Site Fetch Cut Handler Links Target Journal Fields Before After Chain Nest X Hp Buf C Log Work JGap Sep SepCache)as Writers.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YQ _ _ _ D)).
pose proof(path_mapped _ _ _ _ M Site)as Ms;pose proof(path_mapped _ _ _ _ Ms Hit)as Mh.
pose proof Handler as(Floor&Order&Handles).
pose proof Fields as(rt0&sk&rest&ll&bs0&pl0&rows0&n0&bo0&arr0&tx0&lg&tag&old&f0&low&a0&b0& (_&_& (Startup&_&Access&_) &_) &_& (R0&Reads&FieldsR&Linked) &_).
pose proof(proj1(proj1 Handles))as Tables.
pose proof Tables as(_&_&_&_&_&_&_&_&_&_&_&_&Bs&Ts&_).
destruct R0 as(_&_&_&_&_&_&_&_&_&_&_&_&Bs0&Ts0&_).
rewrite Bs in Bs0;injection Bs0 as<-;rewrite Ts in Ts0;injection Ts0 as<-.
assert(B:Yco s root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a0 b0 s).
{ exact(conj Nest(conj(conj X(conj C(fun _ _=>eq_refl)))(conj(conj Startup(conj Tables(conj Access Links)))Handles))). }
assert(Init:Ybu s bs pl rows n bo arr tx log builder msg fence first)by exact(conj Tables(conj Reads(conj FieldsR Linked))).
assert(Gap:YpC log inner item).
{ intros b1 len c size[(-> & ->)|(q&I&Seg)]Cell.
- exact(JGap c size Cell).
- pose proof(Sep q I c size b1 len(or_intror(or_intror Cell))Seg)as Away;unfold YU in*;tauto. }
assert(Fr:YH ev)by exact(proj1(proj1(YaK _ _ _ Nest))).
set(Step:=@Yut HostMemory.HostMemory bs pl rows n bo arr tx log buf address msg fence first lo kb ws item inner)in*.
pose proof(@YDS HostMemory.HostMemory bs pl rows n bo arr tx log buf address msg fence first lo kb ws item inner Before After)as Keep.
pose proof(@YTY HostMemory.HostMemory bs pl rows n bo arr tx log buf address msg fence first lo kb ws item inner Before After)as Move.
fold Step in Keep,Move.
assert(Ev:FLOOKUP(globals h)(strlit "ev")=Some(ValWord ev))by(rewrite(f_equal(@globals 64 _)Eq:globals h=globals s);exact(proj1 Startup)).
assert(Active:forall q x,lreach opcode h q x ->FLOOKUP(globals x)(strlit "ev")=Some(ValWord ev)).
{ intros q x L;exact(eq_trans(proj2(Yo2 _ _(proj1 active_writer_table)_ _ _ _(proj1 Mh)Yvw L))Ev). }
assert(Same:forall x z:S,mapped x ->Yx z=Yx x ->memaddrs z=memaddrs x ->be z=be x ->Step x ->Step z).
{ intros x z Mx G Dm Be0;apply(Move x z);refine(conj(f_equal snd G)(conj Dm(conj Be0 _)));intros;now rewrite(f_equal fst G:memory z=memory x). }
assert(Atom:forall q x o z,YI8 q=true ->lreach opcode h q x ->evaluate(q,x)=(o,z) ->YaX o ->lower<=clock z ->Step x ->Step z).
{ intros q x o z Check L Bd Fl _;exact(Move x z(YgQI h x z ev q o(proj1 Mh)(Active q x L)Fr Check L Bd Fl)). }
assert(Calls:forall q f xs u b1 ls rt o z,Yzv f=true ->lreach opcode h q u ->YJ q f xs ->QJ.entry_call u f xs b1 ls rt ->let call:=set_locals ls(dec_clock u)in evaluate(b1,call)=(o,z) ->Yah o ->lower<=clock z ->Step call ->Step z).
{ intros site f args x body ls rt o z Check L Here En call Bd Fl Lz Pc.
pose proof(Y8 _ _ _ _ L)as At.
pose proof(path_mapped _ _ _ _ Mh At)as Mx.
assert(Px:Step x)by(exact(Keep call x eq_refl Pc)).
unfold Yzv in Check;repeat rewrite orb_true_iff in Check;destruct Check as[[[Read|Gas]|Mask]|W].
+destruct En as(vs&_&Lk&_);rewrite(proj1 Mx)in Lk.
pose proof(Yb3 8 f Read vs body ls rt Lk(set_locals ls(dec_clock x))z o(proj1 Mx)Bd)as Eq1.
destruct(evaluate_invariants _ _ _ _ Bd)as(D1&_&B1&_).
refine(Move x z(conj(f_equal snd Eq1)(conj D1(conj B1 _)))Px);intros;now rewrite(f_equal fst Eq1:memory z=memory x).
+exact(Move x z(YU0 x z ev f args body ls rt o Mx Fr(Active site x L)Gas En Bd Fl)Px).
+apply bool_decide_spec in Mask;subst f.
exact(Move x z(YSx x ev(strlit "to_address_masked")args 0 body ls rt o z eq_refl Mx Fr(Active site x L)En Bd Fl)Px).
+apply Ync in W.
pose proof((proj1(List.forallb_forall _ _))YgQJ f W)as Quiet.
destruct(YcD _ _ _ _ _ _ _ _(proj1 Mx)Quiet En Bd Fl)as(v& ->).
exact(proj1(Writers h site f args x body ls rt v z Hit Eq W L Here Px En Bd Lz)). }
pose proof(Keep s h Eq Seed)as Ph.
refine(Qdgz.ready_lexical YlJa opcode h(proj1 Mh)YlJb _).
intros f c x args b1 ls rt Nf Ac0 Here En.
pose proof(Y8 _ _ _ _ Ac0)as Ac.
pose proof(Ybz _ _ _ _ _ _ _ _ _ Ac Here En)as Inside.
pose proof(path_mapped _ _ _ _ Mh Ac)as Mx.
pose proof(Ygj s s h root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a0 b0 Eq B)as Bh.
assert(Lx:lower<=clock x).
{ destruct(evaluate(c,x))as[o z]eqn:Ex;pose proof(evaluate_clock _ _ _ _ Ex);pose proof(late_reached _ _ _ _ _ Late Ac _ _ Ex);lia. }
unfold named,YlJa in Nf;cbn[existsb]in Nf;rewrite !orb_true_iff,!bool_decide_spec in Nf.
assert(Px:Step x).
{ destruct(lexical_walk opcode h Step lower YI8 Yzv Mh Same Atom Calls c x destruct_checked Ph Ac0 Lx)as[(_&Px)|(a&v&Leaf&In)];[exact Px|].
rewrite(leaf_alone a v c x Leaf In)in Here;destruct(leaf_no_call a _ args Leaf Here). }
pose proof(fun p u At=>placed_dispatch input ctxt s0 k s u p ws bs item kb pl rows n bo arr tx log builder msg fence first D Site At Work Tables(proj2 Seed))as Seen.
assert(Sx:slab_seen x)by exact(Seen c x(reached_trans _ _ _ _ _ _ Hit Ac)(proj1(proj2 Px))).
pose proof(seen_frame x(set_locals ls(dec_clock x))Sx eq_refl)as Se.
destruct Nf as[->|[->|[->|Nf]]];[| | |discriminate Nf].
- intros t0 Rt.
refine(Seen _ t0(reached_trans _ _ _ _ _ _ Hit(reached_trans _ _ _ _ _ _ Inside Rt))_).
exact(proj1((destruct_move_placed input ctxt s0 k address lo kb ws item inner s root stack ev rec tail l bs pl rows n bo arr tx log buf msg fence first a0 b0 lower D Work Gap Site U P Before After Ms Fetch B Target Order Floor Cut Init Journal h c args x b1 ls rt Hit Eq Ac0 Here Px En(late_reached _ _ _ _ _ Late Inside))t0 Rt)).
- rewrite(Qca.entry_body x _ _ _ _ _(proj1 Mx)En);exact(alive_seen(set_locals ls(dec_clock x)) (proj1 Mx)Se).
- rewrite(Qca.entry_body x _ _ _ _ _(proj1 Mx)En);exact(get_account_seen(set_locals ls(dec_clock x)) (proj1 Mx)Se).
Qed.
End Qdh0.
Module Qdh1.
Import asm.
Import Qai.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import QN QT QJ QU.
Import Parameters.
Import Qaj QQ QY QG.
Import SourceSemantics.
Import Qbu Qap Qac QiD QiZ Qar Qbj Qab.
Import extra.
Import Qfa Qak QbIM Qbo Qgu Qfx QbF.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import QiD QbIM Qas QT QU Qap QQ Qhl Qbu Qab Qbj QN Qat QaT QVT.
Import Parameters.
Import SourceSemantics.
Import extra.
Import alignment.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import Qfa QiD QbIR QYN QbIM Qs6 Qas Qgu QU Qee QbD Qbo QQ QbF Qbu Qfx Qac Qai QJ Qab Qaj Qbj QY QN QG Qar QVT QbWT QbWU.
Import Parameters.
Import SourceSemantics.
Import extra.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import Qfa QiD QYN Qas QT QU Qap QbD QQ Qbu Qac Qe0 QJ Qab Qaj QN Qat QdU Qak QVT.
Import Parameters.
Import SourceSemantics.
Import extra.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import QiD QbIX QbTO Qas QT QU Qi9 Qee QbD QQ Qbu Qac Qai QJ Qab Qaj Qbj QY QN QG QdU Qak Qar QVT QbWT QbWU QbWj.
Import Parameters.
Import SourceSemantics.
Import extra.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import SourceSemantics Parameters.
Import extra.
Import alignment.
Import lemmas.
Import Ast.
Import Parameters.
Import SourceSemantics.
Import QYI Qll QZX Qnu QZP Q0V.
Import QIF Q0B Q0A QZO QUq QYe QXG QZw QWj Q0b Q1l QO0 Qhl Qaj Qbj QaT Q0Q QR6 QEF Qra QSr QL7 Qbo Qsv Qa7 QkF QiM Qat QHf QT QU QbD Qpf QbF Qbu Qac Qai Qab QX7 QlZ Q09 Qfb QY Qar Qas QWb Qi9 Qap QQ Qaq QJ QyE QoQ QN QG Qak QC0 QQ0 Q1i QXf QTK QPE Q1o Q1n Q1m QyF.
Import QLQ QaM SiteTracker QJg QOk Qsz QYH QXF QSU Qdl QKi.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics.
Import HostMemory.
Import SourceSemantics.
Import ffi.
Import Base.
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
Import Classical_Prop FunctionalExtensionality PropExtensionality.
Import list rich_list.
Import FunctionalExtensionality PropExtensionality.
Import List.
Import SourceSemantics Parameters.
Import QpG Qno Qdl Qap QbD Qbu QhV Qqv Qll QrK QrJ QrB QrO QvC Qfb.
Import QuQ QrQ.
Import QfL QhE QkQ Qv9 QrG Qoo Qlp Qol.
Import BBCopy.
Import QY Qab Qq1 QoF QqG Qoz.
Import Qas QU FrameIterationWork Qa3 QaP QQ QaH Qai QJ Qaj Qqt QnZ Qlj Qne QhK QgQ Qh4 Qn6 QqK QpB Qi4 QcG QN QG Qa2.
Import QpX Qo7 QcJ QfI QqC Qn8 QgZ Qbp Qac QT QnK Qoi QoJ Qq6 QiV QhO.
Import Qap.
Import SiteTracker.
Import QdH Qcs QaX QhD Qjc QcG Qke QcJ Qh4 Qrs QhO Qqc Qp7 Qp5 Qp6.
Import QU.
Import Qa3 QmW Qkh QfW Qfp Ql5 QfY Qa2 QoP Qbp QaP Qjv QgZ.
Import QT Qil QiK QnN QmD Qn2 QbF QaH Qac QmV QjF Qna QY Qng Qak Qpd Qgs.
Import BBPc BBJump BBSwap BBCopy Qee Qj5.
Import Qrn Qrt Qrk Qqg QtX QsG QeW Qmz.
Import QcK QkQ Qu0 QvX.
Import QvT IRBackCapBuilderShift QhE.
Import Qvc.
Import Qdl Qas FrameIterationWork QbD QQ Qbu QhV Qai QJ Qab Qvk Qru QfI Qfb Qpn QN QG QdU Qar.
Import QkF Qat Qux QiM QtI QyF QAO QxZ QPL QlM Quo QEm.
Import byte.
Import QiD QE4 QDe QpI Qdx Qbo QAL Qwz Qby QGk QGl QDs QGL Qy3 QlZ QIC QID QIz QIK QD3 QFj Qbj QH8 Qxd QCp Qaq QoQ Qsv Qzv.
Import QCi QJu MessageFields.
Import Qa7 QFf Qyi QIU QFY QyV QHw QC1 QHr QJj Qw7 Qzi QJC QjJ QS4 QiZ QK4 QaM QgI Qra QD9 QDQ Qpf QFd QyE QEI.
Import string.
Import mlstring.
Import panLang.
Import ffi.
Import Base.
Import extra.
Import GasLimit.
Import Submission.
Import Relations.
Import panSem.
Import lemmas.
Import asm.
Import finite_map alist.
Import panProps.
Import words alignment.
Import option.
Import ZArith.
Import Classical.
Import SourceAllocation.
Import Ast HostMemory.
Import Challenge NatE Observations SubmissionModel.
Import pan_commonProps.
Import Classical_Prop.
Import list rich_list.
Import FunctionalExtensionality PropExtensionality.
Import List.
Import SourceSemantics Parameters.
Import QpG Qno Qqv Qll QrK QrJ QrB QrO QvC QuQ QrQ QfL Qv9 QrG Qoo Qlp Qol Qq1 QoF QqG Qoz Qaj Qqt QnZ Qlj Qne QhK QgQ Qn6 QqK QpB Qi4 QpX Qo7 QqC Qn8 QnK Qoi QoJ Qq6 QiV Qap.
Import SiteTracker QdH Qcs QaX.
Import QhD Qjc QcG Qke QcJ Qh4 Qrs QhO Qqc Qp7 Qp5 Qp6 QU Qa3 QmW Qkh QfW Qfp Ql5 QfY Qa2 QoP Qbp QaP Qjv QgZ QT Qil QiK QnN QmD Qn2 QbF QaH Qac QmV QjF Qna QY Qng Qak Qpd Qgs.
Import BBPc BBJump BBSwap BBCopy Qee Qj5.
Import Qrn Qrt Qrk Qqg QtX QsG QeW Qmz QcK QkQ.
Import Qu0 QvX QvT IRBackCapBuilderShift.
Import QhE Qvc Qdl Qas.
Import FrameIterationWork QbD QQ Qbu QhV Qai.
Import QJ Qab Qvk Qru QfI Qfb Qpn QN QG QdU Qar QkF Qat Qux QiM QtI Qkm.
Import QAM QxZ QRW QlM Qsz Quo QMw QCC.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics.
Import HostMemory.
Import SourceSemantics.
Import ffi.
Import Base.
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
Import Classical_Prop FunctionalExtensionality PropExtensionality.
Import list rich_list.
Import FunctionalExtensionality PropExtensionality.
Import List.
Import SourceSemantics Parameters.
Import QpG Qno Qdl Qap QbD Qbu QhV Qqv Qll QrK QrJ QrB QrO QvC Qfb.
Import QuQ QrQ.
Import QfL QhE QkQ Qv9 QrG Qoo Qlp Qol.
Import BBCopy.
Import QY Qab Qq1 QoF QqG Qoz.
Import Qas QU FrameIterationWork Qa3 QaP QQ QaH Qai QJ Qaj Qqt QnZ Qlj Qne QhK QgQ Qh4 Qn6 QqK QpB Qi4 QcG QN QG Qa2.
Import QpX Qo7 QcJ QfI QqC Qn8 QgZ Qbp Qac QT QnK Qoi QoJ Qq6 QiV QhO.
Import Qap.
Import SiteTracker.
Import QdH Qcs QaX QhD Qjc QcG Qke QcJ Qh4 Qrs QhO Qqc Qp7 Qp5 Qp6.
Import QU.
Import Qa3 QmW Qkh QfW Qfp Ql5 QfY Qa2 QoP Qbp QaP Qjv QgZ.
Import QT Qil QiK QnN QmD Qn2 QbF QaH Qac QmV QjF Qna QY Qng Qak Qpd Qgs.
Import BBPc BBJump BBSwap BBCopy Qee Qj5.
Import Qrn Qrt Qrk Qqg QtX QsG QeW Qmz.
Import QcK QkQ Qu0 QvX.
Import QvT IRBackCapBuilderShift QhE.
Import Qvc.
Import Qdl Qas FrameIterationWork QbD QQ Qbu QhV Qai QJ Qab Qvk Qru QfI Qfb Qpn QN QG QdU Qar.
Import QkF Qat Qux QiM QtI QyF QAO QxZ QPL QlM Quo QEm.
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
Import Qap Qfp QQ QbF Qac Qai QJ Qaj QQz QY QN QG QYd Qdl Qw7 QWL QC0 QQv QCC Qsz.
Import SiteTracker.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics.
Import HostMemory.
Import SourceSemantics.
Import ffi.
Import Base.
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
Import Classical_Prop FunctionalExtensionality PropExtensionality.
Import list rich_list.
Import FunctionalExtensionality PropExtensionality.
Import List.
Import SourceSemantics Parameters.
Import QpG Qno Qdl Qap QbD Qbu QhV Qqv Qll QrK QrJ QrB QrO QvC Qfb.
Import QuQ QrQ.
Import QfL QhE QkQ Qv9 QrG Qoo Qlp Qol.
Import BBCopy.
Import QY Qab Qq1 QoF QqG Qoz.
Import Qas QU FrameIterationWork Qa3 QaP QQ QaH Qai QJ Qaj Qqt QnZ Qlj Qne QhK QgQ Qh4 Qn6 QqK QpB Qi4 QcG QN QG Qa2.
Import QpX Qo7 QcJ QfI QqC Qn8 QgZ Qbp Qac QT QnK Qoi QoJ Qq6 QiV QhO.
Import Qap.
Import SiteTracker.
Import QdH Qcs QaX QhD Qjc QcG Qke QcJ Qh4 Qrs QhO Qqc Qp7 Qp5 Qp6.
Import QU.
Import Qa3 QmW Qkh QfW Qfp Ql5 QfY Qa2 QoP Qbp QaP Qjv QgZ.
Import QT Qil QiK QnN QmD Qn2 QbF QaH Qac QmV QjF Qna QY Qng Qak Qpd Qgs.
Import BBPc BBJump BBSwap BBCopy Qee Qj5.
Import Qrn Qrt Qrk Qqg QtX QsG QeW Qmz.
Import QcK QkQ Qu0 QvX.
Import QvT IRBackCapBuilderShift QhE.
Import Qvc.
Import Qdl Qas FrameIterationWork QbD QQ Qbu QhV Qai QJ Qab Qvk Qru QfI Qfb Qpn QN QG QdU Qar.
Import QkF Qat Qux QiM QtI QyF QAO QxZ QPL QlM Quo QEm.
Import byte.
Import QiD QE4 QDe QpI Qdx Qbo QAL Qwz Qby QGk QGl QDs QGL Qy3 QlZ QIC QID QIz QIK QD3 QFj Qbj QH8 Qxd QCp Qaq QoQ Qsv Qzv.
Import QCi QJu MessageFields.
Import Qa7 QFf Qyi QIU QFY QyV QHw QC1 QHr QJj Qw7 Qzi QJC QjJ QS4 QiZ QK4 QaM QgI Qra QD9 QDQ Qpf QFd QyE QEI.
Import GasLimit.
Import Challenge NatE Observations SubmissionModel.
Import Classical_Prop.
Import QpG Qno Qqv Qll QrK QrJ QrB QrO QvC QuQ QrQ QfL Qv9 QrG Qoo Qlp Qol Qq1 QoF QqG Qoz Qaj Qqt QnZ Qlj Qne QhK QgQ Qn6 QqK QpB Qi4 QpX Qo7 QqC Qn8 QnK Qoi QoJ Qq6 QiV Qap.
Import SiteTracker QdH Qcs QaX.
Import QhD Qjc QcG Qke QcJ Qh4 Qrs QhO Qqc Qp7 Qp5 Qp6 QU Qa3 QmW Qkh QfW Qfp Ql5 QfY Qa2 QoP Qbp QaP Qjv QgZ QT Qil QiK QnN QmD Qn2 QbF QaH Qac QmV QjF Qna QY Qng Qak Qpd Qgs.
Import BBPc BBJump BBSwap BBCopy Qee Qj5.
Import Qrn Qrt Qrk Qqg QtX QsG QeW Qmz QcK QkQ.
Import Qu0 QvX QvT IRBackCapBuilderShift.
Import QhE Qvc Qdl Qas.
Import FrameIterationWork QbD QQ Qbu QhV Qai.
Import QJ Qab Qvk Qru QfI Qfb Qpn QN QG QdU Qar QkF Qat Qux QiM QtI Qkm.
Import QAM QxZ QRW QlM Qsz Quo QMw QCC.
Import Parameters SourceSemantics.
Import Qap Qfp QQ QbF Qac Qai QJ Qaj QQz QY QN QG QYd Qdl Qw7 QWL QC0 QQv QCC Qsz.
Import SiteTracker.
Import QSk QdcS QdcR QJe Qcs5.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics.
Import HostMemory.
Import SourceSemantics.
Import ffi.
Import Base.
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
Import Classical_Prop FunctionalExtensionality PropExtensionality.
Import list rich_list.
Import FunctionalExtensionality PropExtensionality.
Import List.
Import SourceSemantics Parameters.
Import QpG Qno Qdl Qap QbD Qbu QhV Qqv Qll QrK QrJ QrB QrO QvC Qfb.
Import QuQ QrQ.
Import QfL QhE QkQ Qv9 QrG Qoo Qlp Qol.
Import BBCopy.
Import QY Qab Qq1 QoF QqG Qoz.
Import Qas QU FrameIterationWork Qa3 QaP QQ QaH Qai QJ Qaj Qqt QnZ Qlj Qne QhK QgQ Qh4 Qn6 QqK QpB Qi4 QcG QN QG Qa2.
Import QpX Qo7 QcJ QfI QqC Qn8 QgZ Qbp Qac QT QnK Qoi QoJ Qq6 QiV QhO.
Import Qap.
Import SiteTracker.
Import QdH Qcs QaX QhD Qjc QcG Qke QcJ Qh4 Qrs QhO Qqc Qp7 Qp5 Qp6.
Import QU.
Import Qa3 QmW Qkh QfW Qfp Ql5 QfY Qa2 QoP Qbp QaP Qjv QgZ.
Import QT Qil QiK QnN QmD Qn2 QbF QaH Qac QmV QjF Qna QY Qng Qak Qpd Qgs.
Import BBPc BBJump BBSwap BBCopy Qee Qj5.
Import Qrn Qrt Qrk Qqg QtX QsG QeW Qmz.
Import QcK QkQ Qu0 QvX.
Import QvT IRBackCapBuilderShift QhE.
Import Qvc.
Import Qdl Qas FrameIterationWork QbD QQ Qbu QhV Qai QJ Qab Qvk Qru QfI Qfb Qpn QN QG QdU Qar.
Import QkF Qat Qux QiM QtI QyF QAO QxZ QPL QlM Quo QEm.
Import Parameters.
Import Parameters SourceSemantics.
Import QD9 QFd QEI QcWF QdNO.
Import Qra Q18 QcWC Qsv QdU Q0m QgV QcRg QSI Q75 Q7n Q4t QcRZ QcRR QcTw QcTx.
Import QcW0 QWa QcN1 QcRe QcTz QcOs QcW1 QdMi QdMh QdMd QdMe QdMb QdMW QdMg QdMf Q8U QcTy QcOg QcOt Q8j Q7K QyV QdMj QdMk QXZ Qyi Q8V Q91 QcRM QcW2 Q1j QcW5 Qru Q4P Qy3 QcOa Qzi Q0f QcK QdMo QdMr QdN0 QkQ QhE QdMl QdN8 QdNS QdNT QDQ Qkm QjJ Qe0 QtI QlM Q76 Quo Qfa QbYy QEF QbcH QL7 QbYx Qfp Qbo Qfx QiD.
Import Qhl Qbj QaT Q0Q QR6 QwK QHf QU QX7 QlZ Q09 Qfb.
Import Qi9 QoQ QWb QSf Qa7 QYI Qll QZX Qnu QZP QIF Qap Q0B Q0A Qak QkF QZO QO0 QbYw Q0V Qas QT QbD Qpf QQ QbF Qbu Qac QUq Qai Qaq QJ Qab Qaj QYe QXG QZw QWj QyE QY QN QG Qar QiM Qat Q0b Q1l QC0 QQ0 Q1i QXf QTK QPE Q1o Q1n Q1m.
Import QLQ QaM SiteTracker QJg QOk Qsz QYH QXF QSU Qdl QKi.
Import QSr QAO QKE QyF.
Import byte.
Import QiD QE4 QDe QpI Qdx Qbo QAL Qwz Qby QGk QGl QDs QGL Qy3 QlZ QIC QID QIz QIK QD3 QFj Qbj QH8 Qxd QCp Qaq QoQ Qsv Qzv.
Import QCi QJu MessageFields.
Import Qa7 QFf Qyi QIU QFY QyV QHw QC1 QHr QJj Qw7 Qzi QJC QjJ QS4 QiZ QK4 QaM QgI Qra QD9 QDQ Qpf QFd QyE QEI.
Import GasLimit.
Import Challenge NatE Observations SubmissionModel.
Import Classical_Prop.
Import QpG Qno Qqv Qll QrK QrJ QrB QrO QvC QuQ QrQ QfL Qv9 QrG Qoo Qlp Qol Qq1 QoF QqG Qoz Qqt QnZ Qlj Qne QhK QgQ Qn6 QqK QpB Qi4 QpX Qo7 QqC Qn8 QnK Qoi QoJ Qq6 QiV QdH Qcs QaX QhD Qjc QcG Qke QcJ Qh4 Qrs QhO Qqc Qp7 Qp5 Qp6 QU Qa3 QmW Qkh QfW Ql5 QfY Qa2 QoP Qbp QaP Qjv QgZ QT Qil QiK QnN QmD Qn2 QaH QmV QjF Qna Qng Qak Qpd Qgs.
Import BBPc BBJump BBSwap BBCopy Qee Qj5.
Import Qrn Qrt Qrk Qqg QtX QsG QeW Qmz QcK QkQ.
Import Qu0 QvX QvT IRBackCapBuilderShift.
Import QhE Qvc Qas.
Import FrameIterationWork QbD Qbu QhV.
Import Qab Qvk Qru QfI Qfb Qpn QdU Qar QkF Qat Qux QiM QtI Qkm.
Import QAM QxZ QRW QlM Quo QMw Qap Qfp QQ QbF Qac Qai QJ Qaj QQz QY QN QG QYd Qdl Qw7 QWL QC0 QQv QCC Qsz.
Import SiteTracker.
Import QSk Qcs5 QEm Qdgv QdcS QdcT QdcR QJe QLQ QAO.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QT QN QU QaQ Qap QeG QaH FrameIterationWork QJ Qab.
Import Parameters.
Import Qby QQ ProtectedGlobal QY.
Import Qfx Qgu Qaq Qac Qfa Qbo.
Import RunInvCont Qi9.
Import SiteEm QiZ PlacedSites Qmp HandlerFam3 Qvw CoreSites2 Qar SiteTracker Qjy Qak Qaj QvR QkO QpM Qa7 Qe0 QsI Qky QxC QaQ Qqf Qbe Qq3 CoreSites3 Qs9 Qk2.
Import alignment.
Import lemmas.
Import list.
Import alist.
Import QEg QEr QZE QQ QFE Qk2 Qe0.
Import Base Classical.
Import words.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Qdx QJ Qaq Qbo Qaj QN SiteTracker Qf0.
Import QQ Qac QY.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qac QQ QG QJ Qaq QY QN QT Qbo QcK Qak.
Import QpI SiteTracker Qdx Qab Qaj.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics.
Import HostMemory.
Import SourceSemantics.
Import ffi.
Import Base.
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
Import Classical_Prop FunctionalExtensionality PropExtensionality.
Import list rich_list.
Import FunctionalExtensionality PropExtensionality.
Import List.
Import SourceSemantics Parameters.
Import QpG Qno Qdl Qap QbD Qbu QhV Qqv Qll QrK QrJ QrB QrO QvC Qfb.
Import QuQ QrQ.
Import QfL QhE QkQ Qv9 QrG Qoo Qlp Qol.
Import BBCopy.
Import QY Qab Qq1 QoF QqG Qoz.
Import Qas QU FrameIterationWork Qa3 QaP QQ QaH Qai QJ Qaj Qqt QnZ Qlj Qne QhK QgQ Qh4 Qn6 QqK QpB Qi4 QcG QN QG Qa2.
Import QpX Qo7 QcJ QfI QqC Qn8 QgZ Qbp Qac QT QnK Qoi QoJ Qq6 QiV QhO.
Import Qap.
Import SiteTracker.
Import QdH Qcs QaX QhD Qjc QcG Qke QcJ Qh4 Qrs QhO Qqc Qp7 Qp5 Qp6.
Import QU.
Import Qa3 QmW Qkh QfW Qfp Ql5 QfY Qa2 QoP Qbp QaP Qjv QgZ.
Import QT Qil QiK QnN QmD Qn2 QbF QaH Qac QmV QjF Qna QY Qng Qak Qpd Qgs.
Import BBPc BBJump BBSwap BBCopy Qee Qj5.
Import Qrn Qrt Qrk Qqg QtX QsG QeW Qmz.
Import QcK QkQ Qu0 QvX.
Import QvT IRBackCapBuilderShift QhE.
Import Qvc.
Import Qdl Qas FrameIterationWork QbD QQ Qbu QhV Qai QJ Qab Qvk Qru QfI Qfb Qpn QN QG QdU Qar.
Import QkF Qat Qux QiM QtI QyF QAO QxZ QPL QlM Quo QEm.
Import Parameters.
Import Parameters SourceSemantics.
Import QD9 QFd QEI QcWF QdNO.
Import Qra Q18 QcWC Qsv QdU Q0m QgV QcRg QSI Q75 Q7n Q4t QcRZ QcRR QcTw QcTx.
Import QcW0 QWa QcN1 QcRe QcTz QcOs QcW1 QdMi QdMh QdMd QdMe QdMb QdMW QdMg QdMf Q8U QcTy QcOg QcOt Q8j Q7K QyV QdMj QdMk QXZ Qyi Q8V Q91 QcRM QcW2 Q1j QcW5 Qru Q4P Qy3 QcOa Qzi Q0f QcK QdMo QdMr QdN0 QkQ QhE QdMl QdN8 QdNS QdNT QDQ Qkm QjJ Qe0 QtI QlM Q76 Quo Qfa QbYy QEF QbcH QL7 QbYx Qfp Qbo Qfx QiD.
Import Qhl Qbj QaT Q0Q QR6 QwK QHf QU QX7 QlZ Q09 Qfb.
Import Qi9 QoQ QWb QSf Qa7 QYI Qll QZX Qnu QZP QIF Qap Q0B Q0A Qak QkF QZO QO0 QbYw Q0V Qas QT QbD Qpf QQ QbF Qbu Qac QUq Qai Qaq QJ Qab Qaj QYe QXG QZw QWj QyE QY QN QG Qar QiM Qat Q0b Q1l QC0 QQ0 Q1i QXf QTK QPE Q1o Q1n Q1m.
Import QLQ QaM SiteTracker QJg QOk Qsz QYH QXF QSU Qdl QKi.
Import QSr QAO QKE QyF.
Import byte.
Import QiD QE4 QDe QpI Qdx Qbo QAL Qwz Qby QGk QGl QDs QGL Qy3 QlZ QIC QID QIz QIK QD3 QFj Qbj QH8 Qxd QCp Qaq QoQ Qsv Qzv.
Import QCi QJu MessageFields.
Import Qa7 QFf Qyi QIU QFY QyV QHw QC1 QHr QJj Qw7 Qzi QJC QjJ QS4 QiZ QK4 QaM QgI Qra QD9 QDQ Qpf QFd QyE QEI.
Import GasLimit.
Import Challenge NatE Observations SubmissionModel.
Import Classical_Prop.
Import QpG Qno Qqv Qll QrK QrJ QrB QrO QvC QuQ QrQ QfL Qv9 QrG Qoo Qlp Qol Qq1 QoF QqG Qoz Qqt QnZ Qlj Qne QhK QgQ Qn6 QqK QpB Qi4 QpX Qo7 QqC Qn8 QnK Qoi QoJ Qq6 QiV QdH Qcs QaX QhD Qjc QcG Qke QcJ Qh4 Qrs QhO Qqc Qp7 Qp5 Qp6 QU Qa3 QmW Qkh QfW Ql5 QfY Qa2 QoP Qbp QaP Qjv QgZ QT Qil QiK QnN QmD Qn2 QaH QmV QjF Qna Qng Qak Qpd Qgs.
Import BBPc BBJump BBSwap BBCopy Qee Qj5.
Import Qrn Qrt Qrk Qqg QtX QsG QeW Qmz QcK QkQ.
Import Qu0 QvX QvT IRBackCapBuilderShift.
Import QhE Qvc Qas.
Import FrameIterationWork QbD Qbu QhV.
Import Qab Qvk Qru QfI Qfb Qpn QdU Qar QkF Qat Qux QiM QtI Qkm.
Import QAM QxZ QRW QlM Quo QMw Qap Qfp QQ QbF Qac Qai QJ Qaj QQz QY QN QG QYd Qdl Qw7 QWL QC0 QQv QCC Qsz.
Import SiteTracker.
Import QSk Qcs5 QEm Qdgv QdcS QdcT QdcR QJe QLQ QAO.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import SourceSemantics Parameters.
Import extra.
Import alignment.
Import Ast.
Import Parameters.
Import SourceSemantics.
Import lemmas.
Import Parameters SourceSemantics.
Import HostMemory.
Import QD9 QFd QEI QcWF QdNO.
Import QSr QL7 Qa7.
Import Qra Q18 QcWC QyE Qsv Q0m QaM QgV QcRg QSI Q75 Q7n Q4t QcRZ QcRR QcTw QcTx.
Import QcW0 QWa QcN1 QbF QcRe QcTz QcOs Qat QcW1 QdMi QdMh QdMd QdMe QdMb QdMW QdMg QdMf Q8U QiM QcTy QcOg QcOt Q8j Q7K QyV QdMj QdMk QXZ Qyi QEF QHf QU Q8V Qfp Qbo Qpf Q91 QcRM QcW2 Q1j QcW5 QlZ Q4P QpG Qno Qa3 Qap Qbp QaP QaH Qac Qaj Qqv Qll QrK QrJ QrB QrO QvC QhK QgQ QY Qi4 QT QuQ QrQ QfL.
Import Qv9 Qvc.
Import Qdl Qas FrameIterationWork QbD QQ Qbu QhV Qai QJ Qab Qvk Qru QfI Qfb Qpn QN QG QdU Qar.
Import Qaq Qy3 QcOa Qzi Q0f SiteTracker QcK QdMo QdMr QdN0 QkQ QhE.
Import QdMl QdN8 QdNS QdNT QTK QkF QDQ Qkm QjJ Qe0 QtI QyF QLQ QAO QlM Q76 Qsz Quo QKE QEm Qdgw QdcS.
Import lemmas.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import QiD Qzv QE4 Qdl Qas QT QU QQ Qac Qai QJ Qaj Qll QDe QY QN SiteTracker QG.
Import QCp Qab QpG Qqv QpI Qdx Qbo Qaq QbF QAL.
Import SourceSemantics.
Import extra.
Import QhE QpG.
Import lemmas.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import QiD Qdl Qas QbD Qpf Qac Qai QJ QcVU QcVW Qll QcVd QDe QN Qat QG.
Import Qab QpG QpI Qdx Qaq QbF SiteTracker QY QQ QU QT.
Import Qap Qbo Qbu Qaj QcK Qqv QAL QdLP.
Import SourceSemantics.
Import QhE QdLQ QdLR QdLS.
Import Parameters.
Import Qzv Qsz QKE QMw QdcJ QdcK.
Import extra.
Import QdcL QdcJ QdcS QdcT QVT.
Import QbIR QbWU QbWT QKE QSk QdcT Qdgw QFr Qdh0.
Open Scope N_scope.
Open Scope hol_string_scope.
Local Opaque evaluate Yi guestAst.
  Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Local Abbreviation stop:=(panLang.Return(panLang.Const(n2w 0))).
Lemma dec_run {F} key sh f es q(s:state 64 F)b ls rt val z r t:QJ.entry_call s f es b ls rt ->evaluate(b,set_locals ls(dec_clock s))=(Some(panSem.Return val),z) ->shape_of val=sh ->shape_of val=rt ->evaluate(q,set_var key val(set_locals(locals s)z))=(r,t) ->exists t',evaluate(DecCall key sh f es q,s)=(r,t') /\Yj t'=Yj t.
Proof.
intros(vs&A&L&Ck)R Sh Rt Q.
rewrite evaluate_eqn;cbn[evaluate_body].
rewrite A,L.
destruct(clock s=?0)eqn:Z;[apply N.eqb_eq in Z;contradiction|].
rewrite fix_clock_evaluate,R.
rewrite(bool_decide_eq_true_2 _ Sh),(bool_decide_eq_true_2 _ Rt);cbn[andb].
rewrite Q;eexists;split;reflexivity.
Qed.
Lemma stop_run {F}(s:state 64 F):exists t,evaluate(stop,s)=(Some(panSem.Return(ValWord(n2w 0))),t) /\Yj t=Yj s.
Proof.
rewrite evaluate_eqn;cbn[evaluate_body eval].
lazymatch goal with|-context[if ?c then _ else _]=>destruct c eqn:Sz end;[eexists;split;reflexivity|exfalso;revert Sz;vm_compute;discriminate].
Qed.
Lemma var_run {F}(s:state 64 F)key val:FLOOKUP(locals s)key=Some val ->shape_of val=One ->exists t,evaluate(panLang.Return(panLang.Var Local key),s)=(Some(panSem.Return val),t) /\Yj t=Yj s.
Proof.
intros L O;rewrite evaluate_eqn;cbn[evaluate_body eval];rewrite L,O.
lazymatch goal with|-context[if ?c then _ else _]=>destruct c eqn:Sz end;[eexists;split;reflexivity|exfalso;revert Sz;vm_compute;discriminate].
Qed.
Lemma one_word(v:v 64):shape_of v=One ->exists w,v=ValWord w.
Proof. destruct v as[[w]| |];cbn;intro E;[now exists w|discriminate E|discriminate E]. Qed.
Lemma bind_inv {F} root(e:state 64 F)k sh f args tl s q u:lreach root e(DecCall k sh f args tl)s ->lreach(DecCall k sh f args tl)s q u -> (q=DecCall k sh f args tl/\u=s) \/exists body ls rt val z,QJ.entry_call s f args body ls rt/\ evaluate(body,set_locals ls(dec_clock s))=(Some(panSem.Return val),z) /\shape_of val=sh/\shape_of val=rt/\ lreach root e tl(set_var k val(set_locals(locals s)z)) /\lreach tl(set_var k val(set_locals(locals s)z))q u.
Proof.
intros P R;destruct(lreach_first _ _ _ _ R)as[E|(r&w&L&R')];[left;exact E|right].
pose proof(lrs _ _ _ _ _ _ P L)as P'.
inversion L;subst;do 5 eexists;split;[eassumption|split;[eassumption|split;[first[reflexivity|eassumption|symmetry;eassumption]|split;[first[eassumption|reflexivity|symmetry;eassumption]|split;eassumption]]]].
Qed.
Section Walk.
Context(h:S)(root:word 64)(stack:list(word 64))(ev rec:word 64)(tail:list(word 64*word 64))(l bs pl rows n bo arr tx log:word 64)(builder:Qas.builder_region)(msg fence first ws:word 64)(item:table_instance)(kb:word 64).
Definition fine(s:S):Prop:=(exists a b,Yco h root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b s) /\ YoV s ws item kb bs pl rows n bo arr tx log builder msg fence first/\Yad s ev.
Lemma fine_frame(s t:S):Yj t=Yj s ->fine s ->fine t.
Proof.
intros E((a&b&B) &C&Bf);split;[exists a,b;exact(Ygj h s t root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b E B)|].
split;[exact(YoN s t ws item kb bs pl rows n bo arr tx log builder msg fence first E C)|exact(Yem s t ev(f_equal(@Yx _)E)Bf)].
Qed.
Lemma fine_phrase stmt(s t:S)fuel r:Yeo(effect_function YcN fuel)stmt=true ->mapped s ->evaluate(stmt,s)=(r,t) ->YaX r ->fine s ->fine t.
Proof.
intros Ck M E Lf((a&b&B) &C&Bf).
pose proof B as(N&_&LF&_).
destruct(YaK _ _ _ N)as((Fr&_&_) &_).
split;[exists a,b;exact(YOx h s t root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b stmt fuel r Ck M B E Lf)|].
split;[exact(YgKx ws item kb bs pl rows n bo arr tx log builder msg fence first stmt s t ev rec fuel r Ck M Fr(proj1 LF)E Lf C)|].
exact(proj2(Ytd stmt s t ev rec fuel r Ck M Fr(conj(proj1 LF)Bf)E Lf)).
Qed.
Context(body:prog 64)(Mh:mapped h).
Lemma lexical_mapped p(s:S):lreach body h p s ->mapped s.
Proof. intro L;exact(path_mapped _ _ _ _ Mh(Y8 _ _ _ _ L)). Qed.
Lemma walk_bind key sh f es q(s:S)c y g args:lreach body h(DecCall key sh f es q)s ->fine s ->lreach(DecCall key sh f es q)s c y ->YJ c g args ->Yeo(effect_function YcN 3)(DecCall key sh f es stop)=true ->bool_decide(g=f)=false ->exists val z,let u:=set_var key val(set_locals(locals s)z)in shape_of val=sh/\fine u/\lreach body h q u/\lreach q u c y.
Proof.
intros L Fi At Here Ck Ne.
destruct(bind_inv body h key sh f es q s c y L At)as[(-> & ->)|(b&ls&rt&val&z&En&Run&Sh&Rt&L2&At2)].
{ exfalso;refine(eq_true_false_abs _ _ Ne);apply bool_decide_spec;destruct Here as[E _];first[exact E|exact(eq_sym E)]. }
exists val,z;cbv zeta;split;[exact Sh|split;[|split;[exact L2|exact At2]]].
set(u:=set_var key val(set_locals(locals s)z))in*.
destruct(stop_run u)as(t1&R1&F1).
destruct(dec_run key sh f es stop s b ls rt val z _ t1 En Run Sh Rt R1)as(t&R&F2).
refine(fine_frame t u(eq_sym(eq_trans F2 F1))(fine_phrase _ s t 3 _ Ck(lexical_mapped _ _ L)R Logic.I Fi)).
Qed.
Lemma walk_mask key es q(s:S)c y g args:lreach body h(DecCall key One(strlit "to_address_masked")es q)s ->fine s ->lreach(DecCall key One(strlit "to_address_masked")es q)s c y ->YJ c g args ->bool_decide(g=strlit "to_address_masked")=false ->exists val z,let u:=set_var key val(set_locals(locals s)z)in fine u/\Ya u key(ev+n2w 240)%w/\lreach body h q u/\lreach q u c y.
Proof.
intros L Fi At Here Ne.
destruct(bind_inv body h key One _ es q s c y L At)as[(-> & ->)|(b&ls&rt&val&z&En&Run&Sh&Rt&L2&At2)].
{ exfalso;refine(eq_true_false_abs _ _ Ne);apply bool_decide_spec;destruct Here as[E _];first[exact E|exact(eq_sym E)]. }
exists val,z;cbv zeta.
set(u:=set_var key val(set_locals(locals s)z))in*.
assert(Lu:FLOOKUP(locals u)key=Some val)by(unfold u;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide(key=key))as[_|Bad];[reflexivity|contradiction]).
pose proof(lexical_mapped _ _ L)as Ms.
destruct(var_run u key val Lu Sh)as(t1&R1&F1).
destruct(dec_run key One _ es _ s b ls rt val z _ t1 En Run Sh Rt R1)as(t&R&F2).
destruct Fi as((a&bb&B) &C&Bf).
destruct(YgL4 ws item kb bs pl rows n bo arr tx log builder msg fence first _ s s t h root stack ev rec tail l a bb key One es _ _ C Ms(reached_root _ s)B R Logic.I)as(v&last&_&_&Bv&Cv&_&Bfv&Av&_&Rv&Fv).
destruct(var_run v key(ValWord(ev+n2w 240)%w)Av eq_refl)as(t2&R2&F3).
rewrite R2 in Rv;injection Rv as Ev<-.
split;[|split;[unfold Ya;rewrite Lu;f_equal;exact(eq_sym Ev)|split;[exact L2|exact At2]]].
refine(fine_frame v u _ _);[exact(eq_trans(eq_sym(eq_trans F2 F1))(eq_trans Fv F3))|].
split;[exists a,bb;exact Bv|split;[exact Cv|exact(Bfv Bf)]].
Qed.
Lemma walk_phrase p q(s:S)c y g args:Yeo(effect_function YcN 3)p=true ->hasc g p=false ->lreach body h(Seq p q)s ->fine s ->lreach(Seq p q)s c y ->YJ c g args ->exists u,evaluate(p,s)=(None,u) /\fine u/\lreach body h q u/\lreach q u c y.
Proof.
intros Ck No L Fi At Here.
destruct(tseq body h p q s c y L At)as[(-> & ->)|[In|(u&R&L2&At2)]].
- contradiction Here.
- exfalso;exact(Yfj _ _ _ _ _ _ In Here No).
- exists u;split;[exact R|split;[exact(fine_phrase p s u 3 None Ck(lexical_mapped _ _ L)R Logic.I Fi)|split;[exact L2|exact At2]]].
Qed.
Lemma walk_warm ck w start lower q(s:S)c y g args:mapped start ->base_addr start=n2w sourceBase ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->reached QG.entry_call start body h ->(forall p u,reached body h p u ->lower<=clock u) ->hasc g(Yyb ck)=false ->lreach body h(Seq(Yyb ck)q)s ->fine s ->Ya s(strlit "addr")(ev+n2w 240)%w ->Ya s ck w ->lreach(Seq(Yyb ck)q)s c y ->YJ c g args ->exists u,fine u/\YZ u/\locals u=locals s/\lreach body h q u/\lreach q u c y.
Proof.
intros M0 Bs U P Root Late No L Fi Ad Cw At Here.
destruct(tseq body h _ q s c y L At)as[(-> & ->)|[In|(u&R&L2&At2)]].
- contradiction Here.
- exfalso;exact(Yfj _ _ _ _ _ _ In Here No).
- pose proof(lexical_mapped _ _ L)as Ms.
assert(Site:reached body h(Yyb ck)s)by(eapply reached_child;[exact(Y8 _ _ _ _ L)|apply seq_left_run]).
pose proof(YIX start s lower ck M0 Bs U P(reached_trans _ _ _ _ _ _ Root Site)(Late _ _ Site))as Ar.
destruct Fi as((a&b&B) &C&Bf).
destruct(YK0 s u h root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b w ck Ar Ms B Ad Cw R)as(Loc&Ar2&_&Keep&aa&ak&B2).
exists u;split;[split;[exists aa,ak;exact B2|split;[|exact(Keep Bf)]]|split;[exact Ar2|split;[exact Loc|split;[exact L2|exact At2]]]].
exact(YgL7 s u h root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b w ck ws item kb Ms B C Ad Cw R).
Qed.
Lemma walk_extend start q(s:S)c y g args:panSem.code start=Yi ->reached QG.entry_call start body h ->hasc g YwY=false ->lreach body h(Seq YwY q)s ->fine s ->YZ s ->lreach(Seq YwY q)s c y ->YJ c g args ->exists u,fine u/\locals u=locals s/\lreach body h q u/\lreach q u c y.
Proof.
intros Cs Root No L((a&b&B) &C&Bf)Ar At Here.
destruct(tseq body h _ q s c y L At)as[(-> & ->)|[In|(u&E&L2&At2)]].
- contradiction Here.
- exfalso;exact(Yfj _ _ _ _ _ _ In Here No).
- pose proof(lexical_mapped _ _ L)as Ms.
assert(Hit:reached QG.entry_call start YwY s).
{ refine(reached_trans _ _ _ _ _ _ Root _);eapply reached_child;[exact(Y8 _ _ _ _ L)|apply seq_left_run]. }
destruct(Ydh s u None _ _ E)as(p&ls0&rt0&rv&z&Ent&Eval&Frame&Names).
pose proof Ent as(vs0&_&L0&_).
assert(Fn0:FLOOKUP Yi(strlit "extend_memory")=Some([(strlit "expand_by",One)],(Ydm,One)))by(vm_compute;reflexivity).
pose proof(Yal _ _ _ _ _ _ _ _ _(proj1 Ms)Fn0 L0)as ->.
pose proof(YgLR start s z h root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b _ ls0 rt0 rv ws item kb Cs Hit Ms B Bf Ar Ent Eval C)as Cz.
destruct(Y1m start s z h root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b _ ls0 rt0 rv Cs Hit Ms B Bf Ar Ent Eval)as(Bz&Bfz&_).
exists u;split;[|split;[exact Names|split;[exact L2|exact At2]]].
refine(fine_frame z u Frame _);split;[exists a,b;exact Bz|exact(conj Cz Bfz)].
Qed.
End Walk.
End Qdh1.
Module Qdh2.
Import asm.
Import Qad Qai Qaa.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import QN QT QJ QU.
Import Parameters.
Import Qaj QQ QY QG.
Import SourceSemantics.
Import Qbu Qap QdE Qah Qac QaG QiD QiZ Qav Qab.
Import extra.
Import Qfa QbIM Qc0 Qgu Qfx Qaw QbF.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import QiD QbIM Qas QT QU Qaa Qap QQ Qhl Qbu Qab QN Qat QaT Qad QVT.
Import Parameters.
Import SourceSemantics.
Import extra.
Import alignment.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import Qfa QiD QXo QbIM Qas Qgu QU Qaw Qee Qc0 Qah QdE QQ QbF Qbu Qfx Qac Qai QJ Qab Qaj QY QN QG QVT.
Import Parameters.
Import SourceSemantics.
Import extra.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import Qfa QiD Qas QT QU Qaa Qap QaG QQ Qbu Qac Qe0 QJ Qab Qaj QN Qat QdU QVT.
Import Parameters.
Import SourceSemantics.
Import extra.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import QiD QXo QbTO Qas QT QU Qee Qaa Qah QQ Qbu Qac Qai QJ Qab Qaj QY QN QG QdU Qad QVT.
Import Parameters.
Import SourceSemantics.
Import extra.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import SourceSemantics Parameters.
Import extra.
Import alignment.
Import lemmas.
Import Ast.
Import Parameters.
Import SourceSemantics.
Import QaG QYI Qll QZX QZP Q0V.
Import QIF Q0B Q0A QZO Qav QUq QYe QXG QZw QWj Q0b Q1l QO0 Qhl Qaj QaT Q0Q QR6 QEF Qra QSr QL7 Qsv Qa7 QkF QiM Qat QHf QT QU QdM QaF QbJ Qah Qpf QbF Qbu Qac Qai Qab QX7 QlZ Q09 Qfb QY Qas QWb Qaa Qap QQ Qaq QJ QyE QoQ QN QG Qad QC0 QQ0 Q1i QXf QTK QPE Q1o Q1n Q1m QyF.
Import QLQ QaM SiteTracker QJg QOk Qsz QgD Qut QYH QXF QSU Qdl QKi.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics.
Import HostMemory.
Import SourceSemantics.
Import ffi.
Import Base.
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
Import Classical_Prop FunctionalExtensionality PropExtensionality.
Import list rich_list.
Import FunctionalExtensionality PropExtensionality.
Import List.
Import SourceSemantics Parameters.
Import QpG Qno Qdl QhH QdM Qap QbJ Qbu QhV QoY Qd3 Qqv Qll QrK QrJ QrB QrO QvC Qk4 Qfb.
Import QuQ QrQ.
Import QfL QdE QhE Qf1 QkQ Qv9 QrG Qoo Qlp QfJ Qol.
Import BBCopy.
Import QY Qab Qq1 QoF QqG Qoz.
Import Qas QU QaF FrameIterationWork Qa3 QaG QaP QQ QaH Qai QJ Qaj Qqt QnZ Qlj Qne QhK QgQ Qh4 Qn6 QqK QpB Qi4 QcG QN QG Qa2.
Import QpX Qo7 Qn4 QcJ QfI QqC Qn8 Qad Qah QgZ Qbp Qac QT QnK Qoi QoJ Qq6 QiV QhO.
Import Qad Qap.
Import SiteTracker.
Import Qf9 QdH Qcs QaX QhD Qjc QcG Qke QcJ Qug Qh4 Qrs QhO Qqc Qp7 Qp5 Qp6.
Import QU.
Import Qa3 QmW Qkh QfW Qfp Ql5 QfY Qa2 QoP Qbp QaP Qjv QhH QgZ.
Import QT Qca Qil Qaa QiK QaG QnN QmD Qn2 QbF QaH Qac QmV QjF Qna QY Qng Qaw Qpd Qgs.
Import BBPc BBJump BBSwap BBCopy Qee Qj5.
Import Qsu Qrn Qrt Qrk Qqg QtX QsG QeW Qmz.
Import QcK QkQ Qcl Qcn Qu0 Quv QvX QuX QuO.
Import QvT IRBackCapBuilderShift Qf1 QhE.
Import Qvc.
Import Qdl Qas QdM QaF FrameIterationWork QbJ Qah QQ Qbu QhV Qai QJ Qab Qd3 Qvk Qru QfI QfJ Qfb Qpn QN QG QdU.
Import QkF Qat Qux QdE QiM QtY QtI QyF QAO QxZ QPL Qav QlM QgD Quo QEm.
Import byte.
Import QiD QE4 QDe QpI Qdx QAL Qwz Qby QGk QGl QDs QGL Qy3 QlZ QIC QID QIz QIK QD3 QFj QH8 Qxd QCp Qaq QoQ Qsv Qzv.
Import QCi QJu MessageFields.
Import Qa7 QaY QFf Qyi QIU QFY QyV QHw QC1 QHr QJj Qw7 Qzi QJC QjJ QS4 QiZ QK4 QaM QgI Qra QD9 QDQ Qpf QFd QyE QEI.
Import string.
Import mlstring.
Import panLang.
Import ffi.
Import Base.
Import extra.
Import GasLimit.
Import Submission.
Import Relations.
Import panSem.
Import lemmas.
Import asm.
Import finite_map alist.
Import panProps.
Import words alignment.
Import option.
Import ZArith.
Import Classical.
Import SourceAllocation.
Import Ast HostMemory.
Import Challenge NatE Observations SubmissionModel.
Import pan_commonProps.
Import Classical_Prop.
Import list rich_list.
Import FunctionalExtensionality PropExtensionality.
Import List.
Import SourceSemantics Parameters.
Import QpG Qno QoY Qqv Qll QrK QrJ QrB QrO QvC Qk4 QuQ QrQ QfL Qv9 QrG Qoo Qlp Qol Qq1 QoF QqG Qoz Qaj Qqt QnZ Qlj Qne QhK QgQ Qn6 QqK QpB Qi4 QpX Qo7 Qn4 QqC Qn8 QnK Qoi QoJ Qq6 QiV Qad Qap.
Import SiteTracker Qf9 QdH Qcs QaX.
Import QhD Qjc QcG Qke QcJ Qug Qh4 Qrs QhO Qqc Qp7 Qp5 Qp6 QU Qa3 QmW Qkh QfW Qfp Ql5 QfY Qa2 QoP Qbp QaP Qjv QhH QgZ QT Qca Qil Qaa QiK QaG QnN QmD Qn2 QbF QaH Qac QmV QjF Qna QY Qng Qaw Qpd Qgs.
Import BBPc BBJump BBSwap BBCopy Qee Qj5.
Import Qsu Qrn Qrt Qrk Qqg QtX QsG QeW Qmz QcK QkQ Qcl Qcn.
Import Qu0 Quv QvX QuO QvT IRBackCapBuilderShift.
Import Qf1 QhE Qvc Qdl Qas.
Import QdM QaF FrameIterationWork QbJ Qah QQ Qbu QhV Qai.
Import QJ Qab Qd3 Qvk Qru QfI QfJ Qfb Qpn QN QG QdU QkF Qat Qux QdE QiM QtI Qkm QuX QtY.
Import QAM QxZ QRW QlM QgD Qsz Quo Qut Qav QMw QCC.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics.
Import HostMemory.
Import SourceSemantics.
Import ffi.
Import Base.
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
Import Classical_Prop FunctionalExtensionality PropExtensionality.
Import list rich_list.
Import FunctionalExtensionality PropExtensionality.
Import List.
Import SourceSemantics Parameters.
Import QpG Qno Qdl QhH QdM Qap QbJ Qbu QhV QoY Qd3 Qqv Qll QrK QrJ QrB QrO QvC Qk4 Qfb.
Import QuQ QrQ.
Import QfL QdE QhE Qf1 QkQ Qv9 QrG Qoo Qlp QfJ Qol.
Import BBCopy.
Import QY Qab Qq1 QoF QqG Qoz.
Import Qas QU QaF FrameIterationWork Qa3 QaG QaP QQ QaH Qai QJ Qaj Qqt QnZ Qlj Qne QhK QgQ Qh4 Qn6 QqK QpB Qi4 QcG QN QG Qa2.
Import QpX Qo7 Qn4 QcJ QfI QqC Qn8 Qad Qah QgZ Qbp Qac QT QnK Qoi QoJ Qq6 QiV QhO.
Import Qad Qap.
Import SiteTracker.
Import Qf9 QdH Qcs QaX QhD Qjc QcG Qke QcJ Qug Qh4 Qrs QhO Qqc Qp7 Qp5 Qp6.
Import QU.
Import Qa3 QmW Qkh QfW Qfp Ql5 QfY Qa2 QoP Qbp QaP Qjv QhH QgZ.
Import QT Qca Qil Qaa QiK QaG QnN QmD Qn2 QbF QaH Qac QmV QjF Qna QY Qng Qaw Qpd Qgs.
Import BBPc BBJump BBSwap BBCopy Qee Qj5.
Import Qsu Qrn Qrt Qrk Qqg QtX QsG QeW Qmz.
Import QcK QkQ Qcl Qcn Qu0 Quv QvX QuX QuO.
Import QvT IRBackCapBuilderShift Qf1 QhE.
Import Qvc.
Import Qdl Qas QdM QaF FrameIterationWork QbJ Qah QQ Qbu QhV Qai QJ Qab Qd3 Qvk Qru QfI QfJ Qfb Qpn QN QG QdU.
Import QkF Qat Qux QdE QiM QtY QtI QyF QAO QxZ QPL Qav QlM QgD Quo QEm.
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
Import QaF Qap Qah Qfp QQ QbF Qac Qai QJ Qaj QQz QY QN QG Qad QYd Qdl Qw7 QWL QC0 QQv QCC Qut Qsz.
Import SiteTracker.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics.
Import HostMemory.
Import SourceSemantics.
Import ffi.
Import Base.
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
Import Classical_Prop FunctionalExtensionality PropExtensionality.
Import list rich_list.
Import FunctionalExtensionality PropExtensionality.
Import List.
Import SourceSemantics Parameters.
Import QpG Qno Qdl QhH QdM Qap QbJ Qbu QhV QoY Qd3 Qqv Qll QrK QrJ QrB QrO QvC Qk4 Qfb.
Import QuQ QrQ.
Import QfL QdE QhE Qf1 QkQ Qv9 QrG Qoo Qlp QfJ Qol.
Import BBCopy.
Import QY Qab Qq1 QoF QqG Qoz.
Import Qas QU QaF FrameIterationWork Qa3 QaG QaP QQ QaH Qai QJ Qaj Qqt QnZ Qlj Qne QhK QgQ Qh4 Qn6 QqK QpB Qi4 QcG QN QG Qa2.
Import QpX Qo7 Qn4 QcJ QfI QqC Qn8 Qad Qah QgZ Qbp Qac QT QnK Qoi QoJ Qq6 QiV QhO.
Import Qad Qap.
Import SiteTracker.
Import Qf9 QdH Qcs QaX QhD Qjc QcG Qke QcJ Qug Qh4 Qrs QhO Qqc Qp7 Qp5 Qp6.
Import QU.
Import Qa3 QmW Qkh QfW Qfp Ql5 QfY Qa2 QoP Qbp QaP Qjv QhH QgZ.
Import QT Qca Qil Qaa QiK QaG QnN QmD Qn2 QbF QaH Qac QmV QjF Qna QY Qng Qaw Qpd Qgs.
Import BBPc BBJump BBSwap BBCopy Qee Qj5.
Import Qsu Qrn Qrt Qrk Qqg QtX QsG QeW Qmz.
Import QcK QkQ Qcl Qcn Qu0 Quv QvX QuX QuO.
Import QvT IRBackCapBuilderShift Qf1 QhE.
Import Qvc.
Import Qdl Qas QdM QaF FrameIterationWork QbJ Qah QQ Qbu QhV Qai QJ Qab Qd3 Qvk Qru QfI QfJ Qfb Qpn QN QG QdU.
Import QkF Qat Qux QdE QiM QtY QtI QyF QAO QxZ QPL Qav QlM QgD Quo QEm.
Import byte.
Import QiD QE4 QDe QpI Qdx QAL Qwz Qby QGk QGl QDs QGL Qy3 QlZ QIC QID QIz QIK QD3 QFj QH8 Qxd QCp Qaq QoQ Qsv Qzv.
Import QCi QJu MessageFields.
Import Qa7 QaY QFf Qyi QIU QFY QyV QHw QC1 QHr QJj Qw7 Qzi QJC QjJ QS4 QiZ QK4 QaM QgI Qra QD9 QDQ Qpf QFd QyE QEI.
Import GasLimit.
Import Challenge NatE Observations SubmissionModel.
Import Classical_Prop.
Import QpG Qno QoY Qqv Qll QrK QrJ QrB QrO QvC Qk4 QuQ QrQ QfL Qv9 QrG Qoo Qlp Qol Qq1 QoF QqG Qoz Qaj Qqt QnZ Qlj Qne QhK QgQ Qn6 QqK QpB Qi4 QpX Qo7 Qn4 QqC Qn8 QnK Qoi QoJ Qq6 QiV Qad Qap.
Import SiteTracker Qf9 QdH Qcs QaX.
Import QhD Qjc QcG Qke QcJ Qug Qh4 Qrs QhO Qqc Qp7 Qp5 Qp6 QU Qa3 QmW Qkh QfW Qfp Ql5 QfY Qa2 QoP Qbp QaP Qjv QhH QgZ QT Qca Qil Qaa QiK QaG QnN QmD Qn2 QbF QaH Qac QmV QjF Qna QY Qng Qaw Qpd Qgs.
Import BBPc BBJump BBSwap BBCopy Qee Qj5.
Import Qsu Qrn Qrt Qrk Qqg QtX QsG QeW Qmz QcK QkQ Qcl Qcn.
Import Qu0 Quv QvX QuO QvT IRBackCapBuilderShift.
Import Qf1 QhE Qvc Qdl Qas.
Import QdM QaF FrameIterationWork QbJ Qah QQ Qbu QhV Qai.
Import QJ Qab Qd3 Qvk Qru QfI QfJ Qfb Qpn QN QG QdU QkF Qat Qux QdE QiM QtI Qkm QuX QtY.
Import QAM QxZ QRW QlM QgD Qsz Quo Qut Qav QMw QCC.
Import Parameters SourceSemantics.
Import QaF Qap Qah Qfp QQ QbF Qac Qai QJ Qaj QQz QY QN QG Qad QYd Qdl Qw7 QWL QC0 QQv QCC Qut Qsz.
Import SiteTracker.
Import QSk QdcS QdcR QJe Qd3 Qcs5.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics.
Import HostMemory.
Import SourceSemantics.
Import ffi.
Import Base.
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
Import Classical_Prop FunctionalExtensionality PropExtensionality.
Import list rich_list.
Import FunctionalExtensionality PropExtensionality.
Import List.
Import SourceSemantics Parameters.
Import QpG Qno Qdl QhH QdM Qap QbJ Qbu QhV QoY Qd3 Qqv Qll QrK QrJ QrB QrO QvC Qk4 Qfb.
Import QuQ QrQ.
Import QfL QdE QhE Qf1 QkQ Qv9 QrG Qoo Qlp QfJ Qol.
Import BBCopy.
Import QY Qab Qq1 QoF QqG Qoz.
Import Qas QU QaF FrameIterationWork Qa3 QaG QaP QQ QaH Qai QJ Qaj Qqt QnZ Qlj Qne QhK QgQ Qh4 Qn6 QqK QpB Qi4 QcG QN QG Qa2.
Import QpX Qo7 Qn4 QcJ QfI QqC Qn8 Qad Qah QgZ Qbp Qac QT QnK Qoi QoJ Qq6 QiV QhO.
Import Qad Qap.
Import SiteTracker.
Import Qf9 QdH Qcs QaX QhD Qjc QcG Qke QcJ Qug Qh4 Qrs QhO Qqc Qp7 Qp5 Qp6.
Import QU.
Import Qa3 QmW Qkh QfW Qfp Ql5 QfY Qa2 QoP Qbp QaP Qjv QhH QgZ.
Import QT Qca Qil Qaa QiK QaG QnN QmD Qn2 QbF QaH Qac QmV QjF Qna QY Qng Qaw Qpd Qgs.
Import BBPc BBJump BBSwap BBCopy Qee Qj5.
Import Qsu Qrn Qrt Qrk Qqg QtX QsG QeW Qmz.
Import QcK QkQ Qcl Qcn Qu0 Quv QvX QuX QuO.
Import QvT IRBackCapBuilderShift Qf1 QhE.
Import Qvc.
Import Qdl Qas QdM QaF FrameIterationWork QbJ Qah QQ Qbu QhV Qai QJ Qab Qd3 Qvk Qru QfI QfJ Qfb Qpn QN QG QdU.
Import QkF Qat Qux QdE QiM QtY QtI QyF QAO QxZ QPL Qav QlM QgD Quo QEm.
Import Parameters.
Import Parameters SourceSemantics.
Import QD9 QFd QEI QcWF QdNO.
Import Qra Q18 QcWC Qsv QdU Q0m Qaw QgV QcRg QSI Q75 Q7n Q4t QcRZ QcRR QcTw QcTx.
Import QcW0 QWa QcN1 QcRe QcTz QcOs QcW1 QdMi QdMh QdMd QdMe QdMb QdMW QdMg QdMf Q8U QcTy QcOg QcOt Q8j Q7K QyV QdMj QdMk QXZ Qyi Q8V Q91 QcRM QcW2 Q1j QcW5 Qru Q4P Qy3 QcOa Qzi Q0f QcK QdMo QdMr QdN0 QkQ Qf1 QhE QdMl QdN8 QdNS QdNT QDQ Qkm QjJ Qe0 QtI QlM Q76 Quo Qfa QbYy QEF QbcH QL7 QbYx Qfp Qfx QiD.
Import Qhl QaT Q0Q QR6 QwK QHf QU QX7 QlZ Q09 Qfb.
Import QoQ QWb QSf Qa7 QaG Qah QYI Qll QZX QZP QIF Qap Q0B Q0A QkF QZO QO0 QbYv QbYw Q0V Qas QT Qav QdM QaF Qaa QbJ Qpf QQ QbF Qbu Qac QUq Qai Qaq QJ Qab Qaj QYe QXG QZw QWj QyE QY QN QG Qad QiM Qat Q0b Q1l QC0 QQ0 Q1i QXf QTK QPE Q1o Q1n Q1m.
Import QLQ QaM SiteTracker QJg QOk Qsz QgD Qut QYH QXF QSU Qdl QKi.
Import QSr QAO QKE QyF.
Import byte.
Import QiD QE4 QDe QpI Qdx QAL Qwz Qby QGk QGl QDs QGL Qy3 QlZ QIC QID QIz QIK QD3 QFj QH8 Qxd QCp Qaq QoQ Qsv Qzv.
Import QCi QJu MessageFields.
Import Qa7 QaY QFf Qyi QIU QFY QyV QHw QC1 QHr QJj Qw7 Qzi QJC QjJ QS4 QiZ QK4 QaM QgI Qra QD9 QDQ Qpf QFd QyE QEI.
Import GasLimit.
Import Challenge NatE Observations SubmissionModel.
Import Classical_Prop.
Import QpG Qno QoY Qqv Qll QrK QrJ QrB QrO QvC Qk4 QuQ QrQ QfL Qv9 QrG Qoo Qlp Qol Qq1 QoF QqG Qoz Qqt QnZ Qlj Qne QhK QgQ Qn6 QqK QpB Qi4 QpX Qo7 Qn4 QqC Qn8 QnK Qoi QoJ Qq6 QiV Qf9 QdH Qcs QaX QhD Qjc QcG Qke QcJ Qug Qh4 Qrs QhO Qqc Qp7 Qp5 Qp6 QU Qa3 QmW Qkh QfW Ql5 QfY Qa2 QoP Qbp QaP Qjv QhH QgZ QT Qca Qil Qaa QiK QaG QnN QmD Qn2 QaH QmV QjF Qna Qng Qaw Qpd Qgs.
Import BBPc BBJump BBSwap BBCopy Qee Qj5.
Import Qsu Qrn Qrt Qrk Qqg QtX QsG QeW Qmz QcK QkQ Qcl Qcn.
Import Qu0 Quv QvX QuO QvT IRBackCapBuilderShift.
Import Qf1 QhE Qvc Qas.
Import QdM FrameIterationWork QbJ Qbu QhV.
Import Qab Qvk Qru QfI QfJ Qfb Qpn QdU QkF Qat Qux QdE QiM QtI Qkm QuX QtY.
Import QAM QxZ QRW QlM QgD Quo Qav QMw QaF Qap Qah Qfp QQ QbF Qac Qai QJ Qaj QQz QY QN QG Qad QYd Qdl Qw7 QWL QC0 QQv QCC Qut Qsz.
Import SiteTracker.
Import QSk Qd3 Qcs5 QEm Qdgv QdcS QdcT QdcR QJe QLQ QAO.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QT QN QU QaQ Qap Qaa QaG QeG QaH QaF FrameIterationWork QJ Qab.
Import Parameters.
Import Qby QQ ProtectedGlobal QY.
Import Qaa Qfx Qgu Qaq Qac Qfa QaF.
Import RunInvCont.
Import SiteEm QiZ Qav PlacedSites HandlerFam3 Qvw CoreSites2 Qad SiteTracker Qjy Qaj QvR QkO QpM Qa7 Qe0 QsI QxC QaY QaQ Qqf Qbe Qq3 CoreSites3 Qc0 Qs9 Qk2.
Import alignment.
Import lemmas.
Import list.
Import alist.
Import QEg QEr QZE QQ QFE Qk2 Qav Qf9 Qca Qe0.
Import Base Classical.
Import words.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Qdx QJ Qaq Qaj QN SiteTracker Qf0.
Import QQ Qac QY.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qac QQ QG QJ Qaq QY QN QT QcK.
Import QpI SiteTracker Qdx Qab Qaj.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics.
Import HostMemory.
Import SourceSemantics.
Import ffi.
Import Base.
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
Import Classical_Prop FunctionalExtensionality PropExtensionality.
Import list rich_list.
Import FunctionalExtensionality PropExtensionality.
Import List.
Import SourceSemantics Parameters.
Import QpG Qno Qdl QhH QdM Qap QbJ Qbu QhV QoY Qd3 Qqv Qll QrK QrJ QrB QrO QvC Qk4 Qfb.
Import QuQ QrQ.
Import QfL QdE QhE Qf1 QkQ Qv9 QrG Qoo Qlp QfJ Qol.
Import BBCopy.
Import QY Qab Qq1 QoF QqG Qoz.
Import Qas QU QaF FrameIterationWork Qa3 QaG QaP QQ QaH Qai QJ Qaj Qqt QnZ Qlj Qne QhK QgQ Qh4 Qn6 QqK QpB Qi4 QcG QN QG Qa2.
Import QpX Qo7 Qn4 QcJ QfI QqC Qn8 Qad Qah QgZ Qbp Qac QT QnK Qoi QoJ Qq6 QiV QhO.
Import Qad Qap.
Import SiteTracker.
Import Qf9 QdH Qcs QaX QhD Qjc QcG Qke QcJ Qug Qh4 Qrs QhO Qqc Qp7 Qp5 Qp6.
Import QU.
Import Qa3 QmW Qkh QfW Qfp Ql5 QfY Qa2 QoP Qbp QaP Qjv QhH QgZ.
Import QT Qca Qil Qaa QiK QaG QnN QmD Qn2 QbF QaH Qac QmV QjF Qna QY Qng Qaw Qpd Qgs.
Import BBPc BBJump BBSwap BBCopy Qee Qj5.
Import Qsu Qrn Qrt Qrk Qqg QtX QsG QeW Qmz.
Import QcK QkQ Qcl Qcn Qu0 Quv QvX QuX QuO.
Import QvT IRBackCapBuilderShift Qf1 QhE.
Import Qvc.
Import Qdl Qas QdM QaF FrameIterationWork QbJ Qah QQ Qbu QhV Qai QJ Qab Qd3 Qvk Qru QfI QfJ Qfb Qpn QN QG QdU.
Import QkF Qat Qux QdE QiM QtY QtI QyF QAO QxZ QPL Qav QlM QgD Quo QEm.
Import Parameters.
Import Parameters SourceSemantics.
Import QD9 QFd QEI QcWF QdNO.
Import Qra Q18 QcWC Qsv QdU Q0m Qaw QgV QcRg QSI Q75 Q7n Q4t QcRZ QcRR QcTw QcTx.
Import QcW0 QWa QcN1 QcRe QcTz QcOs QcW1 QdMi QdMh QdMd QdMe QdMb QdMW QdMg QdMf Q8U QcTy QcOg QcOt Q8j Q7K QyV QdMj QdMk QXZ Qyi Q8V Q91 QcRM QcW2 Q1j QcW5 Qru Q4P Qy3 QcOa Qzi Q0f QcK QdMo QdMr QdN0 QkQ Qf1 QhE QdMl QdN8 QdNS QdNT QDQ Qkm QjJ Qe0 QtI QlM Q76 Quo Qfa QbYy QEF QbcH QL7 QbYx Qfp Qfx QiD.
Import Qhl QaT Q0Q QR6 QwK QHf QU QX7 QlZ Q09 Qfb.
Import QoQ QWb QSf Qa7 QaG Qah QYI Qll QZX QZP QIF Qap Q0B Q0A QkF QZO QO0 QbYv QbYw Q0V Qas QT Qav QdM QaF Qaa QbJ Qpf QQ QbF Qbu Qac QUq Qai Qaq QJ Qab Qaj QYe QXG QZw QWj QyE QY QN QG Qad QiM Qat Q0b Q1l QC0 QQ0 Q1i QXf QTK QPE Q1o Q1n Q1m.
Import QLQ QaM SiteTracker QJg QOk Qsz QgD Qut QYH QXF QSU Qdl QKi.
Import QSr QAO QKE QyF.
Import byte.
Import QiD QE4 QDe QpI Qdx QAL Qwz Qby QGk QGl QDs QGL Qy3 QlZ QIC QID QIz QIK QD3 QFj QH8 Qxd QCp Qaq QoQ Qsv Qzv.
Import QCi QJu MessageFields.
Import Qa7 QaY QFf Qyi QIU QFY QyV QHw QC1 QHr QJj Qw7 Qzi QJC QjJ QS4 QiZ QK4 QaM QgI Qra QD9 QDQ Qpf QFd QyE QEI.
Import GasLimit.
Import Challenge NatE Observations SubmissionModel.
Import Classical_Prop.
Import QpG Qno QoY Qqv Qll QrK QrJ QrB QrO QvC Qk4 QuQ QrQ QfL Qv9 QrG Qoo Qlp Qol Qq1 QoF QqG Qoz Qqt QnZ Qlj Qne QhK QgQ Qn6 QqK QpB Qi4 QpX Qo7 Qn4 QqC Qn8 QnK Qoi QoJ Qq6 QiV Qf9 QdH Qcs QaX QhD Qjc QcG Qke QcJ Qug Qh4 Qrs QhO Qqc Qp7 Qp5 Qp6 QU Qa3 QmW Qkh QfW Ql5 QfY Qa2 QoP Qbp QaP Qjv QhH QgZ QT Qca Qil Qaa QiK QaG QnN QmD Qn2 QaH QmV QjF Qna Qng Qaw Qpd Qgs.
Import BBPc BBJump BBSwap BBCopy Qee Qj5.
Import Qsu Qrn Qrt Qrk Qqg QtX QsG QeW Qmz QcK QkQ Qcl Qcn.
Import Qu0 Quv QvX QuO QvT IRBackCapBuilderShift.
Import Qf1 QhE Qvc Qas.
Import QdM FrameIterationWork QbJ Qbu QhV.
Import Qab Qvk Qru QfI QfJ Qfb Qpn QdU QkF Qat Qux QdE QiM QtI Qkm QuX QtY.
Import QAM QxZ QRW QlM QgD Quo Qav QMw QaF Qap Qah Qfp QQ QbF Qac Qai QJ Qaj QQz QY QN QG Qad QYd Qdl Qw7 QWL QC0 QQv QCC Qut Qsz.
Import SiteTracker.
Import QSk Qd3 Qcs5 QEm Qdgv QdcS QdcT QdcR QJe QLQ QAO.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import SourceSemantics Parameters.
Import extra.
Import alignment.
Import Ast.
Import Parameters.
Import SourceSemantics.
Import lemmas.
Import Parameters SourceSemantics.
Import HostMemory.
Import QD9 QFd QEI QcWF QdNO.
Import QSr QL7 Qa7.
Import Qra Q18 QcWC QyE Qsv Qad Q0m Qaw QaM QgV QcRg QSI Q75 Q7n Q4t QcRZ QcRR QcTw QcTx.
Import QcW0 QWa QcN1 QbF QcRe QcTz QcOs Qat QcW1 QdMi QdMh QdMd QdMe QdMb QdMW QdMg QdMf Q8U QiM QcTy QcOg QcOt Q8j Q7K QyV QdMj QdMk QXZ Qyi QEF QHf QU Q8V Qfp Qpf Q91 QcRM QcW2 Q1j QcW5 QlZ Q4P QpG Qno QhH Qa3 Qap QaG Qbp QaP QaH Qac QoY Qaj Qqv Qll QrK QrJ QrB QrO QvC QhK QgQ Qk4 QY Qi4 QT QuQ QrQ QfL.
Import QdE Qv9 Qvc.
Import Qdl Qas QdM QaF FrameIterationWork QbJ Qah QQ Qbu QhV Qai QJ Qab Qd3 Qvk Qru QfI QfJ Qfb Qpn QN QG QdU.
Import Qaq Qy3 QcOa Qzi Q0f SiteTracker QcK QdMo QdMr QdN0 QkQ Qf1 QhE.
Import QdMl QdN8 QdNS QdNT QTK QkF QDQ Qkm QjJ Qe0 QtI QyF QLQ QAO Qav QlM QgD Q76 Qsz Quo QKE QEm Qdgw Qdgx QdcS.
Import lemmas.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import QiD Qzv QE4 Qdl Qas QT QU Qaw QaF Qah QQ Qac Qai QJ Qaj Qll QDe QY QN SiteTracker QG.
Import QCp Qab QpG Qqv QpI Qdx Qav Qaq QbF Qf1 QAL QgD.
Import SourceSemantics.
Import extra.
Import QhE QpG.
Import lemmas.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import QiD Qdl Qas QdM QaF QbJ Qpf Qac Qai QJ QcVU QcVW Qll QcVd QDe QN Qat QG.
Import Qab QpG QpI Qdx Qav Qaq QbF SiteTracker QY QQ Qaw Qah QU QT.
Import Qap Qbu Qaj QcK Qqv Qf1 QAL QdLP.
Import SourceSemantics.
Import QhE QdLQ QdLR QdLS.
Import Parameters.
Import Qaa Qad Qzv Qsz QgD Qut QKE QMw QdcJ QdcK Qca.
Import extra.
Import QdcL QdcJ QdcS QdcT Qdgx QVT.
Import QKE QSk QdcT Qdgw Qdh0 QiD QV9 Qdh1.
Open Scope N_scope.
Open Scope hol_string_scope.
Local Opaque evaluate Yi guestAst.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
  Lemma other_key {F}(s z:state 64 F)key val k w:key<>k ->Ya s k w ->Ya(set_var key val(set_locals(locals s)z))k w.
Proof. unfold Ya;cbn[set_var set_locals locals];intros Ne H;rewrite FLOOKUP_UPDATE;destruct(decide _)as[E|_];[contradiction(Ne E)|exact H]. Qed.
Local Abbreviation read_names:=[strlit "get_account";strlit "ext_code_of"].
Definition account_code(chg:prog 64)k sh f T:prog 64:=panLang.DecCall(strlit "av")(Comb[One;One;One;One])(strlit "stack_pop")[] (panLang.DecCall(strlit "addr")One(strlit "to_address_masked")[panLang.Var Local(strlit "av")] (panLang.DecCall(strlit "c")One(strlit "access_gas_cost")[panLang.Var Local(strlit "addr")] (panLang.Seq chg(panLang.Seq YxC(panLang.DecCall k sh f[panLang.Var Local(strlit "addr")]T))))).
Definition tail_ok(p:prog 64):bool:=forallb(fun g=>negb(hasc g p))read_names.
Definition reader_code(b:prog 64):Prop:= (exists chg k sh f T,b=account_code chg k sh f T/\Yeo(effect_function YcN 3)chg=true/\keeps_local(strlit "addr")chg=true/\keeps_local(strlit "c")chg=true/\ tail_ok chg=true/\tail_ok T=true) \/b=copy_prefix Ytf.
Lemma tail_free p g:tail_ok p=true ->List.In g read_names ->hasc g p=false.
Proof. intros T I;pose proof(proj1(List.forallb_forall _ _)T g I)as H;cbv beta in H;now apply Bool.negb_true_iff in H. Qed.
Section Reach.
Context(h:S)(root:word 64)(stack:list(word 64))(ev rec:word 64)(tail:list(word 64*word 64))(l bs pl rows n bo arr tx log:word 64)(builder:Qas.builder_region)(msg fence first ws:word 64)(item:table_instance)(kb:word 64).
Local Abbreviation good:=(fine h root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first ws item kb).
Theorem reader_site body start lower c y g args:mapped start ->base_addr start=n2w sourceBase ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->reached QG.entry_call start body h ->(forall p u,reached body h p u ->lower<=clock u) ->reader_code body ->good h ->lreach body h c y ->YJ c g args ->List.In g read_names ->good y/\Ya y(strlit "addr")(ev+n2w 240)%w/\args=[panLang.Var Local(strlit "addr")].
Proof.
intros M0 Bs U P Root Late Code Fi At Here I.
pose proof(path_mapped _ _ _ _ M0 Root)as Mh.
assert(Df:forall f,forallb(fun g=>negb(bool_decide(g=f)))read_names=true ->bool_decide(g=f)=false).
{ intros f F;pose proof(proj1(List.forallb_forall _ _)F g I)as H;cbv beta in H;now apply Bool.negb_true_iff in H. }
Local Ltac other Df:=apply Df;vm_compute;reflexivity.
Local Ltac local_step H:=unfold Ya in*;cbn[set_var set_locals locals]in*;rewrite FLOOKUP_UPDATE;destruct(decide _)as[Bad|_];[exfalso;revert Bad;vm_compute;discriminate|exact H].
destruct Code as[(chg&k&sh&f&T& -> &Cc&Ka&Kc&Nc&Nt)| ->].
- pose proof(lr0(account_code chg k sh f T)h)as L0.
destruct(walk_bind h root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first ws item kb _ Mh _ _ _ _ _ h c y g args L0 Fi At Here ltac:(vm_compute;reflexivity)ltac:(other Df))as(v1&z1&_&F1&L1&A1).
destruct(walk_mask h root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first ws item kb _ Mh _ _ _ _ c y g args L1 F1 A1 Here ltac:(other Df))as(v2&z2&F2&W2&L2&A2).
destruct(walk_bind h root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first ws item kb _ Mh _ _ _ _ _ _ c y g args L2 F2 A2 Here ltac:(vm_compute;reflexivity)ltac:(other Df))as(v3&z3&Sh3&F3&L3&A3).
destruct(one_word v3 Sh3)as(w& ->).
lazymatch type of L3 with lreach _ _ _ ?u=>set(u3:=u)in*end.
assert(W3:Ya u3(strlit "addr")(ev+n2w 240)%w)by(unfold u3;local_step W2).
assert(C3:Ya u3(strlit "c")w)by(unfold u3,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide _)as[_|Bad];[reflexivity|exfalso;exact(Bad eq_refl)]).
destruct(walk_phrase h root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first ws item kb _ Mh chg _ u3 c y g args Cc(tail_free chg g Nc I)L3 F3 A3 Here)as(u4&E&F4&L4&A4).
assert(W4:Ya u4(strlit "addr")(ev+n2w 240)%w)by(unfold Ya in*;rewrite(YeO _(chg,u3)Ka None u4 E(or_introl eq_refl));exact W3).
assert(C4:Ya u4(strlit "c")w)by(unfold Ya in*;rewrite(YeO _(chg,u3)Kc None u4 E(or_introl eq_refl));exact C3).
assert(Nw:hasc g(Yyb(strlit "c"))=false)by(apply tail_free;[vm_compute;reflexivity|exact I]).
destruct(walk_warm h root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first ws item kb _ Mh(strlit "c")w start lower _ u4 c y g args M0 Bs U P Root Late Nw L4 F4 W4 C4 A4 Here)as(u5&F5&_&Loc&L5&A5).
destruct(bind_inv _ h _ _ _ _ _ _ _ _ L5 A5)as[(-> & ->)|(bb&lsb&rtb&valb&zb&_&_&_&_&_&A6)]; [|exfalso;exact(Yfj _ _ _ _ _ _ A6 Here(tail_free T g Nt I))].
split;[exact F5|split;[unfold Ya in*;rewrite Loc;exact W4|destruct Here as[_ E2];first[exact E2|exact(eq_sym E2)]]].
- pose proof(lr0(copy_prefix Ytf)h)as L0.
Local Ltac bind Df L F A Here L' F' A' v Sh:=let z:=fresh "z" in lazymatch type of F with fine ?h ?root ?stack ?ev ?rec ?tail ?l ?bs ?pl ?rows ?n ?bo ?arr ?tx ?log ?builder ?msg ?fence ?first ?ws ?item ?kb _=>lazymatch type of A with lreach _ _ ?c ?y=>lazymatch goal with Mh:mapped h|-_=>lazymatch type of Here with YJ _ ?g ?args=>destruct(walk_bind h root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first ws item kb _ Mh _ _ _ _ _ _ c y g args L F A Here ltac:(vm_compute;reflexivity)ltac:(other Df))as(v&z&Sh&F' &L' &A')end end end end.
bind Df L0 Fi At Here L1 F1 A1 v1 Sh1.
destruct(walk_mask h root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first ws item kb _ Mh _ _ _ _ c y g args L1 F1 A1 Here ltac:(other Df))as(v2&z2&F2&W2&L2&A2).
bind Df L2 F2 A2 Here L3 F3 A3 v3 Sh3.
bind Df L3 F3 A3 Here L4 F4 A4 v4 Sh4.
bind Df L4 F4 A4 Here L5 F5 A5 v5 Sh5.
bind Df L5 F5 A5 Here L6 F6 A6 v6 Sh6.
bind Df L6 F6 A6 Here L7 F7 A7 v7 Sh7.
bind Df L7 F7 A7 Here L8 F8 A8 v8 Sh8.
bind Df L8 F8 A8 Here L9 F9 A9 v9 Sh9.
bind Df L9 F9 A9 Here La Fa Aa va Sha.
destruct(one_word v9 Sh9)as(w& ->).
lazymatch type of La with lreach _ _ _ ?u=>set(ua:=u)in*end.
assert(Wa:Ya ua(strlit "addr")(ev+n2w 240)%w).
{ unfold ua;repeat(apply other_key;[vm_compute;discriminate|]);exact W2. }
assert(Ca:Ya ua(strlit "acc")w).
{ unfold ua,Ya;cbn[set_var set_locals locals].
rewrite FLOOKUP_UPDATE;destruct(decide _)as[Bad|_];[exfalso;revert Bad;vm_compute;discriminate|].
rewrite FLOOKUP_UPDATE;destruct(decide _)as[_|Bad];[reflexivity|exfalso;exact(Bad eq_refl)]. }
assert(Ck:Yeo(effect_function YcN 3)Ye7=true/\keeps_local(strlit "addr")Ye7=true/\keeps_local(strlit "acc")Ye7=true)by(vm_compute;repeat split;reflexivity).
destruct Ck as(Cc&Ka&Kc).
destruct(walk_phrase h root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first ws item kb _ Mh Ye7 _ ua c y g args Cc(tail_free Ye7 g ltac:(vm_compute;reflexivity)I)La Fa Aa Here)as(u4&E&G4&M4&B4).
assert(W4:Ya u4(strlit "addr")(ev+n2w 240)%w)by(unfold Ya in*;rewrite(YeO _(Ye7,ua)Ka None u4 E(or_introl eq_refl));exact Wa).
assert(C4:Ya u4(strlit "acc")w)by(unfold Ya in*;rewrite(YeO _(Ye7,ua)Kc None u4 E(or_introl eq_refl));exact Ca).
assert(Nw:hasc g(Yyb(strlit "acc"))=false)by(apply tail_free;[vm_compute;reflexivity|exact I]).
destruct(walk_warm h root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first ws item kb _ Mh(strlit "acc")w start lower _ u4 c y g args M0 Bs U P Root Late Nw M4 G4 W4 C4 B4 Here)as(u5&G5&Ar5&Loc5&M5&B5).
destruct(walk_extend h root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first ws item kb _ Mh start _ u5 c y g args(proj1 M0)Root(tail_free YwY g ltac:(vm_compute;reflexivity)I)M5 G5 Ar5 B5 Here)as(u6&G6&Loc6&M6&B6).
destruct(bind_inv _ h _ _ _ _ _ _ _ _ M6 B6)as[(-> & ->)|(bb&lsb&rtb&valb&zb&_&_&_&_&_&B7)]; [|exfalso;exact(Yfj _ _ _ _ _ _ B7 Here(tail_free YAi g ltac:(vm_compute;reflexivity)I))].
split;[exact G6|split;[unfold Ya in*;rewrite Loc6,Loc5;exact W4|destruct Here as[_ E2];first[exact E2|exact(eq_sym E2)]]].
Qed.
End Reach.
Section Heads.
Theorem reader_round body input ctxt s0 k lower(x s h:S)bs pl rows n bo arr tx log buf msg fence first floor:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in YC QG.entry_call start lower ->YB QG.entry_call start lower ->YkL start x bs pl rows n bo arr tx log buf msg fence first floor -> (forall p u,reached QG.entry_call start p u ->lower<=clock u) ->reader_code body ->excludes_site read_mark(fun f=>named read_names f||read_safe f)body=true ->reached QG.entry_call start Yz s ->Yj s=Yj x ->reached Yz s body h ->Yj h=Yj s ->Yod body h/\sees_slab body h.
Proof.
intros D start U Prior(Geo&Bank&Keys& (Full&Stack&Owned&Order) &Journal0&Store)Late Code Ok Site Begin Hit Eq.
pose proof Bank as(ev&rec&tail&root&stack&Exec&Nest&Spill&_&_&Bf&_).
pose proof Journal0 as(Runtime0&_&Before&After& (e&rr&aa&ak&_&_&_&L0) &Core0&Links0&Names0).
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YQ _ _ _ D)).
assert(Eh:Yj h=Yj x)by exact(eq_trans Eq Begin).
pose proof L0 as(Start0&_).
pose proof(proj1 Exec)as(Ev&Cur&_).
assert(e=ev)as ->by(pose proof(proj1 Start0)as E0;unfold YF in E0,Ev;rewrite E0 in Ev;now injection Ev).
assert(rr=rec)as ->by(pose proof(proj1(proj2 Start0))as E0;rewrite E0 in Cur;now injection Cur).
assert(Chain:YaC x ev rec tail)by exact(conj Ev(conj Cur Spill)).
destruct(proj2 Full ev rec tail Chain)as((l&X0) &_).
pose proof(YfR x h root stack ev rec tail l Nest(f_equal(@Yx _)Eh)(f_equal(@memaddrs 64 _)Eh)X0)as Xh.
pose proof(Yf0 bs pl rows n bo arr tx log buf msg fence first x s _ Begin(Store ev rec tail Chain))as Old.
pose proof(Yf0 bs pl rows n bo arr tx log buf msg fence first x h _ Eh(Store ev rec tail Chain))as OldH.
destruct(YaK _ _ _ Nest)as((Fr&Gap&_) &_).
pose proof(Ygt start x bs tx msg fence first Full Stack Owned)as(AllRes&Logs).
pose proof(Yib x h bs tx msg fence first _(f_equal(@memory 64 _)Eh)(f_equal(@globals 64 _)Eh)(f_equal(@memaddrs 64 _)Eh)(f_equal(@be 64 _)Eh)(proj2 AllRes ev rec tail Chain))as Res.
pose proof(YjR s bs pl rows n bo arr tx log buf msg fence first _ Old)as Runtime.
pose proof(YjR h bs pl rows n bo arr tx log buf msg fence first _ OldH)as RuntimeH.
pose proof(Ygw h bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first RuntimeH(Ykf x h Eh Core0))as Handles.
destruct(Yhm input ctxt s0 k s D Site)as(block&kb&_&_&_&KeyB&_).
destruct(Yje input ctxt s0 k s bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first kb D Site(proj1 Old)KeyB)as(_&ws&item&_&Work&_&_&Place&Pref&_).
assert(Fi:fine h root stack ev rec tail l bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first ws item kb h).
{ split;[exists aa,ak;refine(conj Nest(conj(conj Xh(conj Res(fun a _=>eq_refl)))(conj _ Handles)));exact(YgQ x h ev rec bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first aa ak Eh L0)|].
split;[exact(YoN s h ws item kb bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first Eq(conj Place Pref))|exact(Yem x h ev(f_equal(@Yx _)Eh)Bf)]. }
pose proof(reached_trans _ _ _ _ _ _ Site Hit)as Rh.
pose proof(path_mapped _ _ _ _ M Rh)as Mh.
assert(All:forall f c y args b ls rt,named read_names f=true ->lreach body h c y ->YJ c f args ->QJ.entry_call y f args b ls rt ->Yod b(set_locals ls(dec_clock y)) /\sees_slab b(set_locals ls(dec_clock y))).
{ intros f c y args b ls rt N L Here En.
assert(I:List.In f read_names).
{ unfold named in N;apply List.existsb_exists in N as(g&Ig&Eg);apply bool_decide_spec in Eg;subst g;exact Ig. }
destruct(reader_site h root stack ev rec tail l bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first ws item kb body start lower c y f args M(Yaa _ _ _ D)U Prior Rh(fun p u At=>Late p u(reached_trans _ _ _ _ _ _ Rh At))Code Fi L Here I)as(Fy&Ay& ->).
pose proof(path_mapped _ _ _ _ Mh(Y8 _ _ _ _ L))as My.
set(en:=set_locals ls(dec_clock y)).
assert(Fe:fine h root stack ev rec tail l bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first ws item kb en)by exact(fine_frame _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ y en eq_refl Fy).
destruct Fe as((a&bb& (_&_& (_&RM&_) & ((_&_&Idx) &_))) & (PlaceE&_) &_).
assert(Range:w2n Yy<=w2n(ev+n2w 240)%w/\w2n(ev+n2w 240)%w+20<=dimword 64).
{ pose proof Fr as(Lo&H&_);change(scratchStart<=w2n ev)in Lo;change(w2n ev+280<=2965299200)in H.
rewrite Yq by(change(dimword 64)with 18446744073709551616;lia).
change(w2n Yy)with scratchStart;change(dimword 64)with 18446744073709551616;lia. }
pose proof En as(vs&Av&Look&_).
cbn[extra.OPT_MMAP eval]in Av;unfold Ya in Ay;rewrite Ay in Av;injection Av as<-.
assert(Bod:(b=Yh guestFn_get_account \/b=Yh guestFn_ext_code_of) /\Ya en(strlit "addr")(ev+n2w 240)%w).
{ rewrite(proj1 My)in Look;unfold lookup_code in Look.
assert(F1:FLOOKUP Yi(strlit "get_account")=Some([(strlit "addr",One)],(Yh guestFn_get_account,One)))by(vm_compute;reflexivity).
assert(F2:FLOOKUP Yi(strlit "ext_code_of")=Some([(strlit "addr",One)],(Yh guestFn_ext_code_of,Comb[One;One])))by(vm_compute;reflexivity).
destruct I as[<-|[<-|[]]];[rewrite F1 in Look|rewrite F2 in Look];(destruct(andb _ _)in Look;[|discriminate Look]);injection Look as<- <- _;(split;[auto|unfold Ya,en;cbn[set_locals locals];reflexivity]). }
destruct Bod as(Bod&Arg).
pose proof(YlIQ en bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first _ RM Idx(or_introl(or_intror Range))Arg)as Rd.
pose proof(placed_dispatch input ctxt s0 k s en b ws bs item kb pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first D Site(Ybz _ _ _ _ _ _ _ _ _(reached_trans _ _ _ _ _ _ Hit(Y8 _ _ _ _ L))Here En)Work Runtime(conj Place Pref)PlaceE)as Se.
pose proof(proj1 My:code en=Yi)as Ce.
destruct Bod as[->| ->].
- split;[exact(YlIM en Ce Rd)|exact(get_account_seen en Ce Se)].
- split;[exact(code_ready en Ce Rd)|exact(QdcS.code_seen en Ce Se)]. }
split;[refine(Qsz.ready_lexical read_names body h(proj1 Mh)Ok _)|refine(seen_lexical read_names body h(proj1 Mh)Ok _)];intros f c y args b ls rt N L Here En;[exact(proj1(All f c y args b ls rt N L Here En))|exact(proj2(All f c y args b ls rt N L Here En))].
Qed.
End Heads.
Definition reader_codes:list(funname*N):=[(strlit "op_balance",49);(strlit "op_extcodesize",59);(strlit "op_extcodehash",63);(strlit "op_extcodecopy",60)].
Lemma reader_shapes c:List.In c reader_codes ->reader_code(bodyof(fst c)) /\excludes_site read_mark(fun f=>named read_names f||read_safe f)(bodyof(fst c))=true.
Proof.
intros[<-|[<-|[<-|[<-|[]]]]];(split;[|vm_compute;reflexivity]);cbn[fst].
- assert(B:bodyof(strlit "op_balance")=Yh guestFn_op_balance)by(vm_compute;reflexivity);rewrite B.
left;exists Yka,(strlit "a"),One,(strlit "get_account"),YBD;split;[exact op_balance_shape|vm_compute;repeat split;reflexivity].
- assert(B:bodyof(strlit "op_extcodesize")=Yh guestFn_op_extcodesize)by(vm_compute;reflexivity);rewrite B.
left;exists YAy,(strlit "code"),(Comb[One;One]),(strlit "ext_code_of"),size_tail;split;[exact op_extcodesize_shape|vm_compute;repeat split;reflexivity].
- assert(B:bodyof(strlit "op_extcodehash")=Yh guestFn_op_extcodehash)by(vm_compute;reflexivity);rewrite B.
left;exists Yka,(strlit "a"),One,(strlit "get_account"),hash_tail;split;[exact op_extcodehash_shape|vm_compute;repeat split;reflexivity].
- assert(B:bodyof(strlit "op_extcodecopy")=Yh guestFn_op_extcodecopy)by(vm_compute;reflexivity);rewrite B.
right;exact Yffq.
Qed.
Theorem readers_covered c:List.In c reader_codes ->YlIU(fst c)(snd c) /\opcode_slab(fst c)(snd c).
Proof.
intro I;destruct(reader_shapes c I)as(Code&Ok).
assert(Both:covered_starts(fun _ _ s0 r=>Yfi 3 s0 r ->forall head x s h,opcode_place(set_clock r s0)head x s h(bodyof(fst c))(snd c) ->Yod(bodyof(fst c))h/\sees_slab(bodyof(fst c))h)).
{ unfold opcode_place;refine(Ya8 _ _ _(Yab _ _ covered_ground_holds YmJ)).
intros input ctxt s0 r((D&_&_&U&P&_) &Targets)E head x s h(Hd&Open&Pre&On&Late&Site&Begin&_&Hit&Eq).
destruct(Targets head x Hd Open Pre On Late)as(bs&pl&rows&n&bo&arr&tx&log&buf&msg&fence&first&floor&O&Ta).
refine(reader_round _ input ctxt s0 r 1 x s h bs pl rows n bo arr tx log buf msg fence first floor D U P O _ Code Ok Site Begin Hit Eq).
intros p u At;pose proof(late_start _ _ _(late_everywhere 3 s0 r E p u At));lia. }
split;refine(Ya8 _ _ _ Both);intros input ctxt s0 r H E head x s h Pl;[exact(proj1(H E head x s h Pl))|exact(proj2(H E head x s h Pl))].
Qed.
End Qdh2.
Module Qdh3.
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
Import Qgr Qay QN QT QJ QbY QwD QpE Qhj Qa3 QaH.
Import FrameIterationWork Qsy Qa2 Qem.
Import Qfl QaP QbM QY.
Import Qwb QJ QY QvJ Qff.
Import QjS QlB QeC FrameIterationWork.
Import QAt Qhf Qkw Qcg QhT.
Import words.
Import lemmas.
Import asm.
Import Ast.
Import Qbe QT Qap QN Qay Qa7 Qum QbM Qab.
Import QhT QIm Qsp.
Import Qds Qfo Qcg QEz QF2 QdbT QpU.
Import QI1.
Import panSem.
Import panProps.
Import QT QN QbM Qay.
Import extra.
Import SourceSemantics.
Import list.
Import Qsx QoT Qhj Qem QJ QY QeQ Qg2 QaP Qm0.
Import Classical.
Import Qcg QAf.
Import List.
Import words alignment.
Import QaP QeQ Qay QbM QT QN Qds QeC Qm0 QGO QFy Qhc QGt Qfo Qcg Qvu QJ QY.
Import alist.
Import Qhf.
Import QpU QiA QhD Qgp Qcs QzL Qap QaX Qbp Qbu Qab QHs.
Import Qjc SiteTracker.
Import Basic.
Import Qem QeN.
Import finite_map alist.
Import alignment.
Import option.
Import SourceAllocation.
Import list rich_list.
Import Qjv QBv Qwa QT Qkz QeG Qa3 QaQ QAa QdH QFO QAv QAZ QfW QyS Qee QCY.
Import Lia.
Import pan_commonProps.
Import Ast HostMemory GasLimit.
Import QmN.
Import Challenge NatE Observations SourceSemantics SubmissionModel.
Import Qgr Qhv QeW QcJ QkV QY QN QaH Qay.
Import QJ FrameIterationWork.
Import QaP Qzk Qfl Qa2 QjS Qdx Qcg Qff QlB.
Import QhT Qsp QGP QeW Qff QKA QdbT.
Import QKB Qt1 Qhc QmY.
Import Base.
Import QN QT Qds QeC Qhc Qfo QmY Qkw QnR Qrl Qqj.
Import Lia List.
Import Qds QA0 QCE QrN QDr Qrl QnR Qqj QBr Qt1 QiA QlQ QdcA.
Import QdcB.
Import QdcA QT3 QUT QWv QWP.
Import QiA QlQ QyD.
Import QdbT QdcG QdcH QdcI QM3 QlM Qca.
Import QdcP.
Import QrN Q8A.
Import IRBackCapDecoderItems Qab Q7t.
Import QaQ Q23 QAr QAT.
Import alist finite_map.
Import QdYX QnR Qqj Qbe.
Import QbIt Qbe QAT Q23 QdYX QJe.
Import Parameters.
Import HostMemory.
Import Qas QT QJ Qab Qnu QN QaT Qat QiA QlQ QM3 QVC QyD QnC Qhf QeC QdH.
Import QcK QAM QlM QdcQ QJe.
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
Import Qgr Qay QN QT QJ QbY QwD QpE Qhj Qa3 QaH.
Import FrameIterationWork Qsy Qa2 Qem.
Import Qfl QaP QbM QY.
Import Qwb QJ QY QvJ Qff.
Import QjS QlB QeC FrameIterationWork.
Import QAt Qhf Qkw Qcg QhT.
Import words.
Import lemmas.
Import asm.
Import Ast.
Import Qbe QT Qap QN Qay Qa7 Qum QbM Qab.
Import QhT QIm Qsp.
Import Qds Qfo Qcg QEz QF2 QdbT QpU.
Import QI1.
Import panSem.
Import panProps.
Import QT QN QbM Qay.
Import extra.
Import SourceSemantics.
Import list.
Import Qsx QoT Qhj Qem QJ QY QeQ Qg2 QaP Qm0.
Import Classical.
Import Qcg QAf.
Import List.
Import words alignment.
Import QaP QeQ Qay QbM QT QN Qds QeC Qm0 QGO QFy Qhc QGt Qfo Qcg Qvu QJ QY.
Import alist.
Import Qhf.
Import QpU QiA QhD Qgp Qcs QzL Qap QaX Qbp Qbu Qab QHs.
Import Qjc SiteTracker.
Import Basic.
Import Qem QeN.
Import finite_map alist.
Import alignment.
Import option.
Import SourceAllocation.
Import list rich_list.
Import Qjv QBv Qwa QT Qkz QeG Qa3 QaQ QAa QdH QFO QAv QAZ QfW QyS Qee QCY.
Import Lia.
Import pan_commonProps.
Import Ast HostMemory GasLimit.
Import QmN.
Import Challenge NatE Observations SourceSemantics SubmissionModel.
Import Qgr Qhv QeW QcJ QkV QY QN QaH Qay.
Import QJ FrameIterationWork.
Import QaP Qzk Qfl Qa2 QjS Qdx Qcg Qff QlB.
Import QhT Qsp QGP QeW Qff QKA QdbT.
Import QKB Qt1 Qhc QmY.
Import Base.
Import QN QT Qds QeC Qhc Qfo QmY Qkw QnR Qrl Qqj.
Import Lia List.
Import Qds QA0 QCE QrN QDr Qrl QnR Qqj QBr Qt1 QiA QlQ QdcA.
Import QdcB.
Import QdcA QT3 QUT QWv QWP.
Import QiA QlQ QyD.
Import QdbT QdcG QdcH QdcI QM3 QlM Qca.
Import QdcP QdcQ QdcR.
Open Scope N_scope.
Open Scope hol_string_scope.
Import ListNotations.
Import Qdgu Qdh2.
  Definition reader_names:list mlstring:=List.map fst reader_codes.
Definition reader_plan:=Eval vm_compute in List.app call_plan(List.map(fun f=>(f,[]:list rng))reader_names).
Definition reader_table T X P:=fold_live lean_rate T X P 200 reader_plan((gao,([top],slab_account_fee))::read_rows T X P).
Definition reader_rows:list YbJ:=Eval vm_compute in(let T:=op_rows more_extras in let X:=op_loops in let P:=few_paid T X in let R:=reader_table T X P in List.map(fun f=>(f,([],plain_fee R f)))reader_names).
Print reader_rows.
Lemma reader_checked:let T:=op_rows more_extras in let X:=op_loops in let P:=few_paid T X in let R:=reader_table T X P in List.forallb(fun a:YbJ=>List.existsb(Ydc(fst a))reader_names&&(match fst(snd a)with[]=>true|_=>false end&&has_row R(fst a) (snd(snd a))))reader_rows=true.
Proof. vm_cast_no_check(eq_refl true). Qed.
Local Opaque evaluate Yi guestAst source_work fixed fixed_rows sharp_rows known YbL walk awalk lwalk fold_live op_rows op_loops Yel YfW grow low_base low_mid low_high few_paid set_rows Yl6 ready_fee get_fee zero_fee test_fee witness_fee back_fee.
Section Under.
Context {F:Type} (root:prog 64) (start:state 64 F).
Hypothesis Given:List.Forall(YaW root start)more_extras.
Hypothesis Pre:Yb2 lean_rate root start(Ydy few_pre).
Hypothesis Hot:YcM witness_rate root start(Qff.Ybh hot_layers).
Local Abbreviation T:=(op_rows more_extras).
Local Abbreviation P:=(few_paid T op_loops).
Lemma reader_table_hold:slab_reads root start ->List.Forall(Ybs lean_rate root start) (reader_table T op_loops P).
Proof.
intro Rd;unfold reader_table;apply fold_live_ok;[exact(op_rows_hold root start more_extras Given)|apply op_loops_hold|exact(few_paid_hold root start Given Pre Hot)|].
constructor;[exact(slab_account_row root start Given Pre Hot Rd)|exact(read_rows_hold root start Given Pre Hot)].
Qed.
End Under.
Theorem reader_rows_alive {F} (root:prog 64) (start:state 64 F):List.Forall(YaW root start)more_extras ->Yb2 lean_rate root start(Ydy few_pre) ->YcM witness_rate root start(Qff.Ybh hot_layers) -> (forall f,List.In f reader_names ->forall z,reached root start(bodyof f)z ->slab_reads(bodyof f)z) ->List.Forall(Ybs lean_rate root start)reader_rows.
Proof.
intros Given Pre Hot Rd;apply List.Forall_forall;intros a Ia.
pose proof(proj1(List.forallb_forall _ _)reader_checked a Ia)as Q;cbv zeta beta in Q;apply andb_true_iff in Q as[Q1 Q];apply andb_true_iff in Q as[Q2 Q3].
destruct a as[f[l n]];cbn[fst snd]in*;destruct l;[|discriminate Q2].
apply List.existsb_exists in Q1 as(g&Ig&Eg);destruct(Yc8 f g)as[<-|];[|discriminate Eg].
intros ps body sh D s vs At M H Lo Sh Rg;cbn[fst snd]in*.
assert(Eb:body=bodyof f)by(unfold bodyof;rewrite D;reflexivity).
assert(Rs:slab_reads body s)by(rewrite Eb in At|- *;exact(Rd f Ig s At)).
assert(G2:List.Forall(YaW body s)more_extras)by(refine(List.Forall_impl _ _ Given);intros b G ps' p sh' D' x r t k Ax;exact(G ps' p sh' D' x r t k(reached_trans _ _ _ _ _ _ At Ax))).
assert(P2:Yb2 lean_rate body s(Ydy few_pre))by(intros ps' b sh' D' x vs' Ax;exact(Pre ps' b sh' D' x vs'(reached_trans _ _ _ _ _ _ At Ax))).
assert(H2:YcM witness_rate body s(Qff.Ybh hot_layers))by(intros f0 ps' b rt n0 D' Q;exact(YlS _ _ _ _ _ _ _ At(Hot f0 ps' b rt n0 D' Q))).
exact(proj1(List.Forall_forall _ _)(reader_table_hold body s G2 P2 H2 Rs)(f,([],n))(has_row_in _ _ _ Q3)ps body sh D s vs(reached_root _ _)M H Lo Sh Rg).
Qed.
Definition open_rows:list YbJ:=List.app reader_rows slab_rows.
End Qdh3.
Module Qdh4.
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
Import Qgr Qay QN QT QJ QbY QwD QpE Qhj Qa3 QaH.
Import FrameIterationWork Qsy Qa2 Qem.
Import Qfl QaP QbM.
Import Qwb QJ QvJ Qff.
Import QjS Qjq QlB QeC FrameIterationWork.
Import QAt Qhf Qkw Qcg.
Import words.
Import lemmas.
Import asm.
Import Ast.
Import Qbe QT Qap QN Qay Qa7 Qum QbM Qab.
Import QIm Qsp.
Import Qds Qfo Qcg QcO QBL QEz QF2 QdbT QpU.
Import QI1.
Import panSem.
Import panProps.
Import QT QN QbM Qay.
Import extra.
Import SourceSemantics.
Import list.
Import Qsx QoT Qhj Qem QJ QeQ Qg2 QaP Qm0.
Import Classical.
Import Qcg QAf.
Import List.
Import words alignment.
Import QaP QeQ Qay QbM QT QN Qds QeC Qm0 QGO QFy Qhc QGt Qfo Qcg Qvu QJ.
Import alist.
Import Qhf.
Import QpU QiA QhD Qgp Qcs QzL Qap QaX Qbp Qbu Qab QHs.
Import Qjc SiteTracker.
Import Basic.
Import Qem QeN.
Import finite_map alist.
Import alignment.
Import option.
Import SourceAllocation.
Import list rich_list.
Import Qjv QBv Qwa QT Qkz QeG Qa3 QaQ QAa QdH QFO QAv QAZ QfW QyS Qee QCY.
Import Lia.
Import pan_commonProps.
Import Ast HostMemory GasLimit.
Import QmN.
Import Challenge NatE Observations SourceSemantics SubmissionModel.
Import Qgr QeW QcJ QN QaH Qay.
Import QJ FrameIterationWork.
Import QaP Qzk Qfl Qa2 QjS Qjq Qdx Qcg Qff QlB.
Import Qsp QGP QeW Qff QKA QdbT.
Import QKB Qt1 Qhc QmY.
Import Base.
Import QN QT Qds QeC Qhc Qfo QmY Qkw QnR Qrl Qqj.
Import Lia List.
Import Qds QA0 QCE QrN QDr Qrl QnR Qqj QBr Qt1 QiA QlQ QdcA.
Import QdcB.
Import QdcA QT3 QUT QWv QWP QdcC.
Import QiA QlQ QyD QdcC.
Import QdbT QdcG QdcH.
Open Scope N_scope.
Open Scope hol_string_scope.
Import ListNotations.
Import QdcI QdcQ Qdgu Qdh3.
  Definition fine_ranges:list rng:=Eval vm_compute in List.app[(96,159);(160,164);(165,239);(241,241);(242,242);(243,243);(244,244);(254,2^64-1)] (List.map(fun k=>(N.of_nat k,N.of_nat k)) (List.app(List.seq 0 84) (List.app(List.seq 86 10) (List.seq 246 8)))).
  Definition transient_mid T X P:=fold_live lean_rate T X P 200[(strlit "op_tstore",[]:list rng)] (low_mid T X P).
Definition low_mid_most:=let T:=op_rows more_extras in let X:=op_loops in let P:=few_paid T X in most_of(low_arm T X P(List.app open_rows(transient_mid T X P)))fine_ranges.
Definition low_mid_flat_of:=match low_mid_most with Some n=>n|None=>0 end.
Definition low_mid_flat:=Eval vm_compute in low_mid_flat_of.
Print low_mid_flat.
Lemma low_mid_checked:YdF low_mid_most low_mid_flat=true.
Proof. vm_cast_no_check(eq_refl true). Qed.
Definition low_high_most:=let T:=op_rows more_extras in let X:=op_loops in let P:=few_paid T X in most_of(low_arm T X P(low_high T X P))split_all.
Definition low_high_flat_of:=match low_high_most with Some n=>n|None=>0 end.
Definition low_high_flat:=Eval vm_compute in low_high_flat_of.
Print low_high_flat.
Definition low_select R:=lwalk lean_rate(op_rows more_extras)op_loops[]R 200[]Yex.
Definition low_select_flat_of:=match low_select[(dispatch_name,([top],low_high_flat))]with Some n=>n|None=>0 end.
Definition low_select_flat:=Eval vm_compute in low_select_flat_of.
Print low_select_flat.
Definition low_exit_quote:=let T:=op_rows exit_given in let X:=op_loops in let P:=few_paid(op_rows more_extras)X in lwalk lean_rate T X P(low_exit T X P)200[]Ybo.
Definition low_exit_flat_of:=match low_exit_quote with Some n=>n|None=>0 end.
Definition low_exit_flat:=Eval vm_compute in low_exit_flat_of.
Print low_exit_flat.
Local Opaque evaluate Yi guestAst source_work fixed fixed_rows sharp_rows known YbL walk awalk lwalk fold_live op_rows op_loops Yel YfW grow.
Section Alive.
Context {F:Type} (root:prog 64) (start:state 64 F).
Hypothesis Given:List.Forall(YaW root start)more_extras.
Hypothesis Pre:Yb2 lean_rate root start(Ydy few_pre).
Hypothesis Hot:YcM witness_rate root start(Qff.Ybh hot_layers).
Lemma transient_mid_hold:List.Forall(Ybs lean_rate root start) (transient_mid(op_rows more_extras)op_loops(few_paid(op_rows more_extras)op_loops)).
Proof.
unfold transient_mid;apply fold_live_ok;[exact(op_rows_hold root start more_extras Given)|apply op_loops_hold|exact(few_paid_hold root start Given Pre Hot)|exact(low_mid_hold root start Given Pre Hot)].
Qed.
End Alive.
End Qdh4.
Module Qdh5.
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
Import Qgr Qay Qao QN QT QQ QJ QbY QwD QpE Qhj Qa3 QaH.
Import FrameIterationWork Qsy Qa2 Qem.
Import Qfl QaP QbM.
Import Qcz Qwb QJ QvJ Qff.
Import QjS Qjq QlB QeC FrameIterationWork.
Import QAt Qhf Qkw Qcg.
Import words.
Import lemmas.
Import asm.
Import Ast.
Import Qbe QT Qap QN QQ Qao Qay Qa7 Qum Qbc QbM QaF Qab.
Import QbS QrF.
Import Qcm Qcz Qds Qfo Qcg QEz QF2 QdbT QpU.
Import QI1.
Import panSem.
Import panProps.
Import QT Qao QQ QN QbM Qay.
Import extra.
Import SourceSemantics.
Import list.
Import Qsx QoT Qhj Qem QJ QeQ Qao Qg2 QaP Qm0 Qcz.
Import Classical.
Import Qcg QAf.
Import List.
Import words alignment.
Import QaP QeQ Qay QbM Qao QT QN Qds QeC Qm0 QGO QFy Qhc QGt QQ Qfo Qcz Qcg Qvu QJ.
Import alist.
Import Qhf.
Import QpU QiA QhD Qgp Qcs QzL Qap QaX Qbp Qbu Qab QHs.
Import Qjc SiteTracker.
Import Basic.
Import Qem QeN.
Import finite_map alist.
Import alignment.
Import option.
Import SourceAllocation.
Import list rich_list.
Import Qjv QBv Qwa QfY Qiq QT Qkz Qvr QaF QeG Qa3 QaQ QoL QQ QdH QFO QAv QAZ QfW Qee.
Import Lia.
Import pan_commonProps.
Import Ast HostMemory GasLimit.
Import QmN.
Import Challenge NatE Observations SourceSemantics SubmissionModel.
Import Qgr QeW QcJ QN QaH Qao Qay.
Import QJ Qbc QbS FrameIterationWork Qcm QlP.
Import QaP Qzk Qfl QwT Qa2 QjS Qjq Qdx Qcz Qcg Qff QlB.
Import QGP QeW Qff QKA QdbT.
Import QKB Qt1 Qhc QmY.
Import Base.
Import Qao QN QT QQ Qds QeC Qhc Qfo QmY Qkw QnR Qrl Qqj.
Import Lia List.
Import Qds QA0 QCE QrN QDr Qrl QnR Qqj QBr Qt1 QiA QlQ QdcA.
Import QdcB.
Import Qao Qay QbM Qbc Qgz QlP QN QT QaP Qf0 QJ Qds Qhc QmY Qkw QwT QjS Qfl QrF QBT QQ Qjq Qcz Qcg Qvu Qhf Qfo QeC.
Import QaF FrameIterationWork Qcm Qab.
Import QlB QyD QdcI Qdh4 QdbT QdcG QdcH Qdh3.
Open Scope N_scope.
Open Scope hol_string_scope.
Import ListNotations.
Local Opaque evaluate Yi guestAst evaluate_decls source_work fixed fixed_rows sharp_rows known YbL walk awalk lwalk op_rows op_loops Yel YfW fold_live grow.
  Definition low_quick_price:=Eval vm_compute in 139+low_mid_flat.
Definition low_cleanup_price:=Eval vm_compute in 31+low_exit_flat.
Definition low_done_exit:=Eval vm_compute in 2+(1+N.max(low_select_flat+5)(28+low_exit_flat)).
Section Round.
Context {F:Type} (root:prog 64) (start:state 64 F).
Hypothesis Given:List.Forall(YaW root start)more_extras.
Hypothesis Pre:Yb2 lean_rate root start(Ydy few_pre).
Hypothesis Hot:YcM witness_rate root start(Qff.Ybh hot_layers).
  Hypothesis Calls:List.Forall(Ybs lean_rate root start)open_rows.
Let skip:=[84;85;240;245].
Lemma low_ranges:List.forallb(fun v=>orb(listed skip v) (List.existsb(fun a=>insideb a v)fine_ranges))Ykdg=true.
Proof. vm_compute;reflexivity. Qed.
Lemma mid_alive(s:state 64 F)a:List.In a fine_ranges ->reached root start dispatcher s ->mapped s ->has_heap s ->knows s[(strlit "op",a)] ->Ycl lean_rate s dispatcher low_mid_flat.
Proof.
intros Ia Site M H Kn.
destruct(YD4 _ _ _ a(YdT _ _ low_mid_checked)Ia)as(j&Q&Le).
exact(YiT _ _ _ _ _(lwalk_ok _ _ _ _ _ root start(op_rows_hold root start more_extras Given) (op_loops_hold root start) (few_paid_hold root start Given Pre Hot) (proj2(List.Forall_app _ _ _) (conj Calls(transient_mid_hold root start Given Pre Hot)))200%nat _ _ _ s Q Site M H Kn)Le).
Qed.
Theorem low_opcodes s t k:reached root start YR s ->mapped s ->has_heap s ->evaluate(YR,s)=(None,t) ->source_work YA YR s=Some k ->has_heap t/\room t<=room s/\ (k+lean_rate*room t<=low_quick_price+lean_rate*room s \/(exists b j,List.In(w2n b)skip/\~YbS s t k/\YvB s t b j/\k<=139+j) \/YbS s t k).
Proof.
intros At M Heap Run W.
destruct(YdS _ s t None YYS M Heap Run eq_refl)as[Down Ht].
split;[exact Ht|split;[exact Down|]].
pose proof low_ranges as All.
destruct(classic(YbS s t k))as[Clean|NC];[right;right;exact Clean|].
destruct(Ym9 s t k(proj1 M)Run W)as[Clean|(pc&u&b&j' &Pc&Byte&Go&J' &Same&K)];[contradiction|].
set(at_call:=Ybp(YaZ s)pc)in*;set(entry:=Ya2 at_call(w2w b))in*.
destruct(YhL at_call u _ j' (proj1 M)Byte Go J')as(z&j&J&Ends);fold entry in J,Ends.
assert(Cost:k<=139+j/\exists r,evaluate(dispatcher,entry)=(r,z) /\r<>Some TimeOut/\alive r=true/\(has_heap z ->room t<=room z)).
{ destruct Ends as[(rv&E&U&Kj)|(exn&h&E&Handler&H&Kj)].
- split;[lia|eexists;split;[exact E|split;[discriminate|split;[reflexivity|intros _]]]].
change(room(Yj t)<=room z);rewrite Same,U;apply N.le_refl.
- assert(Mz:mapped z)by exact(YI _ _ _ _ E(M:mapped entry)).
pose proof(YMb YA 3 _ _ YW8(set_var(strlit "err")exn(set_locals(locals at_call)z))h(proj1 Mz)H)as Hq.
split;[lia|eexists;split;[exact E|split;[discriminate|split;[reflexivity|intros Hz]]]].
change(room(Yj t)<=room z);rewrite Same;exact(proj1(YdS _(set_var(strlit "err")exn(set_locals(locals at_call)z))u None Y1v Mz Hz Handler eq_refl)). }
destruct Cost as(Cost&r&E&Nt&Rs&Low).
destruct(listed skip(w2n b))eqn:Open.
{ right;left;exists b,j;split.
- apply List.existsb_exists in Open as(v&In&Eq);apply N.eqb_eq in Eq;rewrite Eq;exact In.
- split;[exact NC|split;[exists pc;auto|exact Cost]]. }
left;pose proof(proj1(List.forallb_forall _ _)All(w2n b) (Ykdh b))as Rg;cbv beta in Rg;rewrite Open in Rg;cbn[orb]in Rg.
apply List.existsb_exists in Rg as(a&Ia&Ha).
pose proof(Yk6 root start s t k pc(proj1 M)At Run W NC Pc)as Call.
pose proof(Yjn root start at_call u _(proj1 M)Call Byte Go)as There.
assert(Kn:knows entry[(strlit "op",a)]).
{ intros y a0 v Ry Ly;cbn[rassoc]in Ry;destruct(Yc8 y(strlit "op"))as[->|];[|discriminate Ry];injection Ry as<-.
unfold entry,Ya2 in Ly;cbn[set_locals locals]in Ly;rewrite FLOOKUP_UPDATE in Ly;injection Ly as<-.
unfold ranged,ValWord;rewrite fcp_defs.w2n_w2w;exact(Ykdp a _ Ha). }
destruct(mid_alive entry a Ia There(M:mapped entry) (Heap:has_heap entry)Kn r z j E Nt J Rs)as[Paid Hz].
specialize(Low Hz);change(room entry)with(room s)in Paid.
pose proof(N.mul_le_mono_l _ _ lean_rate Low);change low_quick_price with(139+low_mid_flat);lia.
Qed.
End Round.
End Qdh5.
Module Qdh6.
Import QrG Qoo Qlp Qol.
Import BBCopy.
Import Qab Qq1 QoF QqG Qoz.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics.
Import Qas FrameIterationWork Qa3 QaP QaH QJ Qqt QnZ Qlj Qne QhK QgQ Qh4 Qn6 QqK QpB Qi4 QcG QN QG Qa2.
Import QpX Qo7 QcJ QfI QqC Qn8 QgZ Qbp QT QnK Qoi QoJ Qq6 QiV QhO.
Import ffi.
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
Import Qap.
Import SiteTracker.
Import Qbu QdH Qcs QaX QhD Qjc QcG Qke QcJ Qh4 Qrs QhO Qqc Qp7 Qp5 Qp6.
Import Qas.
Import FrameIterationWork.
Import Qa3 Qkh QfW Qfp Ql5 Qa2 Qbp QaP Qjv QgZ.
Import QT Qil QiK QnN QmD Qn2 QbF QaH QmV QjF Qna QJ Qab Qng Qpd QN Qgs QG.
Import BBPc BBJump BBSwap BBCopy Qee Qj5.
Import Qrn Qrt Qrk Qqg.
Import panSem.
Import QtX QsG QeW Qmz QcK QkQ Qcl Qcn.
Import FrameIterationWork.
Import Qu0 QvX.
Open Scope N_scope.
Import QvT QhE.
Import Qee Qa2 SiteTracker QAM QRW IRBackCapBuilderShift.
Import QdaG QdbV QdbW Qdbc Qdbf Qdbk.
Local Opaque evaluate Yi guestAst evaluate_decls.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
  Definition done_pairs:Prop:=covered_starts(fun _ _ s0 k=>forall s t,reached QG.entry_call(set_clock k s0)YR s ->evaluate(YR,s)=(None,t) ->QdcG.pairs_funded YR s).
Theorem done_pairs_hold:done_pairs.
Proof.
refine(Ya8 _ _ _(Yab _ _ Qdby.done_pairs_hold Qxq.done_pairs_hold)).
intros input ctxt s0 k[B P]s t At Run;split;[exact(B s t At Run)|exact(P s t At Run)].
Qed.
End Qdh6.
Module Qdh7.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics.
Import HostMemory.
Import SourceSemantics.
Import ffi.
Import Base.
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
Import Classical_Prop FunctionalExtensionality PropExtensionality.
Import list rich_list.
Import FunctionalExtensionality PropExtensionality.
Import List.
Import SourceSemantics Parameters.
Import QpG Qno Qdl Qb1 QdM Qap QbD Qbu QhV Qqv Qll QrK QrJ QrB QrO Qfb.
Import QuQ QrQ.
Import QfL Qc5 QhE QkQ Qv9 QrG Qoo Qlp Qol.
Import BBCopy.
Import QY Qab Qq1 QoF QqG Qoz.
Import Qas Qb2 QU QaF FrameIterationWork Qa3 QaG QaP QQ QaH Qai QJ Qaj Qqt QnZ Qlj Qne QhK QgQ Qh4 Qn6 QqK QpB Qi4 QcG QN QG Qa2 Qaz.
Import QpX Qo7 Qn4 QcJ QfI QqC Qn8 Qad Qah QgZ Qbp Qac QT QnK Qoi QaE QoJ Qq6 QiV QhO.
Import Qad Qap.
Import SiteTracker.
Import Qf9 QdH Qcs QaX QhD Qjc QcG Qke QcJ Qug Qh4 Qrs QhO Qqc Qp7 Qp5 Qp6 Qaz QaE.
Import QU.
Import Qa3 Qiq QmW Qkh QfW Qfp Ql5 QfY Qa2 Qbp QaP Qjv QbR QgZ.
Import QT Qil QiK QaG QnN QmD Qn2 QbF QaH Qac QmV QjF Qna QY Qng Qb1 Qpd Qgs.
Import BBPc BBJump BBSwap BBCopy Qee Qj5.
Import Qsu Qrn Qrt Qrk Qqg QtX QsG QeW Qmz.
Import QcK QkQ Qu0 QvX QuX.
Import QvT IRBackCapBuilderShift QhE.
Import Qvc.
Import Qdl Qas QdM QaF FrameIterationWork QbD Qah QQ Qbu QhV Qai QJ Qab Qvk Qru QfI Qfb Qpn QN QG QdU Qar.
Import QkF Qat Qux QiM QtI Qft Qb2 Qg7 QbQ Qc5 QyF QAO QxZ QPL Qav QlM QgD Quo QEm.
Import Parameters.
Import Parameters SourceSemantics.
Import QD9 QFd QEI Qnc Qbb QcWF QdNO.
Import Qra Q18 Qbk QcWC Qsv QdU Qlk Q0m Quw QkC QgV QcRg QSI Q75 Q7n Q4t QcRZ QcRR QcTw QcTx.
Import QcW0 QWa QcN1 QcRe QcTz QcOs QcW1 QdMi QdMh QdMd QdMe QdMb QdMW QdMg QdMf Q8U QcTy QcOg QcOt Q8j Q7K QyV QdMj QdMk QXZ Qyi Q8V Q91 QcRM QcW2 Q1j QcW5 Qru Q4P Qy3 QcOa Qzi Q0f Qoj QcK QdMo QdMr QdN0 QkQ QhE QbQ QdMl QdN8 QdNS QdNT QDQ Qkm QjJ Qe0 QrH QtI QlM Q76 Quo QbYy QEF QbcH QL7 QbYx Qfp.
Import Qhl QaT Q0Q QR6 QwK QHf QU QX7 QlZ Q09 Qfb Qaz.
Import QoQ QWb QSf Qa7 QfZ QaG Qah QYI Qll QZX Qnu QZP QIF Qb1 Qap QbR Q0B Q0A QkF QZO QO0 QbYv QbYw Q0V Qas Qb2 QT Qav QdM QaF Qft QbD QaE Qpf Qql QQ QbF Qbu Qac QUq Qai QJ Qab Qaj QYe QXG QZw QWj QyE QY QN QG Qg7 Qar Qad QiM Qat Q0b Q1l QC0 QQ0 Qc5 Q1i QXf QTK QPE Q1o Q1n Q1m.
Import QLQ QuF Qbl QaM SiteTracker QJg QOk Qsz QgD QYH QXF QSU Qdl QlS QKi QzG.
Import QSr QAO QKE QyF.
Import byte.
Import QE4 QDe QpI Qdx QlS QAL Qwz Qby QGk QGl QDs QbQ QGL Qy3 QlZ QIC QID QIz QIK Qoj QD3 QFj QH8 Qxd QCp QoQ Qsv Qzv.
Import QCi QJu MessageFields.
Import Qa7 QFf Qyi QIU QFY QyV QHw QC1 QHr QJj Qw7 Qzi QJC QjJ QS4 QiZ QK4 QaM Qbl QgI Qra QfZ QD9 QDQ QkC Qbk Qft Qpf QFd QrH QyE QEI Qnc Qlk Qbb Qg7.
Import GasLimit.
Import Challenge NatE Observations SubmissionModel.
Import Classical_Prop.
Import QpG Qno Qqv Qll QrK QrJ QrB QrO QuQ QrQ QfL Qc5 Qv9 QrG Qoo Qlp Qol Qq1 QoF QqG Qoz Qb2 Qqt QnZ Qlj Qne QhK QgQ Qn6 QqK QpB Qi4 QpX Qo7 Qn4 QqC Qn8 QnK Qoi QoJ Qq6 QiV Qf9 QdH Qcs QaX QhD Qjc QcG Qke QcJ Qug Qh4 Qrs QhO Qqc Qp7 Qp5 Qp6 Qaz QaE QU Qa3 Qiq QmW Qkh QfW Ql5 QfY Qa2 Qbp QaP Qjv QgZ QT Qil QiK QaG QnN QmD Qn2 QaH QmV QjF Qna Qng Qpd Qgs.
Import BBPc BBJump BBSwap BBCopy Qee Qj5.
Import Qsu Qrn Qrt Qrk Qqg QtX QsG QeW Qmz QcK QkQ.
Import Qu0 QvX QvT IRBackCapBuilderShift.
Import QhE Qvc Qas.
Import QdM FrameIterationWork QbD Qbu QhV.
Import Qab Qvk Qru QfI Qfb Qpn QdU Qar QkF Qat Qux QiM QtI QuF Qkm QuX.
Import QAM QxZ QRW QlM QgD Quo Qav QMw Qb1 QaF Qap Qah Qfp QQ QbF Qac Qai QJ Qaj QQz QY QN QG Qad QYd Qdl Qw7 QWL QC0 QQv QCC Qsz.
Import SiteTracker.
Import QSk QbR Qcs5 QEm Qdgv QdcS QdcT QdcR QJe QLQ QAO.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import SourceSemantics Parameters.
Import extra.
Import alignment.
Import Ast.
Import Parameters.
Import SourceSemantics.
Import lemmas.
Import Parameters SourceSemantics.
Import HostMemory.
Import QD9 Qb2 QFd QEI Qnc Qbb Qg7 QcWF QdNO.
Import QSr QL7 Qa7.
Import Qra Q18 QzG Qbk Qft QcWC QyE Qsv Qlk Qad Q0m Quw QkC QaM QgV QcRg QSI Q75 Q7n Q4t QcRZ QcRR QcTw QcTx.
Import QcW0 QWa QcN1 QbF QcRe QcTz QcOs Qat QcW1 QdMi QdMh QdMd QdMe QdMb QdMW QdMg QdMf Q8U QiM Qbl QcTy QcOg QcOt Q8j Q7K QyV QdMj QdMk QXZ QfZ Qyi QEF QHf QU Q8V Qfp Qpf QbR Q91 QcRM QcW2 Q1j QcW5 QlZ Q4P QpG Qno Qb1 Qa3 Qap QaG QaE Qbp QaP QaH Qac Qaj Qqv Qll QrK QrJ QrB QrO QhK QgQ QY Qi4 QT QuQ QrQ QfL.
Import Qv9 Qvc.
Import Qdl Qas QdM QaF FrameIterationWork QbD Qah QQ Qbu QhV Qai QJ Qab Qvk Qru QfI Qfb Qpn QN QG QdU Qar.
Import Qy3 Qql QcOa Qzi Q0f Qaz Qoj SiteTracker QcK QdMo QdMr QdN0 QkQ QhE.
Import QbQ QdMl QdN8 QdNS QdNT Qc5 QTK QkF QDQ Qkm QjJ Qe0 QrH QuF QtI QyF QLQ QAO Qav QlM QgD Q76 Qsz Quo QKE QEm Qdgw Qdgx QdcS.
Open Scope N_scope.
Open Scope hol_string_scope.
Import ListNotations.
Local Opaque evaluate Yi guestAst.
  Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Section TrackCache.
Context(cacheTag:YfQ).
Theorem placed_seen input ctxt s0 k(s u:S)p bs pl rows n bo arr tx log buf msg fence first ws kb X:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in reached QG.entry_call start Yz s ->reached Yz s p u ->Ya1 start ws ->YcU cacheTag s bs pl rows n bo arr tx log buf msg fence first ws kb X ->placed_at ws bs u ->slab_seen u.
Proof.
intros D start Site At Work Ps Pu.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YQ _ _ _ D)).
assert(Lim:w2n bs<=w2n Yy/\FLOOKUP(globals s)(strlit "bs")=Some(ValWord bs)).
{ pose proof(YHh cacheTag s _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Ps)as(hp&_&_&_&_&_&L&A1&A2&A3&A4&A5&Bs&_);split;[lia|exact Bs]. }
destruct Ps as(_&item&ad&inner& (Place&Pref) &_).
destruct Pu as(Place2&_).
pose proof(dispatch_ws _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Pref)as Ws.
destruct(dispatch_slab input ctxt s0 k s ws bs D Site(proj2 Lim) (proj1 Lim)Work Place Ws)as(b2&w2&ch&nb&ki&li&Gb&Fo).
pose proof(dispatch_keys s u p(proj1(path_mapped _ _ _ _ M Site))At)as Keys.
destruct Fo as(W&Nb& (Ka&Kb&Kr) &_&_&_&_&_&_&_&Fr&Nw).
rewrite Ws in W;injection W as<-.
refine(placed_slab u ws bs nb Place2 _ _ _ _ Fr Nw(proj1 Lim)).
- rewrite Keys by(left;reflexivity);exact(proj2 Lim).
- rewrite Keys by(right;left;reflexivity);exact Ws.
- rewrite Keys by(right;right;left;reflexivity);exact Nb.
- split;[rewrite Keys by(right;right;right;left;reflexivity);exact Ka|split;[rewrite Keys by(right;right;right;right;left;reflexivity);exact Kb|exact Kr]].
Qed.
Theorem paid_slab {ow} input ctxt s0 k lower(s u h:S)op ev rec tail root stack l bs pl rows n bo arr tx log buf msg fence first ws kb X:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in reached QG.entry_call start Yz s ->reached Yz s(Yh(Yax op))h ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->evaluate(Yz,s)=(ow,u) ->lower<=clock u ->(op=241 \/op=242) ->Yj h=Yj s ->Ya1 start ws ->w2n(YE bs)+64<=w2n log ->w2n bs+80<=w2n log ->w2n log+YP<=w2n tx ->mapped s ->nested_frames root stack((ev,rec)::tail) ->xinv ev rec tail l s ->let Layout:=fun x=>YcU cacheTag x bs pl rows n bo arr tx log buf msg fence first ws kb X in Layout s ->Yad s ev ->YZ s ->let builder:=BuilderKeyBuffer buf in YfM s bs pl rows n bo arr tx log builder msg fence first ->Ybi s ev msg ->YbO s msg 152 ->YbO s msg 160 ->YcA bs tx msg fence first s ev ->FLOOKUP(globals s)(strlit "journal")=Some(ValWord log) ->YzJ s tx -> (forall g sp sender recipient,reached QG.entry_call start Ybn g ->(forall r t,evaluate(Ybn,g)=(r,t) ->lower<=clock t) ->FLOOKUP(globals g)(strlit "ev")=Some(ValWord ev) ->FLOOKUP(globals g)(strlit "cur_cont")=Some(ValWord rec) ->empty_word g ->YZ g ->FLOOKUP(globals g)(strlit "scratch_ptr")=Some(ValWord sp) ->w2n sp<=w2n ev ->Layout g ->Ybu g bs pl rows n bo arr tx log builder msg fence first ->FLOOKUP(globals g)(strlit "journal")=Some(ValWord log) ->Ya g(strlit "caller")sender ->Ya g(strlit "to")recipient ->Ycp bs tx msg fence first g sender ->Ycp bs tx msg fence first g recipient ->all_reads(placed_at ws bs)Ybn g) ->sees_slab(Yh(Yax op))h.
Proof.
intros D start Site Hit U P Body Low Op Eq Work KeyGap Before After Ms N Inv Layout Seed Buf Arena builder Lay Links W1 W2 Targ Journal Lk Leaf t To.
pose proof(proj1 Inv)as Ex.
destruct(YaK _ _ _ N)as((Fr&Gap&_) &_).
pose proof(path_mapped _ _ _ _ Ms Hit)as Mh.
pose proof(f_equal(@Yx HostMemory.HostMemory)Eq:Yx h=Yx s)as MG.
pose proof(YHh cacheTag s _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Seed)as RM.
set(f0:=Yax op)in*.
assert(Kind:f0=guestFn_op_call \/f0=guestFn_op_callcode)by(unfold f0;destruct Op as[->| ->];[left|right];reflexivity).
assert(Ok:excludes_site read_mark(fun f=>in_list YlIS f||read_safe f)(Yh f0)=true)by(destruct Kind as[->| ->];[exact(proj1(proj2 read_paid_closed))|exact(proj2(proj2 read_paid_closed))]).
destruct(Yh9 read_mark(in_list YlIS)read_safe(proj1 read_paid_closed)(Yh f0)h _ t(proj1 Mh)Ok To ltac:(vm_compute;reflexivity))as(f&c&caller&args&b&ls&rt&Nm&L&Here&Enter&In).
destruct(named_one _ _ Nm)as[<-|Small].
2:{ pose proof(small_layout cacheTag input ctxt s0 k lower s u h op ev rec bs pl rows n bo arr tx log buf msg fence first ws kb X c caller f args D Site Hit U P Body Low Op Eq Work KeyGap Before After Ms Fr Gap Ex Seed Buf Arena Lay Links W1 W2 Targ Lk Small L Here)as Lc.
pose proof(reached_trans _ _ _ _ _ _ Hit(Y8 _ _ _ _ L))as Rc.
exact(small_body f caller args b ls rt(path_mapped _ _ _ _ Mh(Y8 _ _ _ _ L))Small(pinned_slab cacheTag input ctxt s0 k s caller _ bs pl rows n bo arr tx log buf msg fence first ws kb X D Site Rc Work Seed Lc)Enter t In). }
destruct(paid_site op h c caller args b ls rt Op Mh L Here Enter)as(-> &tgt&v&pre&Path&Prefix&Data&Same0&Args).
set(en:=set_locals ls(dec_clock caller))in*.
assert(Reach:reached(Yh f0)h Ybn en)by exact(Ybz _ _ _ _ _ _ _ _ _(Y8 _ _ _ _ L)Here Enter).
pose proof(reached_trans _ _ _ _ _ _ Hit Reach)as At.
assert(Pfx:forall h1 pre1,reached Yz s(Yh f0)h1 ->Yj h1=Yj s ->evaluate(before_mark Yb8(Yh f0),h1)=(None,pre1) ->rjbL h1 ev rec pre1/\Layout pre1/\Ybu pre1 bs pl rows n bo arr tx log builder msg fence first).
{ intros h1 pre1 Hit1 Eq1 Run1.
pose proof(f_equal(@Yx HostMemory.HostMemory)Eq1:Yx h1=Yx s)as MG1.
assert(Ah:YZ h1)by(unfold YZ,YaH;rewrite(f_equal snd MG1:globals h1=globals s);exact Arena).
pose proof(prefix_call cacheTag input ctxt s0 k lower s u h1 op ev rec bs pl rows n bo arr tx log buf msg fence first ws kb X D Site Hit1 U P Body Low Op Eq1 Work KeyGap Before After Ms Fr Gap Ex Seed Buf Arena RM Lay Links W1 W2 Targ)as Wr.
destruct(paid_links_prefix cacheTag h1 ev rec bs pl rows n bo arr tx log buf msg fence first ws kb X f0 pre1 None Kind(path_mapped _ _ _ _ Ms Hit1)Fr Gap(YeG s h1 ev rec MG1 Ex)Before After(Yem s h1 ev MG1 Buf)Ah(pinned_frame cacheTag s h1 bs pl rows n bo arr tx log buf msg fence first ws kb X Before After Eq1 Seed)Wr(YZA s h1 tx Lk MG1(f_equal(@memaddrs 64 _)Eq1)(f_equal(@be 64 _)Eq1))Run1 Logic.I)as(Live&Q&_&_&LkP).
destruct(YklF input ctxt s0 k lower s u h1 op ev rec bs pl rows n bo arr tx log builder msg fence first pre1 D U P Site Hit1 Body Low Op(path_mapped _ _ _ _ Ms Hit1)Eq1 Fr Gap Ex Arena Lay Links W1 W2 Buf RM Targ Journal Run1)as(_&Ix1&_).
exact(conj Live(conj Q(Ykkn cacheTag pre1 _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Q Ix1 LkP))). }
destruct(Pfx h pre Hit Eq Prefix)as(Live&Q&_).
assert(Time:lower<=clock pre).
{ destruct(evaluate(tgt,v))as[flag last]eqn:E.
pose proof(Ya7 _ _ _ _ _ _ _ _(reached_trans _ _ _ _ _ _ Hit(cut_path_reaches _ _ _ _ _ Path))Body E)as T.
pose proof(evaluate_clock _ _ _ _ E)as Final.
destruct(YAg _ _ _ _ _ Path)as(w&RunW&Lw).
rewrite Prefix in RunW;injection RunW as<-;lia. }
destruct(YklG input ctxt s0 k lower s u op ev rec bs pl rows n bo arr tx log builder msg fence first D U P Site Body Low Op Fr Gap Ex Arena Lay Links W1 W2 Buf RM Targ Journal(fun h1 Hit1 Eq1 pre1 Run1 _=>ex_intro _ bs(ex_intro _ pl(ex_intro _ rows(ex_intro _ n(ex_intro _ bo(ex_intro _ arr(ex_intro _ tx(ex_intro _ log(ex_intro _ builder(ex_intro _ msg(ex_intro _ fence(ex_intro _ first(proj2(proj2(Pfx h1 pre1 Hit1 Eq1 Run1)))))))))))))))h Hit Eq pre Prefix Time)as(Tables&Log&Key).
pose proof(eq_trans Same0(eq_sym Data):Yx en=Yx pre)as Same.
assert(Ev:YF h ev)by(unfold YF;rewrite(f_equal(@globals _ _)Eq:globals h=globals s);exact(proj1(proj1 Ex))).
destruct(YTe h pre v en ev f0 tgt bs tx msg fence first Kind Mh Fr Ev Path Data Args Key)as(sender&recipient&From&Toward&Sender&Recipient).
destruct(evaluate_invariants _ _ _ _ Prefix)as(D0&_&B&_).
assert(Dom:memaddrs en=memaddrs pre)by(rewrite D0;exact(YbH _ _ _ _ Reach)).
assert(Byte:be en=be pre)by(rewrite B;exact(reached_byte_order _ _ _ _ Reach)).
assert(Pass:forall addr,Ycp bs tx msg fence first pre addr ->Ycp bs tx msg fence first en addr).
{ intros addr[K|K];[now left|right].
refine(Yca pre en bs tx msg fence first addr _ K).
intros owns R.
refine(Yji pre en bs tx msg fence first owns R _ _ _ _).
- exact Dom.
- exact Byte.
- intros key _;now rewrite(f_equal snd Same:globals en=globals pre).
- intros q _;now rewrite(f_equal fst Same:memory en=memory pre). }
pose proof Live as((Exp&_) &_&Ga).
pose proof(YeG pre en ev rec Same Exp)as St.
pose proof St as((Aev&Cur&Em&Pl) &_).
destruct Pl as(b0&sp0&cap&fp&top&_&_&_&_&_&_&_&Sp&_&_&_&Top).
refine(placed_seen input ctxt s0 k s t _ bs pl rows n bo arr tx log buf msg fence first ws kb X D Site(reached_trans _ _ _ _ _ _ Hit To)Work Seed _).
refine(Leaf en top sender recipient(reached_trans _ _ _ _ _ _ Site At)_ Aev Cur Em _ Sp Top _(Yd0 pre en _ _ _ _ _ _ _ _ _ _ _ _ Same Dom Byte Tables)_ From Toward(Pass _ Sender)(Pass _ Recipient)t In).
- intros r z Rn;exact(N.le_trans _ _ _ Low(Ya7 _ _ _ _ _ _ _ _ At Body Rn)).
- unfold YZ,YaH;rewrite(f_equal snd Same:globals en=globals pre);exact Ga.
- refine(YtI cacheTag pre en bs pl rows n bo arr tx log buf msg fence first ws kb X Before After _ Q).
refine(conj(f_equal snd Same)(conj Dom(conj Byte _)));intros;now rewrite(f_equal fst Same:memory en=memory pre).
- now rewrite(f_equal snd Same:globals en=globals pre).
Qed.
End TrackCache.
End Qdh7.
Module Qdh8.
Import byte.
Import QE4 Qll QDe QpG Qqv QpI Qdx QkF QiM Qat QAL Qwz QiK Qby Qra QGk QGl QDs Qas Qil QbQ QaE QbR QGL Qy3 QlZ QIC QID QIz QIK Qfb QD3 QFj QH8 QcK Qxd QCp.
Import SiteTracker QoQ Qsv Qzv QCi.
Import Qar QuF QJu Qf1 QhE QJo.
Import Qt9 QaM MessageFields Qa7.
Import asm.
Import Classical.
Import HostMemory.
Import QFf Qyi QIU QFY QyV Qdl QHw QC1 QHr QJj Qbk Qah QbF Qac Qw7 Qai QJ Qab Qzi QY Qc5 QG Qbb.
Import string.
Import finite_map.
Import mlstring.
Import panLang.
Import panProps.
Import Ast.
Import QT QN QU.
Import Base.
Import words alignment.
Import lemmas.
Import panSem.
Import SourceSemantics Parameters.
Import Qap QQ Qaa QJC Qlk Qkm QjJ Quk QB7 QzN QIw Qq8 QAM.
Import Quk QB7 QzN QIw Qq8 QAM QS4 QxZ QlM Q76 Qsz Quo QdcS Qdgx Qdgy Qdgz.
Open Scope N_scope.
Import ListNotations.
Local Opaque evaluate Yi guestAst.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Local Abbreviation child_body:=(Yh guestFn_start_child).
Local Abbreviation message_site:=Qt9.child_msg_site.
Lemma read_start_one {Seen:S->Prop}(e:S):code e=Yi ->Ya e(strlit "kind")(n2w 1) -> (reached child_body e YeQ(YhZ e) ->all_reads Seen YeQ(YhZ e)) ->all_reads Seen child_body e.
Proof.
intros C K All.
refine(ready_lexical[strlit "destroy_storage";strlit "increment_nonce";strlit "frame_start"]child_body e C ltac:(vm_compute;reflexivity)_).
intros f c x args b ls rt N L Here En.
assert(St:start_calls c=true).
{ refine(YrK _ _ _ _ Here _);unfold named in N;cbn[existsb List.map]in N|- *.
repeat rewrite orb_true_iff in N;repeat rewrite orb_true_iff;repeat rewrite bool_decide_spec in N|- *;intuition congruence. }
destruct(start_walk e x c L St)as[(In&_)|(z&Run&_&Rz&In)].
{ contradiction(prelude_no_call e x c f args K In Here). }
rewrite(proj1(YapX e K))in Run;injection Run as<-.
pose proof(Ybz _ _ _ _ _ _ _ _ _(Y8 _ _ _ _ In)Here En)as Rb.
intros d Rd;exact(All Rz d(reached_trans _ _ _ _ _ _ Rb Rd)).
Qed.
Theorem generic_ready {Seen:S->Prop}(g:S)ev rec sp:mapped g ->FLOOKUP(globals g)(strlit "ev")=Some(ValWord ev) ->FLOOKUP(globals g)(strlit "cur_cont")=Some(ValWord rec) ->empty_word g ->YZ g ->YH ev ->FLOOKUP(globals g)(strlit "scratch_ptr")=Some(ValWord sp) ->w2n sp<=w2n ev -> (forall z m,reached Ybn g YeQ z ->generic_open g z m ev rec ->all_reads Seen YeQ z) ->all_reads Seen Ybn g.
Proof.
intros M Ev Cur Em Ar Fr Sp Side All.
pose proof Em as(empty&Empty).
pose proof Ar as(hp&fp&sp0& (Hp&Fp&Sp0) &Ord).
rewrite Sp in Sp0;injection Sp0 as<-.
pose proof(proj1(proj2 Fr))as Roof;change(w2n ev+280<=2965299200)in Roof.
pose proof(proj1 Fr)as Floor.
refine(ready_lexical[strlit "start_child"]Ybn g(proj1 M)ltac:(vm_compute;reflexivity)_).
intros f c x args b ls rt N L Here En.
unfold named in N;cbn[existsb]in N;apply orb_true_iff in N as[N|N];[|discriminate N];apply bool_decide_spec in N;subst f.
destruct(generic_walk g x c args ev empty(proj1 M)Ev Empty L Here)as(v&Rv&Lv&Slots&Gv&Foot).
pose proof(path_mapped _ _ _ _ M Rv)as Mv.
pose proof Ord as(_&Fl&Lo&Hi&_).
destruct(message_walk v x c args ev sp fp Mv ltac:(rewrite Gv;exact Ev)ltac:(rewrite Gv;exact Sp)ltac:(rewrite Gv;exact Fp)Hi Side Fr Lv Here)as(m&Rx&_&Ea&Cm&Low&High&Gx&Addr&Quiet& (Dm0&Dm) &Keep).
pose proof(path_mapped _ _ _ _ Mv Rx)as Mx.
destruct(child_binding_call x args b ls rt m Mx Cm Ea En)as(-> &Ce&Ke&Se).
set(e:=set_locals ls(dec_clock x))in*.
pose proof(reached_trans _ _ _ _ _ _ Rv(Ybz _ _ _ _ _ _ _ _ _ Rx Here En))as Re.
apply read_start_one;[exact(proj1 Mx)|exact Ke|intro Rz].
refine(All _ m(reached_trans _ _ _ _ _ _ Re Rz)_).
assert(Loc:forall key,key<>strlit "csnap" ->FLOOKUP(locals(YhZ e))key=FLOOKUP(locals e)key).
{ intros key Ne;unfold YhZ;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide _)as[Bad|_];[congruence|reflexivity]. }
assert(Glob:globals(YhZ e)=globals g|+ (strlit "scratch_ptr",ValWord m))by(change(globals x=globals g|+ (strlit "scratch_ptr",ValWord m));rewrite Gx,Gv;reflexivity).
assert(Gother:forall key,key<>strlit "scratch_ptr" ->FLOOKUP(globals(YhZ e))key=FLOOKUP(globals g)key).
{ intros key Ne;rewrite Glob,FLOOKUP_UPDATE;destruct(decide _)as[Bad|_];[congruence|reflexivity]. }
split;[exact Mx|].
split;[unfold Ya;rewrite Loc by discriminate;exact Ce|].
split;[unfold Ya;rewrite Loc by discriminate;exact Ke|].
split.
{ intros key I;destruct(classic(key=strlit "csnap"))as[->|Ne].
- exists(n2w 0);unfold Ya,YhZ;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity.
- destruct I as[<-|I];[congruence|destruct(Se key I)as(w&W);exists w;unfold Ya;rewrite(Loc key Ne);exact W]. }
split;[rewrite Gother by discriminate;exact Ev|].
split;[rewrite Gother by discriminate;exact Cur|].
split.
{ exists hp,fp,m;split.
- split;[rewrite Gother by discriminate;exact Hp|split;[rewrite Gother by discriminate;exact Fp|rewrite Glob,FLOOKUP_UPDATE;reflexivity]].
- destruct Ord as(B1&B2&B3&B4&B5&H&F&_).
assert(Align:aligned 3 m=true).
{ apply YJZ;rewrite<-(proj2 Mx);exact Dm0. }
unfold YbD;repeat split;assumption||lia. }
split;[exists empty;rewrite Gother by discriminate;exact Empty|].
split;[rewrite Glob,FLOOKUP_UPDATE;reflexivity|].
split;[change(dimword 64)with 18446744073709551616;lia|split;[lia|]].
split;[exact Dm|].
split.
{ intro Q;exact(Quiet(YdDq g v Q(fun k I=>Slots k(or_intror(or_intror I))))). }
split.
{ intros a0 b0 A B;apply Addr;unfold Ya;rewrite Slots by(unfold YgMF;cbn;auto);assumption. }
split;[exact Gother|].
intros q Small;change(memory x q=memory g q);rewrite Keep by(left;lia);apply Foot.
intros off I E;apply(f_equal w2n)in E;rewrite Yq in E by(change(dimword 64)with 18446744073709551616;cbn in I;intuition lia);lia.
Qed.
Theorem generic_quiet_ready {Seen:S->Prop}(g:S)ev rec sp:mapped g ->FLOOKUP(globals g)(strlit "ev")=Some(ValWord ev) ->FLOOKUP(globals g)(strlit "cur_cont")=Some(ValWord rec) ->empty_word g ->YZ g ->YH ev ->FLOOKUP(globals g)(strlit "scratch_ptr")=Some(ValWord sp) ->w2n sp<=w2n ev ->Ymc g ->all_reads Seen Ybn g.
Proof.
intros M Ev Cur Em Ar Fr Sp Side Q.
refine(generic_ready g ev rec sp M Ev Cur Em Ar Fr Sp Side _).
intros z m _(Mz&Cm&Kd&Sc&Ez&Cz&Az&Emz&Pz&Room&Low&Dm&Qz&_).
exact(open_quiet_ready z m(n2w 1)ev rec Mz Cm Kd Sc Ez Cz Az Emz Fr Pz Room Low Dm(Qz Q)).
Qed.
Section Pins.
Context(cacheTag:YfQ).
Theorem generic_paid_ready ws kb X input ctxt s0 k lower(g:S)ev rec sp bs pl rows n bo arr tx log buf msg fence first sender recipient:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in let builder:=BuilderKeyBuffer buf in YC QG.entry_call start lower ->YB QG.entry_call start lower ->reached QG.entry_call start Ybn g ->late_run lower Ybn g ->Ya1 start ws ->w2n bs+80<=w2n log ->w2n log+YP<=w2n tx ->FLOOKUP(globals g)(strlit "ev")=Some(ValWord ev) ->FLOOKUP(globals g)(strlit "cur_cont")=Some(ValWord rec) ->empty_word g ->YZ g ->YH ev ->FLOOKUP(globals g)(strlit "scratch_ptr")=Some(ValWord sp) ->w2n sp<=w2n ev ->YcU cacheTag g bs pl rows n bo arr tx log buf msg fence first ws kb X ->Ybu g bs pl rows n bo arr tx log builder msg fence first ->FLOOKUP(globals g)(strlit "journal")=Some(ValWord log) ->Ya g(strlit "caller")sender ->Ya g(strlit "to")recipient ->Ycp bs tx msg fence first g sender ->Ycp bs tx msg fence first g recipient ->all_reads(placed_at ws bs)Ybn g.
Proof.
intros D start builder U P Site Late Work Before After Ev Cur Em Ar Fr Sp Side Bundle Tbl Journal Caller To Sender Recipient.
assert(Map:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YQ _ _ _ D)).
pose proof(path_mapped _ _ _ _ Map Site)as M.
refine(generic_ready g ev rec sp M Ev Cur Em Ar Fr Sp Side _).
intros z m R(Mz&Cm&Kd&Sc&Ez&Cz&Az&Emz&Pz&Room&Low&Dm&_&Addr&Gother&Keep).
assert(Dz:memaddrs z=memaddrs g)by exact(YbH _ _ _ _ R).
assert(Bz:be z=be g)by exact(reached_byte_order _ _ _ _ R).
destruct(low_frame cacheTag g z bs pl rows n bo arr tx log buf msg fence first ws kb X Dz Bz Gother Keep Before After Tbl Bundle)as(Tz&Bdz&Pass).
destruct(Addr sender recipient Caller To)as(Cs&Cr).
exact(open_site_ready cacheTag ws kb X input ctxt s0 k lower z m(n2w 1)ev rec bs pl rows n bo arr tx log buf msg fence first sender recipient D U P(reached_trans _ _ _ _ _ _ Site R)(late_reached _ _ _ _ _ Late R)Work Before After Cm Kd Sc Ez Cz Az Emz Fr Pz Room Low Bdz Tz ltac:(rewrite Gother by discriminate;exact Journal)Cs Cr(YgB g z _ _ _ _ _ sender Pass Sender)(YgB g z _ _ _ _ _ recipient Pass Recipient)).
Qed.
End Pins.
End Qdh8.
Module Qdh9.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics.
Import HostMemory.
Import SourceSemantics.
Import ffi.
Import Base.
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
Import Classical_Prop FunctionalExtensionality PropExtensionality.
Import list rich_list.
Import FunctionalExtensionality PropExtensionality.
Import List.
Import SourceSemantics Parameters.
Import QpG Qdl QbZ QhH QdM Qmj Qap QbJ QbD Qbu Qhb QhV QoY Qd3 Qqv Qll QrK QrJ QrB QrO Qk4 Qfb QkK QjV.
Import QuQ QrQ.
Import QfL Qec Qc5 QdE QhE QkQ Qv9 QrG Qoo Qlp QfJ Qol.
Import BBCopy.
Import Qab Qq1 QoF QqG Qoz.
Import Qas QaF FrameIterationWork Qa3 QaG QaP QQ QaH Qai QJ Qaj Qqt QnZ Qlj Qne QhK QgQ Qh4 Qn6 QqK QpB Qi4 QcG QaR QN QG Qa2 Qcp.
Import QpX Qo7 QcJ QfI QqC Qn8 Qah QgZ Qbp Qac QT QaJ QnK Qoi QoJ Qq6 QiV QhO.
Import Qap.
Import SiteTracker.
Import Qf9 QdH Qcs QaX QhD Qcp Qjc QcG Qke QcJ Qh4 Qrs QhO Qqc Qp7 Qp5 Qp6.
Import Qa3 QmW Qkh QfW Qfp Ql5 Qa2 QmB Qbp QaP Qjv QhH QgZ.
Import QT Qca Qil QiK QaG QnN QmD Qn2 QbF QaH Qac QmV QjF Qna Qng Qaw Qpd Qgs.
Import BBPc BBJump BBSwap BBCopy Qee Qj5.
Import Qrn Qrt Qrk Qqg QtX QjV QsG QeW Qmz.
Import QcK QkQ Qcl Qcn Qd6 Qu0 QvX QuX QuO.
Import QvT IRBackCapBuilderShift QhE.
Import Qvc.
Import Qdl QbZ Qas QdM Qco QaF FrameIterationWork QbJ QbD Qah QQ Qbu QhV Qai QJ Qab Qd3 Qvk Qru QfI QfJ Qfb Qpn Qtw QaR QN QG QkK.
Import QkF Qat Qux Qqi QdE QiM QtY QtI Qft Qq7 Qc5 QyF QAO QxZ QPL QlM Quo QEm.
Import byte.
Import QE4 QDe QpI Qdx QlS QAL Qwz Qby QGk QGl QDs QGL Qy3 QlZ QIC QID QIz QIK QD3 QFj QH8 Qxd QCp QoQ Qsv Qzv.
Import QCi QJu MessageFields.
Import Qa7 QFf Qyi QIU QFY QyV QHw QC1 QHr QJj Qw7 Qzi QJC QjJ QS4 QiZ QK4 QaM QgI Qra QfZ QD9 QDQ Qft Qpf QFd QyE QEI.
Import GasLimit.
Import Challenge NatE Observations SubmissionModel.
Import Classical_Prop.
Import QpG Qmj Qhb QoY Qqv Qll QrK QrJ QrB QrO Qk4 QuQ QrQ QfL Qec Qc5 Qv9 QrG Qoo Qlp Qol Qq1 QoF QqG Qoz Qaj Qqt QnZ Qlj Qne QhK QgQ Qn6 QqK QpB Qi4 QpX Qo7 QqC Qn8 QaJ QnK Qoi QoJ Qq6 QiV Qap.
Import SiteTracker Qf9 QdH Qcs QaX.
Import QhD Qcp Qjc QcG Qke QcJ Qh4 Qrs QhO Qqc Qp7 Qp5 Qp6 Qa3 QmW Qkh QfW Qfp Ql5 Qa2 QmB Qbp QaP Qjv QhH QgZ QT Qca Qil QiK QaG QnN QmD Qn2 QbF QaH Qac QmV QjF Qna Qng Qaw Qpd Qgs.
Import BBPc BBJump BBSwap BBCopy Qee Qj5.
Import Qrn Qrt Qrk Qqg QtX QjV QsG QeW Qmz QcK QkQ Qcl Qcn Qd6.
Import Qu0 QvX QuO QvT IRBackCapBuilderShift.
Import QhE Qvc Qq7 Qdl QbZ Qas.
Import QdM Qco QaF FrameIterationWork QbJ QbD Qah QQ Qbu QhV Qai.
Import QJ Qab Qd3 Qvk Qru QfI QfJ Qfb Qpn Qtw QaR QN QG QkK QkF Qat Qux Qqi QdE QiM QtI Qkm QuX QtY.
Import QAM QxZ QRW QlM Qsz Quo QMw QCC.
Import Parameters SourceSemantics.
Import QaF Qap Qah Qfp QQ QbF Qac Qai QJ Qaj QQz QN QG QYd Qdl Qw7 QWL QaR QC0 QQv QCC Qsz.
Import SiteTracker.
Import QSk QdcS QdcR QJe Qd3 Qcs5.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics.
Import HostMemory.
Import SourceSemantics.
Import ffi.
Import Base.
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
Import Classical_Prop FunctionalExtensionality PropExtensionality.
Import list rich_list.
Import FunctionalExtensionality PropExtensionality.
Import List.
Import SourceSemantics Parameters.
Import QpG Qdl QbZ QhH QdM Qmj Qap QbJ QbD Qbu Qhb QhV QoY Qd3 Qqv Qll QrK QrJ QrB QrO Qk4 Qfb QkK QjV.
Import QuQ QrQ.
Import QfL Qec Qc5 QdE QhE QkQ Qv9 QrG Qoo Qlp QfJ Qol.
Import BBCopy.
Import Qab Qq1 QoF QqG Qoz.
Import Qas QaF FrameIterationWork Qa3 QaG QaP QQ QaH Qai QJ Qaj Qqt QnZ Qlj Qne QhK QgQ Qh4 Qn6 QqK QpB Qi4 QcG QaR QN QG Qa2 Qcp.
Import QpX Qo7 QcJ QfI QqC Qn8 Qah QgZ Qbp Qac QT QaJ QnK Qoi QoJ Qq6 QiV QhO.
Import Qap.
Import SiteTracker.
Import Qf9 QdH Qcs QaX QhD Qcp Qjc QcG Qke QcJ Qh4 Qrs QhO Qqc Qp7 Qp5 Qp6.
Import Qa3 QmW Qkh QfW Qfp Ql5 Qa2 QmB Qbp QaP Qjv QhH QgZ.
Import QT Qca Qil QiK QaG QnN QmD Qn2 QbF QaH Qac QmV QjF Qna Qng Qaw Qpd Qgs.
Import BBPc BBJump BBSwap BBCopy Qee Qj5.
Import Qrn Qrt Qrk Qqg QtX QjV QsG QeW Qmz.
Import QcK QkQ Qcl Qcn Qd6 Qu0 QvX QuX QuO.
Import QvT IRBackCapBuilderShift QhE.
Import Qvc.
Import Qdl QbZ Qas QdM Qco QaF FrameIterationWork QbJ QbD Qah QQ Qbu QhV Qai QJ Qab Qd3 Qvk Qru QfI QfJ Qfb Qpn Qtw QaR QN QG QkK.
Import QkF Qat Qux Qqi QdE QiM QtY QtI Qft Qq7 Qc5 QyF QAO QxZ QPL QlM Quo QEm QdcS QdcT Qdh7.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
  Section Heads.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Theorem slab_paid_round op input ctxt s0 k lower(x s h:S)bs pl rows n bo arr tx log buf msg fence first floor:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in YC QG.entry_call start lower ->YB QG.entry_call start lower ->YkL start x bs pl rows n bo arr tx log buf msg fence first floor -> (forall ev rec tail,YaC x ev rec tail ->YiQ bs tx msg fence first x ev) ->reached QG.entry_call start Yz s ->Yj s=Yj x ->late_run lower Yz s ->(op=241 \/op=242) ->reached Yz s(Yh(Yax op))h ->Yj h=Yj s ->sees_slab(Yh(Yax op))h.
Proof.
intros D start U Prior(Geo&Bank&Keys& (Full&Stack&Owned&Order) &Journal0&Store)Target Site Begin Late Op Hit Eq.
pose proof Bank as(ev&rec&tail&root&stack&Exec&Nest&Spill&_&_&Bf&_).
pose proof Journal0 as(Runtime0&_&Before&After& (e&rr&aa&ak&_&_&_&L0) &Core0&Links0&Names0).
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YQ _ _ _ D)).
assert(Eg:globals s=globals x)by exact(f_equal(@globals 64 _)Begin).
assert(Em:memory s=memory x)by exact(f_equal(@memory 64 _)Begin).
pose proof L0 as(Start0&Runtime1& (hq&Rows0) &Child0).
pose proof(proj1 Exec)as(Ev&Cur&_).
assert(e=ev)as ->by(pose proof(proj1 Start0)as E0;unfold YF in E0,Ev;rewrite E0 in Ev;now injection Ev).
assert(rr=rec)as ->by(pose proof(proj1(proj2 Start0))as E0;rewrite E0 in Cur;now injection Cur).
assert(Chain:YaC x ev rec tail)by exact(conj Ev(conj Cur Spill)).
destruct(proj2 Full ev rec tail Chain)as((l&X0) &_).
pose proof(YfR x s root stack ev rec tail l Nest(f_equal(@Yx _)Begin)(f_equal(@memaddrs 64 _)Begin)X0)as X.
assert(Buf:Yad s ev)by(change(Yad(Yj s)ev);rewrite Begin;exact Bf).
pose proof(Yf0 bs pl rows n bo arr tx log buf msg fence first x s _ Begin(Store ev rec tail Chain))as Old.
destruct(YaK _ _ _ Nest)as((Fr&Gap&_) &_).
pose proof(Yfh bs tx msg fence first x s ev Begin(Target ev rec tail Chain))as Ta.
pose proof(Ygt start x bs tx msg fence first Full Stack Owned)as(AllRes&Logs).
pose proof(Yib x s bs tx msg fence first _ Em Eg(f_equal(@memaddrs 64 _)Begin)(f_equal(@be 64 _)Begin)(proj2 AllRes ev rec tail Chain))as Res.
  assert(Runtime:Yak s bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first).
{ exact(YjR s bs pl rows n bo arr tx log buf msg fence first _ Old). }
assert(Core:YkS s)by exact(Ykf x s Begin Core0).
assert(Links:Yav s)by exact(Ycc x s Begin Links0).
pose proof Runtime as(hp&old&fresh&warm&Ptr&_&Lim&Fit&Thp&Fm&Size&First&Bs&Ts&_).
pose proof(Yi2 input ctxt s0 k s bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first D Site(Ygw s _ _ _ _ _ _ _ _ _ _ _ _ Runtime Core))as Layout.
assert(Ca:YaC s ev rec tail).
{ unfold YaC;rewrite Eg;exact(conj Ev(conj Cur(Yhj x s ev rec _ Em Spill))). }
assert(Reads:Yb0 s bs tx).
{ destruct Core as(b1&t1&B1&T1&_&Rd);rewrite Bs in B1;injection B1 as<-;rewrite Ts in T1;injection T1 as<-;exact Rd. }
destruct(Links bs tx Bs Ts)as(Tf&Tl&_).
assert(Indexed:Ybu s bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first)by exact(conj Runtime(conj Reads(conj Tf Tl))).
assert(Jn:FLOOKUP(globals s)(strlit "journal")=Some(ValWord log))by(rewrite Eg;exact(proj1 Names0)).
assert(Ls:Ygl s ev rec bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first aa ak).
{ exact(YgQ x s ev rec _ _ _ _ _ _ _ _ _ _ _ _ _ _ Begin L0). }
  destruct(Yhm input ctxt s0 k s D Site)as(block&kb&_&_&_&Key&_).
destruct(Yje input ctxt s0 k s bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first kb D Site(proj1 Old)Key)as(_&ws&prior&_&Work&_&_&_&Cache&_).
assert(OwnerS:exists own,Y7 s bs tx msg fence first own/\ forall p r,List.In(p,r)(cons(ev,rec)tail) ->forall b len,YcF s p b len ->own b len/\w2n msg+176<=w2n b).
{ destruct Owned as(regions&Owner&All).
exists regions;split;[exact(Ya0 x s bs tx msg fence first Begin regions Owner)|].
intros p r I b len Item.
change(YcF(Yj s)p b len)in Item;rewrite Begin in Item.
exact(conj(All ev rec tail Chain p r I b len Item)(Stack ev rec tail Chain p r I b len Item)). }
destruct(YBw s bs pl rows n bo arr tx log buf msg fence first _ ws prior kb Old OwnerS Res ltac:(lia)Cache)as(Reg0&item&address&inner&Place&Gaps&Loc&High&Rows&Sep).
destruct(evaluate(Yz,s))as[ow u]eqn:Run.
pose proof(Late _ _ Run)as Low.
pose proof(evaluate_clock _ _ _ _ Run)as Less.
assert(Base:base_addr start=n2w sourceBase)by(unfold start;cbn[base_addr set_clock];rewrite(Yaa _ _ _ D);reflexivity).
pose proof(Yvk start s lower M Base U Prior Site ltac:(lia))as Arena.
pose proof Runtime as(_&_&_&_&_&_&_&Fit0&_).
pose proof(YvM input ctxt s0 k s bs tx log D M Site Bs Ts Jn Fit0)as KeyGap.
pose proof Ls as(_&_&Child&Wl).
pose proof(Ybx s ev 168)as C1;pose proof(Ybx s msg 152)as C2.
destruct(Child)as(floor0&Access).
destruct(YyV s floor0 ev aa ak msg Access Wl)as(W1&W2).
refine(paid_slab(item,(0,address))input ctxt s0 k lower s u h op ev rec tail root stack l bs pl rows n bo arr tx log buf msg fence first ws kb(YnF s((ev,rec)::tail))D Site Hit U Prior Run Low Op Eq Work KeyGap Before After(path_mapped _ _ _ _ M Site)Nest X _ Buf Arena Layout Wl W1 W2 Ta Jn(Ykkl s _ _ _ _ _ _ _ _ _ _ _ _ Indexed)_).
2:{ intros g sp sender recipient Rg Tg Ge Gc Gm Ga Gs Gt Gp Gi Gj Gf Gto K1 K2.
exact(Qdh8.generic_paid_ready(item,(0,address))ws kb(YnF s((ev,rec)::tail))input ctxt s0 k lower g ev rec sp bs pl rows n bo arr tx log buf msg fence first sender recipient D U Prior Rg Tg Work Before After Ge Gc Gm Ga(proj1(proj1(YaK _ _ _ Nest)))Gs Gt Gp Gi Gj Gf Gto K1 K2). }
split;[exact Reg0|].
exists item,address,inner.
refine(conj Place(conj Gaps(conj Loc(conj High(conj _(conj Sep(conj eq_refl eq_refl))))))).
unfold YpT;cbn[fst snd];rewrite N.max_0_r;exact Rows.
Qed.
End Heads.
Lemma slab_paid_covered op f k:(op=241 \/op=242) ->bodyof f=Yh(Yax op) ->opcode_slab f k.
Proof.
intros Op B;unfold opcode_slab,opcode_place;rewrite B.
refine(Ya8 _ _ _(Yab _ _ covered_ground_holds YmJ)).
intros input ctxt s0 r((D&_&_&U&P&_) &Targets)E head x s h(Hd&Open&Pre&On&Late&Site&Begin&_&Hit&Eq).
destruct(Targets head x Hd Open Pre On Late)as(bs&pl&rows&n&bo&arr&tx&log&buf&msg&fence&first&floor&O&Ta).
refine(slab_paid_round op input ctxt s0 r 1 x s h bs pl rows n bo arr tx log buf msg fence first floor D U P O Ta Site Begin _ Op Hit Eq).
intros o t Run;pose proof(late_everywhere 3 s0 r E _ s Site o t Run);lia.
Qed.
Theorem slab_call_covered:opcode_slab(strlit "op_call")241.
Proof. apply(slab_paid_covered 241);[now left|vm_compute;reflexivity]. Qed.
Theorem slab_callcode_covered:opcode_slab(strlit "op_callcode")242.
Proof. apply(slab_paid_covered 242);[now right|vm_compute;reflexivity]. Qed.
End Qdh9.
Module QdhA.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics.
Import HostMemory.
Import SourceSemantics.
Import ffi.
Import Base.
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
Import Classical_Prop FunctionalExtensionality PropExtensionality.
Import list rich_list.
Import FunctionalExtensionality PropExtensionality.
Import List.
Import SourceSemantics Parameters.
Import QpG QcP Qno Qdl QbZ Qb1 Qap QbD Qbu QhV Qqv Qll QrK QrJ QrB QrO Qfb.
Import QuQ QrQ.
Import QfL QhE QkQ Qv9 QrG Qoo Qlp Qol.
Import BBCopy.
Import QY Qab Qq1 QoF QqG Qoz.
Import Qas Qb2 QaF FrameIterationWork Qa3 QaP QQ QaH Qai QJ Qaj Qqt QnZ Qlj Qne QhK QgQ Qh4 Qn6 QqK QpB Qi4 QcG QN QG Qa2 Qaz.
Import QpX Qo7 Qn4 QcJ QfI QqC Qn8 QgZ Qbp Qac QT QaJ QnK Qoi QaE QoJ Qq6 QiV QhO.
Import Qap.
Import SiteTracker.
Import Qf9 QdH Qcs QaX QhD Qjc QcG Qke QcJ Qug Qh4 Qrs QhO Qqc Qp7 Qp5 Qp6 Qaz QaE.
Import Qa3 Qiq QmW Qkh QfW Qfp Ql5 QfY Qa2 Qbp QaP Qjv QbR QgZ.
Import QZ QT Qil Qaa QiK QnN QmD Qn2 QaV QbF QaH Qac QmV QjF Qna QY Qng Qb1 Qpd Qgs.
Import BBPc BBJump BBSwap BBCopy Qee Qj5.
Import Qsu Qrn Qrt Qrk Qqg QtX QsG QeW Qmz.
Import QcK QkQ Qu0 QvX QuX.
Import QvT IRBackCapBuilderShift QhE.
Import Qvc QcP.
Import Qdl QbZ Qas Qco QaF FrameIterationWork QbD QQ Qbu QhV Qai QJ Qab Qvk Qru QfI Qfb Qpn QN QG QdU Qar.
Import QkF Qat Qux QiM QtI Qb2 Qg7 QyF QAO QxZ QPL QlM Quo QEm.
Import Parameters.
Import Parameters SourceSemantics.
Import QD9 QFd QEI Qbb QcWF QdNO.
Import Qra Q18 Qbk QcWC Qsv QdU Q0m Quw QgV QcRg QSI Q75 Q7n Q4t QcRZ QcRR QcTw QcTx.
Import QcW0 QWa QcN1 QcRe QcTz QcOs QcW1 QdMi QdMh QdMd QdMe QdMb QdMW QdMg QdMf Q8U QcTy QcOg QcOt Q8j Q7K QyV QdMj QdMk QXZ Qyi Q8V Q91 QcRM QcW2 Q1j QcW5 Qru Q4P Qy3 QcOa Qzi Q0f QcK QdMo QdMr QdN0 QkQ QhE QdMl QdN8 QdNS QdNT QDQ Qkm QjJ Qe0 QtI QlM Q76 Quo QbYy QEF QbcH QL7 QbYx QBV Qfp Qbo QtB Qfx.
Import Qhl QaT Q0Q QR6 QwK Qoa QHf QX7 QlZ Q09 Qfb Qaz.
Import QoQ QCm QWb QSf Qco Qa7 QcP QfZ QYI Qll QZX Qnu QZP Qqq QIF Qb1 Qap Qsl QbR Q0B Q0A QkF QZO QO0 QbYv QbYw Q0V QWM Qlu QbZ Qas Qb2 QZ QT QaF Qaa Qcf QzY QbD QaE QaV Qpf Qql QQ QbF QjM Qbu Qac QUq Qai Qaq QJ Qab Qaj QYe QXG QZw QWj QyE QY QaJ QN QG QIk Qg7 Qar QiM Qat Q0b Q1l QC0 QQ0 Q1i QXf QTK QPE Q1o Q1n Q1m.
Import QLQ Qbl QaM SiteTracker QJg QOk Qsz QYH QXF QSU Qdl QlS QKi.
Import QrM QSr QAO QKE QyF Qli QcA.
Import byte.
Import QE4 QDe QpI Qdx Qbo QlS QAL Qwz Qby QGk QGl QDs QGL Qy3 QlZ QIC QID QIz QIK QD3 QFj QH8 Qxd QCp Qaq QoQ Qsv Qzv.
Import QCi QJu MessageFields.
Import Qa7 QFf Qyi QIU QFY QyV QHw QC1 QHr QJj Qw7 Qzi QjJ QS4 QiZ QK4 QaM Qbl Qcf QgI Qra QfZ QD9 QDQ Qbk Qpf QFd QyE QEI Qbb Qg7.
Import GasLimit.
Import Challenge NatE Observations SubmissionModel.
Import Classical_Prop.
Import QpG Qno Qqv Qll QrK QrJ QrB QrO QuQ QrQ QfL Qv9 QrG Qoo Qlp Qol Qq1 QoF QqG Qoz Qb2 Qqt QnZ Qlj Qne QhK QgQ Qn6 QqK QpB Qi4 QpX Qo7 Qn4 QqC Qn8 QaJ QnK Qoi QoJ Qq6 QiV Qf9 QdH Qcs QaX QhD Qjc QcG Qke QcJ Qug Qh4 Qrs QhO Qqc Qp7 Qp5 Qp6 Qaz QaE Qa3 Qiq QmW Qkh QfW Ql5 QfY Qa2 Qbp QaP Qjv QgZ QZ QT Qil Qaa QiK QnN QmD Qn2 QaV QaH QmV QjF Qna Qng Qpd Qgs.
Import BBPc BBJump BBSwap BBCopy Qee Qj5.
Import Qsu Qrn Qrt Qrk Qqg QtX QsG QeW Qmz QcK QkQ.
Import Qu0 QvX QvT IRBackCapBuilderShift.
Import QhE Qvc QcP QbZ Qas.
Import Qco FrameIterationWork QbD Qbu QhV.
Import Qab Qvk Qru QfI Qfb Qpn QdU Qar QkF Qat Qux QiM QtI QjM Qkm QuX.
Import QAM QxZ QRW QlM Quo QlI QAu QMw Qb1 QaF Qap Qfp QQ QbF Qac Qai QJ Qaj QQz QY QN QG QYd Qdl Qw7 QWL QC0 QQv QCC Qsz.
Import SiteTracker.
Import QSk QbR Qcs5 QEm Qdgv QdcT QdcR QJe QrM QcA QLQ QAO.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import Qoa QCm QbYy QEF QbcH QL7 QbYx QBV QZ QT Qco Qaa Qap Qcf Qbl QbD Qfp Qbo QtB Qql QQ QjM Qfx Qac Qaq QJ Qaj QN Qar.
Import Parameters.
Import SourceSemantics.
Import extra.
Import SourceSemantics Parameters.
Import alignment.
Import Ast.
Import lemmas.
Import Parameters SourceSemantics.
Import HostMemory.
Import QD9 QFd QEI Qbb QcWF QdNO.
Import QL7.
Import Qra Q18 Qbk QcWC Qsv Q0m Quw QgV QcRg QSI Q75 Q7n Q4t QcRZ QcRR QcTw QcTx.
Import QcW0 QWa QcN1 QcRe QcTz QcOs QcW1 QdMi QdMh QdMd QdMe QdMb QdMW QdMg QdMf QBV Q8U QcTy QcOg QcOt Q8j Q7K QyV QdMj QdMk QXZ Qyi QEF Q8V Qfp Qbo Q91 QcRM QcW2 Q1j QcW5 Q4P QpG Qno Qa3 Qbp QaP QaH Qqv QrK QrJ QrB QrO QhK QgQ Qi4.
Import QuQ QrQ QfL.
Import Qv9 Qvc.
Import FrameIterationWork QhV Qvk Qru QfI Qpn QdU.
Import Qy3 QcOa Qzi Q0f QcK QdMo QdMr QdN0 QkQ QhE QdMl QdN8 QdNS QdNT QDQ Qkm QjJ Qe0 QtI.
Import Qhl QaT Q0Q QR6 QwK Qoa QHf QX7 QlZ Q09 Qfb Qaz.
Import QoQ QCm QWb QSf Qco Qa7 QcP QfZ QYI Qll QZX Qnu QZP Qqq QIF Qb1 Qap Qsl QbR Q0B Q0A QkF QZO QO0 QbYv QbYw Q0V QWM Qlu QbZ Qas Qb2 QZ QT QaF Qaa Qcf QzY QbD QaE QaV Qpf Qql QQ QbF QjM Qbu Qac QUq Qai Qaq QJ Qab Qaj QYe QXG QZw QWj QyE QY QaJ QN QG QIk Qg7 Qar QiM Qat Q0b Q1l QC0 QQ0 Q1i QXf QTK QPE Q1o Q1n Q1m.
Import QLQ Qbl QaM SiteTracker QJg QOk Qsz QYH QXF QSU Qdl QlS QKi.
Import QrM QSr QAO QKE QyF Qli QcA.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import Qb2 QT Qqq Qli Q0n QIF Qb1 QaF Qap Qcf QzY QaV Qpf Qql Qsl QQ QbF QjM Qai Qaq QJ Qab Qaj QcRs QcRt QlI QY QaJ QN QG QAu QIk Qg7 Qar.
Import SourceSemantics Parameters.
Import extra.
Import QcP.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import Qlu QbdR QbdT QbZ QSf Qas QbSV Qb2 QZ QT Qqq QcM8 Q0n QIF Qb1 QaF Qaa Qap Qcf QzY QbD QaE QcMS QaV Qpf QKi Qql QQ QbF QjM Qbu QbSU Qac Qai Qaq QJ Qab Qaj QXG QcVy QyE QcRu QcRy Qfb QlI QY QaJ QN QG QCO QAu QIk Qg7 Qar QkF QiM Qat.
Import SourceSemantics Parameters.
Import extra.
Import alignment.
Import Qra QcP.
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
Import alignment.
Import Parameters.
Import Qoa QCm QEF QL7 QZ QT Qb1 QaF Qaa Qap Qcf QbD QaE QaV Qfp Qbo Qql QQ QjM Qbu Qac Qai Qaq QJ Qab Qaj QlZ QcVx Qfb Qsv QlI QN QG QdU Qkh Qar Qa7 QkF QiM Qat.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import QbdR QSf Qas QT Qap QzY QQ Qaq QJ QN QbdT Qac QY QjM Qab Qaj QcLW Qqq QCO QbdS Qai QG QbF.
Import SourceSemantics Parameters.
Import extra.
Import QaJ QJg QcLY QKi Qaa QcLZ QAu QlI QbSV QzY Qli QcLa Qql QaF QIk Qb1 Qar Qb2 Qg7 Qcf QbF.
Import QcM8 Qpf QIF QbSU Qsl ReachKey Q1c.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import SourceSemantics Parameters.
Import extra.
Import alignment.
Import lemmas.
Import Ast.
Import Parameters.
Import SourceSemantics.
Import QfZ QYI Qll QZX Qnu QZP Q0V.
Import Qqq QIF Qsl Q0B Q0A QZO.
Import QzY QUq QYe QXG QZw QWj QIk Q0b Q1l QO0 Qco Qhl Qaj QaT Q0Q QR6 QEF Qra Qoa QCm QL7 Qb1 Qcf Qbo Qsv Qa7 QkF QiM Qat QHf QbZ Qb2 QT QaF QbD Qpf Qql QbF Qbu Qac Qai QbR Qab QlZ Q09 Qfb QY QaJ Qaz Qg7 Qar Qas QcP Qlu QWb QZ Qaa Qap QaE QaV QQ Qaq QJ QoQ QN QG QC0 QQ0 Q1i QTK QPE Q1o Q1n Q1m QyF.
Import QLQ Qbl QaM SiteTracker QJg QOk Qsz QYH QXF QSU Qdl QlS QKi.
Import Q0n QcMS QlI QAu QjM QKE QcRu QX7 QXf QyE QMw QdMw QdNM QWM QSr Qli Qdgw.
Open Scope N_scope.
Open Scope hol_string_scope.
Import ListNotations.
Local Opaque evaluate Yi guestAst.
  Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Lemma early_record_writer_cut {ow} input ctxt s0 k lower(a u e:S)f0 op ev rec bs pl rows n bo arr tx log builder msg fence first site f args:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in YC QG.entry_call start lower ->YB QG.entry_call start lower ->reached QG.entry_call start Yz a ->reached Yz a(Yh f0)e ->evaluate(Yz,a)=(ow,u) ->lower<=clock u -> (op=244 \/op=250) ->Ygd op=f0 ->mapped e ->Yj e=Yj(Ya2 a(n2w op)) ->YH ev ->w2n rec+104<=w2n ev ->YaE a ev rec ->YZ a ->Yak a bs pl rows n bo arr tx log builder msg fence first ->YfM a bs pl rows n bo arr tx log builder msg fence first ->Ybi a ev msg ->YbO a msg 152 ->YbO a msg 160 ->let P:=fun v=>Ygs v ev rec ev bs pl rows n bo arr tx log builder msg fence first in(forall z,reached(Ydu(Yh f0))e(Yo5 op)z ->YsM(Yo5 op)z P) ->Ydz Yh4 f=true ->f<>strlit "extend_memory" ->YJ site f args ->forall x p ls rt r z,reached(Ydu(Yh f0))e site x ->rjbL x ev rec x ->QJ.entry_call x f args p ls rt ->evaluate(p,set_locals ls(dec_clock x))=(r,z) ->Yah r ->rjbL x ev rec z/\forall q,w2n rec<=w2n q ->memory z q=memory x q.
Proof.
intros D start U Saved Site Rd DRun Low Op Lf M En Fe Gap Sx Ba RM Layout Links W1 W2 P Cb W Ne Here x0 p0 ls0 rt0 r0 z0 At0 I0 Enter0 Run0 Fl0.
destruct(classic(f=strlit "warm_address"))as[->|Nw].
{ assert(Seeds:forall x p ls rt,reached(Ydu(Yh f0))e site x ->QJ.entry_call x(strlit "warm_address")args p ls rt ->Y9b rec(set_locals ls(dec_clock x))).
{ intros x p ls rt At Enter.
exact(Yi7C a e f0 op ev rec bs pl rows n bo arr tx log builder msg fence first Op Lf M En Fe Sx Ba RM Links W1 W2 Cb site x args p ls rt At Here Enter). }
split.
- exact(YkkT input ctxt s0 k lower a u e x0 ev rec YgI _ site args D U Saved Site Rd DRun Low Fe Gap Here Seeds x0 p0 ls0 rt0 r0 z0 At0 I0 Enter0 Run0 Fl0).
- exact(YiLk _ e x0 ev rec site args M Fe Gap Here Seeds x0 p0 ls0 rt0 r0 z0 At0(conj(proj1 I0)(proj1(proj2 I0)))Enter0 Run0 Fl0). }
destruct Layout as(Floor&Order&Ix&Handles).
subst f0.
pose proof(YJb f W Ne Nw)as Kind.
refine(Ykl3 input ctxt s0 k lower a u e x0 ev rec YgI _ site f args D U Saved Site Rd DRun Low Fe Gap Here Kind _ x0 p0 ls0 rt0 r0 z0 At0 I0 Enter0 Run0 Fl0).
intros x p ls rt At Enter.
assert(J:Ylj e ev rec ev bs pl rows n bo arr tx log builder msg fence first).
{ exact(YnQ a e _ _ _ _ _ _ _ _ _ _ _ _ _ _ _(f_equal(@Yx _)En)(f_equal memaddrs En)(f_equal be En) (conj(YpW a ev rec bs pl rows n bo arr tx log builder msg fence first Fe Sx Ba(proj1 Ix)Links W1 W2) (conj Ix Handles))). }
refine(Yi79 input ctxt s0 k lower op e x ev rec bs pl rows n bo arr tx log builder msg fence first site f args p ls rt D U Saved Op M Fe Floor Order J Cb(reached_trans _ _ _ _ _ _ Site Rd)At _ Kind Here Enter).
destruct(Yg4 YgI _ _ _ _ _ _ _ _ Rd At Here)as(q&R&_).
destruct(evaluate(q,x))as[r z]eqn:E.
pose proof(Ya7 _ _ _ _ _ _ _ _ R DRun E)as T.
pose proof(evaluate_clock _ _ _ _ E)as C;lia.
Qed.
Section TrackCache.
Context(cacheTag:YfQ).
  Lemma quiet_writer {ow} input ctxt s0 k lower(s u h:S)op ev rec bs pl rows n bo arr tx log buf msg fence first ws kb X:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in let f0:=Ygd op in reached QG.entry_call start Yz s ->reached Yz s(Yh f0)h ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->evaluate(Yz,s)=(ow,u) ->lower<=clock u ->(op=244 \/op=250) ->Yj h=Yj s ->Ya1 start ws ->w2n(YE bs)+64<=w2n log ->w2n bs+80<=w2n log ->w2n log+YP<=w2n tx ->mapped s ->YH ev ->w2n rec+104<=w2n ev ->YaE s ev rec ->let Layout:=fun x=>YcU cacheTag x bs pl rows n bo arr tx log buf msg fence first ws kb X in Layout s ->Yad s ev ->YZ s ->let builder:=BuilderKeyBuffer buf in Yak s bs pl rows n bo arr tx log builder msg fence first ->YfM s bs pl rows n bo arr tx log builder msg fence first ->Ybi s ev msg ->YbO s msg 152 ->YbO s msg 160 ->forall site f args,Ydz Yh4 f=true ->YJ site f args ->YiVk cacheTag h ev rec bs pl rows n bo arr tx log buf msg fence first ws kb X(Ydu(Yh f0))site f args.
Proof.
intros D start f0 Site Hit U P Body Low Op Eq Work KeyGap Before After Ms Fr Gap Ex Layout Seed Buf Arena builder RM Lay Links W1 W2 site f args Name Here x p ls rt rv z At Ix Enter Eval Good.
pose proof(path_mapped _ _ _ _ Ms Hit)as Mh.
pose proof(reached_trans _ _ _ _ _ _ Site Hit)as Root.
assert(Lf:Ygd op=f0)by reflexivity.
pose proof(YlIZ input ctxt s0 k lower s u h _ op ev rec bs pl rows n bo arr tx log builder msg fence first D U P Site Hit Body Low Op Lf Mh Eq Fr Gap Ex Arena Lay Links W1 W2)as Cbk.
destruct(YC4 s u h x z YgI _ site _ args p ls rt rv lower Hit Body Low At Here Enter Eval)as(Lz&Reach).
destruct(classic(f=strlit "extend_memory"))as[->|Ne].
{ destruct(Yg4 YgI _ _ _ _ _ _ _ _(reached_root(Yh f0)h)At Here)as(site' &Path&Call).
pose proof(reached_trans _ _ _ _ _ _ Hit Path)as LocalSite.
exact(YiVp cacheTag start x z h ev rec bs pl rows n bo arr tx log buf msg fence first ws kb X site' args p ls rt rv(evaluate_decls_functions _ guestAst s0 D) (reached_trans _ _ _ _ _ _ Site LocalSite)Call(path_mapped _ _ _ _ Ms LocalSite)Fr Gap Enter Eval Good Before After Ix). }
assert(Ty:f=strlit "warm_address" \/(f=strlit "ext_code_of" \/f=strlit "calculate_delegation_cost")).
{ destruct(classic(f=strlit "warm_address"))as[->|Nw];[now left|right;exact(YJb f Name Ne Nw)]. }
destruct Ty as[->|Ty].
- destruct(YiVs s h _ op ev rec bs pl rows n bo arr tx log builder msg fence first Op Lf Mh Eq Fr Ex Arena RM Links W1 W2 Cbk site x args p ls rt At Here Enter)as((_&_&_&_&R) &Key).
exact(YiVn cacheTag h x z ev rec bs pl rows n bo arr tx log buf msg fence first ws kb X args p ls rt rv(path_mapped _ _ _ _ Mh At)Fr Gap Before After R Enter Eval Good Key Ix).
- assert(Kind:f=strlit "ext_code_of" \/f=strlit "calculate_delegation_cost")by(clear -Ty;tauto).
assert(W:Ydz Yh4 f=true/\f<>strlit "extend_memory").
{ destruct Kind as[->| ->];split;try discriminate 1;vm_compute;reflexivity. }
destruct Ix as((((R&St&Bank&Cell) &Old&High) &BG) &Record).
assert(Bx:rjbL x ev rec x)by exact(conj(conj St(fun _ _=>eq_refl))BG).
destruct(early_record_writer_cut input ctxt s0 k lower s u h _ op ev rec bs pl rows n bo arr tx log builder msg fence first site f args D U P Site Hit Body Low Op Lf Mh Eq Fr Gap Ex Arena RM Lay Links W1 W2 Cbk(proj1 W)(proj2 W)Here x p ls rt rv z At Bx Enter Eval Good)as(((Sz&_) &Bz) &Keep).
enough(Result:Ycb x z bs tx msg fence first/\Layout z/\account_snapshot x z bs tx).
{ destruct Result as(Res&Next&Snap);split;[|exact Snap].
pose proof Fr as(_&Roof&_);change scratchEnd with 2965299200 in Roof.
assert(Off:forall i,i<=232 ->w2n(ev+n2w i)%w=w2n ev+i)by(intros;apply Yq;change(dimword 64)with 18446744073709551616;lia).
split.
2:{ intros i I;unfold Yl;rewrite Keep;[exact(Record i I)|rewrite Yq by(pose proof(w2n_lt ev);lia);lia]. }
split;[|exact Bz].
split.
2:{ split;[exact Next|intros q End;rewrite Keep by lia;exact(High q End)]. }
split.
- refine(Yrd h x z _ _ _ _ _ R _);intros own Own;exists own;split;[exact(Res own Own)|auto].
- split;[exact Sz|split].
+intros b c A B;unfold Yl in A,B;rewrite Keep in A,B by(rewrite Off by lia;lia);exact(Bank b c A B).
+rewrite Keep by(rewrite Off by lia;lia);exact Cell. }
refine(YiVv cacheTag input ctxt s0 k lower s ev rec bs pl rows n bo arr tx log buf msg fence first ws kb X D Site U P Work KeyGap Before After Ms Fr Gap f args x p ls rt rv z Kind Reach Bx Old Enter Eval Good Lz _).
destruct Lay as(Floor&Order&Ind&Handles).
assert(J:Ylj h ev rec ev bs pl rows n bo arr tx log builder msg fence first).
{ exact(YnQ s h _ _ _ _ _ _ _ _ _ _ _ _ _ _ _(f_equal(@Yx _)Eq)(f_equal memaddrs Eq)(f_equal be Eq) (conj(YpW s ev rec bs pl rows n bo arr tx log builder msg fence first Fr Ex Arena(proj1 Ind)Links W1 W2) (conj Ind Handles))). }
change(reached(Ydu(Yh f0))h site x)in At.
rewrite<-Lf in At,Root,Cbk.
refine(YQD input ctxt s0 k lower op h x ev rec bs pl rows n bo arr tx log builder msg fence first site f args p ls rt D U P Op Mh Fr Floor Order J Cbk Root At _ Kind Here Enter).
pose proof(evaluate_clock _ _ _ _ Eval)as C;change(clock(set_locals ls(dec_clock x)))with(clock x-1)in C;lia.
Qed.
  Theorem quiet_cut_layout(h:S)(ev rec bs pl rows n bo arr tx log buf msg fence first ws kb:word 64)(X:word 64->N->Prop)op stmt pre r:let Layout:=fun x=>YcU cacheTag x bs pl rows n bo arr tx log buf msg fence first ws kb X in Yjk Yns(effect_function YsO 5)stmt=true ->(exists mark,stmt=before_mark mark(Ydu(Yh(Ygd op)))) ->mapped h ->YH ev ->w2n rec+104<=w2n ev ->YaE h ev rec ->w2n bs+80<=w2n log ->w2n log+YP<=w2n tx ->Yad h ev ->YZ h ->Layout h -> (forall site f args,Ydz Yh4 f=true ->YJ site f args ->YiVk cacheTag h ev rec bs pl rows n bo arr tx log buf msg fence first ws kb X(Ydu(Yh(Ygd op)))site f args) ->evaluate(stmt,h)=(r,pre) ->YaX r ->Layout pre.
Proof.
intros Layout Check Cut M Fr Gap St Before After Buf Arena Seed Wr Run Flow.
destruct(YiVj h ev rec 88 Fr Gap St eq_refl)as(K&Hand&Unt&Lev&Cell).
set(a:=(ev+n2w 88)%w)in*.
assert(Cls:Ye0 ev rec a).
{ refine(conj K(conj Unt(conj Lev _)));unfold a;split;intro Eq;apply Qa7.YdI in Eq;change(dimword 64)with 18446744073709551616 in*;lia. }
set(Tracked:=fun x=>Layout x/\Yp3 h x ev).
assert(Move:forall x y,Ypn x y ev ->Tracked x ->Tracked y).
{ intros x y(Heap&_&Above) (L&High);split.
- exact(YtI cacheTag x y bs pl rows n bo arr tx log buf msg fence first ws kb X Before After Heap L).
- intros q B;exact(eq_trans(Above q B)(High q B)). }
refine((fun Inv=>proj1(proj2(proj1(proj1 Inv)))) (YgYN h bs tx msg fence first ev rec a Fr Gap Cls Hand Tracked Move h pre stmt YsO(fun _=>false)Yns r Check _ M _ _ _ Run Flow)).
- intros f B;now left.
- intros site f args[Name|Bad]Here x p ls rt rv z Visit0 Q Enter Body Good;[|discriminate Bad].
destruct Cut as(mark& ->).
destruct(Yg4 mark _ _ _ _ _ _ _ _(reached_root(Ydu(Yh(Ygd op)))h)Visit0 Here)as(site0&Visit&Here0).
exact(proj1(Wr site0 f args Name Here0 x p ls rt rv z Visit Q Enter Body Good)).
- intros q Sp No;rewrite Sp in No;discriminate No.
- split;[|intros i I;reflexivity].
split;[|exact(conj Buf Arena)].
split;[split;[intros own Own;exists own;auto|exact Cell]|].
split;[exact Seed|intros q B;reflexivity].
Qed.
Definition light_good op f:bool:=match first_mark_before_call(site_mark f)f(Yh(Ygd op))with|Some q=>cut_head f q&&Yjk Yns(effect_function YsO 5)(before_mark(site_mark f)(Ydu(Yh(Ygd op)))) |None=>false end.
Lemma lights_good:forallb(fun op=>forallb(light_good op)YFb)[244;250]=true.
Proof. vm_compute;reflexivity. Qed.
Lemma lights_same:forall op,op=244 \/op=250 ->forall f,List.In f YFb ->before_mark(site_mark f)(Yh(Ygd op))=before_mark(site_mark f)(Ydu(Yh(Ygd op))).
Proof. intros op Op f I;destruct Op as[->| ->];destruct I as[<-|[<-|[]]];vm_compute;reflexivity. Qed.
Theorem light_layout {ow} input ctxt s0 k lower(s u h:S)op ev rec bs pl rows n bo arr tx log buf msg fence first ws kb X c x f args:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in let f0:=Ygd op in reached QG.entry_call start Yz s ->reached Yz s(Yh f0)h ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->evaluate(Yz,s)=(ow,u) ->lower<=clock u ->(op=244 \/op=250) ->Yj h=Yj s ->Ya1 start ws ->w2n(YE bs)+64<=w2n log ->w2n bs+80<=w2n log ->w2n log+YP<=w2n tx ->mapped s ->YH ev ->w2n rec+104<=w2n ev ->YaE s ev rec ->let Layout:=fun x=>YcU cacheTag x bs pl rows n bo arr tx log buf msg fence first ws kb X in Layout s ->Yad s ev ->YZ s ->let builder:=BuilderKeyBuffer buf in Yak s bs pl rows n bo arr tx log builder msg fence first ->YfM s bs pl rows n bo arr tx log builder msg fence first ->Ybi s ev msg ->YbO s msg 152 ->YbO s msg 160 ->List.In f YFb ->lreach(Yh(Ygd op))h c x ->YJ c f args ->Layout x.
Proof.
intros D start f0 Site Hit U P Body Low Op Eq Work KeyGap Before After Ms Fr Gap Ex Layout Seed Buf Arena builder RM Lay Links W1 W2 If L Here.
pose proof(path_mapped _ _ _ _ Ms Hit)as Mh.
pose proof(f_equal(@Yx HostMemory.HostMemory)Eq:Yx h=Yx s)as MG.
assert(Good:light_good op f=true).
{ pose proof(proj1(forallb_forall _ _)lights_good op ltac:(destruct Op as[->| ->];cbn;auto))as Q;exact(proj1(forallb_forall _ _)Q f If). }
unfold light_good in Good.
destruct(first_mark_before_call(site_mark f)f(Yh(Ygd op)))as[q|]eqn:Fm;[|discriminate Good].
apply andb_true_iff in Good as[Hd Check].
destruct(YsW(site_mark f)f _ q h x c args Fm L Here)as(mid&Path&Rest).
pose proof(head_state f q mid c x args Hd Rest Here)as ->.
destruct(YfS _ _ _ _ _ Path)as(pre&Run&Data).
rewrite(lights_same op Op f If)in Run.
assert(Ah:YZ h)by(unfold YZ,YaH;rewrite(f_equal snd MG:globals h=globals s);exact Arena).
pose proof(quiet_writer input ctxt s0 k lower s u h op ev rec bs pl rows n bo arr tx log buf msg fence first ws kb X D Site Hit U P Body Low Op Eq Work KeyGap Before After Ms Fr Gap Ex Seed Buf Arena RM Lay Links W1 W2)as Wr.
pose proof(quiet_cut_layout h ev rec bs pl rows n bo arr tx log buf msg fence first ws kb X op _ pre None Check(ex_intro _ _ eq_refl)Mh Fr Gap(YeG s h ev rec MG Ex)Before After(Yem s h ev MG Buf)Ah(pinned_frame cacheTag s h bs pl rows n bo arr tx log buf msg fence first ws kb X Before After Eq Seed)Wr Run Logic.I)as Q.
destruct(evaluate_invariants _ _ _ _ Run)as(D0&_&B&_).
pose proof(Y8 _ _ _ _ L)as Rc.
refine(YtI cacheTag pre mid bs pl rows n bo arr tx log buf msg fence first ws kb X Before After _ Q).
refine(conj(f_equal snd(eq_sym Data))(conj _(conj _ _))).
- rewrite D0;exact(YbH _ _ _ _ Rc).
- rewrite B;exact(reached_byte_order _ _ _ _ Rc).
- intros;now rewrite(f_equal fst(eq_sym Data):memory mid=memory pre).
Qed.
End TrackCache.
End QdhA.
Module QdhB.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics.
Import HostMemory.
Import SourceSemantics.
Import ffi.
Import Base.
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
Import Classical_Prop FunctionalExtensionality PropExtensionality.
Import list rich_list.
Import FunctionalExtensionality PropExtensionality.
Import List.
Import SourceSemantics Parameters.
Import QpG Qdl QbZ QhH Qb1 QdM Qmj Qap QbJ QbD Qbu Qhb QhV QoY Qd3 Qqv Qll QrK QrJ QrB QrO Qk4 Qfb QkK.
Import QuQ QrQ.
Import QfL Qec Qc5 QdE QhE Qf1 QkQ Qv9 QrG Qoo Qlp QfJ Qol.
Import BBCopy.
Import QY Qab Qq1 QoF QqG Qoz.
Import Qas QaF FrameIterationWork Qa3 QaG QaP QQ QaH Qai QJ Qaj Qqt QnZ Qlj Qne QhK QgQ Qh4 Qn6 QqK QpB Qi4 QcG QaR QN QG Qa2 Qcp.
Import QpX Qo7 QcJ QfI QqC Qn8 Qah QgZ Qbp Qac QT QaJ QnK Qoi QoJ Qq6 QiV QhO.
Import Qap.
Import SiteTracker.
Import Qf9 QdH Qcs QaX QhD Qcp Qjc QcG Qke QcJ Qh4 Qrs QhO Qqc Qp7 Qp5 Qp6.
Import Qa3 QmW Qkh QfW Qfp Ql5 Qa2 QmB Qbp QaP Qjv QhH QgZ.
Import QT Qag Qca Qcu Qil QiK QaG QnN QmD Qn2 QbP QbF QaH Qac QmV QjF Qna QY Qng Qaw Qb1 Qpd Qgs.
Import BBPc BBJump BBSwap BBCopy Qee Qj5.
Import Qrn Qrt Qrk Qqg QtX QsG QeW Qmz.
Import QcK QkQ Qcl Qcn Qd6 Qu0 QvX QuX QuO.
Import QvT IRBackCapBuilderShift Qf1 QhE.
Import Qvc.
Import Qdl QbZ Qas QdM Qco QaF FrameIterationWork QbJ QbD Qah QQ Qbu QhV Qai QJ Qab Qd3 Qvk Qru QfI QfJ Qfb Qpn Qtw QaR QN QG QkK.
Import QkF Qat Qux Qqi QdE QiM QtY QtI Qft Qq7 Qc5 QyF QAO QxZ QPL QlM Quo QEm.
Import byte.
Import QE4 QDe QpI Qdx QlS QAL Qwz Qby QGk QGl QDs QGL Qy3 QlZ QIC QID QIz QIK QD3 QFj QH8 Qxd QCp Qaq QoQ Qsv Qzv.
Import QCi QJu MessageFields.
Import Qa7 QFf Qyi QIU QFY QyV QHw QC1 QHr QJj Qw7 Qzi QJC QjJ Qq8 QS4 QiZ QK4 QaM QgI Qra QfZ QD9 QDQ Qft Qpf QFd QyE QEI Qlk.
Import GasLimit.
Import Challenge NatE Observations SubmissionModel.
Import Classical_Prop.
Import QpG Qmj Qhb QoY Qqv Qll QrK QrJ QrB QrO Qk4 QuQ QrQ QfL Qec Qc5 Qv9 QrG Qoo Qlp Qol Qq1 QoF QqG Qoz Qaj Qqt QnZ Qlj Qne QhK QgQ Qn6 QqK QpB Qi4 QpX Qo7 QqC Qn8 QaJ QnK Qoi QoJ Qq6 QiV Qap.
Import SiteTracker Qf9 QdH Qcs QaX.
Import QhD Qcp Qjc QcG Qke QcJ Qh4 Qrs QhO Qqc Qp7 Qp5 Qp6 Qa3 QmW Qkh QfW Qfp Ql5 Qa2 QmB Qbp QaP Qjv QhH QgZ QT Qag Qca Qil QiK QaG QnN QmD Qn2 QbP QbF QaH Qac QmV QjF Qna QY Qng Qaw Qpd Qgs.
Import BBPc BBJump BBSwap BBCopy Qee Qj5.
Import Qrn Qrt Qrk Qqg QtX QsG QeW Qmz QcK QkQ Qcl Qcn Qd6.
Import Qu0 QvX QuO QvT IRBackCapBuilderShift.
Import Qf1 QhE Qvc Qq7 Qdl QbZ Qas.
Import QdM Qco QaF FrameIterationWork QbJ QbD Qah QQ Qbu QhV Qai.
Import QJ Qab Qd3 Qvk Qru QfI QfJ Qfb Qpn Qtw QaR QN QG QkK QkF Qat Qux Qqi QdE QiM QtI QNA QEt Qcu Qkc Qb1 Qkm QuX QtY.
Import QAM QxZ QRW QlM Qsz Quo QlI QAu QMw QCC.
Import Parameters SourceSemantics.
Import Qb1 QaF Qap Qah Qfp QQ QbF Qac Qai QJ Qaj QQz QY QN Qkc QG QYd Qdl Qw7 QWL QaR QC0 QQv QCC Qsz.
Import SiteTracker.
Import QSk QdcS QdcR QJe Qag Qd3 Qcs5.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics.
Import HostMemory.
Import SourceSemantics.
Import ffi.
Import Base.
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
Import Classical_Prop FunctionalExtensionality PropExtensionality.
Import list rich_list.
Import FunctionalExtensionality PropExtensionality.
Import List.
Import SourceSemantics Parameters.
Import QpG Qdl QbZ QhH Qb1 QdM Qmj Qap QbJ QbD Qbu Qhb QhV QoY Qd3 Qqv Qll QrK QrJ QrB QrO Qk4 Qfb QkK.
Import QuQ QrQ.
Import QfL Qec Qc5 QdE QhE Qf1 QkQ Qv9 QrG Qoo Qlp QfJ Qol.
Import BBCopy.
Import QY Qab Qq1 QoF QqG Qoz.
Import Qas QaF FrameIterationWork Qa3 QaG QaP QQ QaH Qai QJ Qaj Qqt QnZ Qlj Qne QhK QgQ Qh4 Qn6 QqK QpB Qi4 QcG QaR QN QG Qa2 Qcp.
Import QpX Qo7 QcJ QfI QqC Qn8 Qah QgZ Qbp Qac QT QaJ QnK Qoi QoJ Qq6 QiV QhO.
Import Qap.
Import SiteTracker.
Import Qf9 QdH Qcs QaX QhD Qcp Qjc QcG Qke QcJ Qh4 Qrs QhO Qqc Qp7 Qp5 Qp6.
Import Qa3 QmW Qkh QfW Qfp Ql5 Qa2 QmB Qbp QaP Qjv QhH QgZ.
Import QT Qag Qca Qcu Qil QiK QaG QnN QmD Qn2 QbP QbF QaH Qac QmV QjF Qna QY Qng Qaw Qb1 Qpd Qgs.
Import BBPc BBJump BBSwap BBCopy Qee Qj5.
Import Qrn Qrt Qrk Qqg QtX QsG QeW Qmz.
Import QcK QkQ Qcl Qcn Qd6 Qu0 QvX QuX QuO.
Import QvT IRBackCapBuilderShift Qf1 QhE.
Import Qvc.
Import Qdl QbZ Qas QdM Qco QaF FrameIterationWork QbJ QbD Qah QQ Qbu QhV Qai QJ Qab Qd3 Qvk Qru QfI QfJ Qfb Qpn Qtw QaR QN QG QkK.
Import QkF Qat Qux Qqi QdE QiM QtY QtI Qft Qq7 Qc5 QyF QAO QxZ QPL QlM Quo QEm.
Import Parameters.
Import Parameters SourceSemantics.
Import QD9 QFd QEI QcWF QdNO.
Import Qra Q18 QcWC Qsv Qlk Q0m QEt Qaw QgV QcRg QSI Q75 Q7n Q4t QcRZ QcRR QcTw QcTx Qkc.
Import QcW0 QWa QcN1 QcRe QcTz QcOs QcW1 QdMi QdMh QdMd QdMe QdMb QdMW QdMg QdMf Q8U QcTy QcOg QcOt Q8j Q7K QyV QdMj QdMk QXZ Qyi Q8V Q91 QcRM QcW2 Q1j QcW5 Qru Q4P Qy3 Qqi QcOa Qzi Q0f QcK QdMo QdMr QdN0 QkQ Qf1 QhE QdMl QdN8 QdNS QdNT QDQ Qkm QjJ Qe0 QtI QlM Q76 Quo QbYy QEF QbcH QL7 QbYx Qfp.
Import Qhl QaT Q0Q QR6 QwK QHf Qec QX7 QlZ Q09 Qfb.
Import Qag QoQ QWb QSf Qco Qa7 QfZ QaG Qah QYI Qll QZX QZP QIF Qb1 Qap Q0B Q0A QkF QZO QO0 QbYw Q0V QbZ Qas QT QdM QaF QbJ Qft QbD Qpf QQ QbF Qbu Qac QUq Qai Qaq QJ Qab Qaj QYe QXG QZw QWj QyE QY QaJ QN QG QiM Qat Q0b Q1l QC0 QQ0 Qc5 Q1i QXf QTK QPE Q1o Q1n Q1m.
Import QLQ QaM SiteTracker QJg QOk Qsz QYH QXF QSU Qdl QlS QKi.
Import QSr QAO QKE QyF.
Import byte.
Import QE4 QDe QpI Qdx QlS QAL Qwz Qby QGk QGl QDs QGL Qy3 QlZ QIC QID QIz QIK QD3 QFj QH8 Qxd QCp Qaq QoQ Qsv Qzv.
Import QCi QJu MessageFields.
Import Qa7 QFf Qyi QIU QFY QyV QHw QC1 QHr QJj Qw7 Qzi QJC QjJ Qq8 QS4 QiZ QK4 QaM QgI Qra QfZ QD9 QDQ Qft Qpf QFd QyE QEI Qlk.
Import GasLimit.
Import Challenge NatE Observations SubmissionModel.
Import Classical_Prop.
Import QpG Qmj Qhb QoY Qqv Qll QrK QrJ QrB QrO Qk4 QuQ QrQ QfL Qec Qc5 Qv9 QrG Qoo Qlp Qol Qq1 QoF QqG Qoz Qqt QnZ Qlj Qne QhK QgQ Qn6 QqK QpB Qi4 QpX Qo7 QqC Qn8 QaJ QnK Qoi QoJ Qq6 QiV Qf9 QdH Qcs QaX QhD Qcp Qjc QcG Qke QcJ Qh4 Qrs QhO Qqc Qp7 Qp5 Qp6 Qa3 QmW Qkh QfW Ql5 Qa2 QmB Qbp QaP Qjv QhH QgZ QT Qca Qil QiK QaG QnN QmD Qn2 QbP QaH QmV QjF Qna Qng Qaw Qpd Qgs.
Import BBPc BBJump BBSwap BBCopy Qee Qj5.
Import Qrn Qrt Qrk Qqg QtX QsG QeW Qmz QcK QkQ Qcl Qcn Qd6.
Import Qu0 QvX QuO QvT IRBackCapBuilderShift.
Import Qf1 QhE Qvc Qq7 QbZ Qas.
Import QdM Qco FrameIterationWork QbJ QbD Qbu QhV.
Import Qab Qvk Qru QfI QfJ Qfb Qpn Qtw QkK QkF Qat Qux Qqi QdE QiM QtI QNA QEt Qcu Qkm QuX QtY.
Import QAM QxZ QRW QlM Quo QlI QAu QMw Qb1 QaF Qap Qah Qfp QQ QbF Qac Qai QJ Qaj QQz QY QN Qkc QG QYd Qdl Qw7 QWL QaR QC0 QQv QCC Qsz.
Import SiteTracker.
Import QSk Qag Qd3 Qcs5 QEm Qdgv QdcS QdcT QdcR QJe QLQ QAO.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics.
Import HostMemory.
Import SourceSemantics.
Import ffi.
Import Base.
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
Import Classical_Prop FunctionalExtensionality PropExtensionality.
Import list rich_list.
Import FunctionalExtensionality PropExtensionality.
Import List.
Import SourceSemantics Parameters.
Import QpG Qdl QbZ QhH Qb1 QdM Qmj Qap QbJ QbD Qbu Qhb QhV QoY Qd3 Qqv Qll QrK QrJ QrB QrO Qk4 Qfb QkK.
Import QuQ QrQ.
Import QfL Qec Qc5 QdE QhE Qf1 QkQ Qv9 QrG Qoo Qlp QfJ Qol.
Import BBCopy.
Import QY Qab Qq1 QoF QqG Qoz.
Import Qas QaF FrameIterationWork Qa3 QaG QaP QQ QaH Qai QJ Qaj Qqt QnZ Qlj Qne QhK QgQ Qh4 Qn6 QqK QpB Qi4 QcG QaR QN QG Qa2 Qcp.
Import QpX Qo7 QcJ QfI QqC Qn8 Qah QgZ Qbp Qac QT QaJ QnK Qoi QoJ Qq6 QiV QhO.
Import Qap.
Import SiteTracker.
Import Qf9 QdH Qcs QaX QhD Qcp Qjc QcG Qke QcJ Qh4 Qrs QhO Qqc Qp7 Qp5 Qp6.
Import Qa3 QmW Qkh QfW Qfp Ql5 Qa2 QmB Qbp QaP Qjv QhH QgZ.
Import QT Qag Qca Qcu Qil QiK QaG QnN QmD Qn2 QbP QbF QaH Qac QmV QjF Qna QY Qng Qaw Qb1 Qpd Qgs.
Import BBPc BBJump BBSwap BBCopy Qee Qj5.
Import Qrn Qrt Qrk Qqg QtX QsG QeW Qmz.
Import QcK QkQ Qcl Qcn Qd6 Qu0 QvX QuX QuO.
Import QvT IRBackCapBuilderShift Qf1 QhE.
Import Qvc.
Import Qdl QbZ Qas QdM Qco QaF FrameIterationWork QbJ QbD Qah QQ Qbu QhV Qai QJ Qab Qd3 Qvk Qru QfI QfJ Qfb Qpn Qtw QaR QN QG QkK.
Import QkF Qat Qux Qqi QdE QiM QtY QtI Qft Qq7 Qc5 QyF QAO QxZ QPL QlM Quo QEm.
Import byte.
Import QE4 QDe QpI Qdx QlS QAL Qwz Qby QGk QGl QDs QGL Qy3 QlZ QIC QID QIz QIK QD3 QFj QH8 Qxd QCp Qaq QoQ Qsv Qzv.
Import QCi QJu MessageFields.
Import Qa7 QFf Qyi QIU QFY QyV QHw QC1 QHr QJj Qw7 Qzi QJC QjJ Qq8 QS4 QiZ QK4 QaM QgI Qra QfZ QD9 QDQ Qft Qpf QFd QyE QEI Qlk.
Import string.
Import mlstring.
Import panLang.
Import ffi.
Import Base.
Import extra.
Import GasLimit.
Import Submission.
Import Relations.
Import panSem.
Import lemmas.
Import asm.
Import finite_map alist.
Import panProps.
Import words alignment.
Import option.
Import ZArith.
Import Classical.
Import SourceAllocation.
Import Ast HostMemory.
Import Challenge NatE Observations SubmissionModel.
Import pan_commonProps.
Import Classical_Prop.
Import list rich_list.
Import FunctionalExtensionality PropExtensionality.
Import List.
Import SourceSemantics Parameters.
Import QpG Qmj Qhb QoY Qqv Qll QrK QrJ QrB QrO Qk4 QuQ QrQ QfL Qec Qc5 Qv9 QrG Qoo Qlp Qol Qq1 QoF QqG Qoz Qaj Qqt QnZ Qlj Qne QhK QgQ Qn6 QqK QpB Qi4 QpX Qo7 QqC Qn8 QaJ QnK Qoi QoJ Qq6 QiV Qap.
Import SiteTracker Qf9 QdH Qcs QaX.
Import QhD Qcp Qjc QcG Qke QcJ Qh4 Qrs QhO Qqc Qp7 Qp5 Qp6 Qa3 QmW Qkh QfW Qfp Ql5 Qa2 QmB Qbp QaP Qjv QhH QgZ QT Qag Qca Qil QiK QaG QnN QmD Qn2 QbP QbF QaH Qac QmV QjF Qna QY Qng Qaw Qpd Qgs.
Import BBPc BBJump BBSwap BBCopy Qee Qj5.
Import Qrn Qrt Qrk Qqg QtX QsG QeW Qmz QcK QkQ Qcl Qcn Qd6.
Import Qu0 QvX QuO QvT IRBackCapBuilderShift.
Import Qf1 QhE Qvc Qq7 Qdl QbZ Qas.
Import QdM Qco QaF FrameIterationWork QbJ QbD Qah QQ Qbu QhV Qai.
Import QJ Qab Qd3 Qvk Qru QfI QfJ Qfb Qpn Qtw QaR QN QG QkK QkF Qat Qux Qqi QdE QiM QtI QNA QEt Qcu Qkc Qb1 Qkm QuX QtY.
Import QAM QxZ QRW QlM Qsz Quo QlI QAu QMw QCC QQv QKE QdcS QdcT Qdgw QdhA.
Open Scope N_scope.
Import ListNotations.
Local Opaque evaluate Yi guestAst.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Local Abbreviation quiet_body b:=(Yh(Yax(quiet_op b))).
Theorem slab_light_round op input ctxt s0 k lower(x s h:S)bs pl rows n bo arr tx log buf msg fence first floor:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in YC QG.entry_call start lower ->YB QG.entry_call start lower ->YkL start x bs pl rows n bo arr tx log buf msg fence first floor ->reached QG.entry_call start Yz s ->Yj s=Yj x ->late_run lower Yz s ->(op=244 \/op=250) ->reached Yz s(Yh(Ygd op))h ->Yj h=Yj s ->forall f c y args b ls rt,List.In f YFb ->lreach(Yh(Ygd op))h c y ->YJ c f args ->QJ.entry_call y f args b ls rt ->sees_slab b(set_locals ls(dec_clock y)).
Proof.
intros D start U Prior(Geo&Bank&Keys& (Full&Stack&Owned&Order) &Journal0&Store)Site Begin Late Op Hit Eq f c y args bb ls rt In L Here En.
pose proof Bank as(ev&rec&tail&root&stack&Exec&Nest&Spill&_&_&Bf&_).
pose proof Journal0 as(Runtime0&_&Before&After& (e&rr&aa&ak&_&_&_&L0) &Core0&Links0&Names0).
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YQ _ _ _ D)).
assert(Eg:globals s=globals x)by exact(f_equal(@globals 64 _)Begin).
assert(Em:memory s=memory x)by exact(f_equal(@memory 64 _)Begin).
pose proof L0 as(Start0&Runtime1& (hq&Rows0) &Child0).
pose proof(proj1 Exec)as(Ev&Cur&_).
assert(e=ev)as ->by(pose proof(proj1 Start0)as E0;unfold YF in E0,Ev;rewrite E0 in Ev;now injection Ev).
assert(rr=rec)as ->by(pose proof(proj1(proj2 Start0))as E0;rewrite E0 in Cur;now injection Cur).
assert(Chain:YaC x ev rec tail)by exact(conj Ev(conj Cur Spill)).
destruct(proj2 Full ev rec tail Chain)as((l&X0) &_).
pose proof(YfR x s root stack ev rec tail l Nest(f_equal(@Yx _)Begin)(f_equal(@memaddrs 64 _)Begin)X0)as X.
assert(Buf:Yad s ev)by(change(Yad(Yj s)ev);rewrite Begin;exact Bf).
pose proof(Yf0 bs pl rows n bo arr tx log buf msg fence first x s _ Begin(Store ev rec tail Chain))as Old.
destruct(YaK _ _ _ Nest)as((Fr&Gap&_) &_).
pose proof(Ygt start x bs tx msg fence first Full Stack Owned)as(AllRes&Logs).
pose proof(Yib x s bs tx msg fence first _ Em Eg(f_equal(@memaddrs 64 _)Begin)(f_equal(@be 64 _)Begin)(proj2 AllRes ev rec tail Chain))as Res.
  assert(Runtime:Yak s bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first).
{ exact(YjR s bs pl rows n bo arr tx log buf msg fence first _ Old). }
assert(Core:YkS s)by exact(Ykf x s Begin Core0).
assert(Links:Yav s)by exact(Ycc x s Begin Links0).
pose proof Runtime as(hp&old&fresh&warm&Ptr&_&Lim&Fit&Thp&Fm&Size&First&Bs&Ts&_).
pose proof(Yi2 input ctxt s0 k s bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first D Site(Ygw s _ _ _ _ _ _ _ _ _ _ _ _ Runtime Core))as Layout.
assert(Ca:YaC s ev rec tail).
{ unfold YaC;rewrite Eg;exact(conj Ev(conj Cur(Yhj x s ev rec _ Em Spill))). }
assert(Reads:Yb0 s bs tx).
{ destruct Core as(b1&t1&B1&T1&_&Rd);rewrite Bs in B1;injection B1 as<-;rewrite Ts in T1;injection T1 as<-;exact Rd. }
destruct(Links bs tx Bs Ts)as(Tf&Tl&_).
assert(Indexed:Ybu s bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first)by exact(conj Runtime(conj Reads(conj Tf Tl))).
assert(Jn:FLOOKUP(globals s)(strlit "journal")=Some(ValWord log))by(rewrite Eg;exact(proj1 Names0)).
assert(Ls:Ygl s ev rec bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first aa ak).
{ exact(YgQ x s ev rec _ _ _ _ _ _ _ _ _ _ _ _ _ _ Begin L0). }
  destruct(Yhm input ctxt s0 k s D Site)as(block&kb&_&_&_&Key&_).
destruct(Yje input ctxt s0 k s bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first kb D Site(proj1 Old)Key)as(_&ws&prior&_&Work&_&_&_&Cache&_).
assert(OwnerS:exists own,Y7 s bs tx msg fence first own/\ forall p r,List.In(p,r)(cons(ev,rec)tail) ->forall b len,YcF s p b len ->own b len/\w2n msg+176<=w2n b).
{ destruct Owned as(regions&Owner&All).
exists regions;split;[exact(Ya0 x s bs tx msg fence first Begin regions Owner)|].
intros p r I b len Item.
change(YcF(Yj s)p b len)in Item;rewrite Begin in Item.
exact(conj(All ev rec tail Chain p r I b len Item)(Stack ev rec tail Chain p r I b len Item)). }
destruct(YBw s bs pl rows n bo arr tx log buf msg fence first _ ws prior kb Old OwnerS Res ltac:(lia)Cache)as(Reg0&item&address&inner&Place&Gaps&Loc&High&Rows&Sep).
destruct(evaluate(Yz,s))as[ow u]eqn:Run.
pose proof(Late _ _ Run)as Low.
pose proof(evaluate_clock _ _ _ _ Run)as Less.
assert(Base:base_addr start=n2w sourceBase)by(unfold start;cbn[base_addr set_clock];rewrite(Yaa _ _ _ D);reflexivity).
pose proof(Yvk start s lower M Base U Prior Site ltac:(lia))as Arena.
pose proof Runtime as(_&_&_&_&_&_&_&Fit0&_).
pose proof(YvM input ctxt s0 k s bs tx log D M Site Bs Ts Jn Fit0)as KeyGap.
pose proof Ls as(_&_&Child&Wl).
pose proof(Ybx s ev 168)as C1;pose proof(Ybx s msg 152)as C2.
destruct(Child)as(floor0&Access).
destruct(YyV s floor0 ev aa ak msg Access Wl)as(W1&W2).
set(cacheTag:=(item,(0,address)):YfQ).
set(Xs:=YnF s((ev,rec)::tail)).
assert(Seed:YcU cacheTag s bs pl rows n bo arr tx log buf msg fence first ws kb Xs).
{ split;[exact Reg0|].
exists item,address,inner.
refine(conj Place(conj Gaps(conj Loc(conj High(conj _(conj Sep(conj eq_refl eq_refl))))))).
unfold YpT;cbn[fst snd];rewrite N.max_0_r;exact Rows. }
pose proof(light_layout cacheTag input ctxt s0 k lower s u h op ev rec bs pl rows n bo arr tx log buf msg fence first ws kb Xs c y f args D Site Hit U Prior Run Low Op Eq Work KeyGap Before After(path_mapped _ _ _ _ M Site)Fr Gap(proj1 X)Seed Buf Arena Runtime Layout Wl W1 W2 In L Here)as Ly.
pose proof(reached_trans _ _ _ _ _ _ Hit(Y8 _ _ _ _ L))as Ry.
refine(small_body f y args bb ls rt(path_mapped _ _ _ _ M(reached_trans _ _ _ _ _ _ Site Ry))_(pinned_slab cacheTag input ctxt s0 k s y _ bs pl rows n bo arr tx log buf msg fence first ws kb Xs D Site Ry Work Seed Ly)En).
destruct In as[<-|[<-|[]]];cbn;auto.
Qed.
Theorem slab_quiet_round b input ctxt s0 k lower(x s h:S)bs pl rows n bo arr tx log buf msg fence first floor:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in YC QG.entry_call start lower ->YB QG.entry_call start lower ->YkL start x bs pl rows n bo arr tx log buf msg fence first floor ->reached QG.entry_call start Yz s ->Yj s=Yj x ->late_run lower Yz s ->reached Yz s(quiet_body b)h ->Yj h=Yj s ->sees_slab(quiet_body b)h.
Proof.
intros D start U Prior OH Site Begin Late Hit Eq;pose proof OH as(_&Bank&_).
pose proof Bank as(ev&rec&tail&root&stack&Exec&Nest&_).
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YQ _ _ _ D)).
destruct(YaK _ _ _ Nest)as((Fr&Gap&_) &_).
assert(Eh:Yj h=Yj x)by(rewrite Eq;exact Begin).
assert(Dh:Yx h=Yx x)by exact(f_equal(@Yx _)Eh).
pose proof(YeG x h ev rec Dh Exec)as Ex.
pose proof(reached_trans _ _ _ _ _ _ Site Hit)as Rh.
pose proof(path_mapped _ _ _ _ M Rh)as Mh.
destruct(Yft h ev rec Ex)as(sp&Sp&_&Side).
pose proof(proj1(proj1 Ex))as Ev.
pose proof(proj1(proj2(proj1 Ex)))as Cur.
destruct(read_quiet_shape b)as(_&_&_&Ok&Kc).
refine(Qdgz.ready_lexical(strlit "generic_call"::YFb)(quiet_body b)h(proj1 Mh)Ok _).
intros f c y args p ls rt N L Here En.
unfold named in N;apply orb_true_iff in N as[N|N].
2:{ assert(Bd:quiet_body b=Yh(Ygd(quiet_op b)))by(destruct b;reflexivity).
apply existsb_exists in N as(g0&Ing&Eg0);apply bool_decide_spec in Eg0;subst g0.
rewrite Bd in Hit,L.
exact(slab_light_round(quiet_op b)input ctxt s0 k lower x s h bs pl rows n bo arr tx log buf msg fence first floor D U Prior OH Site Begin Late ltac:(destruct b;auto)Hit Eq f c y args p ls rt Ing L Here En). }
apply bool_decide_spec in N;subst f.
destruct(YlId b h y c args L Here)as(Ea&pre&Run&Same).
pose proof(Y8 _ _ _ _ L)as Ry.
pose proof(Ybz _ _ _ _ _ _ _ _ _ Ry Here En)as Rg.
pose proof(path_mapped _ _ _ _ Mh Ry)as My.
assert(p=Ybn)as ->.
{ rewrite(Qca.entry_body y _ _ _ _ _(proj1 My)En);reflexivity. }
set(g:=set_locals ls(dec_clock y))in*.
pose proof(reached_trans _ _ _ _ _ _ Rh Rg)as Rsg.
assert(Lg:late_run lower Ybn g)by exact(late_reached _ _ _ _ _ Late(reached_trans _ _ _ _ _ _ Hit Rg)).
assert(Time:lower<=clock g).
{ destruct(evaluate(Ybn,g))as[o u]eqn:E;exact(N.le_trans _ _ _(Lg _ _ E)(evaluate_clock _ _ _ _ E)). }
pose proof(YwF input ctxt s0 k lower g D U Prior Rsg Time)as Ar.
assert(Kind:Yax(quiet_op b)=guestFn_op_staticcall \/Yax(quiet_op b)=guestFn_op_delegatecall)by(destruct b;[right|left];reflexivity).
destruct(prefix_room(Yax(quiet_op b))h pre g ev rec Kind Mh Ev(ex_intro _ sp(conj Sp Side))Run Same Ar)as(fp&sp1&Eg&_&Sg&_&Sr).
assert(Cg:FLOOKUP(globals g)(strlit "cur_cont")=Some(ValWord rec)).
{ rewrite<-(f_equal snd Same:globals pre=globals g),(Yao _ _(proj2 active_writer_table)(Ydu(quiet_body b),h)(proj1 Mh)Kc _ _ Run);exact Cur. }
assert(Q:Ymc g).
{ pose proof En as(vs&Args&Look&_);rewrite Ea in Args;rewrite(proj1 My)in Look.
destruct(YdEI(quiet_op b)y vs Ybn ls rt ltac:(destruct b;auto)Args Look)as(tr&addr&a0&c0&d&e&size&Tr&Ca&V&_&Z);exists tr,addr,a0,c0,d,e;auto 6. }
refine(Qdh8.generic_quiet_ready g ev rec sp1(path_mapped _ _ _ _ Mh Rg)Eg Cg _ Ar Fr Sg ltac:(lia)Q).
exact(Ye8 input ctxt s0 k _ _ g(strlit "evm_empty")D Rsg(or_introl eq_refl)).
Qed.
Lemma slab_quiet_covered b f k:bodyof f=quiet_body b ->opcode_slab f k.
Proof.
intros B;unfold opcode_slab,opcode_place;rewrite B.
refine(Ya8 _ _ _(Yab _ _ covered_ground_holds YmJ)).
intros input ctxt s0 r((D&_&_&U&P&_) &Targets)E head x s h(Hd&Open&Pre&On&Late&Site&Begin&_&Hit&Eq).
destruct(Targets head x Hd Open Pre On Late)as(bs&pl&rows&n&bo&arr&tx&log&buf&msg&fence&first&floor&O&_).
refine(slab_quiet_round b input ctxt s0 r 1 x s h bs pl rows n bo arr tx log buf msg fence first floor D U P O Site Begin _ Hit Eq).
intros o t Run;pose proof(late_everywhere 3 s0 r E _ s Site o t Run);lia.
Qed.
Theorem slab_delegatecall_covered:opcode_slab(strlit "op_delegatecall")244.
Proof. apply(slab_quiet_covered true);vm_compute;reflexivity. Qed.
Theorem slab_staticcall_covered:opcode_slab(strlit "op_staticcall")250.
Proof. apply(slab_quiet_covered false);vm_compute;reflexivity. Qed.
End QdhB.
Module QdhC.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics.
Import HostMemory.
Import SourceSemantics.
Import ffi.
Import Base.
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
Import Classical_Prop FunctionalExtensionality PropExtensionality.
Import list rich_list.
Import FunctionalExtensionality PropExtensionality.
Import List.
Import SourceSemantics Parameters.
Import QpG Qp2 Qdl QbZ QhH QdM Qmj Qap QbJ QbD Qbu Qhb QhV QoY Qd3 Qqv Qll QrK QrJ QrB QrO Qk4 Qfb QkK Qm4 Qgv QjV.
Import QuQ QrQ.
Import QfL Qec Qc5 QdE QhE QkQ Qv9 QrG Qoo Qlp QfJ Qol.
Import BBCopy.
Import Qab Qq1 QoF QqG Qoz.
Import Qas QaF FrameIterationWork Qa3 QaG QaP QQ QaH Qai QJ Qaj Qqt QnZ Qlj Qne QhK QgQ Qh4 Qn6 QqK QpB Qi4 QcG QaR QN QG Qa2 Qcp.
Import QpX Qo7 QcJ QfI QqC Qn8 Qah QgZ Qbp QT QaJ QnK Qoi QoJ Qq6 QiV QhO.
Import Qap.
Import SiteTracker.
Import Qf9 QdH Qcs QaX QhD Qcp Qjc QcG Qke QcJ Qh4 Qrs QhO Qqc Qp7 Qp5 Qp6.
Import Qa3 QmW Qkh QfW Qfp Ql5 Qa2 QmB Qbp QaP Qjv QhH QgZ.
Import QT Qca Qil QiK QaG QnN QmD Qn2 QbF QaH QmV QjF Qna Qng Qpd Qgs.
Import BBPc BBJump BBSwap BBCopy Qee Qj5.
Import Qrn Qrt Qrk Qqg QtX QjV QsG QeW Qmz.
Import QcK QkQ Qcl Qcn Qd6 Qu0 QvX QuX QuO.
Import QvT IRBackCapBuilderShift QhE.
Import Qvc.
Import Qdl QbZ Qas QdM QaF FrameIterationWork QbJ QbD Qah QQ Qbu QhV Qai QJ Qab Qd3 Qvk Qru QfI QfJ Qfb Qpn QaR QN QG QkK.
Import QkF Qat Qux QdE QiM QtY QtI Qc5 QyF QAO QxZ QPL QlM Quo QEm.
Import byte.
Import QE4 QDe QAC QpI Qdx QlS QAL Qwz Qby QGk QGl QDs QGL Qy3 QlZ QIC QID QIz QIK QD3 QFj QH8 Qxd QCp QoQ Qsv Qzv.
Import QCi QJu MessageFields.
Import Qa7 QFf Qyi QIU QFY QyV QHw QC1 QHr QJj Qw7 Qzi QJC QjJ QS4 QiZ QK4 QaM QgI Qra QfZ QD9 QDQ Qpf QFd QyE QEI.
Import GasLimit.
Import Challenge NatE Observations SubmissionModel.
Import Classical_Prop.
Import QpG Qp2 Qmj Qhb QoY Qqv Qll QrK QrJ QrB QrO Qk4 Qm4 Qgv QuQ QrQ QfL Qec Qc5 Qv9 QrG Qoo Qlp Qol Qq1 QoF QqG Qoz Qaj Qqt QnZ Qlj Qne QhK QgQ Qn6 QqK QpB Qi4 QpX Qo7 QqC Qn8 QaJ QnK Qoi QoJ Qq6 QiV Qap.
Import SiteTracker Qf9 QdH Qcs QaX.
Import QhD Qcp Qjc QcG Qke QcJ Qh4 Qrs QhO Qqc Qp7 Qp5 Qp6 Qa3 QmW Qkh QfW Qfp Ql5 Qa2 QmB Qbp QaP Qjv QhH QgZ QT Qca Qil QiK QaG QnN QmD Qn2 QbF QaH QmV QjF Qna Qng Qpd Qgs.
Import BBPc BBJump BBSwap BBCopy Qee Qj5.
Import Qrn Qrt Qrk Qqg QtX QjV QsG QeW Qmz QcK QkQ Qcl Qcn Qd6.
Import Qu0 QvX QuO QvT IRBackCapBuilderShift.
Import QhE Qvc Qdl QbZ Qas.
Import QdM QaF FrameIterationWork QbJ QbD Qah QQ Qbu QhV Qai.
Import QJ Qab Qd3 Qvk Qru QfI QfJ Qfb Qpn QaR QN QG QkK QkF Qat Qux QdE QiM QtI Qkm QuX QtY.
Import QAM QxZ QRW QlM Qsz Quo QMw QCC.
Import Parameters SourceSemantics.
Import QaF Qap Qah Qfp QQ QbF Qai QJ Qaj QQz QN QG QYd Qdl Qw7 QWL QaR QC0 QQv QCC Qsz.
Import SiteTracker.
Import QSk QdcS QdcR QJe Qd3 Qcs5 QpG.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics.
Import HostMemory.
Import Qp2 Qdl QbZ Qas QhH QdM Qmj QaF Qa3 Qap QbJ QaG QbD Qah Qbp QaP QQ QaH Qbu Qhb QhV Qai QoY QJ Qab Qaj Qd3 Qqv Qll QrK QrJ QrB QrO QhK QgQ Qk4 QfI QfJ Qfb QaR QN QG QkK Qm4 Qgv Qi4 QjV QT QaJ QuQ QrQ Qcp QfL Qec Qc5 QdE QhE QkQ Qv9.
Open Scope N_scope.
Import Qca QtY QdcL QCC Qu0 QuX QuO.
Local Opaque evaluate Yi guestAst.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Local Abbreviation opcode:=(Yh guestFn_op_selfdestruct).
  Import QdcS QdcT Qdh0.
Theorem slab_destruct_round input ctxt s0 k lower(x s h:S)bs pl rows n bo arr tx log buf msg fence first floor:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in YC QG.entry_call start lower ->YB QG.entry_call start lower ->YkL start x bs pl rows n bo arr tx log buf msg fence first floor -> (forall ev rec tail,YaC x ev rec tail ->YiQ bs tx msg fence first x ev) ->reached QG.entry_call start Yz s ->Yj s=Yj x ->eval s Yar=Some(ValWord(n2w 255)) ->late_run lower Yz s ->reached Yz s opcode h ->Yj h=Yj s ->sees_slab opcode h.
Proof.
intros D start U Prior(Geo&Bank&Keys& (Full&Stack&Owned&Order) &Journal0&Store)Target Site Begin Fetch Late Hit Eq.
pose proof Bank as(ev&rec&tail&root&stack&Exec&Nest&Spill&_&_&Bf&_).
pose proof Journal0 as(Runtime0&_&Before&After& (e&rr&aa&ak&_&_&_&L0) &Core0&Links0&Names0).
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YQ _ _ _ D)).
assert(Eg:globals s=globals x)by exact(f_equal(@globals 64 _)Begin).
assert(Em:memory s=memory x)by exact(f_equal(@memory 64 _)Begin).
pose proof L0 as(Start0&Runtime1& (hq&Rows0) &Child0).
pose proof(proj1 Exec)as(Ev&Cur&_).
assert(e=ev)as ->by(pose proof(proj1 Start0)as E0;unfold YF in E0,Ev;rewrite E0 in Ev;now injection Ev).
assert(rr=rec)as ->by(pose proof(proj1(proj2 Start0))as E0;rewrite E0 in Cur;now injection Cur).
assert(Chain:YaC x ev rec tail)by exact(conj Ev(conj Cur Spill)).
destruct(proj2 Full ev rec tail Chain)as((l&X0) &_).
pose proof(YfR x s root stack ev rec tail l Nest(f_equal(@Yx _)Begin)(f_equal(@memaddrs 64 _)Begin)X0)as X.
assert(Buf:Yad s ev)by(change(Yad(Yj s)ev);rewrite Begin;exact Bf).
pose proof(Yf0 bs pl rows n bo arr tx log buf msg fence first x s _ Begin(Store ev rec tail Chain))as Old.
destruct(YaK _ _ _ Nest)as((Fr&Gap&_) &_).
pose proof(Yfh bs tx msg fence first x s ev Begin(Target ev rec tail Chain))as Ta.
pose proof(Ygt start x bs tx msg fence first Full Stack Owned)as(AllRes&Logs).
pose proof(Yib x s bs tx msg fence first _ Em Eg(f_equal(@memaddrs 64 _)Begin)(f_equal(@be 64 _)Begin)(proj2 AllRes ev rec tail Chain))as Res.
pose proof(Yta x s bs tx msg fence first ev Begin(Logs ev rec tail Chain ev rec(or_introl eq_refl)))as Log.
  assert(Runtime:Yak s bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first).
{ exact(YjR s bs pl rows n bo arr tx log buf msg fence first _ Old). }
assert(Core:YkS s)by exact(Ykf x s Begin Core0).
assert(Links:Yav s)by exact(Ycc x s Begin Links0).
pose proof Runtime as(hp&old&fresh&warm&Ptr&_&Lim&Fit&Thp&Fm&Size&First&Bs&Ts&_).
pose proof(Yi2 input ctxt s0 k s bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first D Site(Ygw s _ _ _ _ _ _ _ _ _ _ _ _ Runtime Core))as Layout.
assert(Ca:YaC s ev rec tail).
{ unfold YaC;rewrite Eg;exact(conj Ev(conj Cur(Yhj x s ev rec _ Em Spill))). }
assert(Reads:Yb0 s bs tx).
{ destruct Core as(b1&t1&B1&T1&_&Rd);rewrite Bs in B1;injection B1 as<-;rewrite Ts in T1;injection T1 as<-;exact Rd. }
destruct(Links bs tx Bs Ts)as(Tf&Tl&_).
assert(Indexed:Ybu s bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first)by exact(conj Runtime(conj Reads(conj Tf Tl))).
assert(Jn:FLOOKUP(globals s)(strlit "journal")=Some(ValWord log))by(rewrite Eg;exact(proj1 Names0)).
assert(Ls:Ygl s ev rec bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first aa ak).
{ exact(YgQ x s ev rec _ _ _ _ _ _ _ _ _ _ _ _ _ _ Begin L0). }
assert(Os:Yu7 s).
{ exact(YEJ x s Begin Order). }
assert(Fields:Yt9 s ev rec).
{ exists root,stack,tail,l,bs,pl,rows,n,bo,arr,tx,log,(BuilderKeyBuffer buf),msg,fence,first,aa,ak.
split;[exact(conj Nest(conj(conj X(conj Res(fun _ _=>eq_refl)))(conj Ls(proj2(proj2 Layout)))))|].
exact(conj Ta(conj Indexed(conj Jn(conj Log(proj1(Yi27 s ev rec tail l Os Ca X)))))). }
  destruct(Yhm input ctxt s0 k s D Site)as(block&kb&_&_&_&Key&_).
destruct(Yje input ctxt s0 k s bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first kb D Site(proj1 Old)Key)as(_&ws&prior&_&Work&_&_&_&Cache&_).
assert(OwnerS:exists own,Y7 s bs tx msg fence first own/\ forall p r,List.In(p,r)(cons(ev,rec)tail) ->forall b len,YcF s p b len ->own b len/\w2n msg+176<=w2n b).
{ destruct Owned as(regions&Owner&All).
exists regions;split;[exact(Ya0 x s bs tx msg fence first Begin regions Owner)|].
intros p r I b len Item.
change(YcF(Yj s)p b len)in Item;rewrite Begin in Item.
exact(conj(All ev rec tail Chain p r I b len Item)(Stack ev rec tail Chain p r I b len Item)). }
destruct(YBw s bs pl rows n bo arr tx log buf msg fence first _ ws prior kb Old OwnerS Res ltac:(lia)Cache)as(_&item&address&inner&Place&Gaps&Loc&High&Rows&Sep).
refine(destruct_slab_any input ctxt s0 k s h ev rec lower bs pl rows n bo arr tx log buf msg fence first root stack tail l hp ws kb item address inner(w2n tx)D U Prior Site Fetch Late Layout(proj2(proj2(proj2 Ls)))Ta Jn Fields Before After Ca Nest X Ptr Buf Res Log Work Loc _ _(conj Rows Place)Hit Eq).
- intros q I d size b len[Pkt|Part]Seg.
+apply(Sep q I d size b len);[left;exists ev,rec;split;[now left|exact Pkt]|exact Seg].
+exact(Sep q I d size b len(or_intror Part)Seg).
- intros b len Pkt;apply(High b len);exists ev,rec;split;[now left|exact Pkt].
Qed.
Import Qmz.
Import QcK QkQ Qcl Qcn Qd6 Qu0 QvX QuX QuO.
Import QvT IRBackCapBuilderShift QhE.
Import Qvc.
Import Qdl QbZ Qas QdM QaF FrameIterationWork QbJ QbD Qah QQ Qbu QhV Qai QJ Qab Qd3 Qvk Qru QfI QfJ Qfb Qpn QaR QN QG QkK.
Import QkF Qat Qux QdE QiM QtY QtI Qc5 QyF QAO QxZ QPL QlM Quo QEm.
Open Scope N_scope.
Import Qca QCC.
Local Opaque evaluate Yi guestAst evaluate_decls.
Theorem slab_selfdestruct_covered:opcode_slab(strlit "op_selfdestruct")255.
Proof.
unfold opcode_slab,opcode_place.
assert(B:bodyof(strlit "op_selfdestruct")=Yh guestFn_op_selfdestruct)by(vm_compute;reflexivity);rewrite B.
refine(Ya8 _ _ _(Yab _ _ covered_ground_holds YmJ)).
intros input ctxt s0 r((D&_&_&U&P&_) &Targets)E head x s h(Hd&Open&Pre&On&Late&Site&Begin&Fetch&Hit&Eq).
destruct(Targets head x Hd Open Pre On Late)as(bs&pl&rows&n&bo&arr&tx&log&buf&msg&fence&first&floor&O&Ta).
refine(slab_destruct_round input ctxt s0 r 1 x s h bs pl rows n bo arr tx log buf msg fence first floor D U P O Ta Site Begin Fetch _ Hit Eq).
intros o t Run;pose proof(late_everywhere 3 s0 r E _ s Site o t Run);lia.
Qed.
End QdhC.
Module QdhD.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics.
Import HostMemory.
Import SourceSemantics.
Import ffi.
Import Base.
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
Import Classical_Prop FunctionalExtensionality PropExtensionality.
Import list rich_list.
Import FunctionalExtensionality PropExtensionality.
Import List.
Import SourceSemantics Parameters.
Import QpG Qdl Qap Qbu Qll QrK QrJ QrB QrO.
Import QhE Qf1.
Import BBCopy.
Import QY Qab Qq1 QoF QqG Qoz.
Import Qas FrameIterationWork Qa3 QaP QaH QJ QnZ Qlj Qne QhK QgQ Qh4 Qn6 QqK QpB QcG QN QG Qa2.
Import QpX QcJ QfI Qn8 QgZ Qbp QT Qq6 QhO.
Import Qap.
Import SiteTracker.
Import Qf9 QdH Qcs QaX QhD Qjc QcG Qke QcJ Qh4 Qrs QhO Qqc Qp7 Qp5 Qp6.
Import Qa3 Qkh QfW Qfp Ql5 Qa2 Qbp QaP Qjv QgZ.
Import QT Qca Qil QiK QnN QmD Qn2 QbF QaH QmV QjF Qna QY Qng.
Import BBPc BBJump BBSwap BBCopy Qee Qj5.
Import Qrn Qrt Qrk Qqg QtX QsG QeW Qmz.
Import QcK Qcl Qcn QgJ Qnn Qu0 Quv QuO.
Import IRBackCapBuilderShift Qf1 QhE.
Import Qvc.
Import Qdl Qas FrameIterationWork Qbu QJ Qab Qvk QfI QN QG.
Import QkF Qat QtY QtI QyF QAO QxZ QlM Quo QEm.
Import byte.
Import QDe QpI Qdx QAL Qwz Qby QDs Qy3 QlZ QIC QID QIz QIK Qoj QFj QH8 Qxd QoQ.
Import QJu MessageFields.
Import Qa7 QFf QJj QjJ QiZ QK4 QaM QgI Qra QFd QyE.
Import GasLimit.
Import Challenge NatE Observations SubmissionModel.
Import Classical_Prop.
Import QpG Qll QrK QrJ QrB QrO Qq1 QoF QqG Qoz QnZ Qlj Qne QhK QgQ Qn6 QqK QpB QpX Qn8 Qq6 Qap.
Import SiteTracker Qf9 QdH Qcs QaX.
Import QhD Qjc QcG Qke QcJ Qh4 Qrs QhO Qqc Qp7 Qp5 Qp6 Qa3 Qkh QfW Qfp Ql5 Qa2 Qbp QaP Qjv QgZ QT Qca Qil QiK QnN QmD Qn2 QbF QaH QmV QjF Qna QY Qng.
Import BBPc BBJump BBSwap BBCopy Qee Qj5.
Import Qrn Qrt Qrk Qqg QtX QsG QeW Qmz QcK Qcl Qcn QgJ.
Import Qnn Qu0 Quv QuO IRBackCapBuilderShift.
Import Qf1 QhE Qvc Qdl Qas.
Import FrameIterationWork Qbu.
Import QJ Qab Qvk QfI QN QG QkF Qat QtI Qkm QtY.
Import QAM QxZ QlM Qsz Quo.
Import Parameters SourceSemantics.
Import Qap Qfp QbF QJ QN QG Qdl Qsz.
Import SiteTracker.
Import QdcS QdcR QJe.
Import BBCopy.
Import QY Qab Qq1 QoF QqG Qoz.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics.
Import Qas FrameIterationWork Qa3 QaP QaH QJ QnZ Qlj Qne QhK QgQ Qh4 Qn6 QqK QpB QcG QN QG Qa2.
Import QpX QcJ QfI Qn8 QgZ Qbp QT Qq6 QhO.
Import ffi.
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
Import Qap.
Import SiteTracker.
Import Qf9 Qbu QdH Qcs QaX QhD Qjc QcG Qke QcJ Qh4 Qrs QhO Qqc Qp7 Qp5 Qp6.
Import Qas.
Import FrameIterationWork.
Import Qa3 Qkh QfW Qfp Ql5 Qa2 Qbp QaP Qjv QgZ.
Import QT Qca Qil QiK QnN QmD Qn2 QbF QaH QmV QjF Qna QJ Qab QY Qng QN QG.
Import BBPc BBJump BBSwap BBCopy Qee Qj5.
Import Qrn Qrt Qrk Qqg.
Import panSem.
Import QtX QsG QeW Qmz QcK Qcl Qcn QgJ.
Import FrameIterationWork Qnn.
Import Qu0 Quv QuO QhE.
Import QtY Qf1 Qoj IRBackCapBuilderShift QiA Qcg Qhf.
Import QAM Qsz QXN QdcS QdcT Qdh9 QdhB QdhC.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst evaluate_decls.
  Lemma call_slab:List.Forall(fun c=>opcode_slab(fst c)(snd c))YFw.
Proof. repeat constructor;[exact slab_call_covered|exact slab_callcode_covered|exact slab_delegatecall_covered|exact slab_staticcall_covered|exact slab_selfbalance_covered|exact slab_selfdestruct_covered]. Qed.
Theorem rounds_slab_seen:covered_starts(fun _ _ s0 k=>Yfi 3 s0 k ->forall h,reached QG.entry_call(set_clock k s0)YR h ->forall c,List.In c YFw ->forall z,reached YR h(bodyof(fst c))z ->sees_slab(bodyof(fst c))z).
Proof.
pose proof(covered_list(fun c _ _ s0 r=>Yfi 3 s0 r ->forall head x s h,opcode_place(set_clock r s0)head x s h(bodyof(fst c))(snd c) ->sees_slab(bodyof(fst c))h)_ call_slab)as All.
refine(Ya8 _ _ _(Yab _ _ covered_ground_holds(Yab _ _ stopped_rounds All))).
intros input ctxt s0 r((D&C0&_) &Stopped&Codes)E h At[f k]I z Rz;cbn[fst]in*.
set(start:=set_clock r s0)in*.
destruct(Yrc start h C0 At)as(head&x&Hd&Pre&On&Eh).
assert(Ch:code h=Yi)by exact(Ygh start _ _ h C0 At).
assert(Late:2<=clock x).
{ pose proof(late_start _ _ _(late_everywhere 3 s0 r E _ h At))as L;rewrite Eh in L;change(3<=clock x-1)in L;lia. }
pose proof(proj1(List.forallb_forall _ _)code_checks(f,k)I)as Ck;cbv zeta beta in Ck;cbn[fst snd]in Ck.
repeat rewrite andb_true_iff in Ck;destruct Ck as((((((Ck&Th) &Ex) &F1) &F2) &F3) &F4).
destruct(YmO[f](YlQ f)(YmW f)Th YR h _ z Ch Ex Rz F4)as(g&c&y&args&b&ls&rt&N&Ac&Here&En&In).
assert(g=f)as ->.
{ unfold named in N;cbn[existsb]in N;apply orb_true_iff in N as[N|N];[apply bool_decide_spec in N;exact N|discriminate N]. }
assert(Cy:code y=Yi)by exact(Ygh h _ _ y Ch Ac).
pose proof(entry_code y f args b ls rt Cy En)as ->.
pose proof(proj2(YmM _(bodyof f)(set_locals ls(dec_clock y))(bodyof f)z F1 F2 F3 Cy In(Ysw _ _ F4)))as ->.
destruct(opcode_from_round f k h y c args(bodyof f)ls rt Ck Ch Ac Here En)as(pc&Site&Stop&Fetch&Hit&Eq).
refine(Codes(f,k)I E head x _ _ _).
split;[exact Hd|split].
{ intro Done;refine(stopped_no_dispatch head h Done _ Stop);rewrite Eh,(Stopped head x Hd Done Pre On Late);reflexivity. }
split;[exact Pre|split;[exact On|split;[exact Late|split;[exact(reached_trans _ _ _ _ _ _ At Site)|split;[|split;[exact Fetch|split;[exact Hit|exact Eq]]]]]]].
rewrite Eh;reflexivity.
Qed.
Theorem rounds_slab:covered_starts(fun _ _ s0 k=>Yfi 3 s0 k ->forall h,reached QG.entry_call(set_clock k s0)YR h ->forall c,List.In c YFw ->forall z,reached YR h(bodyof(fst c))z ->slab_reads(bodyof(fst c))z).
Proof.
refine(Ya8 _ _ _(Yab _ _ YlJi rounds_slab_seen)).
intros input ctxt s0 k(A&B)E h At c I z Rz;exact(both_reads _ z(A E h At c I z Rz)(B E h At c I z Rz)).
Qed.
End QdhD.
Module QdhE.
Import BBCopy.
Import QY Qab Qq1 QoF QqG Qoz.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics.
Import Qas FrameIterationWork Qa3 QaP QaH QJ QnZ Qlj Qne QhK QgQ Qh4 Qn6 QqK QpB QcG QN QG Qa2.
Import QpX QcJ QfI Qn8 QgZ Qbp QT Qq6 QhO.
Import ffi.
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
Import Qap.
Import SiteTracker.
Import Qf9 Qbu QdH Qcs QaX QhD Qjc QcG Qke QcJ Qh4 Qrs QhO Qqc Qp7 Qp5 Qp6.
Import Qas.
Import FrameIterationWork.
Import Qa3 Qkh QfW Qfp Ql5 Qa2 Qbp QaP Qjv QgZ.
Import QT Qca Qil QiK QnN QmD Qn2 QbF QaH QmV QjF Qna QJ Qab QY Qng QN QG.
Import BBPc BBJump BBSwap BBCopy Qee Qj5.
Import Qrn Qrt Qrk Qqg.
Import panSem.
Import QtX QsG QeW Qmz Qav QcK Qcl Qcn QgJ.
Import FrameIterationWork Qnn.
Import Qu0 Quv QuO QhE.
Import QtY Qf1 Qoj IRBackCapBuilderShift QiA Qcg Qhf.
Import QSs QAM Qsz.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics.
Import HostMemory.
Import SourceSemantics.
Import ffi.
Import Base.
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
Import Classical_Prop FunctionalExtensionality PropExtensionality.
Import list rich_list.
Import FunctionalExtensionality PropExtensionality.
Import List.
Import SourceSemantics Parameters.
Import QpG Qdl Qap Qbu Qll QrK QrJ QrB QrO.
Import QhE Qf1.
Import BBCopy.
Import QY Qab Qq1 QoF QqG Qoz.
Import Qas FrameIterationWork Qa3 QaP QaH QJ QnZ Qlj Qne QhK QgQ Qh4 Qn6 QqK QpB QcG QN QG Qa2.
Import QpX QcJ QfI Qn8 QgZ Qbp QT Qq6 QhO.
Import Qap.
Import SiteTracker.
Import Qf9 QdH Qcs QaX QhD Qjc QcG Qke QcJ Qh4 Qrs QhO Qqc Qp7 Qp5 Qp6.
Import Qa3 Qkh QfW Qfp Ql5 Qa2 Qbp QaP Qjv QgZ.
Import QT Qca Qil QiK QnN QmD Qn2 QbF QaH QmV QjF Qna QY Qng.
Import BBPc BBJump BBSwap BBCopy Qee Qj5.
Import Qrn Qrt Qrk Qqg QtX QsG QeW Qmz.
Import QcK Qcl Qcn QgJ Qnn Qu0 Quv QuO.
Import IRBackCapBuilderShift Qf1 QhE.
Import Qvc.
Import Qdl Qas FrameIterationWork Qbu QJ Qab Qvk QfI QN QG.
Import QkF Qat QtY QtI QyF QAO QxZ Qav QlM Quo QEm.
Import byte.
Import QDe QpI Qdx QAL Qwz Qby QDs Qy3 QlZ QIC QID QIz QIK Qoj QFj QH8 Qxd QoQ.
Import QJu MessageFields.
Import Qa7 QFf QJj QjJ QiZ QK4 QaM QgI Qra QFd QyE.
Import GasLimit.
Import Challenge NatE Observations SubmissionModel.
Import Classical_Prop.
Import QpG Qll QrK QrJ QrB QrO Qq1 QoF QqG Qoz QnZ Qlj Qne QhK QgQ Qn6 QqK QpB QpX Qn8 Qq6 Qap.
Import SiteTracker Qf9 QdH Qcs QaX.
Import QhD Qjc QcG Qke QcJ Qh4 Qrs QhO Qqc Qp7 Qp5 Qp6 Qa3 Qkh QfW Qfp Ql5 Qa2 Qbp QaP Qjv QgZ QT Qca Qil QiK QnN QmD Qn2 QbF QaH QmV QjF Qna QY Qng.
Import BBPc BBJump BBSwap BBCopy Qee Qj5.
Import Qrn Qrt Qrk Qqg QtX QsG QeW Qmz QcK Qcl Qcn QgJ.
Import Qnn Qu0 Quv QuO IRBackCapBuilderShift.
Import Qf1 QhE Qvc Qdl Qas.
Import FrameIterationWork Qbu.
Import QJ Qab Qvk QfI QN QG QkF Qat QtI Qkm QtY.
Import QAM QxZ QlM Qsz Quo Qav.
Import Parameters SourceSemantics.
Import Qap Qfp QbF QJ QN QG Qdl Qsz.
Import SiteTracker.
Import QdcS QdcR QJe.
Import BBCopy.
Import QY Qab Qq1 QoF QqG Qoz.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics.
Import Qas FrameIterationWork Qa3 QaP QaH QJ QnZ Qlj Qne QhK QgQ Qh4 Qn6 QqK QpB QcG QN QG Qa2.
Import QpX QcJ QfI Qn8 QgZ Qbp QT Qq6 QhO.
Import ffi.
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
Import Qap.
Import SiteTracker.
Import Qf9 Qbu QdH Qcs QaX QhD Qjc QcG Qke QcJ Qh4 Qrs QhO Qqc Qp7 Qp5 Qp6.
Import Qas.
Import FrameIterationWork.
Import Qa3 Qkh QfW Qfp Ql5 Qa2 Qbp QaP Qjv QgZ.
Import QT Qca Qil QiK QnN QmD Qn2 QbF QaH QmV QjF Qna QJ Qab QY Qng QN QG.
Import BBPc BBJump BBSwap BBCopy Qee Qj5.
Import Qrn Qrt Qrk Qqg.
Import panSem.
Import QtX QsG QeW Qmz Qav QcK Qcl Qcn QgJ.
Import FrameIterationWork Qnn.
Import Qu0 Quv QuO QhE.
Import QtY Qf1 Qoj IRBackCapBuilderShift QiA Qcg Qhf.
Import QSs QAM Qsz QdcS QdcT QXN Qdh2.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst evaluate_decls.
  Definition read_family:=Eval vm_compute in List.map(fun c:funname*N=>(fst c,YjQ(bodyof(fst c))))reader_codes.
Example read_checks:List.forallb(fun c=>let f:=fst c in round_check f(snd c) &&forallb(YqG[f](YlQ f)(YmW f))(functions guestAst) &&Qav.excludes_site(YlQ f)(YmW f)YR&&forallb(YaD(fun p=>Yj2 p(bodyof f))(in_list(pick read_family f)))(functions guestAst) &&forallb(Qav.excludes_site(fun p=>Yj2 p(bodyof f))(in_list(pick read_family f)))(YBP(bodyof f)) &&forallb(in_list(pick read_family f))(ep_callees(bodyof f)) &&YlQ f(bodyof f))reader_codes=true.
Proof. vm_compute;reflexivity. Qed.
Lemma reader_slab:List.Forall(fun c=>covered_starts(fun _ _ s0 r=>Yfi 3 s0 r ->forall head x s h,opcode_place(set_clock r s0)head x s h(bodyof(fst c))(snd c) ->slab_reads(bodyof(fst c))h))reader_codes.
Proof.
apply List.Forall_forall;intros c I;destruct(readers_covered c I)as(A&B).
refine(Ya8 _ _ _(Yab _ _ A B)).
intros input ctxt s0 r(X&Y)E head x s h Pl;exact(both_reads _ h(X E head x s h Pl)(Y E head x s h Pl)).
Qed.
Theorem rounds_read:covered_starts(fun _ _ s0 k=>Yfi 3 s0 k ->forall h,reached QG.entry_call(set_clock k s0)YR h ->forall c,List.In c reader_codes ->forall z,reached YR h(bodyof(fst c))z ->slab_reads(bodyof(fst c))z).
Proof.
pose proof(covered_list(fun c _ _ s0 r=>Yfi 3 s0 r ->forall head x s h,opcode_place(set_clock r s0)head x s h(bodyof(fst c))(snd c) ->slab_reads(bodyof(fst c))h)_ reader_slab)as All.
refine(Ya8 _ _ _(Yab _ _ covered_ground_holds(Yab _ _ stopped_rounds All))).
intros input ctxt s0 r((D&C0&_) &Stopped&Codes)E h At[f k]I z Rz;cbn[fst]in*.
set(start:=set_clock r s0)in*.
destruct(Yrc start h C0 At)as(head&x&Hd&Pre&On&Eh).
assert(Ch:code h=Yi)by exact(Ygh start _ _ h C0 At).
assert(Late:2<=clock x).
{ pose proof(late_start _ _ _(late_everywhere 3 s0 r E _ h At))as L;rewrite Eh in L;change(3<=clock x-1)in L;lia. }
pose proof(proj1(List.forallb_forall _ _)read_checks(f,k)I)as Ck;cbv zeta beta in Ck;cbn[fst snd]in Ck.
repeat rewrite andb_true_iff in Ck;destruct Ck as((((((Ck&Th) &Ex) &F1) &F2) &F3) &F4).
destruct(YmO[f](YlQ f)(YmW f)Th YR h _ z Ch Ex Rz F4)as(g&c&y&args&b&ls&rt&N&Ac&Here&En&In).
assert(g=f)as ->.
{ unfold named in N;cbn[existsb]in N;apply orb_true_iff in N as[N|N];[apply bool_decide_spec in N;exact N|discriminate N]. }
assert(Cy:code y=Yi)by exact(Ygh h _ _ y Ch Ac).
pose proof(entry_code y f args b ls rt Cy En)as ->.
pose proof(proj2(YmM _(bodyof f)(set_locals ls(dec_clock y))(bodyof f)z F1 F2 F3 Cy In(Ysw _ _ F4)))as ->.
destruct(opcode_from_round f k h y c args(bodyof f)ls rt Ck Ch Ac Here En)as(pc&Site&Stop&Fetch&Hit&Eq).
refine(Codes(f,k)I E head x _ _ _).
split;[exact Hd|split].
{ intro Done;refine(stopped_no_dispatch head h Done _ Stop);rewrite Eh,(Stopped head x Hd Done Pre On Late);reflexivity. }
split;[exact Pre|split;[exact On|split;[exact Late|split;[exact(reached_trans _ _ _ _ _ _ At Site)|split;[|split;[exact Fetch|split;[exact Hit|exact Eq]]]]]]].
rewrite Eh;reflexivity.
Qed.
End QdhE.
Module QdhF.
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
Import QG Qgr Qay QN QT QJ QbY QwD QpE Qhj Qa3 QaH.
Import FrameIterationWork Qsy Qa2 Qem.
Import Qcl Qcn Qfl QaP QbM.
Import QJ QvJ Qff.
Import QjS Qjq QeC FrameIterationWork.
Import QAt Qhf Qoq Qcg QhT.
Import words.
Import lemmas.
Import asm.
Import Ast.
Import Qbe QT Qap QN Qay Qa7 Qum QbM Qab.
Import QhT QrL QIL.
Import QBd Qds Qfo Qcg QcO QF2 Qnv Qcl Qcn Qsa Qxq QDg QdbT QdbU QpU Qdc2.
Import QI1.
Import panSem.
Import panProps.
Import QT QN QbM Qay.
Import extra.
Import SourceSemantics.
Import list.
Import Qsx QoT Qhj Qem QJ QeQ Qg2 QaP Qm0.
Import Classical.
Import Qcg QAf.
Import List.
Import words alignment.
Import QaP QeQ Qay QbM QT QN Qds QeC Qm0 QGO QFy Qhc QGt Qfo Qcg Qvu QJ.
Import alist.
Import Qhf.
Import QpU QiA Qxq QhD Qgp Qcs QzL Qap QaX Qbp Qbu Qab QHs.
Import Qjc SiteTracker.
Import Basic.
Import Qem QeN.
Import finite_map alist.
Import alignment.
Import option.
Import SourceAllocation.
Import list rich_list.
Import Qjv QBv Qwa QfY Qiq QT Qkz QeG Qa3 QaQ QoL QdH QFO QAv QAZ QfW Qee.
Import Lia.
Import pan_commonProps.
Import Ast HostMemory GasLimit.
Import QmN.
Import Challenge NatE Observations SourceSemantics SubmissionModel.
Import QG Qgr Qhv QeW QcJ QkV QN QaH Qay.
Import QJ FrameIterationWork.
Import QaP Qzk Qfl Qcl Qcn Qa2 QjS Qjq Qdx Qcg Qff Qoq.
Import Qnv QhT QrL QGP QeW Qff Qsa QKA QLy QdbT QdbU Qdc7.
Import Qdc2 QKB Qt1 Qhc QmY.
Import Base.
Import QN QT Qds QeC Qhc Qfo QmY QnR Qrl Qqj.
Import Lia List.
Import Qds QA0 QCE QrN QDr Qrl QnR Qqj QBr Qt1 QiA QlQ.
Import QdcB.
Import Qay QbM QN QT QaP Qf0 QJ Qds Qhc QmY QjS Qcl Qcn Qfl Qjq Qcg Qvu Qhf Qfo QeC.
Import FrameIterationWork Qab.
Import Qdgt.
Import QBd Qnv QyD Qdh5 QlQ QdcQ QXN QdbT QdcG QdcH.
Open Scope N_scope.
Open Scope hol_string_scope.
Import ListNotations.
Import Qdgu QdhD Qdh2 QdhE Qdh3.
Local Opaque evaluate Yi guestAst evaluate_decls source_work walk awalk lwalk YbL low_opcodes.
  Lemma extras_from {F} (s:state 64 F):List.Forall(YaW YR s)Yfd ->YbZ YR s(Yh guestFn_destroy_storage)YiL ->List.Forall(YaW YR s)extras.
Proof.
intros G Site;unfold extras;apply List.Forall_app;split.
- constructor;[refine(YdK _ _ "destroy_storage" _ _ _ Site);vm_compute;reflexivity|exact(List.Forall_inv_tail G)].
- constructor;[refine(YdK _ _ "calculate_blob_gas_price" _ _ _(Ydr _ _ _ _(QdUm.sharp_blob_price _)));vm_compute;reflexivity|constructor;[apply leaf_given|constructor]].
Qed.
Lemma more_from {F} (s:state 64 F):List.Forall(YaW YR s)Yfd ->YbZ YR s(Yh guestFn_destroy_storage)YiL ->List.Forall(YaW YR s)more_extras.
Proof. intros G Site;exact(more_given _ _(extras_from s G Site)). Qed.
Lemma hot_inside {F} root(start s:state 64 F):reached root start YR s ->YcM witness_rate root start(Qff.Ybh hot_layers) ->YcM witness_rate YR s(Qff.Ybh hot_layers).
Proof. intros At E f ps body rt n D Q;exact(YlS _ _ _ _ _ _ _ At(E f ps body rt n D Q)). Qed.
Section Premises.
Hypothesis Sm:YmP YR(Yh guestFn_destroy_storage)YiL.
Hypothesis Given:YkR Yfd.
Lemma op_code f:List.In f op_names ->exists c,List.In c YFw/\fst c=f.
Proof.
intro I;unfold op_names in I;cbn[List.map List.In]in I.
destruct I as[<-|[<-|[<-|[<-|[<-|[<-|[]]]]]]];[exists(strlit "op_call",241)|exists(strlit "op_callcode",242)|exists(strlit "op_delegatecall",244)|exists(strlit "op_staticcall",250)|exists(strlit "op_selfbalance",71)|exists(strlit "op_selfdestruct",255)];(split;[unfold YFw;cbn[List.In];tauto|reflexivity]).
Qed.
Lemma set_op_code f:List.In f set_ops ->exists c,List.In c Q7c.YMA/\fst c=f.
Proof.
intro I;unfold set_ops in I;cbn[List.map List.In]in I.
destruct I as[<-|[<-|[<-|[<-|[]]]]];[exists(strlit "op_call",241)|exists(strlit "op_callcode",242)|exists(strlit "op_delegatecall",244)|exists(strlit "op_staticcall",250)];(split;[unfold Q7c.YMA;cbn[List.In];tauto|reflexivity]).
Qed.
Theorem calls_in_rounds:covered_starts(fun _ _ s0 k=>forall s t,reached QG.entry_call(set_clock k s0)YR s ->evaluate(YR,s)=(None,t) ->List.Forall(Ybs lean_rate YR s)open_rows).
Proof.
apply(YTs 3).
refine(Ya8 _ _ _(Yab _ _(Yab _ _(Yab _ _ rounds_slab rounds_read)Q7c.YlK8) (Yab _ _(Yab _ _(Yab _ _ Given Qdh6.done_pairs_hold) (Yab _ _ Sm scratch_inside_rounds))hot_environment))).
intros input ctxt s0 k(((Rd&Rr) &Rs) & ((G&Pair) &Site&_) &E)Late s t At Run.
pose proof(more_from s(G s At) (Site s At))as Gm.
unfold open_rows;apply List.Forall_app;split.
{ refine(reader_rows_alive YR s Gm(pre_entry _ _ _(few_precompile_paid _ _(G s At) (Pair s t At Run))) (hot_inside _ _ _ At E)_);intros f I z Rz.
apply List.in_map_iff in I as(c& <- &Ic);exact(Rr Late s At c Ic z Rz). }
refine(slab_rows_alive YR s Gm(pre_entry _ _ _(few_precompile_paid _ _(G s At) (Pair s t At Run))) (hot_inside _ _ _ At E)_ _);intros f I z Rz.
- destruct(op_code f I)as(c&Ic& <-);exact(Rd Late s At c Ic z Rz).
- destruct(set_op_code f I)as(c&Ic& <-);exact(Rs Late s At c Ic z Rz).
Qed.
Theorem low_quick_given:covered_starts(fun _ _ s0 k=>YLp QG.entry_call(set_clock k s0)lean_rate low_quick_price).
Proof.
refine(Ya8 _ _ _(Yab _ _(Yab _ _(Yab _ _ Given Qdh6.done_pairs_hold) (Yab _ _ Sm scratch_inside_rounds)) (Yab _ _ hot_environment calls_in_rounds))).
intros input ctxt s0 k(((G&Pair) &Site&_) &E&Calls)s t j At M Heap Run W.
pose proof(more_from s(G s At) (Site s At))as Gm.
exact(proj2(low_opcodes YR s Gm(pre_entry _ _ _(few_precompile_paid _ _(G s At) (Pair s t At Run))) (hot_inside _ _ _ At E) (Calls s t At Run)s t j(reached_root _ _)M Heap Run W)).
Qed.
Lemma select_edge {F} (s:state 64 F):reached YR s(Seq Yex Ybo) (YaZ s).
Proof. refine(reached_child _ _ _ _ _ _(reached_root _ _) (QJ.dec_run(strlit "done")One(panLang.Const(n2w 0)) (Seq Yex Ybo)s(ValWord(n2w 0))eq_refl eq_refl)). Qed.
End Premises.
Print low_quick_price.
Print low_cleanup_price.
Print low_done_exit.
End QdhF.
Module QdhG.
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
Import Qgr Qay QN QT QJ QbY QwD QpE Qhj Qa3 QaH.
Import FrameIterationWork Qsy Qa2 Qem.
Import Qfl QaP QbM QY.
Import Qwb QJ QY QvJ Qff.
Import QjS QlB QeC FrameIterationWork.
Import QAt Qhf Qkw Qcg QhT.
Import words.
Import lemmas.
Import asm.
Import Ast.
Import Qbe QT Qap QN Qay Qa7 Qum QbM Qab.
Import QhT QIm Qsp.
Import Qds Qfo Qcg QEz QF2 QdbT QpU.
Import QI1.
Import panSem.
Import panProps.
Import QT QN QbM Qay.
Import extra.
Import SourceSemantics.
Import list.
Import Qsx QoT Qhj Qem QJ QY QeQ Qg2 QaP Qm0.
Import Classical.
Import Qcg QAf.
Import List.
Import words alignment.
Import QaP QeQ Qay QbM QT QN Qds QeC Qm0 QGO QFy Qhc QGt Qfo Qcg Qvu QJ QY.
Import alist.
Import Qhf.
Import QpU QiA QhD Qgp Qcs QzL Qap QaX Qbp Qbu Qab QHs.
Import Qjc SiteTracker.
Import Basic.
Import Qem QeN.
Import finite_map alist.
Import alignment.
Import option.
Import SourceAllocation.
Import list rich_list.
Import Qjv QBv Qwa QfY Qiq QT Qkz QeG Qa3 QaQ QAa QoL QdH QFO QAv QAZ QfW QyS Qee QCY.
Import Lia.
Import pan_commonProps.
Import Ast HostMemory GasLimit.
Import QmN.
Import Challenge NatE Observations SourceSemantics SubmissionModel.
Import Qgr Qhv QeW QcJ QkV QY QN QaH Qay.
Import QJ FrameIterationWork.
Import QaP Qzk Qfl Qa2 QjS Qdx Qcg Qff QlB.
Import QhT Qsp QGP QeW Qff QKA QdbT.
Import QKB Qt1 Qhc QmY.
Import Base.
Import QN QT Qds QeC Qhc Qfo QmY Qkw QnR Qrl Qqj.
Import Lia List.
Import Qds QA0 QCE QrN QDr Qrl QnR Qqj QBr Qt1 QiA QlQ QdcA.
Import QdcB.
Import QdcA QT3 QUT QWv QWP.
Import QiA QlQ QyD.
Import QdbT QdcG QdcH QdcI QlM QnC QM3.
Import QY Qay QbM QN QT QaP Qf0 QJ Qds Qhc QmY Qkw QjS Qfl Qcg Qvu Qhf Qfo QeC.
Import FrameIterationWork Qab.
Import QlB Qdgt.
Import QyD QdcI Qdh5 QlQ QdcQ.
Import QdcP Qdfi QWE.
Open Scope N_scope.
Open Scope hol_string_scope.
Import ListNotations.
  Local Abbreviation setb:=(Yh guestFn_htab_set).
Local Abbreviation wskb:=(Yh guestFn_warm_storage_key).
Local Abbreviation recb:=(Yh guestFn_record_pre_state_read).
Local Abbreviation origb:=(Yh guestFn_get_storage_original).
Local Abbreviation storeb:=(Yh guestFn_op_sstore).
Definition sub_table(f:funname) (l:list rng) (R0:list YbJ->list YbJ)T X P:=fold_live lean_rate T X P 200[(f,l)] (R0(low_high T X P)).
Definition sub_fee f l R0:N:=let T:=op_rows more_extras in let X:=op_loops in let P:=few_paid T X in fee_or_zero(Qhf.Ybh(sub_table f l R0 T X P)f l).
Definition sub_ok(r:YbJ)R0:bool:=let T:=op_rows more_extras in let X:=op_loops in let P:=few_paid T X in row_in(sub_table(fst r) (fst(snd r))R0 T X P)r.
Definition with_rows(A:list YbJ) (R:list YbJ):=(A++R)%list.
Definition key_row:YbJ:=Eval vm_compute in(strlit "warm_storage_key",([top;top],sub_fee(strlit "warm_storage_key") [top;top] (with_rows[set_only_row]))).
Definition rec_row:YbJ:=Eval vm_compute in(strlit "record_pre_state_read",([top],sub_fee(strlit "record_pre_state_read") [top] (with_rows[set_only_row]))).
Definition orig_row:YbJ:=Eval vm_compute in(strlit "get_storage_original",([top;top],sub_fee(strlit "get_storage_original") [top;top] (with_rows[rec_row]))).
Definition store_row:YbJ:=Eval vm_compute in(strlit "op_sstore",([],sub_fee(strlit "op_sstore") [] (with_rows[key_row;orig_row]))).
Print key_row. Print rec_row. Print orig_row. Print store_row.
Lemma key_checked:sub_ok key_row(with_rows[set_only_row])=true. Proof. vm_cast_no_check(eq_refl true). Qed.
Lemma rec_checked:sub_ok rec_row(with_rows[set_only_row])=true. Proof. vm_cast_no_check(eq_refl true). Qed.
Lemma orig_checked:sub_ok orig_row(with_rows[rec_row])=true. Proof. vm_cast_no_check(eq_refl true). Qed.
Lemma store_checked:sub_ok store_row(with_rows[key_row;orig_row])=true. Proof. vm_cast_no_check(eq_refl true). Qed.
Local Opaque evaluate Yi guestAst source_work fixed fixed_rows sharp_rows known YbL walk awalk lwalk fold_live op_rows op_loops Yel YfW grow low_base low_mid low_high few_paid YmN.
Definition walk_facts {F} (root:prog 64) (start:state 64 F):Prop:=List.Forall(YaW root start)more_extras/\Yb2 lean_rate root start(Ydy few_pre) /\ YcM witness_rate root start(Qff.Ybh hot_layers).
Lemma walk_facts_at {F} root(start:state 64 F)body s:walk_facts root start ->reached root start body s ->walk_facts body s.
Proof.
intros(Given&Pre&Hot)At;split;[|split].
- refine(List.Forall_impl _ _ Given);intros b G ps' p sh' D' x r t k Ax;exact(G ps' p sh' D' x r t k(reached_trans _ _ _ _ _ _ At Ax)).
- intros ps' b sh' D' x vs' Ax;exact(Pre ps' b sh' D' x vs'(reached_trans _ _ _ _ _ _ At Ax)).
- intros f0 ps' b rt n0 D' Q;exact(YlS _ _ _ _ _ _ _ At(Hot f0 ps' b rt n0 D' Q)).
Qed.
Lemma sub_row {F} (root:prog 64) (start:state 64 F) (r:YbJ)A ps0 body0 sh0:walk_facts root start ->FLOOKUP Yi(fst r)=Some(ps0,(body0,sh0)) ->sub_ok r(with_rows A)=true -> (forall s,reached root start body0 s ->List.Forall(Ybs lean_rate body0 s)A) ->Ybs lean_rate root start r.
Proof.
intros W D0 Ok Rows ps body sh D s vs At M H Lo Sh Rg.
rewrite D0 in D;injection D as<- <- <-.
pose proof(walk_facts_at root start body0 s W At)as(Given&Pre&Hot).
pose proof(row_in_in _ _ Ok)as Ra.
assert(Hold:List.Forall(Ybs lean_rate body0 s) (sub_table(fst r) (fst(snd r)) (with_rows A) (op_rows more_extras)op_loops(few_paid(op_rows more_extras)op_loops))).
{ unfold sub_table;apply fold_live_ok;[exact(op_rows_hold body0 s more_extras Given)|apply op_loops_hold|exact(few_paid_hold body0 s Given Pre Hot)|].
unfold with_rows;apply List.Forall_app;split;[exact(Rows s At)|exact(low_high_hold body0 s Given Pre Hot)]. }
exact(proj1(List.Forall_forall _ _)Hold r Ra ps0 body0 sh0 D0 s vs(reached_root _ _)M H Lo Sh Rg).
Qed.
Theorem store_row_alive {F} (root:prog 64) (start:state 64 F):walk_facts root start -> (forall z,reached root start storeb z ->YlP0 storeb z) ->Ybs lean_rate root start store_row.
Proof.
intros W Rd.
assert(D1:exists p sh,FLOOKUP Yi(strlit "op_sstore")=Some(p,(storeb,sh)))by(do 2 eexists;vm_compute;reflexivity).
assert(D2:exists p sh,FLOOKUP Yi(strlit "warm_storage_key")=Some(p,(wskb,sh)))by(do 2 eexists;vm_compute;reflexivity).
assert(D3:exists p sh,FLOOKUP Yi(strlit "record_pre_state_read")=Some(p,(recb,sh)))by(do 2 eexists;vm_compute;reflexivity).
assert(D4:exists p sh,FLOOKUP Yi(strlit "get_storage_original")=Some(p,(origb,sh)))by(do 2 eexists;vm_compute;reflexivity).
destruct D1 as(p1&s1&D1),D2 as(p2&s2&D2),D3 as(p3&s3&D3),D4 as(p4&s4&D4).
refine(sub_row root start store_row _ p1 storeb s1 W D1 store_checked _);intros z Az.
pose proof(walk_facts_at _ _ _ _ W Az)as Wz;destruct(Rd z Az)as(Key&Orig).
constructor;[|constructor;[|constructor]].
- refine(sub_row storeb z key_row _ p2 wskb s2 Wz D2 key_checked _);intros e Ae.
constructor;[|constructor];exact(set_row_holds wskb e(fun u Au=>Key e u Ae Au)).
- refine(sub_row storeb z orig_row _ p4 origb s4 Wz D4 orig_checked _);intros e Ae.
constructor;[|constructor].
refine(sub_row origb e rec_row _ p3 recb s3(walk_facts_at _ _ _ _ Wz Ae)D3 rec_checked _);intros m Am.
constructor;[|constructor];exact(set_row_holds recb m(fun u Au=>Orig e m u Ae Am Au)).
Qed.
End QdhG.
Module QdhH.
Import byte.
Import QE4 Qll QDe QpG Qqv QaU QpI Qdx Qav QkF QiM Qat QAL Qwz QiK Qby Qra.
Import lemmas.
Import alignment.
Import SourceSemantics Parameters.
Import QGk QGl QDs Qas Qil QGL Qy3 QlZ QIC QID QIz QIK Qfb.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import QFf Qyi QIU QFY QyV Qdl QT QHw QC1 QHr QJj QaF Qap Qw7 QJ Qab Qzi QY QN QG QD3 QFj QH8 Qca QcK Qxd QCp Qaq QjJ Qkm.
Import SiteTracker QoQ Qsv Qzv QCi QbF.
Import QuF QJC QJu Qf1 QAM Qav QlM Q76 QJg Qoj QhE Qsz QgD.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import QbdR QSf Qas QT Qav Qap Qaq QJ QN QbdT QY Qab QcLW QCO QbdS QG QbF.
Import SourceSemantics Parameters.
Import extra.
Import QJg QcLY QKi QcLZ QbSV QcLa QaF QbF.
Import QcM8 Qpf QIF QbSU ReachKey Q1c.
Import alignment.
Import lemmas.
Import Ast.
Import Parameters.
Import SourceSemantics.
Import QYI Qll QZX Qnu QZP Q0V.
Import QIF Q0B Q0A QZO QUq QYe QXG QZw QWj Q0b Q1l QO0 Qhl QaT Q0Q QR6 QEF Qra QSr QL7 Qsv Qa7 QkF QiM Qat QHf QT QaF Qpf QbF Qbu Qab QX7 QlZ Q09 Qfb QY Qas QWb Qap Qaq QJ QyE QoQ QN QG QC0 QQ0 Q1i QXf QTK QPE Q1o Q1n Q1m QyF.
Import QLQ QuF QaM SiteTracker QJg QOk Qsz QgD Qut QYH QXF QSU Qdl QKi.
Import Qav Q0n QcMS QKE.
Import HostMemory.
Import SourceSemantics.
Import ffi.
Import Base.
Import list.
Import SourceSemantics SubmissionModel NatE Challenge Observations.
Import Ast GasLimit.
Import Submission.
Import Relations.
Import panSem.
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
Import Challenge NatE Observations SourceSemantics SubmissionModel.
Import pan_commonProps.
Import Classical_Prop FunctionalExtensionality PropExtensionality.
Import list rich_list.
Import FunctionalExtensionality PropExtensionality.
Import List.
Import QpG Qdl Qap Qbu QhV Qqv Qll QrK QrJ QrB QrO Qfb.
Import QuQ QrQ.
Import QhE Qf1 QkQ Qv9 QrG Qoo Qlp Qol.
Import BBCopy.
Import QY Qab Qq1 QoF QqG Qoz.
Import Qas QaF FrameIterationWork Qa3 QaP QaH QJ Qqt QnZ Qlj Qne QhK QgQ Qh4 Qn6 QqK QpB Qi4 QcG QN QG Qa2.
Import QpX Qo7 QcJ QfI QqC Qn8 QgZ Qbp QT QnK Qoi QoJ Qq6 QiV QhO.
Import Qap.
Import SiteTracker.
Import Qf9 QdH Qcs QaX QhD Qjc QcG Qke QcJ Qh4 Qrs QhO Qqc Qp7 Qp5 Qp6.
Import Qa3 Qkh QfW Qfp Ql5 Qa2 Qbp QaP Qjv QgZ.
Import QT Qca Qil QiK QnN QmD Qn2 QbF QaH QmV QjF Qna QY Qng Qpd Qgs.
Import BBPc BBJump BBSwap BBCopy Qee Qj5.
Import Qrn Qrt Qrk Qqg QtX QsG QeW Qmz.
Import QcK QkQ Qcl Qcn QgJ Qnn Qu0 Quv QvX QuX QuO.
Import QvT IRBackCapBuilderShift Qf1 QhE.
Import Qvc.
Import Qdl Qas QaF FrameIterationWork Qbu QhV QJ Qab Qvk Qru QfI Qfb Qpn QN QG.
Import Qux QiM QaU QtY QtI QyF QAO QxZ QPL Qav QlM QgD Quo QEm.
Import byte.
Import QE4 QDe QpI Qdx QAL Qwz Qby QGk QGl QDs QGL Qy3 QlZ QIC QID QIz QIK Qoj QD3 QFj QH8 Qxd QCp Qaq QoQ Qsv Qzv.
Import QCi QJu MessageFields.
Import Qa7 QFf Qyi QIU QFY QyV QHw QC1 QHr QJj Qw7 Qzi QJC QjJ QS4 QiZ QK4 QaM QgI Qra QD9 QDQ Qpf QFd QyE QEI.
Import GasLimit.
Import Challenge NatE Observations SubmissionModel.
Import Classical_Prop.
Import QpG Qqv Qll QrK QrJ QrB QrO QuQ QrQ Qv9 QrG Qoo Qlp Qol Qq1 QoF QqG Qoz Qqt QnZ Qlj Qne QhK QgQ Qn6 QqK QpB QpX Qo7 QqC Qn8 QnK Qoi QoJ Qq6 Qf9 QdH Qcs QaX QhD Qjc QcG Qke QcJ Qh4 Qrs QhO Qqc Qp7 Qp5 Qp6 Qa3 Qkh QfW Qfp Ql5 Qa2 Qbp QaP Qjv QgZ Qca Qil QiK QnN QmD Qn2 QbF QaH QmV QjF Qna Qng Qpd Qgs.
Import BBPc BBJump BBSwap BBCopy Qee Qj5.
Import Qrn Qrt Qrk Qqg QtX QsG QeW Qmz QcK QkQ Qcl Qcn Qnn Qu0 Quv QvX QuO QvT QhE Qvc.
Import FrameIterationWork.
Import Qvk Qru QfI Qpn QkF Qux QiM QtI Qkm QuX.
Import QxZ QRW QlM Quo Qav.
Import QtY Qf1 Qoj IRBackCapBuilderShift QPE QiA Qcg Qhf.
Import QdcM QSs QAM Qsz QSk QMw QQv QCC QXN Q0n QcMU QOk QdcN.
Import FirstDirectRows QcKS.
Import Qbhh QwW.
Import Q7c QTD.
Import QT Qaq Qap Qat QgJ QcKY Qdl Qas Qgp QaF Qbu QhV QJ Qab QiV Qi4 QN QG QoX.
Import SiteTracker.
Import QY.
Import Qfb QcKW Qdfj QKE Qut QgD Qdfk QWE QaU QuF.
Open Scope N_scope.
Open Scope hol_string_scope.
Import ListNotations.
Local Opaque evaluate Yi guestAst.
  Local Abbreviation code:=panSem.code.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Local Abbreviation storeb:=(Yh guestFn_op_sstore).
Local Abbreviation putb:=(Yh guestFn_set_storage).
Definition YlQn(p:prog 64):bool:=Yj2 p putb.
Definition YlQo:list funname:=Eval vm_compute in Nat.iter 24 more_users[strlit "set_storage"].
Definition YlQp f:=negb(in_list YlQo f).
Definition Y6e(f:funname):bool:=bool_decide(f=strlit "set_storage").
Example put_closed:forallb(YaD YlQn YlQp)(functions guestAst)=true.
Proof. vm_compute;reflexivity. Qed.
Example put_scopes:YlQn putb=true/\YJ1 putb=true/\excludes_site YlQn(fun f=>Y6e f||YlQp f)storeb=true.
Proof. vm_compute;repeat split;reflexivity. Qed.
Definition YlQq {F} root(s:state 64 F):Prop:=forall e,reached root s putb e ->Yod putb e.
Local Example put_shape:exists r,putb=DecCall(strlit "a")One(strlit "get_account_optional")[Var Local(strlit "addr")]r/\excludes_site read_mark read_safe r=true.
Proof. eexists;split;vm_compute;reflexivity. Qed.
Local Example read_declared:FLOOKUP Yi(strlit "get_account_optional")=Some([(strlit "addr",One)],(Yh guestFn_get_account_optional,One)).
Proof. vm_compute;reflexivity. Qed.
Theorem put_ready {F}(e:state 64 F):code e=Yi ->YlIE e ->Yod putb e.
Proof.
intros C R;destruct put_shape as(r&E&X);rewrite E.
refine(YlIK _ _ _ _ _ r e C read_declared X _(fun z Cz Rz=>YlIL z Cz Rz)R);rewrite<-E;vm_compute;reflexivity.
Qed.
Theorem put_body_ready {F}(h:state 64 F):code h=Yi -> (forall site args y p ls rt,lreach storeb h site y ->YJ site(strlit "set_storage")args ->QJ.entry_call y(strlit "set_storage")args p ls rt ->p=putb/\YlIE(set_locals ls(dec_clock y))) ->YlQq storeb h.
Proof.
intros C Sites e At;destruct put_scopes as(K1&K2&K3).
destruct(Yh9 YlQn Y6e YlQp put_closed storeb h _ e C K3 At K1)as(f&c&x&args&p&ls&rt&N&L&Here&En&In).
unfold Y6e in N;apply bool_decide_spec in N;subst f.
destruct(Sites c args x p ls rt L Here En)as(-> &R).
assert(Cx:code(set_locals ls(dec_clock x))=Yi)by exact(Ygh _ _ _ x C(Y8 _ _ _ _ L)).
pose proof(Yor putb(set_locals ls(dec_clock x))e K2 K1 Cx In)as ->.
exact(put_ready _ Cx R).
Qed.
Theorem put_covered:covered_starts(fun _ _ s0 r=>Yfi 3 s0 r ->forall head x s h,opcode_place(set_clock r s0)head x s h storeb 85 ->YlQq storeb h).
Proof.
unfold opcode_place.
refine(Ya8 _ _ _(Yab _ _ covered_ground_holds YmJ)).
intros input ctxt s0 r((D&C0&_&U&Pw&_) &Targets)E head x s h(Hd&Open&Pre&On&Late&Site&Begin&_&Hit&Eq).
destruct(Targets head x Hd Open Pre On Late)as(bs&pl&rows&n&bo&arr&tx&log&buf&msg&fence&first&floor&O&Tg).
pose proof(YaP _ _ _ _ Site)as Cut.
assert(Hcode:1<=clock(snd(evaluate(Yz,s)))).
{ destruct E as(res&t&Run&_&Lt);rewrite Run in Cut;cbn[snd]in Cut;lia. }
refine(put_body_ready h _ _);[exact(Ygh _ _ _ h(Ygh _ _ _ s C0 Site)Hit)|].
exact(YlP7 input ctxt s0 r x s h bs pl rows n bo arr tx log buf msg fence first floor D U Pw Hcode Tg O Site Begin Hit Eq).
Qed.
Theorem YlQr:covered_starts(fun _ _ s0 k=>Yfi 3 s0 k ->forall h,reached QG.entry_call(set_clock k s0)YR h ->forall z,reached YR h storeb z ->YlQq storeb z).
Proof.
refine(Ya8 _ _ _(Yab _ _ covered_ground_holds(Yab _ _ stopped_rounds put_covered))).
intros input ctxt s0 r((D&C0&_) &Stopped&Codes)E h At z Rz.
set(start:=set_clock r s0)in*.
destruct(Yrc start h C0 At)as(head&x&Hd&Pre&On&Eh).
assert(Ch:code h=Yi)by exact(Ygh start _ _ h C0 At).
assert(Late:2<=clock x).
{ pose proof(late_start _ _ _(late_everywhere 3 s0 r E _ h At))as L;rewrite Eh in L;change(3<=clock x-1)in L;lia. }
pose proof store_check as Ck;cbv zeta beta in Ck;set(f:=strlit "op_sstore")in*;set(k:=85)in*;change storeb with(bodyof f)in*.
repeat rewrite andb_true_iff in Ck;destruct Ck as((((((Ck&Th) &Ex) &F1) &F2) &F3) &F4).
destruct(YmO[f](YlQ f)(YmW f)Th YR h _ z Ch Ex Rz F4)as(g&c&y&args&b&ls&rt&N&Ac&Here&En&In).
assert(g=f)as ->.
{ unfold named in N;cbn[existsb]in N;apply orb_true_iff in N as[N|N];[apply bool_decide_spec in N;exact N|discriminate N]. }
assert(Cy:code y=Yi)by exact(Ygh h _ _ y Ch Ac).
pose proof(entry_code y f args b ls rt Cy En)as ->.
pose proof(proj2(YmM _(bodyof f)(set_locals ls(dec_clock y))(bodyof f)z F1 F2 F3 Cy In(Ysw _ _ F4)))as ->.
destruct(opcode_from_round f k h y c args(bodyof f)ls rt Ck Ch Ac Here En)as(pc&Site&Stop&Fetch&Hit&Eq).
refine(Codes E head x _ _ _).
split;[exact Hd|split].
{ intro Done;refine(stopped_no_dispatch head h Done _ Stop);rewrite Eh,(Stopped head x Hd Done Pre On Late);reflexivity. }
split;[exact Pre|split;[exact On|split;[exact Late|split;[exact(reached_trans _ _ _ _ _ _ At Site)|split;[|split;[exact Fetch|split;[exact Hit|exact Eq]]]]]]].
rewrite Eh;reflexivity.
Qed.
End QdhH.
Module QdhI.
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
Import Qgr Qay QN QT QJ QbY QwD QpE Qhj Qa3 QaH.
Import FrameIterationWork Qsy Qa2 Qem.
Import Qfl QaP QbM.
Import Qwb QJ.
Import QjS QlB QeC FrameIterationWork.
Import Qhf Qkw Qcg.
Import words.
Import lemmas.
Import asm.
Import Ast.
Import Qbe QT Qap QN Qay Qa7 Qum QbM Qab.
Import Qds Qfo Qcg QF2 QdbT QpU.
Import QI1.
Import panSem.
Import panProps.
Import QT QN QbM Qay.
Import extra.
Import SourceSemantics.
Import list.
Import Qsx QoT Qhj Qem QJ QeQ Qg2 QaP Qm0.
Import Classical.
Import Qcg QAf.
Import List.
Import words alignment.
Import QaP QeQ Qay QbM QT QN Qds QeC Qm0 QGO QFy Qhc QGt Qfo Qcg Qvu QJ.
Import alist.
Import Qhf.
Import QpU QiA QhD Qgp Qcs QzL Qap QaX Qbp Qbu Qab.
Import Qjc SiteTracker.
Import Basic.
Import Qem QeN.
Import finite_map alist.
Import alignment.
Import option.
Import SourceAllocation.
Import list rich_list.
Import Qjv QBv Qwa QT Qkz QeG Qa3 QaQ QdH QFO QAv QfW Qee.
Import Lia.
Import pan_commonProps.
Import Ast HostMemory GasLimit.
Import QmN.
Import Challenge NatE Observations SourceSemantics SubmissionModel.
Import Qgr QeW QcJ QN QaH Qay.
Import QJ FrameIterationWork.
Import QaP Qzk Qfl Qa2 QjS Qdx Qcg QlB.
Import QGP QeW QKA QdbT.
Import QKB Qt1 Qhc QmY.
Import Base.
Import QN QT Qds QeC Qhc Qfo QmY Qkw QnR Qrl Qqj.
Import Lia List.
Import Qds QA0 QCE QrN QDr Qrl QnR Qqj QBr Qt1 QiA QlQ QdcA.
Import QdcB.
Import QdcA QT3 QUT QWv QWP.
Import QiA QlQ QyD.
Import QdbT QdcI QlM QnC QM3.
Import Qay QbM QN QT QaP Qf0 QJ Qds Qhc QmY Qkw QjS Qfl Qcg Qvu Qhf Qfo QeC.
Import FrameIterationWork Qab.
Import QlB Qdgt.
Import QyD QdcI Qdh5 QlQ QdcQ.
Import Qdfi QdcQ QdhG QdhH QWE.
Open Scope N_scope.
Open Scope hol_string_scope.
Import ListNotations.
  Local Abbreviation wskb:=(Yh guestFn_warm_storage_key).
Local Abbreviation recb:=(Yh guestFn_record_pre_state_read).
Local Abbreviation origb:=(Yh guestFn_get_storage_original).
Local Abbreviation storeb:=(Yh guestFn_op_sstore).
Local Abbreviation putb:=(Yh guestFn_set_storage).
Definition account_ready_row:YbJ:=(gao,([top],ready_fee)).
Definition put_row:YbJ:=Eval vm_compute in(strlit "set_storage",([top;top;top],sub_fee(strlit "set_storage") [top;top;top] (with_rows[account_ready_row]))).
Definition put_store_row:YbJ:=Eval vm_compute in(strlit "op_sstore",([],sub_fee(strlit "op_sstore") [] (with_rows[key_row;orig_row;put_row]))).
Print put_row. Print put_store_row.
Local Opaque evaluate Yi guestAst source_work fixed fixed_rows sharp_rows known YbL walk awalk lwalk fold_live op_rows op_loops Yel YfW grow low_base low_mid low_high few_paid YmN.
End QdhI.
