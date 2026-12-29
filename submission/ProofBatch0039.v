From Candidate Require Import ProofBatch0000 ProofBatch0007 ProofBatch0012 ProofBatch0023 ProofBatch0025 ProofBatch0021 ProofBatch0026 ProofBatch0013 ProofBatch0002 ProofBatch0035 ProofBatch0003 ProofBatch0022 ProofBatch0036 ProofBatch0001 ProofBatch0006 ProofBatch0005 ProofBatch0029 ProofBatch0028 ProofBatch0014 ProofBatch0037 ProofBatch0032 ProofBatch0004 ProofBatch0018 ProofBatch0010 ProofBatch0011 ProofBatch0038 ProofBatch0009 ProofBatch0034 ProofBatch0024 ProofBatch0008 ProofBatch0030 ProofBatch0031 ProofBatch0033 ProofBatch0020 ProofBatch0027.
From Galette Require Base Classical.
From Galette.HOL.src.n_bit Require words alignment.
From Galette.HOL.src.finite_maps Require finite_map alist.
From Galette.HOL.src.string Require string.
From Galette.cakeml.basis.pure Require mlstring.
From Galette.cakeml.pancake Require panLang.
From Galette.cakeml.pancake.semantics Require panSem panProps.
From InitE.Guest Require Ast HostMemory.
From Galette.cakeml.compiler.encoders.asm Require asm.
From InitE.InitE Require Parameters SourceSemantics.
From Galette.HOL.src.n_bit.words Require lemmas.
From Galette.cakeml.semantics.ffi Require ffi.
From Galette.HOL.src.list.src Require list.
From Galette.HOL.src.list.src.list Require extra.
From Galette.cakeml.compiler.backend.proofs Require stack_removeProof.
From Galette.HOL.src.coretypes Require option.

Module QiO.
Import Base Classical.
Import words.
Import finite_map alist.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ Qaf Qax Qao Qck Qb7 QaL QdO QG Qam Qag.
Open Scope N_scope.
Import asm.
Import panLang.
Import QcP QgH Qaf QU QgN QaT Qfa Qc5 QaN QcI QlR QcS Qa7 Qdn QaY QaP QY Qba Qaw Qa6 Qfk Qav Qae Qhq Qag Qm2 Qoz Qak QZ Qbc QQ QoJ Qbv QbD.
Import Parameters.
Import lemmas.
Import QmI Qdt QdU QaK Qi1 Qdi QaG Qdd QeB QmJ QkH Qfl Qqw Qpy QlJ Qdy Qfo QiS Qe6 QaB Qdo QaS Qa3 Qgh QbK QaZ QDP Qg7 QAq Qiw QrC Qo9 Qbr Qch QFD Qbi QzF QCf Qy5 Qea Qbx QDl QBG Qfk QbX Qbu QD9 Qzr Qmd QcI QD2 Qaa QbC Qbf Qay QcN Qgf QhN Qqr QpF QBa QeT QfK Qg0 Qlt Qdj Qad Qys Qxy Qsp QaH.
Import alignment.
Import QsS Qah QbU QfB Qwd Qdl.
Local Opaque Yi guestAst evaluate.
Import Qp8 QcK QqZ Qq2 Qcb QaS Qgh ProtectedGlobal Qdo.
Import QaCo QjX Qvt Qyi QaCp Qft Ql3 QcY Qdx QcG QiY Qcv Qax Qau QbJ Qys Qab QaCq QLq Q1V.
Local Opaque Yi guestAst evaluate.
Import QvE QyH QaCo Ql3 Qdx QcG QbN Qlm Qcs Qqh QaM Qla Qgq QaS.
Definition Ybdz:=Seq panLang.Skip(Seq warm_sender Y37).
Definition Ybe0(p:prog 64):=match p with
|Call _ f[Var Local k;panLang.Load _ _;Const _]=>bool_decide(f=strlit "htab_set")&&bool_decide(k=strlit "aa")
|_=>false end.
Import QlA.
Definition Ybe1:=match Yh guestFn_htab_new with DecCall _ _ _ _ q=>q|_=>panLang.Skip end.
Example table_floor_checks:arena_check Ybca Ybe1=true/\
Yh guestFn_htab_new=DecCall(strlit "t")One(strlit "alloc")[Const(n2w 88)]Ybe1/\
YjS[]Ybdz=true/\YhI Ybdz=true/\
excludes_site YlQ YDY Ybdz=true/\
forallb(YaG Ybe0 writer_family)(functions guestAst)=true/\Ybe0(Y4j access_key)=true.
Proof. vm_compute;repeat split;reflexivity. Qed.
Definition Ybe2(p:prog 64):=match p with Seq(Assign Local _ _) (Seq(While _(Seq call _))_) =>Ybe0 call|_=>false end.
Definition Ybe3:=[seq_second;seq_second;seq_second;seq_second;seq_second].
Example access_entry_checks:unique_route(binding_tail::Ybe3)Ybe2 Ybcf YPY/\
slot_route(strlit "aa")Ybe3 Ybdz=true.
Proof. vm_compute;repeat split;reflexivity. Qed.
Lemma Ybe4 {F}(s t:state 64 F)tab ret:mapped s ->Yo s tab ->w2n tab<=w2n Yz ->
evaluate(Yh guestFn_htab_new,s)=(Some(panSem.Return ret),t) ->YaJ(w2n tab+88)(globals t).
Proof.
intros M Hp Lim Run;destruct table_floor_checks as(Checked&Shape&_);rewrite Shape in Run.
destruct(Ya8 _ _ _ _ _ _ _ _ Run)as(vs&pc&ls&sh&val&z&fin&Args&Lookup&Body&Tail& ->).
cbn[extra.OPT_MMAP eval]in Args;injection Args as<-.
rewrite(proj1 M)in Lookup;destruct(Yd1 _ _ _ _ _ _ _ _ Yew Lookup)as(n&Ns&Word& ->);injection Ns as Eq;subst n.
lazymatch type of Body with evaluate(_,?st)=_=>set(en:=st)in Body end.
destruct(YdT en z(n2w 88)val(proj1 M)Word Body)as(p&Ptr&Room&Fit&_&_&Gl).
change(Yo s p)in Ptr;unfold Yo in Hp,Ptr;rewrite Hp in Ptr;injection Ptr as<-.
specialize(Room Lim);change(w2n tab+88<=w2n(Yab tab(n2w 88)))in Room.
assert(Floor:YaJ(w2n tab+88)(globals z)).
{ exists(Yab tab(n2w 88));split;[rewrite Gl,FLOOKUP_UPDATE;reflexivity|lia]. }
lazymatch type of Tail with evaluate(_,?st)=_=>exact(YpB _(YsE _)_(Ybcb _)_ Checked st fin _(YQ _ _ _ _ Body M)Floor Tail Logic.I)end.
Qed.
Theorem Ybe5 {F}(start s:state 64 F)tab:mapped start ->base_addr start=n2w sourceBase ->
reached QG.entry_call start YPY s ->Ya s(strlit "aa")tab ->
forall t,reached YPY s(Y4j access_key)t ->YaJ(w2n tab+88)(globals t).
Proof.
intros M Base Site Aa t At;destruct access_entry_checks as(Route&Slot).
destruct(YeF _ _ _ _ start s Route(proj1 M)Site)as(u&Before&Steps).
pose proof(path_mapped _ _ _ _ M Before)as Mu;pose proof(proj1 Mu)as C.
destruct(YbdU start u M Base Before)as(base&Ptr&hp&Hp&Low&Fit).
rewrite(proj2 address_constructor_syntax)in Steps;destruct Steps as(q&v& [= <-] &Edge&Rest).
destruct(Yl4 _ _ _ _ _ _ _ _ u v Route C Edge)as(pc&ls&rt&val&z& (vs&A&L&Tick) &B& ->).
cbn[extra.OPT_MMAP eval]in A;injection A as<-.
assert(Fn:FLOOKUP Yi(strlit "htab_new")=Some([(strlit "key_len",One);(strlit "cap",One)],(Yh guestFn_htab_new,One)))by(vm_compute;reflexivity).
unfold lookup_code in L;rewrite C,Fn in L;destruct(_&&_)%bool in L;[|discriminate L].
injection L as BP LS RT;subst pc ls rt.
lazymatch type of B with evaluate(_,?st)=_=>set(en:=st)in B end.
destruct(YaaG en z hp(n2w 20)(n2w 64)val C Hp Fit eq_refl eq_refl ltac:(vm_compute;reflexivity)B)as(-> &_).
lazymatch type of Rest with follows_route _ _ ?st _ _=>set(installed:=st)in*end.
assert(Ci:code installed=Yi)by(exact(eq_trans(evaluate_code_invariant _ _ _ _ B)C)).
change(follows_route Ybe3 Ybdz installed YPY s)in Rest.
pose proof(Yl6 Ybe3 Ybe2 Ybdz YPY(strlit "aa")installed s(proj2 Route)Slot Ci Rest)as Eq.
unfold Ya in Aa;rewrite Aa in Eq;change(Some(ValWord tab)=Some(ValWord hp))in Eq;injection Eq as<-.
pose proof(Ybe4 en z tab _ Mu Hp Fit B)as Floor.
destruct table_floor_checks as(_&_&Marks&Pure&NoMem&Table&Mark).
destruct output_floor_checks as(_&Closed&_).
assert(Next:reached Ybdz installed(Y4j access_key)t)by(exact(Yn _ _ _ _ _ _(YdO _ _ _ _ _ Rest)At)).
refine(Ym9 Ybdz installed(w2n tab+88)Ci _ Ybe0 Table Marks Pure Floor _ _ Next Mark).
intros p st args Path Here;pose proof(YaT _ _ Closed _ _ _ _ Ci NoMem Path)as Absent.
destruct p;cbn[YN]in Here;try contradiction;destruct Here as[->_];discriminate Absent.
Qed.
End QiO.

Module QaCu.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem.
Import Qae Qaw QN QU.
Open Scope N_scope.
Import panLang.
Import QeS QnF QaZ Qim QbJ Qdo QbK QQ QT Qgh QaD QlM Qh6 Qj9 Qna QiQ QJ Qnj Qh1 QnC QlY Qk9 Qli Qei Qat QbW.
Local Opaque evaluate.
Import Qip Qay QeJ.
Import Ast.
Import QdU Qhu Qm3.
Import lemmas.
Import QaP.
Import alist.
Import panProps.
Import QbL Qk7 QoE Qnb QaK QfR Qdl.
Import asm.
Import QnD Qak QaG Qap Qbc QpE Qp9 QfI Qa0 Qa1 Qj9 QdY QcX Ql8 Qag Qjm Qa6 QZ Qfu Qo5 QoZ Qn3.
Import Parameters.
Import Qoj QpY QpX QqI Qp0 Qp6.
Local Opaque Yi.
Import Qpr Qp2 QjG Qqq.
Local Opaque Yi.
Import Qpg ProtectedGlobal QmB Qfw Qa3.
Import Qp5 Qpi Qjr QnG Qot QpZ Qo1 QaN QlX QoD Qav Qrl Qo7 Qrd QrD QrE QrO Qqz Qoc.
Import alignment.
Import Qa9E Qa9G QaO Qex Qa8p.
Import HostMemory.
Import SourceSemantics.
Import Qws Qa8x Qa8w Qa8o QB7.
Definition Ybe6(p:word64)(size:N)(q:word64)(len:N):Prop:=
w2n p+size<=w2n q \/w2n q+len<=w2n p.
Definition after_workspace(st pad p:word64):Prop:=
w2n st+200<=w2n p/\w2n pad+136<=w2n p.
Theorem Ybe7 {F} (s:state 64 F)node hp st pad:
let child:=Ynf(memory s)node in let len:=length_at(memory s)node in
let value:=theWord(memory s(node+n2w 160)%w)in let vlen:=theWord(memory s(node+n2w 168)%w)in
let ptr:=byte_align value in
mapped s ->sourceBase<=w2n node ->aligned 3 node ->w2n node+176<=w2n hp ->w2n hp<=w2n Yz ->
aligned 3 st ->aligned 3 pad ->after_workspace st pad node ->memory s node=panSem.Word(n2w 3) ->
w2n vlen<=heapEnd ->
((n2w 0<+vlen)%w=true ->memaddrs s ptr/\w2n ptr+8<=w2n hp/\after_workspace st pad ptr/\Ybe6 ptr 8 node 176) ->
(forall i,i<16 ->child i<>n2w 0 ->w2n(child i)+32<=w2n hp/\after_workspace st pad(child i) /\Ybe6(child i)32 node 176) ->
(forall i,i<16 ->YWm(child i)(tag_at(memory s)node i)(len i) ->
ordinaryDomain(child i+n2w 16)%w/\w2n(len i)<=heapEnd/\
(forall j,j<16 ->child j<>n2w 0 ->child i=child j \/Ybe6(child i)32(child j)32) /\
((n2w 0<+vlen)%w=true ->Ybe6 ptr 8(child i)32)) ->
YbKC s node hp st pad.
Proof.
intros child len value vlen ptr(_&D)Base Al Room Lim As Ap Ws Kind VL Value Children Digest.
pose proof(w2n_lt hp)as Bound;destruct Ws as(St&Pad).
assert(A:forall i,i<=168 ->w2n(node+n2w i)%w=w2n node+i)by(intros;apply Yq;lia).
assert(Addr:forall i,i<=168 ->i mod 8=0 ->ordinaryDomain(node+n2w i)%w).
{ intros i I Mod;apply Y7f;try(rewrite A by lia);try(change(w2n Yz)with scratchStart in Lim;lia).
apply aligned_iff;rewrite A by lia;apply aligned_iff in Al;change(w2n node mod 8=0)in Al;change((w2n node+i)mod 8=0);lia. }
set(tag:=tag_at(memory s)node).
set(frame:=YbJa(memory s)node child tag value vlen).
set(low:=fun a=>YbJY node child tag a \/YbJW node value vlen a).
assert(Cases:forall a,low a ->(w2n node+32<=w2n a<=w2n node+168) \/
(exists i,i<16/\child i<>n2w 0/\w2n(child i)<=w2n a<=w2n(child i)+16) \/
((n2w 0<+vlen)%w=true/\a=ptr)).
{ intros a[(i&I& [->|[Non[->|[_ ->]]]])|[[<-|[<-|[]]]|[Pos ->]]].
- left;unfold slot_address;rewrite A by lia;lia.
- right;left;exists i;repeat split;auto;lia.
- right;left;exists i;destruct(Children i I Non)as(CS&_);rewrite Yq by lia;repeat split;auto;lia.
- left;rewrite A by lia;lia.
- left;rewrite A by lia;lia.
- auto. }
assert(Protected:forall a,low a ->w2n a+8<=w2n hp/\after_workspace st pad a/\
(w2n a<w2n node \/w2n node+32<=w2n a)).
{ intros a Live;destruct(Cases a Live)as[Within|[(i&I&Non&CR)|(Pos& ->)]].
- unfold after_workspace;repeat split;lia.
- destruct(Children i I Non)as(CS& (S&P) &Apart);unfold Ybe6 in Apart;unfold after_workspace;repeat split;lia.
- destruct(Value Pos)as(_&VS& (S&P) &Apart);unfold Ybe6 in Apart;unfold after_workspace;repeat split;lia. }
assert(Safe:forall a,cells frame a ->(w2n a<w2n node \/w2n node+32<=w2n a) /\after_workspace st pad a).
{ intros a[M|[V|High]];[specialize(Protected a(or_introl M))|specialize(Protected a(or_intror V))|];unfold after_workspace in*;intuition lia. }
unfold YbKC;fold child tag len value vlen frame.
split;[exact Kind|split;[rewrite D;apply Addr;lia|split;[rewrite D;apply Addr;lia|]]].
split;[intros Pos;exact(proj1(Value Pos))|split;[exact VL|split;[intros a R;exact(proj1(Protected a R))|]]].
split;[intro H;specialize(Safe _ H);rewrite A in Safe by lia;lia|].
split;[intro H;specialize(Safe _ H);rewrite A in Safe by lia;lia|].
split;[intros i I;unfold slot_address;apply Addr;lia|split;[exact As|split;[exact Ap|split;[lia|split;[lia|]]]]].
split;[intros a H[X Y];destruct(Safe _ H)as(_&S&P);lia|split;[intros a H[X Y];destruct(Safe _ H)as(_&S&P);lia|]].
intros i I Need;destruct(Digest i I Need)as(Dom&Size&Distinct&ValueApart).
destruct(Children i I(proj1 Need))as(CS&_&Apart);unfold Ybe6 in Apart.
split;[exact Dom|split;[change heapEnd with 33806089704 in Size;change(dimword 64)with 18446744073709551616;lia|]].
set(a:=(child i+n2w 24)%w);assert(Loc:w2n a=w2n(child i)+24)by(unfold a;apply Yq;lia).
intros[M|[V|High]];[pose proof(Cases a(or_introl M))as R|pose proof(Cases a(or_intror V))as R|lia];
destruct R as[Own|[(j&J&Non&Site)|(Pos&Eq)]];try lia;
first[destruct(Distinct j J Non)as[E|Disj];[rewrite E in Loc;lia|unfold Ybe6 in Disj;lia]|
specialize(ValueApart Pos);unfold Ybe6 in ValueApart;subst a;rewrite<-Eq in ValueApart;lia].
Qed.
End QaCu.

Module Qql.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem.
Import Qae Qaw QN QU.
Open Scope N_scope.
Import panLang.
Import QeS QnF QaZ Qim QbJ Qdo QbK QQ QT Qgh QaD QlM Qh6 Qj9 Qna QiQ QJ Qnj Qh1 QnC QlY Qk9 Qli Qei Qat QbW.
Local Opaque evaluate.
Import Qip Qay QeJ.
Import Ast.
Import QdU Qhu Qm3.
Import lemmas.
Import QaP.
Import alist.
Import panProps.
Import QbL Qk7 QoE Qnb QaK QfR Qdl.
Import asm.
Import QnD Qak QaG Qap Qbc QpE Qp9 QfI Qa0 Qa1 Qj9 QdY QcX Ql8 Qag Qjm Qa6 QZ Qfu Qo5 QoZ Qn3.
Import Parameters.
Import Qoj QpY QpX QqI Qp0 Qp6.
Local Opaque Yi.
Import Qpr Qp2 QjG Qqq.
Local Opaque Yi.
Import Qpg ProtectedGlobal QmB Qfw Qa3.
Import Qp5 Qpi Qjr QnG Qot QpZ Qo1 QaN QlX QoD Qav Qrl Qo7 Qrd QrD QrE QrO Qqz Qoc Qax Qbl Qan Qj2 Qcb QjX QmN QG QcT Qaj Qau.
Definition YJe f:=List.existsb(fun k=>bool_decide(f=k))(map strlit["mem_init";"sha256_init";"keccak_init";"alloc";"trap_with"]).
Definition Ybe8(p:prog 64):=match p with
|DecCall k _ f _ _=>bool_decide(k=strlit "mark") &&bool_decide(f=strlit "scratch_mark") ||bool_decide(k=strlit "nd") &&bool_decide(f=strlit "alloc")
|Dec k _ _ _=>bool_decide(k=strlit "k")
|If(Cmp _(Var Local k)_)_ _=>bool_decide(k=strlit "found")
|_=>false end.
Example early_trie_exclusion:forallb(YaG Ybe8 YJe)(functions guestAst)=true.
Proof. vm_compute;reflexivity. Qed.
Lemma Ybe9 {F} a b(s dest:state 64 F)p:
code s=Yi ->excludes_site Ybe8 YJe a=true ->Ybe8 p=true ->
reached(Seq a b)s p dest ->exists u,evaluate(a,s)=(None,u) /\reached b u p dest.
Proof.
intros C Early Mark Visit;destruct(Ya2 _ _ _ _ Visit)as[(<- & <-)|(q&t&Edge&Tail)];[discriminate|].
inversion Edge;subst.
- pose proof(YaT _ _ early_trie_exclusion _ _ _ _ C Early Tail);congruence.
- eauto.
Qed.
Theorem YbeA {F} (s u:state 64 F)p:mapped s ->base_addr s=n2w sourceBase ->
Ybe8 p=true ->reached QG.entry_call s p u ->
Yb4 u Yc8 Yc7 YG.
Proof.
intros M Base Mark Path;destruct(Ya2 _ _ _ _ Path)as[(<- & <-)|(q&t&Edge&Tail)];[discriminate|].
inversion Edge;subst.
match goal with E:QJ.entry_call _ _ _ _ _ _|- _=>destruct E as(vs&Args&L&_);
unfold lookup_code in L;rewrite(proj1 M),entry_declaration in L;destruct(_&&_)%bool in L;[injection L as<- _ _|discriminate]end.
lazymatch type of Tail with reached _ ?x _ _=>change(reached(Yh guestFn_main)x p u)in Tail end.
rewrite main_scratch_prefix in Tail.
lazymatch type of Tail with reached _ ?x _ _=>set(entry:=x)in Tail end.
assert(C:code entry=Yi)by exact(proj1 M).
destruct(Ybe9 YfX _ entry u p C eq_refl Mark Tail)as(a&Mem&T1).
pose proof(evaluate_code_invariant _ _ _ _ Mem)as Ca;rewrite C in Ca.
destruct(Ybe9 Yml _ a u p Ca eq_refl Mark T1)as(b&Sha&T2).
pose proof(evaluate_code_invariant _ _ _ _ Sha)as Cb;rewrite Ca in Cb.
destruct(Ybe9 YmS _ b u p Cb eq_refl Mark T2)as(c&Sponge&T3).
exact(Y7a entry a b c M Base Mem Sha Sponge p u T3).
Qed.
Import Qa8f Qab Qa8b.


Import SourceSemantics.
Import QaCu.
Local Transparent Yi.
Local Opaque guestAst.
End Qql.

Module QuX.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem.
Import Qae Qaw QN QU.
Open Scope N_scope.
Import panLang.
Import QeS QnF QaZ Qim QbJ Qdo QbK QQ QT Qgh QaD QlM Qh6 Qj9 Qna QiQ QJ Qnj Qh1 QnC QlY Qk9 Qli Qei Qat QbW.
Local Opaque evaluate.
Import Qip Qay QeJ.
Import Ast.
Import QdU Qhu Qm3.
Import lemmas.
Import QaP.
Import alist.
Import panProps.
Import QbL Qk7 QoE Qnb QaK QfR Qdl.
Import asm.
Import QnD Qak QaG Qap Qbc QpE Qp9 QfI Qa0 Qa1 Qj9 QdY QcX Ql8 Qag Qjm Qa6 QZ Qfu Qo5 QoZ Qn3.
Import Parameters.
Import Qoj QpY QpX QqI Qp0 Qp6.
Local Opaque Yi.
Import Qpr Qp2 QjG Qqq.
Local Opaque Yi.
Import Qpg QmB Qfw Qa3 Qp5 Qpi Qjr QnG Qot QpZ Qo1 QaN QlX QoD Qav Qrl Qo7 Qrd QrD QrE QrO Qqz Qoc Qax Qbl Qan Qj2 Qcb QjX QmN QG QcT Qaj Qau QbN Qla Qlm QiY Qao QaM Qcv Qcs QfQ QfM Qsh Qbv.
Import QN QJ QbX Qaf Qbu ProtectedGlobal.
Import string.
Open Scope N_scope.


Import Qah Qcv.
Import Parameters.
Import Qcs Qqh QaM Qor QqD Qao QbN Qla Qlm Qax Qaa Qad Qae QvE QMm QiO Qft QyH QqZ.
Import alignment.
Import Qql Qan Qj2 QcT Qcb.
Section InitializedHeap.
Variable observe:prog 64->bool.
Hypothesis writers:forallb(YaG observe writer_family)(functions guestAst)=true.
Hypothesis initializers:forallb(YaG observe Yje)(functions guestAst)=true.
Hypothesis first:excludes_site observe Yje YfX=true.
Hypothesis root_off:observe QG.entry_call=false.
Hypothesis body_off:observe(Seq YfX YnD)=false.
Theorem YBN {F} (s u:state 64 F)p:mapped s ->base_addr s=n2w sourceBase ->
observe p=true ->reached QG.entry_call s p u ->Ygd u.
Proof.
intros M Base Mark Path;destruct(Ya2 _ _ _ _ Path)as[(<- & <-)|(q&t&Edge&Tail)];[congruence|].
inversion Edge;subst.
match goal with E:QJ.entry_call _ _ _ _ _ _|- _=>destruct E as(vs&Args&L&_);
unfold lookup_code in L;rewrite(proj1 M),entry_declaration in L;destruct(_&&_)%bool in L;[injection L as<- _ _|discriminate]end.
lazymatch type of Tail with reached _ ?x _ _=>change(reached(Seq YfX YnD)x p u)in Tail end.
destruct(Ya2 _ _ _ _ Tail)as[(<- & <-)|(q&t&Edge2&More)];[congruence|].
inversion Edge2;subst.
- pose proof(YaT observe Yje initializers YfX(set_locals ls(dec_clock s))p u(proj1 M)first More);congruence.
- lazymatch goal with Init:evaluate(YfX,?st)=(None,?a) |- _=>
pose proof(YxV st a M Base Init)as(hp&fp&sp& (Ptr&_) &Lo&Hi&_&_&_&Align&_);
pose proof(evaluate_invariants _ _ _ _ Init)as(_&_&_&_&BaseA&_);
assert(InitRange:Ygd a)by(exact(ex_intro _ hp(conj Ptr(conj Lo(conj Hi Align)))));
assert(C:code a=Yi)by(exact(eq_trans(evaluate_code_invariant _ _ _ _ Init)(proj1 M)));
assert(B:base_addr a=n2w sourceBase)by(exact(eq_trans BaseA Base));
assert(Rel:YTD YnD a 0)by
(apply(Yb2I YnD a C post_init_marks);intros lower Sites k sh tail inner Visit Low;
exact(YbL2 YnD a lower C B Sites InitRange post_init_heap_frame _ inner Visit eq_refl Low));
exact(Ybcu YnD a 0 C B Rel observe writers InitRange post_init_heap_frame p u More Mark(N.le_0_l _))end.
Qed.

End InitializedHeap.
End QuX.

Module QaCv.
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
Import alignment.
Import QbX Qbu Qo0 QJ Qbl.
Definition YbeB {F}(addr:word 64)(q:prog 64)(s:state 64 F):Prop:=match q with
|Store a e=>forall dst v,eval s a=Some(ValWord dst) ->eval s e=Some v ->misses_words addr dst(flatten v)
|StoreByte a _=>forall dst,eval s a=Some(ValWord dst) ->addr<>byte_align dst
|_=>True end.
Definition YLg {F} addr p(s:state 64 F):=forall q t,reached p s q t ->YbeB addr q t.
Lemma YbeC {F} addr p(s:state 64 F):YLg addr p s ->YeW p s addr.
Proof. intro Safe;split;[intros a e st dst v At;exact(Safe _ _ At dst v)|intros a e st dst At;exact(Safe _ _ At dst)]. Qed.
Lemma Y54 {F} addr p q(s:state 64 F):YLg addr p s ->
(forall u,evaluate(p,s)=(None,u) ->YLg addr q u) ->YLg addr(Seq p q)s.
Proof.
intros L R z t At;destruct(Ya2 _ _ _ _ At)as[(<- & <-)|(a&u&Step&More)];[exact Logic.I|].
inversion Step;subst;[exact(L _ _ More)|eapply R;eassumption].
Qed.
Lemma YbeD {F} addr g p q(s:state 64 F):YLg addr p s ->
YLg addr q s ->YLg addr(If g p q)s.
Proof.
intros L R z t At;destruct(Ya2 _ _ _ _ At)as[(<- & <-)|(a&u&Step&More)];[exact Logic.I|].
inversion Step;subst;match type of More with reached(if ?g then _ else _)_ _ _=>destruct g end;[exact(L _ _ More)|exact(R _ _ More)].
Qed.
Lemma YZ0 {F} addr p(s:state 64 F):YbeB addr p s ->
(forall q t,~child_run p s q t) ->YLg addr p s.
Proof. intros Safe Stop q t At;destruct(Ya2 _ _ _ _ At)as[(<- & <-)|(a&u&Step&More)];[exact Safe|exfalso;exact(Stop _ _ Step)]. Qed.
Theorem YbeE {F} d p:copy_block d p ->forall(s:state 64 F)dst x size addr,
Ya s(strlit "dst")dst ->Ya s(strlit "i")(n2w x) ->x+d<=size ->
w2n dst+size<=dimword 64 ->w2n dst+size<=w2n addr ->YLg addr p s.
Proof.
induction 1;intros s dst x size addr D X Bound Fit Beyond.
- apply YZ0;[exact Logic.I|intros q t Step;inversion Step].
- pose proof(YaXO s dst x k D X)as A.
assert(Inside:w2n dst<=w2n(dst+n2w(x+k))%w<w2n dst+size)by(rewrite Yq by lia;lia).
apply Y54.
+apply YZ0;[|destruct byte;intros q t Step;inversion Step].
destruct byte;cbn[copy_store YbeB].
*intros v V;rewrite A in V;injection V as<-;intro Eq;apply(f_equal w2n)in Eq;unfold byte_align in Eq;rewrite w2n_align in Eq;change(w2n addr=w2n(dst+n2w(x+k))%w/8*8)in Eq;lia.
*intros v val V Read;rewrite A in V;injection V as<-.
cbn[eval]in Read;destruct(eval s src)as[[[from]|fs|ty fs]|];try discriminate Read.
unfold mem_load in Read;cbn[mem_load_f]in Read;destruct(classical_dec _)in Read;try discriminate Read.
destruct(is_wf_shape(structs s)One)in Read;try discriminate Read;injection Read as<-.
split;[intro Eq;apply(f_equal w2n)in Eq;lia|exact Logic.I].
+intros u Put;assert(L:locals u=locals s).
{ destruct byte;[exact(proj1(YEE _ _ _ _ _ _ _ A Inside Put))|exact(proj1(Ybj _ _ _ _ Put))]. }
apply(IHcopy_block u dst x size addr);try assumption;unfold Ya;rewrite L;assumption.
Qed.
End QaCv.

Module Qwz.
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
Import alignment.
Import QbX Qbu Qo0 QJ Qbl QaCv.
Definition YbeF {F} dst size addr p:= @copy_prefix F dst size p/\
forall s:state 64 F,Y4O s dst size ->YLg addr p s.
Lemma YbeG {F} dst size addr full d p:
copy_block d p ->store_body p=true ->counter_effect(strlit "i")p=Some d ->
counter_effect(strlit "dst")p=Some 0 ->counter_effect(strlit "n")p=Some 0 ->
0<d ->(full=false ->d=1) ->size+d<dimword 64 ->w2n dst+size<=dimword 64 ->w2n dst+size<=w2n addr ->
@YbeF F dst size addr(While(chunk_guard(strlit "i")(strlit "n")d full)p).
Proof.
intros Shape Ordinary Step Out Len Pos Unit Fits Room Beyond;split.
{ split;[apply YaXT,Ordinary|exact(YaXR dst size full d p Shape Ordinary Step Out Len Pos Unit Fits Room)]. }
intros s(x&Bound&Cur&D);remember(size-x)as rem;revert x Heqrem s Bound Cur D.
induction rem as[rem IH]using(well_founded_induction N.lt_wf_0);intros x ->s Bound Cur D q t At.
destruct(Ya2 _ _ _ _ At)as[(<- & <-)|(a&u&Edge&More)];[exact Logic.I|].
pose proof(YYF s _ _ d full x size Cur Bound Fits Unit)as Guard.
assert(Go:forall w,eval s(chunk_guard(strlit "i")(strlit "n")d full)=Some(ValWord w) ->w<>n2w 0 ->x+d<=size).
{ intros w E NZ;rewrite Guard in E;destruct(N.leb_spec(x+d)size);[assumption|injection E as<-;contradiction]. }
inversion Edge;subst.
- eapply(YbeE d _ Shape(dec_clock s)dst x size addr D(proj1 Cur));try eassumption;eapply Go;eassumption.
- match goal with B:evaluate(p,dec_clock s)=(?r,?mid),A:?r=None \/ ?r=Some Continue|- _=>
assert(Done:evaluate(p,dec_clock s)=(None,mid))by(destruct A as[->| ->];[exact B|pose proof(Ya3b p(dec_clock s)Ordinary)as Bad;rewrite B in Bad;contradiction])end.
assert(Next:x+d<=size)by(eapply Go;eassumption).
destruct Cur as(I&Narg).
pose proof(YoX _ _ _ Step(dec_clock s)_ I)as NI;rewrite Done in NI;cbn[YuV]in NI;rewrite word_add_n2w in NI.
pose proof(YoX _ _ _ Out(dec_clock s)_ D)as ND;rewrite Done in ND;cbn[YuV]in ND;rewrite(proj1 WORD_ADD_0)in ND.
pose proof(YoX _ _ _ Len(dec_clock s)_ Narg)as NN;rewrite Done in NN;cbn[YuV]in NN;rewrite(proj1 WORD_ADD_0)in NN.
exact(IH(size-(x+d))ltac:(lia) (x+d)eq_refl u Next(conj NI NN)ND _ _ More).
Qed.
Lemma YbeH {F} dst size addr p q:@YbeF F dst size addr p -> @YbeF F dst size addr q ->
@YbeF F dst size addr(Seq p q).
Proof.
intros(P&L)(Q&R);split;[exact(YaXU _ _ _ _ P Q)|].
intros s Cur;apply Y54;[exact(L s Cur)|intros u E;exact(R u(proj1(proj2 P s u Cur E)))].
Qed.
Lemma YbeI {F} dst size addr g p:@YbeF F dst size addr p -> @YbeF F dst size addr(If g p Skip).
Proof.
intros(P&S);split;[exact(YaXV _ _ _ _ P)|].
intros s Cur;apply YbeD;[exact(S s Cur)|apply YZ0;[exact Logic.I|intros q t E;inversion E]].
Qed.
Lemma YbeJ {F} dst size addr p q:@YbeF F dst size addr p ->
(forall s:state 64 F,Y4O s dst size ->YLg addr q s) ->
forall s:state 64 F,Y4O s dst size ->YLg addr(Seq p q)s.
Proof. intros(P&L)R s Cur;apply Y54;[exact(L s Cur)|intros u E;exact(R u(proj1(proj2 P s u Cur E)))]. Qed.
Theorem YbeK {F}(s:state 64 F)dst size addr:
Ya s(strlit "dst")dst ->Ya s(strlit "n")(n2w size) ->size+32<dimword 64 ->
w2n dst+size<=w2n addr ->YeW(Yh guestFn_memcpy)s addr.
Proof.
intros D Nw Fits Beyond;assert(Room:w2n dst+size<=dimword 64)by(pose proof(w2n_lt addr);lia).
apply YbeC;intros q t At;destruct(Ya2 _ _ _ _ At)as[(<- & <-)|(p&u&Edge&More)];[exact Logic.I|].
lazymatch type of Edge with child_run ?body _ _ _=>change body with(Y3X(strlit "i")(strlit "n")YBa)in Edge end.
unfold Y3X in Edge;inversion Edge;subst.
match goal with H:eval s(Const _)=Some _|- _=>injection H as<- end.
set(en:=set_var(strlit "i")(ValWord(n2w 0))s)in*.
assert(C:Y4O en dst size)by(exists 0;split;[lia|];unfold cursor,en,Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;auto).
lazymatch type of More with reached ?cmd en _ _=>enough(Safe:forall st:state 64 F,Y4O st dst size ->YLg addr cmd st)by exact(Safe en C q t More)end.
apply(YbeJ dst size addr).
2:{ apply YbeJ;[|apply YbeJ;[|intros st _;apply YZ0;[exact Logic.I|intros q0 t0 E;inversion E]]].
all:first[apply(YbeG dst size addr true 8)|apply(YbeG dst size addr false 1)];
[cbv beta iota zeta delta[byte_block word_block wide_block last_byte YBa Y3E guestFn_memcpy body];check_copy_block|reflexivity|reflexivity|reflexivity|reflexivity|lia|discriminate||reflexivity|lia|exact Room|exact Beyond]. }
apply YbeI,YbeH.
all:first[apply(YbeG dst size addr true 32)|apply(YbeG dst size addr true 8)];
[cbv beta iota zeta delta[byte_block word_block wide_block last_byte YBa Y3E guestFn_memcpy body];check_copy_block|reflexivity|reflexivity|reflexivity|reflexivity|lia|discriminate|lia|exact Room|exact Beyond].
Qed.
End Qwz.

Module QtT.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem.
Import Qae Qaw QN QU.
Open Scope N_scope.
Import panLang.
Import QeS QnF QaZ Qim QbJ Qdo QbK QQ QT Qgh QaD QlM Qh6 Qj9 Qna QiQ QJ Qnj Qh1 QnC QlY Qk9 Qli Qei Qat QbW.
Local Opaque evaluate.
Import Qip Qay QeJ.
Import Ast.
Import QdU Qhu Qm3.
Import lemmas.
Import QaP.
Import alist.
Import panProps.
Import QbL Qk7 QoE Qnb QaK QfR Qdl.
Import asm.
Import QnD Qak QaG Qap Qbc QpE Qp9 QfI Qa0 Qa1 Qj9 QdY QcX Ql8 Qag Qjm Qa6 QZ Qfu Qo5 QoZ Qn3.
Import Parameters.
Import Qoj QpY QpX QqI Qp0 Qp6.
Local Opaque Yi.
Import Qpr Qp2 QjG Qqq.
Local Opaque Yi.
Import Qpg QmB Qfw Qa3 Qp5 Qpi Qjr QnG Qot QpZ Qo1 QaN QlX QoD Qav Qrl Qo7 Qrd QrD QrE QrO Qqz Qoc Qax Qbl Qan Qj2 Qcb QjX QmN QG QcT Qaj Qau QbN Qla Qlm QiY Qao QaM Qcv Qcs QfQ QfM Qsh Qbv.
Import QN QJ QbX Qaf Qbu ProtectedGlobal.
Import string.
Open Scope N_scope.


Import Qah Qcv.
Import Parameters.
Import Qcs Qqh QaM Qor QqD Qao QbN Qla Qlm Qax Qaa Qad Qae QvE QMm QiO Qft QyH QqZ.
Import alignment.
Import Qql Qan Qj2 QcT Qcb QuX Qf8 Qwz QbE QaT Qaw.
Import panLang.
Definition YUv(p:prog 64):=match p with DecCall k One f[Const n]_=>
bool_decide(k=strlit "daddr")&&bool_decide(f=strlit "alloc")&&bool_decide(n=n2w 24)|_=>false end.
Definition YbeL:list(exp 64):=[Var Local(strlit "daddr");Var Local(strlit "da");Const(n2w 20)].
Definition YbeM:=Call(Some(None,None))(strlit "memcpy")YbeL.
Definition YbeN(p:prog 64):=match p with Call(Some(None,None))f[Var Local k;Var Local src;Const n]=>
bool_decide(f=strlit "memcpy")&&bool_decide(k=strlit "daddr")&&bool_decide(src=strlit "da")&&bool_decide(n=n2w 20)|_=>false end.
Definition Ykm:=match List.hd Skip(collect_sites YUv YaI)with DecCall _ _ _ _(Seq _ tail)=>tail|_=>Skip end.
Definition YbeO:=Seq YbeM Ykm.
Definition Yy3:=DecCall(strlit "daddr")One(strlit "alloc")[Const(n2w 24)]YbeO.
Definition YbeP(p:prog 64):=match p with Seq c _=>YbeN c|_=>false end.
Example dispatch_copy_parents:YpH YbeN YbeO/\YpH YbeP Yy3.
Proof. vm_compute;repeat split;reflexivity. Qed.
Example dispatch_alloc_writer_excludes:forallb(YaG YUv writer_family)(functions guestAst)=true.
Proof. vm_compute;reflexivity. Qed.
Example dispatch_alloc_init_excludes:forallb(YaG YUv Yje)(functions guestAst)=true.
Proof. vm_compute;reflexivity. Qed.
Local Opaque Ykm.
Lemma YbeQ {F}(start s:state 64 F):mapped start ->base_addr start=n2w sourceBase ->
reached QG.entry_call start YbeM s ->exists dst,Ya s(strlit "daddr")dst/\w2n dst+24<=scratchStart.
Proof.
intros M Base At;pose proof(proj1 M)as C.
destruct(Yki _ _ _ _ _(proj1 dispatch_copy_parents)C At eq_refl)as(mid&Visit&Edge).
change(child_run(Seq YbeM Ykm)mid YbeM s)in Edge;inversion Edge;subst.
destruct(Yki _ _ _ _ _(proj2 dispatch_copy_parents)C Visit eq_refl)as(en&Alloc&Step).
pose proof(YBN YUv dispatch_alloc_writer_excludes dispatch_alloc_init_excludes
eq_refl eq_refl eq_refl start en Yy3 M Base eq_refl Alloc)as(hp&Pointer&Lo&Hi&Align).
unfold Yy3 in Step;inversion Step;subst;
match goal with E:QJ.entry_call _ _ _ _ _ _|- _=>destruct E as(vs&A&L&_);injection A as<- end.
all:unfold lookup_code in L;rewrite(YP _ _ C _ _ Alloc),Yew in L;destruct(_&&_)%bool in L;try discriminate L.
injection L as BodyEq LocEq ShEq;subst.
match goal with H:evaluate(_,?st)=(Some(panSem.Return ?v),?z) |- _=>
destruct(YdT st z(n2w 24)v(YP _ _ C _ _ Alloc)eq_refl H)as(dst&Old&Space&End& -> &_)end.
change(FLOOKUP(globals en)(strlit "heap_ptr")=Some(ValWord dst))in Old;rewrite Pointer in Old;injection Old as<-.
exists hp;split;[unfold Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity|].
specialize(Space Hi);change(w2n(n2w 24:word 64))with 24 in Space;change(w2n Yz)with scratchStart in End;lia.
Qed.
Theorem YbeR {F}(start s:state 64 F)b ls rt addr:
mapped start ->base_addr start=n2w sourceBase ->reached QG.entry_call start YbeM s ->
QJ.entry_call s(strlit "memcpy")YbeL b ls rt ->scratchStart<=w2n addr ->
YeW b(set_locals ls(dec_clock s))addr.
Proof.
intros M Base At(vs&A&L&Tick)Floor;destruct(YbeQ start s M Base At)as(dst&D&Bound).
cbn[YbeL extra.OPT_MMAP eval]in A;rewrite D in A;destruct(FLOOKUP(locals s)(strlit "da"))as[v|]in A;[injection A as<-|discriminate A].
assert(Fn:FLOOKUP Yi(strlit "memcpy")=Some([(strlit "dst",One);(strlit "src",One);(strlit "n",One)],(Yh guestFn_memcpy,One)))by(vm_compute;reflexivity).
unfold lookup_code in L;rewrite(YP _ _(proj1 M)_ _ At),Fn in L;destruct(_&&_)%bool in L;[injection L as<- <- <-|discriminate L].
apply(YbeK _ dst 20 addr);try reflexivity;lia.
Qed.
End QtT.

Module QI3.
Import Base Classical.
Import words.
Import string.
Import finite_map.
Import mlstring.
Import panLang.
Import panSem.
Import Ast.
Import QN QJ Qaf QaP Qax Qbl Qbx Qao QbX QT.
Import alignment.
Import Q0D Qaa Qam.
Import finite_map.
Section CallTree.
Variable boundary:funname->bool.
Fixpoint bounded_writers(n:nat)(f:funname):bool:=
if boundary f then true else match n with
|O=>false
|S k=>match FLOOKUP Yi f with
|Some(_,(body,_))=>YbRE(fun _ _=>false)(fun _ _=>false)(bounded_writers k)body
|None=>false end end.
Context {F:Type}(root:prog 64)(start:state 64 F)(addr:word 64).
Hypothesis Code:code start=Yi.
Hypothesis Store:forall site s f args b ls rt,reached root start site s ->YN site f args ->
boundary f=true ->QJ.entry_call s f args b ls rt ->YeW b(set_locals ls(dec_clock s))addr.
Local Opaque Yi guestAst.
Theorem YbeS n:forall site s f args b ls rt,reached root start site s ->YN site f args ->
bounded_writers n f=true ->QJ.entry_call s f args b ls rt ->YeW b(set_locals ls(dec_clock s))addr.
Proof.
induction n as[|n IH];intros site s f args b ls rt At Here Check Enter;cbn[bounded_writers]in Check;
destruct(boundary f)eqn:Bound.
- exact(Store _ _ _ _ _ _ _ At Here Bound Enter).
- discriminate Check.
- exact(Store _ _ _ _ _ _ _ At Here Bound Enter).
-
destruct(FLOOKUP Yi f)as[[ps[body sh]]|]eqn:D in Check;[|discriminate].
pose proof(YP _ _ Code _ _ At)as Cs.
pose proof Enter as(vs&A&Lookup&Tick).
pose proof(Yai _ _ _ _ _ _ _ _ _ Cs D Lookup)as ->.
assert(Inside:reached root start body(set_locals ls(dec_clock s))).
{ eapply reached_child;[exact At|];destruct site;cbn[YN]in Here;try contradiction;destruct Here as[-> ->];
first[eapply(called_run _ _ _ _ _ ls rt)|eapply(bound_run _ _ _ _ _ _ _ ls rt)];exact Enter. }
apply(YbRF(fun _ _=>false)(fun _ _=>false)(bounded_writers n)body _ addr Check).
+intros p u g xs q loc shape Visit Call Good Entry;exact(IH p u g xs q loc shape(Yn _ _ _ _ _ _ Inside Visit)Call Good Entry).
+intros a e st dst v Visit Bad;discriminate Bad.
+intros a e st dst Visit Bad;discriminate Bad.
Qed.
End CallTree.
End QI3.

Module QI9.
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
Import Qvf QBu QbU Qfa Qwr.
Open Scope N_scope.
Import Qd9 Qsg QxS Qak QY QN QT QU Qb4 Qbm Qat QaD QGE Qvf QaX Qep Qfa QcZ Qta Qc0 Qa6 Qba QBW QBX Qbe QFt QGd QjQ Qye QJ QiN.
Import Qa3 ProtectedGlobal Qdh QF9 QFR Qgn.
Import Qf4 Qd3 Qi8 Qjv QbY Qbn QQ QGx Qnu QbF QZ QIs QzB Qxi QdG QeZ QaJ Qag Qac QbI Qt7 QqN.
Local Opaque evaluate.
Import QcP QqR QaL Qb7 Qay QdO Qbi Qaf QG.
Import SourceSemantics.
Import Qaj Qam Qah Qce Qbu QbX Qbw Qao QaU Qcy QwJ QqR QbI QcP QDY QnV QjH QbE QgN QI2 QcZ Qab QMH QVz Qdd QaA7 QgI Q8L QdP QAv Qbg QcD QaA5 Qbq Qap QaG QaK QnP Qdk QbZ QhR QPY QaAA QjD Qax Qbl QaP Qbx QZ Qmp QaAB.
Import asm.
Import panLang.
Import Qf8 Q0D QUx.
Import Parameters.
Import Qow QAN Qrq QtT Qaa.
Definition YbeT site f:=if decide(f=strlit "memcpy")then YbeN site else true.


Lemma YbeU site:YbeN site=true ->site=YbeM.
Proof.
intros Q;unfold YbeN in Q;solve_mark_match Q;repeat rewrite Bool.andb_true_iff in Q.
destruct Q as(((Fn&K) &S) &N);apply bool_decide_spec in Fn,K,S,N;subst;reflexivity.
Qed.
Definition YbeV f:=existsb(fun g=>bool_decide(f=g))(List.map strlit
["compute_jumpdests";"ext_code_of";"get_pre_state_account";"is_account_alive";"warm_address"]).
Lemma YbeW f:YxH f=true ->f<>strlit "memcpy" ->YbeV f=true.
Proof.
unfold YxH,YbeV;cbn[List.map existsb];repeat rewrite Bool.orb_true_iff.
intros H Diff;assert(bool_decide(f=strlit "memcpy")<>true)by(intro V;apply bool_decide_spec in V;exact(Diff V));tauto.
Qed.
End QI9.

Module QQj.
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
Import Qvf QBu QbU Qfa Qwr.
Open Scope N_scope.
Import Qd9 Qsg QxS Qak QY QN QT QU Qb4 Qbm Qat QaD QGE Qvf QaX Qep Qfa QcZ Qta Qc0 Qa6 Qba QBW QBX Qbe QFt QGd QjQ Qye QJ QiN.
Import Qa3 ProtectedGlobal Qdh QF9 QFR Qgn.
Import Qf4 Qd3 Qi8 Qjv QbY Qbn QQ QGx Qnu QbF QZ QIs QzB Qxi QdG QeZ QaJ Qag Qac QbI Qt7 QqN.
Local Opaque evaluate.
Import QcP QqR QaL Qb7 Qay QdO Qbi Qaf QG.
Import SourceSemantics.
Import Qaj Qam Qah Qce Qbu QbX Qbw Qao QaU Qcy QwJ QqR QbI QcP QDY QnV QjH QbE QgN QI2 QcZ Qab QMH QVz Qdd QaA7 QgI Q8L QdP QAv Qbg QcD QaA5 Qbq Qap QaG QaK QnP Qdk QbZ QhR QPY QaAA QjD Qax Qbl QaP Qbx QZ Qmp QaAB.
Import asm.
Import panLang.
Import Qf8 Q0D QUx.
Import Parameters.
Import Qow QAN Qrq QtT Qaa QI3 QI9.
Definition account_writer f:=existsb(fun g=>bool_decide(f=g))(List.map strlit
["htab_set";"acct_new";"decode_account_from_leaf";"keccak256";"key_to_nibbles";"sk_make"]).
Definition YbeX:=List.map strlit["ext_code_of";"get_pre_state_account";"is_account_alive";"warm_address"].
End QQj.

Module QdJ.
Import Base Classical.
Import words.
Import list.
Import extra.
Import finite_map alist.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QJ QbX Qaf Qbu ProtectedGlobal.
Import string.
Open Scope N_scope.


Import Parameters.
Import Qah Qcb QjX QmN QbK Qav Qae QQ QT QaN QaB Qam Qa1 Qay QU Qj2 Qaw Qul Qfo Qpc QaO Qbc Qex.
Local Opaque evaluate Yi.
Import Qfo.
Definition Yhq:=strlit "u256_ws".
Definition YbeY:=discard "u256_ws_init" [].
Definition after_workspace:=match YD0 with Seq _(Seq _(Seq _ q))=>q|_=>Skip end.
Example workspace_path:
YD0=Seq(discard "ssz_init" [])(Seq(discard "mpt_init" [])(Seq YbeY after_workspace)).
Proof. reflexivity. Qed.
Definition YJ7 f:=negb(bool_decide(f=strlit "main") ||bool_decide(f=strlit "u256_ws_init")).
Example workspace_table_checked:List.forallb(entry_ok Yhq YJ7)(functions guestAst)=true.
Proof. vm_compute;reflexivity. Qed.
Example workspace_suffix_checked:keeps_key Yhq YJ7 after_workspace=true.
Proof. vm_compute;reflexivity. Qed.
Lemma YbeZ {F} (s u:state 64 F)p:
code s=Yi ->reached after_workspace s p u ->
FLOOKUP(globals u)Yhq=FLOOKUP(globals s)Yhq.
Proof. intros C R;apply(proj2(Yak _ _ workspace_table_checked _ _ _ _ C workspace_suffix_checked R)). Qed.
Theorem Ybea {F} (s t:state 64 F)hp:
code s=Yi ->FLOOKUP(globals s)(strlit "heap_ptr")=Some(ValWord hp) ->
w2n hp<=w2n Yz ->FLOOKUP(globals s)Yhq=Some(ValWord(n2w 0)) ->
evaluate(YbeY,s)=(None,t) ->
let frontier:=Yab hp(n2w 640)in
w2n hp+640<=w2n frontier/\w2n frontier<=w2n Yz/\
FLOOKUP(globals t)(strlit "heap_ptr")=Some(ValWord frontier) /\
forall p u,reached after_workspace t p u ->FLOOKUP(globals u)Yhq=Some(ValWord hp).
Proof.
intros C Hp Hi Zero E frontier;pose proof(evaluate_code_invariant _ _ _ _ E)as Ct.
destruct(YbC _ _ _ _ _ E Logic.I)as(vs&pc&ls&sh&rv&last&_&L&Run&_& ->).
assert(D:FLOOKUP Yi(strlit "u256_ws_init")=Some([],(Yh guestFn_u256_ws_init,One)))by(vm_compute;reflexivity).
pose proof(Yai _ _ _ _ _ _ _ _ _ C D L)as ->.
lazymatch type of Run with evaluate(_,?st)=_=>set(child:=st)in*end.
change(evaluate(Seq(If(Cmp asm.Equal(Var Global Yhq)(Const(n2w 0))) (Ylk Yhq 640)Skip)(panLang.Return(Const(n2w 0))),child)=(Some(panSem.Return rv),last))in Run.
destruct(YaD(If(Cmp asm.Equal(Var Global Yhq)(Const(n2w 0))) (Ylk Yhq 640)Skip)_ child last rv eq_refl Run)as(mid&Guard&Ret).
rewrite evaluate_eqn in Guard;cbn[evaluate_body eval extra.OPT_MMAP]in Guard.
change(FLOOKUP(globals child)Yhq=Some(ValWord(n2w 0)))in Zero.
rewrite Zero in Guard.
change(evaluate(Ylk Yhq 640,child)=(None,mid))in Guard.
destruct(Ysj child mid _ 640 hp C Hp Hi eq_refl Guard)as(Room&Limit&_&G).
destruct(YlZ mid last(Const(n2w 0))(n2w 0)rv eq_refl Ret)as(-> & ->).
split;[exact Room|split;[exact Limit|split]].
- change(FLOOKUP(globals mid)(strlit "heap_ptr")=Some(ValWord frontier));rewrite G,!FLOOKUP_UPDATE;reflexivity.
- intros p u R;rewrite(YbeZ _ _ _(eq_trans Ct C)R).
change(FLOOKUP(globals mid)Yhq=Some(ValWord hp));rewrite G,FLOOKUP_UPDATE;reflexivity.
Qed.
End QdJ.

Module Qjp.
Import Base Classical.
Import words.
Import list.
Import extra.
Import finite_map alist.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QJ QbX Qaf Qbu ProtectedGlobal.
Import string.
Open Scope N_scope.


Import Parameters.
Import Qah Qcb QjX QmN QbK Qav Qae QQ QT QaN QaB Qam Qa1 Qay QU Qj2 Qaw Qul Qfo Qpc QaO Qbc Qex.
Local Opaque evaluate Yi.
Import Qfo.
Import SourceSemantics.
Import QdJ Qan.
Fixpoint declared_literal key(expected:word 64) (prior:bool) (ds:list(decl 64)):=match ds with
|[]=>prior
|panLang.Decl _ name expr::tail=>declared_literal key expected(if decide(key=name)then
match expr with Const w=>bool_decide(w=expected)|_=>false end else prior)tail
|_::tail=>declared_literal key expected prior tail end.
Lemma Ybeb {F} key expected ds(s t:state 64 F)prior:
(prior=true ->FLOOKUP(globals s)key=Some(ValWord expected)) ->
evaluate_decls s ds=Some t ->declared_literal key expected prior ds=true ->
FLOOKUP(globals t)key=Some(ValWord expected).
Proof.
revert s prior;induction ds as[|d ds IH];intros s prior Before E Quote.
- injection E as<-;exact(Before Quote).
- rewrite evaluate_decls_cons_cases in E;destruct d;cbn[declared_literal]in Quote;
try solve[destruct(andb _ _)in E;[refine(IH _ _ _ E Quote);exact Before|discriminate E]|exact(IH s prior Before E Quote)].
destruct(eval _ _)as[v|]eqn:V in E;[|discriminate E].
destruct(bool_decide _)in E;[|discriminate E];refine(IH _ _ _ E Quote).
cbn[set_globals globals];rewrite FLOOKUP_UPDATE;destruct(decide _)as[Eq|Ne].
+subst;destruct e;try discriminate;intro Same;apply bool_decide_spec in Same;subst;injection V as<-;destruct(decide _);congruence.
+intro P;destruct(decide _);[congruence|apply Before,P].
Qed.
Lemma YGx {F} (s t:state 64 F):
evaluate_decls s guestAst=Some t ->FLOOKUP(globals t)Yhq=Some(ValWord(n2w 0)).
Proof. intro E;apply(Ybeb Yhq(n2w 0)guestAst s t false);[discriminate|exact E|vm_compute;reflexivity]. Qed.

Definition YYz:=Seq Yml(Seq YmS(Seq(discard "ssz_init" [])(discard "mpt_init" []))).
Lemma Ybec {F}:@YaD3 F YYz.
Proof. apply(YvZ YbKf YbKg);vm_compute;reflexivity. Qed.
Lemma Ybed {F} p(s t:state 64 F):
code s=Yi ->keeps_key Yhq YJ7 p=true ->
evaluate(p,s)=(None,t) ->FLOOKUP(globals t)Yhq=FLOOKUP(globals s)Yhq.
Proof. intros C Q E;exact(Yap _ _ workspace_table_checked(p,s)C Q _ _ E). Qed.
Lemma normal_sequence {F} a b(s u t:state 64 F):evaluate(a,s)=(None,u) ->evaluate(b,u)=(None,t) ->evaluate(Seq a b,s)=(None,t).
Proof. intros H B;rewrite evaluate_eqn;cbn[evaluate_body];rewrite fix_clock_evaluate,H;exact B. Qed.
End Qjp.

Module QaCw.
Import Base Classical.
Import words.
Import list.
Import extra.
Import finite_map alist.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QJ QbX Qaf Qbu ProtectedGlobal.
Import string.
Open Scope N_scope.


Import Qah Qcv Qcs Qqh QrR Qaa.
Definition Ybee(p:prog 64):bool:=match p with
|Dec _ _ _ _|Seq _ _|If _ _ _|While _ _|DecCall _ _ _ _ _=>true|_=>false end.
Section GlobalChecks.
Context {F:Type} (keys:list mlstring)(valid:fmap mlstring(panSem.v 64)->Prop).
Hypothesis agrees:forall g h,(forall k,List.In k keys ->FLOOKUP h k=FLOOKUP g k) ->valid g ->valid h.
Context(root:prog 64)(start:state 64 F).
Hypothesis Code:code start=Yi.
Hypothesis sites:forall p s,reached root start p s ->Ybee p=false ->
YbL6 keys p \/YXm valid 0 p s.
Local Opaque evaluate Yi.
Lemma Ybef(x:prog 64*state 64 F):reached root start(fst x)(snd x) ->YXm valid 0(fst x)(snd x).
Proof.
induction x as[[p s]IH]using(well_founded_induction eval_lt_wf);cbn[fst snd];intro At.
pose proof(YP _ _ Code _ _ At)as C.
assert(Children:YbL5 valid 0 p s).
{ intros q u Edge;exact(IH(q,u)(YL9 _ _ _ _ Edge)(reached_child _ _ _ _ _ _ At Edge)). }
destruct(Ybee p)eqn:Compound.
2:{ destruct(sites p s At Compound)as[Safe|Done];[exact(YbLB keys valid agrees 0 p s C Safe Children)|exact Done]. }
destruct p;try discriminate Compound;try solve[apply YbL9;exact Children].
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
all:refine(Children _ _(while_next_run _ _ _ _ _ _ G Nz K B ltac:(auto))_ _ E Ok Low _);
pose proof(evaluate_clock _ _ _ _ E);apply Body;[exact I|lia|exact Range].
Qed.

Theorem Ybeg:valid(globals start) ->forall p s,reached root start p s ->valid(globals s).
Proof.
intros Initial p s R;induction R;[exact Initial|].
assert(Post:forall q u,child_run p s q u ->YXm valid 0 q u).
{ intros a st Edge;exact(Ybef(a,st)(reached_child _ _ _ _ _ _ R Edge)). }
destruct H;try exact IHR.
- exact(Post _ _(seq_left_run _ _ _)_ _ H Logic.I(N.le_0_l _)IHR).
- exact(Post _ _(while_body_run _ _ _ _ H H0 H1)_ _ H2 ltac:(destruct H3 as[->| ->];exact Logic.I) (N.le_0_l _)IHR).
- exact(Post _ _(called_run _ _ _ _ _ _ _ H)_ _ H0 Logic.I(N.le_0_l _)IHR).
- exact(Post _ _(bound_run _ _ _ _ _ _ _ _ _ H)_ _ H0 Logic.I(N.le_0_l _)IHR).
Qed.
End GlobalChecks.
End QaCw.

Module Qqu.
Import Base Classical.
Import string.
Import mlstring.
Import panLang.
Import Ast.
Import QT Qax QjD.

Definition Ybeh:=
Eval vm_compute in grow_preparation 25[strlit "merge_tx_into_block"].
Definition merge_name f:=existsb(fun member=>bool_decide(f=member))Ybeh.
Import finite_map alist.
Import panSem.
Import QN Qaf QJ QaT.

Definition Ybei(p:prog 64):bool:=match p with Store _ _|StoreByte _ _=>true|_=>false end.
Definition Ybej:=map strlit["memcpy";"htab_new";"htab_new_node";"htab_new_leaf";"htab_new_internal";"htab_grow";"htab_set"].
Definition Ybek f:=existsb(fun name=>bool_decide(f=name))Ybej.






Definition Ybel(d:funname*(list(varname*shape)*(prog 64*shape))):bool:=
negb(merge_name(fst d)) ||Ybek(fst d) ||
match YbN2 Ybei d with[]=>true|_=>false end.






Local Opaque Yi evaluate.


Example merge_root_decl:FLOOKUP Yi(strlit "merge_tx_into_block")=Some([],(Yh guestFn_merge_tx_into_block,One)).
Proof. vm_compute;reflexivity. Qed.
Local Abbreviation YhM:= (Yh guestFn_merge_tx_into_block).




Local Opaque merge_name Ybek Ybel FLOOKUP FUPDATE_LIST.


Local Transparent Yi.
End Qqu.

Module QaCx.
Import Base Classical.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Parameters.
Import QN QU Qav Qxp QmA Qky QjW.
Open Scope N_scope.
Local Opaque evaluate.

Definition Ybem tag:=
Seq(Y1P(strlit "scratch_release") (Yb5O tag))
(Y1P(strlit "frame_mem_release") (Yb5P tag)).

Theorem Yben {F} tag(s t:state 64 F) :
code s=Yi ->Y8 s ->
(forall scratch frame,eval s(Yb5O tag)=Some(ValWord scratch) ->
eval s(Yb5P tag)=Some(ValWord frame) ->
w2n scratch<=scratchEnd/\ aligned 3 scratch/\ YWC scratch frame) ->
evaluate(Ybem tag,s)=(None,t) ->Y8 t.
Proof.
intros Code(hp&fp&sp& (Heap&Fp&Sp) &Order)Marks Run.
unfold Ybem in Run.
rewrite evaluate_eqn in Run;cbn[evaluate_body]in Run;rewrite fix_clock_evaluate in Run.
destruct(evaluate(Y1P(strlit "scratch_release") (Yb5O tag),s))as[[r|]u]eqn:First;[discriminate|].
destruct(Yb5L _ _ _ _ _ scratch_release_decl Code First)as(scratch&ReadS&Scratch&Memory&Locals).
destruct(Yb5L _ _ _ _ _ frame_release_decl(eq_trans(evaluate_code_invariant _ _ _ _ First)Code)Run)
as(frame&ReadF&Frame&_&_).
destruct(evaluate_invariants _ _ _ _ First)as(Domain&_&_&_&_&Structs&_).
rewrite(Yb5W tag s u Locals Memory Domain Structs)in ReadF.
destruct(Marks _ _ ReadS ReadF)as(End&Align&Safe).
exists hp,frame,scratch;split.
- unfold YaL;rewrite Frame,Scratch,!FLOOKUP_UPDATE;auto.
- unfold YbI,YWC in*;tauto.
Qed.
End QaCx.

Module QxD.
Import Base Classical.
Import string.
Import extra.
Import mlstring.
Import panLang.
Import Ast.
Import QmA Qxp QaCx.

Definition Ybeo tag(p:prog 64):bool:=
match p with
|Call(Some(None,None))f[x] =>
bool_decide(f=strlit "frame_mem_release") &&Yb5Q x(Yb5P tag)
|_=>false
end.

Lemma Ybep tag p:
Ybeo tag p=true ->p=Y1P(strlit "frame_mem_release") (Yb5P tag).
Proof.
destruct p;cbn[Ybeo];try discriminate.
destruct o as[[dest handler]|];try discriminate;destruct dest,handler;try discriminate.
destruct l as[|x[|y xs]];try discriminate.
intros H;apply Bool.andb_true_iff in H as[Name Operand].
apply bool_decide_spec in Name;apply Yb5R in Operand;subst;reflexivity.
Qed.

Definition Ybeq a b:=
match Yb5T a with
|Some tag=>if Ybeo tag b then Some tag else None
|None=>None
end.

Lemma Yber a b tag:Ybeq a b=Some tag ->Seq a b=Ybem tag.
Proof.
unfold Ybeq;destruct(Yb5T a)as[kind|]eqn:First;[|discriminate].
destruct(Ybeo kind b)eqn:Second;[|discriminate].
intro E;injection E as<-;rewrite(Yb5U _ _ First), (Ybep _ _ Second);reflexivity.
Qed.

Definition Ybes f(args:list(exp 64)) :=
if bool_decide(f=strlit "frame_mem_release")then false
else if bool_decide(f=strlit "scratch_release")then
match args with[Var Local key]=>bool_decide(key=strlit "mark")|_=>false end
else true.

Fixpoint complete_pairs(p:prog 64):bool:=
match p with
|Seq a(Seq b tail as rest)=>
match Ybeq a b with Some _=>complete_pairs tail|None=>complete_pairs a&&complete_pairs rest end
|Seq a b=>
match Ybeq a b with Some _=>true|None=>complete_pairs a&&complete_pairs b end
|While _ b|Dec _ _ _ b=>complete_pairs b
|If _ a b=>complete_pairs a&&complete_pairs b
|DecCall _ _ f args b=>Ybes f args&&complete_pairs b
|Call(Some(_,Some(_,(_,h))))f args=>Ybes f args&&complete_pairs h
|Call _ f args=>Ybes f args
|_=>true
end.

Example guest_release_pairs_complete:
forallb(fun d=>complete_pairs(fst(snd(snd d)))) (functions guestAst)=true.
Proof. vm_compute;reflexivity. Qed.
End QxD.

Module QaCy.
Import Base.
Import finite_map alist.
Import panLang.
Import panSem.
Import Ast.
Import QN QJ QxD.
Local Opaque guestAst.

Lemma Ybet {F} (s:state 64 F)f args body ls sh:
code s=Yi ->QJ.entry_call s f args body ls sh ->complete_pairs body=true.
Proof.
intros Code(values&Args&Entry&Clock).
unfold lookup_code in Entry;rewrite Code in Entry.
destruct(FLOOKUP Yi f)as[[ps[q rt]]|]eqn:Decl;[|discriminate].
destruct(_&&_)%bool in Entry;[injection Entry as<- _ _|discriminate].
change(FLOOKUP(FUPDATE_LIST FEMPTY(functions guestAst))f=Some(ps,(q,rt)))in Decl.
rewrite FLOOKUP_FUPDATE_LIST in Decl.
destruct(ALOOKUP _ _)as[value|]eqn:Found;[|discriminate].
injection Decl as ->;apply ALOOKUP_In in Found;apply List.in_rev in Found.
pose proof guest_release_pairs_complete as Checked.
apply forallb_forall with(x:=(f,(ps,(q,rt))))in Checked;[exact Checked|exact Found].
Qed.
End QaCy.

Module QaCz.
Import Base.
Import panLang.
Import panSem.
Import QN QJ QxD QaCy.

Inductive pair_prefix:prog 64 ->Prop:=
|pair_at_end a b tag:Ybeq a b=Some tag ->pair_prefix(Seq a b)
|pair_before_tail a b tail tag:Ybeq a b=Some tag ->pair_prefix(Seq a(Seq b tail)).

Lemma Ybeu {F} p(s:state 64 F)q u:
code s=Yi ->complete_pairs p=true ->~pair_prefix p ->
child_run p s q u ->complete_pairs q=true.
Proof.
intros C P Prefix Child;destruct Child;try solve[eapply Ybet;eassumption].
all:cbn[complete_pairs]in P;try exact P.
all:try solve[apply Bool.andb_true_iff in P;tauto].
all:try match goal with|- complete_pairs ?q=true=>
lazymatch type of P with context[match ?b with Seq _ _=>_|_=>_ end] =>destruct b end;
cbn[complete_pairs]in P;
repeat match type of P with context[match Ybeq ?a ?b with _=>_ end] =>
destruct(Ybeq a b)eqn:Tag;[exfalso;apply Prefix;first[eapply pair_at_end;exact Tag|eapply pair_before_tail;exact Tag]|]end;
apply Bool.andb_true_iff in P;tauto end.
all:try solve[destruct(negb _);apply Bool.andb_true_iff in P;tauto].
Qed.
End QaCz.

Module QbH.
Import Base Classical.
Import words.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QJ Qaf QxD QaCz QaCx QmA Qxp.
Local Opaque evaluate.

Definition Ybev tag:=Y1P(strlit "scratch_release") (Yb5O tag).
Definition Ybew tag:=Y1P(strlit "frame_mem_release") (Yb5P tag).

Lemma Ybex p:pair_prefix p ->
exists tag,p=Seq(Ybev tag) (Ybew tag) \/
exists tail,p=Seq(Ybev tag) (Seq(Ybew tag)tail).
Proof.
intros[a b tag Match|a b tail tag Match];exists tag;pose proof(Yber _ _ _ Match)as E.
- left;exact E.
- right;exists tail;unfold Ybem in E;injection E as -> ->;reflexivity.
Qed.

Lemma Ybey {F} f arg(s u:state 64 F)q:
child_run(Y1P f arg)s q u ->
exists ls sh,QJ.entry_call s f[arg]q ls sh.
Proof. intro Edge;inversion Edge;subst;eexists;eexists;eassumption. Qed.

Lemma seq_child_cases {F} a b(s u:state 64 F)q:
child_run(Seq a b)s q u -> (q=a/\ u=s) \/ (q=b/\ evaluate(a,s)=(None,u)).
Proof. intro Edge;inversion Edge;subst;auto. Qed.

Lemma Ybez tag:
Ybeq(Ybev tag) (Ybew tag)=Some tag.
Proof. destruct tag;reflexivity. Qed.
End QbH.

Module QDm.
Import Base Classical.
Import words.
Import string.
Import mlstring.
Import panLang.
Import QbE Qck QaT QN QG QbH QmA.

Definition Ybf0 p:=match Yb5T p with Some system_pair=>true|_=>false end.
Definition Ybf1:=YiZ Ybf0.
Definition Ybf2:=YiZ Ybf1.
Definition Ybf3:=List.hd panLang.Skip(YeZ Ybf1 QG.entry_call).
Definition Ybf4:=List.hd panLang.Skip(YeZ Ybf2 QG.entry_call).
Definition Ybf5:=match Ybf4 with Seq p _=>p|_=>panLang.Skip end.
Example system_pair_ancestry:
YpH Ybf0 Ybf3/\
YpH Ybf1 Ybf4.
Proof. vm_compute;repeat split;reflexivity. Qed.
Example system_copy_pair_shape:
Ybf4=Seq Ybf5 Ybf3.
Proof. reflexivity. Qed.
End QDm.

Module QaD0.
Import Base Classical.
Import words.
Import string.
Import mlstring.
Import panLang.
Import QbE Qck QaT QN QG QbH QmA.

Import QDm.
Definition Ybf6:=YiZ Ybf2.
Definition Ybf7:=YiZ Ybf6.
Definition Ybf8:=YiZ Ybf7.
Definition Ybf9:=YiZ Ybf8.
Definition YbfA:=List.hd panLang.Skip(YeZ Ybf6 QG.entry_call).
Definition YbfB:=List.hd panLang.Skip(YeZ Ybf7 QG.entry_call).
Definition YbfC:=List.hd panLang.Skip(YeZ Ybf8 QG.entry_call).
Definition YoH:=List.hd panLang.Skip(YeZ Ybf9 QG.entry_call).

Example system_mark_ancestry:
YpH Ybf2 YbfA/\
YpH Ybf6 YbfB/\
YpH Ybf7 YbfC/\
YpH Ybf8 YoH.
Proof. vm_compute;repeat split;reflexivity. Qed.
End QaD0.

Module QbO.
Import Base Classical.
Import words.
Import string.
Import mlstring.
Import panLang.
Import QbE Qck QaT QN QG QbH QmA.

Import QDm QaD0.

Definition YIV:=YiZ Ybf9.
Definition YbfD:=YiZ YIV.
Definition YbfE:=YiZ YbfD.
Definition Yfc:=List.hd panLang.Skip(YeZ YIV QG.entry_call).
Definition YbfF:=List.hd panLang.Skip(YeZ YbfD QG.entry_call).
Definition YbfG:=List.hd panLang.Skip(YeZ YbfE QG.entry_call).

Example system_output_ancestry:
YpH Ybf9 Yfc/\
YpH YIV YbfF/\
YpH YbfD YbfG.
Proof. vm_compute;repeat split;reflexivity. Qed.
Definition Ybo:prog 64:=panLang.Call(Some(None,None))(strlit "incorporate_tx_into_block")[].
Example system_incorporate_shape:Yfc=Seq Ybo YoH.
Proof. vm_compute;reflexivity. Qed.
Example system_tail_shape:YbfF=Seq panLang.Skip Yfc.
Proof. vm_compute;reflexivity. Qed.
Example system_binding_shape:
exists args,YbfG=DecCall(strlit "out")One(strlit "process_message_call")args YbfF.
Proof. eexists;vm_compute;reflexivity. Qed.
End QbO.

Module Qco.
Import Base.
Import finite_map.
Import words.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ Qaf Qam Qay Qhu Qap QbO.
Local Opaque evaluate Yi.

Definition YbN:prog 64:=panLang.Call(Some(None,None))(strlit "update_builder_from_tx")[].
Definition YbfH:prog 64:=panLang.Call(Some(None,None))(strlit "merge_tx_into_block")[].
Example incorporation_body_exact:
Yh guestFn_incorporate_tx_into_block=
Seq YbN(Seq YbfH(panLang.Return(panLang.Const(words.n2w 0)))).
Proof. reflexivity. Qed.
Example incorporated_lookup:FLOOKUP Yi(strlit "incorporate_tx_into_block")=
Some([],(Yh guestFn_incorporate_tx_into_block,One)).
Proof. vm_compute;reflexivity. Qed.
End Qco.

Module QdT.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import Ast.
Import QN QT QJ Qaf Qbu QbX QaO Qax QjD Qqu Qco QbO Qaa.

Local Abbreviation YhM:= (Yh guestFn_merge_tx_into_block).
Local Abbreviation union_body:= (Yh guestFn_htab_union_into).
Definition YbfI:=Eval vm_compute in
grow_preparation 10[strlit "htab_item";strlit "htab_get";strlit "alloc"].
Definition YbfJ f:=existsb(fun reader=>bool_decide(f=reader))YbfI.
Example table_readers_closed:
forallb(YaG Ybei YbfJ) (functions guestAst) =true.
Proof. vm_compute;reflexivity. Qed.
Example table_reader_effects:
(Ypk(Yh guestFn_htab_item),Ypk(Yh guestFn_htab_get)) =
(true,true).
Proof. vm_compute;reflexivity. Qed.

Lemma YbfK {F} p(s t:state 64 F)r a:
code s=Yi ->excludes_site Ybei YbfJ p=true ->
Ypk p=true ->evaluate(p,s) = (r,t) ->memory t a=memory s a.
Proof.
intros Code Excludes Checked Run.
assert(Layout:YeW p s a).
{ split;intros address value state dst; [intros v Reach|intro Reach];
pose proof(YaT Ybei YbfJ table_readers_closed
p s _ state Code Excludes Reach)as Impossible;discriminate. }
exact(YgR p s a Code Layout(p,s) (reached_root _ _)Checked r t Run).
Qed.









Local Opaque Yi evaluate.

Lemma YbfL name vs ps body sh p ls rt:
FLOOKUP Yi(strlit name) =Some(ps,(body,sh)) ->
lookup_code Yi(strlit name) (vs:list(panSem.v 64)) =Some(p,(ls,rt)) ->
p=body.
Proof.
intros Decl Lookup. unfold lookup_code in Lookup. rewrite Decl in Lookup.
destruct(_&&_)%bool in Lookup;congruence.
Qed.

Ltac lookup_merge_table_body lookup concrete:=
lazymatch type of lookup with
|lookup_code Yi(strlit ?name) ?vs=Some(?p,(?ls,?rt)) =>
let declared:=fresh "Declared" in
let equality:=fresh "Body" in
assert(declared:exists ps sh,FLOOKUP Yi(strlit name) =Some(ps,(concrete,sh)))
by(vm_compute;do 2 eexists;reflexivity);
destruct declared as(ps&sh&declared);
pose proof(YbfL name vs ps concrete sh p ls rt declared lookup)as equality;
subst p
end.

 
End QdT.

Module Qfh.
Import Base Classical.
Import string.
Import mlstring.
Import panLang.
Import Ast.
Import QN QaP QmA.

Definition YbfM key f:bool:=
bool_decide(key=strlit "out") &&bool_decide(f=strlit "process_message_call").
Definition YbfN(p:prog 64):bool:=
match Yb5T p with Some system_pair|Some transaction_pair=>true|_=>false end.
Definition YbfO key flag:=negb(bool_decide(key=strlit "out")) &&flag.
Definition YbfP key f flag:=YbfM key f||YbfO key flag.
Definition YbfQ p flag:=framed(strlit "out")p&&flag.

Fixpoint output_flow(flag:bool) (p:prog 64):bool:=
(negb(YbfN p) ||flag) &&
match p with
|Seq a b=>output_flow flag a&&output_flow(YbfQ a flag)b
|If _ a b=>output_flow flag a&&output_flow flag b
|While _ b=>output_flow(YbfQ b flag)b
|Dec key _ _ b=>output_flow(YbfO key flag)b
|DecCall key _ f _ b=>output_flow(YbfP key f flag)b
|Call(Some(_,Some(_,(_,h))))_ _=>output_flow false h
|_=>true end.

Example output_flows_checked:forallb(fun d=>output_flow false(fst(snd(snd d))))(functions guestAst)=true.
Proof. vm_compute;reflexivity. Qed.
End Qfh.

Module Qeq.
Import Base Classical.
Import string.
Import mlstring.
Import panLang.
Import Ast.
Import QN QG Qfh QDm Ql3 Qcs QbN QaM QcG Qax Qq2 Qft.

Definition YCI p:=
YjS[]p&&YhI p&&excludes_site YlQ YDY p.
Fixpoint checked_output_tails(p:prog 64):bool:=
match p with
|Seq a b|If _ a b=>checked_output_tails a&&checked_output_tails b
|DecCall key _ f _ b=>(negb(YbfM key f) ||YCI b) &&checked_output_tails b
|Dec _ _ _ b|While _ b|Call(Some(_,Some(_,(_,b))))_ _=>checked_output_tails b
|_=>true end.
Example caller_output_tails_checked:
forallb(fun d=>checked_output_tails(fst(snd(snd d)))) (functions guestAst)=true.
Proof. vm_compute;reflexivity. Qed.

Definition YbfR(p:prog 64):bool:=
YbfN p||match p with
|If(Cmp _ _(Var Local key))_ _=>bool_decide(key=strlit "system_ret_n")
|_=>false end.
Example output_retention_observer_checked:
YbfR Ybf5=true/\
forallb(YaG YbfR writer_family)(functions guestAst)=true.
Proof. vm_compute;split;reflexivity. Qed.

Import finite_map alist.
Import panSem.
Import QJ Qaf.
Local Opaque guestAst Yi.

Lemma YbfS(ds:list(funname*(list(varname*shape)*(prog 64*shape))))f ps body rt:
forallb(fun d=>checked_output_tails(fst(snd(snd d))))ds=true ->
FLOOKUP(FUPDATE_LIST FEMPTY ds)f=Some(ps,(body,rt)) ->checked_output_tails body=true.
Proof.
intros All L;rewrite FLOOKUP_FUPDATE_LIST in L;destruct(ALOOKUP _ _)as[value|]eqn:D;[|discriminate].
injection L as ->;apply ALOOKUP_In,List.in_rev in D.
rewrite forallb_forall in All;exact(All _ D).
Qed.
Lemma YbfT {F} (s:state 64 F)tab f args p ls sh:
(forall name ps body rt,FLOOKUP tab name=Some(ps,(body,rt)) ->checked_output_tails body=true) ->
code s=tab ->QJ.entry_call s f args p ls sh ->checked_output_tails p=true.
Proof.
intros All C(vs&Args&L&Time);unfold lookup_code in L;rewrite C in L.
destruct(FLOOKUP tab f)as[[ps[p0 rt]]|]eqn:D;[|discriminate].
destruct(_&&_)%bool in L;[injection L as<- _ _|discriminate].
exact(All f ps p0 rt D).
Qed.
Lemma YbfU {F} root(start s:state 64 F)p:
code start=Yi ->checked_output_tails root=true ->
reached root start p s ->checked_output_tails p=true.
Proof.
intros C Initial At;induction At;[exact Initial|].
pose proof(YP _ _ C _ _ At)as Code;destruct H;cbn[checked_output_tails]in IHAt;try exact IHAt.
all:try solve[apply Bool.andb_true_iff in IHAt;tauto].
all:try solve[destruct(negb _);apply Bool.andb_true_iff in IHAt;tauto].
all:eapply(YbfT s Yi);[|exact Code|eassumption].
all:exact(fun name ps body rt=>YbfS(functions guestAst)name ps body rt caller_output_tails_checked).
Qed.
End Qeq.

Module Qe0.
Import Base Classical.
Import string.
Import words.
Import finite_map alist.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QU QaP QmA QbH Qfh Qbv QJ Qaf QG QaM Qam QaD QbD Qeq.
Open Scope N_scope.
Local Opaque guestAst Yi evaluate Ybf.

Lemma YbfV(ds:list(funname*(list(varname*shape)*(prog 64*shape))))f ps body rt:
forallb(fun d=>output_flow false(fst(snd(snd d))))ds=true ->
FLOOKUP(FUPDATE_LIST FEMPTY ds)f=Some(ps,(body,rt)) ->output_flow false body=true.
Proof.
intros All L;rewrite FLOOKUP_FUPDATE_LIST in L;destruct(ALOOKUP _ _)as[value|]eqn:D;[|discriminate].
injection L as ->;apply ALOOKUP_In,List.in_rev in D.
rewrite forallb_forall in All;exact(All _ D).
Qed.
Lemma YbfW {F} tab(s:state 64 F)f args body ls sh:
(forall name ps p rt,FLOOKUP tab name=Some(ps,(p,rt)) ->output_flow false p=true) ->
code s=tab ->QJ.entry_call s f args body ls sh ->output_flow false body=true.
Proof.
intros Bodies C(vs&Args&Look&Time);unfold lookup_code in Look;rewrite C in Look.
destruct(FLOOKUP tab f)as[[ps[p rt]]|]eqn:L;[|discriminate].
destruct(_&&_)%bool in Look;[injection Look as<- _ _|discriminate].
exact(Bodies f ps p rt L).
Qed.

Lemma YbfX {F} (s:state 64 F)f args body ls sh:
code s=Yi ->QJ.entry_call s f args body ls sh ->output_flow false body=true.
Proof.
apply(YbfW Yi s f args body ls sh).
exact(fun name ps p rt=>YbfV(functions guestAst)name ps p rt output_flows_checked).
Qed.
Local Transparent Ybf.
Example output_wrapper_decl:
FLOOKUP Yi(strlit "process_message_call")=Some([(strlit "msg",One)],(Ybf,One)).
Proof. vm_compute;reflexivity. Qed.
Local Opaque Ybf.

Section Output.
Context {F:Type} (root:prog 64) (start:state 64 F).


Definition YbfY flag p(s:state 64 F):=
flag=true ->exists ptr entry returned tail caller,
Ya s(strlit "out")ptr/\reached root start Ybf entry/\
evaluate(Ybf,entry)=(Some(panSem.Return(ValWord ptr)),returned) /\clock s<=clock returned/\
code caller=Yi/\globals caller=globals returned/\YCI tail=true/\
reached tail caller p s.




Definition YbfZ ptr(returned:state 64 F)tail caller:Prop:=
exists callsite args sh,reached root start(DecCall(strlit "out")sh(strlit "process_message_call")args tail)callsite/\
caller=set_var(strlit "out")(ValWord ptr)(set_locals(locals callsite)returned).
Definition Ybfa flag p(s:state 64 F):=
flag=true ->exists ptr entry returned tail caller,
Ya s(strlit "out")ptr/\reached root start Ybf entry/\
evaluate(Ybf,entry)=(Some(panSem.Return(ValWord ptr)),returned) /\clock s<=clock returned/\
code caller=Yi/\globals caller=globals returned/\YCI tail=true/\
reached tail caller p s/\YbfZ ptr returned tail caller.

Lemma Ybfb flag p q(s t:state 64 F):
FLOOKUP(locals t)(strlit "out")=FLOOKUP(locals s)(strlit "out") ->
child_run p s q t ->Ybfa flag p s ->Ybfa flag q t.
Proof.
intros Keep Edge H Q;destruct(H Q)as(ptr&en&ret&tail&caller&Out&At&Run&Earlier&C&G&Tail&Trace&Binding).
pose proof(YAD _ _ _ _ Edge)as Time.
exists ptr,en,ret,tail,caller;repeat split;try assumption.
- unfold Ya;congruence.
- lia.
- exact(reached_child _ _ _ _ _ _ Trace Edge).
Qed.

Lemma Ybfc:
code start=Yi ->output_flow false root=true ->checked_output_tails root=true ->
forall p s,reached root start p s ->
exists flag,output_flow flag p=true/\Ybfa flag p s.
Proof.
intros C Root RootTail p s Path;induction Path.
- exists false;split;[exact Root|intros H;discriminate H].
- destruct IHPath as(flag&Checked&Origin).
pose proof(YP _ _ C _ _ Path)as Code.
pose proof H as Edge.
pose proof(YbfU _ _ _ _ C RootTail Path)as TailCheck.
destruct H;cbn[output_flow]in Checked;apply Bool.andb_true_iff in Checked as[_ Rest].
+exists(YbfO x flag);split;[exact Rest|].
intro Good;unfold YbfO in Good;apply Bool.andb_true_iff in Good as[Key Known].
eapply(Ybfb flag _ _ s(set_var x val s));[|exact Edge|exact Origin|exact Known].
cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide(x=strlit "out"))as[->|];[discriminate Key|reflexivity].
+exists flag;apply Bool.andb_true_iff in Rest as[Left _];split;[exact Left|].
exact(Ybfb flag _ _ s s eq_refl Edge Origin).
+exists(YbfQ p flag);apply Bool.andb_true_iff in Rest as[_ Rest];split;[exact Rest|].
intro Good;apply Bool.andb_true_iff in Good as[Frame Known].
exact(Ybfb flag _ _ s u(Ybk _ _ Frame _ _ _ H I)Edge Origin Known).
+exists flag;split.
*apply Bool.andb_true_iff in Rest;destruct(negb _);tauto.
*exact(Ybfb flag _ _ s s eq_refl Edge Origin).
+exists false;split;[exact(YbfX s _ _ _ _ _ Code H)|intros X;discriminate X].
+exists false;split;[exact(YbfX s _ _ _ _ _ Code H)|intros X;discriminate X].
+exists(YbfQ p flag);split;[exact Rest|].
intros Good;apply Bool.andb_true_iff in Good as[_ Known].
exact(Ybfb flag _ _ s(dec_clock s)eq_refl Edge Origin Known).
+exists(YbfQ p flag);split.
*change((true&&output_flow(YbfQ p(YbfQ p flag))p)%bool=true).
unfold YbfQ in*;destruct(framed _ _);exact Rest.
*intros Good;apply Bool.andb_true_iff in Good as[Frame Known].
exact(Ybfb flag _ _ s u(Ybk _ _ Frame _ _ _ H2 ltac:(destruct H3 as[->| ->];exact I))Edge Origin Known).
+exists false;split;[exact Rest|intros X;discriminate X].
+exists(YbfP key f flag);split;[exact Rest|].
intro Good;apply Bool.orb_true_iff in Good as[New|Old].
*apply Bool.andb_true_iff in New as[Key Name];apply bool_decide_spec in Key,Name;subst key f.
pose proof H as(vs&Args&Look&Fresh).
unfold lookup_code in Look;rewrite Code,output_wrapper_decl in Look.
destruct(_&&_)%bool in Look;[injection Look as<- _<-|discriminate].
destruct(Ye9 val ltac:(eassumption))as(ptr& ->).
exists ptr,(set_locals ls(dec_clock s)),u,q,(set_var(strlit "out")(ValWord ptr)(set_locals(locals s)u));split.
-- unfold Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity.
-- split;[eapply reached_child;[exact Path|eapply bound_run;exact H]|].
split;[eassumption|split;[apply N.le_refl|]].
split.
++match goal with Exec:evaluate(Ybf,_)=(Some(panSem.Return _),u) |- _=>
exact(eq_trans(evaluate_code_invariant _ _ _ _ Exec)Code)
end.
++split;[reflexivity|split;[|split;[apply reached_root|eexists;exists args,sh;split;[exact Path|reflexivity]]]].
cbn[checked_output_tails]in TailCheck;apply Bool.andb_true_iff in TailCheck as[FreshTail _].
exact FreshTail.
*apply Bool.andb_true_iff in Old as[Key Known].
eapply(Ybfb flag _ _ s _);[|exact Edge|exact Origin|exact Known].
cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide(key=strlit "out"))as[->|];[discriminate Key|reflexivity].
Qed.
Lemma Ybfd:
code start=Yi ->output_flow false root=true ->checked_output_tails root=true ->
forall p s,reached root start p s ->
exists flag,output_flow flag p=true/\YbfY flag p s.
Proof.
intros C Check T p s At;destruct(Ybfc C Check T p s At)as(flag&Flow&Origin).
exists flag;split;[exact Flow|intros Live].
destruct(Origin Live)as(ptr&en&ret&tail&caller&Name&Entry&Run&Time&Code&Globals&Checked&Trace&_).
exists ptr,en,ret,tail,caller;auto 9.
Qed.
End Output.
End Qe0.

Module QaD1.
Import Base Classical.
Import words.
Import lemmas.
Import string.
Import extra.
Import finite_map.
Import mlstring.
Import panLang.
Import panSem panProps.

Import Parameters.
Import QbL Qc5 QU Qa0 QdR QdU QT QN.
Open Scope N_scope.
Local Opaque evaluate Yi.
Definition Ybfe(base:word 64)ret:=
exists(buf:word 64)n,w2n base<=w2n buf<w2n base+10/\1<=n<=heapEnd/\
ret=panSem.RStruct[ValWord buf;ValWord(n2w n)].
Definition transaction_prefix:prog 64:=If(Cmp asm.NotEqual(loc "t")(Const(n2w 0)))
(Seq(Assign Local(strlit "start")(Op asm.Sub[loc "start";Const(n2w 1)]))(StoreByte(loc "start")(loc "t")))Skip.
Lemma Ybff {F}(s t:state 64 F)dst p:
Ya s(strlit "start")dst ->Ya s(strlit "p")p ->
evaluate(transaction_prefix,s)=(None,t) ->
Ya t(strlit "p")p/\(Ya t(strlit "start")dst \/Ya t(strlit "start")(dst-n2w 1)%w).
Proof.
intros D P E;unfold transaction_prefix in E;rewrite evaluate_eqn in E;cbn[evaluate_body]in E.
destruct(eval s _)as[[[test]| |]|]in E;try discriminate E;destruct(negb _)in E.
2:{ rewrite(evaluate_eqn Skip)in E;injection E as<-;auto. }
destruct(Ya4 _ _ _ _ E)as(u&A&Store);destruct(YcX _ _ _ _ A)as(v&Read& ->).
cbn[eval OPT_MMAP loc]in Read;rewrite D in Read;injection Read as<-.
unfold Ya;rewrite(Yb91 _ _ _ _ Store);cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;auto.
Qed.
Lemma Ybfg {F}(s t:state 64 F)base dst p ret:
Ya s(strlit "start")dst ->Ya s(strlit "p")p ->
256<=w2n base ->w2n base<=w2n dst<w2n base+10 ->
w2n base+10<=w2n p<=heapEnd+225 ->
evaluate(panLang.Return(panLang.RStruct[loc "start";Op asm.Sub[loc "p";loc "start"]]),s)=(Some(panSem.Return ret),t) ->
Ybfe base ret.
Proof.
intros D P Low Dest End Run;pose proof(YtR _ _ _ _ Run)as R.
cbn[eval loc OPT_MMAP]in R;rewrite !D,P in R.
change(Some(panSem.RStruct[ValWord dst;ValWord(p-dst)%w])=Some ret)in R;injection R as<-.
exists dst,(w2n(p-dst)%w);rewrite n2w_w2n;split;[exact Dest|split;[|reflexivity]].
rewrite word_sub_w2n;[lia|apply WORD_LS;lia].
Qed.
End QaD1.

Module QaD2.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem.

Import Qa5d QmJ Q2N QQ Qhm QU QaD QcX QY QaN Qa7b Qam QJ Qc5.
Open Scope N_scope.
Local Opaque evaluate.
Definition Ybfh:=match Yasv with Dec _ _ _(Dec _ _ _ q)=>q|_=>Skip end.
Definition Ybfi:=match prefix_target(YaeN "j") [strlit "ns"]Ybfh with Some p=>p|_=>Skip end.
End QaD2.

Module QaD3.
Import Base Classical.
Import words.
Import lemmas.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Parameters SourceSemantics.
Import Qbc QT QU QfR QQ QPr Q6M Qa7m.
Open Scope N_scope.
Local Opaque evaluate.

 
Theorem Ybfj {F} (s t:state 64 F)dst len ret:
mapped s ->Ya s(strlit "dst")dst ->Ya s(strlit "n")len ->
9<=w2n len<=55 ->w2n dst+128<dimword 64 ->
evaluate(YMj,s)=(Some(panSem.Return ret),t) ->
ret=ValWord(n2w(1+w2n len)) /\w2n dst+(1+w2n len)<=heapEnd+31/\
globals t=globals s/\YdH s t(w2n dst)(1+w2n len).
Proof.
intros M D Nn Width Fit Run.
assert(Ne:len<>n2w 1)by(intros ->;change(9<=1<=55)in Width;lia).
pose proof(branch_guard s _ _(n2w 1)Nn)as Guard;destruct(bool_decide _)eqn:Test in Guard;[apply bool_decide_spec in Test;contradiction|].
rewrite evaluate_eqn in Run;cbn[YMj Yh Ast.guestFn_rlp_encode_bytes body evaluate_body]in Run;
rewrite fix_clock_evaluate,(YnV _ _ _ _ Guard),(evaluate_eqn Skip)in Run.
change(evaluate(YbED,s)=(Some(panSem.Return ret),t))in Run.
destruct(YbEG _ _ _ _ _(proj1 M)D Nn(proj2 Width)ltac:(lia)Run)as(R&G&Mem).
destruct(YbHF _ _ _ _ _ M D Nn Fit Run)as(k&_&End&Val&_).
unfold YbHD in End.
assert(B:heapEnd+31<dimword 64)by(vm_compute;reflexivity).
assert(K:k<dimword 64)by lia.
rewrite R in Val;injection Val as Eq;change((1+w2n len)mod dimword 64=k mod dimword 64)in Eq.
rewrite !N.mod_small in Eq by lia.
repeat split;try assumption;lia.
Qed.
End QaD3.

Module QaD4.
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
Import QdU QLj Qhu QaZ QU QaN Qam Qa7 Qc5 QJ QzE.
Local Opaque evaluate Yi.
Import QaD QbL Qa0 QaB Qa7Z Qa7a Qit Qa7Y QZ QQ Qe6 Qag QcD Qe5 Qqg QbK Qbi QcX Qhm QY QcK.
Import Parameters SourceSemantics.

Import Qip Q8K QX9 QdY Qae Qaw QcS Qg7 Qa3 ProtectedGlobal QbK.
Import Qa7c Qa7e Q2N Qa6 QaK QaG Qa7f Qgs Qhq Qwl Q3M QfU Qav QU5 QTv Qay QKJ Qa7g Q8y QrC QbD QmJ Qa7h Qa7i Qa7k Q71 Qa7l Q6s Qa3K Qy5 Qbr Qbv QmP Qb0 QkH QFu Qa7m Qbc QdR Ql8 Qfo Qmo Qa2t Qa28 Qo0 QdI QPr Qa86 Q6M QV1 Qa7p QV0 QaD3.
Definition Ybfk src width:=YMX(strlit "rlp_encode_bytes")[loc "p";src;Const(n2w width)].
Lemma Ybfl {F} (s u t:state 64 F)p src width:
mapped s ->Ya s(strlit "p")p ->9<=width<=55 ->w2n p+128<dimword 64 ->
evaluate(Ybfk src width,s)=(None,u) ->evaluate(cursor_advance,u)=(None,t) ->
Ya t(strlit "p")(p+n2w(1+width))%w/\w2n p+(1+width)<=heapEnd+31/\
globals t=globals s/\YdH s t(w2n p)(1+width) /\
forall key,key<>strlit "p" ->key<>strlit "w" ->FLOOKUP(locals t)key=FLOOKUP(locals s)key.
Proof.
intros M P Width Fit Call Advance;destruct(YbEc _ _ _ _ Call)as
(vs&pc&ls&sh&val&z&Args&Look&Run& ->).
cbn[OPT_MMAP]in Args;change(eval s(loc "p")=Some(ValWord p))in P;rewrite P in Args.
destruct(eval s src)as[source|]in Args;[|discriminate Args];injection Args as<-.
assert(Fn:FLOOKUP Yi(strlit "rlp_encode_bytes")=Some([(strlit "dst",One);(strlit "src",One);(strlit "n",One)],(YMj,One)))by(vm_compute;reflexivity).
unfold lookup_code in Look;rewrite(proj1 M),Fn in Look;destruct(_&&_)%bool in Look;[injection Look as<- <- <-|discriminate Look].
lazymatch type of Run with evaluate(_,?st)=_=>set(entry:=st)in*end.
assert(D:Ya entry(strlit "dst")p)by(unfold entry,Ya;cbn[set_locals locals list.ZIP list.MAP List.map];rewrite FLOOKUP_FUPDATE_LIST;reflexivity).
assert(Nn:Ya entry(strlit "n")(n2w width))by(unfold entry,Ya;cbn[set_locals locals list.ZIP list.MAP List.map];rewrite FLOOKUP_FUPDATE_LIST;reflexivity).
assert(Id:w2n(n2w width:word 64)=width)by(rewrite w2n_n2w,N.mod_small;[reflexivity|lia]).
destruct(Ybfj entry z p _ val M D Nn ltac:(rewrite Id;exact Width)Fit Run)as(R&Bound&G&Mem).
rewrite Id in R,Bound,Mem;subst val;destruct(YbEd _ _ _ _ _ P Advance)as(Pt&Gt&Mt).
split;[exact Pt|split;[exact Bound|split;[exact(eq_trans Gt G)|split]]].
- intros a Outside;rewrite Mt;apply Mem;exact Outside.
- intros key Kp Kw;destruct(YcX _ _ _ _ Advance)as(v&_& ->).
cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;repeat match goal with|- context[if ?test then _ else _] =>destruct test;try congruence end;reflexivity.
Qed.

Definition Ybfm:exp 64:=Op asm.Add[loc "keys";Panop Mul[loc "j";Const(n2w 32)]].
Definition Ybfn:prog 64:=Assign Local(strlit "j")(increment(strlit "j")(n2w 1)).
Definition key_row:=Seq(Ybfk Ybfm 32)(Seq cursor_advance Ybfn).
Definition key_rows:=While(Cmp asm.Lower(loc "j")(loc "ns"))key_row.

Theorem Ybfo {F} (s t:state 64 F)j ns p:
mapped s ->Ya s(strlit "j")j ->Ya s(strlit "ns")ns ->
Ya s(strlit "p")p ->w2n j<=w2n ns ->w2n p<=heapEnd+100 ->
evaluate(key_rows,s)=(None,t) ->
let bytes:=33*(w2n ns-w2n j)in
Ya t(strlit "p")(p+n2w bytes)%w/\w2n p+bytes<=N.max(w2n p)(heapEnd+31) /\
globals t=globals s/\YdH s t(w2n p)bytes.
Proof.
remember(clock s)as fuel;revert s Heqfuel t j ns p.
induction fuel as[fuel IH]using(well_founded_induction N.lt_wf_0);intros s ->t j ns p M J Ns P Le Fit E.
rewrite evaluate_eqn in E;cbn[key_rows evaluate_body eval loc]in E;rewrite J,Ns in E;cbn[ValWord asm.word_cmp]in E;rewrite word_lo_w2n in E.
destruct(w2n j<? w2n ns)eqn:Test.
2:{ apply N.ltb_ge in Test;assert(Eq:w2n ns-w2n j=0)by lia;rewrite Eq;cbn;injection E as<-;rewrite(proj1 WORD_ADD_0);repeat split;try assumption;try lia;intros;reflexivity. }
apply N.ltb_lt in Test;cbn in E;destruct(clock s=?0)eqn:Clock;[discriminate E|apply N.eqb_neq in Clock];rewrite fix_clock_evaluate in E.
destruct(evaluate(key_row,dec_clock s))as[[r|]u]eqn:Body.
{ pose proof(Yio key_row eq_refl _ _ _ Body)as Ordinary;destruct r;contradiction||discriminate E. }
destruct(Ya4 _ _ _ _ Body)as(a&Call&Tail);destruct(Ya4 _ _ _ _ Tail)as(b&Advance&Next).
assert(Room:heapEnd+256<dimword 64)by(vm_compute;reflexivity).
destruct(Ybfl(dec_clock s)a b p Ybfm 32 M P ltac:(lia)ltac:(lia)Call Advance)
as(Pb&Bound&Gb&Outside&Keep).
assert(Jb:Ya b(strlit "j")j)by(unfold Ya;rewrite Keep by discriminate;exact J).
assert(Nb:Ya b(strlit "ns")ns)by(unfold Ya;rewrite Keep by discriminate;exact Ns).
destruct(YcX _ _ _ _ Next)as(v&Inc&U).
rewrite(Ybd _ _ _ _ Jb)in Inc;injection Inc as<-.
assert(Ju:Ya u(strlit "j")(j+n2w 1)%w)by(rewrite U;unfold Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity).
assert(Nu:Ya u(strlit "ns")ns)by(rewrite U;unfold Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact Nb).
assert(Pu:Ya u(strlit "p")(p+n2w 33)%w)by(rewrite U;unfold Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact Pb).
assert(Jstep:w2n(j+n2w 1)%w=w2n j+1)by(apply Yq;pose proof(w2n_lt ns);lia).
assert(Pstep:w2n(p+n2w 33)%w=w2n p+33)by(apply Yq;lia).
pose proof(evaluate_clock _ _ _ _ Body)as Fuel;change(clock u<=clock s-1)in Fuel.
destruct(IH(clock u)ltac:(lia)u eq_refl t _ ns _(YQ _ _ _ _ Body M)Ju Nu Pu
ltac:(rewrite Jstep;lia)ltac:(rewrite Pstep;lia)E)as(Ptr&End&G&Mem).
rewrite Jstep in Ptr,End,Mem;rewrite Pstep in End,Mem.
assert(Sum:33*(w2n ns-w2n j)=33+33*(w2n ns-(w2n j+1)))by lia.
cbn zeta;split;[rewrite Sum,<-word_add_n2w,WORD_ADD_ASSOC;exact Ptr|split;[lia|split]].
- rewrite G,U;exact Gb.
- intros addr Disjoint;rewrite Mem by(destruct Disjoint;[left|right];lia);rewrite U;apply Outside;destruct Disjoint;[left|right];lia.
Qed.

Import Qeg Qa2l Qa5d.
End QaD4.

Module QaD5.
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
Import QN QT QU Qc5 QQ Qfo QV1 QV0 Qbc.
Open Scope N_scope.
Local Opaque evaluate Yi.
Lemma Ybfp {F} (s t:state 64 F)result:
evaluate(Yh guestFn_rlp_write_header,s)=(Some(panSem.Return result),t) ->
exists n,Ya s(strlit "n")n.
Proof.
intro E;rewrite evaluate_eqn in E;cbn[Yh guestFn_rlp_write_header body evaluate_body]in E;
rewrite fix_clock_evaluate,(evaluate_eqn(If _ _ _))in E;cbn[evaluate_body eval]in E.
unfold Ya;destruct(FLOOKUP(locals s)(strlit "n"))as[[[n]| |]|];try discriminate E;exists n;reflexivity.
Qed.
Lemma Ybfq {F} (s t:state 64 F)dst ret:
code s=Yi ->Ya s(strlit "dst")dst ->w2n dst+9<=dimword 64 ->
evaluate(Yh guestFn_rlp_encode_list_header,s)=(Some(panSem.Return ret),t) ->
YbDe s t dst ret.
Proof.
intros C D Fit Tail.
change(evaluate(Call None(strlit "rlp_write_header")[Var Local(strlit "dst");Const(n2w 192);Var Local(strlit "payload_len")],s)=(Some(panSem.Return ret),t))in Tail.
rewrite evaluate_eqn in Tail;cbn[evaluate_body OPT_MMAP eval]in Tail;rewrite D in Tail.
destruct(FLOOKUP(locals s)(strlit "payload_len"))as[v|]in Tail;[|discriminate Tail];cbn[OPTION_BIND]in Tail.
assert(Fn:FLOOKUP Yi(strlit "rlp_write_header")=Some([(strlit "dst",One);(strlit "base",One);(strlit "n",One)],(Yh guestFn_rlp_write_header,One)))by(vm_compute;reflexivity).
unfold lookup_code in Tail;rewrite C,Fn in Tail;destruct(_&&_)%bool in Tail;[|discriminate Tail].
destruct(clock s=?0)in Tail;[discriminate Tail|];rewrite fix_clock_evaluate in Tail.
lazymatch type of Tail with context[evaluate(Yh _,?st)]=>set(entry:=st)in*end.
destruct(evaluate(Yh guestFn_rlp_write_header,entry))as[[r|]z]eqn:Run in Tail;try destruct r;try discriminate Tail.
destruct(negb _)in Tail;[discriminate Tail|injection Tail as -> <-].
destruct(Ybfp entry z ret Run)as(n&Nn).
apply(YbDn entry z dst n ret C);try assumption;
unfold entry,Ya;cbn[set_locals locals list.ZIP list.MAP List.map];rewrite FLOOKUP_FUPDATE_LIST;reflexivity.
Qed.
Definition Ybfr e:=YMX(strlit "rlp_encode_list_header")[loc "p";e].
Lemma Ybfs {F} (s u t:state 64 F)p e:
mapped s ->Ya s(strlit "p")p ->w2n p+9<=dimword 64 ->
evaluate(Ybfr e,s)=(None,u) ->evaluate(cursor_advance,u)=(None,t) ->
exists k,1<=k<=9/\Ya t(strlit "p")(p+n2w k)%w/\globals t=globals s/\YdH s t(w2n p)k.
Proof.
intros M P Fit Call Advance;destruct(YbEc _ _ _ _ Call)as
(vs&pc&ls&sh&val&z&Args&Look&Run& ->).
cbn[OPT_MMAP]in Args;change(eval s(loc "p")=Some(ValWord p))in P;rewrite P in Args.
destruct(eval s e)as[n|]in Args;[injection Args as<-|discriminate Args].
assert(Fn:FLOOKUP Yi(strlit "rlp_encode_list_header")=Some([(strlit "dst",One);(strlit "payload_len",One)],(Yh guestFn_rlp_encode_list_header,One)))by(vm_compute;reflexivity).
unfold lookup_code in Look;rewrite(proj1 M),Fn in Look;destruct(_&&_)%bool in Look;[injection Look as<- <- <-|discriminate Look].
lazymatch type of Run with evaluate(_,?st)=_=>set(entry:=st)in*end.
assert(D:Ya entry(strlit "dst")p)by(unfold entry,Ya;cbn[set_locals locals list.ZIP list.MAP List.map];rewrite FLOOKUP_FUPDATE_LIST;reflexivity).
destruct(Ybfq entry z p val(proj1 M)D Fit Run)as(k&Bound& -> &G&Mem).
destruct(YbEd _ _ _ _ _ P Advance)as(Ptr&Gt&Mt).
exists k;split;[exact Bound|split;[exact Ptr|split;[exact(eq_trans Gt G)|intros a H;rewrite Mt;apply Mem;exact H]]].
Qed.
End QaD5.

Module QaD6.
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
Import QN QT QU Qc5 QQ Qfo QV1 QV0 Qbc.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import Parameters SourceSemantics.
Import QaD2 QaD4 QaP QZ Qa0 QaD QbL.
Definition Ybft {F} (s t:state 64 F) (p:word 64)cap:=
exists q,Ya t(strlit "p")q/\ w2n p<=w2n q<=cap/\ globals t=globals s/\
(forall a,w2n a+8<=w2n p ->memory t a=memory s a).
Lemma Ybfu {F} (s t:state 64 F)p ns:
mapped s ->Ya s(strlit "p")p ->Ya s(strlit "ns")ns ->w2n p<=heapEnd+40 ->
evaluate(Ybfi,s)=(None,t) ->Ybft s t p(heapEnd+40).
Proof.
intros M P Ns Fit E;destruct(YdU _ _ _ _ _ _ E)as(zero&end_& [= <-] &Tail& ->).
set(entry:=set_var(strlit "j")(ValWord(n2w 0))s)in*.
assert(J:Ya entry(strlit "j")(n2w 0))by(unfold entry,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity).
assert(Nn:Ya entry(strlit "ns")ns)by(unfold entry,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact Ns).
assert(Pe:Ya entry(strlit "p")p)by(unfold entry,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact P).
destruct(Ya4 _ _ _ _ Tail)as(u&Loop&Inc).
destruct(Ybfo entry u _ ns p M J Nn Pe ltac:(change(0<=w2n ns);lia)ltac:(lia)Loop)
as(Q&Bound&G&Outside).
set(bytes:=33*(w2n ns-w2n(n2w 0:word 64)))in*.
assert(Room:heapEnd+100<dimword 64)by(vm_compute;reflexivity).
destruct(YcX _ _ _ _ Inc)as(v&_& ->).
exists(p+n2w bytes)%w;split.
- apply YcJ;[discriminate|unfold Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact Q].
- rewrite Yq by lia;split;[lia|split;[exact G|intros a Low;apply Outside;left;exact Low]].
Qed.

Import QaD5 Ql8 Qag.
Definition row_path {F} cmd cap cap':=forall(s t:state 64 F)p ns,
mapped s ->Ya s(strlit "p")p ->Ya s(strlit "ns")ns ->w2n p<=cap ->
evaluate(cmd,s)=(None,t) ->Ybft s t p cap'.
Lemma Ybfv {F} key shape e cmd a b:key<>strlit "p" ->key<>strlit "ns" ->
@row_path F cmd a b ->@row_path F(Dec key shape e cmd)a b.
Proof.
intros Kp Kn H s t p ns M P Ns Cap E;destruct(YdU _ _ _ _ _ _ E)as(v&u&_&Run& ->).
set(entry:=set_var key v s)in*.
assert(Keep:forall name,name<>key ->FLOOKUP(locals entry)name=FLOOKUP(locals s)name).
{ intros name Ne;unfold entry;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide _);congruence. }
destruct(H entry u p ns M ltac:(unfold Ya;rewrite Keep by congruence;exact P)
ltac:(unfold Ya;rewrite Keep by congruence;exact Ns)Cap Run)as(q&Q&Range&G&Mem).
exists q;split;[apply YcJ;assumption|auto].
Qed.
Lemma Ybfw {F} arg cmd a b:@row_path F cmd a b ->
@row_path F(DecCall(strlit "ih")One(strlit "rlp_list_header_len")[arg]cmd)a b.
Proof.
intros H s t p ns M P Ns Cap E;destruct(Yhk _ _ _ _ _ _ _ E)as
(vs&body&ls&rt&val&z&u&_&L&Measure&Run& ->).
rewrite(proj1 M)in L.
pose proof(YbDu YbDv YbDw(strlit "rlp_list_header_len")eq_refl
_ _ _ _ L(set_locals ls(dec_clock s))z _(proj1 M)Measure)as Data.
set(entry:=set_var(strlit "ih")val(set_locals(locals s)z))in*.
assert(Me:mapped entry)by exact(YQ _ _ _ _ Measure M).
destruct(H entry u p ns Me ltac:(unfold entry,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact P)
ltac:(unfold entry,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact Ns)Cap Run)as(q&Q&Range&G&Mem).
exists q;split;[apply YcJ;[discriminate|exact Q]|split;[exact Range|split]].
- exact(eq_trans G(f_equal snd Data)).
- intros addr Low;exact(eq_trans(Mem addr Low)(f_equal(fun mg=>fst mg addr)Data)).
Qed.

Definition Ybfx {F} call cap cap':=forall(s u t:state 64 F)p,mapped s ->
Ya s(strlit "p")p ->w2n p<=cap ->evaluate(call,s)=(None,u) ->evaluate(cursor_advance,u)=(None,t) ->Ybft s t p cap'.
Lemma Ybfy {F} call tail a b c:framed(strlit "ns")call=true ->
@Ybfx F call a b ->@row_path F tail b c ->
@row_path F(Seq call(Seq cursor_advance tail))a c.
Proof.
intros Safe Head Tail s t p ns M P Ns Cap E;destruct(Ya4 _ _ _ _ E)as(u&Call&Rest).
destruct(Ya4 _ _ _ _ Rest)as(z&Advance&End).
destruct(Head _ _ _ _ M P Cap Call Advance)as(q&Q&Range&G&Mem).
assert(Nz:Ya z(strlit "ns")ns)by
(unfold Ya;rewrite(Ybk(strlit "ns")cursor_advance eq_refl _ _ _ Advance Logic.I),(Ybk _ _ Safe _ _ _ Call Logic.I);exact Ns).
pose proof(YQ _ _ _ _ Advance(YQ _ _ _ _ Call M))as Mz.
destruct(Tail _ _ _ _ Mz Q Nz(proj2 Range)End)as(r&R&Bound&G' &Mem').
exists r;split;[exact R|split;[lia|split;[congruence|intros addr Low;rewrite Mem' by lia;apply Mem;exact Low]]].
Qed.
Lemma Ybfz {F} e cap:cap+9<dimword 64 ->@Ybfx F(Ybfr e)cap(cap+9).
Proof.
intros Fit s u t p M P Cap E A;destruct(Ybfs _ _ _ _ _ M P ltac:(lia)E A)as(k&B&Q&G&Mem).
exists(p+n2w k)%w;split;[exact Q|rewrite Yq by lia;split;[lia|split;[exact G|intros addr Low;apply Mem;left;exact Low]]].
Qed.
Lemma Ybg0 {F} src cap:cap+128<dimword 64 ->@Ybfx F(Ybfk src 20)cap(heapEnd+31).
Proof.
intros Fit s u t p M P Cap E A;destruct(Ybfl _ _ _ _ _ 20 M P ltac:(lia)ltac:(lia)E A)as(Q&B&G&Mem&_).
exists(p+n2w 21)%w;split;[exact Q|rewrite Yq by lia;split;[lia|split;[exact G|intros addr Low;apply Mem;left;exact Low]]].
Qed.

Lemma Ybg1 {F}:@row_path F Ybfh(heapEnd+40)(heapEnd+40).
Proof.
apply Ybfv;[discriminate|discriminate|apply Ybfw].
eapply(Ybfy(Ybfr _)_);[reflexivity|apply Ybfz;vm_compute;reflexivity|].
eapply(Ybfy(Ybfk _ 20)_);[reflexivity|apply Ybg0;vm_compute;reflexivity|].
eapply(Ybfy(Ybfr _)_);[reflexivity|apply Ybfz;vm_compute;reflexivity|].
apply Ybfv;[discriminate|discriminate|].
exact(@Ybfu F).
Qed.
Import Qa5d QcX.
Theorem Ybg2 {F} (s t:state 64 F)p:
mapped s ->Ya s(strlit "p")p ->w2n p<=heapEnd+40 ->
evaluate(Yasv,s)=(None,t) ->Ybft s t p(heapEnd+40).
Proof.
intros M P Fit E;destruct(YdU _ _ _ _ _ _ E)as(rec&u&_&R& ->).
destruct(YdU _ _ _ _ _ _ R)as(val&z&A&Body& ->).
destruct(Yg0 _ _ _ A)as(ns& ->).
lazymatch type of Body with evaluate(_,?st)=_=>set(entry:=st)in*end.
assert(Pe:Ya entry(strlit "p")p)by(unfold entry,Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;exact P).
assert(Ns:Ya entry(strlit "ns")ns)by(unfold entry,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity).
destruct(Ybg1 entry z p ns M Pe Ns Fit Body)as(q&Q&Bound&G&Mem).
exists q;split;[apply YcJ;[discriminate|apply YcJ;[discriminate|exact Q]]|auto].
Qed.
End QaD6.

Module QaD7.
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
Import QN QT QU Qc5 QQ Qfo QV1 QV0 Qbc.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import Parameters SourceSemantics.
Import QaD2 QaD4 QaP QZ Qa0 QaD QbL QaD6 QmJ Q2N Q71 Qa5d QdY QJ Qaa Qat QaE Qa35 QcK QfU.
Fixpoint closed_break(p:prog 64):bool:=
match p with Dec _ _ _ b|DecCall _ _ _ _ b=>closed_break b
|Seq a b=>closed_break a&&closed_break b|While _ _=>true|_=>falls_through p end.
Lemma Ybg3 {F} p:closed_break p=true ->forall s t:state 64 F,evaluate(p,s)<>(Some panSem.Break,t).
Proof.
induction p;intros H st final E;try solve[exact(Yio _ H _ _ _ E)|exact(YabK _ _ _ _ E)].
all:rewrite evaluate_eqn in E;cbn[evaluate_body]in E;rewrite ?fix_clock_evaluate in E.
- destruct(eval st e);[|discriminate E];destruct(bool_decide _);[|discriminate E];destruct(evaluate(p,_))as[r u]eqn:B;injection E as ->_;exact(IHp H _ _ B).
- apply Bool.andb_true_iff in H as(A&B);destruct(evaluate(p1,st))as[[r|]u]eqn:R;[injection E as ->_;exact(IHp1 A _ _ R)|exact(IHp2 B _ _ E)].
- destruct(OPT_MMAP _ _);[|discriminate E];destruct(lookup_code _ _ _)as[[b[ls sh]]|];[|discriminate E].
destruct(clock st=?0);[discriminate E|];rewrite fix_clock_evaluate in E;destruct(evaluate(b,_))as[[r|]u];[destruct r|];try discriminate E.
destruct(_&&_)%bool;[|discriminate E];destruct(evaluate(p,_))as[r z]eqn:B;injection E as ->_;exact(IHp H _ _ B).
Qed.
Definition Ybg4:=While(Cmp asm.Lower(loc "i")(loc "n"))Yasv.
End QaD7.

Module QaD8.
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
Import QN QT QU Qc5 QQ Qfo QV1 QV0 Qbc.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import Parameters SourceSemantics.
Import QaD2 QaD4 QaP QZ Qa0 QaD QbL QaD6 QmJ Q2N Q71 Qa5d QdY QJ Qaa Qat QaE QaD7 Qdl Q2U.
Lemma Ybg5 {F} (s t:state 64 F)p:
mapped s ->Ya s(strlit "p")p ->w2n p<=heapEnd+40 ->
evaluate(Ybg4,s)=(None,t) ->Ybft s t p(heapEnd+40).
Proof.
remember(clock s)as fuel;revert s Heqfuel t p;induction fuel as[fuel IH]using(well_founded_induction N.lt_wf_0).
intros s ->t p M P Fit E;rewrite evaluate_eqn in E;cbn[Ybg4 evaluate_body]in E.
destruct(eval s _)as[[[w]| |]|]eqn:Guard;try discriminate E;destruct(negb _)eqn:Go.
2:{ injection E as<-;exists p;repeat split;try assumption;try lia;auto. }
destruct(clock s=?0)eqn:Clock;[discriminate E|apply N.eqb_neq in Clock];rewrite fix_clock_evaluate in E.
apply Bool.negb_true_iff in Go;assert(NZ:w<>n2w 0)by(intro Eq;apply(proj2(bool_decide_spec _))in Eq;congruence).
destruct(lower_true _ _ _ _ Guard NZ)as(i&n&I&_).
pose proof(Yasz(dec_clock s)i I)as Inc.
destruct(evaluate(Yasv,dec_clock s))as[[r|]u]eqn:Body;rewrite ?Body in Inc.
{ destruct r;try discriminate E;try contradiction;exfalso;exact(Ybg3 Yasv eq_refl _ _ Body). }
destruct(Ybg2(dec_clock s)u p M P Fit Body)as(q&Q&Bound&G&Mem).
pose proof(evaluate_clock _ _ _ _ Body)as Fuel;change(clock u<=clock s-1)in Fuel.
destruct(IH(clock u)ltac:(lia)u eq_refl t q(YQ _ _ _ _ Body M)Q(proj2 Bound)E)
as(out&Out&Range&G' &Keep).
exists out;split;[exact Out|split;[lia|split;[exact(eq_trans G' G)|intros a Low;rewrite Keep by lia;apply Mem;exact Low]]].
Qed.

Import QaD5 Ql8 Qag Qaw QaZ Qay Qhu.
Definition Ybg6:=Yh guestFn_tx_put_access_list.
Theorem Ybg7 {F} (s t:state 64 F)dst ret:
mapped s ->Ya s(strlit "dst")dst ->w2n dst<=heapEnd+31 ->
evaluate(Ybg6,s)=(Some(panSem.Return ret),t) ->
exists bytes,1<=bytes/\w2n dst+bytes<=heapEnd+40/\ret=ValWord(n2w bytes) /\
globals t=globals s/\forall a,w2n a+8<=w2n dst ->memory t a=memory s a.
Proof.
intros M D Fit E;destruct(Ya8 _ _ _ _ _ _ _ _ E)as(vs&pc&ls&rt&pl&z&end_&_&L&Meas&Run& ->).
rewrite(proj1 M)in L.
pose proof(YbDu YbDv YbDw(strlit "access_list_payload_len")eq_refl
_ _ _ _ L(set_locals ls(dec_clock s))z _(proj1 M)Meas)as Data.
lazymatch type of Run with evaluate(_,?st)=_=>set(start:=st)in*end.
assert(Ms:mapped start)by exact(YQ _ _ _ _ Meas M).
assert(Dstart:Ya start(strlit "dst")dst)by(unfold start,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact D).
destruct(Ya8 _ _ _ _ _ _ _ _ Run)as(args&header&hs&sh&h&mid&fin&A&Lh&Header&Next& ->).
cbn[OPT_MMAP eval]in A;rewrite Dstart in A;destruct(FLOOKUP(locals start)(strlit "pl"))as[val|]in A;[injection A as<-|discriminate A].
assert(Fn:FLOOKUP Yi(strlit "rlp_encode_list_header")=Some([(strlit "dst",One);(strlit "payload_len",One)],(Yh guestFn_rlp_encode_list_header,One)))by(vm_compute;reflexivity).
unfold lookup_code in Lh;rewrite(proj1 Ms),Fn in Lh;destruct(_&&_)%bool in Lh;[injection Lh as<- <- <-|discriminate Lh].
lazymatch type of Header with evaluate(_,?st)=_=>set(entry:=st)in*end.
assert(De:Ya entry(strlit "dst")dst)by(unfold entry,Ya;cbn[set_locals locals list.ZIP list.MAP List.map];rewrite FLOOKUP_FUPDATE_LIST;reflexivity).
assert(Room:heapEnd+100<dimword 64)by(vm_compute;reflexivity).
destruct(Ybfq entry mid dst h(proj1 Ms)De ltac:(lia)Header)as(width&Small& -> &Gh&Hmem).
destruct(returned_decl _ _ _ _ _ _ _ Next)as(p&endp&Add&R& ->).
cbn[eval OPT_MMAP set_var set_locals locals]in Add;rewrite !FLOOKUP_UPDATE in Add;rewrite Dstart in Add;injection Add as<-.
rewrite(proj1 WORD_ADD_0)in R.
destruct(returned_decl _ _ _ _ _ _ _ R)as(zero&last& [= <-] &Tail& ->).
lazymatch type of Tail with evaluate(_,?st)=_=>set(first:=st)in*end.
assert(P:Ya first(strlit "p")(dst+n2w width)%w)by
(unfold first,Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;reflexivity).
assert(Df:Ya first(strlit "dst")dst)by(unfold first,Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;exact Dstart).
assert(Mf:mapped first)by exact(YQ _ entry _ _ Header Ms).
assert(Start:w2n(dst+n2w width)%w=w2n dst+width)by(apply Yq;lia).
destruct(Ydq Ybg4 _ first last ret(YL3(fun _=>false) (fun _=>False)ltac:(intros;discriminate)Ybg4 eq_refl)Tail)
as(u&Loop&End).
destruct(Ybg5 first u _ Mf P ltac:(rewrite Start;lia)Loop)as(q&Q&Bound&G&Keep).
assert(Du:Ya u(strlit "dst")dst)by(unfold Ya;rewrite(Ybk(strlit "dst")Ybg4 eq_refl _ _ _ Loop Logic.I);exact Df).
assert(Sub:eval u(Op asm.Sub[loc "p";loc "dst"])=Some(ValWord(q-dst)%w))by(cbn[eval loc OPT_MMAP];rewrite Q,Du;reflexivity).
destruct(YlZ _ _ _ _ _ Sub End)as(-> & ->).
rewrite Start in Bound;exists(w2n q-w2n dst);split;[lia|split;[lia|split]].
- rewrite<-(word_sub_w2n q dst)by(apply WORD_LS;lia);rewrite n2w_w2n;reflexivity.
- split;[exact(eq_trans G(eq_trans Gh(f_equal snd Data)))|intros addr Low].
change(memory u addr=memory s addr);rewrite Keep by(rewrite Start;lia).
exact(eq_trans(Hmem addr(or_introl Low))(f_equal(fun mg=>fst mg addr)Data)).
Qed.
End QaD8.

Module QaD9.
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
Import QdU QLj Qhu QaZ QU QaN Qam Qa7 Qc5 QJ QzE.
Local Opaque evaluate Yi.
Import QaD QbL Qa0 QaB Qa7Z Qa7a Qit Qa7Y QZ QQ Qe6 Qag QcD Qe5 Qqg QbK Qbi QcX Qhm QY QcK.
Import Parameters SourceSemantics.

Import Qip Q8K QX9 QdY Qae Qaw QcS Qg7 Qa3 ProtectedGlobal QbK.
Import Qa7c Qa7e Q2N Qa6 QaK QaG Qa7f Qgs Qhq Qwl Q3M QfU Qav QU5 QTv Qay QKJ Qa7g Q8y QrC QbD QmJ Qa7h Qa7i Qa7k Q71 Qa7l Q6s Qa3K Qy5 Qbr Qbv QmP Qb0 QkH QFu Qa7m Qbc QdR Ql8 Qfo Qmo Qa2t Qa28 Qo0 QdI QPr Qa86 Q6M QV1 Qa7p.
Definition Ybg8:=YMX(strlit "rlp_encode_bytes")[loc "p";YvX 192;YvX 200].
Import QV0 QcX.
Definition Ybg9:=match YbEh with Seq _(Seq _ q)=>q|_=>Skip end.
End QaD9.

Module QaDA.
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
Import QN QT QU Qc5 QQ Qfo QV1 QV0 Qbc.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import Parameters SourceSemantics.
Import Qa7Y QaD8 QaD6 QaD9 Qa7p Qmo Q6s QJ Qbi Qa7 QZ QaB QcK Qa0.
Definition YbgA {F} cmd cap cap':=forall(s t:state 64 F)p,mapped s ->
Ya s(strlit "p")p ->w2n p<=cap ->evaluate(cmd,s)=(None,t) ->Ybft s t p cap'.
Lemma YbgB {F} guard cmd cap cap':cap<=cap' ->@YbgA F cmd cap cap' ->
@YbgA F(If guard cmd Skip)cap cap'.
Proof.
intros Fits Step s t p M P Fit E;rewrite evaluate_eqn in E;cbn[evaluate_body]in E.
destruct(eval s guard)as[[[w]| |]|];try discriminate E;destruct(negb _);[exact(Step _ _ _ M P Fit E)|].
rewrite evaluate_eqn in E;injection E as<-;exists p;repeat split;try assumption;try lia;auto.
Qed.


Definition YbgC:=YMX(strlit "tx_put_access_list")[loc "p";YvX 208;YvX 216].
Definition YbgD:=If(Cmp asm.NotEqual(loc "t")(Const(n2w 0)))(Seq YbgC cursor_advance)Skip.
Definition YbgE:=match Ybg9 with Seq _ rest=>rest|_=>Skip end.
Lemma YbgF {F}:@YbgA F(Seq YbgC cursor_advance)(heapEnd+31)(heapEnd+40).
Proof.
intros s t p M P Fit E;destruct(Ya4 _ _ _ _ E)as(u&Call&Advance).
destruct(YbEc _ _ _ _ Call)as(vs&pc&ls&sh&val&z&Args&Look&Run& ->).
cbn[OPT_MMAP]in Args;change(eval s(loc "p")=Some(ValWord p))in P;rewrite P in Args.
destruct(eval s(YvX 208))as[r|]in Args;[|discriminate Args];destruct(eval s(YvX 216))as[n|]in Args;[injection Args as<-|discriminate Args].
assert(Fn:FLOOKUP Yi(strlit "tx_put_access_list")=Some([(strlit "dst",One);(strlit "recs",One);(strlit "n",One)],(Ybg6,One)))by(vm_compute;reflexivity).
unfold lookup_code in Look;rewrite(proj1 M),Fn in Look;destruct(_&&_)%bool in Look;[injection Look as<- <- <-|discriminate Look].
lazymatch type of Run with evaluate(_,?st)=_=>set(entry:=st)in*end.
assert(D:Ya entry(strlit "dst")p)by(unfold entry,Ya;cbn[set_locals locals list.ZIP list.MAP List.map];rewrite FLOOKUP_FUPDATE_LIST;reflexivity).
destruct(Ybg7 entry z p val M D Fit Run)as(k&Lo&Hi& -> &G&Mem).
destruct(YbEd _ _ _ _ k P Advance)as(Q&Gt&Mt).
assert(Room:heapEnd+40<dimword 64)by(vm_compute;reflexivity).
exists(p+n2w k)%w;split;[exact Q|rewrite Yq by lia;split;[lia|split;[exact(eq_trans Gt G)|intros addr H;rewrite Mt;apply Mem;exact H]]].
Qed.
End QaDA.

Module QaDB.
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
Import QN QT QU Qc5 QQ Qfo QV1 QV0 Qbc.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import Parameters SourceSemantics.
Import QaD2 QaD4 QaP QZ Qa0 QaD QbL QaD6 QmJ Q2N Q71 Qa5d QdY QJ Qaa Qat QaE QaD7 Qdl Q2U QaDA QcK QaZ Qaw Qay Qhu.
Definition YbgG:=Yh guestFn_tx_put_blob_hashes.
Definition YbgH:exp 64:=Op asm.Add[loc "buf";Panop Mul[loc "i";Const(n2w 32)]].
Definition YbgI:prog 64:=Assign Local(strlit "i")(increment(strlit "i")(n2w 1)).
Definition blob_row:=Seq(Ybfk YbgH 32)(Seq cursor_advance YbgI).
Definition YbgJ:=While(Cmp asm.Lower(loc "i")(loc "n"))blob_row.
Lemma YbgK {F} cap:heapEnd+31<=cap ->cap+128<dimword 64 ->@YbgA F blob_row cap cap.
Proof.
intros Lo Fit s t p M P Cap E;destruct(Ya4 _ _ _ _ E)as(u&A&More).
destruct(Ya4 _ _ _ _ More)as(z&Adv&Inc).
destruct(Ybfl _ _ _ _ _ 32 M P ltac:(lia)ltac:(lia)A Adv)as(Q&Bound&G&Mem&_).
destruct(YcX _ _ _ _ Inc)as(v&_& ->).
exists(p+n2w 33)%w;split;[unfold Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact Q|].
rewrite Yq by lia;split;[lia|split;[exact G|intros addr H;apply Mem;left;exact H]].
Qed.
Lemma YbgL {F} g row cap:falls_through row=true ->@YbgA F row cap cap ->@YbgA F(While g row)cap cap.
Proof.
intros Falls Head s;remember(clock s)as fuel;revert s Heqfuel.
induction fuel as[fuel IH]using(well_founded_induction N.lt_wf_0);intros s ->t p M P Fit E.
rewrite evaluate_eqn in E;cbn[evaluate_body]in E;destruct(eval s g)as[[[w]| |]|];try discriminate E;destruct(negb _).
2:{ injection E as<-;exists p;repeat split;try assumption;try lia;auto. }
destruct(clock s=?0)eqn:Clock;[discriminate E|apply N.eqb_neq in Clock];rewrite fix_clock_evaluate in E.
destruct(evaluate(row,dec_clock s))as[[r|]u]eqn:Body.
{ pose proof(Yio row Falls _ _ _ Body)as Ord;destruct r;discriminate E||contradiction. }
destruct(Head(dec_clock s)u p M P Fit Body)as(q&Q&Range&G&Mem).
pose proof(evaluate_clock _ _ _ _ Body)as Fuel;change(clock u<=clock s-1)in Fuel.
destruct(IH(clock u)ltac:(lia)u eq_refl t q(YQ _ _ _ _ Body M)Q(proj2 Range)E)
as(out&Out&Bound&Gu&Keep).
exists out;split;[exact Out|split;[lia|split;[exact(eq_trans Gu G)|intros addr H;rewrite Keep by lia;apply Mem;exact H]]].
Qed.

Import QaD5 Qae Qdy.
Definition YbgM(size:exp 64)rows:prog 64:=
DecCall(strlit "w")One(strlit "rlp_encode_list_header")[loc "dst";size]
(Dec(strlit "p")One(Op asm.Add[loc "dst";loc "w"])
(Dec(strlit "i")One(Const(n2w 0))(Seq rows(panLang.Return(Op asm.Sub[loc "p";loc "dst"]))))).
Definition YbgN {F} (s t:state 64 F) (base p:word 64)cap:=
exists q,Ya t(strlit "p")q/\w2n p<=w2n q<=cap/\globals t=globals s/\
forall addr,w2n addr+8<=w2n base ->memory t addr=memory s addr.
Definition YOY {F} rows cap cap':=forall(s t:state 64 F)base top p,mapped s ->
Ya s(strlit "p")p ->w2n base<=w2n p<=cap ->
FLOOKUP(globals s)(strlit "heap_ptr")=Some(ValWord top) ->w2n base<=w2n top<=w2n Yz ->
evaluate(rows,s)=(None,t) ->YbgN s t base p cap'.
Lemma YbgO {F} rows a b:@YbgA F rows a b ->@YOY F rows a b.
Proof.
intros Cmd s t base top p M P Fit Hp Range E;destruct(Cmd s t p M P(proj2 Fit)E)as(q&Q&Pos&G&Keep).
exists q;split;[exact Q|split;[exact Pos|split;[exact G|intros addr Low;apply Keep;lia]]].
Qed.
Theorem YbgP {F} size rows cap cap' (s t:state 64 F) (base top dst:word 64)ret:
framed(strlit "dst")rows=true ->all_returns(fun _=>false)rows=true ->
@YOY F rows cap cap' ->cap<dimword 64 ->
mapped s ->Ya s(strlit "dst")dst ->w2n base<=w2n dst ->w2n dst+9<=cap ->
FLOOKUP(globals s)(strlit "heap_ptr")=Some(ValWord top) ->w2n base<=w2n top<=w2n Yz ->
evaluate(YbgM size rows,s)=(Some(panSem.Return ret),t) ->
exists bytes,1<=bytes/\w2n dst+bytes<=cap' /\ret=ValWord(n2w bytes) /\globals t=globals s/\
forall addr,w2n addr+8<=w2n base ->memory t addr=memory s addr.
Proof.
intros Fr NoReturn Cursor Room M D Low Fit Hp Limits Run.
destruct(Ya8 _ _ _ _ _ _ _ _ Run)as(args&header&hs&sh&h&mid&fin&A&Lh&Header&Next& ->).
cbn[OPT_MMAP]in A;change(eval s(loc "dst")=Some(ValWord dst))in D;rewrite D in A;destruct(eval s size)as[v|]in A;[injection A as<-|discriminate A].
assert(Fn:FLOOKUP Yi(strlit "rlp_encode_list_header")=Some([(strlit "dst",One);(strlit "payload_len",One)],(Yh guestFn_rlp_encode_list_header,One)))by(vm_compute;reflexivity).
unfold lookup_code in Lh;rewrite(proj1 M),Fn in Lh;destruct(_&&_)%bool in Lh;[injection Lh as<- <- <-|discriminate Lh].
lazymatch type of Header with evaluate(_,?st)=_=>set(entry:=st)in*end.
assert(De:Ya entry(strlit "dst")dst)by(unfold entry,Ya;cbn[set_locals locals list.ZIP list.MAP List.map];rewrite FLOOKUP_FUPDATE_LIST;reflexivity).
destruct(Ybfq entry mid dst h(proj1 M)De ltac:(lia)Header)as(width&Small& -> &Gh&Hmem).
destruct(returned_decl _ _ _ _ _ _ _ Next)as(p&endp&Add&R& ->).
cbn[loc eval OPT_MMAP set_var set_locals locals]in Add;rewrite !FLOOKUP_UPDATE in Add;change(Ya s(strlit "dst")dst)in D;rewrite D in Add;injection Add as<-.
rewrite(proj1 WORD_ADD_0)in R.
destruct(returned_decl _ _ _ _ _ _ _ R)as(zero&last& [= <-] &Tail& ->).
lazymatch type of Tail with evaluate(_,?st)=_=>set(first:=st)in*end.
assert(P:Ya first(strlit "p")(dst+n2w width)%w)by(unfold first,Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;reflexivity).
assert(Df:Ya first(strlit "dst")dst)by(unfold first,Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;exact D).
assert(Mf:mapped first)by exact(YQ _ entry _ _ Header M).
assert(Pos:w2n(dst+n2w width)%w=w2n dst+width)by(apply Yq;lia).
destruct(Ydq rows _ first last ret(YL3(fun _=>false) (fun _=>False)ltac:(intros;discriminate)rows NoReturn)Tail)as(u&Loop&End).
assert(Hf:FLOOKUP(globals first)(strlit "heap_ptr")=Some(ValWord top))by(change(FLOOKUP(globals mid)(strlit "heap_ptr")=Some(ValWord top));rewrite Gh;exact Hp).
destruct(Cursor first u base top _ Mf P ltac:(rewrite Pos;lia)Hf Limits Loop)as(q&Q&Bound&G&Keep).
assert(Du:Ya u(strlit "dst")dst)by(unfold Ya;rewrite(Ybk _ _ Fr _ _ _ Loop Logic.I);exact Df).
assert(Sub:eval u(Op asm.Sub[loc "p";loc "dst"])=Some(ValWord(q-dst)%w))by(cbn[eval loc OPT_MMAP];rewrite Q,Du;reflexivity).
destruct(YlZ _ _ _ _ _ Sub End)as(-> & ->).
rewrite Pos in Bound;exists(w2n q-w2n dst);split;[lia|split;[lia|split]].
- rewrite<-(word_sub_w2n q dst)by(apply WORD_LS;lia);rewrite n2w_w2n;reflexivity.
- split;[exact(eq_trans G Gh)|intros addr H;change(memory u addr=memory s addr);rewrite Keep by exact H;apply Hmem;left;lia].
Qed.

Definition YbgQ {F} func a b:=forall(s t:state 64 F) (base top dst:word 64)ret,mapped s ->
Ya s(strlit "dst")dst ->w2n base<=w2n dst<=a ->
FLOOKUP(globals s)(strlit "heap_ptr")=Some(ValWord top) ->w2n base<=w2n top<=w2n Yz ->
evaluate(func,s)=(Some(panSem.Return ret),t) ->
exists bytes,1<=bytes/\w2n dst+bytes<=b/\ret=ValWord(n2w bytes) /\globals t=globals s/\
forall addr,w2n addr+8<=w2n base ->memory t addr=memory s addr.
Theorem YbgR {F}:@YbgQ F YbgG(heapEnd+73)(heapEnd+82).
Proof.
intros s t base top dst ret M D B Hp Range E.
eapply(YbgP(Panop Mul[Const(n2w 33);loc "n"])YbgJ(heapEnd+82) (heapEnd+82)s t base top dst ret);
[reflexivity|reflexivity|apply YbgO,YbgL;[reflexivity|apply YbgK;vm_compute;discriminate||reflexivity]|
vm_compute;reflexivity|exact M|exact D|lia|lia|exact Hp|exact Range|exact E].
Qed.
End QaDB.

Module QaDC.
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
Import QN QT QU Qc5 QQ Qfo QV1 QV0 Qbc.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import Parameters SourceSemantics.
Import Qa7Y QaD8 QaD6 QaD9 Qa7p Qmo Q6s QJ Qbi Qa7 QZ QaB QcK Qa0 QaDA Qa7o QaDB Qae QaP.
Lemma YbgS {F} call tail a b c:
@YOY F(Seq call cursor_advance)a b ->@YOY F tail b c ->
@YOY F(Seq call(Seq cursor_advance tail))a c.
Proof.
intros H T s t base top p M P Pos Hp Range E;destruct(Ya4 _ _ _ _ E)as(u&Call&Rest).
destruct(Ya4 _ _ _ _ Rest)as(z&A&End).
assert(Pair:evaluate(Seq call cursor_advance,s)=(None,z))by(rewrite evaluate_eqn;cbn[evaluate_body];rewrite fix_clock_evaluate,Call;exact A).
destruct(H s z base top p M P Pos Hp Range Pair)as(q&Q&B&G&Keep).
destruct(T z t base top q(YQ _ _ _ _ Pair M)Q ltac:(lia)ltac:(rewrite G;exact Hp)Range End)as(r&R&B' &G' &Keep').
exists r;split;[exact R|split;[lia|split;[congruence|intros addr Low;exact(eq_trans(Keep' addr Low)(Keep addr Low))]]].
Qed.
Lemma YbgT {F} e a:a+56<dimword 64 ->@YOY F(Seq(YbEP e)cursor_advance)a(a+33).
Proof.
intros Room s t base top p M P Pos Hp Range E;destruct(Ya4 _ _ _ _ E)as(u&Call&Step).
destruct(YbEQ s u t base p top e(proj1 M)P Hp Range(proj1 Pos)ltac:(lia)Call Step)
as(n&Small&Q&G&Keep).
exists(p+n2w n)%w;split;[exact Q|rewrite Yq by lia;split;[lia|auto]].
Qed.
Definition YbgU f x y:=YMX f[loc "p";x;y].
Lemma YbgV {F} f x y arg1 arg2 func a b:
FLOOKUP Yi f=Some([(strlit "dst",One);(arg1,One);(arg2,One)],(func,One)) ->
arg1<>strlit "dst" ->arg2<>strlit "dst" ->b<dimword 64 ->@YbgQ F func a b ->
@YOY F(Seq(YbgU f x y)cursor_advance)a b.
Proof.
intros Fn K1 K2 Room Output s t base top p M P Pos Hp Range E;destruct(Ya4 _ _ _ _ E)as(u&Call&Advance).
destruct(YbEc _ _ _ _ Call)as(vs&pc&ls&sh&val&z&Args&Look&Run& ->).
cbn[OPT_MMAP]in Args;change(eval s(loc "p")=Some(ValWord p))in P;rewrite P in Args.
destruct(eval s x)as[v|]in Args;[|discriminate Args];destruct(eval s y)as[w|]in Args;[injection Args as<-|discriminate Args].
unfold lookup_code in Look;rewrite(proj1 M),Fn in Look;destruct(_&&_)%bool in Look;[injection Look as<- <- <-|discriminate Look].
lazymatch type of Run with evaluate(_,?st)=_=>set(entry:=st)in*end.
assert(D:Ya entry(strlit "dst")p).
{ unfold entry,Ya;cbn[set_locals locals list.ZIP list.MAP List.map];rewrite FLOOKUP_FUPDATE_LIST;
cbn;repeat match goal with|- context[if ?z then _ else _]=>destruct z;try congruence end;reflexivity. }
destruct(Output entry z base top p val M D Pos Hp Range Run)as(k&Lo&Hi& -> &G&Mem).
destruct(YbEd _ _ _ _ k P Advance)as(Q&Gt&Mt).
exists(p+n2w k)%w;split;[exact Q|rewrite Yq by lia;split;[lia|split;[exact(eq_trans Gt G)|intros addr H;rewrite Mt;exact(Mem addr H)]]].
Qed.
Lemma YbgW {F} guard cmd a b:a<=b ->@YOY F cmd a b ->
@YOY F(If guard cmd Skip)a b.
Proof.
intros Fit H s t base top p M P Pos Hp Range E;rewrite evaluate_eqn in E;cbn[evaluate_body]in E.
destruct(eval s guard)as[[[w]| |]|];try discriminate E;destruct(negb _);[exact(H s t base top p M P Pos Hp Range E)|].
rewrite evaluate_eqn in E;injection E as<-;exists p;repeat split;try assumption;try lia;auto.
Qed.
Import Qay Qo0.




Definition YbgX:=match YbgE with Seq f _=>f|_=>Skip end.
Definition YbgY:=match YbgE with Seq _ rest=>rest|_=>Skip end.
End QaDC.

Module QaDD.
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
Import QN QT QU Qc5 QQ Qfo QV1 QV0 Qbc.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import Parameters SourceSemantics.
Import Qa7Y QaD8 QaD6 QaD9 Qa7p Qmo Q6s QJ Qbi Qa7 QZ QaB QcK Qa0 QaDA Qa7o QaDB Qae QaP QaDC QaD5 QaD4 Qa5d Ql8 Qag QaD QbL Qeg Qa2l Qaw.
Definition YbgZ:=Yh guestFn_tx_put_authorizations.
Definition auth_row:=snd(YaVn guestFn_tx_put_authorizations).
Definition Ybga:=While(Cmp asm.Lower(loc "i")(loc "n"))auth_row.

Lemma Ybgb {F} e a:a+9<dimword 64 ->@YOY F(YYR e)a(a+9).
Proof.
intros Room;apply YbgO;intros s t p M P Fit E.
destruct(YbEJ _ _ _ _(proj1 M)P ltac:(lia)E)as(k&B&Q&G&Mem).
exists(p+n2w k)%w;split;[exact Q|rewrite Yq by lia;split;[lia|split;[exact G|intros addr H;apply Mem;left;exact H]]].
Qed.
Lemma Ybgc {F} call a b:@Ybfx F call a b ->@YOY F(Seq call cursor_advance)a b.
Proof. intros Pair;apply YbgO;intros s t p M P Fit E;destruct(Ya4 _ _ _ _ E)as(u&A&B);exact(Pair s u t p M P Fit A B). Qed.
Lemma Ybgd {F} name sh e cmd a b:name<>strlit "p" ->@YOY F cmd a b ->@YOY F(Dec name sh e cmd)a b.
Proof.
intros K Cmd s t base top p M P Pos Hp Range E;destruct(YdU _ _ _ _ _ _ E)as(v&u&_&Body& ->).
set(entry:=set_var name v s)in*.
assert(Pe:Ya entry(strlit "p")p)by(unfold entry,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide _);congruence||exact P).
destruct(Cmd entry u base top p M Pe Pos Hp Range Body)as(q&Q&B&G&Keep).
exists q;split;[apply YcJ;assumption|auto].
Qed.
Lemma Ybge {F} name sh f es cmd a b:name<>strlit "p" ->reader_env YbDv f=true ->
@YOY F cmd a b ->@YOY F(DecCall name sh f es cmd)a b.
Proof.
intros K Read H s t base top p M P Pos Hp Range E;destruct(Yhk _ _ _ _ _ _ _ E)as
(vs&body&ls&rt&val&z&u&_&L&Measure&Run& ->).
rewrite(proj1 M)in L;pose proof(YbDu YbDv YbDw f Read _ _ _ _ L(set_locals ls(dec_clock s))z _(proj1 M)Measure)as Data.
set(entry:=set_var name val(set_locals(locals s)z))in*.
assert(Pe:Ya entry(strlit "p")p)by(unfold entry,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide _);congruence||exact P).
assert(Gz:globals z=globals s)by exact(f_equal snd Data).
destruct(H entry u base top p(YQ _ _ _ _ Measure M)Pe Pos ltac:(change(FLOOKUP(globals z)(strlit "heap_ptr")=Some(ValWord top));rewrite Gz;exact Hp)Range Run)
as(q&Q&B&G&Mem).
exists q;split;[apply YcJ;assumption|split;[exact B|split;[exact(eq_trans G Gz)|intros addr Low;exact(eq_trans(Mem addr Low)(f_equal(fun mg=>fst mg addr)Data))]]].
Qed.
Lemma Ybgf {F} name e cap:name<>strlit "p" ->@YOY F(Assign Local name e)cap cap.
Proof.
intros K s t base top p M P Fit Hp Range E;destruct(YcX _ _ _ _ E)as(v&_& ->).
exists p;split;[unfold Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide _);congruence||exact P|];repeat split;try lia;auto.
Qed.
Lemma Ybgg {F}:@YOY F auth_row(heapEnd+115)(heapEnd+115).
Proof.
apply Ybgd;[discriminate|apply Ybge;[discriminate|reflexivity|]].
eapply(YbgS(Ybfr _)_);[apply Ybgc,Ybfz;vm_compute;reflexivity|].
eapply(YbgS(YbEP _)_);[apply YbgT;vm_compute;reflexivity|].
eapply(YbgS(Ybfk _ 20)_);[apply Ybgc,Ybg0;vm_compute;reflexivity|].
do 2(eapply(YbgS(YMX(strlit "rlp_encode_word")_)_);[apply Ybgb;vm_compute;reflexivity|]).
do 2(eapply(YbgS(YbEP _)_);[apply YbgT;vm_compute;reflexivity|]).
apply Ybgf;discriminate.
Qed.

Lemma Ybgh {F} g row cap:falls_through row=true ->@YOY F row cap cap ->@YOY F(While g row)cap cap.
Proof.
intros Falls Head s;remember(clock s)as fuel;revert s Heqfuel.
induction fuel as[fuel IH]using(well_founded_induction N.lt_wf_0);intros s ->t base top p M P Pos Hp Range E.
rewrite evaluate_eqn in E;cbn[evaluate_body]in E;destruct(eval s g)as[[[w]| |]|];try discriminate E;destruct(negb _).
2:{ injection E as<-;exists p;repeat split;try assumption;try lia;auto. }
destruct(clock s=?0)eqn:Clock;[discriminate E|apply N.eqb_neq in Clock];rewrite fix_clock_evaluate in E.
destruct(evaluate(row,dec_clock s))as[[r|]u]eqn:Body.
{ pose proof(Yio row Falls _ _ _ Body)as Ord;destruct r;discriminate E||contradiction. }
destruct(Head(dec_clock s)u base top p M P Pos Hp Range Body)as(q&Q&B&G&Mem).
pose proof(evaluate_clock _ _ _ _ Body)as Fuel;change(clock u<=clock s-1)in Fuel.
destruct(IH(clock u)ltac:(lia)u eq_refl t base top q(YQ _ _ _ _ Body M)Q ltac:(lia)
ltac:(rewrite G;exact Hp)Range E)as(out&Out&Bound&Gu&Keep).
exists out;split;[exact Out|split;[lia|split;[exact(eq_trans Gu G)|intros addr H;exact(eq_trans(Keep addr H)(Mem addr H))]]].
Qed.
Theorem Ybgi {F}:@YbgQ F YbgZ(heapEnd+82)(heapEnd+115).
Proof.
intros s t base top dst ret M D Pos Hp Range Run.
destruct(Ya8 _ _ _ _ _ _ _ _ Run)as(vs&body&ls&sh&v&z&u&_&L&Measure&Rest& ->).
rewrite(proj1 M)in L;pose proof(YbDu YbDv YbDw(strlit "auth_list_payload_len")eq_refl
_ _ _ _ L(set_locals ls(dec_clock s))z _(proj1 M)Measure)as Data.
lazymatch type of Rest with evaluate(_,?st)=_=>set(entry:=st)in*end.
assert(De:Ya entry(strlit "dst")dst)by(unfold entry,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact D).
assert(Gz:globals z=globals s)by exact(f_equal snd Data).
assert(He:FLOOKUP(globals entry)(strlit "heap_ptr")=Some(ValWord top))by(change(FLOOKUP(globals z)(strlit "heap_ptr")=Some(ValWord top));rewrite Gz;exact Hp).
destruct(YbgP(loc "total")Ybga(heapEnd+115)(heapEnd+115)entry u base top dst ret
eq_refl eq_refl(Ybgh _ auth_row _ eq_refl(@Ybgg F))ltac:(vm_compute;reflexivity)
(YQ _ _ _ _ Measure M)De(proj1 Pos)ltac:(lia)He Range Rest)as(k&Small&Bound&R&G&Keep).
exists k;split;[exact Small|split;[exact Bound|split;[exact R|split;[exact(eq_trans G Gz)|intros addr H;exact(eq_trans(Keep addr H)(f_equal(fun mg=>fst mg addr)Data))]]]].
Qed.
Definition Ybgj:=match YbgY with Seq field _=>field|_=>Skip end.
Definition Ybgk:=match YbgY with Seq _ tail=>tail|_=>Skip end.
End QaDD.

Module QaDE.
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
Import QN QT QU Qc5 QQ Qfo QV1 QV0 Qbc.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import Parameters SourceSemantics.
Import Qa7Y QaD8 QaD6 QaD9 Qa7p Qmo Q6s QJ Qbi Qa7 QZ QaB QcK Qa0 QaDA Qa7o QaDB Qae QaP QaDC QaD5 QaD4 Qa5d Ql8 Qag QaD QbL Qeg Qa2l Qaw QaDD.
Definition Ybgl:=match Ybgk with Seq p _=>p|_=>Skip end.
Definition Ybgm:=match Ybgk with Seq _ p=>p|_=>Skip end.
Definition Ybgn:=match Ybgm with Seq p _=>p|_=>Skip end.
Definition Ybgo:=match Ybgm with Seq _ p=>p|_=>Skip end.
Lemma Ybgp {F}:@YOY F Ybgl(heapEnd+115)(heapEnd+214).
Proof.
apply YbgW;[lia|].
do 2(eapply(YbgS(YbEP _)_);[apply YbgT;vm_compute;reflexivity|]).
apply YbgT;vm_compute;reflexivity.
Qed.
Definition Ybgq:prog 64:=Seq(StoreByte(loc "p")(Const(n2w 128)))
(Seq(StoreByte(increment(strlit "p")(n2w 1))(Const(n2w 128)))(Assign Local(strlit "p")(increment(strlit "p")(n2w 2)))).
Lemma Ybgr {F} a:a+2<dimword 64 ->@YOY F Ybgq a(a+2).
Proof.
intros Room s t base top p M P Pos Hp Range E;destruct(Ya4 _ _ _ _ E)as(u&A&Tail);destruct(Ya4 _ _ _ _ Tail)as(z&B&Adv).
destruct(YEE(loc "p")_ s u p(w2n p)1 P ltac:(lia)A)as(Lu&Gu&Mu).
assert(Pu:Ya u(strlit "p")p)by(unfold Ya;rewrite Lu;exact P).
pose proof(Ybd u _ _(n2w 1)Pu)as Ad.
assert(One:w2n(p+n2w 1)%w=w2n p+1)by(apply Yq;lia).
destruct(YEE _ _ u z _(w2n p+1)1 Ad ltac:(rewrite One;lia)B)as(Lz&Gz&Mz).
assert(Pz:Ya z(strlit "p")p)by(unfold Ya;rewrite Lz;exact Pu).
destruct(YcX _ _ _ _ Adv)as(v&V& ->);rewrite(Ybd _ _ _ _ Pz)in V;injection V as<-.
exists(p+n2w 2)%w;split;[unfold Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity|].
rewrite Yq by lia;split;[lia|split;[exact(eq_trans Gz Gu)|intros addr H;change(memory z addr=memory s addr);rewrite Mz by(left;lia);apply Mu;left;lia]].
Qed.
Lemma Ybgs {F}:@YOY F Ybgn(heapEnd+214)(heapEnd+225).
Proof.
apply YbgW;[lia|].
eapply(YbgS(YMX(strlit "rlp_encode_word")_)_);[apply Ybgb|apply Ybgr];vm_compute;reflexivity.
Qed.
Import QqA Qo0 Qay.
Lemma Ybgt {F}:@YaXS F Ybgn.
Proof.
intros s t v E;change(evaluate(If(Cmp asm.Equal(loc "mode")(Const(n2w 2)))(Seq(YMX(strlit "rlp_encode_word")[loc "p";loc "chain_id"])(Seq cursor_advance Ybgq))Skip,s)=(Some(panSem.Return v),t))in E;rewrite evaluate_eqn in E;cbn[evaluate_body]in E;
destruct(eval s _)as[[[w]| |]|];try discriminate E;destruct(negb _).
2:{ rewrite(evaluate_eqn Skip)in E;discriminate E. }
destruct(YaD(YMX(strlit "rlp_encode_word")[loc "p";loc "chain_id"])_ _ _ _ eq_refl E)as(u&_&Tail).
destruct(YaD cursor_advance _ _ _ _ eq_refl Tail)as(z&_&End).
pose proof(Ya3b Ybgq z eq_refl)as Ordinary;rewrite End in Ordinary;exact Ordinary.
Qed.
End QaDE.

Module QaDF.
Import QaD1.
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
Import QN QT QU Qc5 QQ Qfo QV1 QV0 Qbc.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import Parameters SourceSemantics.
Import Qa7Y QaD8 QaD6 QaD9 Qa7p Qmo Q6s QJ Qbi Qa7 QZ QcK Qa0 QaDA Qa7o QaDB Qae QaP QaDC QaD5 QaD4 Qa5d Ql8 QaD QbL Qeg Qa2l Qaw QaDD QaDE Qm3 Qa7m Qgs Qay QaZ Qa7f QaB Qo0 QqA Qag.
Definition Ybgu:prog 64:=If(Cmp asm.NotEqual(loc "t")(Const(n2w 0)))
(Seq(Assign Local(strlit "start")(Op asm.Sub[loc "start";Const(n2w 1)]))(StoreByte(loc "start")(loc "t")))Skip.
Lemma Ybgv {F} (s t:state 64 F) (base start:word 64):
Ya s(strlit "start")start ->w2n base<w2n start ->
evaluate(Ybgu,s)=(None,t) ->globals t=globals s/\forall addr,w2n addr+8<=w2n base ->memory t addr=memory s addr.
Proof.
intros P Low E;unfold Ybgu in E;rewrite evaluate_eqn in E;cbn[evaluate_body]in E.
destruct(eval s _)as[[[w]| |]|];try discriminate E;destruct(negb _).
2:{ rewrite(evaluate_eqn Skip)in E;injection E as<-;auto. }
destruct(Ya4 _ _ _ _ E)as(u&A&B);destruct(YcX _ _ _ _ A)as(val&Sub& ->).
cbn[eval loc OPT_MMAP]in Sub;rewrite P in Sub;injection Sub as<-.
set(dst:=(start-n2w 1)%w).
assert(Pos:w2n dst=w2n start-1)by(unfold dst;rewrite word_sub_w2n;[reflexivity|apply WORD_LS;change(1<=w2n start);lia]).
lazymatch type of B with evaluate(_,?st)=_=>set(entry:=st)in*end.
assert(D:Ya entry(strlit "start")dst)by(unfold entry,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity).
destruct(YEE(loc "start")_ _ _ dst(w2n dst)1 D ltac:(lia)B)as(_&G&Mem).
split;[exact G|intros addr H;apply Mem;left;lia].
Qed.
Lemma Ybgw {F}:@YaXS F Ybgu.
Proof.
intros s t ret E;unfold Ybgu in E;rewrite evaluate_eqn in E;cbn[evaluate_body]in E.
destruct(eval s _)as[[[w]| |]|];try discriminate E;destruct(negb _);[|rewrite(evaluate_eqn Skip)in E;discriminate E].
lazymatch type of E with evaluate(?cmd,_)=_=>pose proof(Ya3b cmd s eq_refl)as X end;rewrite E in X;exact X.
Qed.
Lemma Ybgx {F} (s t:state 64 F) (base:word 64)ret:
code s=Yi ->Ya s(strlit "body")(base+n2w 10)%w ->w2n base+20<dimword 64 ->
evaluate(Ybgo,s)=(Some(panSem.Return ret),t) ->
(forall p,Ya s(strlit "p")p ->256<=w2n base ->w2n base+10<=w2n p<=heapEnd+225 ->Ybfe base ret) /\
(globals t=globals s/\forall addr,w2n addr+8<=w2n base ->memory t addr=memory s addr).
Proof.
intros C B Fit E;destruct(returned_decl _ _ _ _ _ _ _ E)as(val&u&Sub&Run& ->).
destruct(Yw9 _ _ _ _ Sub)as(len& ->).
set(s1:=set_var(strlit "payload_len")(ValWord len)s)in*.
destruct(Ya8 _ _ _ _ _ _ _ _ Run)as(vs&pc&ls&rt&h&z&last&Args&Look&Measure&Next& ->).
cbn[OPT_MMAP eval]in Args;unfold s1 in Args;cbn[set_var set_locals locals]in Args;rewrite FLOOKUP_UPDATE in Args;injection Args as<-.
assert(Fn:FLOOKUP Yi(strlit "rlp_list_header_len")=Some([(strlit "payload_len",One)],(Yh guestFn_rlp_list_header_len,One)))by(vm_compute;reflexivity).
change(code s1)with(code s)in Look;rewrite C in Look.
pose proof(YbDu YbDv YbDw(strlit "rlp_list_header_len")eq_refl _ _ _ _ Look(set_locals ls(dec_clock s1))z _ C Measure)as Data.
unfold lookup_code in Look;rewrite Fn in Look;destruct(_&&_)%bool in Look;[injection Look as<- <- <-|discriminate Look].
lazymatch type of Measure with evaluate(_,?st)=_=>set(entry:=st)in*end.
assert(L:Ya entry(strlit "payload_len")len)by(unfold entry,Ya;cbn[set_locals locals list.ZIP list.MAP List.map];rewrite FLOOKUP_FUPDATE_LIST;reflexivity).
destruct(YbEj entry z len h C L Measure)as(width&Small& ->).
destruct(returned_decl _ _ _ _ _ _ _ Next)as(start&final&V&Tail& ->).
unfold s1 in V;cbn[eval loc OPT_MMAP set_var set_locals locals]in V;rewrite !FLOOKUP_UPDATE in V;rewrite B in V;injection V as<-.
set(dst:=(base+n2w 10-n2w width)%w).
assert(B10:w2n(base+n2w 10)%w=w2n base+10)by(apply Yq;lia).
assert(W:w2n(n2w width:word 64)=width)by(rewrite w2n_n2w,N.mod_small;[reflexivity|lia]).
assert(Pos:w2n dst=w2n base+10-width)by(unfold dst;rewrite word_sub_w2n;[rewrite B10,W;reflexivity|apply WORD_LS;rewrite B10,W;lia]).
lazymatch type of Tail with evaluate(_,?st)=_=>set(at_start:=st)in*end.
assert(S:Ya at_start(strlit "start")dst)by(unfold at_start,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity).
destruct(YaD(Call(Some(None,None))(strlit "rlp_encode_list_header")[loc "start";loc "payload_len"])_ _ _ _ eq_refl Tail)as(a&Call&After).
destruct(YbC _ _ _ _ _ Call Logic.I)as(args&hd&hs&sh&rv&done_&A&Look&Header&_& ->).
cbn[OPT_MMAP loc eval]in A;rewrite S in A;destruct(FLOOKUP(locals at_start)(strlit "payload_len"))as[v|]in A;[injection A as<-|discriminate A].
assert(Ca:code at_start=Yi)by exact(eq_trans(evaluate_code_invariant _ _ _ _ Measure)C).
assert(Fh:FLOOKUP Yi(strlit "rlp_encode_list_header")=Some([(strlit "dst",One);(strlit "payload_len",One)],(Yh guestFn_rlp_encode_list_header,One)))by(vm_compute;reflexivity).
unfold lookup_code in Look;rewrite Ca,Fh in Look;destruct(_&&_)%bool in Look;[injection Look as<- <- <-|discriminate Look].
lazymatch type of Header with evaluate(_,?st)=_=>set(he:=st)in*end.
assert(D:Ya he(strlit "dst")dst)by(unfold he,Ya;cbn[set_locals locals list.ZIP list.MAP List.map];rewrite FLOOKUP_FUPDATE_LIST;reflexivity).
destruct(Ybfq he done_ dst rv Ca D ltac:(lia)Header)as(k&_&_&Gh&Mem).
destruct(Ydq Ybgu _ _ _ _ Ybgw After)as(post&Tag&End).
destruct(Ybgv(set_locals(locals at_start)done_)post base dst S ltac:(lia)Tag)as(Gt&Keep).
split.
{ intros p P Floor PosP.
assert(Ps:Ya at_start(strlit "p")p).
{ unfold at_start,s1,Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;exact P. }
destruct(Ybff(set_locals(locals at_start)done_)post dst p S Ps Tag)as(Ppost& [AtDst|AtPrevious]).
- apply(Ybfg post _ base dst p ret AtDst Ppost Floor ltac:(lia)PosP End).
- assert(Previous:w2n(dst-n2w 1)%w=w2n dst-1)by(rewrite word_sub_w2n;[reflexivity|apply WORD_LS;change(1<=w2n dst);lia]).
apply(Ybfg post _ base(dst-n2w 1)%w p ret AtPrevious Ppost Floor ltac:(lia)PosP End). }
rewrite evaluate_eqn in End;cbn[evaluate_body]in End;destruct(eval post _)as[res|]in End;[|discriminate End];destruct(_<=? _)in End;[injection End as _<-|discriminate End].
split;[exact(eq_trans Gt(eq_trans Gh(f_equal snd Data)))|intros addr Low].
change(memory post addr=memory s addr);rewrite Keep by exact Low.
assert(Safe:w2n addr+8<=w2n dst)by lia;exact(eq_trans(Mem addr(or_introl Safe))(f_equal(fun mg=>fst mg addr)Data)).
Qed.
End QaDF.

Module QaDG.
Import QaD1.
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
Import QN QT QU Qc5 QQ Qfo QV1 QV0 Qbc.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import Parameters SourceSemantics.
Import Qa7Y QaD8 QaD6 QaD9 Qa7p Qmo Q6s QJ Qbi Qa7 QZ QcK Qa0 QaDA Qa7o QaDB Qae QaP QaDC QaD5 QaD4 Qa5d Ql8 QaD QbL Qeg Qa2l Qaw QaDD QaDE Qm3 Qa7m Qgs Qay QaZ Qa7f QaB Qo0 QqA Qag QdR QaDF Q6M QPr QcX.
Definition Ybgy {F} cmd cap:=forall(s t:state 64 F) (base top p:word 64)ret,
mapped s ->Ya s(strlit "body")(base+n2w 10)%w ->Ya s(strlit "p")p ->
w2n base<=w2n p<=cap ->FLOOKUP(globals s)(strlit "heap_ptr")=Some(ValWord top) ->
w2n base<=w2n top<=w2n Yz ->evaluate(cmd,s)=(Some(panSem.Return ret),t) ->
(256<=w2n base ->w2n base+10<=w2n p ->Ybfe base ret) /\
globals t=globals s/\forall addr,w2n addr+8<=w2n base ->memory t addr=memory s addr.
Lemma Ybgz {F} head tail a b:@YaXS F head ->(forall(s t:state 64 F),evaluate(head,s)=(None,t) ->FLOOKUP(locals t)(strlit "body")=FLOOKUP(locals s)(strlit "body")) ->
@YOY F head a b ->@Ybgy F tail b ->@Ybgy F(Seq head tail)a.
Proof.
intros No Fr Head Tail s t base top p ret M Body P Pos Hp Range E;destruct(Ydq _ _ _ _ _ No E)as(u&H&End).
destruct(Head s u base top p M P Pos Hp Range H)as(q&Q&B&G&Mem).
assert(Bu:Ya u(strlit "body")(base+n2w 10)%w)by(unfold Ya;rewrite(Fr _ _ H);exact Body).
destruct(Tail u t base top q ret(YQ _ _ _ _ H M)Bu Q ltac:(lia)ltac:(rewrite G;exact Hp)Range End)as(Value&Gt&K).
split;[intros Lo Start;apply Value;lia|].
split;[congruence|intros addr H';exact(eq_trans(K addr H')(Mem addr H'))].
Qed.
Lemma Ybh0 {F} head tail a b:@YaXS F head ->framed(strlit "body")head=true ->
@YOY F head a b ->@Ybgy F tail b ->@Ybgy F(Seq head tail)a.
Proof. intros No Fr;apply Ybgz;[exact No|intros s t E;exact(Ybk _ _ Fr _ _ _ E Logic.I)]. Qed.
Lemma Ybh1 {F} head tail a b:falls_through head=true ->framed(strlit "body")head=true ->
@YOY F head a b ->@Ybgy F tail b ->@Ybgy F(Seq head tail)a.
Proof. intros Fh;apply Ybh0;intros s t v E;exact(Yio _ Fh _ _ _ E). Qed.
Lemma Ybh2 {F} p q r(s:state 64 F):
evaluate(Seq p(Seq q r),s)=evaluate(Seq(Seq p q)r,s).
Proof.
rewrite(evaluate_eqn(Seq p _)),(evaluate_eqn(Seq(Seq p q)r));cbn[evaluate_body];rewrite !fix_clock_evaluate,(evaluate_eqn(Seq p q));cbn[evaluate_body];rewrite fix_clock_evaluate.
destruct(evaluate(p,s))as[[v|]u];[reflexivity|rewrite(evaluate_eqn(Seq q r));cbn[evaluate_body];rewrite fix_clock_evaluate;reflexivity].
Qed.
Lemma Ybh3 {F} call tail a b:falls_through call=true ->framed(strlit "body")call=true ->
@YOY F(Seq call cursor_advance)a b ->@Ybgy F tail b ->@Ybgy F(Seq call(Seq cursor_advance tail))a.
Proof.
intros Fall Fr H T s t base top p ret M B P Pos Hp Range E;rewrite Ybh2 in E.
eapply(Ybh1(Seq call cursor_advance)tail a b);[cbn[falls_through];rewrite Fall;reflexivity|cbn[framed];rewrite Fr;reflexivity|exact H|exact T|exact M|exact B|exact P|exact Pos|exact Hp|exact Range|exact E].
Qed.
Lemma Ybh4 {F} (s t:state 64 F):evaluate(Ybgn,s)=(None,t) ->
FLOOKUP(locals t)(strlit "body")=FLOOKUP(locals s)(strlit "body").
Proof.
intro E;change(evaluate(If(Cmp asm.Equal(loc "mode")(Const(n2w 2)))(Seq(YMX(strlit "rlp_encode_word")[loc "p";loc "chain_id"])(Seq cursor_advance Ybgq))Skip,s)=(None,t))in E.
rewrite evaluate_eqn in E;cbn[evaluate_body]in E;destruct(eval s _)as[[[v]| |]|];try discriminate E;destruct(negb _).
2:{ rewrite(evaluate_eqn Skip)in E;injection E as<-;reflexivity. }
destruct(Ya4 _ _ _ _ E)as(a&Call&R);destruct(Ya4 _ _ _ _ R)as(b&Adv&Empty).
destruct(Ya4 _ _ _ _ Empty)as(c&Byte&Last);destruct(Ya4 _ _ _ _ Last)as(d&Byte2&Inc).
rewrite(Ybk(strlit "body") (Assign Local(strlit "p")(increment(strlit "p")(n2w 2)))eq_refl _ _ _ Inc Logic.I),
(Yb91 _ _ _ _ Byte2),(Yb91 _ _ _ _ Byte),(Ybk(strlit "body")cursor_advance eq_refl _ _ _ Adv Logic.I).
exact(Ybk(strlit "body") (YMX(strlit "rlp_encode_word")[loc "p";loc "chain_id"])eq_refl _ _ _ Call Logic.I).
Qed.
Lemma Ybh5 {F}:@Ybgy F Ybg9(heapEnd+31).
Proof.
apply(Ybh1 YbgD _ _(heapEnd+40));[reflexivity|reflexivity|apply YbgO,YbgB;[lia|apply YbgF]|].
apply(Ybh1 YbgX _ _(heapEnd+82));[reflexivity|reflexivity| |].
- apply YbgW;[lia|];eapply(YbgS(YbEP _)_);[apply YbgT;vm_compute;reflexivity|].
apply(YbgV _ _ _(strlit "buf")(strlit "n")YbgG);[vm_compute;reflexivity|discriminate|discriminate|vm_compute;reflexivity|apply YbgR].
- apply(Ybh1 Ybgj _ _(heapEnd+115));[reflexivity|reflexivity| |].
+apply YbgW;[lia|];apply(YbgV _ _ _(strlit "recs")(strlit "n")YbgZ);
[vm_compute;reflexivity|discriminate|discriminate|vm_compute;reflexivity|apply Ybgi].
+apply(Ybh1 Ybgl _ _(heapEnd+214));[reflexivity|reflexivity|apply Ybgp|].
apply(Ybgz Ybgn _ _(heapEnd+225));[apply Ybgt|apply Ybh4|apply Ybgs|].
intros s t base top p ret M B P Pos Hp Range E.
assert(Fit:w2n base+20<dimword 64)by(assert(w2n Yz+20<dimword 64)by(vm_compute;reflexivity);lia).
destruct(Ybgx s t base ret(proj1 M)B Fit E)as[Result Frame].
split;[intros Low Start;apply(Result p P Low);lia|exact Frame].
Qed.
End QaDG.

Module QaDH.
Import Base.
Import string.
Import words alignment.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Parameters.
Import QN QJ QU Qav QjW Qxp QmA QaCx QxD QaDG.
Open Scope N_scope.
Local Opaque evaluate.

Theorem Ybh6 {F} (root:prog 64) (start s v u:state 64 F)a b tail tag:
Ybeq a b=Some tag ->code s=Yi ->Y8 s ->
reached root start(Seq a(Seq b tail))s ->
(forall scratch frame,
eval s(Yb5O tag)=Some(ValWord scratch) ->eval s(Yb5P tag)=Some(ValWord frame) ->
w2n scratch<=scratchEnd/\ aligned 3 scratch/\ YWC scratch frame) ->
evaluate(a,s)=(None,v) ->evaluate(b,v)=(None,u) ->
reached root start tail u/\Y8 u.
Proof.
intros Match Code Arenas Site Marks First Second.
split.
- eapply reached_child;[eapply reached_child;[exact Site|exact(seq_right_run _ _ _ _ First)]|exact(seq_right_run _ _ _ _ Second)].
- apply(Yben tag s u Code Arenas Marks).
rewrite<-(Yber a b tag Match);rewrite evaluate_eqn;cbn[evaluate_body];rewrite fix_clock_evaluate,First;exact Second.
Qed.

Lemma Ybh7 {F} root(start s:state 64 F)a b tail tag:
Ybeq a b=Some tag ->reached root start(Seq a(Seq b tail))s ->
reached root start(Y1P(strlit "scratch_release") (Yb5O tag))s.
Proof.
intros Match Site.
pose proof(Yber a b tag Match)as Eq;unfold Ybem in Eq;injection Eq as A _.
rewrite<-A;eapply reached_child;[exact Site|apply seq_left_run].
Qed.
End QaDH.

Module QaDI.
Import Base Classical.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Parameters.
Import QN QU Qav Qxp QmA Qky QjW.
Open Scope N_scope.
Local Opaque evaluate.

Import extra.
Import Qcs QbJ.

Lemma Ybh8 {F} f key arg(s t:state 64 F)r:
Yb5M f key ->code s=Yi ->
evaluate(Y1P f arg,s)=(r,t) ->Y7e r ->r=None.
Proof.
intros Decl Code Run Resumes.
unfold Y1P in Run;rewrite evaluate_eqn in Run;cbn[evaluate_body]in Run.
destruct(OPT_MMAP _ _)as[values|]eqn:Args;[|injection Run as<- _;contradiction].
destruct(lookup_code _ _ _)as[[body[ls sh]]|]eqn:L;[|injection Run as<- _;contradiction].
destruct(clock s=?0)eqn:Clock;[injection Run as<- _;contradiction|].
rewrite fix_clock_evaluate in Run.
rewrite Code in L;destruct(Yd1 _ _ _ _ _ _ _ _ Decl L)as(mark&_&W& ->).
destruct(evaluate(Yb5J key,_))as[[result|]u]eqn:Body.
- rewrite(evaluate_eqn(Yb5J key))in Body;cbn[Yb5J evaluate_body]in Body;rewrite fix_clock_evaluate in Body.
rewrite(evaluate_eqn(Assign _ _ _))in Body;cbn[evaluate_body eval]in Body.
change(FLOOKUP(locals(set_locals ls(dec_clock s)))(strlit "m")=Some(ValWord mark))in W;rewrite W in Body.
destruct(is_valid_value _ _ _ _).
+rewrite evaluate_eqn in Body;cbn[evaluate_body eval]in Body;destruct(_<=?_)in Body;
injection Body as<- _;cbn[shape_of]in Run;repeat(destruct(negb _)in Run);injection Run as<- _;try contradiction;reflexivity.
+injection Body as<- _;injection Run as<- _;contradiction.
- injection Run as<- _;contradiction.
Qed.
End QaDI.

Module QaDJ.
Import Base.
Import panLang.
Import panSem panProps.
Import QN Qcs Qxp QaCx QaDI.
Local Opaque evaluate.

Lemma Ybh9 {F} tag(s t:state 64 F)r:
code s=Yi ->evaluate(Ybem tag,s)=(r,t) ->Y7e r ->r=None.
Proof.
intros Code Run Resume.
unfold Ybem in Run.
rewrite evaluate_eqn in Run;cbn[evaluate_body]in Run;rewrite fix_clock_evaluate in Run.
destruct(evaluate(Y1P _ _,s))as[[first|]u]eqn:A.
- injection Run as<- <-;discriminate(Ybh8 _ _ _ _ _ _ scratch_release_decl Code A Resume).
- exact(Ybh8 _ _ _ _ _ _ frame_release_decl
(eq_trans(evaluate_code_invariant _ _ _ _ A)Code)Run Resume).
Qed.
End QaDJ.

Module QaDK.
Import Base.
Import words alignment.
Import panLang.
Import panSem panProps.
Import Parameters.
Import QN QJ QU Qcs QrR Qkh Qav QjW QmA QaCx QxD QaDH QaDJ QaDG.
Open Scope N_scope.
Local Opaque evaluate.




Lemma YbhA {F} (s:state 64 F)a b tag lower:
Ybeq a b=Some tag ->code s=Yi ->
(forall scratch frame,eval s(Yb5O tag)=Some(ValWord scratch) ->
eval s(Yb5P tag)=Some(ValWord frame) ->
w2n scratch<=scratchEnd/\ aligned 3 scratch/\ YWC scratch frame) ->
YXm YbLJ lower(Seq a b)s.
Proof.
intros Tag Code Words r t Run Resume _ Range.
rewrite(Yber _ _ _ Tag)in Run.
pose proof(Ybh9 _ _ _ _ Code Run Resume)as ->.
exact(Yben _ _ _ Code Range Words Run).
Qed.
End QaDK.

Module Qai.
Import Base Classical.
Import words.
Import list.
Import extra.
Import finite_map alist.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QJ QbX Qaf Qbu ProtectedGlobal.
Import string.
Open Scope N_scope.


Import Qah Qcv.
Import Parameters.
Import Qcs Qqh QaM QqD QrR Qao Qor Qa9O Qav Qdy QbJ Qr4 Qkh QiY Qiq Qax.
Local Opaque Yi guestAst evaluate.
Import alignment.
Import Qw0 QxD QaCz QaCx QaDH QaDK Qxp QmA QaDJ QaDG QjW.

Definition YD {F} root(start:state 64 F)lower:=forall p s f args b ls sh,
complete_pairs p=true ->
reached root start p s ->YN p f args ->QJ.entry_call s f args b ls sh ->
lower<=clock s ->Y8 s ->YazH f(set_locals ls(dec_clock s)).

Definition YC {F} root(start:state 64 F)lower:=forall tag s scratch frame,
reached root start(Y1P(strlit "scratch_release") (Yb5O tag))s ->
lower<=clock s ->
eval s(Yb5O tag)=Some(ValWord scratch) ->
eval s(Yb5P tag)=Some(ValWord frame) ->
w2n scratch<=scratchEnd/\ aligned 3 scratch/\ YWC scratch frame.

Section Post.
Context {F:Type} (root:prog 64) (start:state 64 F).
Variable lower:N.
Hypothesis Code:code start=Yi.
Hypothesis Base:base_addr start=n2w sourceBase.
Hypothesis Release:YD root start lower.
Lemma YbhB p s q u:complete_pairs p=true ->reached root start p s ->YbLL p s q u ->
YXm YbLJ lower q u.
Proof.
intros Complete Site(f&args&ls&sh&In&Here&Enter& ->)r t E Ok Low Arena.
pose proof(YP _ _ Code _ _ Site)as C;destruct Enter as(vs&A&L&Time);pose proof L as Lookup;rewrite C in Lookup.
pose proof Lookup as Raw;unfold lookup_code in Raw;destruct(FLOOKUP Yi f)as[[ps[body rt]]|]eqn:D;[|discriminate].
destruct(_&&_)%bool in Raw;[injection Raw as<- _ _|discriminate].
pose proof checked_writer_exits as X;apply forallb_forall with(x:=f)in X;[|exact In];unfold YbLM in X;rewrite D in X.
pose proof(Yb2K _ false X _ _ _ E)as Exit.
pose proof(evaluate_clock _ _ _ _ E)as TimeAfter;change(clock t<=clock s-1)in TimeAfter.
refine(YbLD f vs body ls sh(dec_clock s)t r In Lookup C(eq_trans(YOE _ _ _ _ Site)Base)Arena
(Release p s f args body ls sh Complete Site Here(ex_intro _ vs(conj A(conj L Time)))ltac:(lia)Arena)E _).
destruct r as[[| | | |v|tag val|ev]|];try contradiction;try discriminate Exit;exact I.
Qed.

Hypothesis PairWords:YC root start lower.

Theorem YbhC x:
reached root start(fst x)(snd x) ->Yqc(fst x) ->complete_pairs(fst x)=true ->
YXm YbLJ lower(fst x)(snd x).
Proof.
induction x as[[p s]IH]using(well_founded_induction eval_lt_wf);cbn[fst snd].
intros Site Normal Complete;pose proof(YP _ _ Code _ _ Site)as C.
destruct(classical_dec(pair_prefix p))as[Pair|Unpaired].
- destruct Pair as[a b tag Match|a b tail tag Match].
+intros r t Run Ok Low Range.
assert(Time:lower<=clock s)by(pose proof(evaluate_clock _ _ _ _ Run);lia).
assert(At:reached root start(Y1P(strlit "scratch_release")(Yb5O tag))s).
{ pose proof(Yber _ _ _ Match)as Eq;unfold Ybem in Eq;injection Eq as A _.
rewrite<-A;eapply reached_child;[exact Site|apply seq_left_run]. }
exact(YbhA s a b tag lower Match C(fun scratch frame=>PairWords tag s scratch frame At Time)r t Run Ok Low Range).
+intros r t Run Ok Low Range.
assert(Time:lower<=clock s)by(pose proof(evaluate_clock _ _ _ _ Run);lia).
pose proof(Ybh7 _ _ _ _ _ _ _ Match Site)as At.
rewrite Ybh2 in Run;rewrite evaluate_eqn in Run;cbn[evaluate_body]in Run;rewrite fix_clock_evaluate in Run.
pose proof(Yber a b tag Match)as Forms.
destruct(evaluate(Seq a b,s))as[[err|]u]eqn:Both.
*injection Run as<- <-;rewrite Forms in Both;discriminate(Ybh9 _ _ _ _ C Both Ok).
*rewrite evaluate_eqn in Both;cbn[evaluate_body]in Both;rewrite fix_clock_evaluate in Both.
destruct(evaluate(a,s))as[[err|]v]eqn:A;[discriminate|].
destruct(Ybh6 _ _ _ _ _ _ _ _ _ Match C Range Site(fun scratch frame=>PairWords tag s scratch frame At Time)A Both)as[R Arenas].
assert(Decreases:eval_lt(tail,u)(Seq a(Seq b tail),s)).
{ pose proof(YL9 _ _ _ _(seq_right_run a(Seq b tail)s v A)).
pose proof(YL9 _ _ _ _(seq_right_run b tail v u Both)).
unfold eval_lt in*;cbn[fst snd]in*;lia. }
assert(Safe:Yqc tail).
{ intros k In;specialize(Normal k In);cbn[keeps_key]in Normal;apply Bool.andb_true_iff in Normal as[_ N];apply Bool.andb_true_iff in N;tauto. }
cbn[complete_pairs]in Complete;rewrite Match in Complete.
exact(IH(tail,u)Decreases R Safe Complete r t Run Ok Low Arenas).
- apply(YbLB YIe YbLJ YbLK lower p s C Normal).
intros q u Edge;destruct(YbLO p s q u Edge C Normal)as[Safe|W].
+exact(IH(q,u)(YL9 _ _ _ _ Edge)(reached_child _ _ _ _ _ _ Site Edge)Safe
(Ybeu _ _ _ _ C Complete Unpaired Edge)).
+exact(YbhB _ _ _ _ Complete Site W).
Qed.
End Post.
End Qai.

Module QaDL.
Import Base Classical.
Import words.
Import list.
Import extra.
Import finite_map alist.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QJ QbX Qaf Qbu ProtectedGlobal.
Import string.
Open Scope N_scope.


Import Qah Qcv.
Import Parameters.
Import Qcs Qqh QaM QqD QrR Qao Qor Qa9O Qav Qdy QbJ Qr4 Qkh QiY Qiq Qax.
Local Opaque Yi guestAst evaluate.
Import alignment.
Import Qw0 QxD QaCz QaCx QaDH QaDK Qxp QmA QaDJ QaDG QjW.

Import Qai.

Section Child.
Context {F:Type}(root:prog 64)(start:state 64 F)(lower:N).
Hypothesis Code:code start=Yi.
Hypothesis Base:base_addr start=n2w sourceBase.
Hypothesis Standalone:YD root start lower.
Hypothesis Saved:YC root start lower.

Lemma YbhD p s q u:
reached root start p s ->Yqc p ->complete_pairs p=true ->~pair_prefix p ->
child_run p s q u ->YXm YbLJ lower q u.
Proof.
intros Site Safe Complete Ordinary Edge.
pose proof(YP _ _ Code _ _ Site)as C.
destruct(YbLO p s q u Edge C Safe)as[Child|Writer].
- exact(YbhC root start lower Code Base Standalone Saved(q,u)
(reached_child _ _ _ _ _ _ Site Edge)Child(Ybeu _ _ _ _ C Complete Ordinary Edge)).
- exact(YbhB root start lower Code Base Standalone _ _ _ _ Complete Site Writer).
Qed.

Lemma YbhE p s q u:
reached root start p s ->Yqc p ->complete_pairs p=true ->~pair_prefix p ->
(lower<=clock s ->Y8 s) ->child_run p s q u ->
lower<=clock u ->Y8 u.
Proof.
intros Site Pure Checked Ordinary Range Edge Low.
specialize(Range(N.le_trans _ _ _ Low(YAD _ _ _ _ Edge))).
destruct Edge;try exact Range.
- exact(YbhD _ _ _ _ Site Pure Checked Ordinary(seq_left_run _ _ _)_ _ H I Low Range).
- exact(YbhD _ _ _ _ Site Pure Checked Ordinary(while_body_run _ _ _ _ H H0 H1)_ _ H2 ltac:(destruct H3 as[->| ->];exact I)Low Range).
- exact(YbhD _ _ _ _ Site Pure Checked Ordinary(called_run _ _ _ _ _ _ _ H)_ _ H0 I Low Range).
- exact(YbhD _ _ _ _ Site Pure Checked Ordinary(bound_run _ _ _ _ _ _ _ _ _ H)_ _ H0 I Low Range).
Qed.
End Child.
End QaDL.

Module Qyu.
Import Base Classical.
Import words.
Import list.
Import extra.
Import finite_map alist.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QJ QbX Qaf Qbu ProtectedGlobal.
Import string.
Open Scope N_scope.


Import Qah Qcv.
Import Parameters.
Import Qcs Qqh QaM QqD QrR Qao Qor Qa9O Qav Qdy QbJ Qr4 Qkh QiY Qiq Qax.
Local Opaque Yi guestAst evaluate.
Import alignment.
Import Qw0 QxD QaCz QaCx QaDH QaDK Qxp QmA QaDJ QaDG QjW.

Import Qai.

Import QaDL QbH.

Section PairedObserver.
Context {F:Type}(root:prog 64)(start:state 64 F)(lower:N).
Variable observer:prog 64->bool.
Hypothesis Closed:forallb(YaG observer YlV)(functions guestAst)=true.
Hypothesis Code:code start=Yi.
Hypothesis Base:base_addr start=n2w sourceBase.
Hypothesis Standalone:YD root start lower.
Hypothesis Saved:YC root start lower.
Hypothesis FrameCall:forall tag,observer(Ybew tag)=false.
Hypothesis FrameSeq:forall tag tail,observer(Seq(Ybew tag)tail)=false.
Let Good(s:state 64 F):=lower<=clock s ->Y8 s.
Let Outside p:=excludes_site observer YlV p=true.
Inductive arena_path_state:prog 64->state 64 F->Prop:=
|arena_ordinary p s:Yqc p ->complete_pairs p=true ->Good s ->arena_path_state p s
|arena_excluded p s:Outside p ->arena_path_state p s
|arena_scratch tag s:Good s ->arena_path_state(Ybev tag)s
|arena_frame tag s:arena_path_state(Ybew tag)s
|arena_between tag tail before s:
reached root start(Ybev tag)before ->
evaluate(Ybev tag,before)=(None,s) ->
Good before ->Yqc tail ->complete_pairs tail=true ->
arena_path_state(Seq(Ybew tag)tail)s.

Lemma YbhF tag(s u:state 64 F)q:
code s=Yi ->
(child_run(Ybev tag)s q u \/child_run(Ybew tag)s q u) ->
Outside q.
Proof.
intros C[A|B].
- destruct(Ybey _ _ _ _ _ A)as(ls&sh&Enter).
exact(Yeq observer YlV Closed _ _ _ _ _ _ C Enter eq_refl).
- destruct(Ybey _ _ _ _ _ B)as(ls&sh&Enter).
exact(Yeq observer YlV Closed _ _ _ _ _ _ C Enter eq_refl).
Qed.

Lemma YbhG p s q u:
reached root start p s ->arena_path_state p s ->child_run p s q u ->arena_path_state q u.
Proof.
intros At Track Step;pose proof(YP _ _ Code _ _ At)as C.
destruct Track as[p s Safe Complete Range|p s X|tag s Range|tag s|tag tail before s Scratch First Range Safe Complete].
- destruct(classical_dec(pair_prefix p))as[Pair|Ordinary].
+destruct(Ybex _ Pair)as(tag& [->|(tail& ->)]).
*destruct(seq_child_cases _ _ _ _ _ Step)as[[-> ->]|[->_]].
-- exact(arena_scratch tag s Range).
-- apply arena_frame.
*destruct(seq_child_cases _ _ _ _ _ Step)as[[-> ->]|[->First]].
-- exact(arena_scratch tag s Range).
-- apply(arena_between tag tail s u).
++eapply reached_child;[exact At|apply seq_left_run].
++exact First.
++exact Range.
++intros k In;specialize(Safe k In);cbn[keeps_key]in Safe;apply Bool.andb_true_iff in Safe as[_ R];apply Bool.andb_true_iff in R;tauto.
++cbn[complete_pairs]in Complete;rewrite Ybez in Complete;exact Complete.
+destruct(YbLO p s q u Step C Safe)as[Child|Writer].
*refine(arena_ordinary q u Child(Ybeu _ _ _ _ C Complete Ordinary Step)_).
exact(YbhE root start lower Code Base Standalone Saved p s q u At Safe Complete Ordinary Range Step).
*destruct Writer as(f&args&ls&sh&W&_&Enter&_).
apply arena_excluded;exact(Yeq observer YlV Closed _ _ _ _ _ _ C Enter(YbLQ f W)).
- apply arena_excluded;exact(YC7 observer YlV Closed _ _ _ _ C Step X).
- apply arena_excluded;apply(YbhF tag s u q C);auto.
- apply arena_excluded;apply(YbhF tag s u q C);auto.
- destruct(seq_child_cases _ _ _ _ _ Step)as[[-> ->]|[->Second]].
+apply arena_frame.
+apply(arena_ordinary tail u Safe Complete).
intros Low.
assert(Le:lower<=clock before).
{ pose proof(evaluate_clock _ _ _ _ First);pose proof(evaluate_clock _ _ _ _ Second);lia. }
apply(Yben tag before u(YP _ _ Code _ _ Scratch) (Range Le)).
*intros a b A B;exact(Saved tag before a b Scratch Le A B).
*unfold Ybem;rewrite evaluate_eqn;cbn[evaluate_body];rewrite fix_clock_evaluate;unfold Ybev in First;rewrite First;exact Second.
Qed.

Theorem YbhH:
Yqc root ->complete_pairs root=true ->Y8 start ->
forall p s,reached root start p s ->observer p=true ->lower<=clock s ->Y8 s.
Proof.
intros Safe Complete Init p s Path Mark Low.
assert(Track:arena_path_state p s).
{ clear Mark Low;induction Path;[exact(arena_ordinary root start Safe Complete(fun _=>Init))|eapply YbhG;eassumption]. }
destruct Track as[p s _ _ V|p s X|tag s V|tag s|tag tail before s _ _ _ _ _];try exact(V Low).
- pose proof(YaT observer YlV Closed p s p s(YP _ _ Code _ _ Path)X(reached_root _ _));congruence.
- rewrite FrameCall in Mark;discriminate.
- rewrite FrameSeq in Mark;discriminate.
Qed.
End PairedObserver.
End Qyu.

Module QyY.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem.
Import Qae Qaw QN QU.
Open Scope N_scope.
Import panLang.
Import QeS QnF QaZ Qim QbJ Qdo QbK QQ QT Qgh QaD QlM Qh6 Qj9 Qna QiQ QJ Qnj Qh1 QnC QlY Qk9 Qli Qei Qat QbW.
Local Opaque evaluate.
Import Qip Qay QeJ.
Import Ast.
Import QdU Qhu Qm3.
Import lemmas.
Import QaP.
Import alist.
Import panProps.
Import QbL Qk7 QoE Qnb QaK QfR Qdl.
Import asm.
Import QnD Qak QaG Qap Qbc QpE Qp9 QfI Qa0 Qa1 Qj9 QdY QcX Ql8 Qag Qjm Qa6 QZ Qfu Qo5 QoZ Qn3.
Import Parameters.
Import Qoj QpY QpX QqI Qp0 Qp6.
Local Opaque Yi.
Import Qpr Qp2 QjG Qqq.
Local Opaque Yi.
Import Qpg ProtectedGlobal QmB Qfw Qa3.
Import Qp5 Qpi Qjr QnG Qot QpZ Qo1 QaN QlX QoD Qav Qrl Qo7 Qrd QrD QrE QrO Qqz Qoc Qax Qbl Qan Qj2 Qcb QjX QmN QG QcT Qaj Qau QbN Qla Qlm QiY Qao Qcv Qcs Qaa QfQ QrR Qkh Qiq QpJ QyX Qph QjW QbJ Qr4 Qah QrV Qw0 QxT QkS QaM QfM Qaf QaX Qbe.
Section Observed.
Variable observer:prog 64->bool.
Hypothesis Excluded:forallb(YaG observer YlV)(functions guestAst)=true.
Context {F:Type}(root:prog 64)(start:state 64 F)(lower:N).
Hypothesis Code:code start=Yi.
Hypothesis Base:base_addr start=n2w sourceBase.
Hypothesis Releases:YbLS root start lower.
Let Valid p(s:state 64 F):=Yqc p/\(lower<=clock s ->Y8 s).
Let Closed p:=excludes_site observer YlV p=true.


End Observed.
Definition YbhI(p:prog 64):=match p with While(Cmp _(Var Local k)_)_=>bool_decide(k=strlit "go")|_=>false end.
Example frame_loop_observed:YbhI Yca=true. Proof. reflexivity. Qed.
Example frame_observer_writers:forallb(YaG YbhI YlV)(functions guestAst)=true.
Proof. vm_compute;reflexivity. Qed.
Example init_excludes_frame:forallb(YaG YbhI Yje)(functions guestAst)=true.
Proof. vm_compute;reflexivity. Qed.
Local Opaque guestAst Yi evaluate.
End QyY.

Module QaDM.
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
Import QdU QLj Qhu QaZ QU QaN Qam Qa7 Qc5 QJ QzE.
Local Opaque evaluate Yi.
Import QaD QbL Qa0 QaB Qa7Z Qa7a Qit Qa7Y QZ QQ Qe6 Qag QcD Qe5 Qqg QbK Qbi QcX Qhm QY QcK.
Import Parameters SourceSemantics.

Import Qip Q8K QX9 QdY Qae Qaw QcS Qg7 Qa3 ProtectedGlobal QbK.
Import Qa7c Qa7e Q2N Qa6 QaK QaG Qa7f Qgs Qhq Qwl Q3M QfU Qav QU5 QTv Qay QKJ Qa7g Q8y QrC QbD QmJ Qa7h Qa7i Qa7k Q71 Qa7l Q6s Qa3K Qy5 Qbr Qbv QmP Qb0 QkH QFu Qa7m Qbc QdR Ql8 Qfo Qmo Qa2t Qa28 Qo0 QdI QPr Qa86 Q6M.
Lemma YbhJ {F} (s t:state 64 F)dst len ret:mapped s ->
Ya s(strlit "dst")dst ->Ya s(strlit "n")len ->
evaluate(Yh guestFn_memcpy,s)=(Some(panSem.Return ret),t) ->w2n len<=heapEnd+31.
Proof.
intros M D Nn E;assert(B:YVM dst<dimword 64).
{ unfold YVM;apply N.max_lub_lt;[apply w2n_lt|vm_compute;reflexivity]. }
pose proof(YbGv s t dst len ret M D Nn B E);unfold YVM in*;lia.
Qed.
End QaDM.

Module QaDN.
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
Import Parameters.
Import Qaw Qay QaB Qgv QaDM Qaa QN QaZ QU QaK Qo0 Qk7 QQ Qa0M Qa1 QT QZ.
Open Scope N_scope.
Local Opaque evaluate Yi.
Lemma YbhK {F} (s t:state 64 F)dst src size len:mapped s ->
eval s size=Some(ValWord len) ->evaluate(copy_call dst src size,s)=(None,t) ->w2n len<=heapEnd+31.
Proof.
intros M Len E;destruct(YbC _ _ _ _ _ E Logic.I)as(vs&pc&ls&sh&val&z&Args&Look&Call&_& ->).
change(OPT_MMAP(eval s)[dst;src;size]=Some vs)in Args.
cbn[OPT_MMAP]in Args;destruct(eval s dst)as[av|];[|discriminate Args];
destruct(eval s src)as[sv|];[|discriminate Args];rewrite Len in Args;injection Args as<-.
assert(Fn:FLOOKUP Yi(strlit "memcpy")=Some([(strlit "dst",One);(strlit "src",One);(strlit "n",One)],(Yh guestFn_memcpy,One)))by(vm_compute;reflexivity).
unfold lookup_code in Look;rewrite(proj1 M),Fn in Look;destruct(_&&_)%bool eqn:Valid;[injection Look as<- <- <-|discriminate Look].
apply Bool.andb_true_iff in Valid as[_ Shape];apply bool_decide_spec in Shape.
assert(Sh:shape_of av=One)by(inversion Shape;subst;cbn in*;auto).
destruct av as[[dw]| |];try discriminate Sh.
lazymatch type of Call with evaluate(_,?st)=_=>set(entry:=st)in*end.
apply(YbhJ entry z dw len val M);[| |exact Call];unfold entry,Ya;cbn[set_locals locals list.ZIP list.MAP List.map];rewrite FLOOKUP_FUPDATE_LIST;reflexivity.
Qed.

Lemma YbhL {F} (s t:state 64 F)a b ret:mapped s ->
Ya s(strlit "al")a ->Ya s(strlit "bl")b ->
evaluate(Yh guestFn_nibbles_concat,s)=(Some(panSem.Return ret),t) ->
w2n a<=heapEnd+31/\ w2n b<=heapEnd+31.
Proof.
intros M A B E;destruct(Ya8 _ _ _ _ _ _ _ _ E)as(vs&pc&ls&sh&h&mid&last&_&_&Alloc&Copies& ->).
lazymatch type of Copies with evaluate(_,?st)=_=>set(entry:=st)in*end.

destruct(YaD(copy_call(named "out")(named "a")(named "al"))_ entry last ret eq_refl Copies)as(u&First&Tail).
destruct(YaD(copy_call(Y4t "out" "al")(named "b")(named "bl"))_ u last ret eq_refl Tail)as(v&Second&_).
assert(Me:mapped entry)by exact(YQ _ _ _ _ Alloc M).
assert(L:locals u=locals entry)by exact(YhE _ _ _ _ First).
split.
- refine(YbhK _ _ _ _ _ _ Me _ First);change(Ya entry(strlit "al")a).
unfold entry,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact A.
- refine(YbhK _ _ _ _ _ _(YQ _ _ _ _ First Me)_ Second);change(Ya u(strlit "bl")b).
unfold Ya;rewrite L;unfold entry;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact B.
Qed.
End QaDN.

Module QaDO.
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
Import Parameters.
Import alist.
Import Qk7 Qa7S Qa7T QZ Qo9 Qaw QaD QGk Qa7U QaDN.
Theorem YbhM {F} (s t:state 64 F)hp fp sp v:
mapped s ->YaL s hp fp sp ->YbI hp fp sp ->
evaluate(concat_finish,s)=(Some(panSem.Return v),t) ->Yb8n s t hp fp sp.
Proof.
intros M P O E;pose proof E as Path.
destruct(Ya8 _ _ _ _ _ _ _ _ Path)as(args&pc&ls&rt&buf&z&u&Args&L&Cat&Choose&End).
change(extra.OPT_MMAP(eval s) [named "seg";named "sl";panLang.Load One(increment(strlit "nc")(n2w 32));Y6K]=Some args)in Args.
cbn[extra.OPT_MMAP]in Args.
destruct(eval s(named "seg"))as[ptr|];try discriminate Args;
destruct(eval s(named "sl"))as[leftlen|]eqn:A;try discriminate Args;
destruct(eval s(panLang.Load One _))as[key|];try discriminate Args;
destruct(eval s Y6K)as[length|]eqn:B;try discriminate Args;injection Args as<-.
assert(D:FLOOKUP Yi(strlit "nibbles_concat")=Some
([(strlit "a",One);(strlit "al",One);(strlit "b",One);(strlit "bl",One)],(Yh guestFn_nibbles_concat,One)))by(vm_compute;reflexivity).

unfold lookup_code in L;rewrite(proj1 M),D in L;destruct(_&&_)%bool eqn:Valid;[injection L as<- <- <-|discriminate L].
apply Bool.andb_true_iff in Valid as[_ Shape];apply bool_decide_spec in Shape.
assert(Sh:shape_of length=One/\ shape_of leftlen=One).
{ repeat match goal with H:list.LIST_REL _(_::_)_|- _=>inversion H;clear H;subst end;cbn in*;auto. }
destruct Sh as[Sh Sa];destruct length as[[bl]| |];try discriminate Sh;destruct leftlen as[[al]| |];try discriminate Sa.
lazymatch type of Cat with evaluate(_,?st)=_=>set(entry:=st)in Cat end.
assert(Lens:Ya entry(strlit "al")al/\ Ya entry(strlit "bl")bl)
by(unfold entry,Ya;cbn[set_locals locals];rewrite !FLOOKUP_FUPDATE_LIST;auto).
destruct Lens as[Al Bl];destruct(YbhL entry z _ _ buf M Al Bl Cat)as[BoundA Bound].
apply(Yb8p s t hp fp sp(w2n al)(w2n bl)v(proj1 M)P O);[rewrite n2w_w2n;exact A|rewrite n2w_w2n;exact B| |exact E].
change(w2n al<=33806089704+31)in BoundA;change(w2n bl<=33806089704+31)in Bound;
change(w2n al+w2n bl+32<18446744073709551616);lia.
Qed.

Theorem YbhN {F} (s t:state 64 F)hp fp sp node child v:
mapped s ->YaL s hp fp sp ->YbI hp fp sp ->
Ya s(strlit "node")node ->Ya s(strlit "nc")child ->
(child<>n2w 0 ->memory s child=panSem.Word(n2w 3) ->w2n(node+n2w 48)%w<w2n fp) ->
evaluate(Yh guestFn__delete_ext_finish,s)=(Some(panSem.Return v),t) ->Yb8n s t hp fp sp.
Proof.
intros M P O Node Child Slot E;destruct(decide(child=n2w 0))as[->|NZ].
- destruct(Yb8g _ _ _ Child E)as(_&Mem&G);exists hp;split;[lia|split;[unfold YaL;rewrite G;exact P|split;[exact O|intros a _;rewrite Mem;reflexivity]]].
- destruct(decide(memory s child=panSem.Word(n2w 3)))as[Tag|Other].
+destruct(Yb8h _ _ _ _ _ Node Child NZ Tag E)as(_&G&_&Keep).
exists hp;split;[lia|split;[unfold YaL;rewrite G;exact P|split;[exact O|]]].
intros a Above;apply Keep;specialize(Slot NZ Tag);intros ->;lia.
+unfold Yh in E;cbn[guestFn__delete_ext_finish body]in E.
assert(G:eval s(Cmp Equal(Var Local(strlit "nc")) (panLang.Const(n2w 0)))=Some(ValWord(n2w 0))).
{ rewrite(branch_guard _ _ _ _ Child);destruct(bool_decide _)eqn:H;[apply bool_decide_spec in H;contradiction|reflexivity]. }
rewrite(Yb8f _ _ _ s G)in E;destruct(returned_decl _ _ _ _ _ _ _ E)as(ck&u&Read&Body& ->).
change(eval s(panLang.Load One(increment(strlit "nc")(n2w 0)))=Some ck)in Read;cbn[eval]in Read;rewrite(Ybd _ _ _ _ Child)in Read.
cbn[ValWord mem_load mem_load_f is_wf_shape]in Read;destruct(classical_dec _)in Read;[|discriminate Read];rewrite(proj1 WORD_ADD_0)in Read;injection Read as<-.
set(entry:=set_var(strlit "ck")(Val(memory s child))s)in Body.
assert(K:FLOOKUP(locals entry)(strlit "ck")=Some(Val(memory s child)))by(unfold entry;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity).
destruct(memory s child)as[tag]eqn:Tag.
*assert(G3:eval entry(Cmp Equal(Var Local(strlit "ck"))(panLang.Const(n2w 3)))=Some(ValWord(n2w 0))).
{ rewrite(branch_guard _ _ _ _ K);destruct(bool_decide _)eqn:H;[apply bool_decide_spec in H;congruence|reflexivity]. }
rewrite(Yb8f _ _ _ entry G3)in Body;apply after_mpt_guard in Body;[|exact(proj1 M)].
exact(YbhM entry u hp fp sp v M P O Body).
Qed.
End QaDO.

Module QaDP.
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
Import Parameters.
Import alist.
Import Qk7 Qa7S Qa7T QZ Qo9 Qaw QaD QGk Qa7U QaDN.
Theorem YbhO {F} (s t:state 64 F)hp fp sp v:
mapped s ->YaL s hp fp sp ->YbI hp fp sp ->
evaluate(Yb8s,s)=(Some(panSem.Return v),t) ->Yb8n s t hp fp sp.
Proof.
intros M P O E;pose proof E as Path.
destruct(Ya8 _ _ _ _ _ _ _ _ Path)as(args&pc&ls&rt&buf&z&u&Args&L&Cat&Choose&End).
change(extra.OPT_MMAP(eval s) [named "nib";panLang.Const(n2w 1);panLang.Load One(increment(strlit "child")(n2w 32));Yb8t]=Some args)in Args.
cbn[extra.OPT_MMAP]in Args.
destruct(eval s(named "nib"))as[ptr|];try discriminate Args;
destruct(eval s(panLang.Load One _))as[key|];try discriminate Args;
destruct(eval s Yb8t)as[length|]eqn:B;try discriminate Args;injection Args as<-.
assert(D:FLOOKUP Yi(strlit "nibbles_concat")=Some
([(strlit "a",One);(strlit "al",One);(strlit "b",One);(strlit "bl",One)],(Yh guestFn_nibbles_concat,One)))by(vm_compute;reflexivity).

unfold lookup_code in L;rewrite(proj1 M),D in L;destruct(_&&_)%bool eqn:Valid;[injection L as<- <- <-|discriminate L].
apply Bool.andb_true_iff in Valid as[_ Shape];apply bool_decide_spec in Shape.
assert(Sh:shape_of length=One).
{ repeat match goal with H:list.LIST_REL _(_::_)_|- _=>inversion H;clear H;subst end;cbn in*;auto. }
destruct length as[[bl]| |];try discriminate Sh.
lazymatch type of Cat with evaluate(_,?st)=_=>set(entry:=st)in Cat end.
assert(Lens:Ya entry(strlit "al")(n2w 1) /\ Ya entry(strlit "bl")bl)
by(unfold entry,Ya;cbn[set_locals locals];rewrite !FLOOKUP_FUPDATE_LIST;auto).
destruct Lens as[Al Bl];destruct(YbhL entry z _ _ buf M Al Bl Cat)as[_ Bound].
apply(Yb8u s t hp fp sp(w2n bl)v(proj1 M)P O);[rewrite n2w_w2n;exact B| |exact E].
change(w2n bl<=33806089704+31)in Bound;change(1+w2n bl+32<18446744073709551616);lia.
Qed.
End QaDP.

Module QLJ.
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
Import Parameters.
Import alist.
Import Qk7 Qa7S Qa7T QZ Qo9 Qaw QaD QGk QJ Qk9 QU Qdl QaP QaK QbL Qa0 QE2 Qnb Qag QcD QY Qip QdR QaDP Qa7U Qa7V.
Theorem YbhP {F} (s t:state 64 F)hp fp sp v:
mapped s ->YaL s hp fp sp ->YbI hp fp sp ->
evaluate(Yb8r,s)=(Some(panSem.Return v),t) ->Yb8n s t hp fp sp.
Proof.
intros M P O E;pose proof(proj1 M)as C.
destruct(Ya8 _ _ _ _ _ _ _ _ E)as(args&pc&ls&rt&nib&z&u& [= <-] &L&Alloc&Body& ->).
rewrite C in L;destruct(YAw _ _ _ _(dec_clock s)z hp fp sp nib C P O L Alloc)
as(-> &Room&P1&O1&Mem).
change(w2n hp+8<=w2n(Yab hp(n2w 8)))in Room.
set(h:=Yab hp(n2w 8))in*.
lazymatch type of Body with evaluate(_,?st)=_=>set(entry:=st)in Body end.
assert(Nib:Ya entry(strlit "nib")hp)by(unfold entry,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity).
destruct(Yb90 _ _ _ _ _ _ Body)as(mid&Byte&Choose).
destruct(YEE(named "nib") (named "idx")entry mid hp(w2n hp)8 Nib ltac:(lia)Byte)as(Loc&G&Around).
assert(Cm:code mid=Yi)by exact(eq_trans(evaluate_code_invariant _ _ _ _ Byte)(eq_trans(evaluate_code_invariant _ _ _ _ Alloc)C)).
assert(Pm:YaL mid h fp sp)by(unfold YaL;rewrite G;exact P1).
assert(Lift:Yb8n mid u h fp sp ->Yb8n s(YcQ s u(strlit "nib"))hp fp sp).
{ intros(next&Rise&P2&O2&High);exists next;split;[lia|split;[exact P2|split;[exact O2|]]].
intros a Above;change(memory u a=memory s a);rewrite High by exact Above;rewrite Around;
[change(memory z a=memory s a);rewrite Mem;reflexivity|right;destruct O1 as(_&H1&Fp&_);lia]. }
apply Lift.
lazymatch type of Choose with evaluate(Seq(If ?g ?p _) ?q,_) =_=>
assert(Out:evaluate(p,mid)=(Some(panSem.Return v),u) \/
(eval mid g=Some(ValWord(n2w 0)) /\ evaluate(q,mid)=(Some(panSem.Return v),u)))end.
{ rewrite evaluate_eqn in Choose;cbn[evaluate_body]in Choose;rewrite fix_clock_evaluate,(evaluate_eqn(If _ _ _))in Choose;cbn[evaluate_body]in Choose.
destruct(eval mid _)as[[[w]| | ]|]eqn:Guard;try discriminate Choose.
destruct(negb _)eqn:T.
- destruct(evaluate(panLang.Call None _ _,mid))as[[r|]z0]eqn:Run;[injection Choose as -> ->;left;reflexivity|].
exfalso;exact(Yb92 _ _ _ _ Run).
- apply Bool.negb_false_iff in T;apply bool_decide_spec in T;subst w;rewrite evaluate_eqn in Choose;auto. }
destruct Out as[Ext|(Guard&Cat)].
- destruct(Yb8m true _ mid u h fp sp v Cm Pm O1 Ext)as(next&_&Rest);exists next;exact Rest.
- apply(YbhO mid u h fp sp v);[exact(YQ _ _ _ _ Byte(YQ _ _ _ _ Alloc M))|exact Pm|exact O1|exact Cat].
Qed.
Lemma YbhQ {F} (s t:state 64 F)hp fp sp v:
mapped s ->YaL s hp fp sp ->YbI hp fp sp ->
evaluate(Yb9N,s)=(Some(panSem.Return v),t) ->Yb8n s t hp fp sp.
Proof.
intros M P O E;destruct(returned_decl _ _ _ _ _ _ _ E)as(val&u&_&R& ->).
destruct(returned_decl _ _ _ _ _ _ _ R)as(ck&y&_&Run& ->).
apply after_mpt_guard in Run;[|exact(proj1 M)].
exact(YbhP(set_var(strlit "ck")ck(set_var(strlit "child")val s))y hp fp sp v M P O Run).
Qed.
Theorem YbhR {F} (s t:state 64 F)hp fp sp v:
mapped s ->YaL s hp fp sp ->YbI hp fp sp ->
evaluate(Yb9M,s)=(Some(panSem.Return v),t) ->Yb8n s t hp fp sp.
Proof.
intros M P O E;pose proof(proj1 M)as C.
let body:=eval hnf in Yb9M in change(evaluate(body,s)=(Some(panSem.Return v),t))in E.
lazymatch type of E with evaluate(Seq(If _ ?p _)_,_)=_=>destruct(Yb9L _ p _ s t v eq_refl E)as[Leaf|Rest]end.
- apply after_mpt_guard in Leaf;[|exact C].
destruct(Yb8m false _ s t hp fp sp v C P O Leaf)as(next&_&After);exists next;exact After.
- lazymatch type of Rest with evaluate(Seq(If _ ?p _)_,_)=_=>destruct(Yb9L _ p _ s t v eq_refl Rest)as[OneChild|Many]end.
+exact(YbhQ s t hp fp sp v M P O OneChild).
+apply YK1 in Many;subst t;exists hp;split;[lia|split;[exact P|split;[exact O|intros a H;reflexivity]]].
Qed.

Theorem YbhS {F} (s t:state 64 F)hp fp sp v:
mapped s ->YaL s hp fp sp ->YbI hp fp sp ->
evaluate(Yh guestFn__collapse_branch,s)=(Some(panSem.Return v),t) ->
Yb8n s t hp fp sp.
Proof.
intros M P O E;pose proof(proj1 M)as C.
destruct(returned_decl _ _ _ _ _ _ _ E)as(count&u& [= <-] &R1& ->).
destruct(returned_decl _ _ _ _ _ _ _ R1)as(idx&z& [= <-] &R2& ->).
destruct(returned_decl _ _ _ _ _ _ _ R2)as(i&y& [= <-] &R3& ->).
lazymatch type of R3 with evaluate(_,?st)=_=>set(entry:=st)in R3 end.
lazymatch type of R3 with evaluate(Seq _ ?q,_) =_=>change(evaluate(Seq Yb93 q,entry)=(Some(panSem.Return v),y))in R3 end.
destruct(Ydq _ _ _ _ _(fun a b w R=>Yb98 scan_guard Yb94(@Yio F Yb94 eq_refl)a b _ R)R3)as(mid&Scan&Cases).
pose proof(Yf5 no_reads(@Yg5 F)Yb93 eq_refl entry mid _ C Scan)as Data.
assert(Mem:memory mid=memory s)by exact(f_equal fst Data).
assert(Gl:globals mid=globals s)by exact(f_equal snd Data).
destruct(returned_decl _ _ _ _ _ _ _ Cases)as(vl&last&_&Decide& ->).
set(start:=set_var(strlit "vl")vl mid)in Decide.
assert(Pf:YaL start hp fp sp)by(unfold YaL,start;cbn[set_var set_locals globals];rewrite Gl;exact P).
destruct(YbhR start last hp fp sp v(YQ _ _ _ _ Scan M)Pf O Decide)as(next&Rise&P2&O2&High).
exists next;split;[exact Rise|split;[exact P2|split;[exact O2|]]];intros a A.
change(memory last a=memory s a);rewrite High by exact A;change(memory mid a=memory s a);rewrite Mem;reflexivity.
Qed.
End QLJ.

Module QaDQ.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem.
Import Qae Qaw QN QU.
Open Scope N_scope.
Import panLang.
Import QeS QnF QaZ Qim QbJ Qdo QbK QQ QT Qgh QaD QlM Qh6 Qj9 Qna QiQ QJ Qnj Qh1 QnC QlY Qk9 Qli Qei Qat QbW.
Local Opaque evaluate.
Import Qip Qay QeJ.
Import Ast.
Import QdU Qhu Qm3.
Import lemmas.
Import QaP.
Import alist.
Import panProps.
Import QbL Qk7 QoE Qnb QaK QfR Qdl.
Import asm.
Import QnD Qak QaG Qap Qbc QpE Qp9 QfI Qa0 Qa1 Qj9 QdY QcX Ql8 Qag Qjm Qa6 QZ Qfu Qo5 QoZ Qn3.
Import Parameters.
Import Qoj QpY QpX QqI Qp0 Qp6.
Local Opaque Yi.
Import Qpr Qp2 QjG Qqq.
Local Opaque Yi.
Import Qpg ProtectedGlobal QmB Qfw Qa3.
Import Qp5 Qpi Qjr QnG Qot QpZ Qo1 QaN QlX QoD Qav Qrl Qo7 Qrd QrD QrE QrO Qqz Qoc.
Import alignment.
Import Qa9E Qa9G QaO Qex Qa8p.
Import HostMemory.
Import SourceSemantics.
Definition YbhT(node child hp st pad:word64):Prop:=
w2n hp<=w2n Yz/\w2n node+56<=w2n hp/\w2n child+32<=w2n hp/\
(w2n child+32<=w2n node \/w2n node+56<=w2n child) /\
aligned 3 st/\aligned 3 pad/\
w2n st+200<=N.min(w2n node)(w2n child) /\w2n pad+136<=N.min(w2n node)(w2n child).
Theorem YbhU {F} (s:state 64 F)node child hp st pad:
YbhT node child hp st pad ->memory s node=panSem.Word(n2w 2) ->
memory s(node+n2w 48)%w=panSem.Word child ->memaddrs s(node+n2w 48)%w ->
ordinaryDomain(child+n2w 16)%w ->w2n(theWord(memory s(child+n2w 16)%w))<=heapEnd ->
YbK5 s node hp st pad.
Proof.
intros(Lim&Node&Child&Sep&As&Ap&St&Pad)Kind Field InDom ChDom Size.
pose proof(w2n_lt hp)as Fp;pose proof(w2n_lt Yz)as Fl.
assert(Addr:forall(p:word64)i,w2n p+i<dimword 64 ->i<dimword 64 ->w2n(p+n2w i)%w=w2n p+i).
{ intros p i Sum I;unfold word_add;rewrite !w2n_n2w;rewrite(N.mod_small i _ I);apply N.mod_small;exact Sum. }
assert(AddN:forall i,i<=48 ->w2n(node+n2w i)%w=w2n node+i)by(intros;apply Addr;lia).
assert(AddC:forall i,i<=24 ->w2n(child+n2w i)%w=w2n child+i)by(intros;apply Addr;lia).
set(frame:=YbK0(memory s)node child).
assert(InCell:forall a,cells frame a ->w2n a=w2n node+48 \/w2n a=w2n child \/w2n a=w2n child+16 \/w2n Yz<=w2n a).
{ intros a[[<-|[<-|[<-|[]]]]|High];[left;apply AddN;lia|auto|right;right;left;apply AddC;lia|auto]. }
exists child,(theWord(memory s child)),(theWord(memory s(child+n2w 16)%w)).
split;[exact Kind|split;[exact Node|split;[exact Field|split;[exact InDom|split;[apply YbJ7|split;[apply YbJ7|]]]]]].
split;[intros a[<-|[<-|[<-|[]]]];try rewrite AddN by lia;try rewrite AddC by lia;lia|].
split;[exact As|split;[exact Ap|split;[lia|split;[lia|]]]].
split;[intros a Live[Hi Lo];specialize(InCell a Live);lia|].
split;[intros a Live[Hi Lo];specialize(InCell a Live);lia|].
split;[intro H;split;[exact ChDom|split;[change heapEnd with 33806089704 in Size;change(dimword 64)with 18446744073709551616;lia|intro Bad;specialize(InCell _ Bad);rewrite AddC in InCell by lia;lia]]|].
split;intro Bad;specialize(InCell _ Bad);rewrite AddN in InCell by lia;lia.
Qed.
End QaDQ.

Module QaDR.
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
Import QdU QLj Qhu QaZ QU QaN Qam Qa7 Qc5 QJ QzE.
Local Opaque evaluate Yi.
Import QaD QbL Qa0 QaB Qa7Z Qa7a Qit Qa7Y QZ QQ Qe6 Qag QcD Qe5 Qqg QbK Qbi QcX Qhm QY QcK.
Import Parameters SourceSemantics.

Import Qip Q8K QX9 QdY Qae Qaw QcS Qg7 Qa3 ProtectedGlobal QbK.
Import Qa7c Qa7e Q2N Qa6 QaK QaG Qa7f Qgs Qhq Qwl Q3M QfU Qav QU5 QTv Qay QKJ Qa7g Q8y QrC QbD QmJ Qa7h Qa7i Qa7k Q71 Qa7l Q6s Qa3K Qy5 Qbr Qbv QmP Qb0 QkH QFu Qa7m Qbc QdR Ql8 Qfo Qmo Qa2t Qa28 Qo0 QdI QPr Qa86 QaP Qa8C Qa8B Qa88 Qa89 Qa8A.
Local Opaque Ykr.
Import Q6M Qa8E Qa8D Qa8F Qa8G Qa8H Qa7q.
Import alignment.
Import Qa8I Qa8J Qa8L Qa8K Qfo Qa8M QnD Qn3 Qa8C QpX Qp6 Qa8O Qa8P Qa8Q QpY Qp0 Qp2 Qa8R Qa8S Qa8T Qa8U Qa8X Qa8c QfR Qj9 Qa8a Qjr Qna Qa8d Qa8f Qa8e Qa85 QmB Qh1 Qfw Qpi Qa8N QpE Qot QjG Qp5 Qa8V Qqz Qa9G Qa9J Qoc Qa9H Qa9E QaO Qa8x Qa8b Qo7 Qa95 Qa9D Qoj.
Definition YbhV {F} (s t:state 64 F)node:=exists buf bytes,
FLOOKUP(globals s)(strlit "heap_ptr")=Some(ValWord buf) /\w2n buf+bytes<=w2n Yz/\
memory t(node+n2w 8)%w=panSem.Word buf/\memory t(node+n2w 16)%w=panSem.Word(n2w bytes) /\
forall a,w2n Yz<=w2n a ->memory t a=memory s a.
Lemma YbhW {F} (s t:state 64 F)fr node ret:
mapped s ->Ya s(strlit "fr")fr ->Ya s(strlit "node")node ->YPi s fr node ->
evaluate(Yh guestFn__node_rlp_finish,s)=(Some(panSem.Return ret),t) ->
ret=ValWord(n2w 0) /\YbhV s t node.
Proof.
intros Map Fr Node Info Run.
assert(Field:forall i w,memory s(node+n2w i)%w=panSem.Word w ->memaddrs s(node+n2w i)%w ->eval s(Ykg i)=Some(ValWord w)).
{ intros i w Cell Dom;unfold Ykg;cbn[eval];rewrite(Ybd s _ _ _ Node);cbn[ValWord mem_load mem_load_f];destruct(classical_dec _);[rewrite Cell;reflexivity|contradiction]. }
destruct Info as[Leaf|[Ext|Branch]].
- destruct Leaf as(hp&payload&compact&clen&cf&value&vlen&vf&Hp&Fit&Tag&Pay&Comp&Cl&CF&VF&Ptr&Len&Pm&Lm&Sep&Before&CS&VS&PS&Sum).
destruct(YbHv s t fr node hp payload compact clen cf value vlen vf ret Map Hp Fit Node Fr Tag Pay Comp Cl CF VF(Field 48 value Ptr Pm)(Field 56 vlen Len Lm)Sep Before CS VS PS Sum Run)as(Z&Cache&Count&Room&High).
split;[exact Z|exists hp,(Ykr payload+w2n payload);exact(conj Hp(conj Room(conj Cache(conj Count High))))].
- destruct Ext as(hp&fp&sp&st&pad&compact&clen&cf&child&tag&len&P&Ord&StG&Pg&Kind&Pay&Comp&Len&First&Before&Ptr&Pm&Tag&Length&Outside&As&Ap&Rs&Rp&St&Pad&Digest&Small&Size&C8&C16).
set(frame:=YbK0(memory s)node child).
assert(Obs:forall m,holds frame m ->m(node+n2w 48)%w=memory s(node+n2w 48)%w/\m child=panSem.Word tag/\m(child+n2w 16)%w=panSem.Word len).
{ intros m H;rewrite<-Tag,<-Length;repeat split;apply H;left;unfold YbJz;cbn;auto. }
destruct(YbJy s t frame fr node hp fp sp st pad compact clen cf child tag len ret Map P Ord ltac:(intros a _;reflexivity)StG Pg Node Fr Kind Pay Comp Len First Before(Field 48 child Ptr Pm)Obs Outside As Ap Rs Rp St Pad Digest Small Size C8 C16 Run)as(Z&Cache&Count&Room&Saved).
split;[exact Z|eexists hp,_;split;[exact(proj1 P)|split;[exact Room|split;[exact Cache|split;[exact Count|intros;apply Saved;right;assumption]]]]].
- destruct Branch as(hp&fp&sp&st&pad&child&tag&len&value&vlen&vf&P&Ord&StG&Pg&Tag&Initial&Small&Ptr&Len&Pm&Lm&First&Below&Size&C8&C16&Table&Reads&As&Ap&Rs&Rp&St&Pad&Hash).
set(frame:=YbJa(memory s)node child tag value vlen).
destruct(YbJo s t frame fr node hp fp sp st pad child tag len value vlen vf ret Map P Ord StG Pg Node Fr Tag Initial Small(Field 160 value Ptr Pm)(Field 168 vlen Len Lm)First
ltac:(intros m H a Src;apply H;right;left;exact Src) (YbJc _ _ _ _ _ _ _ Below)ltac:(intros a _;reflexivity)Size C8 C16 Table
(YbJb _ _ _ _ _ _ _ Reads)As Ap Rs Rp St Pad Hash Run)as(Z&Cache&Count&Room&Saved).
split;[exact Z|eexists hp,_;split;[exact(proj1 P)|split;[exact Room|split;[exact Cache|split;[exact Count|intros;apply Saved;right;right;assumption]]]]].
Qed.
Theorem YbhX {F} (s t:state 64 F)fr node:mapped s ->Ya s(strlit "top")fr ->Ya s(strlit "nd")node ->
YPi s fr node ->evaluate(YEJ,s)=(None,t) ->YbhV s t node.
Proof.
intros M Top Nd Data Call;destruct(YbC _ _ _ _ _ Call Logic.I)as(vs&pc&ls&rt&ret&z&Args&L&Run&_& ->).
change(extra.OPT_MMAP(eval s)[Var Local(strlit "top");Var Local(strlit "nd")]=Some vs)in Args.
cbn[extra.OPT_MMAP eval]in Args;rewrite Top,Nd in Args;injection Args as<-.
change(lookup_code(code s)(strlit "_node_rlp_finish")[ValWord fr;ValWord node]=Some(pc,(ls,rt)))in L.
rewrite(proj1 M)in L;destruct(YbHa _ _ _ _ _ _ _ _ _ _ YbGd L)as[-> [-> ->]].
lazymatch type of Run with evaluate(_,?st)=_=>set(entry:=st)in Run end.
exact(proj2(YbhW entry z fr node ret M eq_refl eq_refl Data Run)).
Qed.
End QaDR.

Module QaDS.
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
Import QdU QLj Qhu QaZ QU QaN Qam Qa7 Qc5 QJ QzE.
Local Opaque evaluate Yi.
Import QaD QbL Qa0 QaB Qa7Z Qa7a Qit Qa7Y QZ QQ Qe6 Qag QcD Qe5 Qqg QbK Qbi QcX Qhm QY QcK.
Import Parameters SourceSemantics.

Import Qip Q8K QX9 QdY Qae Qaw QcS Qg7 Qa3 ProtectedGlobal QbK.
Import Qa7c Qa7e Q2N Qa6 QaK QaG Qa7f Qgs Qhq Qwl Q3M QfU Qav QU5 QTv Qay QKJ Qa7g Q8y QrC QbD QmJ Qa7h Qa7i Qa7k Q71 Qa7l Q6s Qa3K Qy5 Qbr Qbv QmP Qb0 QkH QFu Qa7m Qbc QdR Ql8 Qfo Qmo Qa2t Qa28 Qo0 QdI QPr Qa86 QaP Qa8C Qa8B Qa88 Qa89 Qa8A.
Local Opaque Ykr.
Import Q6M Qa8E Qa8D Qa8F Qa8G Qa8H Qa7q.
Import alignment.
Import Qa8I Qa8J Qa8L Qa8K Qfo Qa8M QnD Qn3 Qa8C QpX Qp6 Qa8O Qa8P Qa8Q QpY Qp0 Qp2 Qa8R Qa8S Qa8T Qa8U Qa8X Qa8c QfR Qj9 Qa8a Qjr Qna Qa8d Qa8f Qa8e Qa85 QmB Qh1 Qfw Qpi Qa8N QpE Qot QjG Qp5 Qa8V Qqz Qa9G Qa9J Qoc Qa9H Qa9E QaO Qa8x Qa8b Qo7 Qa95 Qa9D Qoj Qa8s.
Definition YbhY(left right:heap_assertion):heap_assertion.
Proof.
refine {|cells:=fun a=>cells left a \/cells right a;holds:=fun m=>holds left m/\holds right m|}.
intros before after Same(L&R);split;[eapply(holds_local left before after);[intros;apply Same;left;assumption|exact L]|eapply(holds_local right before after);[intros;apply Same;right;assumption|exact R]].
Defined.
Lemma YbhZ p q w:Yij(cells p)w ->Yij(cells q)w ->Yij(cells(YbhY p q))w.
Proof. intros P Q a[L|R];[exact(P a L)|exact(Q a R)]. Qed.
Lemma Ybha p q buf:Y7K p buf ->Y7K q buf ->Y7K(YbhY p q)buf.
Proof. intros P Q a[L|R];[exact(P a L)|exact(Q a R)]. Qed.
Lemma Ybhb p q a:~cells p a ->~cells q a ->~cells(YbhY p q)a.
Proof. intros P Q[L|R];contradiction. Qed.
End QaDS.

Module QaDT.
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
Import QdU QLj Qhu QaZ QU QaN Qam Qa7 Qc5 QJ QzE.
Local Opaque evaluate Yi.
Import QaD QbL Qa0 QaB Qa7Z Qa7a Qit Qa7Y QZ QQ Qe6 Qag QcD Qe5 Qqg QbK Qbi QcX Qhm QY QcK.
Import Parameters SourceSemantics.

Import Qip Q8K QX9 QdY Qae Qaw QcS Qg7 Qa3 ProtectedGlobal QbK.
Import Qa7c Qa7e Q2N Qa6 QaK QaG Qa7f Qgs Qhq Qwl Q3M QfU Qav QU5 QTv Qay QKJ Qa7g Q8y QrC QbD QmJ Qa7h Qa7i Qa7k Q71 Qa7l Q6s Qa3K Qy5 Qbr Qbv QmP Qb0 QkH QFu Qa7m Qbc QdR Ql8 Qfo Qmo Qa2t Qa28 Qo0 QdI QPr Qa86 QaP Qa8C Qa8B Qa88 Qa89 Qa8A.
Local Opaque Ykr.
Import Q6M Qa8E Qa8D Qa8F Qa8G Qa8H Qa7q.
Import alignment.

Import Qa8J Qa8L Qa8K Qfo Qa8M Qex Qa1 Qpc QfE QaO QbJ Qa8j Qmd Qoj Qa8k Qa8l Qa8m Qa8n Q4Z Qa8o Qa8N QnG Qav Qa8p Qa8H Qa8I Qa8F QU Qa8q Qa0 Qk7 QaS Qa8r.
Import SourceSemantics.
Import Qws Qa8s Qa8u Qh6 Qa8v Qa8w.

Import Qa91 Qa84.
Theorem Ybhc {F} (s t:state 64 F)hp payload ret:
mapped s ->FLOOKUP(globals s)(strlit "heap_ptr")=Some(ValWord hp) ->w2n hp<=w2n Yz ->Ya s(strlit "payload")payload ->
w2n payload+9<dimword 64 ->evaluate(YbGY,s)=(Some(panSem.Return ret),t) ->
let bytes:=Ykr payload+w2n payload in exists entry fin:state 64 F,
evaluate(buffer_tail,entry)=(Some(panSem.Return ret),fin) /\memory t=memory fin/\
locals entry=(locals s|+ (strlit "hl",ValWord(n2w(Ykr payload)))) |+ (strlit "buf",ValWord hp) /\
mapped entry/\w2n hp+bytes<=w2n Yz/\memory entry=memory s/\be entry=be s.
Proof.
intros Map Hp Fit Pay PS E bytes.
destruct(YbJi s t payload ret Map Pay E)as(h&last&Fill&Out&Loc&Mh&G&MemH&BEh).
assert(Keys:Ya h(strlit "hl")(n2w(Ykr payload)) /\Ya h(strlit "payload")payload).
{ unfold Ya;rewrite Loc,!FLOOKUP_UPDATE;auto. }
destruct Keys as(Hl&Payload).
destruct(Ya8 _ _ _ _ _ _ _ _ Fill)as(args&pc&ls&rt&rv&z&fin&A&L&Alloc&Run&Last).
assert(Add:eval h YbEx=Some(ValWord(n2w bytes))).
{ unfold YbEx;cbn[eval extra.OPT_MMAP];rewrite Hl,Payload.
change(Some(@ValWord 64(n2w(Ykr payload)+(payload+n2w 0))%w)=Some(ValWord(n2w bytes)));
rewrite(proj1 WORD_ADD_0);rewrite<-(n2w_w2n payload)at 2;rewrite word_add_n2w;reflexivity. }
cbn[extra.OPT_MMAP]in A;rewrite Add in A;injection A as<-.
rewrite(proj1 Mh)in L.
pose proof(evaluate_invariants _ _ _ _ Alloc)as(_&_&BE&_).
pose proof(YQ _ _ _ _ Alloc Mh)as Mz.
destruct(Yd1 _ _ _ _ _ _ _ _ Yew L)as(m& [= <-] &Key& ->).
destruct(YdT(set_locals ls(dec_clock h))z(n2w bytes)_(proj1 Mh)Key Alloc)as(p&Gp&Room&Limit& -> &Mem&_).
change(FLOOKUP(globals h)(strlit "heap_ptr")=Some(ValWord p))in Gp;rewrite G,Hp in Gp;injection Gp as<-.
specialize(Room Fit);assert(Small:bytes<dimword 64)by(unfold bytes;pose proof(YbH5 payload);lia).
rewrite w2n_n2w,N.mod_small in Room by exact Small.
lazymatch type of Run with evaluate(_,?st)=_=>set(entry:=st)in Run end.
exists entry,fin;split;[exact Run|split;[rewrite Out,Last;reflexivity|split;[unfold entry;cbn[set_var set_locals locals];rewrite Loc;reflexivity|split;[exact Mz|split;[lia|split;[exact(eq_trans Mem MemH)|exact(eq_trans BE BEh)]]]]]].
Qed.
End QaDT.

Module QaDU.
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
Import QdU QLj Qhu QaZ QU QaN Qam Qa7 Qc5 QJ QzE.
Local Opaque evaluate Yi.
Import QaD QbL Qa0 QaB Qa7Z Qa7a Qit Qa7Y QZ QQ Qe6 Qag QcD Qe5 Qqg QbK Qbi QcX Qhm QY QcK.
Import Parameters SourceSemantics.

Import Qip Q8K QX9 QdY Qae Qaw QcS Qg7 Qa3 ProtectedGlobal QbK.
Import Qa7c Qa7e Q2N Qa6 QaK QaG Qa7f Qgs Qhq Qwl Q3M QfU Qav QU5 QTv Qay QKJ Qa7g Q8y QrC QbD QmJ Qa7h Qa7i Qa7k Q71 Qa7l Q6s Qa3K Qy5 Qbr Qbv QmP Qb0 QkH QFu Qa7m Qbc QdR Ql8 Qfo Qmo Qa2t Qa28 Qo0 QdI QPr Qa86 QaP Qa8C Qa8B Qa88 Qa89 Qa8A.
Local Opaque Ykr.
Import Q6M Qa8E Qa8D Qa8F Qa8G Qa8H Qa7q.
Import alignment.

Import Qa8J Qa8L Qa8K Qfo Qa8M QaDT Qex Qa1 Qpc QfE QaO QbJ Qa8j Qmd Qoj Qa8k Qa8l Qa8m Qa8n Q4Z Qa8o Qa8N QnG Qav Qa8p Qa8H Qa8I Qa8F QU Qa8q Qa0 Qk7 QaS Qa8r.
Import SourceSemantics.
Import Qws Qa8s Qa8u Qh6 Qa8v Qa8w Qa97 Qa98 Qa99 Qa9A Qa84 Qa8M.
Theorem Ybhd {F} (s t:state 64 F)frame node hp payload compact clen cf value vlen vf ret:
mapped s ->FLOOKUP(globals s)(strlit "heap_ptr")=Some(ValWord hp) ->w2n hp<=w2n Yz ->holds frame(memory s) ->
Ya s(strlit "node")node ->Ya s(strlit "k")(n2w 1) ->Ya s(strlit "payload")payload ->
Ya s(strlit "cbuf")compact ->Ya s(strlit "clen")clen ->
YpK s compact clen cf ->YpK s value vlen vf ->eval s(Ykg 48)=Some(ValWord value) ->eval s(Ykg 56)=Some(ValWord vlen) ->
(forall a,YbHY node compact value clen vlen a ->w2n a+8<=w2n hp) ->
w2n payload=YoG clen cf+YoG vlen vf ->w2n payload+9<dimword 64 ->w2n clen+9<dimword 64 ->w2n vlen+9<dimword 64 ->
Y7K frame hp ->~cells frame(node+n2w 8)%w ->~cells frame(node+n2w 16)%w ->evaluate(YbGY,s)=(Some(panSem.Return ret),t) ->
holds frame(memory t).
Proof.
intros M Hp Fit Own Node Kind Pay C Cl CF VF V L Sep Sum Size CS VS Out C8 C16 E.
destruct(Ybhc s t hp payload ret M Hp Fit Pay Size E)as
(entry&fin&Body&MemOut&Loc&Me&Limit&Mem&BE).
assert(K:Ya entry(strlit "node")node/\Ya entry(strlit "k")(n2w 1) /\Ya entry(strlit "buf")hp/\
Ya entry(strlit "hl")(n2w(Ykr payload)) /\Ya entry(strlit "payload")payload/\Ya entry(strlit "cbuf")compact/\Ya entry(strlit "clen")clen).
{ unfold Ya;rewrite Loc,!FLOOKUP_UPDATE;auto 8. }
destruct K as(N&KindE&B&H&PayE&Ce&ClE).
assert(D:memaddrs entry=memaddrs s)by(rewrite(proj2 M),(proj2 Me);reflexivity).
assert(Field:forall i,eval entry(Ykg i)=eval s(Ykg i))by(intro;apply(YXw s entry node _ Node N D);rewrite Mem;reflexivity).
assert(First:forall ptr len raw,YpK s ptr len raw ->YpK entry ptr len raw)by(intros;apply(Y45 s entry _ _ _ D BE);[rewrite Mem;reflexivity|assumption]).
assert(Room:w2n hp+Ykr payload+YoG clen cf+128<dimword 64)
by(change(w2n Yz)with 2952790016 in Limit;change(dimword 64)with 18446744073709551616;lia).
destruct(YbHZ entry fin node hp payload compact clen cf value vlen vf ret Me N KindE B H PayE Ce ClE(First _ _ _ CF)(First _ _ _ VF)
(eq_trans(Field 48)V)(eq_trans(Field 56)L)Sep CS VS Room Body)as(_&_&_&Keep).
rewrite MemOut;apply(holds_local frame(memory s)(memory fin));[|exact Own].
intros a Live;rewrite Keep;[rewrite Mem;reflexivity|congruence|congruence|specialize(Out a Live);lia].
Qed.
End QaDU.

Module QaDV.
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
Import QdU QLj Qhu QaZ QU QaN Qam Qa7 Qc5 QJ QzE.
Local Opaque evaluate Yi.
Import QaD QbL Qa0 QaB Qa7Z Qa7a Qit Qa7Y QZ QQ Qe6 Qag QcD Qe5 Qqg QbK Qbi QcX Qhm QY QcK.
Import Parameters SourceSemantics.

Import Qip Q8K QX9 QdY Qae Qaw QcS Qg7 Qa3 ProtectedGlobal QbK.
Import Qa7c Qa7e Q2N Qa6 QaK QaG Qa7f Qgs Qhq Qwl Q3M QfU Qav QU5 QTv Qay QKJ Qa7g Q8y QrC QbD QmJ Qa7h Qa7i Qa7k Q71 Qa7l Q6s Qa3K Qy5 Qbr Qbv QmP Qb0 QkH QFu Qa7m Qbc QdR Ql8 Qfo Qmo Qa2t Qa28 Qo0 QdI QPr Qa86 QaP Qa8C Qa8B Qa88 Qa89 Qa8A.
Local Opaque Ykr.
Import Q6M Qa8E Qa8D Qa8F Qa8G Qa8H Qa7q.
Import alignment.

Import Qa8J Qa8L Qa8K Qfo Qa8M QaDT Qex Qa1 Qpc QfE QaO QbJ Qa8j Qmd Qoj Qa8k Qa8l Qa8m Qa8n Q4Z Qa8o Qa8N QnG Qav Qa8p Qa8H Qa8I Qa8F QU Qa8q Qa0 Qk7 QaS Qa8r.
Import SourceSemantics.
Import Qws Qa8s Qa8u Qh6 Qa8v Qa8w Qa97 Qa98 Qa99 Qa9A Qa84 Qa8M Qa8c Qa8a QaDU Qn3 Qp9 Qoj.
Theorem Ybhe {F} (s t:state 64 F)frame fr node hp ret:
mapped s ->FLOOKUP(globals s)(strlit "heap_ptr")=Some(ValWord hp) ->Ya s(strlit "node")node ->Ya s(strlit "fr")fr ->
YbHz s fr node ->holds frame(memory s) ->Y7K frame hp ->~cells frame(node+n2w 8)%w ->~cells frame(node+n2w 16)%w ->
evaluate(Yh guestFn__node_rlp_finish,s)=(Some(panSem.Return ret),t) ->holds frame(memory t).
Proof.
intros Map Hp Node Fr(base&payload&compact&clen&cf&value&vlen&vf&Hb&Fit&Tag&Payload&Compact&Length&CF&VF&Ptr&Size&Pd&Ld&Sep&Before&CS&VS&PS&Sum)Own Outside C8 C16 Run.
rewrite Hp in Hb;injection Hb as<-.
assert(Fields:forall i w,memory s(node+n2w i)%w=panSem.Word w ->memaddrs s(node+n2w i)%w ->eval s(Ykg i)=Some(ValWord w)).
{ intros i w Cell Dom;unfold Ykg;cbn[eval];rewrite(Ybd s _ _ _ Node);cbn[ValWord mem_load mem_load_f];destruct(classical_dec _);[rewrite Cell;reflexivity|contradiction]. }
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
assert(Fi:forall i,eval entry(Ykg i)=eval s(Ykg i))by(intro;apply(YXw s entry node i Node Ne);reflexivity).
exact(Ybhd entry last frame node hp payload compact clen cf value vlen vf ret Map Hp Fit Own Ne K Pa Co Cl CF VF
(eq_trans(Fi 48)(Fields 48 value Ptr Pd))(eq_trans(Fi 56)(Fields 56 vlen Size Ld))Sep Sum PS CS VS Outside C8 C16 Header).
Qed.
End QaDV.

Module QaDW.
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
Import QdU QLj Qhu QaZ QU QaN Qam Qa7 Qc5 QJ QzE.
Local Opaque evaluate Yi.
Import QaD QbL Qa0 QaB Qa7Z Qa7a Qit Qa7Y QZ QQ Qe6 Qag QcD Qe5 Qqg QbK Qbi QcX Qhm QY QcK.
Import Parameters SourceSemantics.

Import Qip Q8K QX9 QdY Qae Qaw QcS Qg7 Qa3 ProtectedGlobal QbK.
Import Qa7c Qa7e Q2N Qa6 QaK QaG Qa7f Qgs Qhq Qwl Q3M QfU Qav QU5 QTv Qay QKJ Qa7g Q8y QrC QbD QmJ Qa7h Qa7i Qa7k Q71 Qa7l Q6s Qa3K Qy5 Qbr Qbv QmP Qb0 QkH QFu Qa7m Qbc QdR Ql8 Qfo Qmo Qa2t Qa28 Qo0 QdI QPr Qa86 QaP Qa8C Qa8B Qa88 Qa89 Qa8A.
Local Opaque Ykr.
Import Q6M Qa8E Qa8D Qa8F Qa8G Qa8H Qa7q.
Import alignment.
Import Qa8I Qa8J Qa8L Qa8K Qfo Qa8M QnD Qn3 Qa8C QpX Qp6 Qa8O Qa8P Qa8Q QpY Qp0 Qp2 Qa8R Qa8S Qa8T Qa8U Qa8X Qa8c QfR Qj9 Qa8a Qjr Qna Qa8d Qa8f Qa8e Qa85 QmB Qh1 Qfw Qpi Qa8N QpE Qot QjG Qp5 Qa8V Qqz Qa9G Qa9J Qoc Qa9H Qa9E QaO Qa8x Qa8b Qo7 Qa95 Qa9D Qoj Qws QaDS QaDV Qa8j Qex Qa8o Qa8p Qa8s.
Definition Ybhf(m:Yyy)node child:=
(m node=panSem.Word(n2w 2) /\m(node+n2w 48)%w=panSem.Word child) \/
(m node=panSem.Word(n2w 3) /\exists i,i<16/\m(slot_address node i)=panSem.Word child).
Definition Ybhg {F} (s:state 64 F)node frame:=
(forall hp,FLOOKUP(globals s)(strlit "heap_ptr")=Some(ValWord hp) ->Y7K frame hp) /\
~cells frame(node+n2w 8)%w/\~cells frame(node+n2w 16)%w/\
(memory s node<>panSem.Word(n2w 1) ->forall st pad,
FLOOKUP(globals s)(strlit "keccak_st")=Some(ValWord st) ->FLOOKUP(globals s)(strlit "keccak_pad")=Some(ValWord pad) ->
Yij(cells frame)(Yny(w2n st)200) /\Yij(cells frame)(Yny(w2n pad)136)) /\
(forall child,Ybhf(memory s)node child ->YWm child(YbJ6 s child)(child_length s child) ->~cells frame(child+n2w 24)%w).
Theorem Ybhh {F} (s t:state 64 F)node fr outer ret:
mapped s ->Ya s(strlit "fr")fr ->Ya s(strlit "node")node ->YPi s fr node ->
Ybhg s node outer ->holds outer(memory s) ->
evaluate(Yh guestFn__node_rlp_finish,s)=(Some(panSem.Return ret),t) ->holds outer(memory t).
Proof.
intros Map Fr Node Info(Outside&O8&O16&Scratch&ChildSlot)Own Run.
assert(Field:forall i w,memory s(node+n2w i)%w=panSem.Word w ->memaddrs s(node+n2w i)%w ->eval s(Ykg i)=Some(ValWord w)).
{ intros i w Cell Dom;unfold Ykg;cbn[eval];rewrite(Ybd s _ _ _ Node);cbn[ValWord mem_load mem_load_f];destruct(classical_dec _);[rewrite Cell;reflexivity|contradiction]. }
destruct Info as[Leaf|[Ext|Branch]].
- pose proof Leaf as D;destruct D as(hp&payload&compact&clen&cf&value&vlen&vf&Hp&Rest).
exact(Ybhe s t outer fr node hp ret Map Hp Node Fr Leaf Own(Outside _ Hp)O8 O16 Run).
- destruct Ext as(hp&fp&sp&st&pad&compact&clen&cf&child&tag&len&P&Ord&StG&Pg&Kind&Pay&Comp&Len&First&Before&Ptr&Pm&Tag&Length&Outside0&As&Ap&Rs&Rp&St&Pad&Digest&Small&Size&C8&C16).
set(frame:=YbK0(memory s)node child).
assert(Obs:forall m,holds frame m ->m(node+n2w 48)%w=memory s(node+n2w 48)%w/\m child=panSem.Word tag/\m(child+n2w 16)%w=panSem.Word len).
{ intros m H;rewrite<-Tag,<-Length;repeat split;apply H;left;unfold YbJz;cbn;auto. }
assert(BaseOwn:holds frame(memory s))by(intros a _;reflexivity).
destruct(Scratch ltac:(rewrite Kind;discriminate)st pad StG Pg)as(OS&OP).
assert(ChildSafe:YWm child tag len ->~cells outer(child+n2w 24)%w).
{ intros Need;apply(ChildSlot child(or_introl(conj Kind Ptr)));unfold YbJ6,child_length;rewrite Tag,Length;exact Need. }
destruct(YbJy s t(YbhY frame outer)fr node hp fp sp st pad compact clen cf child tag len ret Map P Ord
(conj BaseOwn Own)StG Pg Node Fr Kind Pay Comp Len First Before(Field 48 child Ptr Pm)
ltac:(intros m[Base X];exact(Obs m Base)) (Ybha _ _ _ Outside0(Outside _(proj1 P)))As Ap Rs Rp
(YbhZ _ _ _ St OS)(YbhZ _ _ _ Pad OP)
ltac:(intros Need;destruct(Digest Need)as(Dom&Safe&Sep);exact(conj Dom(conj Safe(Ybhb _ _ _ Sep(ChildSafe Need)))))
Small Size(Ybhb _ _ _ C8 O8)(Ybhb _ _ _ C16 O16)Run)as(_&_&_&_&_&Keep);exact Keep.
- destruct Branch as(hp&fp&sp&st&pad&child&tag&len&value&vlen&vf&P&Ord&StG&Pg&Tag&Initial&Small&Ptr&Len&Pm&Lm&First&Below&Size&C8&C16&Table&Reads&As&Ap&Rs&Rp&St&Pad&Hash).
set(frame:=YbJa(memory s)node child tag value vlen).
assert(BaseOwn:holds frame(memory s))by(intros a _;reflexivity).
destruct(Scratch ltac:(rewrite Tag;discriminate)st pad StG Pg)as(OS&OP).
assert(SafeChild:forall i,i<16 ->YWm(child i)(tag i)(len i) ->~cells outer(child i+n2w 24)%w).
{ intros i I Need;destruct(Reads i I)as(PtrI&Fields);destruct Need as(N&T&Large).
destruct(Fields N)as(Tg&Ln);apply(ChildSlot _(or_intror(conj Tag(ex_intro _ i(conj I PtrI))))).
unfold YbJ6,child_length;rewrite Tg,(Ln T);exact(conj N(conj T Large)). }
destruct(YbJo s t(YbhY frame outer)fr node hp fp sp st pad child tag len value vlen vf ret
Map P Ord StG Pg Node Fr Tag Initial Small(Field 160 value Ptr Pm)(Field 168 vlen Len Lm)First
ltac:(intros m[H _]a Src;apply H;right;left;exact Src)
(Ybha _ _ _(YbJc _ _ _ _ _ _ _ Below) (Outside _(proj1 P))) (conj BaseOwn Own)
Size(Ybhb _ _ _ C8 O8)(Ybhb _ _ _ C16 O16)Table
ltac:(intros m[H _];exact(YbJb _ _ _ _ _ _ _ Reads m H))As Ap Rs Rp(YbhZ _ _ _ St OS)(YbhZ _ _ _ Pad OP)
ltac:(intros i I Need;destruct(Hash i I Need)as(Dom&Safe&Sep);exact(conj Dom(conj Safe(Ybhb _ _ _ Sep(SafeChild i I Need)))))
Run)as(_&_&_&_&_&Keep);exact Keep.
Qed.
End QaDW.

Module QaDX.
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
Import QdU QLj Qhu QaZ QU QaN Qam Qa7 Qc5 QJ QzE.
Local Opaque evaluate Yi.
Import QaD QbL Qa0 QaB Qa7Z Qa7a Qit Qa7Y QZ QQ Qe6 Qag QcD Qe5 Qqg QbK Qbi QcX Qhm QY QcK.
Import Parameters SourceSemantics.

Import Qip Q8K QX9 QdY Qae Qaw QcS Qg7 Qa3 ProtectedGlobal QbK.
Import Qa7c Qa7e Q2N Qa6 QaK QaG Qa7f Qgs Qhq Qwl Q3M QfU Qav QU5 QTv Qay QKJ Qa7g Q8y QrC QbD QmJ Qa7h Qa7i Qa7k Q71 Qa7l Q6s Qa3K Qy5 Qbr Qbv QmP Qb0 QkH QFu Qa7m Qbc QdR Ql8 Qfo Qmo Qa2t Qa28 Qo0 QdI QPr Qa86 QaP Qa8C Qa8B Qa88 Qa89 Qa8A.
Local Opaque Ykr.
Import Q6M Qa8E Qa8D Qa8F Qa8G Qa8H Qa7q.
Import alignment.
Import Qa8I Qa8J Qa8L Qa8K Qfo Qa8M QnD Qn3 Qa8C QpX Qp6 Qa8O Qa8P Qa8Q QpY Qp0 Qp2 Qa8R Qa8S Qa8T Qa8U Qa8X Qa8c QfR Qj9 Qa8a Qjr Qna Qa8d Qa8f Qa8e Qa8b Qa85 QmB Qh1 Qfw Qpi Qa8N QpE Qot QjG Qp5 Qa8V Qqz Qa9G Qa9J Qoc Qa9H Qa9E Qo7.
Definition Ybhi {F} (s:state 64 F) (fr hp:word64)(extra:N):=
exists compact clen cf,memory s(fr+n2w 24)%w=panSem.Word compact/\memory s(fr+n2w 32)%w=panSem.Word clen/\
memory s(fr+n2w 40)%w=panSem.Word(n2w(YoG clen cf+extra)) /\YpK s compact clen cf/\
((n2w 0<+clen)%w=true ->w2n(byte_align compact)+8<=w2n hp) /\w2n clen<=heapEnd+2.
Definition Ybhj {F} (s:state 64 F)fr hp node:=exists value vlen vf,
memory s(node+n2w 48)%w=panSem.Word value/\memory s(node+n2w 56)%w=panSem.Word vlen/\YpK s value vlen vf/\Ybhi s fr hp(YoG vlen vf).
Definition Ybhk {F} (s:state 64 F)fr node:=exists hp fp sp,
YaL s hp fp sp/\YbI hp fp sp/\
((YbI8 s hp node/\Ybhj s fr hp node) \/exists st pad,
FLOOKUP(globals s)(strlit "keccak_st")=Some(ValWord st) /\FLOOKUP(globals s)(strlit "keccak_pad")=Some(ValWord pad) /\
((YbK5 s node hp st pad/\Ybhi s fr hp 0) \/(YbKC s node hp st pad/\memory s(fr+n2w 40)%w=panSem.Word(n2w 0)))).
Lemma Ybhl {F} (s:state 64 F)ptr len x y:YpK s ptr len x ->YpK s ptr len y ->x=y.
Proof. unfold YpK;destruct((n2w 0<+len)%w);unfold ValWord;congruence. Qed.
Theorem Ybhm {F} (s:state 64 F)fr node:Ybhk s fr node ->YPi s fr node.
Proof.
intros(hp&fp&sp&P&Ord& [((v&n&f&Kind&Bound&V&L&DV&DL&First&Below&VS) & (v' &n' &f' &V' &L' &First' &Saved))|(st&pad&Sg&Pg& [[Ext Compact]|[Branch Zero]])]).
- rewrite V in V';injection V' as<-;rewrite L in L';injection L' as<-.
pose proof(Ybhl s v n f f' First First')as<-.
destruct Saved as(buf&clen&cf&Buf&Cl&Pay&CF&Low&CS).
set(count:=YoG clen cf+YoG n f).
assert(Small:count+9<dimword 64)by(unfold count;pose proof(YbI1 clen cf);pose proof(YbI1 n f);change heapEnd with 33806089704 in CS,VS;change(dimword 64)with 18446744073709551616;lia).
assert(C:w2n(n2w count:word64)=count)by(rewrite w2n_n2w,N.mod_small;[reflexivity|lia]).
left;exists hp,(n2w count),buf,clen,cf,v,n,f;split;[exact(proj1 P)|split;[exact(proj1(proj2 Ord))|split;[exact Kind|split;[exact Pay|split;[exact Buf|split;[exact Cl|]]]]]].
split;[exact CF|split;[exact First|split;[exact V|split;[exact L|split;[exact DV|split;[exact DL|split]]]]]].
+intros a[[<-|[<-|[]]]|[[B ->]|[B ->]]];try(apply Low;exact B);try(apply Below;exact B);rewrite Yq;pose proof(w2n_lt hp);lia.
+rewrite C;change heapEnd with 33806089704 in CS,VS;change(dimword 64)with 18446744073709551616 in*;repeat split;lia.
- destruct Ext as(child&tag&len&K&Bound&Ptr&Pd&Tag&Len&Below&As&Ap&Rs&Rp&St&Pad&Digest&C8&C16).
destruct Compact as(buf&clen&cf&Buf&Cl&Pay&CF&Low&CS);rewrite N.add_0_r in Pay.
right;left;exists hp,fp,sp,st,pad,buf,clen,cf,child,tag,len.
split;[exact P|split;[exact Ord|split;[exact Sg|split;[exact Pg|split;[exact K|split;[exact Pay|]]]]]].
split;[exact Buf|split;[exact Cl|split;[exact CF|split;[exact Low|split;[exact Ptr|split;[exact Pd|split;[exact Tag|split;[exact Len|split]]]]]]]].
+intros a[Meta|High];[left;apply Below;exact Meta|right;exact High].
+split;[exact As|split;[exact Ap|split;[exact Rs|split;[exact Rp|split;[exact St|split;[exact Pad|split;[exact Digest|]]]]]]].
pose proof(YbI1 clen cf);pose proof(YbK6 child tag len);change heapEnd with 33806089704 in CS;change(dimword 64)with 18446744073709551616;split;[lia|split;[lia|exact(conj C8 C16)]].
- right;right;exact(YbKD s fr node hp fp sp st pad P Ord Sg Pg Zero Branch).
Qed.
End QaDX.

Module QaDY.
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
Import QdU QLj Qhu QaZ QU QaN Qam Qa7 Qc5 QJ QzE.
Local Opaque evaluate Yi.
Import QaD QbL Qa0 QaB Qa7Z Qa7a Qit Qa7Y QZ QQ Qe6 Qag QcD Qe5 Qqg QbK Qbi QcX Qhm QY QcK.
Import Parameters SourceSemantics.

Import Qip Q8K QX9 QdY Qae Qaw QcS Qg7 Qa3 ProtectedGlobal QbK.
Import Qa7c Qa7e Q2N Qa6 QaK QaG Qa7f Qgs Qhq Qwl Q3M QfU Qav QU5 QTv Qay QKJ Qa7g Q8y QrC QbD QmJ Qa7h Qa7i Qa7k Q71 Qa7l Q6s Qa3K Qy5 Qbr Qbv QmP Qb0 QkH QFu Qa7m Qbc QdR Ql8 Qfo Qmo Qa2t Qa28 Qo0 QdI QPr Qa86 QaP Qa8C Qa8B Qa88 Qa89 Qa8A.
Local Opaque Ykr.
Import Q6M Qa8E Qa8D Qa8F Qa8G Qa8H Qa7q.
Import alignment.
Import Qa8I Qa8J Qa8L Qa8K Qfo Qa8M QnD Qn3 Qa8C QpX Qp6 Qa8O Qa8P Qa8Q QpY Qp0 Qp2 Qa8R Qa8S Qa8T Qa8U Qa8X Qa8c QfR Qj9 Qa8a Qjr Qna Qa8d Qa8f Qa8e Qa8b Qa85 QmB Qh1 Qfw Qpi Qa8N QpE Qot QjG Qp5 Qa8V Qqz Qa9G Qa9J Qoc Qa9H Qa9E Qo7 QaDX QaO Qa8s.
Definition Ybhn(fr buf clen a:word64):=
In a[(fr+n2w 24)%w;(fr+n2w 32)%w;(fr+n2w 40)%w] \/((n2w 0<+clen)%w=true/\a=byte_align buf).
Definition Ybho(m:Yyy)(fr buf clen:word64):heap_assertion.
Proof.
refine {|cells:=Ybhn fr buf clen;holds:=fun m'=>forall a,Ybhn fr buf clen a ->m' a=m a|}.
intros before after Equal Saved a Live;rewrite(Equal a Live);apply Saved;exact Live.
Defined.
Definition Ybhp(m:Yyy)(fr:word64):=theWord(m(fr+n2w 24)%w).
Definition Ybhq(m:Yyy)(fr:word64):=theWord(m(fr+n2w 32)%w).
Definition Ybhr(m:Yyy)(fr:word64):=Ybho m fr(Ybhp m fr)(Ybhq m fr).
Theorem Ybhs {F} (s t:state 64 F)fr hp next extra:
Ybhi s fr hp extra ->w2n hp<=w2n next ->memaddrs t=memaddrs s ->be t=be s ->
holds(Ybhr(memory s)fr)(memory t) ->Ybhi t fr next extra.
Proof.
intros(buf&n&f&Buf&Len&Pay&First&Low&Size)G D B Same.
unfold Ybhr,Ybhp,Ybhq in Same;rewrite Buf,Len in Same;cbn[theWord]in Same.
assert(Field:forall i,In i[24;32;40] ->memory t(fr+n2w i)%w=memory s(fr+n2w i)%w).
{ intros i[<-|[<-|[<-|[]]]];apply Same;left;cbn;auto. }
exists buf,n,f;rewrite(Field 24 ltac:(cbn;auto)),(Field 32 ltac:(cbn;auto)),(Field 40 ltac:(cbn;auto)).
split;[exact Buf|split;[exact Len|split;[exact Pay|split;[|split;[intros H;specialize(Low H);lia|exact Size]]]]].
destruct((n2w 0<+n)%w)eqn:Pos;[|unfold YpK in*;rewrite Pos in*;exact First].
apply(Y45 s t _ _ _ D B);[apply Same;right;auto|exact First].
Qed.
End QaDY.

Module QaDZ.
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
Import QdU QLj Qhu QaZ QU QaN Qam Qa7 Qc5 QJ QzE.
Local Opaque evaluate Yi.
Import QaD QbL Qa0 QaB Qa7Z Qa7a Qit Qa7Y QZ QQ Qe6 Qag QcD Qe5 Qqg QbK Qbi QcX Qhm QY QcK.
Import Parameters SourceSemantics.

Import Qip Q8K QX9 QdY Qae Qaw QcS Qg7 Qa3 ProtectedGlobal QbK.
Import Qa7c Qa7e Q2N Qa6 QaK QaG Qa7f Qgs Qhq Qwl Q3M QfU Qav QU5 QTv Qay QKJ Qa7g Q8y QrC QbD QmJ Qa7h Qa7i Qa7k Q71 Qa7l Q6s Qa3K Qy5 Qbr Qbv QmP Qb0 QkH QFu Qa7m Qbc QdR Ql8 Qfo Qmo Qa2t Qa28 Qo0 QdI QPr Qa86 QaP Qa8C Qa8B Qa88 Qa89 Qa8A.
Local Opaque Ykr.
Import Q6M Qa8E Qa8D Qa8F Qa8G Qa8H Qa7q.
Import alignment.
Import Qa8I Qa8J Qa8L Qa8K Qfo Qa8M QnD Qn3 Qa8C QpX Qp6 Qa8O Qa8P Qa8Q QpY Qp0 Qp2 Qa8R Qa8S Qa8T Qa8U Qa8X Qa8c QfR Qj9 Qa8a Qjr Qna Qa8d Qa8f Qa8e Qa85 QmB Qh1 Qfw Qpi Qa8N QpE Qot QjG Qp5 Qa8V Qqz Qa9G Qa9J Qoc Qa9H Qa9E QaO Qa8x Qa8b Qo7 Qa95 Qa9D Qoj Qws QaDS QaDV Qa8j Qex Qa8o Qa8p Qa8s QaDW QaDY QaDX QaS Qgh Qdo.


Theorem Ybht {F} (s t:state 64 F)fr node outer:
mapped s ->Ya s(strlit "top")fr ->Ya s(strlit "nd")node ->YPi s fr node ->
Ybhg s node outer ->holds outer(memory s) ->evaluate(YEJ,s)=(None,t) ->holds outer(memory t).
Proof.
intros M Top Nd Data Perm Own Call;destruct(YbC _ _ _ _ _ Call Logic.I)as(vs&pc&ls&rt&ret&z&Args&L&Run&_& ->).
change(extra.OPT_MMAP(eval s)[Var Local(strlit "top");Var Local(strlit "nd")]=Some vs)in Args.
cbn[extra.OPT_MMAP eval]in Args;rewrite Top,Nd in Args;injection Args as<-.
change(lookup_code(code s)(strlit "_node_rlp_finish")[ValWord fr;ValWord node]=Some(pc,(ls,rt)))in L.
rewrite(proj1 M)in L;destruct(YbHa _ _ _ _ _ _ _ _ _ _ YbGd L)as[-> [-> ->]].
lazymatch type of Run with evaluate(_,?st)=_=>set(entry:=st)in Run end.
exact(Ybhh entry z node fr outer ret M eq_refl eq_refl Data Perm Own Run).
Qed.
End QaDZ.

Module QaDa.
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
Import QdU QLj Qhu QaZ QU QaN Qam Qa7 Qc5 QJ QzE.
Local Opaque evaluate Yi.
Import QaD QbL Qa0 QaB Qa7Z Qa7a Qit Qa7Y QZ QQ Qe6 Qag QcD Qe5 Qqg QbK Qbi QcX Qhm QY QcK.
Import Parameters SourceSemantics.

Import Qip Q8K QX9 QdY Qae Qaw QcS Qg7 Qa3 ProtectedGlobal QbK.
Import Qa7c Qa7e Q2N Qa6 QaK QaG Qa7f Qgs Qhq Qwl Q3M QfU Qav QU5 QTv Qay QKJ Qa7g Q8y QrC QbD QmJ Qa7h Qa7i Qa7k Q71 Qa7l Q6s Qa3K Qy5 Qbr Qbv QmP Qb0 QkH QFu Qa7m Qbc QdR Ql8 Qfo Qmo Qa2t Qa28 Qo0 QdI QPr Qa86 QaP Qa8C Qa8B Qa88 Qa89 Qa8A.
Local Opaque Ykr.
Import Q6M Qa8E Qa8D Qa8F Qa8G Qa8H Qa7q.
Import alignment.
Import Qa8I Qa8J Qa8L Qa8K Qfo Qa8M QnD Qn3 Qa8C QpX Qp6 Qa8O Qa8P Qa8Q QpY Qp0 Qp2 Qa8R Qa8S Qa8T Qa8U Qa8X Qa8c QfR Qj9 Qa8a Qjr Qna Qa8d Qa8f Qa8e Qa85 QmB Qh1 Qfw Qpi Qa8N QpE Qot QjG Qp5 Qa8V Qqz Qa9G Qa9J Qoc Qa9H Qa9E QaO Qa8x Qa8b Qo7 Qa95 Qa9D Qoj Qws QaDS QaDV Qa8j Qex Qa8o Qa8p Qa8s QaDW QaDY QaDX QaS Qgh Qdo.
Definition Ybhu {F} (s:state 64 F)node(a:word64):=
a=(node+n2w 8)%w \/a=(node+n2w 16)%w \/
(memory s node<>panSem.Word(n2w 1) /\exists st pad,FLOOKUP(globals s)(strlit "keccak_st")=Some(ValWord st) /\
FLOOKUP(globals s)(strlit "keccak_pad")=Some(ValWord pad) /\(Yny(w2n st)200 a \/Yny(w2n pad)136 a)) \/
(exists child,Ybhf(memory s)node child/\YWm child(YbJ6 s child)(child_length s child) /\a=(child+n2w 24)%w).
Lemma Ybhv {F} (s:state 64 F)node frame:
(forall hp,FLOOKUP(globals s)(strlit "heap_ptr")=Some(ValWord hp) ->Y7K frame hp) ->
Yij(cells frame)(Ybhu s node) ->Ybhg s node frame.
Proof.
intros Outside Apart;split;[exact Outside|split;[intros Live;apply(Apart _ Live);left;reflexivity|split]].
- intros Live;apply(Apart _ Live);right;left;reflexivity.
- split.
+intros K st pad S P;split;intros a Live Over;apply(Apart _ Live);right;right;left;split;try exact K;exists st,pad;auto 6.
+intros child Slot Need Live;apply(Apart _ Live);right;right;right;exists child;auto.
Qed.
End QaDa.

Module QaDb.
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
Import QdU QLj Qhu QaZ QU QaN Qam Qa7 Qc5 QJ QzE.
Local Opaque evaluate Yi.
Import QaD QbL Qa0 QaB Qa7Z Qa7a Qit Qa7Y QZ QQ Qe6 Qag QcD Qe5 Qqg QbK Qbi QcX Qhm QY QcK.
Import Parameters SourceSemantics.

Import Qip Q8K QX9 QdY Qae Qaw QcS Qg7 Qa3 ProtectedGlobal QbK.
Import Qa7c Qa7e Q2N Qa6 QaK QaG Qa7f Qgs Qhq Qwl Q3M QfU Qav QU5 QTv Qay QKJ Qa7g Q8y QrC QbD QmJ Qa7h Qa7i Qa7k Q71 Qa7l Q6s Qa3K Qy5 Qbr Qbv QmP Qb0 QkH QFu Qa7m Qbc QdR Ql8 Qfo Qmo Qa2t Qa28 Qo0 QdI QPr Qa86 QaP Qa8C Qa8B Qa88 Qa89 Qa8A.
Local Opaque Ykr.
Import Q6M Qa8E Qa8D Qa8F Qa8G Qa8H Qa7q.
Import alignment.
Import Qa8I Qa8J Qa8L Qa8K Qfo Qa8M QnD Qn3 Qa8C QpX Qp6 Qa8O Qa8P Qa8Q QpY Qp0 Qp2 Qa8R Qa8S Qa8T Qa8U Qa8X Qa8c QfR Qa8a Qjr Qa8d Qa8f Qa85 QmB Qh1 Qfw Qpi Qa8N QpE Qot QjG Qa8V Qqz Qa9G Qa9J Qoc Qa9H Qa9E QaO Qa8x Qa8b Qo7 Qa95 Qa9D Qoj Qws QaDS QaDV Qa8j Qex Qa8o Qa8p Qa8s QaDW QaDY QaDX QaS Qgh Qdo Qim Qiw QnG Qp5 Qa8e Qna QnF Qj9 QbJ.
Example scratch_alloc_keeps_heap:call_global_check(strlit "heap_ptr")(preserves_key(strlit "heap_ptr")4)(Yh guestFn_scratch_alloc)=true.
Proof. vm_compute;reflexivity. Qed.
Lemma Ybhw {F} low:@Yso(YaJ low)F YbGh.
Proof.
intros f Checked vs pc ls rt L s t value Map Floor Run;apply bool_decide_spec in Checked;destruct Checked as[->| ->].
- exact(YbJC low(strlit "alloc")eq_refl vs pc ls rt L s t value Map Floor Run).
- destruct(Yd1 _ _ _ _ _ _ _ _ YzF L)as(n&Args&Arg& ->).
destruct Floor as(hp&Hp&Bounds);exists hp;split;[|exact Bounds].
rewrite(YbG _ _(Ybx _ 4)_ scratch_alloc_keeps_heap(set_locals ls s)t _(proj1 Map)Run);exact Hp.
Qed.
Lemma Ybhx {F} low:@Yso(YaJ low)F walk_helpers.
Proof. exact(Yoz Yqa(@Yso(YaJ low)F)
(@YCx(YaJ low)(YsE low)F)Yb6Y YbGh(Ybhw low)). Qed.
Theorem Ybhy {F} p(s t:state 64 F)hp r:arena_check walk_helpers p=true ->mapped s ->
FLOOKUP(globals s)(strlit "heap_ptr")=Some(ValWord hp) ->w2n hp<=w2n Yz ->
evaluate(p,s)=(r,t) ->successful r ->exists next,FLOOKUP(globals t)(strlit "heap_ptr")=Some(ValWord next) /\w2n hp<=w2n next<=w2n Yz.
Proof.
intros Ch M Hp Fit E Ok;apply(YpB _(YsE(w2n hp))_(Ybhx(w2n hp))p Ch s t r M);[exists hp;exact(conj Hp(conj(N.le_refl _)Fit))|exact E|exact Ok].
Qed.
End QaDb.

Module QaDc.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem.
Import Qae Qaw QN QU.
Open Scope N_scope.
Import panLang.
Import QeS QnF QaZ Qim QbJ Qdo QbK QQ QT Qgh QaD QlM Qh6 Qj9 Qna QiQ QJ Qnj Qh1 QnC QlY Qk9 Qli Qei Qat QbW.
Local Opaque evaluate.
Import Qip Qay QeJ.
Import Ast.
Import QdU Qhu Qm3.
Import lemmas.
Import QaP.
Import alist.
Import panProps.
Import QbL Qk7 QoE Qnb QaK QfR Qdl.
Import asm.
Import QnD Qak QaG Qap Qbc QpE Qp9 QfI Qa0 Qa1 Qj9 QdY QcX Ql8 Qag Qjm Qa6 QZ Qfu Qo5 QoZ Qn3.
Import Parameters.
Import Qoj QpY QpX QqI Qp0 Qp6.
Local Opaque Yi.
Import Qpr Qp2 QjG Qqq.
Local Opaque Yi.
Import Qpg ProtectedGlobal QmB Qfw Qa3.
Import Qp5 Qpi Qjr QnG Qot QpZ Qo1 QaN QlX QoD Qav Qrl Qo7 Qrd QrD QrE QrO Qqz Qoc.
Import alignment.
Import Qa9E Qa9G QaO Qex Qa8p.
Import HostMemory.
Import SourceSemantics.
Import Qa8b QaS Qgh QaDQ QaDR QaDZ QaDa QaDW QaDX QaDb Qa8o Qa8s.
Lemma Ybhz {F} (s t:state 64 F)fr child hp a:
mapped s ->Ya s(strlit "top")fr ->Ya s(strlit "nd")child ->YPi s fr child ->
FLOOKUP(globals s)(strlit "heap_ptr")=Some(ValWord hp) ->w2n a+8<=w2n hp ->
~Ybhu s child a ->evaluate(YEJ,s)=(None,t) ->memory t a=memory s a.
Proof.
intros M Top Nd Data Hp Low Safe Run.
apply(Ybht s t fr child(YiB a(memory s a))M Top Nd Data);[|reflexivity|exact Run].
apply Ybhv.
- intros b B x ->;rewrite Hp in B;injection B as<-;left;exact Low.
- intros x ->;exact Safe.
Qed.
End QaDc.

Module QDb.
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
Open Scope N_scope.
Import Ast.
Import QT QaZ Qay QaP Qc5 Q5L QcS QdU Qaw Qx3.
Import list.
Import Qa6J Qak Qa6H Qa6K Qa6I Qa0 QfR QZ.
Local Opaque evaluate Yi.
Import Qa6L QaK Qa4 Qp4 Qa6 QaG Qjr.
Definition YXq:prog 64:=panLang.Call(Some(None,None))(strlit "node_invalidate")[Var Local(strlit "node")].
Example invalidate_lookup:FLOOKUP Yi(strlit "node_invalidate")=Some
([(strlit "nd",One)],(Yh guestFn_node_invalidate,One)).
Proof. vm_compute;reflexivity. Qed.
Lemma Ybi0 {F} (s t:state 64 F)node i:
Ya s(strlit "nd")node ->
evaluate(panLang.Store(increment(strlit "nd")(n2w i))(panLang.Const(n2w 0)),s)=(None,t) ->
Ya t(strlit "nd")node/\ forall a,a<>(node+n2w i)%w ->memory t a=memory s a.
Proof.
intros Nd Run;destruct(YbH s t _(panLang.Const(n2w 0))_(n2w 0) (Ybd _ _ _ _ Nd)eq_refl Run)as(_&_&Keep).
destruct(Ybj _ _ _ _ Run)as(L&_);split;[unfold Ya;rewrite L;exact Nd|exact Keep].
Qed.
Theorem Ybi1 {F} (s t:state 64 F)node:
code s=Yi ->Ya s(strlit "node")node ->
evaluate(YXq,s)=(None,t) ->locals t=locals s/\
forall a,a<>(node+n2w 8)%w ->a<>(node+n2w 16)%w ->a<>(node+n2w 24)%w ->memory t a=memory s a.
Proof.
intros Code Node E;destruct(YbC _ _ _ _ _ E I)as(vs&pc&ls&rt&val&u&Args&L&Run&_& ->).
split;[reflexivity|]. cbn[extra.OPT_MMAP eval]in Args;rewrite Node in Args;injection Args as<-.
unfold lookup_code in L;rewrite Code,invalidate_lookup in L;destruct(_&&_)%bool in L;[injection L as<- <- <-|discriminate].
lazymatch type of Run with evaluate(_,?st)=_=>set(entry:=st)in Run end.
assert(Nd:Ya entry(strlit "nd")node)by(unfold entry,Ya;cbn[set_locals locals ZIP MAP List.map];rewrite FLOOKUP_FUPDATE_LIST;reflexivity).
destruct(YcO _ _ _ _ _ _ Run)as(x&A&Tail).
destruct(YcO _ _ _ _ _ _ Tail)as(y&B&Rest).
destruct(YcO _ _ _ _ _ _ Rest)as(z&C&End).
destruct(Ybi0 entry x node 8 Nd A)as(Nx&M1).
destruct(Ybi0 x y node 16 Nx B)as(Ny&M2).
destruct(Ybi0 y z node 24 Ny C)as(_&M3).
rewrite evaluate_eqn in End;cbn[evaluate_body eval]in End;destruct(_<=?_)in End;[injection End as _<-|discriminate].
intros a D8 D16 D24;change(memory z a=memory s a);rewrite M3,M2,M1 by assumption;reflexivity.
Qed.
End QDb.

Module QHp.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem.
Import Qae Qaw QN QU.
Open Scope N_scope.
Import panLang.
Import QeS QnF QaZ Qim QbJ Qdo QbK QQ QT Qgh QaD QlM Qh6 Qj9 Qna QiQ QJ Qnj Qh1 QnC QlY Qk9 Qli Qei Qat QbW.
Local Opaque evaluate.
Import Qip Qay QeJ.
Import Ast.
Import QdU Qhu Qm3.
Import lemmas.
Import QaP.
Import alist.
Import panProps.
Import QbL Qk7 QoE Qnb QaK QfR Qdl.
Import asm.
Import QnD Qak QaG Qap Qbc QpE Qp9 QfI Qa0 Qa1 Qj9 QdY QcX Ql8 Qag Qjm Qa6 QZ Qfu Qo5 QoZ Qn3.
Import Parameters.
Import Qoj QpY QpX QqI Qp0 Qp6.
Local Opaque Yi.
Import Qpr Qp2 QjG Qqq.
Local Opaque Yi.
Import Qpg ProtectedGlobal QmB Qfw Qa3.
Import Qp5 Qpi Qjr QnG Qot QpZ Qo1 QaN QlX QoD Qav Qrl Qo7 Qrd QrD QrE QrO Qqz Qoc.
Import alignment.
Import Qa9E Qa9G QaO Qex Qa8p.
Import HostMemory.
Import SourceSemantics.
Import Qa8b QaS Qgh QaDQ QaDR QaDZ QaDa QaDW QaDX QaDb Qa8s QaDc Qa8c QaDY Qot.

Import QaCu Qws Qa8x Qa8w Qa8p Qa8o.

Import QDb.
Import list.
Theorem Ybi2 {F} (s t:state 64 F)node ret:
Ya s(strlit "nd")node ->evaluate(Yh guestFn_node_invalidate,s)=(Some(panSem.Return ret),t) ->
ret=ValWord(n2w 0) /\globals t=globals s/\
forall a,memory t a=if decide(In a[(node+n2w 8)%w;(node+n2w 16)%w;(node+n2w 24)%w])then panSem.Word(n2w 0)else memory s a.
Proof.
intros Nd Run;destruct(YcO _ _ _ _ _ _ Run)as(x&A&T1).
destruct(YcO _ _ _ _ _ _ T1)as(y&B&T2).
destruct(YcO _ _ _ _ _ _ T2)as(z&C&End).
destruct(header_store s x _ node 8(panLang.Const(n2w 0))(n2w 0)Nd eq_refl A)as(L1&G1&M1).
assert(Nx:Ya x(strlit "nd")node)by(unfold Ya;rewrite L1;exact Nd).
destruct(header_store x y _ node 16(panLang.Const(n2w 0))(n2w 0)Nx eq_refl B)as(L2&G2&M2).
assert(Ny:Ya y(strlit "nd")node)by(unfold Ya;rewrite L2,L1;exact Nd).
destruct(header_store y z _ node 24(panLang.Const(n2w 0))(n2w 0)Ny eq_refl C)as(L3&G3&M3).
rewrite evaluate_eqn in End;cbn[evaluate_body eval]in End;destruct(_<=?_)in End;[injection End as<- <-|discriminate].
split;[reflexivity|split;[change(globals z=globals s);congruence|]]. intro a;change(memory(empty_locals z)a)with(memory z a);rewrite M3,M2,M1.
repeat destruct(decide _);cbn[In]in*;intuition congruence.
Qed.
Theorem Ybi3 {F} (s t:state 64 F)node:
code s=Yi ->Ya s(strlit "node")node ->evaluate(YXq,s)=(None,t) ->
globals t=globals s/\
forall a,memory t a=if decide(In a[(node+n2w 8)%w;(node+n2w 16)%w;(node+n2w 24)%w])then panSem.Word(n2w 0)else memory s a.
Proof.
intros Code Node E;destruct(YbC _ _ _ _ _ E Logic.I)as(vs&pc&ls&rt&val&u&Args&L&Run&_& ->).
cbn[extra.OPT_MMAP eval]in Args;rewrite Node in Args;injection Args as<-.
unfold lookup_code in L;rewrite Code,invalidate_lookup in L;destruct(_&&_)%bool;[injection L as<- <- <-|discriminate].
lazymatch type of Run with evaluate(_,?st)=_=>set(entry:=st)in Run end.
assert(Nd:Ya entry(strlit "nd")node)by(unfold entry,Ya;cbn[set_locals locals ZIP MAP List.map];rewrite FLOOKUP_FUPDATE_LIST;reflexivity).
exact(proj2(Ybi2 entry u node val Nd Run)).
Qed.
End QHp.

Module QaDd.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import QFI Qa7R QfR QU Qim Qa6 QZ QaD QN QaZ Qaw.
Open Scope N_scope.
Local Opaque evaluate Yi.

Import Qfw QHp QDb QaP QaK.
Import list.
Definition Ybi4 {F}(s:state 64 F):=
Ya s YbJ(n2w 0) \/exists sp fp q tail,
FLOOKUP(globals s)(strlit "scratch_ptr")=Some(ValWord sp) /\
FLOOKUP(globals s)(strlit "frame_mem_ptr")=Some(ValWord fp) /\w2n fp<=w2n sp/\
Ya s YbJ q/\deletion_stack(memory s)(w2n sp)(q::tail).
End QaDd.

Module QaDe.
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
Import Parameters.
Import alist.
Import Qk7 Qa7S Qa7T QZ Qo9 Qaw QaD QGk QJ Qk9 QU Qdl QaP QaK QbL Qa0 QE2 Qnb Qag QcD QY Qip Qa7V Qa7W Qfu QaDO QHv QLJ.
Theorem Ybi5 {F} (s t:state 64 F)hp fp sp res:
mapped s ->YaL s hp fp sp ->YbI hp fp sp ->Ya s(strlit "res")res ->
(forall a,eval s Yb9P=Some(ValWord a) ->w2n a<w2n fp) ->
evaluate(Yb9T,s)=(None,t) ->Yb8n s t hp fp sp.
Proof.
intros M P O Res Slot E;destruct(Ya4 _ _ _ _ E)as(mid&Write&Call).
destruct(eval s Yb9P)as[[[a]| |]|]eqn:A;try solve[unfold Yb9Q in Write;rewrite evaluate_eqn in Write;cbn[evaluate_body]in Write;rewrite A in Write;discriminate Write].
destruct(YbH s mid Yb9P(named "res")a res A Res Write)as(_&_&Other).
destruct(Ybj _ _ _ _ Write)as(_&G).
destruct(Yq6 _ _ _ _ _ Call)as(args&pc&ls&sh&rv&z&Args&L&Run& ->).
assert(D:FLOOKUP Yi(strlit "_collapse_branch")=Some([(strlit "node",One)],(Yh guestFn__collapse_branch,One)))by(vm_compute;reflexivity).
assert(Mm:mapped mid)by exact(YQ _ _ _ _ Write M).
unfold lookup_code in L;rewrite(proj1 Mm),D in L;destruct(_&&_)%bool in L;[injection L as<- <- <-|discriminate L].
lazymatch type of Run with evaluate(_,?st)=_=>set(entry:=st)in Run end.
assert(Pm:YaL mid hp fp sp)by(unfold YaL;rewrite G;exact P).
destruct(YbhS entry z hp fp sp rv Mm Pm O Run)as(n&Rise&Pz&Oz&Above).
exists n;split;[exact Rise|split;[exact Pz|split;[exact Oz|]]].
intros x Range;change(memory z x=memory s x);rewrite Above by exact Range.
apply Other;specialize(Slot a eq_refl);intros ->;lia.
Qed.
Theorem Ybi6 {F} (s t:state 64 F)node res hp fp sp:
mapped s ->YaL s hp fp sp ->YbI hp fp sp ->
Ya s(strlit "fnode")node ->Ya s(strlit "res")res ->(res<>n2w 0 ->memory s res=panSem.Word(n2w 3) ->w2n(node+n2w 48)%w<w2n fp) ->
evaluate(Yb9V,s)=(None,t) ->Yb8n s t hp fp sp.
Proof.
intros M P O N R Layout E;pose proof(proj1 M)as C.
destruct(Yq6 _ _ _ _ _ E)as(args&pc&ls&rt&rv&z&Args&L&Run& ->).
change(extra.OPT_MMAP(eval s)Yb9U=Some args)in Args;unfold Yb9U in Args;cbn[extra.OPT_MMAP]in Args.
change(eval s(named "fnode")=Some(ValWord node))in N;change(eval s(named "res")=Some(ValWord res))in R;rewrite N,R in Args.
destruct(eval s(panLang.Load One _))as[seg|]eqn:Seg;try discriminate Args;destruct(eval s saved_slot)as[sl|]eqn:Len;try discriminate Args;injection Args as<-.
assert(D:FLOOKUP Yi(strlit "_delete_ext_finish")=Some
([(strlit "node",One);(strlit "seg",One);(strlit "sl",One);(strlit "nc",One)],(Yh guestFn__delete_ext_finish,One)))by(vm_compute;reflexivity).
unfold lookup_code in L;rewrite C,D in L;destruct(_&&_)%bool in L;[injection L as<- <- <-|discriminate L].
lazymatch type of Run with evaluate(_,?st)=_=>set(entry:=st)in Run end.
assert(Ids:Ya entry(strlit "node")node/\ Ya entry(strlit "nc")res/\ FLOOKUP(locals entry)(strlit "sl")=Some sl)
by(unfold entry,Ya;cbn[set_locals locals];rewrite !FLOOKUP_FUPDATE_LIST;auto).
destruct Ids as(Nd&Ch&Vl).
exact(YbhN entry z hp fp sp node res rv M P O Nd Ch Layout Run).
Qed.

Import QaDd.
Definition Ybi7 {F}(s:state 64 F)(fp:word 64):=
exists node res,Ya s(strlit "fnode")node/\Ya s(strlit "res")res/\
forall w,eval s Yb9W=Some(ValWord w) ->if negb(bool_decide(w=n2w 0))then
(res<>n2w 0 ->memory s res=panSem.Word(n2w 3) ->w2n(node+n2w 48)%w<w2n fp)
else(forall a,eval s Yb9P=Some(ValWord a) ->w2n a<w2n fp).
Theorem Ybi8 {F}(s t:state 64 F)hp fp sp:
mapped s ->YaL s hp fp sp ->YbI hp fp sp ->Ybi7 s fp ->
evaluate(Yb8I,s)=(None,t) ->Yb8n s t hp fp sp.
Proof.
intros M P O(node&res&Nn&R&Cases)E;rewrite unwind_branches,evaluate_eqn in E;cbn[evaluate_body]in E.
destruct(eval s Yb9W)as[[[w]| |]|]eqn:G;try discriminate E;specialize(Cases w eq_refl).
destruct(negb _);[exact(Ybi6 _ _ _ _ _ _ _ M P O Nn R Cases E)|exact(Ybi5 _ _ _ _ _ _ M P O R Cases E)].
Qed.
End QaDe.

Module QaDf.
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
Import Parameters.
Import alist.
Import Qk7 Qa7S Qa7T QZ Qo9 Qaw QaD QGk QJ QU Qdl QaP QaK QbL Qa0 QE2 Qnb Qag QcD QY Qip Qa7V Qa7W Qfu QHv Qaf Qh1 Qk9 Qei QbW QnN QnC Qli Qa6E QQ Qat Qc2 QlY.
Import Parameters.
Import Qnj Qhm Qe5 QaK.


Lemma Ybi9 {F}(s t:state 64 F):mapped s ->evaluate(YpY,s)=(None,t) ->YMq s "top"<heapEnd.
Proof.
intros M E;rewrite Yb8L in E;destruct(YdU _ _ _ _ _ _ E)as(v&end_&Read&_).
destruct(Y7y false(increment YbJ(n2w 8))s v(proj2 M)Read)as(addr&A&Range).
destruct(YAX _ _ _ _ A)as(q&d&H&D&Eq);injection D as<-;injection Eq as ->.
unfold YMq;fold YbJ;rewrite(Yv9 w2n s YbJ q H).
change(2701131776<=w2n(q+n2w 8)%w<33806089704)in Range;change(w2n q<33806089704).
unfold word_add in Range;rewrite !w2n_n2w in Range;change(dimword 64)with 18446744073709551616 in Range.
change(8 mod 18446744073709551616)with 8 in Range;pose proof(w2n_lt q)as B;change(w2n q<18446744073709551616)in B.
destruct(N.lt_ge_cases(w2n q+8)18446744073709551616);[rewrite N.mod_small in Range by lia;lia|].
replace(w2n q+8)with((w2n q+8-18446744073709551616)+1*18446744073709551616)in Range by lia.
rewrite N.Div0.mod_add,N.mod_small in Range by lia;lia.
Qed.
End QaDf.

Module QIj.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import QFI Qa7R QfR QU Qim Qa6 QZ QaD QN QaZ Qaw.
Open Scope N_scope.
Local Opaque evaluate Yi.

Import Qfw QHp QDb QaP QaK.
Import list.
Import QaDd Qqg Qi0 Qag Qa0 QsP QiQ QJ Qaa QbD Qay QcK QaG QQ Qbf.
Definition YbiA:prog 64:=panLang.Call(Some(Some(Local,strlit "res"),None))(strlit "_collapse_branch")[Var Local(strlit "node")].
End QIj.

Module QJS.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import QFI Qa7R QfR QU Qim Qa6 QZ QaD QN QaZ Qaw.
Open Scope N_scope.
Local Opaque evaluate Yi.

Import Qfw QHp QDb QaP QaK.
Import list.
Import QaDd Qqg Qi0 Qag Qa0 QsP QiQ QJ Qaa QbD Qay QcK QaG QQ Qbf QIj QcX Qak Qa7 Qk9 Qeg QT QaZ Qa4.
Import Ast.
Lemma YbiB {F}(s:state 64 F)e v:eval s(LoadByte e)=Some v ->exists w,v=ValWord w.
Proof.
cbn[eval];destruct(eval s e)as[[[ptr]| |]|];try discriminate;unfold mem_load_byte;
destruct(memory s _);destruct(classical_dec _);try discriminate;intros[= <-];eexists;reflexivity.
Qed.


Lemma YbiC {F}(s t:state 64 F):evaluate(Yi2,s)=(None,t) ->exists node,Ya s(strlit "node")node.
Proof.
rewrite erase_reset_site;intro E;destruct(Ya4 _ _ _ _ E)as(u&Reset&Run).
unfold YaI3 in Run;cbn[Yi2 outer_step first_loop Yh guestFn__mpt_delete_node_body body]in Run.
rewrite evaluate_eqn in Run;cbn[evaluate_body eval]in Run.
destruct(FLOOKUP(locals u)(strlit "node"))as[[[n]| |]|]eqn:N;try discriminate Run.
exists n;unfold Ya;lazymatch type of Reset with evaluate(?p,_)=_=>rewrite(Ybk(strlit "node")p eq_refl _ _ _ Reset Logic.I)in N end;exact N.
Qed.
End QJS.

Module Qlo.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import QFI Qa7R QfR QU Qim Qa6 QZ QaD QN QaZ Qaw.
Open Scope N_scope.
Local Opaque evaluate Yi.

Import Qfw QHp QDb QaP QaK.
Import list.
Import QaDd Qqg Qi0 Qag Qa0 QsP QiQ QJ Qaa QbD Qay QcK QaG QQ Qbf QIj QcX Qak Qa7 Qk9 Qeg QT QaZ Qa4.
Import Ast.
Import QJS Qav QGk QLJ Qfu Qds Qag QaU Qbq QDT Qip QfU.






Import Qh1.
Definition delete_start {F}(s:state 64 F):=set_var(strlit "go")(ValWord(n2w 1))
(set_var(strlit "res")(ValWord(n2w 0))(set_var YbJ(ValWord(n2w 0))s)).
Ltac enter_delete_prefix H:=
cbn[Yh guestFn__mpt_delete_node_body body]in H;
do 3(lazymatch type of H with reached ?root ?start(Dec ?k ?sh(Const ?w) ?p) ?s=>
let Next:=fresh "Next" in pose proof(reached_child _ _ _ _ _ _ H(dec_run k sh(Const w)p s(ValWord w)eq_refl eq_refl))as Next;clear H;rename Next into H end).
Theorem YbiD {F}root(start s:state 64 F):
reached root start(Yh guestFn__mpt_delete_node_body)s ->
reached root start(While YeY Yi2)(delete_start s) /\Ybi4(delete_start s).
Proof.
intro At;split.
- enter_delete_prefix At;eapply reached_child;[exact At|apply seq_left_run].
- left;unfold delete_start,Ya,YbJ;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;reflexivity.
Qed.
End Qlo.

Module QaDg.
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
Import Parameters.
Import alist.
Import Qk7 Qa7S Qa7T QZ Qo9 Qaw QaD QGk QJ QU Qdl QaP QaK QbL Qa0 QE2 Qnb Qag QcD QY Qip Qa7V Qa7W Qfu QHv Qaf Qh1 Qk9 Qei QbW QnN QnC Qli Qa6E QQ Qat Qc2 QlY.
Import Parameters.
Import Qnj Qhm Qe5 QaK QaE QiQ QaDf QaDe Qlo QaDd.
Fixpoint possible_pops(frames:list(word 64)):N:=match frames with
| []=>0|q::tail=>if w2n q<? heapEnd then 1+possible_pops tail else 1 end.
Lemma YbiE m frames low:deletion_stack m low frames ->
possible_pops frames<=1+(heapEnd+39-low)/40.
Proof.
revert low;induction frames as[|q tail IH];intros low Stack;[cbn;lia|].
destruct Stack as(B&_&_&Rest);cbn[possible_pops];destruct(N.ltb_spec(w2n q)heapEnd);[|lia].
specialize(IH _ Rest);assert(Le:(heapEnd+39-(w2n q+40))/40+1<=(heapEnd+39-low)/40).
{ replace((heapEnd+39-(w2n q+40))/40+1)with(((heapEnd+39-(w2n q+40))+1*40)/40)by(rewrite N.div_add;lia).
apply N.Div0.div_le_mono;lia. }
lia.
Qed.
Definition YbiF:=Eval vm_compute in(1+(heapEnd+39)/40).
End QaDg.

Module QzN.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem.
Import Qae Qaw QN QU.
Open Scope N_scope.
Import panLang.
Import QeS QnF QaZ Qim QbJ Qdo QbK QQ QT Qgh QaD QlM Qh6 Qj9 Qna QiQ QJ Qnj Qh1 QnC QlY Qk9 Qli Qei Qat QbW.
Local Opaque evaluate.
Import Qip Qay QeJ.
Import Ast.
Import QdU Qhu Qm3.
Import lemmas.
Import QaP.
Import alist.
Import panProps.
Import QbL Qk7 QoE Qnb QaK QfR Qdl.
Import asm.
Import QnD Qak QaG Qap Qbc QpE Qp9 QfI Qa0 Qa1 Qj9 QdY QcX Ql8 Qag Qjm Qa6 QZ Qfu Qo5 QoZ Qn3.
Import Parameters.
Import Qoj QpY QpX QqI Qp0 Qp6.
Local Opaque Yi.
Import Qpr Qp2 QjG Qqq.
Local Opaque Yi.
Import Qpg ProtectedGlobal QmB Qfw Qa3.
Import Qp5 Qpi Qjr QnG Qot QpZ Qo1 QaN QlX QoD Qav Qrl Qo7 Qrd QrD QrE QrO Qqz Qoc Qax Qbl Qan Qj2 Qcb QjX QmN QG QcT Qaj Qau QbN Qla Qlm QiY Qao Qcv Qcs Qaa QfQ QrR Qkh Qiq QpJ QyX Qph QjW QbJ Qr4 Qah QrV Qw0 QxT QkS QaM QfM Qa7R QaDe QaDg Qaf QIj.
Definition YbiG(p:prog 64):=heap_observer p||match p with panLang.Call _ f _=>bool_decide(f=strlit "_collapse_branch")|Seq _(Assign Local k(panLang.Load One _))=>bool_decide(k=strlit "top")|_=>false end.




Section Observer.
Context {F:Type}(root:prog 64)(start:state 64 F).
Hypothesis Code:code start=Yi.
Hypothesis Base:base_addr start=n2w sourceBase.
Hypothesis Releases:YbLP root start.
Let Valid p(s:state 64 F):=Yqc p/\Y8 s.
Let Closed p:=excludes_site YbiG YlV p=true.


End Observer.
Local Opaque guestAst Yi evaluate.
End QzN.

Module Qcz.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem.
Import Qae Qaw QN QU.
Open Scope N_scope.
Import panLang.
Import QeS QnF QaZ Qim QbJ Qdo QbK QQ QT Qgh QaD QlM Qh6 Qj9 Qna QiQ QJ Qnj Qh1 QnC QlY Qk9 Qli Qei Qat QbW.
Local Opaque evaluate.
Import Qip Qay QeJ.
Import Ast.
Import QdU Qhu Qm3.
Import lemmas.
Import QaP.
Import alist.
Import panProps.
Import QbL Qk7 QoE Qnb QaK QfR Qdl.
Import asm.
Import QnD Qak QaG Qap Qbc QpE Qp9 QfI Qa0 Qa1 Qj9 QdY QcX Ql8 Qag Qjm Qa6 QZ Qfu Qo5 QoZ Qn3.
Import Parameters.
Import Qoj QpY QpX QqI Qp0 Qp6.
Local Opaque Yi.
Import Qpr Qp2 QjG Qqq.
Local Opaque Yi.
Import Qpg ProtectedGlobal QmB Qfw Qa3.
Import Qp5 Qpi Qjr QnG Qot QpZ Qo1 QaN QlX QoD Qav Qrl Qo7 Qrd QrD QrE QrO Qqz Qoc Qax Qbl Qan Qj2 Qcb QjX QmN QG QcT Qaj Qau QbN Qla Qlm QiY Qao Qcv Qcs Qaa QfQ QrR Qkh Qiq QpJ QyX Qph QjW QbJ Qr4 Qah QrV Qw0 QxT QkS QaM QfM Qaf QaX Qbe Qyu Qai QxD QbH.
Lemma YbiH:complete_pairs YnD=true.
Proof. vm_compute;reflexivity. Qed.

Theorem YkR {F} observer(s u:state 64 F)p lower:
(forallb(YaG observer YlV)(functions guestAst)=true) ->
(forallb(YaG observer Yje)(functions guestAst)=true) ->
observer QG.entry_call=false ->
observer(Seq YfX YnD)=false ->
excludes_site observer Yje YfX=true ->
(forall tag,observer(Ybew tag)=false) ->
(forall tag tail,observer(Seq(Ybew tag)tail)=false) ->
mapped s ->base_addr s=n2w sourceBase ->
YD QG.entry_call s lower ->
YC QG.entry_call s lower ->
observer p=true ->reached QG.entry_call s p u ->lower<=clock u ->Y8 u.
Proof.
intros Closed InitClosed Entry Top InitExcluded Frame Slice M Base Standalone Saved Mark Path Low.
destruct(Ya2 _ _ _ _ Path)as[(<- & <-)|(q&t&Edge&Tail)];[congruence|].
inversion Edge;subst.
match goal with E:QJ.entry_call _ _ _ _ _ _|- _=>destruct E as(vs&Args&L&_);
unfold lookup_code in L;rewrite(proj1 M),entry_declaration in L;destruct(_&&_)%bool in L;[injection L as<- _ _|discriminate]end.
lazymatch type of Tail with reached _ ?x _ _=>change(reached(Seq YfX YnD)x p u)in Tail end.
destruct(Ya2 _ _ _ _ Tail)as[(<- & <-)|(q&t&Edge2&More)];[congruence|].
inversion Edge2;subst.
- pose proof(YaT observer Yje InitClosed YfX(set_locals ls(dec_clock s))p u(proj1 M)InitExcluded More);congruence.
- lazymatch goal with Init:evaluate(YfX,?st)=(None,?a) |- _=>
pose proof(YxV st a M Base Init)as A;
pose proof(evaluate_invariants _ _ _ _ Init)as(_&_&_&_&BaseA&_);
refine(YbhH YnD a lower observer Closed(eq_trans(evaluate_code_invariant _ _ _ _ Init)(proj1 M))
(eq_trans BaseA Base)_ _ Frame Slice YbLR YbiH A p u More Mark Low)end.
+intros sub v f args b ls0 sh Check Site Here Enter Before Range;eapply(Standalone sub v f args b ls0 sh Check);[|exact Here|exact Enter|exact Before|exact Range].
refine(Yn _ _ _ _ _ _ _ Site);eapply reached_child;[eapply reached_child;[apply reached_root|exact Edge]|exact Edge2].
+intros tag v scratch frame Site Before Scratch Fm;eapply(Saved tag v scratch frame);[|exact Before|exact Scratch|exact Fm].
refine(Yn _ _ _ _ _ _ _ Site);eapply reached_child;[eapply reached_child;[apply reached_root|exact Edge]|exact Edge2].
Qed.
Import QyY QzN QAr.
Definition YbiI(p:prog 64):bool:=
match p with panLang.Call _ f _=>bool_decide(f=strlit "frame_mem_release")|_=>false end.
Definition YbiJ p:=
match p with Seq a _=>negb(YbiI a) |_=>negb(YbiI p)end&&
(YbhI p||YbiG p||YbLo p).
Example consumer_excludes_writers:forallb(YaG YbiJ YlV)(functions guestAst)=true.
Proof. vm_compute;reflexivity. Qed.
Example consumer_excludes_initializers:forallb(YaG YbiJ Yje)(functions guestAst)=true.
Proof. vm_compute;reflexivity. Qed.
Theorem Ymq {F}(s u:state 64 F)p lower:
mapped s ->base_addr s=n2w sourceBase ->
YD QG.entry_call s lower ->
YC QG.entry_call s lower ->
YbiJ p=true ->reached QG.entry_call s p u ->lower<=clock u ->Y8 u.
Proof.
apply(YkR YbiJ s u p lower consumer_excludes_writers consumer_excludes_initializers).
- reflexivity.
- reflexivity.
- vm_compute;reflexivity.
- destruct tag;reflexivity.
- intros tag tail;destruct tag;destruct tail;reflexivity.
Qed.
End Qcz.

Module Qdu.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem.
Import Qae Qaw QN QU.
Open Scope N_scope.
Import panLang.
Import QeS QnF QaZ Qim QbJ Qdo QbK QQ QT Qgh QaD QlM Qh6 Qj9 Qna QiQ QJ Qnj Qh1 QnC QlY Qk9 Qli Qei Qat QbW.
Local Opaque evaluate.
Import Qip Qay QeJ.
Import Ast.
Import QdU Qhu Qm3.
Import lemmas.
Import QaP.
Import alist.
Import panProps.
Import QbL Qk7 QoE Qnb QaK QfR Qdl.
Import asm.
Import QnD Qak QaG Qap Qbc QpE Qp9 QfI Qa0 Qa1 Qj9 QdY QcX Ql8 Qag Qjm Qa6 QZ Qfu Qo5 QoZ Qn3.
Import Parameters.
Import Qoj QpY QpX QqI Qp0 Qp6.
Local Opaque Yi.
Import Qpr Qp2 QjG Qqq.
Local Opaque Yi.
Import Qpg ProtectedGlobal QmB Qfw Qa3.
Import Qp5 Qpi Qjr QnG Qot QpZ Qo1 QaN QlX QoD Qav Qrl Qo7 Qrd QrD QrE QrO Qqz Qoc Qax Qbl Qan Qj2 Qcb QjX QmN QG QcT Qaj Qau QbN Qla Qlm QiY Qao Qcv Qcs Qaa QfQ QrR Qkh Qiq QpJ QyX Qph QjW QbJ Qr4 Qah QrV Qw0 QxT QkS QaM QfM Qaf QaX Qbe Qyu Qai QxD QbH Qcz Qe0 QdN Qbv Qaw Qsh Qae QmA.
Import alignment.

Definition YbiK(p:prog 64):bool:=match p with
|Seq panLang.Skip(DecCall k One f[panLang.Const n]_)=>
bool_decide(k=strlit "out") &&bool_decide(f=strlit "alloc") &&bool_decide(n=n2w 96)
|_=>false end.
Example message_entry_excludes_writers:forallb(YaG YbiK YlV)(functions guestAst)=true.
Proof. vm_compute;reflexivity. Qed.
Example message_entry_excludes_setup:forallb(YaG YbiK Yje)(functions guestAst)=true.
Proof. vm_compute;reflexivity. Qed.
Theorem YbiL {F}(start s:state 64 F)lower:
mapped start ->base_addr start=n2w sourceBase ->
YD QG.entry_call start lower ->
YC QG.entry_call start lower ->
reached QG.entry_call start Ybf s ->lower<=clock s ->Y8 s.
Proof.
intros M B U P At Bound.
refine(YkR YbiK start s Ybf lower message_entry_excludes_writers message_entry_excludes_setup
eq_refl eq_refl _ _ _ M B U P eq_refl At Bound).
- vm_compute;reflexivity.
- destruct tag;reflexivity.
- intros tag tail;destruct tag;reflexivity.
Qed.

Lemma YZU {F} key shape f args body(s t:state 64 F)value:
evaluate(DecCall key shape f args body,s)=(Some(panSem.Return value),t) ->clock t<clock s.
Proof.
rewrite evaluate_eqn;cbn[evaluate_body].
destruct(extra.OPT_MMAP _ _)as[vs|];[|discriminate].
destruct(lookup_code _ _ _)as[[p[ls rt]]|];[|discriminate].
destruct(clock s=?0)eqn:Tick;[discriminate|apply N.eqb_neq in Tick].
rewrite fix_clock_evaluate.
destruct(evaluate(p,set_locals ls(dec_clock s)))as[[r|]u]eqn:Alloc;[destruct r|];try discriminate.
destruct(_&&_)%bool;[|discriminate].
destruct(evaluate(body,_))as[r fin]eqn:Tail;intros Run;injection Run as _<-.
pose proof(evaluate_clock _ _ _ _ Alloc)as A;pose proof(evaluate_clock _ _ _ _ Tail)as B.
cbn[set_locals set_var clock dec_clock set_clock]in*;lia.
Qed.

Lemma YbiM {F} (s t:state 64 F)value:
evaluate(Ybf,s)=(Some(panSem.Return value),t) ->clock t<clock s.
Proof.
intro Run;rewrite(proj1 wrapper_allocation)in Run;rewrite evaluate_eqn in Run;cbn[evaluate_body]in Run.
rewrite fix_clock_evaluate,(evaluate_eqn panLang.Skip)in Run.
eapply YZU;exact Run.
Qed.
End Qdu.

Module QzJ.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Parameters.
Import QN QU QJ Qao QbN QaM Ql3 QcY Qdx QcG Qcs Qax Qq2 Qft QdN Qbv QbJ Qae Qaw.
Open Scope N_scope.
Local Opaque Yi evaluate.

Example output_suffix_floor_checks:
YjS[]Y2o=true/\ YhI Y2o=true/\
excludes_site YlQ YDY Y2o=true.
Proof. vm_compute;repeat split;reflexivity. Qed.

Lemma YbiN {F} (start t:state 64 F)value low:
code start=Yi ->YjA(Yks low)start ->
evaluate(Y2o,start)=(Some(panSem.Return value),t) ->
YjA(Yks low)t.
Proof.
intros C Init Run;destruct output_suffix_floor_checks as(Marks&Pure&NoInitCode).
assert(NoInit:forall p s args,reached Y2o start p s ->YN p(strlit "mem_init")args ->False).
{ intros p s args At Here.
pose proof(YaT _ _(proj1(proj2 output_floor_checks))_ _ _ _ C NoInitCode At)as Absent.
destruct p;cbn[YN]in Here;try contradiction;destruct Here as[->_];discriminate Absent. }
assert(Saved:YbdM Y2o start low 0).
{ apply(YbdP _ _ _ C Marks);intros lower Earlier k sh tail u At Bound.
exact(YbdI Y2o start lower(Yks low)C
(YZL Y2o start low C NoInit lower Earlier)
heap_observer observer_table Init Pure _ _ At eq_refl Bound). }
exact(YbdF Y2o start 0(Yks low)C
(YZL Y2o start low C NoInit 0 Saved)
(Y2o,start) (reached_root _ _)Pure _ _ Run Logic.I(N.le_0_l _)Init).
Qed.

Theorem YbiO {F}(s t:state 64 F)out:
code s=Yi ->FLOOKUP(globals s)(strlit "heap_ptr")=Some(ValWord out) ->
w2n out<=scratchStart ->
evaluate(Ybf,s)=(Some(panSem.Return(ValWord out)),t) ->
YjA(Yks(w2n out+96))t.
Proof.
intros C Heap Limit Run.
rewrite(proj1 wrapper_allocation)in Run;rewrite evaluate_eqn in Run;cbn[evaluate_body]in Run.
rewrite fix_clock_evaluate,(evaluate_eqn panLang.Skip)in Run.
destruct(Ya8 _ _ _ _ _ _ _ _ Run)as(vs&pc&ls&rt&val&u&fin&Args&Look&Alloc&Tail& ->).
rewrite C in Look.
destruct(Yd1 _ _ _ _ _ _ _ _ Yew Look)as(bytes&Vals&Arg& ->).
change(Some[ValWord(n2w 96:word 64)]=Some vs)in Args;rewrite Vals in Args;injection Args as<-.
destruct(YdT(set_locals ls(dec_clock s))u(n2w 96)val C Arg Alloc)
as(base&At&Fits&Hi& -> &_&Changed).
change(FLOOKUP(globals s)(strlit "heap_ptr")=Some(ValWord base))in At;rewrite Heap in At;injection At as Eq;subst base.
lazymatch type of Tail with evaluate(_,?st)=_=>set(entry:=st)in*end.
assert(Entry:code entry=Yi)by(exact(eq_trans(evaluate_code_invariant _ _ _ _ Alloc)C)).
assert(Above:YjA(Yks(w2n out+96))entry).
{ unfold YjA,Yks,entry;cbn[set_locals set_var globals];rewrite Changed,FLOOKUP_UPDATE.
exists(Yab out(n2w 96));split;[reflexivity|].
apply Fits in Limit;exact(conj Limit Hi). }
exact(YbiN entry fin(ValWord out) (w2n out+96)Entry Above Tail).
Qed.

Import Qdu QmA QbH Qai Qaf QQ.
Import alignment.
End QzJ.

Module QEd.
Import Base.
Import string.
Import finite_map.
Import mlstring.
Import panLang.
Import panSem panProps.
Import QN QJ Qaf QU QbE QbH QmA QaCx QG QDm QaP.
Local Opaque evaluate Yi.

Example system_frame_pair_exact:Ybf3=Ybem system_pair.
Proof. vm_compute;reflexivity. Qed.
Example system_copy_is_not_pair:Ybf5<>Ybf3.
Proof. vm_compute;discriminate. Qed.
Example system_copy_keeps_out:framed(strlit "out")Ybf5=true.
Proof. vm_compute;reflexivity. Qed.

Theorem YbiP {F}(start s:state 64 F):
code start=Yi ->reached QG.entry_call start(Ybev system_pair)s ->
exists before,reached QG.entry_call start Ybf5 before/\
reached QG.entry_call start Ybf4 before/\
evaluate(Ybf5,before)=(None,s) /\
FLOOKUP(locals s)(strlit "out")=FLOOKUP(locals before)(strlit "out").
Proof.
intros C At;destruct system_pair_ancestry as[Pair Copy].
destruct(Yki _ _ _ _ _ Pair C At eq_refl)as(u&PairAt&Edge).
rewrite system_frame_pair_exact in Edge;unfold Ybem in Edge.
destruct(seq_child_cases _ _ _ _ _ Edge)as[[_ ->]|[Bad _]];[|discriminate Bad].
destruct(Yki _ _ _ _ _ Copy C PairAt eq_refl)as(v&AtCopy&Move).
rewrite system_copy_pair_shape in Move.
destruct(seq_child_cases _ _ _ _ _ Move)as[[Eq _]|[_ Run]].
- exfalso;apply system_copy_is_not_pair;symmetry;exact Eq.
- exists v;split.
+rewrite system_copy_pair_shape in AtCopy;eapply reached_child;[exact AtCopy|apply seq_left_run].
+split;[exact AtCopy|split;[exact Run|exact(Ybk _ _ system_copy_keeps_out _ _ _ Run Logic.I)]].
Qed.
End QEd.

Module QDC.
Import Base Classical.
Import string.
Import words.
Import lemmas.
Import finite_map alist.
Import extra.
Import asm.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Parameters.
Import QN QT QU QJ QQ Qo0 Qa86 QcK Qbc QdI QDm QaD Qae Qaw QZ Qak Qay Qa0 QaG QY.
Open Scope N_scope.
Local Opaque evaluate Yi.

Definition YbiQ:=Var Local(strlit "system_ret_n"):exp 64.
Definition YbiR:=Var Local(strlit "system_ret"):exp 64.
Definition YbiS off:=Op Add[Var Local(strlit "out");panLang.Const(n2w off)]:exp 64.
Definition YbiT:=panLang.Call(Some(None,None))(strlit "memcpy")
[YbiR;panLang.Load One(YbiS 40);YbiQ].
Definition YbiU:=Store(YbiS 40)YbiR.
Definition YbiV:=DecCall(strlit "system_ret")One(strlit "alloc")
[Op Add[YbiQ;panLang.Const(n2w 8)]] (Seq YbiT YbiU).
Example retention_checked:Ybf5=
If(Cmp asm.Lower(panLang.Const(n2w 0))YbiQ)YbiV panLang.Skip.
Proof. vm_compute;reflexivity. Qed.

Lemma YbiW(table:fmap funname(list(varname*shape)*(prog 64*shape)))params body rt f(dst:word 64)(src:panSem.v 64)(len:word 64)ls sh p:
FLOOKUP table f=Some(params,(body,rt)) ->
lookup_code table f[ValWord dst;src;ValWord len]=Some(p,(ls,sh)) ->
p=body/\ls=FUPDATE_LIST FEMPTY(List.combine(List.map fst params)[ValWord dst;src;ValWord len]).
Proof.
intros D;unfold lookup_code;rewrite D;destruct(_&&_)%bool;[|discriminate].
intros[= <- <- _];split;reflexivity.
Qed.

Example installed_retention_memcpy:
FLOOKUP Yi(strlit "memcpy")=Some([(strlit "dst",One);(strlit "src",One);(strlit "n",One)],
(Yh guestFn_memcpy,One)).
Proof. vm_compute;reflexivity. Qed.

Lemma YbiX {F} dst_exp src_exp len_exp(s t:state 64 F)dst len:
mapped s ->eval s dst_exp=Some(ValWord dst) ->eval s len_exp=Some(ValWord len) ->
w2n dst<=scratchStart ->
evaluate(panLang.Call(Some(None,None))(strlit "memcpy")[dst_exp;src_exp;len_exp],s)=(None,t) ->
YdH s t(w2n dst)(w2n len) /\locals t=locals s.
Proof.
intros M D N Size Run;pose proof(proj1 M)as C.
destruct(YbC _ _ _ _ _ Run Logic.I)as(vs&pc&ls&sh&val&z&Args&Look&Call&_& ->).
cbn[OPT_MMAP]in Args;rewrite D,N in Args;destruct(eval s src_exp)as[src|];[injection Args as<-|discriminate].
rewrite C in Look.
destruct(YbiW _ _ _ _ _ _ _ _ _ _ _ installed_retention_memcpy Look)as[-> ->].
lazymatch type of Call with evaluate(_,?st)=_=>set(entry:=st)in*end.
assert(Dst:Ya entry(strlit "dst")dst)by(unfold entry,Ya;cbn[set_locals locals list.ZIP list.MAP List.map];rewrite FLOOKUP_FUPDATE_LIST;reflexivity).
assert(Len:Ya entry(strlit "n")len)by(unfold entry,Ya;cbn[set_locals locals list.ZIP list.MAP List.map];rewrite FLOOKUP_FUPDATE_LIST;reflexivity).
assert(ME:mapped entry)by exact M.
assert(Fit:YVM dst+32<dimword 64).
{ assert(Hi:scratchStart<=heapEnd+31)by(vm_compute;discriminate||reflexivity).
assert(Max:YVM dst<=heapEnd+31)by(unfold YVM;apply N.max_lub;lia).
assert(Cap:heapEnd+63<dimword 64)by(vm_compute;reflexivity).
lia. }
pose proof(YbGv entry z dst len val ME Dst Len ltac:(lia)Call)as End.
split;[|reflexivity];change(YdH entry z(w2n dst)(w2n len)).
apply(YW9 entry z dst(w2n len)val Dst);[rewrite n2w_w2n;exact Len|lia|lia|exact Call].
Qed.

Import QbJ.
Theorem YbiY {F}(s t:state 64 F)out hp:
mapped s ->Ya s(strlit "out")out ->
FLOOKUP(globals s)(strlit "heap_ptr")=Some(ValWord hp) ->
w2n out+96<=w2n hp ->w2n hp<=scratchStart ->
evaluate(Ybf5,s)=(None,t) ->
forall off,off=80 \/off=88 ->Yj t out off=Yj s out off.
Proof.
intros M Out Heap Before High Run off Off.
rewrite retention_checked,evaluate_eqn in Run;cbn[evaluate_body eval]in Run.
destruct(eval s YbiQ)as[[[len]| | ]|]eqn:Len;try discriminate Run.
cbn[ValWord]in Run;destruct(negb _)eqn:On in Run.
2:{ rewrite evaluate_eqn in Run;injection Run as<-;reflexivity. }
destruct(Yhk _ _ _ _ _ _ _ Run)as(vs&pc&ls&rt&val&z&u&Args&Look&Alloc&Rest& ->).
pose proof(proj1 M)as Code.
rewrite Code in Look.
destruct(Yd1 _ _ _ _ _ _ _ _ Yew Look)as(bytes&_&Arg& ->).
pose proof(evaluate_code_invariant _ _ _ _ Alloc)as CZ.
destruct(YdT(set_locals ls(dec_clock s))z bytes val Code Arg Alloc)
as(dst&H&Fits&Bound& -> &Mem&_).
change(FLOOKUP(globals s)(strlit "heap_ptr")=Some(ValWord dst))in H;rewrite Heap in H;injection H as<-.
lazymatch type of Rest with evaluate(_,?st)=_=>set(copy_start:=st)in*end.
destruct(Ya4 _ _ _ _ Rest)as(mid&Copy&Store).
assert(Mcopy:mapped copy_start).
{ unfold copy_start;apply(YQ _(set_locals ls(dec_clock s))_ _ Alloc);exact M. }
assert(Dst:eval copy_start YbiR=Some(ValWord hp)).
{ unfold copy_start;cbn[YbiR eval lookup_kvar set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity. }
assert(Ln:eval copy_start YbiQ=Some(ValWord len)).
{ unfold copy_start;cbn[YbiQ eval lookup_kvar set_var set_locals locals]in Len|-*;rewrite FLOOKUP_UPDATE;exact Len. }
destruct(YbiX YbiR _ YbiQ copy_start mid hp len Mcopy Dst Ln High Copy)
as(Outside&Loc).
assert(OutM:Ya mid(strlit "out")out).
{ unfold Ya;rewrite Loc;unfold copy_start;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact Out. }
assert(OutAt:eval mid(YbiS 40)=Some(ValWord(out+n2w 40)%w)).
{ unfold YbiS;exact(Ybd mid _ _(n2w 40)OutM). }
assert(Value:eval mid YbiR=Some(ValWord hp)).
{ change(FLOOKUP(locals mid)(strlit "system_ret")=Some(ValWord hp));rewrite Loc;exact Dst. }
destruct(YbH _ _ _ _ _ _ OutAt Value Store)as(_&_&Other).
assert(Fit:w2n out+96<=dimword 64).
{ transitivity(w2n hp);[exact Before|pose proof(w2n_lt hp);lia]. }
unfold Yj;change(memory u(out+n2w off)%w=memory s(out+n2w off)%w).
rewrite Other.
- rewrite Outside.
+unfold copy_start;change(memory z(out+n2w off)%w=memory s(out+n2w off)%w);exact(f_equal(fun m=>m(out+n2w off)%w)Mem).
+left;rewrite Yq by lia;lia.
- intro Eq;apply(f_equal w2n)in Eq;rewrite !Yq in Eq by lia;lia.
Qed.
End QDC.

Module QcU.
Import Base Classical.
Import words.
Import string.
Import finite_map.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Parameters.
Import QN QQ QU QJ Qaf Qao Qcs QcY Qdx Ql3 Qax Qq2 Qft Qeq Qfh Qe0 Qbv QdN Qdu QzJ QDm QEd QDC QmA QbH Qai QG QY Qab.
Open Scope N_scope.
Local Opaque evaluate Yi.

Import string.
Import Ast.
Import QbO QcG QaM Qae Qaa.
Lemma Yo9 {F} observer tail(caller s:state 64 F)p low:
(forallb(YaG observer QcG.writer_family)(functions guestAst)=true) ->
code caller=Yi ->YCI tail=true ->
YjA(Yks low)caller ->reached tail caller p s ->
observer p=true ->YjA(Yks low)s.
Proof.
intros Table C Q Init At Observe;unfold YCI in Q.
apply Bool.andb_true_iff in Q as[Q NoInit];apply Bool.andb_true_iff in Q as[Marks Pure].
refine(Ym9 tail caller low C _ observer
Table Marks Pure Init p s At Observe).
intros sub u args Site Here.
pose proof(YaT _ _(proj1(proj2 output_floor_checks))_ _ _ _ C NoInit Site)as Absent.
destruct sub;cbn[YN]in Here;try contradiction;destruct Here as[->_];discriminate Absent.
Qed.


Definition YbiZ(p:prog 64):bool:=match p with
|DecCall key One f[Const _]_=>bool_decide(f=strlit "alloc") &&
(bool_decide(key=strlit "t") ||bool_decide(key=strlit "l") ||bool_decide(key=strlit "nd"))
|_=>false end.
Example factory_excludes_heap_primitives:
forallb(YaG YbiZ QcG.writer_family)(functions guestAst)=true.
Proof. vm_compute;reflexivity. Qed.
End QcU.

Module QaDh.
Import Base Classical.
Import extra.
Import words.
Import lemmas.
Import finite_map.
Import string.
Import asm.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QU Qaw QaD QbJ Qae QaO.
Open Scope N_scope.
Local Opaque evaluate Yi.

Lemma Ybia {F} key sh args tail(s t:state 64 F)ret:
code s=Yi ->evaluate(DecCall key sh(strlit "alloc")args tail,s)=(Some(panSem.Return ret),t) ->
exists base size(allocated final:state 64 F),
FLOOKUP(globals s)(strlit "heap_ptr")=Some(ValWord base) /\
(w2n base<=w2n Yz ->w2n base+w2n size<=w2n(Yab base size)) /\
w2n(Yab base size)<=w2n Yz/\
memory allocated=memory s/\code allocated=Yi/\
globals allocated=globals s|+ (strlit "heap_ptr",ValWord(Yab base size)) /\
extra.OPT_MMAP(eval s)args=Some[ValWord size] /\
evaluate(tail,set_var key(ValWord base)(set_locals(locals s)allocated))=(Some(panSem.Return ret),final) /\
t=YcQ s final key.
Proof.
intros C Run.
destruct(Ya8 _ _ _ _ _ _ _ _ Run)as(vs&body&ls&rt&r&mid&fin&Args&Look&Alloc&Tail&Exit).
rewrite C in Look.
destruct(Yd1 _ _ _ _ _ _ _ _ Yew Look)as(size& -> &N& ->).
pose proof(evaluate_code_invariant _ _ _ _ Alloc)as B.
destruct(YdT(set_locals ls(dec_clock s))mid size r C N Alloc)as(base&H&Reserve&Limit& -> &Mem&Globals).
exists base,size,mid,fin;repeat split;try assumption;exact(eq_trans B C).
Qed.

Definition Ybib:=match Yh guestFn_lst_new with
|DecCall _ _ _ _(DecCall _ _ _ _ tail)=>tail
|_=>panLang.Skip end.
Definition Ybic:=Panop Mul[Var Local(strlit "esz");Var Local(strlit "cap")]:exp 64.
Example fresh_list_syntax:
Yh guestFn_lst_new=
DecCall(strlit "l")One(strlit "alloc") [panLang.Const(n2w 24)]
(DecCall(strlit "p")One(strlit "alloc") [Ybic]Ybib).
Proof. reflexivity. Qed.
Example fresh_list_fields_checked:init_fields(strlit "l") [strlit "p";strlit "cap"]24 Ybib=true.
Proof. vm_compute;reflexivity. Qed.

Theorem Ybid {F} (s t:state 64 F)hp cap ret frame:
code s=Yi ->FLOOKUP(globals s)(strlit "heap_ptr")=Some(ValWord hp) ->
w2n hp<=w2n Yz ->Ya s(strlit "cap")cap ->
evaluate(Yh guestFn_lst_new,s)=(Some(panSem.Return ret),t) ->
owned_below frame hp ->holds frame(memory s) ->holds frame(memory t).
Proof.
intros C Heap Limit Cap Run Owned Saved.
rewrite fresh_list_syntax in Run.
destruct(Ybia _ _ _ _ _ _ _ C Run)
as(header&bytes&init&fin&H&Room&Hi&Mem&Code&G&Arg&Tail& ->).
rewrite Heap in H;injection H as Same;subst header.
change(Some[ValWord(n2w 24:word 64)]=Some[ValWord bytes])in Arg;injection Arg as Same;subst bytes.
specialize(Room Limit);change(w2n(n2w 24:word 64))with 24 in Room.
set(body:=set_var(strlit "l")(ValWord hp)(set_locals(locals s)init))in*.
destruct(Ybia _ _ _ _ body fin ret Code Tail)
as(buffer&len&u&v&Hp&R&Top&M&Cu&Gu&A&Fields& ->).
set(fields:=set_var(strlit "p")(ValWord buffer)(set_locals(locals body)u))in*.
assert(L:Ya fields(strlit "l")hp).
{ unfold fields,body,Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;reflexivity. }
assert(S:YCa[strlit "p";strlit "cap"]fields).
{ intros key[<-|[<-|[]]];unfold fields,body;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;
[exists(panSem.Word buffer);reflexivity|exists(panSem.Word cap);exact Cap]. }
assert(Fit:w2n hp+24<=dimword 64)by(pose proof(w2n_lt Yz);lia).
destruct(YaAM(strlit "l") [strlit "p";strlit "cap"]24 Ybib
fresh_list_fields_checked fields v hp ret L S Fit Fields)as(_&_&Except).
change(holds frame(memory v)).
apply(YbBp frame hp(memory s) (memory v));[|exact Owned|exact Saved].
intros a Below;rewrite(Except a ltac:(left;lia)).
unfold fields;change(memory u a=memory s a);rewrite M;unfold body;change(memory init a=memory s a);now rewrite Mem.
Qed.
End QaDh.

Module QaDi.
Import Base Classical.
Import extra.
Import words.
Import lemmas.
Import finite_map.
Import string.
Import asm.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QU Qaw QaD QbJ Qae QaO.
Open Scope N_scope.
Local Opaque evaluate Yi.

Import QaDh QbD QaZ Qap Qhu Qdt Qay Qm2 Qex Qbc.
Import Parameters.

Definition Ybie {F} (header:mlstring)size names p:=
forall(s t:state 64 F)base hp ret frame,
code s=Yi ->Ya s header base ->YCa names s ->
FLOOKUP(globals s)(strlit "heap_ptr")=Some(ValWord hp) ->
w2n base+size<=w2n hp ->w2n hp<=w2n Yz ->
evaluate(p,s)=(Some(panSem.Return ret),t) ->
owned_below frame base ->holds frame(memory s) ->holds frame(memory t).

Lemma Ybif {F} names key(s:state 64 F)w:
YCa names s ->YCa(key::names)(set_var key(ValWord w)s).
Proof.
intros Old k In;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide(key=k))as[->|Different].
- exists(panSem.Word w);reflexivity.
- destruct In as[Same|In];[contradiction|exact(Old k In)].
Qed.
Lemma Ybig {F} header key(s:state 64 F)base val:
key<>header ->Ya s header base ->Ya(set_var key val s)header base.
Proof.
intros Diff V;unfold Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide(key=header));congruence.
Qed.
Lemma Ybih {F} key e p(s t:state 64 F)ret:
evaluate(Dec key One e p,s)=(Some(panSem.Return ret),t) ->
exists w u,evaluate(p,set_var key(ValWord w)s)=(Some(panSem.Return ret),u) /\memory t=memory u.
Proof.
rewrite evaluate_eqn;cbn[evaluate_body];destruct(eval s e)as[v|];[|discriminate].
destruct(bool_decide _)eqn:Shape;[|discriminate];apply bool_decide_spec in Shape.
destruct(Ye9 v(eq_sym Shape))as[w ->].
destruct(evaluate(p,_))as[r u]eqn:B;intros[= -> <-];exists w,u;split;[exact B|reflexivity].
Qed.
Lemma Ybii {F} header size names key e p:
key<>header ->@Ybie F header size(key::names)p ->
@Ybie F header size names(Dec key One e p).
Proof.
intros Diff Next s t base hp ret frame C Pointer Scalars Hp Floor Limit Run Below Saved.
destruct(Ybih _ _ _ _ _ _ Run)as(w&u&Tail&Mem);rewrite Mem.
apply(Next(set_var key(ValWord w)s)u base hp ret frame C
(Ybig _ _ _ _ _ Diff Pointer) (Ybif _ _ _ _ Scalars)Hp Floor Limit Tail Below Saved).
Qed.
Lemma Ybij {F} header size names key args p:
key<>header ->@Ybie F header size(key::names)p ->
@Ybie F header size names(DecCall key One(strlit "alloc")args p).
Proof.
intros Diff Next s t base hp ret frame C Pointer Scalars Hp Floor Limit Run Below Saved.
destruct(Ybia _ _ _ _ s t ret C Run)as(fresh&bytes&alloc&u&H&Fit&High&M&Ca&G&Arg&Tail& ->).
rewrite Hp in H;injection H as Eq;subst fresh;specialize(Fit Limit).
set(v:=set_locals(locals s)alloc)in*;set(entry:=set_var key(ValWord hp)v)in*.
change(holds frame(memory u)).
apply(Next entry u base(Yab hp bytes)ret frame Ca
(Ybig _ _ _ _ _ Diff Pointer) (Ybif _ _ _ _ Scalars));try assumption.
- change(FLOOKUP(globals alloc)(strlit "heap_ptr")=Some(ValWord(Yab hp bytes)));rewrite G,FLOOKUP_UPDATE;reflexivity.
- lia.
- unfold entry,v;change(holds frame(memory alloc));now rewrite M.
Qed.

Lemma Ybik {F} header size names off e p:
w2n off+8<=size ->scalar_field names e=true ->@Ybie F header size names p ->
@Ybie F header size names(Seq(Store(Op Add[Var Local header;Const off])e)p).
Proof.
intros Offset Scalar Next s t base hp ret frame C Ptr Names Heap Floor Hi Run Below Hold.
destruct(YaAK _ _ _ Scalar Names)as(v&V).
assert(A:eval s(Op Add[Var Local header;Const off])=Some(ValWord(base+off)%w))by exact(Ybd s header base off Ptr).
destruct(Ydq _ _ _ _ _(Ymh(Store(Op Add[Var Local header;Const off])e)eq_refl)Run)
as(u&Store&Tail).
rewrite evaluate_eqn in Store;cbn[evaluate_body]in Store;rewrite A,V in Store.
cbn[ValWord flatten mem_stores]in Store;unfold mem_store in Store.
destruct(classical_dec _)in Store;[injection Store as<-|discriminate Store].
set(u:=set_memory(combin.UPDATE(base+off)%w v(memory s))s)in*.
refine(Next u t base hp ret frame C Ptr Names Heap Floor Hi Tail Below _).
eapply holds_local;[|exact Hold].
intros a T;unfold u;cbn[memory set_memory];rewrite combin.APPLY_UPDATE_THM;destruct(decide _)as[Alias|];[|reflexivity].
exfalso;specialize(Below a T);subst a.
unfold word_add in Below;rewrite w2n_n2w,N.mod_small in Below;[lia|pose proof(w2n_lt Yz);lia].
Qed.
Lemma Ybil {F} header size names e:@Ybie F header size names(panLang.Return e).
Proof.
intros s t base hp ret frame C Ptr Fields Heap Floor Hi Run Below Hold.
rewrite evaluate_eqn in Run;cbn[evaluate_body]in Run.
destruct(eval s e);[destruct(_<=?_)|];try discriminate Run.
injection Run as _<-;exact Hold.
Qed.

Lemma Ybim {F} header size names key g(constant:word 64)p:
key<>header ->@Ybie F header size names p ->
@Ybie F header size names
(Seq(If g(Assign Local key(Const constant))panLang.Skip)p).
Proof.
intros Diff Next s t base hp ret frame C Ptr Names Heap Floor Hi Run Below Hold.
rewrite evaluate_eqn in Run;cbn[evaluate_body]in Run;rewrite fix_clock_evaluate in Run.
rewrite(evaluate_eqn(If _ _ _))in Run;cbn[evaluate_body]in Run.
destruct(eval s g)as[[[w]| | ]|];try discriminate Run.
destruct(negb _)in Run.
- rewrite(evaluate_eqn(Assign _ _ _))in Run;cbn[evaluate_body eval]in Run.
destruct(is_valid_value _ _ _ _)in Run;[|discriminate].
assert(Scalars:YCa names(set_var key(ValWord constant)s)).
{ intros k In;apply(Ybif names key s constant Names k);right;exact In. }
exact(Next(set_var key(ValWord constant)s)t base hp ret frame C
(Ybig _ _ _ _ _ Diff Ptr)Scalars Heap Floor Hi Run Below Hold).
- rewrite(evaluate_eqn panLang.Skip)in Run;exact(Next s t base hp ret frame C Ptr Names Heap Floor Hi Run Below Hold).
Qed.




Lemma Ybin {F} header names bytes tail(s t:state 64 F)hp ret frame:
@Ybie F header(w2n bytes)names tail ->
code s=Yi ->YCa names s ->
FLOOKUP(globals s)(strlit "heap_ptr")=Some(ValWord hp) ->w2n hp<=w2n Yz ->
evaluate(DecCall header One(strlit "alloc")[Const bytes]tail,s)=(Some(panSem.Return ret),t) ->
owned_below frame hp ->holds frame(memory s) ->holds frame(memory t).
Proof.
intros Frame C Names Hp Limit Run Below Safe.
destruct(Ybia _ _ _ _ s t ret C Run)
as(base&size&mid&fin&H&Fits&Hi&Mem&Code&G&Args&Tail& ->).
rewrite Hp in H;injection H as Eq;subst base.
change(Some[ValWord bytes]=Some[ValWord size])in Args;injection Args as Eq;subst size.
set(v:=set_locals(locals s)mid)in*;set(entry:=set_var header(ValWord hp)v)in*.
change(holds frame(memory fin)).
apply(Frame entry fin hp(Yab hp bytes)ret frame Code);try assumption.
- unfold entry,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide(header=header));congruence.
- intros k In;apply(Ybif names header v hp Names k);right;exact In.
- unfold entry,v;cbn[set_var set_locals globals];rewrite G,FLOOKUP_UPDATE;reflexivity.
- exact(Fits Limit).
- unfold entry,v;change(holds frame(memory mid));now rewrite Mem.
Qed.
End QaDi.

Module QaDj.
Import Base Classical.
Import extra.
Import words.
Import lemmas.
Import finite_map.
Import string.
Import asm.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QU Qaw QaD QbJ Qae QaO.
Open Scope N_scope.
Local Opaque evaluate Yi.

Import QaDh QbD QaZ Qap Qhu Qdt Qay Qm2 Qex Qbc.
Import Parameters.

Import QaDi.

Definition Ybio:=match Yh guestFn_htab_new with
|DecCall _ _ _[panLang.Const n]_=>n
|_=>n2w 0 end.
Definition Ybip:=match Yh guestFn_htab_new with
|DecCall _ _ _ _ q=>q
|_=>panLang.Skip end.
Example new_table_entry:
Yh guestFn_htab_new=DecCall(strlit "t")One(strlit "alloc")[panLang.Const Ybio]Ybip.
Proof. reflexivity. Qed.

Lemma Ybiq {F}:
@Ybie F(strlit "t") (w2n Ybio)[strlit "key_len";strlit "cap"]Ybip.
Proof.
cbv[Ybip Yh guestFn_htab_new body].
repeat first[solve[apply Ybil]|
apply Ybim;[discriminate|]|
apply Ybii;[discriminate|]|
apply Ybij;[discriminate|]|
apply Ybik;[vm_compute;discriminate||reflexivity|vm_compute;reflexivity|]].
Qed.

Theorem Ybir {F} (s t:state 64 F)hp key_len cap ret frame:
code s=Yi ->FLOOKUP(globals s)(strlit "heap_ptr")=Some(ValWord hp) ->
w2n hp<=w2n Yz ->Ya s(strlit "key_len")key_len ->Ya s(strlit "cap")cap ->
evaluate(Yh guestFn_htab_new,s)=(Some(panSem.Return ret),t) ->
owned_below frame hp ->holds frame(memory s) ->holds frame(memory t).
Proof.
intros C Heap Limit Key Cap Run Below Safe;rewrite new_table_entry in Run.
apply(Ybin(strlit "t") [strlit "key_len";strlit "cap"]Ybio Ybip s t hp ret frame
Ybiq C);try assumption.
intros k[<-|[<-|[]]];[exists(panSem.Word key_len);exact Key|exists(panSem.Word cap);exact Cap].
Qed.
End QaDj.

Module QgV.
Import Base.
Import words.
Import panSem.
Import QaO QY QZ.
Open Scope N_scope.

Definition YYe(out scratch frame:word 64):heap_assertion:=
YbBn(YiB(out+n2w 80)%w(Word scratch))
(YiB(out+n2w 88)%w(Word frame)).

Lemma Ybis {F} (s:state 64 F)out scratch frame:
w2n out+96<=dimword 64 ->
holds(YYe out scratch frame)(memory s) <->
Yj s out 80=Word scratch/\Yj s out 88=Word frame.
Proof.
intro Fit;cbn[YYe YbBn YiB holds cells];split;[tauto|].
intros[Scratch Frame];split;[|exact(conj Scratch Frame)].
intros a L R;rewrite L in R;apply(f_equal w2n)in R;rewrite !Yq in R by lia;lia.
Qed.

Lemma Ybit out scratch frame frontier:
w2n out+96<=w2n frontier ->owned_below(YYe out scratch frame)frontier.
Proof.
intros Fits a In;cbn[YYe YbBn YiB cells]in In.
destruct In as[->| ->];rewrite Yq by(pose proof(w2n_lt frontier);lia);lia.
Qed.
End QgV.

Module QaDk.
Import Base Classical.
Import words.
Import string.
Import finite_map.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Parameters.
Import QN QQ QU QJ Qaf Qao Qcs QcY Qdx Ql3 Qax Qq2 Qft Qeq Qfh Qe0 Qbv QdN Qdu QzJ QDm QEd QDC QmA QbH Qai QG QY Qab.
Open Scope N_scope.
Local Opaque evaluate Yi.

Lemma Ybiu {F} tail(caller s:state 64 F)p low:
code caller=Yi ->YCI tail=true ->
YjA(Yks low)caller ->reached tail caller p s ->
YbfR p=true ->YjA(Yks low)s.
Proof.
intros C Q Init At Observe;unfold YCI in Q.
apply Bool.andb_true_iff in Q as[Q NoInit];apply Bool.andb_true_iff in Q as[Marks Pure].
refine(Ym9 tail caller low C _ YbfR
(proj2 output_retention_observer_checked)Marks Pure Init p s At Observe).
intros sub u args Site Here.
pose proof(YaT _ _(proj1(proj2 output_floor_checks))_ _ _ _ C NoInit Site)as Absent.
destruct sub;cbn[YN]in Here;try contradiction;destruct Here as[->_];discriminate Absent.
Qed.

Lemma Ybiv flag:output_flow flag Ybf4=true ->flag=true.
Proof. destruct flag;[reflexivity|vm_compute;discriminate]. Qed.

Theorem Ybiw {F} (start s:state 64 F):
mapped start ->base_addr start=n2w sourceBase ->
reached QG.entry_call start(Ybev system_pair)s ->
YD QG.entry_call start(clock s+1) ->
YC QG.entry_call start(clock s+1) ->
exists before out entry returned,
reached QG.entry_call start Ybf entry/\
evaluate(Ybf,entry)=(Some(panSem.Return(ValWord out)),returned) /\
clock before<=clock returned/\
reached QG.entry_call start Ybf4 before/\
reached QG.entry_call start Ybf5 before/\
evaluate(Ybf5,before)=(None,s) /\
Ya before(strlit "out")out/\Ya s(strlit "out")out/\
(forall off,off=80 \/off=88 ->Yj s out off=Yj before out off).
Proof.
intros M B At Earlier Saved;pose proof(proj1 M)as C.
destruct(YbiP start s C At)as(before&CopyAt&ParentAt&Copy&Slots).
destruct(Ybfd QG.entry_call start C eq_refl eq_refl _ _ ParentAt)as(flag&Check&Trace).
destruct(Trace(Ybiv flag Check))as(out&entry&returned&tail&caller&Out&Entry&Return&Time&Code&Global&Conditions&Tail).
pose proof(evaluate_clock _ _ _ _ Copy)as ClockCopy.
pose proof(YbiM _ _ _ Return)as ClockWrapper.
destruct(YbiL start entry(clock s+1)M B Earlier Saved Entry ltac:(lia))
as(hp&fp&sp& (Heap&_) &_&High&_).
pose proof(YAJ entry returned(ValWord out) (YP _ _ C _ _ Entry)Return)as(base&Same&Hp&_).
injection Same as Eq;subst base;rewrite Heap in Hp;injection Hp as Eq;subst hp.
assert(Init:YjA(Yks(w2n out+96))caller).
{ unfold YjA;rewrite Global.
exact(YbiO entry returned out(YP _ _ C _ _ Entry)Heap High Return). }
assert(TailCopy:reached tail caller Ybf5 before).
{ rewrite system_copy_pair_shape in Tail;eapply reached_child;[exact Tail|apply seq_left_run]. }
destruct(Ybiu tail caller before Ybf5(w2n out+96)Code Conditions Init TailCopy(proj1 output_retention_observer_checked))
as(floor&AtFloor&Lower&Upper).
exists before,out,entry,returned;repeat split;try assumption.
- unfold Ya;rewrite Slots;exact Out.
- exact(YbiY before s out floor(path_mapped _ _ _ _ M CopyAt)Out AtFloor Lower Upper Copy).
Qed.
End QaDk.

Module Qlf.
Import Base Classical.
Import string.
Import words.
Import finite_map.
Import mlstring.
Import panLang.
Import panSem.
Import Ast.
Import Parameters.
Import QN QT QU QJ Qaf Qaa QQ QG Qao QbO QcU Qai QaDh QaDj QaO QgV.
Open Scope N_scope.
Local Opaque guestAst Yi evaluate.

Inductive fresh_constructor:=ListHeader|HashTableHeader|TrieBranch.
Definition Ybix k:=Yh(match k with
|ListHeader=>guestFn_lst_new
|HashTableHeader=>guestFn_htab_new
|TrieBranch=>guestFn_node_new_branch end).
Definition Ybiy {F} k(s:state 64 F):=
match k with
|ListHeader=>exists cap,Ya s(strlit "cap")cap
|HashTableHeader=>exists keylen cap,Ya s(strlit "key_len")keylen/\Ya s(strlit "cap")cap
|TrieBranch=>True end.






Import QaDk QDm QmA QbH QY.




Import list.
Import QbD Qam.

Definition Ybiz k:=strlit(match k with
|ListHeader=>"lst_new"
|HashTableHeader=>"htab_new"
|TrieBranch=>"node_new_branch" end).

Lemma Ybj0(tab:fmap funname(list(varname*shape)*(prog 64*shape)))f key1 key2 expected ret
(args:list(panSem.v 64))body ls sh:
key1<>key2 ->
FLOOKUP tab f=Some([(key1,One);(key2,One)],(expected,ret)) ->
lookup_code tab f args=Some(body,(ls,sh)) ->
body=expected/\exists a b,FLOOKUP ls key1=Some(ValWord a) /\FLOOKUP ls key2=Some(ValWord b).
Proof.
intros Diff D;unfold lookup_code;rewrite D;destruct(_&&_)%bool eqn:Check;[|discriminate].
intros[= -> <- _];apply Bool.andb_true_iff in Check as[_ Shape];apply bool_decide_spec in Shape.
destruct args as[|v args];[inversion Shape|].
inversion Shape as[|x y xs ys V Tail];subst.
destruct args as[|u rest];[inversion Tail|].
inversion Tail as[|x y xs ys U End];subst;inversion End;subst.
destruct(Ye9 v(eq_sym V))as[a ->].
destruct(Ye9 u(eq_sym U))as[b ->].
split;[reflexivity|exists a,b;split];cbn[ZIP MAP List.map FUPDATE_LIST].
- change(FLOOKUP((FEMPTY|+ (key1,ValWord a)) |+ (key2,ValWord b))key1=Some(ValWord a)).
rewrite !FLOOKUP_UPDATE;destruct(decide(key2=key1)),(decide(key1=key1));congruence.
- change(FLOOKUP((FEMPTY|+ (key1,ValWord a)) |+ (key2,ValWord b))key2=Some(ValWord b)).
rewrite FLOOKUP_UPDATE;destruct(decide(key2=key2));congruence.
Qed.

Lemma Ybj1 {F} k(s:state 64 F)args p ls sh:
code s=Yi ->QJ.entry_call s(Ybiz k)args p ls sh ->
p=Ybix k/\Ybiy k(set_locals ls(dec_clock s)).
Proof.
intros C(values&Eval&Look&Tick);rewrite C in Look;destruct k;cbn[Ybiz Ybix]in Look|-*.
- assert(D:FLOOKUP Yi(strlit "lst_new")=Some([(strlit "esz",One);(strlit "cap",One)],(Yh guestFn_lst_new,One)))by(vm_compute;reflexivity).
destruct(Ybj0 Yi(strlit "lst_new") (strlit "esz") (strlit "cap")
(Yh guestFn_lst_new)One values p ls sh ltac:(discriminate)D Look)as[-> (esz&cap&A&B)].
exact(conj eq_refl(ex_intro _ cap B)).
- assert(D:FLOOKUP Yi(strlit "htab_new")=Some([(strlit "key_len",One);(strlit "cap",One)],(Yh guestFn_htab_new,One)))by(vm_compute;reflexivity).
destruct(Ybj0 Yi(strlit "htab_new") (strlit "key_len") (strlit "cap")
(Yh guestFn_htab_new)One values p ls sh ltac:(discriminate)D Look)as[-> (len&cap&A&B)].
exact(conj eq_refl(ex_intro _ len(ex_intro _ cap(conj A B)))).
- assert(D:FLOOKUP Yi(strlit "node_new_branch")=Some([],(Yh guestFn_node_new_branch,One)))by(vm_compute;reflexivity).
rewrite<-C in Look.
exact(conj(Yai s(strlit "node_new_branch")values[] (Yh guestFn_node_new_branch)One p ls sh C D Look)Logic.I).
Qed.
End Qlf.

Module QfW.
Import Base Classical.
Import words.
Import finite_map.
Import panLang.
Import panSem panProps.
Import QJ.

Open Scope N_scope.
Local Opaque evaluate.

Lemma Ybj2 {F} p(s:state 64 F) :
clock(snd(evaluate(p,s))) <=clock s.
Proof.
destruct(evaluate(p,s))as[r t]eqn:Run. exact(evaluate_clock _ _ _ _ Run).
Qed.

Local Ltac resume_entry H:=
destruct H as(vs&Args&Lookup&Nonzero);
rewrite Args,Lookup, (proj2(N.eqb_neq _ _)Nonzero),fix_clock_evaluate.

Local Ltac later_clock:=
lazymatch goal with
| |- clock(snd(evaluate(?p,?s))) <= ?bound=>
etransitivity; [apply(Ybj2 p s)|cbn[snd clock set_var set_locals set_clock];reflexivity]
end.

 
Lemma YD2 {F} p(s:state 64 F)q u:
child_run p s q u ->clock(snd(evaluate(p,s))) <=clock(snd(evaluate(q,u))).
Proof.
intros Edge. destruct Edge;
rewrite(evaluate_eqn _)at 1;cbn[evaluate_body];try rewrite fix_clock_evaluate.
- rewrite H. rewrite(proj2(bool_decide_spec _)H0).
change(set_var x val s)with(set_locals(locals s|+ (x,val))s).
destruct(evaluate(p,set_locals(locals s|+ (x,val))s));reflexivity.
- destruct(evaluate(p,s))as[[res|]next].
+reflexivity.
+apply(Ybj2 q next).
- now rewrite H.
- rewrite H. cbn[ValWord]. now destruct(negb _).
- resume_entry H.
destruct(evaluate(body,set_locals ls(dec_clock s)))as[[res|]next];
[destruct res|];try reflexivity.
+destruct(negb _); [reflexivity|].
destruct kind as[[[[k name]|]handler]|];try reflexivity.
destruct(is_valid_value _ _ _ _);destruct k;reflexivity.
+destruct kind as[[dst[[tag[key handler]]|]]|];try reflexivity.
destruct(bool_decide _); [|reflexivity].
destruct(FLOOKUP(eshapes s)_); [|reflexivity].
destruct(_&&_)%bool; [|reflexivity].
later_clock.
- resume_entry H.
destruct(evaluate(body,set_locals ls(dec_clock s)))as[[res|]next];
[destruct res|];try reflexivity.
destruct(_&&_)%bool; [|reflexivity].
destruct(evaluate(q,_))as[rr finish]eqn:Tail.
pose proof(evaluate_clock _ _ _ _ Tail)as Clock.
exact Clock.
- rewrite H. cbn[ValWord]. assert(Nonzero:bool_decide(w=n2w 0) =false).
{ destruct(bool_decide _)eqn:Zero; [apply bool_decide_spec in Zero;contradiction|reflexivity]. }
rewrite Nonzero, (proj2(N.eqb_neq _ _)H1).
cbn[negb].
destruct(evaluate(p,dec_clock s))as[[res|]next]; [destruct res|];
try reflexivity;apply(Ybj2 _ next).
- rewrite H. cbn[ValWord]. assert(Nonzero:bool_decide(w=n2w 0) =false).
{ destruct(bool_decide _)eqn:Zero; [apply bool_decide_spec in Zero;contradiction|reflexivity]. }
rewrite Nonzero, (proj2(N.eqb_neq _ _)H1).
cbn[negb]. rewrite H2. destruct H3 as[->| ->];reflexivity.
- resume_entry H. rewrite H0.
rewrite(proj2(bool_decide_spec _)eq_refl),H1.
rewrite(proj2(bool_decide_spec _)H2),H3. reflexivity.
- resume_entry H. rewrite H0.
rewrite(proj2(bool_decide_spec _)H1), (proj2(bool_decide_spec _)H2).
destruct(evaluate(q,_));reflexivity.
Qed.

Theorem Ywc {F} root(start:state 64 F)p s:
reached root start p s ->clock(snd(evaluate(root,start))) <=clock s.
Proof.
intros Path.
assert(Bound:clock(snd(evaluate(root,start))) <=clock(snd(evaluate(p,s)))).
{ induction Path; [reflexivity|].
eapply N.le_trans; [exact IHPath|exact(YD2 _ _ _ _ H)]. }
eapply N.le_trans; [exact Bound|].
destruct(evaluate(p,s))as[r t]eqn:Run. exact(evaluate_clock _ _ _ _ Run).
Qed.
End QfW.

Module QgS.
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
Import QN QT QU QaD Qaw QQ Qag QcD QaP QaO Qae QbJ QaG QZ QgT Qfl QdT Qdd Qbf QaK Qad.

Open Scope N_scope.
Local Opaque evaluate Yi.

Local Abbreviation YgP:= (Yh guestFn_alloc).

Lemma Ybj3 {F} key sh args tail(s t:state 64 F)r:
code s=Yi ->
evaluate(DecCall key sh(strlit "alloc")args tail,s) = (r,t) ->
(forall a,memory t a=memory s a) \/
exists size ls v mid last,
extra.OPT_MMAP(eval s)args=Some[ValWord size] /\
Ya(set_locals ls(dec_clock s)) (strlit "n")size/\
evaluate(YgP,set_locals ls(dec_clock s)) = (Some(panSem.Return v),mid) /\
evaluate(tail,set_var key v(set_locals(locals s)mid)) = (r,last) /\
memory t=memory last/\ (forall a,memory mid a=memory s a).
Proof.
intros Code Run. rewrite evaluate_eqn in Run. cbn[evaluate_body]in Run.
destruct(extra.OPT_MMAP _ _)as[vs|]eqn:Args; [|injection Run as<- <-;now left].
destruct(lookup_code _ _ _)as[[body[ls rt]]|]eqn:Lookup;
[|injection Run as<- <-;now left].
destruct(clock s=? 0); [injection Run as<- <-;now left|].
rewrite fix_clock_evaluate in Run.
rewrite Code in Lookup.
destruct(Yd1 _ _ _ _ _ _ _ _ Yew Lookup)as(size& -> &Param& ->).
destruct(evaluate(YgP,_))as[res mid]eqn:Allocated.
assert(Mem:forall a,memory mid a=memory s a).
{ intro a. apply(YbfK YgP(set_locals ls(dec_clock s))mid res a).
- exact Code.
- vm_compute;reflexivity.
- reflexivity.
- exact Allocated. }
destruct res as[[]|];try solve[injection Run as<- <-;now left].
destruct(_&&_)%bool in Run; [|injection Run as<- <-;now left].
destruct(evaluate(tail,_))as[rr last]eqn:Tail. injection Run as<- <-.
right. exists size,ls,v,mid,last. repeat split;try assumption.
Qed.

Section RecordPrefix.
Variables(YbAU:mlstring) (width:N).
Definition Ybj4 {F} p:=
forall(s t:state 64 F)tab r,
mapped s ->Ya s YbAU tab ->w2n tab+width<=dimword 64 ->
evaluate(p,s) = (r,t) ->forall a,w2n a+8<=w2n tab ->memory t a=memory s a.

Lemma Ybj5 {F} e: @Ybj4 F(panLang.Return e).
Proof.
intros s t tab r _ _ _ Run a _.
rewrite evaluate_eqn in Run. cbn[evaluate_body]in Run.
destruct(eval s e); [destruct(_<=? _)in Run|];injection Run as _<-;reflexivity.
Qed.

Lemma Ybj6 {F} k sh e q:
k<>YbAU -> @Ybj4 F q -> @Ybj4 F(Dec k sh e q).
Proof.
intros Name Tail s t tab r Map Ptr Fit Run a Below.
rewrite evaluate_eqn in Run. cbn[evaluate_body]in Run.
destruct(eval s e)as[v|]; [|injection Run as _<-;reflexivity].
destruct(bool_decide _); [|injection Run as _<-;reflexivity].
destruct(evaluate(q,_))as[rr last]eqn:Body. injection Run as<- <-.
exact(Tail(set_var k v s)last tab rr Map(Yat _ _ _ _ _ Name Ptr)
Fit Body a Below).
Qed.

Lemma Ybj7 {F} k sh args q:
k<>YbAU -> @Ybj4 F q ->
@Ybj4 F(DecCall k sh(strlit "alloc")args q).
Proof.
intros Name Tail s t tab r Map Ptr Fit Run a Below.
destruct(Ybj3 k sh args q s t r(proj1 Map)Run)
as[Keep|(size&ls&v&mid&last&_&_&Alloc&Execute&Memory&Keep)].
- exact(Keep a).
- rewrite Memory.
set(entry:=set_var k v(set_locals(locals s)mid))in*.
assert(EPtr:Ya entry YbAU tab)by(apply Yat; [exact Name|exact Ptr]).
assert(EMap:mapped entry)by
exact(YQ _(set_locals ls(dec_clock s))_ _ Alloc Map).
rewrite(Tail entry last tab r EMap EPtr Fit Execute a Below).
exact(Keep a).
Qed.

Lemma Ybj8 {F} e off q:
off<width -> @Ybj4 F q ->
@Ybj4 F(Seq(Store(increment YbAU(n2w off))e)q).
Proof.
intros Offset Tail s t tab r Map Ptr Fit Run a Below.
rewrite evaluate_eqn in Run. cbn[evaluate_body]in Run. rewrite fix_clock_evaluate in Run.
destruct(evaluate(Store(increment YbAU(n2w off))e,s))as[rr next]eqn:Write.
destruct rr as[res|].
- injection Run as<- <-. rewrite evaluate_eqn in Write. cbn[evaluate_body]in Write.
rewrite(Ybd _ _ _ _ Ptr)in Write. cbn[ValWord]in Write.
destruct(eval s e); [|injection Write as _<-;reflexivity].
destruct(mem_stores _ _ _ _)in Write; [discriminate Write|].
injection Write as _<-. reflexivity.
- assert(NextPtr:Ya next YbAU tab)by
(unfold Ya;rewrite(proj1(Ybj _ _ _ _ Write));exact Ptr).
rewrite(Tail next t tab r(YQ _ _ _ _ Write Map)NextPtr Fit Run a Below).
eapply(YrW s next _ _(tab+n2w off)%w(w2n tab)Map
(Ybd _ _ _ _ Ptr)); [rewrite Yq by lia;lia|exact Write|lia].
Qed.

Lemma Ybj9 {F} head q:
Ylx no_reads head=true ->QaP.framed YbAU head=true ->
@Ybj4 F q -> @Ybj4 F(Seq head q).
Proof.
intros Read Frame Tail s t tab r Map Ptr Fit Run a Below.
rewrite evaluate_eqn in Run. cbn[evaluate_body]in Run. rewrite fix_clock_evaluate in Run.
destruct(evaluate(head,s))as[rr next]eqn:First.
pose proof(f_equal fst(Yf5 _(@Yg5 F)_ Read
_ _ _(proj1 Map)First))as Same.
destruct rr.
- injection Run as<- <-. exact(f_equal(fun m=>m a)Same).
- assert(NextPtr:Ya next YbAU tab)by
(unfold Ya;rewrite(QaP.Ybk _ _ Frame _ _ _ First Logic.I);exact Ptr).
rewrite(Tail next t tab r(YQ _ _ _ _ First Map)NextPtr Fit Run a Below).
exact(f_equal(fun m=>m a)Same).
Qed.

End RecordPrefix.

Definition YbjA {F}:=@Ybj4(strlit "t")88 F.
Lemma YbjB {F} e: @YbjA F(panLang.Return e).
Proof. exact(@Ybj5(strlit "t")88 F e). Qed.

Lemma YbjC {F} k sh e q:
k<>strlit "t" -> @YbjA F q -> @YbjA F(Dec k sh e q).
Proof. exact(@Ybj6(strlit "t")88 F k sh e q). Qed.

Lemma YbjD {F} k sh args q:
k<>strlit "t" -> @YbjA F q ->
@YbjA F(DecCall k sh(strlit "alloc")args q).
Proof. exact(@Ybj7(strlit "t")88 F k sh args q). Qed.

Lemma YbjE {F} e off q:
off<88 -> @YbjA F q ->
@YbjA F(Seq(Store(increment(strlit "t") (n2w off))e)q).
Proof. exact(@Ybj8(strlit "t")88 F e off q). Qed.

Lemma YbjF {F} head q:
Ylx no_reads head=true ->QaP.framed(strlit "t")head=true ->
@YbjA F q -> @YbjA F(Seq head q).
Proof. exact(@Ybj9(strlit "t")88 F head q). Qed.

Lemma YbjG {F} : @YbjA F constructor_tail.
Proof.
unfold constructor_tail,Yh. cbn[guestFn_htab_new body].
repeat first[apply YbjB|apply YbjC; [discriminate|]|
apply YbjD; [discriminate|]|
lazymatch goal with|- YbjA(Seq(Store(Op asm.Add[_;Const(n2w ?off)]) ?e) ?q) =>
apply(YbjE e off q); [vm_compute;reflexivity|]end|
apply YbjF; [reflexivity|reflexivity|]].
Qed.

Theorem YbjH {F} (s t:state 64 F)hp r a:
mapped s ->Yo s hp ->w2n hp<=w2n Yz ->
w2n a+8<=w2n hp ->
evaluate(Yh guestFn_htab_new,s) = (r,t) ->
memory t a=memory s a.
Proof.
intros Map Heap Limit Below Run.
change(evaluate(DecCall(strlit "t")One(strlit "alloc")
[Const(n2w 88)]constructor_tail,s) = (r,t))in Run.
destruct(Ybj3 _ _ _ _ s t r(proj1 Map)Run)
as[Keep|(size&ls&val&mid&last&Args&Param&Alloc&Tail&Memory&Keep)].
- exact(Keep a).
- change(Some[ValWord(n2w 88:word 64)] =Some[ValWord size])in Args.
injection Args as<-.
destruct(YdT(set_locals ls(dec_clock s))mid(n2w 88)val
(proj1 Map)Param Alloc)as(base&Base&Size&_& -> &_&_).
change(Yo s base)in Base. unfold Yo in Heap,Base.
rewrite Heap in Base. injection Base as<-.
specialize(Size Limit).
change(w2n(n2w 88:word 64))with 88 in Size.
assert(Fit:w2n hp+88<=dimword 64)by
(pose proof(w2n_lt(Yab hp(n2w 88)));lia).
rewrite Memory.
set(entry:=set_var(strlit "t") (ValWord hp) (set_locals(locals s)mid))in*.
rewrite(YbjG entry last hp r
(YQ _(set_locals ls(dec_clock s))_ _ Alloc Map)
(YaS _ _ _)Fit Tail a Below).
exact(Keep a).
Qed.

Import QJ Qaf Qbi QcU Qlf QbO QgV Qai QbH QG.




Import QfW Qco.
End QgS.

Module QlC.
Import Base Classical.
Import words.
Import string.
Import finite_map.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Parameters.
Import QN QQ QU QJ Qaf Qao Qcs QcY Qdx Ql3 Qax Qq2 Qft Qeq Qfh Qe0 Qbv QdN Qdu QzJ QDm QEd QDC QmA QbH Qai QG QY Qab.
Open Scope N_scope.
Local Opaque evaluate Yi.

Import string.
Import Ast.
Import QbO QcG QaM Qae Qaa QcU QT.
Definition YbjI(p:prog 64) :=
match p with Dec key _ _ _=>bool_decide(key=strlit "klen") |_=>false end.
Example setter_floor_checked:
forallb(YaG YbjI QcG.writer_family)(functions guestAst)=true.
Proof. vm_compute;reflexivity. Qed.
End QlC.

Module QaDl.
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
Import QT QU QN Qaw Qat QaE QwI Qnv QeX QQ QbS Qmk QgM QY Qak.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import Qad QgT QZ Qae QaG QaK QaZ Qay Qak QaD QN QT Qgv Qn8 Qa6 Qbf Qa0 Qap QdI QiZ Qbc Ql6 Qgs Qnv QdM Qlw QiG Qm4 QuW Qej Qec QaH Qw4 QoT QyD Qdj QKT QNA Qa1 Qeg Q9E QgP QaAl QaB7 QyE Qlt.
Lemma YbjJ {F} (s t:state 64 F)tab keys(nodes:word 64)idx stride size:
code s=Yi ->Ya s(strlit "t")tab ->
memaddrs s(tab+n2w 32)%w ->Yj s tab 32=panSem.Word keys ->
Ya s(strlit "n") (n2w idx) ->Ya s(strlit "stride") (n2w stride) ->Ya s(strlit "klen") (n2w size) ->
w2n tab+88<=w2n keys ->w2n keys+idx*stride+size<=w2n nodes ->
w2n keys+idx*stride<dimword 64 ->size+32<dimword 64 ->
evaluate(Y7v,s)=(None,t) ->
forall a,(w2n a+8<=w2n keys+idx*stride \/w2n keys+idx*stride+size<=w2n a) ->memory t a=memory s a.
Proof.
intros C T Dom Key I Str Len Below Above Addr Fit Run.
assert(D:eval s YZm=Some(ValWord(keys+n2w(idx*stride))%w)).
{ unfold YZm;cbn[eval extra.OPT_MMAP];rewrite(Ydg _ _ _ _ T Dom Key),I,Str.
change(Some(ValWord(keys+((n2w idx*n2w stride)+n2w 0))%w)=Some(ValWord(keys+n2w(idx*stride))%w)).
rewrite(proj1 WORD_ADD_0),word_mul_n2w;reflexivity. }
pose proof(Yq keys(idx*stride)Addr)as Address.
destruct(copy_call_range s t YZm(Var Local(strlit "key")) (Var Local(strlit "klen"))_ size C D Len Fit ltac:(rewrite Address;pose proof(w2n_lt nodes);lia)Run)as(Loc&O).
intros a Outside;apply O;rewrite Address;exact Outside.
Qed.
Theorem YbjK {F} (s t:state 64 F)tab idx size stride keys nodes order pos cap value ret:
code s=Yi ->Ya s(strlit "t")tab ->Ya s(strlit "n")idx ->
FLOOKUP(locals s) (strlit "value")=Some(Val value) ->
Yzx s tab idx size stride keys nodes order pos cap ->
evaluate(Y1e,s)=(Some(panSem.Return ret),t) ->
forall a,(w2n a+8<=w2n keys+w2n idx*stride \/w2n keys+w2n idx*stride+size<=w2n a) ->
~YUF nodes idx a ->a<>Yfl order pos ->a<>(tab+n2w 24)%w ->memory t a=memory s a.
Proof.
intros Code T I V(Ranges&Ix&Bound&Low&Room&Small&Len&Str&Key&Nodes&Count&Ord)Run.
destruct(returned_decl _ _ _ _ _ _ _ Run)as(len&last&Read&Tail& ->).
rewrite(Ydg _ _ _ _ T(proj1 Len) (proj2 Len))in Read;injection Read as<-.
set(one:=set_var(strlit "klen") (ValWord(n2w size))s)in*.
assert(T1:Ya one(strlit "t")tab)by(apply Yat;[discriminate|exact T]).
destruct(returned_decl _ _ _ _ _ _ _ Tail)as(w&fin&Read&Body& ->).
rewrite(Ydg _ _ _ _ T1(proj1 Str) (proj2 Str))in Read;injection Read as<-.
set(two:=set_var(strlit "stride") (ValWord(n2w stride))one)in*.
assert(T2:Ya two(strlit "t")tab)by(apply Yat;[discriminate|exact T1]).
assert(I2:Ya two(strlit "n")idx)by(repeat(apply Yat;[discriminate|]);exact I).
assert(K2:Ya two(strlit "klen") (n2w size))by(apply Yat;[discriminate|apply YaS]).
destruct(Ydq _ _ _ _ _(Ymh Y7v eq_refl)Body)as(u&Copy&Stores).
assert(Id:Ya two(strlit "n") (n2w(w2n idx)))by(now rewrite n2w_w2n).
destruct(YaZB two u tab keys nodes(w2n idx)stride size Code T2(proj1 Key) (proj2 Key)Id(YaS _ _ _)K2 Low Room ltac:(pose proof(w2n_lt nodes);lia)Small Copy)as(Lu&Hu&Upper&_).
pose proof(proj1(evaluate_invariants _ _ _ _ Copy))as Du.
assert(Slots:forall f x,f+8<=88 ->Yan s tab f x ->Yan u tab f x).
{ intros f x B(D&C);split;[rewrite Du|rewrite Hu by exact B];assumption. }
assert(Vu:FLOOKUP(locals u) (strlit "value")=Some(Val value))by(rewrite Lu;unfold two,one;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;exact V).
intros a Outside Out Dist CountDist.
transitivity(memory u a).
2:{ exact(YbjJ two u tab keys nodes(w2n idx)stride size Code T2(proj1 Key) (proj2 Key)Id(YaS _ _ _)K2 Low Room ltac:(pose proof(w2n_lt nodes);lia)Small Copy a Outside). }
exact(YbXk u fin tab nodes idx(n2w size)value pos order cap ret Ranges Ix Bound
ltac:(unfold Ya;rewrite Lu;exact T2)ltac:(unfold Ya;rewrite Lu;exact I2)ltac:(unfold Ya;rewrite Lu;exact K2)Vu
(Slots 40 _ ltac:(lia)Nodes) (Slots 24 _ ltac:(lia)Count) (Slots 48 _ ltac:(lia)Ord)Stores a Out Dist CountDist).
Qed.

Import QkV.
Theorem YbjL {F} (s t:state 64 F)tab idx size stride keys nodes order pos cap value ret:
code s=Yi ->Ya s(strlit "t")tab ->Ya s(strlit "n")idx ->
FLOOKUP(locals s)(strlit "value")=Some(Val value) ->
Yzx s tab idx size stride keys nodes order pos cap ->
evaluate(Y1e,s)=(Some(panSem.Return ret),t) ->
forall a,w2n a+8<=w2n keys ->a<>(tab+n2w 24)%w ->memory t a=memory s a.
Proof.
intros Code T I V Layout Run a Before Count.
pose proof Layout as((H&NRoom&ORoom) &Ix&Pos&Low&Space&_).
apply(YbjK s t tab idx size stride keys nodes order pos cap value ret Code T I V Layout Run a);[left;lia| | |exact Count].
- intros(off&Off&Eq). apply(f_equal w2n)in Eq.
destruct Off as[<-|[<-|[<-|[<-|[]]]]];
rewrite(Yq7 nodes idx _ cap)in Eq by
(first[exact Ix|reflexivity|change(w2n nodes+(cap+1)*32<=18446744073709551616);change(w2n Yz)with 2952790016 in ORoom;lia]);lia.
- intros Eq. apply(f_equal w2n)in Eq. rewrite(YMy _ _ cap ORoom Pos)in Eq;lia.
Qed.
End QaDl.

Module QaDm.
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
Import QT QU QN Qaw Qat QaE QwI Qnv QeX QQ QbS Qmk QgM QY Qak.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import Qad QgT QZ Qae QaG QaK QaZ Qay Qak QaD QN QT Qgv Qn8 Qa6 Qbf Qa0 Qap QdI QiZ Qbc Ql6 Qgs Qnv QdM Qlw QiG Qm4 QuW Qej Qec QaH Qw4 QoT QyD Qdj QKT QNA Qa1 Qeg Q9E Qxy Q23 Qlt QaDl QyE.
Theorem YbjM {F} (s t:state 64 F)tab next size stride keys nodes order pos cap value ret:
mapped s ->Ya s(strlit "t")tab ->FLOOKUP(locals s)(strlit "value")=Some(Val value) ->
Ydf s tab(n2w 0)next cap stride ->w2n next<=cap ->w2n pos<cap ->
YdE s tab keys nodes order pos size stride cap ->
evaluate(Yh guestFn_htab_new_leaf,s)=(Some(panSem.Return ret),t) ->
forall a,(w2n a+8<=w2n keys+w2n next*stride \/w2n keys+w2n next*stride+size<=w2n a) ->
~YUF nodes next a ->a<>Yfl order pos ->a<>(tab+n2w 24)%w ->a<>(tab+n2w 64)%w ->
memory t a=memory s a.
Proof.
intros M T V Head Ix P Layout0 Run.
pose proof Layout0 as(Ranges&Low&Room&_&Width&Len&Str&K&N&Count&O).
pose proof Ranges as(_&RoomN&RoomO);change(w2n Yz)with 2952790016 in RoomO.
assert(Small:cap+2<dimword 64/\ size+32<dimword 64)by(change(dimword 64)with 18446744073709551616;nia).
rewrite Y26 in Run.
destruct(Ya8 _ _ _ _ _ _ _ _ Run)as(vs&pc&ls&sh&id&z&fin&A&L&Node&Tail& ->).
cbn[extra.OPT_MMAP eval]in A;rewrite T in A;injection A as<-.
assert(Fn:FLOOKUP Yi(strlit "htab_new_node")=Some([(strlit "t",One)],(Yh guestFn_htab_new_node,One)))by(vm_compute;reflexivity).
unfold lookup_code in L;rewrite(proj1 M),Fn in L;destruct(_&&_)%bool in L;[injection L as<- <- <-|discriminate L].
lazymatch type of Node with evaluate(_,?st)=_=>set(entry:=st)in*end.
lazymatch type of Tail with evaluate(_,?st)=_=>set(pre:=st)in*end.

assert(H:YDT entry tab next(n2w cap))by(intros off w Case;apply Head;destruct Case as[Eq|[Eq|Eq]];auto).
assert(Ixw:w2n next<=w2n(n2w cap:word 64))by(rewrite w2n_n2w,N.mod_small by lia;exact Ix).
destruct(YaZ9 entry z tab next(n2w cap)id eq_refl H Ixw Node)as(-> &Changed&Outside).
assert(Cp:code pre=Yi)by(change(code z=Yi);rewrite(evaluate_code_invariant _ _ _ _ Node);exact(proj1 M)).
assert(Tp:Ya pre(strlit "t")tab)by(apply Yat;[discriminate|exact T]).
assert(Vp:FLOOKUP(locals pre)(strlit "value")=Some(Val value))by(unfold pre;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact V).
assert(Dz:memaddrs pre=memaddrs s)by exact(proj1(evaluate_invariants _ _ _ _ Node)).
assert(Post:forall off w,off+8<=88 ->off<>64 ->Yan s tab off w ->Yan pre tab off w).
{ intros off w B Diff[Dom Old];split;[rewrite Dz;exact Dom|].
change(memory z(tab+n2w off)%w=panSem.Word w);rewrite Outside;[exact Old|].
intro Eq;apply Ydn in Eq;[lia|change(off<18446744073709551616);lia|reflexivity]. }
assert(LayoutP:YdE pre tab keys nodes order pos size stride cap).
{ unfold YdE;repeat first[assumption|solve[eapply Post;[lia|discriminate|assumption]]|split|lia]. }
intros cell KeyOut NodeOut OrderOut CountOut NextOut.
pose proof(YXG pre tab keys nodes order pos size stride cap next LayoutP Ix)as Lp.
transitivity(memory pre cell);[exact(YbjK pre fin tab next size stride keys nodes order pos cap value ret Cp Tp(YaS _ _ _)Vp Lp Tail cell KeyOut NodeOut OrderOut CountOut)|].
change(memory z cell=memory entry cell);apply Outside.
exact NextOut.
Qed.
End QaDm.

Module QaDn.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QdU QaD QT QN QU Qak Qdt Qap Qac QaZ Qaw QfG QgM QaP Qoe Qeg QY QaG QcK.
Import asm.
Import QPF Qt6 QaK QjK QP3 Qhm Qej Qbf QRI QHD QQ QbW Qa4 Qat QaE QfU QsB QJ QQB.
Import alignment.
Import Q5j QcZ QU Qaw Qat QaE QwI Qnv QeX QQ QbS Qmk QgM QY Qad QgT QZ Qae QaG QaK QaZ Qay Qak QaD QN QT Qgv Qn8 Qa6 Qbf Qa0 Qap QdI QiZ Qbc Qlw QyD QaBI Qjc Q4S QAH Qej QaBb QaBc QjK QaBd QaAy.
Open Scope N_scope.
Local Opaque Yi evaluate.
Import Q4S QaBc Q5j QcZ Qgv Qec QaBg QaBh.
Lemma YbjN {F} (s t:state 64 F)tab heap old cap stride lanes q ret:
stride=8*lanes ->
YJX s tab heap cap stride ->Yj s tab 32=Word old ->
aligned 3 old ->aligned 3 heap ->w2n old+(cap+1)*stride<=w2n heap ->
(2*cap+1)*stride<dimword 64 ->(cap+1)*stride+32<dimword 64 ->
evaluate(YaaN(strlit "keys")32(Var Local(strlit "stride"))q,s)=(Some(panSem.Return ret),t) ->
exists(w fin:state 64 F)next,YJX w tab next cap stride/\w2n heap+(2*cap+1)*stride<=w2n next/\Yj w tab 32=Word heap/\evaluate(q,w)=(Some(panSem.Return ret),fin) /\memory fin=memory t/\
forall i,w2n i<(cap+1)*lanes ->memory w(Yfl heap i)=memory s(Yfl old i).
Proof.
intros Str(Code&T&Loc&N&Hp&Below&Limit)Old As Ad Apart Large Small E.
destruct(YbYM(strlit "keys")_ _ s t heap _ ret Code Hp Limit(Yabn s _(Var Local(strlit "stride"))_ stride N(proj2 Loc))E)
as(u&fin&next&Lu&Mu&Cu&Hu&Space&Lim&Run&Result&_).
assert(Tu:Ya u(strlit "t")tab)by(unfold Ya;rewrite Lu,FLOOKUP_UPDATE;exact T).
assert(Locu:Yw7 u cap stride)by(destruct Loc as(I&K);unfold Yw7,Ya in*;rewrite Lu,!FLOOKUP_UPDATE;auto).
assert(Dest:Ya u(strlit "keys")heap)by(unfold Ya;rewrite Lu,FLOOKUP_UPDATE;reflexivity).
destruct(Ydq _ _ _ _ _(Ymh(copy_call _ _ _)eq_refl)Run)as(v&Copy&Tail).
rewrite w2n_n2w,(N.mod_small _ _ Large)in Space.
assert(Room:w2n heap+(cap+1)*stride<dimword 64)by(pose proof(w2n_lt next);nia).
assert(Source:eval u(Yez 32)=Some(ValWord old))by(eapply YbZj;[exact Tu|unfold Yj;rewrite Mu;exact Old|exact Copy]).
pose proof(YaaU u(Var Local(strlit "stride"))cap stride(proj1 Locu) (proj2 Locu))as Bytes.
assert(BytesEq:(cap+1)*stride=8*((cap+1)*lanes))by nia.
rewrite BytesEq in Bytes,Room,Small,Apart.
pose proof(Yba3 u v(Var Local(strlit "keys"))_ _ old heap((cap+1)*lanes)Cu Dest Source Bytes ltac:(lia)As Ad Apart Room Copy)as Moved.
pose proof(proj1(YxT _ _ _ _ Copy))as Lv.
assert(Tv:Ya v(strlit "t")tab)by(unfold Ya;rewrite Lv;exact Tu).
assert(Dv:Ya v(strlit "keys")heap)by(unfold Ya;rewrite Lv;exact Dest).
destruct(YcO _ _ _ _ _ _ Tail)as(w&Put&End).
destruct(YbH _ _ _(Var Local(strlit "keys"))_ _(Ybd v _ _(n2w 32)Tv)Dv Put)as(_&Slot&Other).
assert(Global:globals v=globals u)by exact(globals_check_sound _ YAF(copy_call _ _ _)eq_refl u v _ Cu Copy).
destruct(Ybj _ _ _ _ Put)as(Lw&Gw).
assert(Ew:YJX w tab next cap stride).
{ unfold YJX;split;[rewrite(evaluate_code_invariant _ _ _ _ Put),(evaluate_code_invariant _ _ _ _ Copy);exact Cu|].
split;[unfold Ya;rewrite Lw;exact Tv|split;[unfold Yw7,Ya in*;rewrite Lw,Lv;exact Locu|]].
split;[unfold Ya;rewrite Lw,Lv,Lu,FLOOKUP_UPDATE;exact N|split;[unfold Yo;rewrite Gw,Global;exact Hu|split;nia]]. }
exists w,fin,next;split;[exact Ew|split;[exact Space|]];split;[exact Slot|split;[exact End|split;[exact Result|]]].
intros i Ix;rewrite Other.
- specialize(Moved i ltac:(lia));rewrite Mu in Moved;exact Moved.
- intro Eq;apply(f_equal w2n)in Eq;rewrite Yba1,!Yq in Eq by lia;lia.
Qed.
End QaDn.

Module QaDo.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QdU QaD QT QN QU Qak Qdt Qap Qac QaZ Qaw QfG QgM QaP Qoe Qeg QY QaG QcK.
Import asm.
Import QPF Qt6 QaK QjK QP3 Qhm Qej Qbf QRI QHD QQ QbW Qa4 Qat QaE QfU QsB QJ QQB.
Import alignment.
Import Q5j QcZ QU Qaw Qat QaE QwI Qnv QeX QQ QbS Qmk QgM QY Qad QgT QZ Qae QaG QaK QaZ Qay Qak QaD QN QT Qgv Qn8 Qa6 Qbf Qa0 Qap QdI QiZ Qbc Qlw QyD QaBI Qjc Q4S QAH Qej QaBb QaBc QjK QaBd QaAy.
Open Scope N_scope.
Local Opaque Yi evaluate.
Import Q4S QaBc Q5j QcZ Qgv QaBh Qec QaDn.
Theorem YbjO {F} (s t:state 64 F)tab heap old cap stride lanes ret:
stride=8*lanes ->aligned 3 heap ->
YJX s tab heap cap stride ->Yj s tab 32=Word old ->aligned 3 old ->
w2n tab+88<=w2n old ->w2n old+(cap+1)*stride<=w2n heap ->
Yjs cap stride ->YjC cap stride ->
evaluate(YPl,s)=(Some(panSem.Return ret),t) ->
forall idx,w2n idx<(cap+1)*lanes ->memory t(Yfl heap idx)=memory s(Yfl old idx).
Proof.
intros Str Ah Entry Old Align Low End Fit Large Run;unfold YPl in Run.
pose proof Entry as(_&_&_&_&_&Before&Limit).
destruct(YbjN s t tab heap old cap stride lanes _ ret Str Entry Old Align Ah End(Large stride ltac:(auto)) (Fit stride ltac:(auto))Run)as(w&fin&nodes&Ew&KeyRoom&Ptr&R1&F1&Copied).
destruct(YbZi(strlit "nodes")40(panLang.Const(n2w 32))_ cap stride 32 w fin tab nodes ret
ltac:(discriminate)ltac:(discriminate)ltac:(discriminate)ltac:(discriminate)ltac:(lia) (fun u Loc=>eq_refl)
(Large 32 ltac:(auto)) (Fit 32 ltac:(auto))Ew R1)as(order&x&z&Ex&NodeRoom&_&AO&KeepN&R2&F2).
destruct(YbZi(strlit "order")48(panLang.Const(n2w 8))_ cap stride 8 x z tab order ret
ltac:(discriminate)ltac:(discriminate)ltac:(discriminate)ltac:(discriminate)ltac:(lia) (fun u Loc=>eq_refl)
(Large 8 ltac:(auto)) (Fit 8 ltac:(auto))Ex R2)as(stop&y&last&Ey&OrderRoom&_&_&KeepO&R3&F3).
destruct Ey as(_&Ty&_&Ny&_&_&_).
pose proof(YbZk y last tab cap ret Ty Ny R3)as Finish.
intros idx Ix.
assert(Dst:w2n(Yfl heap idx)=w2n heap+8*w2n idx)by(rewrite Yba1;apply Yq;pose proof(w2n_lt nodes);nia).
assert(Header:forall f:N,f<=80 ->w2n(tab+n2w f)%w=w2n tab+f)by(intros;apply Yq;pose proof(w2n_lt heap);lia).
rewrite<-F1,<-F2,<-F3,Finish,KeepO,KeepN;try solve[exact(Copied idx Ix)|nia|intro Eq;apply(f_equal w2n)in Eq;rewrite Header in Eq by lia;lia].
Qed.

Theorem YbjP {F} (s t:state 64 F)tab heap old cap stride lanes ret:
stride=8*lanes ->aligned 3 heap ->
code s=Yi ->Ya s(strlit "t")tab ->Yo s heap ->
w2n tab+88<=w2n heap ->w2n heap<=w2n Yz ->
memaddrs s(tab+n2w 80)%w ->Yj s tab 80=panSem.Word(n2w cap) ->
memaddrs s(tab+n2w 8)%w ->Yj s tab 8=panSem.Word(n2w stride) ->
Yj s tab 32=Word old ->aligned 3 old ->w2n tab+88<=w2n old ->w2n old+(cap+1)*stride<=w2n heap ->
Yjs cap stride ->YjC cap stride ->
evaluate(Yh guestFn_htab_grow,s)=(Some(panSem.Return ret),t) ->forall idx,w2n idx<(cap+1)*lanes ->memory t(Yfl heap idx)=memory s(Yfl old idx).
Proof.
intros Str Ah Code T Hp Low Lim D C Ds S Old Align OldLow OldEnd Fits Large E.
rewrite grow_shape in E;destruct(returned_decl _ _ _ _ _ _ _ E)as(oldcap&z&R&Body& ->).
rewrite(Ydg _ _ _ _ T D C)in R;injection R as<-.
destruct(returned_decl _ _ _ _ _ _ _ Body)as(v&u&V&Tail& ->).
cbn[YaaP eval extra.OPT_MMAP set_var set_locals locals]in V;rewrite FLOOKUP_UPDATE in V.
change(Some(ValWord((n2w cap:word 64)*n2w 2)%w)=Some v)in V;rewrite word_mul_n2w,N.mul_comm in V;injection V as<-.
lazymatch type of Tail with evaluate(_,?st)=_=>set(pre:=st)in*end.
assert(Tp:Ya pre(strlit "t")tab)by(unfold pre,Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;exact T).
destruct(returned_decl _ _ _ _ _ _ _ Tail)as(v&last&R&End& ->).
rewrite(Ydg pre tab 8 _ Tp Ds S)in R;injection R as<-.
lazymatch type of End with evaluate(_,?st)=_=>apply(YbjO st last tab heap old cap stride lanes ret Str Ah);[|exact Old|exact Align|exact OldLow|exact OldEnd|exact Fits|exact Large|exact End]end.
unfold YJX;repeat first[assumption|exact Code|exact Hp|split];unfold Ya,pre;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;auto.
Qed.
End QaDo.

Module QaDp.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QdU QaD QT QN QU Qak Qdt Qap Qac QaZ Qaw QfG QgM QaP Qoe Qeg QY QaG QcK.
Import asm.
Import QPF Qt6 QaK QjK QP3 Qhm Qej Qbf QRI QHD QQ QbW Qa4 Qat QaE QfU QsB QJ QQB.
Import alignment.
Import Q5j QcZ QU Qaw Qat QaE QwI Qnv QeX QQ QbS Qmk QgM QY Qad QgT QZ Qae QaG QaK QaZ Qay Qak QaD QN QT Qgv Qn8 Qa6 Qbf Qa0 Qap QdI QiZ Qbc Qlw QyD QaBI Qjc Q4S QAH Qej QaBb QaBc QjK QaBd QaAy.
Open Scope N_scope.
Local Opaque Yi evaluate.
Import Q4S QaBc Q5j QcZ Qgv QaBh Qec QaDn.
Import Parameters SourceSemantics.
Import QB7 QaBL Q4J QaBy QaBz QjO Qlp Qlj QaDo.
Lemma YbjQ {F} (s t:state 64 F)old fresh words:
mapped s ->mapped t ->be t=be s ->aligned 3 old ->aligned 3 fresh ->
sourceBase<=w2n old ->w2n old+8*words<=scratchStart ->
sourceBase<=w2n fresh ->w2n fresh+8*words<=scratchStart ->
(forall i,w2n i<words ->memory t(Yfl fresh i)=memory s(Yfl old i)) ->
forall off,off<8*words ->Yhn t(byte_offset fresh off)=Yhn s(byte_offset old off).
Proof.
intros Ms Mt End Ao Af Lo Ro Lf Rf Cells off B.
set(i:=off/8);set(j:=off mod 8).
assert(I:i<words)by(unfold i;lia).
assert(J:j<8)by(unfold j;apply N.mod_lt;discriminate).
assert(Off:off=8*i+j)by(apply N.div_mod;discriminate).
assert(Small:scratchStart<dimword 64)by reflexivity.
assert(Lane:forall(p:word 64),aligned 3 p ->sourceBase<=w2n p ->w2n p+8*words<=scratchStart ->
aligned 3(byte_offset p(8*i)) /\ ordinaryDomain(byte_offset p(8*i))).
{ intros p A LoP Room.
assert(Al:aligned 3(byte_offset p(8*i)))by(apply Ybah;[exact A|lia|lia]).
split;[exact Al|apply Y7f;try rewrite Yzq by lia;lia||assumption]. }
destruct(Lane old Ao Lo Ro)as(A1&D1);destruct(Lane fresh Af Lf Rf)as(A2&D2).
assert(Iw:w2n(n2w i:word 64)=i)by(rewrite w2n_n2w,N.mod_small by lia;reflexivity).
specialize(Cells(n2w i)ltac:(rewrite Iw;exact I));rewrite !Yba1,Iw in Cells.
change(memory t(byte_offset fresh(8*i))=memory s(byte_offset old(8*i)))in Cells.
destruct(memory s(byte_offset old(8*i)))as[w]eqn:Src.
rewrite Off,<-!offset_add.
unfold byte_offset at 1 3.
rewrite(YbYU t _ w j A2 ltac:(rewrite(proj2 Mt);exact D2)Cells J),
(YbYU s _ w j A1 ltac:(rewrite(proj2 Ms);exact D1)Src J),End;reflexivity.
Qed.
Theorem YbjR {F} (s t:state 64 F)tab heap old cap stride lanes size ret:
stride=8*lanes ->size<=stride ->mapped s ->Ya s(strlit "t")tab ->Yo s heap ->
sourceBase<=w2n old ->w2n tab+88<=w2n old ->w2n old+(cap+1)*stride<=w2n heap ->w2n heap<=w2n Yz ->
aligned 3 old ->aligned 3 heap ->memaddrs s(tab+n2w 80)%w ->Yj s tab 80=Word(n2w cap) ->
memaddrs s(tab+n2w 8)%w ->Yj s tab 8=Word(n2w stride) ->Yj s tab 32=Word old ->
Yjs cap stride ->YjC cap stride ->
evaluate(Yh guestFn_htab_grow,s)=(Some(panSem.Return ret),t) ->
forall i q,w2n i<=cap ->w2n q<size*8 ->
YcT t(slot_address heap i stride)q=YcT s(slot_address old i stride)q.
Proof.
intros Str Width Map T Hp Base Header SrcEnd Limit Ao Ah D C Ds S Old Fit Large Run.
assert(Before:w2n tab+88<=w2n heap)by lia.
pose proof(YbjP s t tab heap old cap stride lanes ret Str Ah(proj1 Map)T Hp Before Limit D C Ds S Old Ao Header SrcEnd Fit Large Run)as Cells.
destruct(YacI s t tab heap cap stride ret(proj1 Map)T Hp Before Limit D C Ds S Fit Large Run)as((nodes&order& (_&NodeEnd&OrdEnd) &_&KeyEnd&_) &_).
change(w2n Yz)with scratchStart in*.
assert(Suffix:w2n heap+8*((cap+1)*lanes)<=scratchStart)by nia.
pose proof(YbjQ s t old heap((cap+1)*lanes)Map(YQ _ _ _ _ Run Map)
(proj1(proj2(proj2(evaluate_invariants _ _ _ _ Run))))Ao Ah Base ltac:(nia)ltac:(lia)Suffix Cells)as Bytes.
intros i q I Q;set(j:=w2n q/8);assert(J:j<size)by(unfold j;apply N.Div0.div_lt_upper_bound;lia).
assert(P:w2n i*stride<=cap*stride)by(apply N.mul_le_mono_r;exact I).
unfold YcT;fold j;unfold slot_address;change(Yhn t(byte_offset(byte_offset heap(w2n i*stride))j))with(Yhn t(byte_offset heap(w2n i*stride)+n2w j)%w).
change(byte_offset heap(w2n i*stride)+n2w j)%w with(byte_offset(byte_offset heap(w2n i*stride))j).
change(byte_offset old(w2n i*stride)+n2w j)%w with(byte_offset(byte_offset old(w2n i*stride))j).
rewrite !offset_add,Bytes by nia;reflexivity.
Qed.
End QaDp.

Module QaDq.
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
Import QT QU QN Qaw Qat QaE QwI Qnv QeX QQ QbS Qmk QgM QY Qak.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import Qad QgT QZ Qae QaG QaK QaZ Qay Qak QaD QN QT Qgv Qn8 Qa6 Qbf Qa0 Qap QdI QiZ Qbc Qlw QyD QaBI.
Import alignment.
Lemma YbjS {F} (s t:state 64 F)cap stride tab order ret:
YJX s tab order cap stride ->
evaluate(YaaN(strlit "order")48(Const(n2w 8))YaaO,s)=(Some(panSem.Return ret),t) ->
forall stop,Yo t stop ->aligned 3 stop.
Proof.
intros(C&T&L&N&Hp&Room&Lim)Run stop Read.
destruct(Ya8 _ _ _ _ _ _ _ _ Run)as(vs&pc&ls&sh&val&z&last&Args&Look&Call&Body& ->).
cbn[extra.OPT_MMAP]in Args;rewrite(Yabn _ _ _ _ _ N(eq_refl:eval s(Const(n2w 8))=Some(ValWord(n2w 8))))in Args;injection Args as<-.
unfold lookup_code in Look;rewrite C,Yew in Look;destruct(_&&_)%bool in Look;[injection Look as<- <- <-|discriminate Look].
lazymatch type of Call with evaluate(_,?entry)=_=>destruct(YdT entry z _ val C ltac:(reflexivity)Call)as(base&_&_&_& -> &_&G)end.
lazymatch type of Body with evaluate(?q,?st)=_=>pose proof(globals_check_sound _ YAF q eq_refl st last _(eq_trans(evaluate_code_invariant _ _ _ _ Call)C)Body)as Same end.
change(FLOOKUP(globals last)(strlit "heap_ptr")=Some(ValWord stop))in Read;rewrite Same in Read;change(FLOOKUP(globals z)(strlit "heap_ptr")=Some(ValWord stop))in Read.
rewrite G,FLOOKUP_UPDATE in Read;injection Read as<-;apply aligned_align.
Qed.
Lemma YbjT {F} (s t:state 64 F)tab heap cap stride ret:
YJX s tab heap cap stride ->Yjs cap stride ->YjC cap stride ->
evaluate(YPl,s)=(Some(panSem.Return ret),t) ->
(YacG t tab heap cap stride/\ Yj t tab 24=Yj s tab 24) /\
exists ord stop,Yj t tab 48=Word ord/\Yo t stop/\ w2n ord+(2*cap+1)*8<=w2n stop/\ w2n stop<=w2n Yz/\aligned 3 stop.
Proof.
intros Entry Fit Large E;unfold YPl in E.
pose proof Entry as(_&_&_&_&_&Low&_).
destruct(YbYN(strlit "keys")32(Var Local(strlit "stride"))_ cap stride stride s t tab heap ret ltac:(discriminate)ltac:(discriminate)ltac:(discriminate)ltac:(discriminate)ltac:(lia)
(fun u Loc=>proj2 Loc) (Large stride ltac:(auto)) (Fit stride ltac:(auto))Entry E)
as(nodes&w&fin&Ew&KeyRoom&Key&KeepK&Run&Result&G1).
destruct(YbYN(strlit "nodes")40(Const(n2w 32))_ cap stride 32 w fin tab nodes ret ltac:(discriminate)ltac:(discriminate)ltac:(discriminate)ltac:(discriminate)ltac:(lia)
(fun u Loc=>eq_refl) (Large 32 ltac:(auto)) (Fit 32 ltac:(auto))Ew Run)
as(order&x&z&Ex&NodeRoom&Node&KeepN&Run2&Result2&G2).
destruct(YbYN(strlit "order")48(Const(n2w 8))_ cap stride 8 x z tab order ret ltac:(discriminate)ltac:(discriminate)ltac:(discriminate)ltac:(discriminate)ltac:(lia)
(fun u Loc=>eq_refl) (Large 8 ltac:(auto)) (Fit 8 ltac:(auto))Ex Run2)
as(stop&y&last& (Cy&Ty&Loy&Ny&Hp&Ly&Limit) &OrderRoom&Ord&KeepO&Run3&Result3&G3).
assert(Last:forall f,f=24 \/f=32 \/f=40 \/f=48 ->Yj t tab f=Yj y tab f).
{ intros f Cases;pose proof(Yabq cap stride f ltac:(lia)ltac:(lia)y last tab stop ret Cy Ty Loy Ny Hp Ly Limit Run3)as H.
unfold Yabl,Yj in*;rewrite<-Result,<-Result2,<-Result3,H;destruct(N.eqb_spec f 80);[lia|reflexivity]. }
assert(Heap:exists ord stop,Yj t tab 48=Word ord/\Yo t stop/\ w2n ord+(2*cap+1)*8<=w2n stop/\ w2n stop<=w2n Yz/\aligned 3 stop).
{ assert(H:Yo z stop)by(unfold Yo;rewrite<-G3,(globals_check_sound _ YAF YaaO eq_refl y last _ Cy Run3);exact Hp).
exists order,stop;split;[rewrite(Last 48 ltac:(auto));exact Ord|split;[unfold Yo;rewrite<-G1,<-G2;exact H|]].
split;[exact OrderRoom|split;[exact Limit|exact(YbjS x z cap stride tab order ret Ex Run2 stop H)]]. }
split;[|exact Heap]. split;[exists nodes,order;split;[unfold YlW;lia|]|].
- split;[exact Low|split;[exact KeyRoom|]].
rewrite(Last 32 ltac:(auto)),KeepO,KeepN by lia;rewrite(Last 40 ltac:(auto)),KeepO by lia;rewrite(Last 48 ltac:(auto));auto.
- rewrite(Last 24 ltac:(auto)),KeepO,KeepN,KeepK by lia;reflexivity.
Qed.
Theorem YbjU {F} (s t:state 64 F)tab heap cap stride ret:
code s=Yi ->Ya s(strlit "t")tab ->Yo s heap ->
w2n tab+88<=w2n heap ->w2n heap<=w2n Yz ->
memaddrs s(tab+n2w 80)%w ->Yj s tab 80=panSem.Word(n2w cap) ->
memaddrs s(tab+n2w 8)%w ->Yj s tab 8=panSem.Word(n2w stride) ->
Yjs cap stride ->YjC cap stride ->
evaluate(Yh guestFn_htab_grow,s)=(Some(panSem.Return ret),t) -> (YacG t tab heap cap stride/\ Yj t tab 24=Yj s tab 24) /\
exists ord stop,Yj t tab 48=Word ord/\Yo t stop/\ w2n ord+(2*cap+1)*8<=w2n stop/\ w2n stop<=w2n Yz/\aligned 3 stop.
Proof.
intros Code T Hp Low Lim D C Ds S Fits Large E.
rewrite grow_shape in E;destruct(returned_decl _ _ _ _ _ _ _ E)as(old&z&R&Body& ->).
rewrite(Ydg _ _ _ _ T D C)in R;injection R as<-.
destruct(returned_decl _ _ _ _ _ _ _ Body)as(v&u&V&Tail& ->).
cbn[YaaP eval extra.OPT_MMAP set_var set_locals locals]in V;rewrite FLOOKUP_UPDATE in V.
change(Some(ValWord((n2w cap:word 64)*n2w 2)%w)=Some v)in V;rewrite word_mul_n2w,N.mul_comm in V;injection V as<-.
lazymatch type of Tail with evaluate(_,?st)=_=>set(pre:=st)in*end.
assert(Tp:Ya pre(strlit "t")tab)by(unfold pre,Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;exact T).
destruct(returned_decl _ _ _ _ _ _ _ Tail)as(v&last&R&End& ->).
rewrite(Ydg pre tab 8 _ Tp Ds S)in R;injection R as<-.
lazymatch type of End with evaluate(_,?st)=_=>apply(YbjT st last tab heap cap stride ret);[|exact Fits|exact Large|exact End]end.
unfold YJX;repeat first[assumption|exact Code|exact Hp|split];unfold Ya,pre;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;auto.
Qed.
End QaDq.

Module QaDr.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QdU QaD QT QN QU Qak Qdt Qap Qac QaZ Qaw QfG QgM QaP Qoe Qeg QY QaG QcK.
Import asm.
Import QPF Qt6 QaK QjK QP3 Qhm Qej Qbf QRI QHD QQ QbW Qa4 Qat QaE QfU QsB QJ QQB.
Import alignment.
Import Q5j QcZ QU Qaw Qat QaE QwI Qnv QeX QQ QbS Qmk QgM QY Qad QgT QZ Qae QaG QaK QaZ Qay Qak QaD QN QT Qgv Qn8 Qa6 Qbf Qa0 Qap QdI QiZ Qbc Qlw QyD QaBI Qjc Q4S QAH Qej QaBb QaBc QjK QaBd QaAy.
Open Scope N_scope.
Local Opaque Yi evaluate.
Import Q4S QaBc Q5j QcZ Qgv.
Import Parameters SourceSemantics.
Import QB7 QaBf QyD Qad Qjx QQ QZ QaBi QaBj Qlw Qec QaH QiG Qm4 Ql1 QxG QkV QIX QaBe.
Lemma YbjV {F} (s t:state 64 F)tab idx ret:
Ya s(strlit "t")tab ->Yan s tab 64 idx ->
evaluate(YabW,s)=(Some(panSem.Return ret),t) ->
forall a,a<>(tab+n2w 64)%w ->memory t a=memory s a.
Proof.
intros T[D64 Next]Run.
destruct(returned_decl _ _ _ _ _ _ _ Run)as(v&last&Read&Writes& ->).
change(eval s(Yez 64)=Some v)in Read;rewrite(Ydg _ _ _ _ T D64 Next)in Read;injection Read as<-.
set(pre:=set_var(strlit "n")(ValWord idx)s)in*.
assert(Tp:Ya pre(strlit "t")tab)by(apply Yat;[discriminate|exact T]).
assert(Np:Ya pre(strlit "n")idx)by apply YaS.
destruct(YcO _ _ _ _ _ _ Writes)as(z&Put&End).
destruct(YbH _ _ _ _ _ _(Ybd _ _ _(n2w 64)Tp) (Ybd _ _ _(n2w 1)Np)Put)as(_&Slot&Other).
destruct(Ybj _ _ _ _ Put)as(L&_).
rewrite evaluate_eqn in End;cbn[evaluate_body eval]in End;rewrite L,Np in End;destruct(_<=?_)in End;[injection End as<- <-|discriminate End].
exact Other.
Qed.
Theorem YbjW {F} (s t:state 64 F)tab heap old cap stride:
code s=Yi ->Ya s(strlit "t")tab ->Y03 s tab heap cap stride ->
w2n tab+88<=w2n heap ->w2n heap<=w2n Yz ->
Yj s tab 40=Word old ->aligned 3 old ->w2n tab+88<=w2n old ->w2n old+32*(cap+1)<=w2n heap ->
Yjs cap stride ->YjC cap stride ->evaluate(Yuq,s)=(None,t) ->
exists nodes,Yj t tab 40=Word nodes/\aligned 3 nodes/\w2n heap<=w2n nodes/\
forall i lane,w2n i<=cap ->lane<4 ->memory t(YbO nodes i(n2w(8*lane)))=memory s(YbO old i(n2w(8*lane))).
Proof.
intros C T(Hp&D&Cap&Ds&S)Low Lim Old Al Lo Hi Fit Large E;unfold Yuq in E.
rewrite evaluate_eqn in E;cbn[evaluate_body extra.OPT_MMAP eval]in E;rewrite T in E;cbn[option.OPTION_BIND Basics.compose]in E.
assert(Fn:FLOOKUP Yi(strlit "htab_grow")=Some([(strlit "t",One)],(Yh guestFn_htab_grow,One)))by(vm_compute;reflexivity).
unfold lookup_code in E;rewrite C,Fn in E;destruct(_&&_)%bool in E;try discriminate E.
destruct(clock s=?0)in E;try discriminate E;rewrite fix_clock_evaluate in E.
lazymatch type of E with context[evaluate(_,?st)]=>set(entry:=st)in*end.
destruct(evaluate(Yh guestFn_htab_grow,entry))as[[r|]u]eqn:R;[destruct r|];try discriminate E.
destruct(negb _)in E;try discriminate E;injection E as<-.
exact(YbZq entry u tab heap old cap stride _ C eq_refl Hp Low Lim D Cap Ds S Old Al Lo Hi Fit Large R).
Qed.
End QaDr.

Module QaDs.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QdU QaD QT QN QU Qak Qdt Qap Qac QaZ Qaw QfG QgM QaP Qoe Qeg QY QaG QcK.
Import asm.
Import QPF Qt6 QaK QjK QP3 Qhm Qej Qbf QRI QHD QQ QbW Qa4 Qat QaE QfU QsB QJ QQB.
Import alignment.
Import Q5j QcZ QU Qaw Qat QaE QwI Qnv QeX QQ QbS Qmk QgM QY Qad QgT QZ Qae QaG QaK QaZ Qay Qak QaD QN QT Qgv Qn8 Qa6 Qbf Qa0 Qap QdI QiZ Qbc Qlw QyD QaBI Qjc Q4S QAH Qej QaBb QaBc QjK QaBd QaAy.
Open Scope N_scope.
Local Opaque Yi evaluate.
Import Q4S QaBc Q5j QcZ Qgv QaBb QaBd QaO.
Definition YF1(off:N) :=off=16 \/off=32 \/off=40 \/off=48 \/off=80.
Theorem YbjX {F}(s t:state 64 F)tab heap cap stride ret:
YJX s tab heap cap stride ->Yjs cap stride ->YjC cap stride ->
evaluate(YPl,s)=(Some(panSem.Return ret),t) ->
forall cell,w2n cell+8<=w2n heap ->
(forall off,YF1 off ->cell<>(tab+n2w off)%w) ->memory t cell=memory s cell.
Proof.
intros Entry Fit Large Run cell Low Apart;unfold YPl in Run.
pose proof Entry as(_&_&_&_&_&Before&Limit).
destruct(YbZi(strlit "keys")32(Var Local(strlit "stride"))_ cap stride stride s t tab heap ret
ltac:(discriminate)ltac:(discriminate)ltac:(discriminate)ltac:(discriminate)ltac:(lia) (fun u Loc=>proj2 Loc)
(Large stride ltac:(auto)) (Fit stride ltac:(auto))Entry Run)as(nodes&w&fin&Ew&KRoom&_&_&KeepK&R1&F1).
destruct(YbZi(strlit "nodes")40(panLang.Const(n2w 32))_ cap stride 32 w fin tab nodes ret
ltac:(discriminate)ltac:(discriminate)ltac:(discriminate)ltac:(discriminate)ltac:(lia) (fun u Loc=>eq_refl)
(Large 32 ltac:(auto)) (Fit 32 ltac:(auto))Ew R1)as(order&x&z&Ex&NRoom&_&_&KeepN&R2&F2).
destruct(YbZi(strlit "order")48(panLang.Const(n2w 8))_ cap stride 8 x z tab order ret
ltac:(discriminate)ltac:(discriminate)ltac:(discriminate)ltac:(discriminate)ltac:(lia) (fun u Loc=>eq_refl)
(Large 8 ltac:(auto)) (Fit 8 ltac:(auto))Ex R2)as(stop&y&last&Ey&ORoom&_&_&KeepO&R3&F3).
destruct Ey as(_&Ty&_&Ny&_&_&_).
pose proof(YbZk y last tab cap ret Ty Ny R3)as End.
rewrite<-F1,<-F2,<-F3,End,KeepO,KeepN,KeepK;auto;try(apply Apart;unfold YF1;tauto);lia.
Qed.
Theorem YbjY {F}(s t:state 64 F)tab heap cap stride ret:
code s=Yi ->Ya s(strlit "t")tab ->Yo s heap ->
w2n tab+88<=w2n heap ->w2n heap<=w2n Yz ->
memaddrs s(tab+n2w 80)%w ->Yj s tab 80=panSem.Word(n2w cap) ->
memaddrs s(tab+n2w 8)%w ->Yj s tab 8=panSem.Word(n2w stride) ->
Yjs cap stride ->YjC cap stride ->
evaluate(Yh guestFn_htab_grow,s)=(Some(panSem.Return ret),t) ->
forall cell,w2n cell+8<=w2n heap ->
(forall off,YF1 off ->cell<>(tab+n2w off)%w) ->memory t cell=memory s cell.
Proof.
intros Code T Hp Low Lim D C Ds S Fits Large E.
rewrite grow_shape in E;destruct(returned_decl _ _ _ _ _ _ _ E)as(oldcap&z&R&Body& ->).
rewrite(Ydg _ _ _ _ T D C)in R;injection R as<-.
destruct(returned_decl _ _ _ _ _ _ _ Body)as(v&u&V&Tail& ->).
cbn[YaaP eval extra.OPT_MMAP set_var set_locals locals]in V;rewrite FLOOKUP_UPDATE in V.
change(Some(ValWord((n2w cap:word 64)*n2w 2)%w)=Some v)in V;rewrite word_mul_n2w,N.mul_comm in V;injection V as<-.
lazymatch type of Tail with evaluate(_,?st)=_=>set(pre:=st)in*end.
assert(Tp:Ya pre(strlit "t")tab)by(unfold pre,Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;exact T).
destruct(returned_decl _ _ _ _ _ _ _ Tail)as(v&last&R&End& ->).
rewrite(Ydg pre tab 8 _ Tp Ds S)in R;injection R as<-.
lazymatch type of End with evaluate(_,?st)=_=>apply(YbjX st last tab heap cap stride ret);[|exact Fits|exact Large|exact End]end.
unfold YJX;repeat first[assumption|exact Code|exact Hp|split];unfold Ya,pre;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;auto.
Qed.
End QaDs.

Module QaDt.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QdU QaD QT QN QU Qak Qdt Qap Qac QaZ Qaw QfG QgM QaP Qoe Qeg QY QaG QcK.
Import asm.
Import QPF Qt6 QaK QjK QP3 Qhm Qej Qbf QRI QHD QQ QbW Qa4 Qat QaE QfU QsB QJ QQB.
Import alignment.
Import Q5j QcZ QU Qaw Qat QaE QwI Qnv QeX QQ QbS Qmk QgM QY Qad QgT QZ Qae QaG QaK QaZ Qay Qak QaD QN QT Qgv Qn8 Qa6 Qbf Qa0 Qap QdI QiZ Qbc Qlw QyD QaBI Qjc Q4S QAH Qej QaBb QaBc QjK QaBd QaAy.
Open Scope N_scope.
Local Opaque Yi evaluate.
Import Q4S QaBc Q5j QcZ Qgv QaBh Qec QaDn.
Import Parameters SourceSemantics.
Import QB7 QaBL Q4J QaBy QaBz QjO Qlp QaDo QaH QaDp QaBe QJn QmX Qdj Qjx QaDq QfK QBa QdM.

Import QaBC Qm4 Qlj QaG Ql6 QiG QaDs QaDr Qlw QsS Qa6.
Lemma YbjZ {F}(s t:state 64 F)tab heap cap stride idx:
code s=Yi ->Ya s(strlit "t")tab ->Yo s heap ->
w2n tab+88<=w2n heap ->w2n heap<=w2n Yz ->
Yan s tab 80(n2w cap) ->Yan s tab 8(n2w stride) ->Yan s tab 64 idx ->
Yjs cap stride ->YjC cap stride ->evaluate(Yuq,s)=(None,t) ->
Yan t tab 64 idx/\(forall cell,w2n cell+8<=w2n heap ->
(forall off,YF1 off ->cell<>(tab+n2w off)%w) ->memory t cell=memory s cell).
Proof.
intros Code T Hp Low Lim(Dc&Cap) (Ds&Str) (Dn&Idx)Fit Large E.
destruct(YbC _ _ _ _ _ E Logic.I)as(vs&pc&ls&rt&ret&mid&Args&Look&Body&_& ->).
cbn[extra.OPT_MMAP eval]in Args;rewrite T in Args;injection Args as<-.
assert(Fn:FLOOKUP Yi(strlit "htab_grow")=Some([(strlit "t",One)],(Yh guestFn_htab_grow,One)))by(vm_compute;reflexivity).
unfold lookup_code in Look.
rewrite Code in Look.
rewrite Fn in Look.
destruct(_&&_)%bool in Look;[|discriminate Look].
injection Look as BP LS RT;subst pc ls rt.
lazymatch type of Body with evaluate(_,?st)=_=>set(en:=st)in Body end.
split.
- split;[change(memaddrs mid(tab+n2w 64)%w);rewrite(proj1(evaluate_invariants _ _ _ _ Body));exact Dn|].
pose proof(Yabr en mid tab heap cap stride 64 ret ltac:(auto)Code eq_refl Hp Low Lim Dc Cap Ds Str Fit Large Body)as Keep.
change(Yj mid tab 64=panSem.Word idx);change(Yj mid tab 64=Yj en tab 64)in Keep;exact(eq_trans Keep Idx).
- exact(YbjY en mid tab heap cap stride ret Code eq_refl Hp Low Lim Dc Cap Ds Str Fit Large Body).
Qed.
Theorem Ybja {F}(s t:state 64 F)tab heap cap stride next ret:
code s=Yi ->Ya s(strlit "t")tab ->Ydf s tab(n2w 0)next cap stride ->
Yo s heap ->w2n tab+88<=w2n heap ->w2n heap<=w2n Yz ->cap<dimword 64 ->
Yjs cap stride ->YjC cap stride ->
evaluate(Yh guestFn_htab_new_node,s)=(Some(panSem.Return ret),t) ->
forall cell,w2n cell+8<=w2n heap ->
(forall off,(YF1 off \/off=64) ->cell<>(tab+n2w off)%w) ->memory t cell=memory s cell.
Proof.
intros Code T Head Hp Low Lim Small Fit Large Run cell Below Apart.
assert(Dist:cell<>(tab+n2w 64)%w)by(apply Apart;right;reflexivity).
destruct(Head _ _(or_introl eq_refl))as(Df&F0).
destruct(Head _ _(or_intror(or_introl eq_refl)))as(Dn&Nv).
rewrite YabY in Run;destruct(returned_decl _ _ _ _ _ _ _ Run)as(f&last&Read&Body& ->).
rewrite(Ydg _ _ _ _ T Df F0)in Read;injection Read as<-.
set(one:=set_var(strlit "f") (ValWord(n2w 0))s)in*.
assert(T1:Ya one(strlit "t")tab)by(apply Yat;[discriminate|exact T]).
assert(G:eval one YHK=Some(ValWord(n2w 0)))by(unfold one;cbn[YHK eval set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity).
apply(YaZ5 _ _ _ _ _ _ G)in Body.
destruct(returned_decl _ _ _ _ _ _ _ Body)as(n&finish&Read&Tail& ->).
change(eval one(Yez 64)=Some n)in Read;rewrite(Ydg _ _ _ _ T1 Dn Nv)in Read;injection Read as<-.
set(two:=set_var(strlit "next") (ValWord next)one)in*.
assert(T2:Ya two(strlit "t")tab)by(apply Yat;[discriminate|exact T1]).
destruct(Ydq _ _ _ _ _(fun a b r R=>QcK.Yio(If YzS Yuq panLang.Skip)eq_refl a b _ R)Tail)as(u&Guard&End).

destruct(Head 80 _(or_intror(or_intror(or_introl eq_refl))))as(Dc&C).
destruct(Head 8 _(or_intror(or_intror(or_intror eq_refl))))as(Ds&S).
assert(Test:eval two YzS=Some(ValWord(if cap<?w2n next then n2w 1 else n2w 0))).
{ unfold YzS;cbn[eval];rewrite(Ydg two tab 80 _ T2 Dc C).
assert(I:Ya two(strlit "next")next)by apply YaS;rewrite I;cbn[ValWord word_cmp];rewrite word_lo_w2n,w2n_n2w,N.mod_small by exact Small.
destruct(cap<?w2n next);reflexivity. }
rewrite evaluate_eqn in Guard;cbn[evaluate_body]in Guard;rewrite Test in Guard.
destruct(N.ltb_spec cap(w2n next))as[Grow|No].
- change(evaluate(Yuq,two)=(None,u))in Guard.
destruct(YbjZ two u tab heap cap stride next Code T2 Hp Low Lim(conj Dc C) (conj Ds S) (conj Dn Nv)Fit Large Guard)as(Slot&Frame).
assert(Tu:Ya u(strlit "t")tab)by(unfold Ya;rewrite(proj1(YxT _ _ _ _ Guard));exact T2).
exact(eq_trans(YbjV u finish tab next ret Tu Slot End cell Dist)(Frame cell Below(fun off H=>Apart off(or_introl H)))).
- change(evaluate(panLang.Skip,two)=(None,u))in Guard;rewrite evaluate_eqn in Guard;injection Guard as<-.
exact(YbjV two finish tab next ret T2(conj Dn Nv)End cell Dist).
Qed.



Theorem Ybjb {F}(s t:state 64 F)tab heap cap stride next ret:
code s=Yi ->Ya s(strlit "t")tab ->Ydf s tab(n2w 0)next cap stride ->
Yo s heap ->w2n tab+88<=w2n heap ->w2n heap<=w2n Yz ->cap<dimword 64 ->
Yjs cap stride ->YjC cap stride ->
evaluate(Yh guestFn_htab_new_node,s)=(Some(panSem.Return ret),t) ->
forall cell,w2n cell+8<=w2n tab ->memory t cell=memory s cell.
Proof.
intros Code T Head Hp Low Lim Small Fit Large Run cell Below.
apply(Ybja s t tab heap cap stride next ret Code T Head Hp Low Lim Small Fit Large Run);[lia|].
intros off O Eq;unfold YF1 in O;apply(f_equal w2n)in Eq;rewrite Yq in Eq by(pose proof(w2n_lt heap);lia);lia.
Qed.
End QaDt.

Module QaDu.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QaDt QaO QgV QaDs QT QN QdM Qad Qae QZ QeX Qlw QU.
Open Scope N_scope.
Local Opaque evaluate Yi.
Theorem Ybjc {F} (s t:state 64 F)
tab heap cap stride next ret out scratch frame:
code s=Yi ->Ya s(strlit "t")tab ->Ydf s tab(n2w 0)next cap stride ->
Yo s heap ->w2n tab+88<=w2n heap ->w2n heap<=w2n Yz ->cap<dimword 64 ->
Yjs cap stride ->YjC cap stride ->
w2n out+96<=w2n heap ->
(w2n tab+88<=w2n out+80 \/w2n out+96<=w2n tab) ->
evaluate(Yh guestFn_htab_new_node,s)=(Some(panSem.Return ret),t) ->
forall a,cells(YYe out scratch frame)a ->memory t a=memory s a.
Proof.
intros Code Table Header Heap Fits Limit Cap Small Large Room Apart Run a Owned.
apply(Ybja s t tab heap cap stride next ret Code Table Header Heap Fits
Limit Cap Small Large Run a(Ybit _ _ _ _ Room a Owned)).
intros off Offset Clash. unfold YF1 in Offset.
cbn[YYe YbBn YiB cells]in Owned.
apply(f_equal w2n)in Clash. destruct Owned as[->| ->];
rewrite !Yq in Clash by(pose proof(w2n_lt heap);lia);lia.
Qed.
End QaDu.

Module QaDv.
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
Import QT QU QN Qaw Qat QaE QwI Qnv QeX QQ QbS Qmk QgM QY Qak.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import Qad QgT QZ Qae QaG QaK QaZ Qay Qak QaD QN QT Qgv Qn8 Qa6 Qbf Qa0 Qap QdI QiZ Qbc Ql6 Qgs Qnv QdM Qlw QiG Qm4 QuW Qej Qec QaH Qw4 QoT QyD Qdj QKT QNA Qa1 Qeg Q9E Qxy QaBJ QaDt Q23 Qlt QaCj QBa QaDl QaDu QgV QaO.
Theorem Ybjd {F} (s t:state 64 F)tab heap next size stride keys nodes order pos cap value ret out scratch frame:
mapped s ->Ya s(strlit "t")tab ->FLOOKUP(locals s)(strlit "value")=Some(Val value) ->
Ydf s tab(n2w 0)next cap stride ->Yo s heap ->w2n tab+88<=w2n heap ->w2n heap<=w2n Yz ->
2<=cap ->cap<w2n next<=cap+1 ->YdE s tab keys nodes order pos size stride cap ->
evaluate(Yh guestFn_htab_new_leaf,s)=(Some(panSem.Return ret),t) ->
w2n out+96<=w2n heap -> (w2n tab+88<=w2n out+80 \/w2n out+96<=w2n tab) ->
forall cell,cells(YYe out scratch frame)cell ->memory t cell=memory s cell.
Proof.
intros M T V Head Hp Low Lim Min Grow Layout0 Run.
pose proof Layout0 as(Ranges&KeyLow&Room&P&Width&Len&Str&K&N&Count&O).
pose proof Ranges as(_&RoomN&RoomO);change(w2n Yz)with 2952790016 in RoomO.
assert(Small:cap+2<dimword 64/\ size+32<dimword 64)by(change(dimword 64)with 18446744073709551616;nia).
rewrite Y26 in Run.
destruct(Ya8 _ _ _ _ _ _ _ _ Run)as(vs&pc&ls&sh&id&z&fin&A&L&Node&Tail& ->).
cbn[extra.OPT_MMAP eval]in A;rewrite T in A;injection A as<-.
assert(Fn:FLOOKUP Yi(strlit "htab_new_node")=Some([(strlit "t",One)],(Yh guestFn_htab_new_node,One)))by(vm_compute;reflexivity).
unfold lookup_code in L;rewrite(proj1 M),Fn in L;destruct(_&&_)%bool in L;[injection L as<- <- <-|discriminate L].
lazymatch type of Node with evaluate(_,?st)=_=>set(entry:=st)in*end.
lazymatch type of Tail with evaluate(_,?st)=_=>set(pre:=st)in*end.


assert(Fit:Yjs cap stride/\ YjC cap stride).
{ unfold Yjs,YjC;split;intros d[->|[->| ->]];change(dimword 64)with 18446744073709551616;nia. }
destruct Fit as[Fit Large].
assert(Slots:YacJ entry tab size pos)by(split;[exact Len|split;[exact Count|intros f[->|[->| ->]];first[exact(proj1 K)|exact(proj1 N)|exact(proj1 O)]]]).
destruct(YbYS entry z tab heap next size stride pos cap id(proj1 M)eq_refl Head Hp Low Lim ltac:(lia)
Fit Large Slots ltac:(lia)ltac:(lia)Width ltac:(lia)Node)as(ns&ord&stop&Lz&Hz&Bz&Limit).
destruct(Yac2 entry z tab heap next cap stride id(proj1 M)eq_refl Head Hp Low Lim ltac:(lia)Fit Large Node)as(-> &Header).
unfold Yac0 in Header;destruct(N.ltb_spec cap(w2n next));[|lia].
assert(Cp:code pre=Yi)by(change(code z=Yi);rewrite(evaluate_code_invariant _ _ _ _ Node);exact(proj1 M)).
assert(Tp:Ya pre(strlit "t")tab)by(apply Yat;[discriminate|exact T]).
assert(Vp:FLOOKUP(locals pre)(strlit "value")=Some(Val value))by(unfold pre;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact V).

intros Fits Apart cell Owned.
pose proof(Ybit out scratch frame heap Fits cell Owned)as Below.
pose proof(YXG pre tab heap ns ord pos size stride(2*cap)next Lz ltac:(lia))as Lp.
transitivity(memory pre cell).
- apply(YbjL pre fin tab next size stride heap ns ord pos(2*cap)value ret Cp Tp(YaS _ _ _)Vp Lp Tail cell Below).
intros Eq;apply(f_equal w2n)in Eq;cbn[YYe YbBn YiB cells]in Owned.
destruct Owned as[->| ->];rewrite !Yq in Eq by(pose proof(w2n_lt heap);lia);lia.
- exact(Ybjc entry z tab heap cap stride next _ out scratch frame(proj1 M)eq_refl Head Hp Low Lim ltac:(lia)Fit Large Fits Apart Node cell Owned).
Qed.
End QaDv.

Module QBI.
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
Import QT QU QN Qaw Qat QaE QwI Qnv QeX QQ QbS Qmk QgM QY Qak.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import Qad QgT QZ Qae QaG QaK QaZ Qay Qak QaD QN QT Qgv Qn8 Qa6 Qbf Qa0 Qap QdI QiZ Qbc Ql6 Qgs Qnv QdM Qlw QiG Qm4 QuW Qej Qec QaH Qw4 QoT QyD Qdj QKT QNA Qa1 Qeg Q9E Qxy Q23 Qlt QaDl QyE QaDm QaDv QaO QgV QkV.
Definition YvA(cell base:word 64) (size:N) :=
w2n cell+8<=w2n base \/w2n base+size<=w2n cell.

Lemma Ybje tab nodes order cap idx a:
YlW tab nodes order cap ->w2n idx<=cap ->YvA a nodes((cap+1)*32) ->
~YUF nodes idx a.
Proof.
intros(_&NR&ORoom)Ix N;unfold YvA in N.
intros(off&Field&Eq). apply(f_equal w2n)in Eq.
destruct Field as[<-|[<-|[<-|[<-|[]]]]];
rewrite(Yq7 nodes idx _ cap)in Eq by
(first[exact Ix|reflexivity|change(w2n nodes+(cap+1)*32<=18446744073709551616);change(w2n Yz)with 2952790016 in ORoom;lia]);
rewrite w2n_n2w in Eq;change(dimword 64)with 18446744073709551616 in Eq;rewrite N.mod_small in Eq by lia;destruct N;lia.
Qed.

Theorem Ybjf {F} (s t:state 64 F)
tab heap next size stride keys nodes order pos cap value ret out scratch frame:
mapped s ->Ya s(strlit "t")tab ->FLOOKUP(locals s)(strlit "value")=Some(Val value) ->
Ydf s tab(n2w 0)next cap stride ->Yo s heap ->w2n tab+88<=w2n heap ->
w2n heap<=w2n Yz ->2<=cap ->w2n next<=cap+1 ->(w2n next<=cap ->w2n pos<cap) ->
YdE s tab keys nodes order pos size stride cap ->
w2n out+96<=w2n heap -> (w2n tab+88<=w2n out+80 \/w2n out+96<=w2n tab) ->
(forall a,cells(YYe out scratch frame)a ->
YvA a keys((cap+1)*stride) /\YvA a nodes((cap+1)*32) /\
YvA a order((cap+1)*8)) ->
evaluate(Yh guestFn_htab_new_leaf,s)=(Some(panSem.Return ret),t) ->
forall a,cells(YYe out scratch frame)a ->memory t a=memory s a.
Proof.
intros M T V Head Hp Low Lim Min Max Pos Layout Fits Apart Arrays Run a Owned.
destruct(N.le_gt_cases(w2n next)cap)as[InCap|Grow].
2:{ exact(Ybjd s t tab heap next size stride keys nodes order pos cap
value ret out scratch frame M T V Head Hp Low Lim Min(conj Grow Max)Layout Run Fits Apart a Owned). }
destruct(Arrays a Owned)as[K[N O]];unfold YvA in*.
pose proof Layout as((TH&NR&ORoom) &KL&KR&P&W&_).
assert(Header:forall off,off<88 ->a<>(tab+n2w off)%w).
{ intros off Bound Eq;apply(f_equal w2n)in Eq.
cbn[YYe YbBn YiB cells]in Owned.
destruct Owned as[->| ->];rewrite !Yq in Eq by(pose proof(w2n_lt heap);lia);lia. }
apply(YbjM s t tab next size stride keys nodes order pos cap value ret
M T V Head InCap(Pos InCap)Layout Run a).
- destruct K as[K|K];[left;lia|right].
pose proof(N.mul_le_mono_r _ _ stride InCap)as Step. rewrite N.mul_add_distr_r,N.mul_1_l in K;lia.
- apply(Ybje tab nodes order cap next a);[exact(proj1 Layout)|exact InCap|exact N].
- intro Eq. apply(f_equal w2n)in Eq. rewrite(YMy _ _ cap ORoom P)in Eq;destruct O;lia.
- apply Header;lia.
- apply Header;lia.
Qed.
End QBI.

Module QaDw.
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
Import QT QU QN Qaw Qat QaE QwI Qnv QeX QQ QbS Qmk QgM QY Qak.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import Qad QgT QZ Qae QaG QaK QaZ Qay Qak QaD QN QT Qgv Qn8 Qa6 Qbf Qa0 Qap QdI QiZ Qbc Ql6 Qgs Qnv QdM Qlw QiG Qm4 QuW Qej Qec QaH Qw4 QoT QyD Qeg.

Import QxG Q2V QIX Qjx QgP Qjc Q3Z QKe Q3P Q5A Q5B Q6N QLe Q1F Ql1 QZc QY7 QBa Qdj QLY QaAp Qlt QaCj QaC3 Q0E Q2F QyE QBI.
Lemma Ybjg {F}(s t:state 64 F)tab nodes order cap ni nl n p ret cell:
YlW tab nodes order cap ->cell<>(tab+n2w 56)%w ->YvA cell nodes((cap+1)*32) ->w2n ni<=cap ->w2n nl<=cap ->w2n n<=cap ->w2n p<=cap ->
Ya s(strlit "t")tab ->eval s(Yez 40)=Some(ValWord nodes) ->Ya s(strlit "ni")ni ->Ya s(strlit "nl")nl ->
Ya s(strlit "n")n ->Ya s(strlit "p")p ->evaluate(Yut,s)=(Some(panSem.Return ret),t) ->memory t cell=memory s cell.
Proof.
intros R Header A BI BL BN BP T Read I L N P Run.
destruct(YbXn _ _ _ _ _ _ _ _ _ T Read I L N P Run cell)as[Same|(w&_&In)];[exact Same|exfalso].
assert(Node:forall i off,w2n i<=cap ->List.In off[0;8;16;24] ->cell<>YbO nodes i(n2w off))by(intros i off Ix Off Eq;apply(Ybje tab nodes order cap i cell R Ix A);exists off;auto).
cbn[YPF List.In]in In;repeat destruct In as[In|In];try contradiction;injection In as D Val;symmetry in D;first[contradiction|refine(Node _ _ _ _ D);[assumption|cbn;tauto]].
Qed.
Theorem Ybjh {F} (s t:state 64 F)tab keys nodes order pos size stride cap ni nl n p d ret:
fresh_layout s tab keys nodes order pos size stride cap ni ->w2n ni<=cap ->w2n nl<=cap ->w2n n<=cap ->w2n p<=cap ->
code s=Yi ->Ya s(strlit "t")tab ->Ya s(strlit "d")d ->Ya s(strlit "nl")nl ->Ya s(strlit "n")n ->Ya s(strlit "p")p ->
evaluate(Yoq,s)=(Some(panSem.Return ret),t) ->forall cell,cell<>(tab+n2w 56)%w ->cell<>(tab+n2w 64)%w ->YvA cell nodes((cap+1)*32) ->memory t cell=memory s cell.
Proof.
intros Layout BI BL BN BP Code T Bit L N P Run.
change Yoq with(DecCall(strlit "ni")One(strlit "htab_new_internal")[Var Local(strlit "t");Var Local(strlit "d")]Yut)in Run.
destruct(Ya8 _ _ _ _ _ _ _ _ Run)as(vs&pc&ls&sh&id&z&fin&Args&Look&Call&Tail& ->).
cbn[extra.OPT_MMAP eval]in Args;rewrite T,Bit in Args;injection Args as<-.
assert(Fn:FLOOKUP Yi(strlit "htab_new_internal")=Some([(strlit "t",One);(strlit "bit",One)],(Yh guestFn_htab_new_internal,One)))by(vm_compute;reflexivity).
unfold lookup_code in Look;rewrite Code,Fn in Look;destruct(_&&_)%bool in Look;[injection Look as<- <- <-|discriminate Look].
lazymatch type of Call with evaluate(_,?st)=_=>set(entry:=st)in*end.
destruct(Ybc6 entry z tab keys nodes order pos size stride cap ni d id Layout BI Code eq_refl eq_refl Call)as(-> &New).
lazymatch type of Tail with evaluate(_,?st)=_=>set(pre:=st)in*end.
pose proof New as((Range&_&_&_&_&_&_&_&Ns&_) &_).
assert(Tp:Ya pre(strlit "t")tab)by(apply Yat;[discriminate|exact T]).
assert(Read:eval pre(Yez 40)=Some(ValWord nodes))by(exact(Ydg pre tab 40 nodes Tp(proj1 Ns)(proj2 Ns))).
intros cell Root Count Apart;transitivity(memory pre cell).
- eapply(Ybjg pre fin tab nodes order cap ni nl n p ret cell Range Root Apart BI BL BN BP Tp Read(YaS _ _ _));[apply Yat;[discriminate|exact L]|apply Yat;[discriminate|exact N]|apply Yat;[discriminate|exact P]|exact Tail].
- destruct Layout as((R&_&_&_&_&_&_&_&Ns0&_) &Head).
assert(Bound:w2n ni<=w2n(n2w cap:word 64))by(rewrite w2n_n2w,N.mod_small;[exact BI|destruct R as(_&NR&OR);change(w2n Yz)with 2952790016 in OR;change(dimword 64)with 18446744073709551616;lia]).
assert(H:YDT entry tab ni(n2w cap))by(intros off w Case;apply Head;destruct Case as[Eq|[Eq|Eq]];auto).
destruct(YbWY entry z tab nodes ni(n2w cap)d _ Code eq_refl eq_refl H Bound Ns0 Call)as(_&Writes).
change(memory z cell=memory entry cell);rewrite Writes,YTb by exact(Ybje tab nodes order cap ni cell R BI Apart);destruct(decide _);[exfalso;apply Count;congruence|reflexivity].
Qed.
End QaDw.

Module Qi9.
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
Import QT QU QN Qaw Qat QaE QwI Qnv QeX QQ QbS Qmk QgM QY Qak.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import Qad QgT QZ Qae QaG QaK QaZ Qay Qak QaD QN QT Qgv Qn8 Qa6 Qbf Qa0 Qap QdI QiZ Qbc Ql6 Qgs Qnv QdM Qlw QiG Qm4 QuW Qej Qec QaH Qw4 QoT QyD Qeg.

Import Q0E QxG Q2V QIX Q2F Qjx QgP Qjc Q3Z QKe Q3P Q5A QyE Q5B Q7o Q23 Q7O Qxy Qsp Qdj Q9N Q6N QLe Q1F Ql1 QZc QY7.
Import alignment.
Import Parameters.
Import Q5N QaCc QaCM Qlj Qlp Q2O QJn QaC2 QLY QBa QaCg QaCk QaCj Qlt QBI QaDw QgV QaO QaDv.
Definition Ybji out scratch frame keys nodes order stride cap:=
forall a,cells(YYe out scratch frame)a ->
YvA a keys((cap+1)*stride) /\YvA a nodes((cap+1)*32) /\YvA a order((cap+1)*8).
Lemma Ybjj out scratch frame tab(heap:word 64) :
w2n tab+88<=w2n heap ->w2n out+96<=w2n heap ->
(w2n tab+88<=w2n out+80 \/w2n out+96<=w2n tab) ->
forall a,cells(YYe out scratch frame)a ->forall off,off<88 ->a<>(tab+n2w off)%w.
Proof.
intros Low Fits Apart a Owned off Bound Eq;apply(f_equal w2n)in Eq;
cbn[YYe YbBn YiB cells]in Owned.
destruct Owned as[->| ->];rewrite !Yq in Eq by(pose proof(w2n_lt heap);lia);lia.
Qed.
Theorem Ybjk {F} (s t:state 64 F)tab heap keys nodes order pos size stride cap next n p d value ret out scratch frame:
fresh_layout s tab keys nodes order pos size stride cap next ->w2n next+1<=cap ->w2n pos<cap ->w2n n<=cap ->w2n p<=cap ->
Yo s heap ->w2n tab+88<=w2n heap ->w2n heap<=w2n Yz ->2<=cap ->
mapped s ->Ya s(strlit "t")tab ->Ya s(strlit "d")d ->FLOOKUP(locals s)(strlit "value")=Some(Val value) ->Ya s(strlit "n")n ->Ya s(strlit "p")p ->
evaluate(Yjy,s)=(Some(panSem.Return ret),t) ->
w2n out+96<=w2n heap ->(w2n tab+88<=w2n out+80 \/w2n out+96<=w2n tab) ->
Ybji out scratch frame keys nodes order stride cap ->
forall cell,cells(YYe out scratch frame)cell ->memory t cell=memory s cell.
Proof.
intros(Lay&Head)Room Pos BN BP Hp Low Lim Min M T Bit V N P Run.
change Yjy with(DecCall(strlit "nl")One(strlit "htab_new_leaf")[Var Local(strlit "t");Var Local(strlit "key");Var Local(strlit "value")]Yoq)in Run.
destruct(Ya8 _ _ _ _ _ _ _ _ Run)as(vs&pc&ls&sh&id&z&fin&Args&Look&Call&Tail& ->).
cbn[extra.OPT_MMAP eval]in Args;rewrite T,V in Args;destruct(FLOOKUP(locals s)(strlit "key"));[injection Args as<-|discriminate Args].
assert(Fn:FLOOKUP Yi(strlit "htab_new_leaf")=Some([(strlit "t",One);(strlit "key",One);(strlit "value",One)],(Yh guestFn_htab_new_leaf,One)))by(vm_compute;reflexivity).
unfold lookup_code in Look;rewrite(proj1 M),Fn in Look;destruct(_&&_)%bool in Look;[injection Look as<- <- <-|discriminate Look].
lazymatch type of Call with evaluate(_,?st)=_=>set(entry:=st)in*end.
destruct(Y5j entry z tab next size stride keys nodes order pos cap value id M eq_refl eq_refl Head ltac:(lia)Pos Lay Call)as(-> &_&Next&Layout).
lazymatch type of Tail with evaluate(_,?st)=_=>set(pre:=st)in*end.
pose proof Lay as((_&_&OR) &_);change(w2n Yz)with 2952790016 in OR.
assert(BI:w2n(next+n2w 1)%w<=cap)by(rewrite Yq by(change(dimword 64)with 18446744073709551616;lia);lia).
intros Fits Apart Arrays cell Owned;
pose proof(Ybjj _ _ _ _ _ Low Fits Apart cell Owned)as Header;
transitivity(memory pre cell).
- exact(Ybjh pre fin tab keys nodes order(pos+n2w 1)%w size stride cap(next+n2w 1)%w next n p d ret
(conj Layout Next)BI ltac:(lia)BN BP(eq_trans(evaluate_code_invariant _ _ _ _ Call)(proj1 M))
ltac:(apply Yat;[discriminate|exact T])ltac:(apply Yat;[discriminate|exact Bit]) (YaS _ _ _)
ltac:(apply Yat;[discriminate|exact N])ltac:(apply Yat;[discriminate|exact P])Tail cell(Header 56 ltac:(lia)) (Header 64 ltac:(lia)) (proj1(proj2(Arrays cell Owned)))).
- exact(Ybjf entry z tab heap next size stride keys nodes order pos cap value _ out scratch frame M eq_refl eq_refl Head Hp Low Lim Min ltac:(lia) (fun _=>Pos)Lay Fits Apart Arrays Call cell Owned).
Qed.
End Qi9.

Module QaDx.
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
Import QT QU QN Qaw Qat QaE QwI Qnv QeX QQ QbS Qmk QgM QY Qak.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import Qad QgT QZ Qae QaG QaK QaZ Qay Qak QaD QN QT Qgv Qn8 Qa6 Qbf Qa0 Qap QdI QiZ Qbc Ql6 Qgs Qnv QdM Qlw QiG Qm4 QuW Qej Qec QaH Qw4 QoT QyD Qdj QKT Qa1 Qeg Q9E Qxy QaBJ QaDt Q23 Qlt QaCj QBa QyE QaCO QNA QaCk Q3Z QaDu QBI QgV QaO.
Theorem Ybjl {F}(s t:state 64 F)tab heap keys nodes order pos size stride cap idx bit ret out scratch frame:
mapped s ->Ya s(strlit "t")tab ->Ya s(strlit "bit")bit ->
Ydf s tab(n2w 0)idx cap stride ->Yo s heap ->w2n tab+88<=w2n heap ->w2n heap<=w2n Yz ->
2<=cap ->cap<w2n idx<=cap+1 ->YdE s tab keys nodes order pos size stride cap ->
evaluate(Yh guestFn_htab_new_internal,s)=(Some(panSem.Return ret),t) ->
ret=ValWord idx/\ (exists ns ord,YlW tab ns ord(2*cap) /\w2n heap<=w2n ns/\Yan t tab 40 ns) /\
(w2n out+96<=w2n heap -> (w2n tab+88<=w2n out+80 \/w2n out+96<=w2n tab) ->
forall cell,cells(YYe out scratch frame)cell ->memory t cell=memory s cell).
Proof.
intros M T Bit Head Hp Low Lim Min Grow Layout0 Run.
pose proof Layout0 as(Ranges&KeyLow&Room&P&Width&Len&Str&K&N&Count&O).
pose proof Ranges as(_&RoomN&RoomO);change(w2n Yz)with 2952790016 in RoomO.
assert(Small:cap+2<dimword 64/\ size+32<dimword 64)by(change(dimword 64)with 18446744073709551616;nia).
change(evaluate(DecCall(strlit "n")One(strlit "htab_new_node")[Var Local(strlit "t")]Y22,s)=(Some(panSem.Return ret),t))in Run.
destruct(Ya8 _ _ _ _ _ _ _ _ Run)as(vs&pc&ls&sh&id&z&fin&A&L&Node&Tail& ->).
cbn[extra.OPT_MMAP eval]in A;rewrite T in A;injection A as<-.
assert(Fn:FLOOKUP Yi(strlit "htab_new_node")=Some([(strlit "t",One)],(Yh guestFn_htab_new_node,One)))by(vm_compute;reflexivity).
unfold lookup_code in L;rewrite(proj1 M),Fn in L;destruct(_&&_)%bool in L;[injection L as<- <- <-|discriminate L].
lazymatch type of Node with evaluate(_,?st)=_=>set(entry:=st)in*end.
lazymatch type of Tail with evaluate(_,?st)=_=>set(pre:=st)in*end.


assert(Fit:Yjs cap stride/\ YjC cap stride).
{ unfold Yjs,YjC;split;intros d[->|[->| ->]];change(dimword 64)with 18446744073709551616;nia. }
destruct Fit as[Fit Large].
assert(Slots:YacJ entry tab size pos)by(split;[exact Len|split;[exact Count|intros f[->|[->| ->]];first[exact(proj1 K)|exact(proj1 N)|exact(proj1 O)]]]).
destruct(YbYS entry z tab heap idx size stride pos cap id(proj1 M)eq_refl Head Hp Low Lim ltac:(lia)
Fit Large Slots ltac:(lia)ltac:(lia)Width ltac:(lia)Node)as(ns&ord&stop&Lz&Hz&Bz&Limit).
destruct(Yac2 entry z tab heap idx cap stride id(proj1 M)eq_refl Head Hp Low Lim ltac:(lia)Fit Large Node)as(-> &Header).
unfold Yac0 in Header;destruct(N.ltb_spec cap(w2n idx));[|lia].
assert(Cp:code pre=Yi)by(change(code z=Yi);rewrite(evaluate_code_invariant _ _ _ _ Node);exact(proj1 M)).
assert(Tp:Ya pre(strlit "t")tab)by(apply Yat;[discriminate|exact T]).
assert(Bp:Ya pre(strlit "bit")bit)by(apply Yat;[discriminate|exact Bit]).
pose proof Lz as(Range&_&_&_&_&_&_&_&Ns&_).
destruct(YbbS pre fin tab ns idx bit ret Tp(YaS _ _ _)Bp Ns Tail)as(Id&Domains&Writes).
split;[exact Id|split].
- exists ns,ord;split;[exact Range|]. split;[pose proof Lz as(_&_&Space&_);lia|split].
+change(memaddrs fin(tab+n2w 40)%w);rewrite(proj1(evaluate_invariants _ _ _ _ Tail));exact(proj1 Ns).
+pose proof(YbW0 pre fin tab ns ord(2*cap)idx bit ret Range ltac:(lia)
(Ydg pre tab 40 ns Tp(proj1 Ns)(proj2 Ns)) (YaS _ _ _)Bp Tail)as(_&_&Hdr).
exact(eq_trans(Hdr 40 ltac:(lia))(proj2 Ns)).
- intros Fits Apart cell Owned.
pose proof(Ybit out scratch frame heap Fits cell Owned)as Below.
transitivity(memory pre cell).
+change(memory fin cell=memory pre cell);rewrite Writes,YTb;[reflexivity|].
apply(Ybje tab ns ord(2*cap)idx cell Range ltac:(lia)).
left;pose proof Lz as(_&_&Space&_);lia.
+exact(Ybjc entry z tab heap cap stride idx _ out scratch frame(proj1 M)
eq_refl Head Hp Low Lim ltac:(lia)Fit Large Fits Apart Node cell Owned).
Qed.



Import QaAp.
End QaDx.

Module QaDy.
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
Import QT QU QN Qaw Qat QaE QwI Qnv QeX QQ QbS Qmk QgM QY Qak.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import Qad QgT QZ Qae QaG QaK QaZ Qay Qak QaD QN QT Qgv Qn8 Qa6 Qbf Qa0 Qap QdI QiZ Qbc Ql6 Qgs Qnv QdM Qlw QiG Qm4 QuW Qej Qec QaH Qw4 QoT QyD Qeg.

Import Q0E QxG Q2V QIX Q2F Qjx QgP Qjc Q3Z QKe Q3P Q5A QyE Q5B Q7o Q23 Q7O Qxy Qsp Qdj Q9N Q6N QLe Q1F Ql1 QZc QY7.
Import alignment.
Import Parameters.
Import Q5N QaCc QaCM Qlj Qlp Q2O QJn QaC2 QLY QBa QaCg QaCk QaCj Qlt QBI QaDw QgV QaO QaDv Qi9 QaBK QaDx QsS.
Theorem Ybjm {F} (s t:state 64 F)tab heap keys nodes order pos size stride cap next n p d value ret out scratch frame:
fresh_layout s tab keys nodes order pos size stride cap next ->Yo s heap ->w2n tab+88<=w2n heap ->w2n heap<=w2n Yz ->2<=cap ->cap<w2n next<=cap+1 ->w2n n<=cap ->w2n p<=cap ->
mapped s ->Ya s(strlit "t")tab ->Ya s(strlit "d")d ->FLOOKUP(locals s)(strlit "value")=Some(Val value) ->Ya s(strlit "n")n ->Ya s(strlit "p")p ->
evaluate(Yjy,s)=(Some(panSem.Return ret),t) ->
w2n out+96<=w2n heap ->(w2n tab+88<=w2n out+80 \/w2n out+96<=w2n tab) ->
forall cell,cells(YYe out scratch frame)cell ->memory t cell=memory s cell.
Proof.
intros(Lay&Head)Hp Low Lim Min Grows BN BP M T Bit V N P Run.
change Yjy with(DecCall(strlit "nl")One(strlit "htab_new_leaf")[Var Local(strlit "t");Var Local(strlit "key");Var Local(strlit "value")]Yoq)in Run.
destruct(Ya8 _ _ _ _ _ _ _ _ Run)as(vs&pc&ls&sh&id&z&fin&Args&Look&Call&Tail& ->).
cbn[extra.OPT_MMAP eval]in Args;rewrite T,V in Args;destruct(FLOOKUP(locals s)(strlit "key"));[injection Args as<-|discriminate Args].
assert(Fn:FLOOKUP Yi(strlit "htab_new_leaf")=Some([(strlit "t",One);(strlit "key",One);(strlit "value",One)],(Yh guestFn_htab_new_leaf,One)))by(vm_compute;reflexivity).
unfold lookup_code in Look;rewrite(proj1 M),Fn in Look;destruct(_&&_)%bool in Look;[injection Look as<- <- <-|discriminate Look].
lazymatch type of Call with evaluate(_,?st)=_=>set(entry:=st)in*end.
destruct(YbYT entry z tab heap next size stride keys nodes order pos cap value id M eq_refl eq_refl Head Hp Low Lim Min Grows Lay Call)as(ns&ord&stop& -> &_&_&_&Next&Layout).
lazymatch type of Tail with evaluate(_,?st)=_=>set(pre:=st)in*end.
pose proof Lay as((_&_&OR) &_);change(w2n Yz)with 2952790016 in OR.
assert(BI:w2n(next+n2w 1)%w<=2*cap)by(rewrite Yq by(change(dimword 64)with 18446744073709551616;lia);lia).
intros Fits Apart cell Owned;
pose proof(Ybjj _ _ _ _ _ Low Fits Apart cell Owned)as Header;
pose proof(Ybit _ _ _ _ Fits cell Owned)as Below;
transitivity(memory pre cell).
- assert(NodeOut:YvA cell ns((2*cap+1)*32))by(left;pose proof Layout as(_&_&Room&_);lia).
exact(Ybjh pre fin tab heap ns ord(pos+n2w 1)%w size stride(2*cap)(next+n2w 1)%w next n p d ret
(conj Layout Next)BI ltac:(lia)ltac:(lia)ltac:(lia) (eq_trans(evaluate_code_invariant _ _ _ _ Call)(proj1 M))
ltac:(apply Yat;[discriminate|exact T])ltac:(apply Yat;[discriminate|exact Bit]) (YaS _ _ _)
ltac:(apply Yat;[discriminate|exact N])ltac:(apply Yat;[discriminate|exact P])Tail cell(Header 56 ltac:(lia)) (Header 64 ltac:(lia))NodeOut).
- exact(Ybjd entry z tab heap next size stride keys nodes order pos cap value _ out scratch frame M eq_refl eq_refl Head Hp Low Lim Min Grows Lay Call Fits Apart cell Owned).
Qed.
Theorem Ybjn {F} (s t:state 64 F)tab heap keys nodes order pos size stride cap ni nl n p d ret out scratch frame:
fresh_layout s tab keys nodes order pos size stride cap ni ->Yo s heap ->w2n tab+88<=w2n heap ->w2n heap<=w2n Yz ->2<=cap ->cap<w2n ni<=cap+1 ->w2n nl<=cap ->w2n n<=cap ->w2n p<=cap ->
mapped s ->Ya s(strlit "t")tab ->Ya s(strlit "d")d ->Ya s(strlit "nl")nl ->Ya s(strlit "n")n ->Ya s(strlit "p")p ->
evaluate(Yoq,s)=(Some(panSem.Return ret),t) ->w2n out+96<=w2n heap ->(w2n tab+88<=w2n out+80 \/w2n out+96<=w2n tab) ->
forall cell,cells(YYe out scratch frame)cell ->memory t cell=memory s cell.
Proof.
intros(Layout&Head)Hp Low Lim Min BI BL BN BP M T Bit L N P Run;pose proof(proj1 M)as Code.
change Yoq with(DecCall(strlit "ni")One(strlit "htab_new_internal")[Var Local(strlit "t");Var Local(strlit "d")]Yut)in Run.
destruct(Ya8 _ _ _ _ _ _ _ _ Run)as(vs&pc&ls&sh&id&z&fin&Args&Look&Call&Tail& ->).
cbn[extra.OPT_MMAP eval]in Args;rewrite T,Bit in Args;injection Args as<-.
assert(Fn:FLOOKUP Yi(strlit "htab_new_internal")=Some([(strlit "t",One);(strlit "bit",One)],(Yh guestFn_htab_new_internal,One)))by(vm_compute;reflexivity).
unfold lookup_code in Look;rewrite Code,Fn in Look;destruct(_&&_)%bool in Look;[injection Look as<- <- <-|discriminate Look].
lazymatch type of Call with evaluate(_,?st)=_=>set(entry:=st)in*end.
destruct(Ybjl entry z tab heap keys nodes order pos size stride cap ni d id out scratch frame M eq_refl eq_refl Head Hp Low Lim Min BI Layout Call)as(-> & (ns&ord&Range&After&Ns) &Frame).
lazymatch type of Tail with evaluate(_,?st)=_=>set(pre:=st)in*end.
assert(Tp:Ya pre(strlit "t")tab)by(apply Yat;[discriminate|exact T]).
assert(Read:eval pre(Yez 40)=Some(ValWord ns))by(exact(Ydg pre tab 40 ns Tp(proj1 Ns)(proj2 Ns))).
intros Fits Apart cell Owned;
pose proof(Ybjj _ _ _ _ _ Low Fits Apart cell Owned)as Header;
pose proof(Ybit _ _ _ _ Fits cell Owned)as Below;
transitivity(memory pre cell).
- assert(NodeOut:YvA cell ns((2*cap+1)*32))by(left;lia).
eapply(Ybjg pre fin tab ns ord(2*cap)ni nl n p ret cell Range(Header 56 ltac:(lia))NodeOut ltac:(lia)ltac:(lia)ltac:(lia)ltac:(lia)Tp Read(YaS _ _ _));[apply Yat;[discriminate|exact L]|apply Yat;[discriminate|exact N]|apply Yat;[discriminate|exact P]|exact Tail].

- exact(Frame Fits Apart cell Owned).
Qed.
Theorem Ybjo {F} (s t:state 64 F)tab heap keys nodes order pos size stride cap next n p d value ret out scratch frame:
fresh_layout s tab keys nodes order pos size stride cap next ->Yo s heap ->w2n tab+88<=w2n heap ->w2n heap<=w2n Yz ->2<=cap ->w2n next=cap ->w2n pos<cap ->w2n n<=cap ->w2n p<=cap ->
mapped s ->Ya s(strlit "t")tab ->Ya s(strlit "d")d ->FLOOKUP(locals s)(strlit "value")=Some(Val value) ->Ya s(strlit "n")n ->Ya s(strlit "p")p ->
evaluate(Yjy,s)=(Some(panSem.Return ret),t) ->
w2n out+96<=w2n heap ->(w2n tab+88<=w2n out+80 \/w2n out+96<=w2n tab) ->
Ybji out scratch frame keys nodes order stride cap ->
forall cell,cells(YYe out scratch frame)cell ->memory t cell=memory s cell.
Proof.
intros(Lay&Head)Hp Low Lim Min Room Pos BN BP M T Bit V N P Run.
change Yjy with(DecCall(strlit "nl")One(strlit "htab_new_leaf")[Var Local(strlit "t");Var Local(strlit "key");Var Local(strlit "value")]Yoq)in Run.
destruct(Ya8 _ _ _ _ _ _ _ _ Run)as(vs&pc&ls&sh&id&z&fin&Args&Look&Call&Tail& ->).
cbn[extra.OPT_MMAP eval]in Args;rewrite T,V in Args;destruct(FLOOKUP(locals s)(strlit "key"));[injection Args as<-|discriminate Args].
assert(Fn:FLOOKUP Yi(strlit "htab_new_leaf")=Some([(strlit "t",One);(strlit "key",One);(strlit "value",One)],(Yh guestFn_htab_new_leaf,One)))by(vm_compute;reflexivity).
unfold lookup_code in Look;rewrite(proj1 M),Fn in Look;destruct(_&&_)%bool in Look;[injection Look as<- <- <-|discriminate Look].
lazymatch type of Call with evaluate(_,?st)=_=>set(entry:=st)in*end.
destruct(Y5j entry z tab next size stride keys nodes order pos cap value id M eq_refl eq_refl Head ltac:(lia)Pos Lay Call)as(-> &Globals&Next&Layout).
lazymatch type of Tail with evaluate(_,?st)=_=>set(pre:=st)in*end.
pose proof Lay as((_&_&OR) &_);change(w2n Yz)with 2952790016 in OR.
assert(BI:w2n(next+n2w 1)%w=cap+1)by(rewrite Yq by(change(dimword 64)with 18446744073709551616;lia);lia).
intros Fits Apart Arrays cell Owned;transitivity(memory pre cell).
- assert(Heap:Yo pre heap)by(change(Yo z heap);unfold Yo;rewrite Globals;exact Hp).
exact(Ybjn pre fin tab heap keys nodes order(pos+n2w 1)%w size stride cap(next+n2w 1)%w next n p d ret out scratch frame
(conj Layout Next)Heap Low Lim Min ltac:(lia)ltac:(lia)BN BP(YQ _ _ _ _ Call M)
ltac:(apply Yat;[discriminate|exact T])ltac:(apply Yat;[discriminate|exact Bit]) (YaS _ _ _)
ltac:(apply Yat;[discriminate|exact N])ltac:(apply Yat;[discriminate|exact P])Tail Fits Apart cell Owned).
- exact(Ybjf entry z tab heap next size stride keys nodes order pos cap value _ out scratch frame M eq_refl eq_refl Head Hp Low Lim Min ltac:(lia) (fun _=>Pos)Lay Fits Apart Arrays Call cell Owned).
Qed.
End QaDy.

Module QaDz.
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
Import QT QU QN Qaw Qat QaE QwI Qnv QeX QQ QbS Qmk QgM QY Qak QfB.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import Qad QgT QZ Qae QaG QaK QaZ Qay Qak QaD QN QT Qgv Qn8 Qa6 Qbf Qa0 Qap QdI QiZ Qbc Ql6 Qgs Qnv QdM Qlw QiG Qm4 QuW Qej Qec QaH Qw4 QoT QyD Qeg.

Import Q0E QxG Q2V QIX Q2F Qjx QgP Qjc Q3Z QKe Q3P Q5A QyE Q5B Q7o Q23 Q7O Qxy Qsp Qdj Q9N Q6N QLe Q1F Ql1 QZc QY7.
Import alignment.
Import Parameters.
Import Q5N.

Import QaBo Q5C Qlp Q8z Qwd Qac QA6 QN0 QYL Q4g QaCd QaCM QJn QaBs Qlj Q2O QBa QaCh QaCl Qlt QaDy Qi9 QaO QgV.
Theorem Ybjp {F} (s t:state 64 F)tab heap keys nodes order pos size stride cap root next d live tag value key side leaf ret out scratch frame:
let ni:=(next+n2w 1)%w in let count:=(pos+n2w 1)%w in let bits:=(n2w size*n2w 8)%w in let stored:=fun i=>slot_address keys i stride in
YdE s tab keys nodes order pos size stride cap ->
YCz s tab nodes order root(n2w size)pos cap live tag ->
Ydf s tab(n2w 0)next cap stride ->0<w2n next ->w2n next<=cap+1 ->(w2n next<=cap ->w2n pos<cap) ->2<=cap ->Yo s heap ->w2n tab+88<=w2n heap ->w2n heap<=w2n Yz ->
(forall i,live i ->0<w2n i<w2n next) ->mapped s ->Ya s(strlit "t")tab ->Ya s(strlit "d")d ->
FLOOKUP(locals s)(strlit "value")=Some(Val value) ->Ya s(strlit "key")key ->
w2n d<w2n bits ->tag leaf=bits ->YJ6 s nodes live tag stored bits ->YcT s key d=Some side ->YcT s(stored leaf)d=Some(negb side) ->
lookup_path(YtN s nodes key tag)(fun j=>j=n2w 0 \/tag j=bits)root leaf ->
evaluate(YEM Yjy,s)=(Some(panSem.Return ret),t) ->
w2n out+96<=w2n heap ->(w2n tab+88<=w2n out+80 \/w2n out+96<=w2n tab) ->
Ybji out scratch frame keys nodes order stride cap ->
forall cell,cells(YYe out scratch frame)cell ->memory t cell=memory s cell.
Proof.
intros ni count bits stored Lay Index Head Nonzero Room Pos Min Hp Low Lim Before M T D V Key Cut Leaf Parts Query Opp Path Run.
pose proof Index as((Lo&NR&OR) &_&_&_& [ND NV] &_& [RD RV] & (Tree&Top&_) &_).
pose proof Lay as(_&KL&KR&_&W&_);change(w2n Yz)with 2952790016 in OR.
assert(NZ:forall i,live i ->i<>n2w 0)by(intros i L Eq;specialize(Before i L);rewrite Eq in Before;change(0<0<w2n next)in Before;lia).
destruct(YbaL s t Yjy nodes root bits live tag d key stored leaf ret NZ Tree Top D Cut Key Leaf Parts ltac:(rewrite Query,Opp;destruct side;discriminate)Path
(Ydg s tab 40 nodes T ND NV)(Ydg s tab 56 root T RD RV)Run)as(u&fin& (i&p&I&L&P&Par&Strict&Located) &Fr&Loc&Tail&Final).
assert(Tu:Ya u(strlit "t")tab)by(unfold Ya;rewrite(Loc(strlit "t")eq_refl ltac:(discriminate)ltac:(discriminate)ltac:(discriminate));exact T).
assert(Du:Ya u(strlit "d")d)by(unfold Ya;rewrite(Loc(strlit "d")eq_refl ltac:(discriminate)ltac:(discriminate)ltac:(discriminate));exact D).
assert(Vu:FLOOKUP(locals u)(strlit "value")=Some(Val value))by(rewrite(Loc(strlit "value")eq_refl ltac:(discriminate)ltac:(discriminate)ltac:(discriminate));exact V).
assert(LayU:fresh_layout u tab keys nodes order pos size stride cap next).
{ change(fresh_layout(Yl u)tab keys nodes order pos size stride cap next);rewrite Fr;exact(conj Lay Head). }
assert(BN:w2n i<=cap)by(pose proof(Before i L);lia).
assert(BP:w2n p<=cap)by(destruct Par as[(-> &_)|(VP&_)];[apply N.le_0_l|pose proof(Before p VP);lia]).
intros Fits Apart Arrays cell Owned;change(memory(Yl t)cell=memory(Yl s)cell);rewrite<-Final,<-Fr.
assert(Hpu:Yo u heap)by(change(Yo(Yl u)heap);rewrite Fr;exact Hp).
assert(Mu:mapped u)by(change(mapped(Yl u));rewrite Fr;exact M).
destruct(N.lt_trichotomy(w2n next)cap)as[Free|[Edge|Full]].
- exact(Ybjk u fin tab heap keys nodes order pos size stride cap next i p d value ret out scratch frame LayU ltac:(lia) (Pos ltac:(lia))BN BP Hpu Low Lim Min Mu Tu Du Vu I P Tail Fits Apart Arrays cell Owned).
- exact(Ybjo u fin tab heap keys nodes order pos size stride cap next i p d value ret out scratch frame LayU Hpu Low Lim Min Edge(Pos ltac:(lia))BN BP Mu Tu Du Vu I P Tail Fits Apart Arrays cell Owned).
- exact(Ybjm u fin tab heap keys nodes order pos size stride cap next i p d value ret out scratch frame LayU Hpu Low Lim Min(conj Full Room)BN BP Mu Tu Du Vu I P Tail Fits Apart cell Owned).
Qed.
End QaDz.

Module QaE0.
Import Base Classical.
Import words.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import QN QU QgM QaO QaC2 QLY Qej.

Open Scope N_scope.
Local Opaque evaluate.

Theorem Ybjq {F} (s t:state 64 F)nodes idx value result a:
eval s(Yez 40) =Some(ValWord nodes) ->Ya s(strlit "leaf")idx ->
eval s(Var Local(strlit "value")) =Some(panSem.Val value) ->
a<>YbO nodes idx(n2w 8) ->
evaluate(YPT,s) = (result,t) ->memory t a=memory s a.
Proof.
intros Nodes Leaf Value Disjoint Run.
change(evaluate(Seq(Store Ybao(Var Local(strlit "value")))
(panLang.Return(Const(n2w 0))),s) = (result,t))in Run.
rewrite evaluate_eqn in Run. cbn[evaluate_body]in Run. rewrite fix_clock_evaluate in Run.
destruct(evaluate(Store Ybao(Var Local(strlit "value")),s))
as[r next]eqn:StoreRun.
assert(Address:eval s Ybao=
Some(ValWord(YbO nodes idx(n2w 8)))).
{ unfold Ybao. cbn[eval extra.OPT_MMAP].
rewrite Nodes,Leaf. reflexivity. }
assert(Keep:memory next a=memory s a).
{ rewrite evaluate_eqn in StoreRun. cbn[evaluate_body]in StoreRun.
rewrite Address,Value in StoreRun.
cbn[ValWord flatten mem_stores]in StoreRun. unfold mem_store in StoreRun.
destruct(classical_dec _)in StoreRun;injection StoreRun as _<-; [|reflexivity].
cbn[set_memory memory]. rewrite combin.APPLY_UPDATE_THM.
destruct(decide _);congruence. }
destruct r.
- injection Run as _<-. exact Keep.
- rewrite evaluate_eqn in Run. cbn[evaluate_body eval]in Run.
destruct(_<=? _)in Run;injection Run as _<-;exact Keep.
Qed.
End QaE0.

Module Qml.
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
Import QT QU QN Qaw Qat QaE QwI Qnv QeX QQ QbS Qmk QgM QY Qak QfB.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import Qad QgT QZ Qae QaG QaK QaZ Qay Qak QaD QN QT Qgv Qn8 Qa6 Qbf Qa0 Qap QdI QiZ Qbc Ql6 Qgs Qnv QdM Qlw QiG Qm4 QuW Qej Qec QaH Qw4 QoT QyD Qeg.

Import Q0E QxG Q2V QIX Q2F Qjx QgP Qjc Q3Z QKe Q3P Q5A QyE Q5B Q7o Q23 Q7O Qxy Qsp Qdj Q9N Q6N QLe Q1F Ql1 QZc QY7.
Import alignment.
Import Parameters.
Import Q5N.

Import QaBo Q5C Qlp Q8z Qwd QA6 QN0 QYL Q4g QJn Qlj QaC8 QaCF QIH QLY Qac QaCK QaCL QQM Qoe Quy Qec Q4J QaCf Q2O QfK QBa QaCm Qlt QaCk QaDz Qi9 QBI QaE0 Qdz QaO QgV.
Theorem Ybjr {F} (s t:state 64 F)tab heap keys nodes order pos size stride cap root next live tag value key leaf ret out scratch frame:
let stored:=fun i=>slot_address keys i stride in let bits:=(n2w size*n2w 8)%w in
YdE s tab keys nodes order pos size stride cap ->YuM s tab nodes order root size pos cap live tag stored ->
Ydf s tab(n2w 0)next cap stride ->0<w2n next ->w2n next<=cap+1 ->(w2n next<=cap ->w2n pos<cap) ->2<=cap ->Yo s heap ->w2n tab+88<=w2n heap ->w2n heap<=w2n Yz ->
(forall i,live i ->0<w2n i<w2n next) ->mapped s ->Ya s(strlit "t")tab ->
FLOOKUP(locals s)(strlit "value")=Some(Val value) ->Ya s(strlit "key")key ->
Ya s(strlit "klen")(n2w size) ->Yky size ->Ya s(strlit "leaf")leaf ->live leaf ->tag leaf=bits ->
eval s Yoe=Some(ValWord(stored leaf)) ->lookup_path(YtN s nodes key tag)(fun j=>j=n2w 0 \/tag j=bits)root leaf ->
evaluate(Yq1,s)=(Some(panSem.Return ret),t) ->w2n out+96<=w2n heap ->(w2n tab+88<=w2n out+80 \/w2n out+96<=w2n tab) ->
Ybji out scratch frame keys nodes order stride cap ->
forall cell,cells(YYe out scratch frame)cell ->memory t cell=memory s cell.
Proof.
intros stored bits Lay Routed Head Nonzero Room Pos Min Hp Low Lim Before M T V Key Len Width Leaf Live Tag A Path Run.
destruct(YbbG s t(stored leaf)key size ret M Key A Len Width Run)as[(f&w&fin&Ne&Up&Frame)|(f&g&d&fin&side&Small&Side&Opp&Earlier&New&Frame)].
- lazymatch type of Up with evaluate(_,?st)=_=>set(pre:=st)in Up end.
intros Fits Apart Arrays cell Owned;change(memory(Yl t)cell=memory s cell);rewrite Frame.
pose proof Lay as(Range&_&_&_&_&_&_&_&Ns&_).
apply(Ybjq pre fin nodes leaf value(Some(panSem.Return ret))cell).
+apply(Ydg pre tab 40 nodes);[unfold pre,Ya;cbn[set_clock set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact T|exact(proj1 Ns)|exact(proj2 Ns)].
+unfold pre,Ya;cbn[set_clock set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact Leaf.
+unfold pre;cbn[eval set_clock set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact V.
+intro Eq;apply(Ybje tab nodes order cap leaf cell Range ltac:(pose proof(Before leaf Live);lia) (proj1(proj2(Arrays cell Owned))));exists 8;split;[cbn;tauto|exact Eq].
+exact Up.
- lazymatch type of New with evaluate(_,?st)=_=>set(pre:=st)in New end.
destruct Routed as(Index&Part&Prefix).
assert(Cut:w2n d<w2n bits)by(unfold bits;rewrite word_mul_n2w,w2n_n2w,N.mod_small;[exact Small|exact(proj2(YbbE _ Width))]).
assert(Tu:Ya pre(strlit "t")tab)by(unfold pre,Ya;cbn[set_clock set_var set_locals locals];rewrite !FLOOKUP_UPDATE;exact T).
assert(Ku:Ya pre(strlit "key")key)by(unfold pre,Ya;cbn[set_clock set_var set_locals locals];rewrite !FLOOKUP_UPDATE;exact Key).
assert(Vu:FLOOKUP(locals pre)(strlit "value")=Some(Val value))by(unfold pre;cbn[set_clock set_var set_locals locals];rewrite !FLOOKUP_UPDATE;exact V).
assert(Du:Ya pre(strlit "d")d)by apply YaS.
intros Fits Apart Arrays cell Owned;change(memory(Yl t)cell=memory s cell);rewrite Frame.
exact(Ybjp pre fin tab heap keys nodes order pos size stride cap root next d live tag value key side leaf ret out scratch frame Lay Index Head Nonzero Room Pos Min Hp Low Lim Before M Tu Du Vu Ku Cut Tag ltac:(rewrite word_mul_n2w;exact Part)Side Opp Path New Fits Apart Arrays cell Owned).
Qed.
Theorem Ybjs {F} (s t:state 64 F)tab heap keys nodes order pos size stride cap next value key ret out scratch frame:
YvD s tab keys nodes order size stride cap pos next ->0<w2n next ->w2n next<=cap+1 ->(w2n next<=cap ->w2n pos<cap) ->2<=cap ->Yo s heap ->w2n tab+88<=w2n heap ->w2n heap<=w2n Yz ->
mapped s ->Ya s(strlit "t")tab ->
FLOOKUP(locals s)(strlit "value")=Some(Val value) ->Ya s(strlit "key")key ->
Yky size ->evaluate(Yh guestFn_htab_set,s)=(Some(panSem.Return ret),t) ->
w2n out+96<=w2n heap ->(w2n tab+88<=w2n out+80 \/w2n out+96<=w2n tab) ->
Ybji out scratch frame keys nodes order stride cap ->
forall cell,cells(YYe out scratch frame)cell ->memory t cell=memory s cell.
Proof.
intros((Lay&Head) &root&live&tag&Routed&Before)Nonzero Room Pos Min Hp Low Lim M T V K Width Run.
set(stored:=fun i=>slot_address keys i stride)in*.
pose proof Routed as((R&_&Len&_&Ns&_&Root& (Tree&Top&_) &_) &_).
pose proof Lay as(_&_&_&_&_&_&Str&Ks&_).
destruct(returned_decl _ _ _ _ _ _ _ Run)as(len&last1&Read&R1& ->).
change(eval s(Yez 0)=Some len)in Read;rewrite(Ydg _ _ _ _ T(proj1 Len) (proj2 Len))in Read;injection Read as<-.
destruct(returned_decl _ _ _ _ _ _ _ R1)as(str&last2&ReadS&R2& ->).
assert(T1:Ya(set_var(strlit "klen")(ValWord(n2w size))s)(strlit "t")tab)by(apply Yat;[discriminate|exact T]).
change(eval(set_var(strlit "klen")(ValWord(n2w size))s)(Yez 8)=Some str)in ReadS.
rewrite(Ydg _ _ _ _ T1(proj1 Str)(proj2 Str))in ReadS;injection ReadS as<-.
lazymatch type of R2 with evaluate(_,?st)=_=>set(before:=st)in*end.
assert(Tb:Ya before(strlit "t")tab)by(unfold before,Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;exact T).
destruct(Ya8 _ _ _ _ _ _ _ _ R2)as(vs&b&ls&rt&val&z&u&A&L&Call&Tail& ->);clear Run R1 R2.
assert(Kb:Ya before(strlit "key")key)by(unfold before,Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;exact K).
cbn[extra.OPT_MMAP eval]in A;rewrite Tb,Kb in A;injection A as<-.
assert(Fn:FLOOKUP Yi(strlit "htab_find_leaf")=Some([(strlit "t",One);(strlit "key",One)],(Yh guestFn_htab_find_leaf,One)))by(vm_compute;reflexivity).
unfold lookup_code in L;change(code before)with(code s)in L;rewrite(proj1 M),Fn in L;destruct(_&&_)%bool in L;[|discriminate L].
injection L as B LS RT;subst b ls rt.
lazymatch type of Call with evaluate(_,?st)=_=>set(entry:=st)in*end.
destruct(YbbO entry z tab(n2w size)nodes root live tag key val eq_refl eq_refl Len Ns Root Tree Top Call)as(leaf& -> &Valid&Path).
destruct(Y9M entry z tab(n2w size)nodes root live tag _ eq_refl Len Ns Root Tree Top Call)as(other&Eq&_&Terminal);injection Eq as<-.
assert(NZ:leaf<>n2w 0)by(intro Eq;pose proof(Before leaf Valid)as B;rewrite Eq in B;change(0<0<w2n next)in B;lia).
destruct Terminal as[Zero|Tag];[contradiction|].
pose proof(YyK entry z _(proj1 M)Call)as Frame.
destruct(returned_decl _ _ _ _ _ _ _ Tail)as(keyptr&last&KR&End& ->).
lazymatch type of KR with eval ?q _=_=>set(lookup_end:=q)in*end.
assert(Tl:Ya lookup_end(strlit "t")tab)by(unfold lookup_end,before,Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;exact T).
assert(KSlot:Yan lookup_end tab 32 keys)by(change(Yan(Yl z)tab 32 keys);rewrite Frame;exact Ks).
change(eval lookup_end(Yez 32)=Some keyptr)in KR;rewrite(Ydg _ _ _ _ Tl(proj1 KSlot)(proj2 KSlot))in KR;injection KR as<-.
lazymatch type of End with evaluate(_,?st)=_=>set(st0:=st)in*end.
assert(F0:Yl st0=Yl s)by exact Frame.
assert(L:Ya st0(strlit "leaf")leaf)by(unfold st0,lookup_end,Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;reflexivity).
change(evaluate(Seq(If Ymm YrC panLang.Skip)Yq1,st0)=(Some(panSem.Return ret),last))in End.
rewrite evaluate_eqn in End;cbn[evaluate_body]in End;rewrite fix_clock_evaluate,(evaluate_eqn(If _ _ _))in End;cbn[evaluate_body]in End.
assert(Z:eval st0 Ymm=Some(ValWord(n2w 0))).
{ cbn[Ymm eval];rewrite L;cbn[ValWord word_cmp];destruct(bool_decide(leaf=n2w 0))eqn:Q;[apply bool_decide_spec in Q;contradiction|reflexivity]. }
rewrite Z in End;change(negb(bool_decide((n2w 0:word 64)=n2w 0)))with false in End.
rewrite(evaluate_eqn panLang.Skip)in End;cbn[evaluate_body]in End.
assert(Adr:eval st0 Yoe=Some(ValWord(stored leaf))).
{ unfold Yoe,st0,lookup_end,before;cbn[eval extra.OPT_MMAP set_var set_locals locals];rewrite !FLOOKUP_UPDATE.
change(Some(ValWord(keys+(leaf*n2w stride+n2w 0))%w)=Some(ValWord(slot_address keys leaf stride))).
unfold slot_address,byte_offset;rewrite(proj1 WORD_ADD_0),<-(n2w_w2n leaf)at 1;rewrite word_mul_n2w;reflexivity. }
intros Fits Apart Arrays cell Owned;change(memory last cell=memory(Yl s)cell);rewrite<-F0.
apply(Ybjr st0 last tab heap keys nodes order pos size stride cap root next live tag value key leaf ret out scratch frame).
- change(YdE(Yl st0)tab keys nodes order pos size stride cap);rewrite F0;exact Lay.
- exact(YbbN s st0 _ _ _ _ _ _ _ _ _ _ F0 Routed).
- change(Ydf(Yl st0)tab(n2w 0)next cap stride);rewrite F0;exact Head.
- exact Nonzero.
- exact Room.
- exact Pos.
- exact Min.
- change(Yo(Yl st0)heap);rewrite F0;exact Hp.
- exact Low.
- exact Lim.
- exact Before.
- exact(YQ _ entry _ _ Call M).
- unfold st0,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact Tl.
- unfold st0,lookup_end,before;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;exact V.
- unfold st0,lookup_end,before,Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;exact K.
- unfold st0,lookup_end,before,Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;reflexivity.
- exact Width.
- exact L.
- exact Valid.
- exact Tag.
- exact Adr.
- change(lookup_path(YtN(Yl st0)nodes key tag)(fun j=>j=n2w 0 \/tag j=(n2w size*n2w 8)%w)root leaf);rewrite F0;exact Path.
- exact End.
- exact Fits.
- exact Apart.
- exact Arrays.
- exact Owned.
Qed.
End Qml.

Module Qmm.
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
Import QT QU QN Qaw Qat QaE QwI Qnv QeX QQ QbS Qmk QgM QY Qak.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import Qad QgT QZ Qae QaG QaK QaZ Qay Qak QaD QN QT Qgv Qn8 Qa6 Qbf Qa0 Qap QiZ Qbc Ql6 Qgs Qnv QdM Qlw QiG Qm4 QuW Qej Qec QaH Qw4 QoT QyD Qdj QO0 QKT Quy QdI QcN Qoe Qac Qsp Qxy QaCj Qlt Qi9 QBI QgV QaO.
Lemma Ybjt {F} (s t:state 64 F)tab heap idx size stride keys nodes order pos cap value ret out scratch frame:
mapped s ->Ya s(strlit "t")tab ->FLOOKUP(locals s)(strlit "value")=Some(Val value) ->
Ydf s tab(n2w 0)idx cap stride ->w2n idx<=cap ->w2n pos<cap ->
YdE s tab keys nodes order pos size stride cap ->
evaluate(YrC,s)=(Some(panSem.Return ret),t) ->Yo s heap ->w2n tab+88<=w2n heap ->w2n heap<=w2n Yz ->2<=cap ->
w2n out+96<=w2n heap ->(w2n tab+88<=w2n out+80 \/w2n out+96<=w2n tab) ->
Ybji out scratch frame keys nodes order stride cap ->
forall cell,cells(YYe out scratch frame)cell ->memory t cell=memory s cell.
Proof.
intros M T V Head Ix Bound Layout Run.
destruct(Ya8 _ _ _ _ _ _ _ _ Run)as(vs&b&ls&rt&val&z&u&A&L&Call&Tail& ->).

cbn[extra.OPT_MMAP eval]in A;rewrite T,V in A;destruct(FLOOKUP(locals s)(strlit "key"));[injection A as<-|discriminate].
assert(Fn:FLOOKUP Yi(strlit "htab_new_leaf")=Some([(strlit "t",One);(strlit "key",One);(strlit "value",One)],(Yh guestFn_htab_new_leaf,One)))by(vm_compute;reflexivity).
unfold lookup_code in L.
rewrite(proj1 M),Fn in L.
destruct(_&&_)%bool in L;[|discriminate L].
injection L as B LS RT;subst b ls rt.
lazymatch type of Call with evaluate(_,?st)=_=>set(entry:=st)in*end.
destruct(Y5j entry z tab idx size stride keys nodes order pos cap value val M eq_refl eq_refl Head Ix Bound Layout Call)as(Id&G&H&Lay).
subst val;lazymatch type of Tail with evaluate(_,?st)=_=>set(pre:=st)in*end.
assert(Tp:Ya pre(strlit "t")tab)by(apply Yat;[discriminate|exact T]).
destruct(YcO _ _ _ _ _ _ Tail)as(post&Put&End).
destruct(YbH pre post _(Var Local(strlit "nl"))_ _(Ybd pre _ _(n2w 56)Tp) (YaS _ _ _)Put)as(_&_&Else).
rewrite evaluate_eqn in End;cbn[evaluate_body eval]in End;destruct(_<=?_)in End;[injection End as<- <-|discriminate].
intros Hp Low Lim Min Fits Apart Arrays cell Owned;change(memory post cell=memory s cell);rewrite Else.
- exact(Ybjf entry z tab heap idx size stride keys nodes order pos cap value _ out scratch frame M eq_refl eq_refl Head Hp Low Lim Min ltac:(lia) (fun _=>Bound)Layout Fits Apart Arrays Call cell Owned).
- exact(Ybjj _ _ _ _ _ Low Fits Apart cell Owned 56 ltac:(lia)).
Qed.
Theorem Ybju {F} (s t:state 64 F)tab heap idx size stride keys nodes order pos cap value ret out scratch frame:
mapped s ->Ya s(strlit "t")tab ->FLOOKUP(locals s)(strlit "value")=Some(Val value) ->
Yd6 s tab ->Ydf s tab(n2w 0)idx cap stride ->w2n idx<=cap ->w2n pos<cap ->
YdE s tab keys nodes order pos size stride cap ->
evaluate(Yh guestFn_htab_set,s)=(Some(panSem.Return ret),t) ->Yo s heap ->w2n tab+88<=w2n heap ->w2n heap<=w2n Yz ->2<=cap ->
w2n out+96<=w2n heap ->(w2n tab+88<=w2n out+80 \/w2n out+96<=w2n tab) ->
Ybji out scratch frame keys nodes order stride cap ->
forall cell,cells(YYe out scratch frame)cell ->memory t cell=memory s cell.
Proof.
intros M T V Empty Head Ix Bound Layout Run.
destruct(returned_decl _ _ _ _ _ _ _ Run)as(len&last1&_&R1& ->).
destruct(returned_decl _ _ _ _ _ _ _ R1)as(str&last2&_&R2& ->).
lazymatch type of R2 with evaluate(_,?st)=_=>set(before:=st)in*end.
assert(Tb:Ya before(strlit "t")tab)by(unfold before,Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;exact T).
destruct(Ya8 _ _ _ _ _ _ _ _ R2)as(vs&b&ls&rt&val&z&u&A&L&Call&Tail& ->);clear Run R1 R2.
cbn[extra.OPT_MMAP eval]in A;rewrite Tb in A;destruct(FLOOKUP(locals before)(strlit "key"));[injection A as<-|discriminate A].
assert(Fn:FLOOKUP Yi(strlit "htab_find_leaf")=Some([(strlit "t",One);(strlit "key",One)],(Yh guestFn_htab_find_leaf,One)))by(vm_compute;reflexivity).
unfold lookup_code in L;change(code before)with(code s)in L;rewrite(proj1 M),Fn in L;destruct(_&&_)%bool in L;[|discriminate L].
injection L as B LS RT;subst b ls rt.
lazymatch type of Call with evaluate(_,?st)=_=>set(entry:=st)in*end.
pose proof(YaZH entry z tab val eq_refl Empty Call)as ->.
pose proof(YyK entry z _(proj1 M)Call)as Frame.
assert(Mem:memory z=memory s)by exact(f_equal(@memory 64 F)Frame).
assert(Gl:globals z=globals s)by exact(f_equal(@globals 64 F)Frame).
pose proof(proj1(evaluate_invariants _ _ _ _ Call))as Dom;change(memaddrs z=memaddrs s)in Dom.
destruct(returned_decl _ _ _ _ _ _ _ Tail)as(kptr&fin&_&Branch& ->).
lazymatch type of Branch with evaluate(_,?st)=_=>set(st0:=st)in*end.
assert(T0:Ya st0(strlit "t")tab)by(unfold st0,Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;exact Tb).
assert(V0:FLOOKUP(locals st0)(strlit "value")=Some(Val value))by(unfold st0,before;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;exact V).
assert(Zero:Ya st0(strlit "leaf") (n2w 0))by(unfold st0,Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;reflexivity).
assert(G:eval st0 Ymm=Some(ValWord(n2w 1)))by(cbn[Ymm eval];rewrite Zero;reflexivity).
lazymatch type of Branch with evaluate(Seq _ ?other,_) =_=>change(evaluate(Seq(If Ymm YrC panLang.Skip)other,st0)=(Some(panSem.Return ret),fin))in Branch end.
rewrite evaluate_eqn in Branch;cbn[evaluate_body]in Branch;rewrite fix_clock_evaluate,(evaluate_eqn(If _ _ _))in Branch;cbn[evaluate_body]in Branch;rewrite G in Branch.
change(negb(bool_decide((n2w 1:word 64)=n2w 0)))with true in Branch.
destruct(evaluate(YrC,st0))as[[r|]finish]eqn:R;[injection Branch as -> ->|exact(False_ind _(YaaK st0 finish R))].
assert(Head0:Ydf st0 tab(n2w 0)idx cap stride)by(unfold Ydf,Yj;change(memaddrs st0)with(memaddrs z);change(memory st0)with(memory z);rewrite Dom,Mem;exact Head).
assert(Layout0:YdE st0 tab keys nodes order pos size stride cap)by
(change(YdE z tab keys nodes order pos size stride cap);unfold YdE,Yan,Yj;rewrite Dom,Mem;exact Layout).
intros Hp Low Lim Min Fits Apart Arrays cell Owned;change(memory fin cell=memory s cell);rewrite<-Mem.
assert(Heap:Yo st0 heap)by(change(Yo z heap);unfold Yo;rewrite Gl;exact Hp).
exact(Ybjt st0 fin tab heap idx size stride keys nodes order pos cap value ret out scratch frame(YQ _ entry _ _ Call M)T0 V0 Head0 Ix Bound Layout0 R Heap Low Lim Min Fits Apart Arrays cell Owned).
Qed.
End Qmm.

Module QlE.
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
Import QN QT QU QaD Qaw QQ Qag QcD QaP QaO Qae QbJ QaG QZ QgT Qfl QdT Qdd Qbf QaK Qad.

Open Scope N_scope.
Local Opaque evaluate Yi.

Import QJ Qaf Qbi QcU Qlf QbO QgV Qai QbH QG.

Import QgS QfW Qco Qaa QlC Qml Qmm Qi9 QfK Qdz QcN Qdj QdM Qad.
Definition Ybjv {F} (s:state 64 F)out scratch frame(heap:word 64) :=
exists tab keys nodes order pos size stride cap next value,
Ya s(strlit "t")tab/\ FLOOKUP(locals s)(strlit "value")=Some(Val value) /\
w2n tab+88<=w2n heap/\ 2<=cap/\ (w2n tab+88<=w2n out+80 \/w2n out+96<=w2n tab) /\
Ybji out scratch frame keys nodes order stride cap/\
((Yd6 s tab/\Ydf s tab(n2w 0)next cap stride/\w2n next<=cap/\
w2n pos<cap/\YdE s tab keys nodes order pos size stride cap) \/
(exists key,Ya s(strlit "key")key/\Yky size/\
YvD s tab keys nodes order size stride cap pos next/\
0<w2n next/\w2n next<=cap+1/\(w2n next<=cap ->w2n pos<cap))).

Lemma Ybjw {F} (s t:state 64 F)out scratch frame heap ret:
mapped s ->Yo s heap ->w2n out+96<=w2n heap ->w2n heap<=w2n Yz ->
Ybjv s out scratch frame heap ->
evaluate(Yh guestFn_htab_set,s)=(Some(panSem.Return ret),t) ->
forall a,cells(YYe out scratch frame)a ->memory t a=memory s a.
Proof.
intros M Hp Floor Limit(tab&keys&nodes&order&pos&size&stride&cap&next&value&
T&V&Low&Min&Apart&Arrays& [Empty|Live])Run.
- destruct Empty as(E&Head&Ix&P&Lay).
exact(Ybju s t tab heap next size stride keys nodes order pos cap value ret
out scratch frame M T V E Head Ix P Lay Run Hp Low Limit Min Floor Apart Arrays).
- destruct Live as(key&K&Width&Lay&NZ&Room&Pos).
exact(Ybjs s t tab heap keys nodes order pos size stride cap next value key ret
out scratch frame Lay NZ Room Pos Min Hp Low Limit M T V K Width Run Floor Apart Arrays).
Qed.
End QlE.

Module Qjn.
Import Base Classical.
Import words.
Import finite_map alist.
Import string.
Import mlstring.
Import asm.
Import panLang.
Import panSem.
Import Ast.
Import QN QT QJ QaT Qqu Qah Qak Qdh.
Open Scope N_scope.

Definition Ybjx(p:prog 64) :=
match p with
|Call _ f _|DecCall _ _ f _ _=>
bool_decide(f=strlit "htab_set") ||bool_decide(f=strlit "htab_union_into")
|_=>false
end.

Inductive merge_destination:=
|BlockStateField(offset:N)
|OuterStorageTable
|InnerStorageTable
|UnionParameter.

Definition destination_key(route:merge_destination) :mlstring+N:=
match route with
|BlockStateField offset=>inr offset
|OuterStorageTable=>inl(strlit "bouter")
|InnerStorageTable=>inl(strlit "binner")
|UnionParameter=>inl(strlit "dst")
end.







Definition Ybjy(dst:exp 64) :option(mlstring+N) :=
match dst with
|Var Local name=>Some(inl name)
|panLang.Load One(Op asm.Add[head;tail]) =>
match head,tail with
|Var Global name,Const off=>
if bool_decide(name=strlit "bs")then Some(inr(w2n off))else None
|_,_=>None
end
|_=>None
end.




Definition Ybjz:=
let merge:=strlit "merge_tx_into_block" in
let union:=strlit "htab_union_into" in
let insert:=strlit "htab_set" in
map(fun offset=> (merge,union,1%nat,BlockStateField offset)) [8;16;24;40;48] ++
[(merge,union,1%nat,InnerStorageTable);
(merge,insert,2%nat,OuterStorageTable);
(union,insert,2%nat,UnionParameter)].

Definition Ybk0(caller callee:funname) (dst:exp 64) (args:list(exp 64))
(site:funname*funname*nat*merge_destination) :=
let '(scope,name,arity,route) :=site in
bool_decide(caller=scope/\ callee=name/\ List.length args=arity/\
Ybjy dst=Some(destination_key route)).

Definition Ybk1(caller:funname) (p:prog 64) :option merge_destination:=
match p with
|Call(Some(None,None))callee(dst::args) =>
option_map snd(find(Ybk0 caller callee dst args)Ybjz)
|_=>None
end.




Definition Ybk2 name p:=
match Ybk1 name p with Some _=>true|None=>false end.

Definition Ybk3
(decl:funname* (list(varname*shape) * (prog 64*shape))) :=
negb(merge_name(fst decl)) ||
forallb(Ybk2(fst decl)) (YbN2 Ybjx decl).







Local Opaque merge_name Ybk1 Ybk3 FLOOKUP FUPDATE_LIST.
End Qjn.

Module Qih.
Import Base Classical.
Import finite_map.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import Ast.
Import QN QT QJ Qaf Qao Qax Qck Qjn.
Local Abbreviation YhM:= (Yh guestFn_merge_tx_into_block).
Local Abbreviation setter:= (Yh guestFn_htab_set).
Definition YFF(p:prog 64) :=
match p with Dec a One _(Dec b One _(DecCall k One f _(Dec _ One _ _))) =>
bool_decide(a=strlit "klen" /\ b=strlit "stride" /\ k=strlit "leaf" /\ f=strlit "htab_find_leaf")
|_=>false end.
Definition YIz f:=bool_decide(f=strlit "htab_set").
Example setter_incoming_checked:
forallb(YqF YFF YIz)(functions guestAst)=true/\
forallb(YaG(YhU YFF(fun _=>false))(fun _=>true))(functions guestAst)=true.
Proof. vm_compute;split;reflexivity. Qed.
Local Opaque evaluate Yi.




Import list.
Import QU QbD Qac.
Example setter_decl:FLOOKUP Yi(strlit "htab_set") =
Some([(strlit "t",One);(strlit "key",One);(strlit "value",One)],(setter,One)).
Proof. vm_compute;reflexivity. Qed.

Lemma YZ7 vals ls rt:
lookup_code Yi(strlit "htab_set") (vals:list(panSem.v 64))=Some(setter,(ls,rt)) ->
exists tab key value,vals=[ValWord tab;ValWord key;ValWord value] /\
FLOOKUP ls(strlit "t")=Some(ValWord tab) /\FLOOKUP ls(strlit "key")=Some(ValWord key) /\
FLOOKUP ls(strlit "value")=Some(ValWord value).
Proof.
unfold lookup_code;rewrite setter_decl;destruct(_&&_)%bool eqn:Good;[|discriminate].
intros E;injection E as<- <-.
apply Bool.andb_true_iff in Good as(_&Shapes);apply bool_decide_spec in Shapes.
repeat match goal with H:list.LIST_REL _(_::_)_|- _=>inversion H;clear H;subst end.
match goal with H:list.LIST_REL _[]_|- _=>inversion H;clear H;subst end.
repeat match goal with H:snd(_,One)=shape_of ?v|- _=>destruct(Ye9 v(eq_sym H))as(? & ->);clear H end.
do 3 eexists;repeat split;reflexivity.
Qed.
End Qih.

Module Qdp.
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
Import QN QT QU QaD Qaw QQ Qag QcD QaP QaO Qae QbJ QaG QZ QgT Qfl QdT Qdd Qbf QaK Qad.

Open Scope N_scope.
Local Opaque evaluate Yi.

Import QJ Qaf Qbi QcU Qlf QbO QgV Qai QbH QG.

Import QgS QfW Qco Qaa QlC Qml Qmm Qi9 QfK Qdz QcN Qdj QdM Qad QlE Qih Qjn Qac.
Definition Ybk4 {F} (s:state 64 F)out scratch frame(heap tab:word 64) :=
let mem:=Yl s in
exists keys nodes order pos size stride cap next,
w2n tab+88<=w2n heap/\ 2<=cap/\ (w2n tab+88<=w2n out+80 \/w2n out+96<=w2n tab) /\
Ybji out scratch frame keys nodes order stride cap/\
((Yd6 mem tab/\Ydf mem tab(n2w 0)next cap stride/\w2n next<=cap/\
w2n pos<cap/\YdE mem tab keys nodes order pos size stride cap) \/
(Yky size/\
YvD mem tab keys nodes order size stride cap pos next/\
0<w2n next/\w2n next<=cap+1/\(w2n next<=cap ->w2n pos<cap))).
End Qdp.

Module Qmj.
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
Import QT QU QN Qaw Qat QaE QwI Qnv QeX QQ QbS Qmk QgM QY Qak QfB.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import Qad QgT QZ Qae QaG QaK QaZ Qay Qak QaD QN QT Qgv Qn8 Qa6 Qbf Qa0 Qap QdI QiZ Qbc Ql6 Qgs Qnv QdM Qlw QiG Qm4 QuW Qej Qec QaH Qw4 QoT QyD Qeg.

Import Q0E QxG Q2V QIX Q2F Qjx QgP Qjc Q3Z QKe Q3P Q5A QyE Q5B Q7o Q23 Q7O Qxy Qsp Qdj Q9N Q6N QLe Q1F Ql1 QZc QY7.
Import alignment.
Import Parameters.
Import Q5N.

Import QaBo Q5C Qlp Q8z Qwd QA6 QN0 QYL Q4g QJn Qlj QIH QLY Qac QaCK QaCL QQM Qoe Quy Qec Q4J QaCf Q2O.

Import QlV QaC8 QaCF QaCh QBa QfK.
Definition Ybk5 {F}(t:state 64 F)tab heap keys nodes order size stride cap pos next:=
YvD t tab keys nodes order size stride cap pos next \/exists ns ord,
YvD t tab heap ns ord size stride(2*cap)(pos+n2w 1)%w((next+n2w 1)+n2w 1)%w/\YNW t tab(2*cap).
Import Qdz.
End Qmj.

Module Qib.
Import Base Classical.
Import words.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import Ast.
Import QT QbK Qdo QaS Qgh.
Definition Ybk6:=map strlit["htab_find_leaf";"memeq";"htab_first_diff";"memcpy";"htab_grow";"htab_new_node";"htab_new_leaf";"htab_new_internal"].
Definition Ybk7:=fold_left Yqa Ybk6 YL4.
Example setter_heap_checked:arena_check Ybk7(Yh guestFn_htab_set)=true.
Proof. vm_compute;reflexivity. Qed.
Theorem YGk {F} low:@Y6T(YaJ low)F(Yh guestFn_htab_set).
Proof.
refine(YpB _(YsE low)_ _ _ setter_heap_checked).
exact(Yoz Yqa(@Yso(YaJ low)F)
(@YCx(YaJ low)(YsE low)F)Ybk6
YL4(YbJC low)).
Qed.

Import alignment.
Import finite_map.
Import Qaw QbJ Qae Qad Qiw QQ.
Definition YEA(gs:fmap mlstring(panSem.v 64)):=
exists hp,FLOOKUP gs(strlit "heap_ptr")=Some(ValWord hp) /\aligned 3 hp.
Lemma Y8B gs k v:
YaD5 Global k=true ->YEA gs ->YEA(gs|+ (k,v)).
Proof.
intros Safe(hp&H&Al);exists hp;split;[|exact Al];rewrite FLOOKUP_UPDATE.
apply bool_decide_spec in Safe;destruct(decide _);intuition congruence.
Qed.
Lemma Ybk8 {F}:@Yso YEA F YL4.
Proof.
intros f OK vs pc ls sh L s t value M(hp&Hp&Al)E;apply bool_decide_spec in OK;subst f.
destruct(Yd1 _ _ _ _ _ _ _ _ Yew L)as(n&_&Arg& ->).
destruct(YdT(set_locals ls s)t n value(proj1 M)Arg E)as(p&G&Room&Fit&_&_&Gl).
exists(Yab p n);split;[rewrite Gl,FLOOKUP_UPDATE;reflexivity|apply aligned_align].
Qed.
Theorem YYn {F}:@Y6T YEA F(Yh guestFn_htab_set).
Proof.
refine(YpB _ Y8B _ _ _ setter_heap_checked).
exact(Yoz Yqa(@Yso YEA F)
(@YCx YEA Y8B F)Ybk6
YL4 Ybk8).
Qed.
End Qib.

Module Qms.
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
Import QN QT QU QaD Qaw QQ Qag QcD QaP QaO Qae QbJ QaG QZ QgT Qfl QdT Qdd Qbf QaK Qad.

Open Scope N_scope.
Local Opaque evaluate Yi.

Import QJ Qaf Qbi QcU Qlf QbO QgV Qai QbH QG.

Import QgS QfW Qco Qaa QlC Qml Qmm Qi9 Qdz QcN Qdj QdM Qad QlE Qih Qjn Qac Qdp Qgf QiO QaS QhN QfK QfB.
Import alignment.
Import Qmj Qib Qdo QlV.






Lemma Ybk9 {F} (s:state 64 F)tab keys nodes order size stride cap pos next:
YvD s tab keys nodes order size stride cap pos next ->YNW s tab cap ->
exists heap,Yo s heap/\aligned 3 keys/\aligned 3 nodes/\aligned 3 order/\
w2n order+(cap+1)*8<=w2n heap.
Proof.
intros(((_&_&_&_&_&_&_& [_ K] & [_ N] &_& [_ O]) &_) &_)
(ks&ns&ord&hp&K0&N0&O0&AK&AN&AO&HP&AH&L).
rewrite K in K0;rewrite N in N0;rewrite O in O0;injection K0 as<-;injection N0 as<-;injection O0 as<-.
exists hp;auto 6.
Qed.
End Qms.

Module QfF.
Import Base.
Import words.
Import finite_map.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Qac QfI Qag QcD QJ QT QN.
Open Scope N_scope.
Import Qaf.
Definition YXH(r:option(result 64)) :Prop:=
match r with None|Some panSem.Break|Some panSem.Continue|Some(panSem.Return _) =>True|_=>False end.
Section NormalEffects.
Context {F:Type} (root:prog 64) (start:state 64 F) (addr:word 64).
Definition YbkA p:=forall s t r,reached root start p s ->
evaluate(p,s)=(r,t) ->YXH r ->memory t addr=memory s addr.
Definition YbkB allow:=forall f(vs:list(panSem.v 64))p ls rt,allow f=true ->
lookup_code Yi f vs=Some(p,(ls,rt)) ->forall s t v,reached root start p s ->
evaluate(p,s)=(Some(panSem.Return v),t) ->memory t addr=memory s addr.
Hypothesis Code:code start=Yi.
Lemma YbkC g b:YbkA b ->YbkA(While g b).
Proof.
intros Body s;remember(clock s)as n;revert s Heqn;induction n as[n IH]using(well_founded_induction N.lt_wf_0).
intros s ->t r R E Good;rewrite evaluate_eqn in E;cbn[evaluate_body]in E;rewrite fix_clock_evaluate in E.
destruct(eval s g)as[[[w]| | ]|]eqn:G;try solve[injection E as<- <-;reflexivity].
destruct(negb _)eqn:Z;[|injection E as<- <-;reflexivity].
apply Bool.negb_true_iff in Z;assert(Nz:w<>n2w 0)by(intro Eq;apply(proj2(bool_decide_spec _))in Eq;congruence).
destruct(clock s=?0)eqn:C;[injection E as<- <-;reflexivity|apply N.eqb_neq in C].
destruct(evaluate(b,dec_clock s))as[o u]eqn:B.
pose proof(Body _ _ _(reached_child _ _ _ _ _ _ R(while_body_run _ _ _ _ G Nz C))B)as D.
pose proof(evaluate_clock _ _ _ _ B)as L;change(clock u<=clock s-1)in L.
destruct o as[[]|];try solve[injection E as<- <-;first[exact(D I)|exact(D Good)]].
all:refine(eq_trans(IH(clock u)ltac:(lia)u eq_refl t r _ E Good) (D I));eapply reached_child;[exact R|eapply while_next_run;[exact G|exact Nz|exact C|exact B|auto]].
Qed.
Lemma YbkD special writes allow:YbkB allow ->
(forall p,special p=true ->YbkA p) ->
(forall a e,writes a e=true ->YbkA(Store a e)) ->
forall p,effect_body special writes allow p=true ->YbkA p.
Proof.
intros Env Special Stores p;induction p;cbn[effect_body];intros Q;
match type of Q with context[if special ?cmd then _ else _]=>destruct(special cmd)eqn:Sp;[exact(Special cmd Sp)|]end;try discriminate Q;
try solve[apply YbkC,IHp,Q|exact(Stores _ _ Q)].
all:intros st t r R E Good;pose proof(YP _ _ Code _ _ R)as C;rewrite evaluate_eqn in E;cbn[evaluate_body]in E;rewrite ?fix_clock_evaluate in E.
- injection E as<- <-;reflexivity.
- destruct(eval st e)as[v|]eqn:V;[|injection E as<- <-;reflexivity];destruct(bool_decide _)eqn:S;[apply bool_decide_spec in S|injection E as<- <-;reflexivity].
destruct(evaluate(p,_))as[o u]eqn:B;injection E as<- <-;exact(IHp Q _ _ _(reached_child _ _ _ _ _ _ R(dec_run _ _ _ _ _ _ V S))B Good).
- destruct v;destruct(eval st e);try destruct(is_valid_value _ _ _ _);injection E as<- <-;reflexivity.
- destruct(extra.OPT_MMAP _ _);[destruct(pan_primop _ _);[destruct(is_valid_value _ _ _ _)|]|];injection E as<- <-;reflexivity.
- apply Bool.andb_true_iff in Q as[A B];destruct(evaluate(p1,st))as[o u]eqn:L.
pose proof(IHp1 A _ _ _(reached_child _ _ _ _ _ _ R(seq_left_run _ _ _))L)as D.
destruct o;[injection E as<- <-;exact(D Good)|];rewrite(IHp2 B _ _ _(reached_child _ _ _ _ _ _ R(seq_right_run _ _ _ _ L))E Good);exact(D I).
- apply Bool.andb_true_iff in Q as[A B];destruct(eval st e)as[[[w]| | ]|]eqn:G;try solve[injection E as<- <-;reflexivity].
pose proof(reached_child _ _ _ _ _ _ R(branch_run _ p1 p2 _ _ G))as BR.
destruct(negb _);[exact(IHp1 A _ _ _ BR E Good)|exact(IHp2 B _ _ _ BR E Good)].
- destruct o as[[[[kind key]|] [handler|]]|];try destruct kind;try discriminate Q.
all:destruct(extra.OPT_MMAP _ _)as[vs|]eqn:A;[|injection E as<- <-;reflexivity].
all:destruct(lookup_code _ _ _)as[[pc[ls sh]]|]eqn:L;[|injection E as<- <-;reflexivity].
all:destruct(clock st=?0)eqn:Cl;[injection E as<- <-;reflexivity|apply N.eqb_neq in Cl];rewrite fix_clock_evaluate in E.
all:assert(Entry:entry_call st m l pc ls sh)by(exists vs;auto).
all:rewrite C in L;destruct(evaluate(pc,_))as[o u]eqn:B.
all:destruct o as[[| | | |v| |]|];try solve[injection E as<- <-;contradiction].
all:pose proof(Env _ _ _ _ _ Q L _ _ v(reached_child _ _ _ _ _ _ R(called_run _ _ _ _ _ _ _ Entry))B)as D.
all:destruct(negb _);try destruct(is_valid_value _ _ _ _);injection E as<- <-;exact D.
- apply Bool.andb_true_iff in Q as[A B].
destruct(extra.OPT_MMAP _ _)as[vs|]eqn:V;[|injection E as<- <-;reflexivity].
destruct(lookup_code _ _ _)as[[pc[ls sh]]|]eqn:L;[|injection E as<- <-;reflexivity].
destruct(clock st=?0)eqn:Cl;[injection E as<- <-;reflexivity|apply N.eqb_neq in Cl];rewrite fix_clock_evaluate in E.
assert(Entry:entry_call st m0 l pc ls sh)by(exists vs;auto).
rewrite C in L;destruct(evaluate(pc,_))as[o u]eqn:Run.
destruct o as[[| | | |v| |]|];try solve[injection E as<- <-;contradiction].
pose proof(Env _ _ _ _ _ A L _ _ v(reached_child _ _ _ _ _ _ R(bound_run _ _ _ _ _ _ _ _ _ Entry))Run)as D.
destruct(_&&_)%bool eqn:Sh;[|injection E as<- <-;exact D];apply Bool.andb_true_iff in Sh as[S T];apply bool_decide_spec in S,T.
destruct(evaluate(p,_))as[o z]eqn:Body;injection E as<- <-.
exact(eq_trans(IHp B _ _ _(reached_child _ _ _ _ _ _ R(continuation_run _ _ _ _ _ _ _ _ _ _ _ Entry Run S T))Body Good)D).
- destruct(FLOOKUP _ _),(eval st e);try solve[injection E as<- <-;reflexivity];destruct(_&&_)%bool;injection E as<- <-;reflexivity.
- destruct(eval st e);[destruct(_<=?_)|];injection E as<- <-;reflexivity.
Qed.
End NormalEffects.
End QfF.

Module Qeu.
Import Base.
Import words.
Import finite_map.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Qac QfI Qag QcD QJ QT QN.
Open Scope N_scope.
Import Qaf QfF.
Fixpoint checked_frame_control(special:prog 64->bool) (allow:mlstring->bool) (p:prog 64) :=
if special p then true else match p with
|Skip|Assign Local _ _|Raise _ _|panLang.Return _=>true
|Seq a b|If _ a b=>checked_frame_control special allow a&&checked_frame_control special allow b
|While _ b|Dec _ _ _ b=>checked_frame_control special allow b
|Call None f _|Call(Some(None,None))f _|Call(Some(Some(Local,_),None))f _=>allow f
|DecCall _ _ f _ b=>allow f&&checked_frame_control special allow b
|_=>false end.
Section NormalEffects.
Context {F:Type} (root:prog 64) (start:state 64 F) (P:state 64 F ->Prop).
Definition YFp p:=forall s t r,reached root start p s ->
evaluate(p,s)=(r,t) ->YXH r ->P(Yl s) ->P(Yl t).
Definition Yxc allow:=forall f(vs:list(panSem.v 64))p ls rt,allow f=true ->
lookup_code Yi f vs=Some(p,(ls,rt)) ->forall s t v,reached root start p s ->
evaluate(p,s)=(Some(panSem.Return v),t) ->P(Yl s) ->P(Yl t).
Hypothesis Code:code start=Yi.
Lemma YbkE g b:YFp b ->YFp(While g b).
Proof.
intros Body s;remember(clock s)as n;revert s Heqn;induction n as[n IH]using(well_founded_induction N.lt_wf_0).
intros s ->t r R E Good Initial;rewrite evaluate_eqn in E;cbn[evaluate_body]in E;rewrite fix_clock_evaluate in E.
destruct(eval s g)as[[[w]| | ]|]eqn:G;try solve[injection E as<- <-;exact Initial].
destruct(negb _)eqn:Z;[|injection E as<- <-;exact Initial].
apply Bool.negb_true_iff in Z;assert(Nz:w<>n2w 0)by(intro Eq;apply(proj2(bool_decide_spec _))in Eq;congruence).
destruct(clock s=?0)eqn:C;[injection E as<- <-;exact Initial|apply N.eqb_neq in C].
destruct(evaluate(b,dec_clock s))as[o u]eqn:B.
pose proof(Body _ _ _(reached_child _ _ _ _ _ _ R(while_body_run _ _ _ _ G Nz C))B)as D.
pose proof(evaluate_clock _ _ _ _ B)as L;change(clock u<=clock s-1)in L.
destruct o as[[]|];try solve[injection E as<- <-;first[exact(D I Initial)|exact(D Good Initial)]].
all:refine(IH(clock u)ltac:(lia)u eq_refl t r _ E Good(D I Initial));eapply reached_child;[exact R|eapply while_next_run;[exact G|exact Nz|exact C|exact B|auto]].
Qed.
Lemma YLm special allow:Yxc allow ->
(forall p,special p=true ->YFp p) ->
forall p,checked_frame_control special allow p=true ->YFp p.
Proof.
intros Env Special p;induction p;cbn[checked_frame_control];intros Q;
match type of Q with context[if special ?cmd then _ else _]=>destruct(special cmd)eqn:Sp;[exact(Special cmd Sp)|]end;try discriminate Q;
try solve[apply YbkE,IHp,Q].
all:intros st t r R E Good Initial;pose proof(YP _ _ Code _ _ R)as C;rewrite evaluate_eqn in E;cbn[evaluate_body]in E;rewrite ?fix_clock_evaluate in E.
- injection E as<- <-;exact Initial.
- destruct(eval st e)as[v|]eqn:V;[|injection E as<- <-;exact Initial];destruct(bool_decide _)eqn:S;[apply bool_decide_spec in S|injection E as<- <-;exact Initial].
destruct(evaluate(p,_))as[o u]eqn:B;injection E as<- <-;exact(IHp Q _ _ _(reached_child _ _ _ _ _ _ R(dec_run _ _ _ _ _ _ V S))B Good Initial).
- destruct v;try discriminate Q;destruct(eval st e);try destruct(is_valid_value _ _ _ _);injection E as<- <-;exact Initial.
- apply Bool.andb_true_iff in Q as[A B];destruct(evaluate(p1,st))as[o u]eqn:L.
pose proof(IHp1 A _ _ _(reached_child _ _ _ _ _ _ R(seq_left_run _ _ _))L)as D.
destruct o;[injection E as<- <-;exact(D Good Initial)|];apply(IHp2 B _ _ _(reached_child _ _ _ _ _ _ R(seq_right_run _ _ _ _ L))E Good);exact(D I Initial).
- apply Bool.andb_true_iff in Q as[A B];destruct(eval st e)as[[[w]| | ]|]eqn:G;try solve[injection E as<- <-;exact Initial].
pose proof(reached_child _ _ _ _ _ _ R(branch_run _ p1 p2 _ _ G))as BR.
destruct(negb _);[exact(IHp1 A _ _ _ BR E Good Initial)|exact(IHp2 B _ _ _ BR E Good Initial)].
- destruct o as[[[[kind key]|] [handler|]]|];try destruct kind;try discriminate Q.
all:destruct(extra.OPT_MMAP _ _)as[vs|]eqn:A;[|injection E as<- <-;exact Initial].
all:destruct(lookup_code _ _ _)as[[pc[ls sh]]|]eqn:L;[|injection E as<- <-;exact Initial].
all:destruct(clock st=?0)eqn:Cl;[injection E as<- <-;exact Initial|apply N.eqb_neq in Cl];rewrite fix_clock_evaluate in E.
all:assert(Entry:entry_call st m l pc ls sh)by(exists vs;auto).
all:rewrite C in L;destruct(evaluate(pc,_))as[o u]eqn:B.
all:destruct o as[[| | | |v| |]|];try solve[injection E as<- <-;contradiction].
all:pose proof(Env _ _ _ _ _ Q L _ _ v(reached_child _ _ _ _ _ _ R(called_run _ _ _ _ _ _ _ Entry))B)as D.
all:destruct(negb _);try destruct(is_valid_value _ _ _ _);injection E as<- <-;exact(D Initial).
- apply Bool.andb_true_iff in Q as[A B].
destruct(extra.OPT_MMAP _ _)as[vs|]eqn:V;[|injection E as<- <-;exact Initial].
destruct(lookup_code _ _ _)as[[pc[ls sh]]|]eqn:L;[|injection E as<- <-;exact Initial].
destruct(clock st=?0)eqn:Cl;[injection E as<- <-;exact Initial|apply N.eqb_neq in Cl];rewrite fix_clock_evaluate in E.
assert(Entry:entry_call st m0 l pc ls sh)by(exists vs;auto).
rewrite C in L;destruct(evaluate(pc,_))as[o u]eqn:Run.
destruct o as[[| | | |v| |]|];try solve[injection E as<- <-;contradiction].
pose proof(Env _ _ _ _ _ A L _ _ v(reached_child _ _ _ _ _ _ R(bound_run _ _ _ _ _ _ _ _ _ Entry))Run)as D.
destruct(_&&_)%bool eqn:Sh;[|injection E as<- <-;exact(D Initial)];apply Bool.andb_true_iff in Sh as[S T];apply bool_decide_spec in S,T.
destruct(evaluate(p,_))as[o z]eqn:Body;injection E as<- <-.
exact(IHp B _ _ _(reached_child _ _ _ _ _ _ R(continuation_run _ _ _ _ _ _ _ _ _ _ _ Entry Run S T))Body Good(D Initial)).
- destruct(FLOOKUP _ _),(eval st e);try solve[injection E as<- <-;exact Initial];destruct(_&&_)%bool;injection E as<- <-;exact Initial.
- destruct(eval st e);[destruct(_<=?_)|];injection E as<- <-;exact Initial.
Qed.
End NormalEffects.
End Qeu.

Module QaE1.
Import Base.
Import words.
Import finite_map.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Qac QfI Qag QcD QJ QT QN.
Open Scope N_scope.
Import Qaf QfF.
Import Ast.
Import Qeu Qax.
Local Opaque Yi evaluate.
Section Reach.
Context {F:Type} (mark:prog 64->bool) (allow closure:mlstring->bool)
(root:prog 64) (start:state 64 F) (P:state 64 F->Prop).
Hypothesis Table:forallb(YaG mark closure)(functions guestAst)=true.
Hypothesis Subs:forall f,allow f=true ->closure f=true.
Hypothesis Code:code start=Yi.
Hypothesis Calls:Yxc root start P allow.
Local Abbreviation check:= (checked_frame_control(fun _=>false)allow).
Lemma YbkF target s:
check root=true ->P(Yl start) ->reached root start target s ->mark target=true ->P(Yl s).
Proof.
intros Checked Initial Reach Observe.
pose proof(YLm root start P Code(fun _=>false)allow Calls
ltac:(intros;discriminate))as Normal.
assert(Path:excludes_site mark closure target=true \/ (check target=true/\ P(Yl s))).
{ clear Observe;induction Reach as[|p x q y Visit IH Step];[right;auto|].
pose proof(YP _ _ Code _ _ Visit)as C.
destruct IH as[Closed|[Check Bound]];[left;exact(YC7 _ _ Table _ _ _ _ C Step Closed)|].
destruct Step;cbn[checked_frame_control]in Check;repeat rewrite andb_true_iff in Check.
- right;split;assumption.
- right;tauto.
- right;split;[tauto|]. eapply Normal;[exact(proj1 Check)|eapply reached_child;[exact Visit|apply seq_left_run]|exact H|exact I|exact Bound].
- destruct(negb _);right;tauto.
- left;eapply Yeq;[exact Table|exact C|eassumption|apply Subs].
destruct kind as[[[[kind k]|][handler|]]|];try destruct kind;try discriminate Check;exact Check.
- left;eapply Yeq;[exact Table|exact C|eassumption|apply Subs;tauto].
- right;split;assumption.
- right;split;[exact Check|]. eapply Normal;[exact Check|eapply reached_child;[exact Visit|eapply while_body_run;eassumption]|exact H2|destruct H3 as[->| ->];exact I|exact Bound].
- destruct dst as[[kind k]|];try destruct kind;discriminate Check.
- right;split;[tauto|]. pose proof H as Entry;destruct H as(vs&Args&Look&Clock);rewrite C in Look.
exact(Calls _ _ _ _ _(proj1 Check)Look _ _ _(reached_child _ _ _ _ _ _ Visit
(bound_run _ _ _ _ _ _ _ _ _ Entry))H0 Bound). }
destruct Path as[Closed|[_ Safe]];[pose proof(YaT _ _ Table target s target s(YP _ _ Code _ _ Reach)Closed(reached_root _ _));congruence|exact Safe].
Qed.
End Reach.
End QaE1.

Module QFJ.
Import Base Classical.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import Ast.
Import QT QN QJ Qaf QaP Qax.
Local Opaque Yi evaluate.

Fixpoint local_path_check key(callee:funname->bool) (p:prog 64) :=
match p with
|Dec name _ _ q=>negb(bool_decide(name=key)) &&local_path_check key callee q
|Seq a b=>framed key a&&local_path_check key callee a&&local_path_check key callee b
|If _ a b=>local_path_check key callee a&&local_path_check key callee b
|While _ b=>framed key b&&local_path_check key callee b
|DecCall name _ f _ q=>negb(bool_decide(name=key)) &&callee f&&local_path_check key callee q
|Call(Some(_,Some _))_ _=>false
|Call _ f _=>callee f
|_=>true end.

Lemma YbkG {F} mark callee key root(start:state 64 F):
forallb(YaG mark callee)(functions guestAst)=true ->code start=Yi ->
local_path_check key callee root=true ->
forall target s,reached root start target s ->mark target=true ->
FLOOKUP(locals s)key=FLOOKUP(locals start)key.
Proof.
intros Table Code Checked target s Reach Observe.
assert(Path:excludes_site mark callee target=true \/
(local_path_check key callee target=true/\FLOOKUP(locals s)key=FLOOKUP(locals start)key)).
{ clear Observe;induction Reach as[|p x q y Visit IH Step];[right;auto|].
pose proof(YP _ _ Code _ _ Visit)as C.
destruct IH as[Closed|[Check Bound]];[left;exact(YC7 _ _ Table _ _ _ _ C Step Closed)|].
destruct Step;cbn[local_path_check]in Check;repeat rewrite andb_true_iff in Check.
- right;split;[tauto|]. cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE.
lazymatch goal with|-context[if decide ?P then _ else _]=>destruct(decide P)as[Eq|];[subst;lazymatch type of Check with context[bool_decide ?S]=>assert(Same:bool_decide S=true)by(apply bool_decide_spec;reflexivity);rewrite Same in Check end;intuition discriminate|exact Bound]end.
- right;tauto.
- destruct Check as[[Fr _]Q];right;split;[exact Q|]. rewrite(Ybk _ _ Fr _ _ _ H Logic.I);exact Bound.
- destruct(negb _);right;tauto.
- left;eapply Yeq;[exact Table|exact C|eassumption|].
destruct kind as[[dst[handler|]]|];[discriminate Check|exact Check|exact Check].
- left;eapply Yeq;[exact Table|exact C|eassumption|tauto].
- right;split;[tauto|exact Bound].
- right;split;[cbn[local_path_check];apply andb_true_iff;tauto|].
rewrite(Ybk _ _(proj1 Check)_ _ _ H2 ltac:(destruct H3 as[->| ->];exact Logic.I));exact Bound.
- discriminate Check.
- right;split;[tauto|]. cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE.
lazymatch goal with|-context[if decide ?P then _ else _]=>destruct(decide P)as[Eq|];[subst;lazymatch type of Check with context[bool_decide ?S]=>assert(Same:bool_decide S=true)by(apply bool_decide_spec;reflexivity);rewrite Same in Check end;intuition discriminate|exact Bound]end. }
destruct Path as[Closed|[_ Eq]];[pose proof(YaT _ _ Table target s target s(YP _ _ Code _ _ Reach)Closed(reached_root _ _));congruence|exact Eq].
Qed.
End QFJ.

Module QlO.
Import Base Classical.
Import finite_map.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import Ast.
Import QN QT QJ Qaf Qao Qax Qck Qjn.
Local Abbreviation YhM:= (Yh guestFn_merge_tx_into_block).
Local Abbreviation setter:= (Yh guestFn_htab_set).
Import QFJ QjD Qqu QU.
Local Abbreviation union_body:= (Yh guestFn_htab_union_into).
Definition YbkH(p:prog 64) :=match p with
|Call(Some(None,None))f(Var Local k::_) =>bool_decide(f=strlit "htab_set" /\ k=strlit "dst")
|_=>false end.
Definition YbkI:=Eval vm_compute in grow_preparation 18[strlit "htab_item";strlit "htab_set"].
Definition YbkJ f:=existsb(fun g=>bool_decide(f=g))YbkI.
Example union_local_checked:
forallb(YaG YbkH YbkJ)(functions guestAst)=true/\
local_path_check(strlit "dst")YbkJ union_body=true.
Proof. vm_compute;split;reflexivity. Qed.
Example union_decl:
FLOOKUP Yi(strlit "htab_union_into")=
Some([(strlit "dst",One);(strlit "src",One)],(union_body,One)).
Proof. vm_compute;reflexivity. Qed.
Local Opaque Yi evaluate.
End QlO.

Module Qku.
Import Base.
Import words.
Import finite_map.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Qac QfI Qag QcD QJ QT QN.
Open Scope N_scope.
Import Qaf QfF.
Import Ast.
Import Qeu Qax.
Import string.
Import QaE1 QlO QdT.
Definition YbkK(f:mlstring) :=bool_decide(f=strlit "htab_item" \/f=strlit "htab_set").
Local Abbreviation union_body:= (Yh guestFn_htab_union_into).
Local Abbreviation item_body:= (Yh guestFn_htab_item).
Local Abbreviation setter:= (Yh guestFn_htab_set).
Local Opaque evaluate Yi.
Section Union.
Context {F:Type} (start:state 64 F) (P:state 64 F->Prop).
Hypothesis Code:code start=Yi.
Hypothesis Write:forall entry finish v,reached union_body start setter entry ->
evaluate(setter,entry)=(Some(panSem.Return v),finish) ->P(Yl entry)->P(Yl finish).
Lemma YbkL:Yxc union_body start P YbkK.
Proof.
intros f vs p ls rt Allow Lookup s t v Site Run Initial.
apply bool_decide_spec in Allow as[->| ->].
- lookup_merge_table_body Lookup(Yh guestFn_htab_item).
exact(YLm union_body start P Code(fun _=>false) (fun _=>false)
ltac:(intros ff vv pp ll rr H;discriminate H)ltac:(intros p H;discriminate H)
item_body eq_refl s t _ Site Run I Initial).
- lookup_merge_table_body Lookup(Yh guestFn_htab_set). exact(Write _ _ _ Site Run Initial).
Qed.
Theorem YbkM p s:P(Yl start) ->
reached union_body start p s ->YbkH p=true ->P(Yl s).
Proof.
assert(Subs:forall f,YbkK f=true ->YbkJ f=true).
{ intros f H;apply bool_decide_spec in H as[->| ->];vm_compute;reflexivity. }
apply(YbkF YbkH YbkK YbkJ union_body start P
(proj1 union_local_checked)Subs Code YbkL p s eq_refl).
Qed.
Theorem YbkN t v:evaluate(union_body,start)=(Some(panSem.Return v),t) ->
P(Yl start)->P(Yl t).
Proof.
intros Run Initial;exact(YLm union_body start P Code(fun _=>false)
YbkK YbkL ltac:(intros p H;discriminate H)union_body eq_refl
start t _(reached_root _ _)Run I Initial).
Qed.
End Union.
End Qku.

Module Qmu.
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
Import QN QT QU QaD Qaw QQ Qag QcD QaP QaO Qae QbJ QaG QZ QgT Qfl QdT Qdd Qbf QaK Qad.

Open Scope N_scope.
Local Opaque evaluate Yi.

Import QJ Qaf Qbi QcU Qlf QbO QgV Qai QbH QG.

Import QgS QfW Qco Qaa QlC Qml Qmm Qi9 Qdz QcN Qdj QdM Qad QlE Qih Qjn Qac Qdp Qgf QiO QaS QhN QfK QfB.
Import alignment.
Import Qmj Qib Qdo QlV Qms QeT Qg0.

Import Qku QlO.



Local Abbreviation union_body:= (Yh guestFn_htab_union_into).
Local Abbreviation setter:= (Yh guestFn_htab_set).


Section Union.
Context {F:Type} (start:state 64 F) (tab:word 64).
Hypothesis M:mapped start.
Hypothesis Base:sourceBase<=w2n tab.
Hypothesis Args:forall s,reached union_body start setter s ->
exists key value,Ya s(strlit "t")tab/\ Ya s(strlit "key")key/\
Ya s(strlit "value")value/\ w2n key+32+7<=w2n tab.






End Union.
End Qmu.
