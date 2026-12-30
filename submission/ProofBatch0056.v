From Candidate Require Import ProofBatch0000 ProofBatch0003 ProofBatch0004 ProofBatch0011 ProofBatch0008 ProofBatch0010 ProofBatch0006 ProofBatch0002 ProofBatch0001 ProofBatch0007 ProofBatch0005 ProofBatch0012 ProofBatch0037 ProofBatch0047 ProofBatch0054 ProofBatch0055 ProofBatch0038 ProofBatch0051 ProofBatch0025 ProofBatch0040 ProofBatch0039 ProofBatch0049 ProofBatch0023 ProofBatch0029 ProofBatch0036 ProofBatch0032 ProofBatch0018 ProofBatch0046 ProofBatch0035 ProofBatch0013 ProofBatch0024 ProofBatch0034 ProofBatch0042 ProofBatch0028 ProofBatch0050 ProofBatch0043 ProofBatch0052 ProofBatch0021 ProofBatch0053 ProofBatch0022 ProofBatch0014 ProofBatch0020 ProofBatch0044 ProofBatch0026 ProofBatch0009 ProofBatch0041 ProofBatch0030 ProofBatch0031 ProofBatch0033 ProofBatch0045.
From Galette Require Base Classical.
From Galette.HOL.src.n_bit Require words alignment.
From Galette.HOL.src.n_bit.words Require lemmas.
From Galette.HOL.src.finite_maps Require finite_map alist.
From Galette.HOL.src.string Require string.
From Galette.cakeml.basis.pure Require mlstring.
From Galette.cakeml.compiler.encoders.asm Require asm.
From Galette.cakeml.pancake Require panLang.
From Galette.cakeml.pancake.semantics Require panSem panProps.
From InitE.Guest Require Ast.
From InitE.InitE Require Parameters SourceSemantics.
From Galette.HOL.src.list.src.list Require extra.
From Galette.cakeml.semantics.ffi Require ffi.
From Galette.HOL.src.coretypes Require option.
Module QabR.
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
Import QT QU QN Qaw Qat QaE Qxa QnU QeP QQ QbM Ql2 QgQ QY Qak.
Open Scope N_scope.
Local Opaque evaluate Yh.
Import Qae Qg1 QZ Qad QaG QaL QaY Qay Qak QaC QN QT QgA Qos Qa5 Qbc Qa0 Qap Qi6 Qbb Qmk Qgy QnU QdO QlC QiO Qnl Qvk Qeo Qef QaH QxB Qph Qy3 Qdi QPu QLC QuW QdI QcQ Qou Qac QSs QRW QSF Qv2 QSG QyO QLR.
Import Parameters.
Import Qgj QeW Qs6 QPK QgZ QSp Qx4 Qfh QTa Qs1 QSH Qa3.
Import alignment.
Import Qas QTI QaI Ql5 Qfh QTB QgH QaA Qa9 QcQ QQL QJC QK3 Qk0 QT6 QTQ QTC Qs1 QTp Qy5 QCG Qkt QIE QjQ QZV QZQ QLU Q2e Qvk Qab4 QKb QXt Qab5 Qab6 Qab7 QUi Qab8 Qab9 Qaq QaDw QabQ.
Theorem Yd6s {F}(s t:state 64 F)r count frontier live nl rest n p d ret:let a:=table_arrays_at r in let tab:=Yx r in let ks:=array_keys a in let ns:=array_nodes a in let ord:=array_order a in
let size:=Yau r in let stride:=table_stride r in let cap:=YcX a in let ni:=YRz frontier rest in let next:=YRP frontier rest in
sourceBase<=w2n tab ->aligned 3 ns ->YdI s tab ks ns ord count size stride cap ->Ydh s tab(YrQ rest)frontier cap stride ->Yvf s tab ns frontier(fun j=>live j \/j=nl)rest ->w2n frontier<=cap ->w2n next<=cap+1 ->live n ->w2n ni<=cap ->w2n nl<=cap ->w2n n<=cap ->w2n p<=cap ->mapped s ->Ya s(strlit "t")tab ->Ya s(strlit "d")d ->Ya s(strlit "nl")nl ->Ya s(strlit "n")n ->Ya s(strlit "p")p ->evaluate(Yox,s)=(Some(panSem.Return ret),t) ->forall base bytes cell,YnJ base bytes tab ks ns ord cap stride ->YB base bytes cell ->memory t cell=memory s cell.
Proof.
intros a tab ks ns ord size stride cap ni next Low Al Layout Head Pool Max Max' Ln BI BL BN BP M T Bit L N P Run;pose proof(proj1 M)as Code.
change Yox with(DecCall(strlit "ni")One(strlit "htab_new_internal")[Var Local(strlit "t");Var Local(strlit "d")]YuB)in Run.
destruct(Ybb _ _ _ _ _ _ _ _ Run)as(vs&pc&ls&sh&id&z&fin&Args&Look&Call&Tail& ->).
cbn[extra.OPT_MMAP eval]in Args;rewrite T,Bit in Args;injection Args as<-.
assert(Fn:FLOOKUP Yh(strlit "htab_new_internal")=Some([(strlit "t",One);(strlit "bit",One)],(Yi guestFn_htab_new_internal,One)))by(vm_compute;reflexivity).
unfold lookup_code in Look;rewrite Code,Fn in Look;destruct(_&&_)%bool in Look;[injection Look as<- <- <-|discriminate Look].
lazymatch type of Call with evaluate(_,?st)=_=>set(entry:=st)in*end.
destruct(Yd6N entry z r count frontier live nl rest d id Low Al Layout Head(Yd5h s entry _ _ _ _ _ eq_refl eq_refl Pool)Max M eq_refl eq_refl Call)as(-> &Lay&H&New).
lazymatch type of Tail with evaluate(_,?st)=_=>set(pre:=st)in*end.
assert(PoolPre:Yvf pre tab ns next(Ykb live ni nl)(tl rest))by(exact(Yd5h z pre _ _ _ _ _ eq_refl eq_refl New)).
assert(Tp:Ya pre(strlit "t")tab)by(apply Yat;[discriminate|exact T]).
assert(Ip:Ya pre(strlit "ni")ni)by(apply YaS).
assert(Lp:Ya pre(strlit "nl")nl)by(apply Yat;[discriminate|exact L]).
assert(Np:Ya pre(strlit "n")n)by(apply Yat;[discriminate|exact N]).
assert(Pp:Ya pre(strlit "p")p)by(apply Yat;[discriminate|exact P]).
intros base bytes cell Apart Own.
transitivity(memory pre cell).
- pose proof Lay as(R&_&_&_&_&_&_&_&Ns&_).
assert(Read:eval pre(YeB 40)=Some(ValWord ns))by(exact(Ydj pre tab 40 ns Tp(proj1 Ns)(proj2 Ns))).
destruct Apart as(HT&_&NS&_);destruct Own as(Lo&Hi);unfold YV in HT,NS.
assert(Root:cell<>(tab+n2w 56)%w).
{ intro Eq;apply(f_equal w2n)in Eq;change(Yl5 tab ns ord cap)in R;destruct R as(HR&_);rewrite Yq in Eq by(pose proof(w2n_lt ns);lia);lia. }
assert(Area:QCg.YvI cell ns((cap+1)*32))by(unfold QCg.YvI;lia).
exact(Ybji pre fin tab ns ord cap ni nl n p ret cell R Root Area BI BL BN BP Tp Read Ip Lp Np Pp Tail).
- change(memory z cell=memory entry cell);destruct rest as[|j tail].
+exact(Yd6q entry z r count frontier d _ Layout Head Max M eq_refl eq_refl Call base bytes cell Apart Own).
+exact(Yd6r entry z r count frontier j tail(fun j=>live j \/j=nl)d _ Low Al Layout Head(Yd5h s entry _ _ _ _ _ eq_refl eq_refl Pool)Max M eq_refl eq_refl Call base bytes cell Apart Own).
Qed.
End QabR.
Module QabS.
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
Import QT QU QN Qaw Qat QaE Qxa QnU QeP QQ QbM Ql2 QgQ QY Qak.
Open Scope N_scope.
Local Opaque evaluate Yh.
Import Qae Qg1 QZ Qad QaG QaL QaY Qay Qak QaC QN QT QgA Qos Qa5 Qbc Qa0 Qap Qi6 Qbb Qmk Qgy QnU QdO QlC QiO Qnl Qvk Qeo Qef QaH QxB Qph Qy3 Qdi QPu QLC QuW QdI QcQ Qou Qac QSs QRW QSF Qv2 QSG QyO QLR.
Import Parameters.
Import Qgj QeW Qs6 QPK QgZ QSp Qx4 Qfh QTa Qs1 QSH Qa3.
Import alignment.
Import Qas QTI QaI Ql5 Qfh QTB QgH QaA Qa9 QcQ QQL QJC QK3 Qk0 QT6 QTQ QTC Qs1 QTp Qy5 QCG Qkt QIE QjQ QZV QZQ QLU Q2e Qvk Qab4 QKb QXt QUi QabA QabB Qab5 Qaq QabP QabR.
Theorem Yd6t {F}(s t:state 64 F)r pos frontier live tag i rest root n p d value ret:let a:=table_arrays_at r in let ns:=array_nodes a in let tab:=Yx r in let size:=Yau r in let ord:=array_order a in
let cap:=YcX a in let ni:=YRz frontier rest in
sourceBase<=w2n tab ->aligned 3 ns ->0<w2n pos ->Yrl s r pos frontier live tag(i::rest)root ->live n ->insertion_parent live tag(Yli s ns)root d p n ->w2n d<w2n(tag n) ->mapped s ->Ya s(strlit "t")tab ->Ya s(strlit "d")d ->FLOOKUP(locals s)(strlit "value")=Some(Val value) ->Ya s(strlit "n")n ->Ya s(strlit "p")p ->evaluate(YjH,s)=(Some(panSem.Return ret),t) ->forall base bytes cell,YnJ base bytes tab(array_keys a)ns ord cap(table_stride r) ->YB base bytes cell ->memory t cell=memory s cell.
Proof.
intros a ns tab size ord cap ni Low Al Pos Row Sub Path Cut M T D V N P Run.
destruct(Yd6I s t r pos frontier live tag i rest root n p d value ret Low Al Pos Row Sub Path Cut M T D V N P Run)as(Journal&Balance&NewMax).
destruct Row as(Lay&Head&Pool&Bal&Nx&Bound&Linked&_).
pose proof Pool as(_&_&All&_);inversion All as[|? ? [Ix _]Others];subst.
change(0<w2n frontier<=cap)in Nx.
assert(Room:w2n pos<cap)by(unfold YtN in Bal;assert(E:(w2n pos=?0)=false)by(apply N.eqb_neq;lia);rewrite E in Bal;lia).
assert(BI:w2n ni<=cap)by(destruct rest as[|j tail];[exact(proj2 Nx)|inversion Others as[|? ? [J _]_];subst;unfold ni,YRz;lia]).
assert(BN:w2n n<=cap)by(pose proof(Bound _ Sub);lia).
assert(BP:w2n p<=cap)by(destruct Path as[(-> &_)|(Alive&_)];[apply N.le_0_l|pose proof(Bound _ Alive);lia]).
change YjH with(DecCall(strlit "nl")One(strlit "htab_new_leaf")[Var Local(strlit "t");Var Local(strlit "key");Var Local(strlit "value")]Yox)in Run.
destruct(Ybb _ _ _ _ _ _ _ _ Run)as(vs&pc&ls&sh&id&z&fin&Args&Look&Call&Tail& ->).
cbn[extra.OPT_MMAP eval]in Args;rewrite T,V in Args;destruct(FLOOKUP(locals s)(strlit "key"));[injection Args as<-|discriminate Args].
assert(Fn:FLOOKUP Yh(strlit "htab_new_leaf")=Some([(strlit "t",One);(strlit "key",One);(strlit "value",One)],(Yi guestFn_htab_new_leaf,One)))by(vm_compute;reflexivity).
unfold lookup_code in Look;rewrite(proj1 M),Fn in Look;destruct(_&&_)%bool in Look;[injection Look as<- <- <-|discriminate Look].
lazymatch type of Call with evaluate(_,?st)=_=>set(entry:=st)in*end.
destruct(Yd6P entry z r pos frontier i rest live value id Low Al Lay Head(Yd5h s entry _ _ _ _ _ eq_refl eq_refl Pool)(proj2 Nx)Room M eq_refl eq_refl Call)as(-> &G&Lz&Hz&Pz).
lazymatch type of Tail with evaluate(_,?st)=_=>set(pre:=st)in*end.
assert(PoolPre:Yvf pre tab ns frontier(fun j=>live j \/j=i)rest)by(exact(Yd5h z pre _ _ _ _ _ eq_refl eq_refl Pz)).
assert(Mp:mapped pre)by(exact(YQ _ entry _ _ Call M)).
assert(Tp:Ya pre(strlit "t")tab)by(apply Yat;[discriminate|exact T]).
assert(Dp:Ya pre(strlit "d")d)by(apply Yat;[discriminate|exact D]).
assert(Ip:Ya pre(strlit "nl")i)by(apply YaS).
assert(Np:Ya pre(strlit "n")n)by(apply Yat;[discriminate|exact N]).
assert(Pp:Ya pre(strlit "p")p)by(apply Yat;[discriminate|exact P]).
change(w2n(YRP frontier rest)<=cap)in NewMax.
assert(Fit:w2n(YRP frontier rest)<=cap+1)by lia.
assert(IL:w2n i<=cap)by lia.
intros base bytes cell Apart Own;transitivity(memory pre cell).
- exact(Yd6s pre fin r(pos+n2w 1)%w frontier live i rest n p d ret Low Al Lz Hz PoolPre(proj2 Nx)Fit Sub BI IL BN BP Mp Tp Dp Ip Np Pp Tail base bytes cell Apart Own).
- change(memory z cell=memory entry cell).
assert(Nz:i<>n2w 0)by(intro E;rewrite E in Ix;change(0<0<w2n frontier)in Ix;lia).
exact(Yd6p entry z tab i frontier size(table_stride r)(array_keys a)ns ord pos cap value _ M eq_refl eq_refl Head Nz IL Room Lay Call base bytes cell Apart Own).
Qed.
End QabS.
Module QabT.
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
Import QT QU QN Qaw Qat QaE Qxa QnU QeP QQ QbM Ql2 QgQ QY Qak QfF.
Open Scope N_scope.
Local Opaque evaluate Yh.
Import Qae Qg1 QZ Qad QaG QaL QaY Qay Qak QaC QN QT QgA Qos Qa5 Qbc Qa0 Qap QdI Qi6 Qbb Qmk Qgy QnU QdO QlC QiO Qnl Qvk Qeo Qef QaH QxB Qph Qy3 Qec.
Import Q1a Qx4 Q3n QJC Q27 QjQ QgZ Qjl Q4t QK3 Q4f Q56 Qy5 Q57 Q7N Q3w Q8j Qx0 Qs6 Qdi QaBS Q7l QLU Q2e Qmc QZV QZQ.
Import alignment.
Import Parameters.
Import Q6n.
Import QaBo Q58 Qlu Q8R QwP Qac QAQ QOB QZv Q4I QaCd QaCM QKb QaBs Qlm Q3d.
Import alignment.
Import Parameters.
Import QIE QabM Qab5 QCD Qas Qa3 QabS Qaq.
Theorem Yd6u {F}(s t:state 64 F)r pos frontier live tag i rest root d value key side leaf ret:let a:=table_arrays_at r in let ns:=array_nodes a in let tab:=Yx r in let size:=Yau r in let ord:=array_order a in
let cap:=YcX a in let ni:=YRz frontier rest in let bits:=(n2w size*n2w 8)%w in let stored:=fun j=>slot_address(array_keys a)j(table_stride r)in
sourceBase<=w2n tab ->aligned 3 ns ->0<w2n pos ->Yrl s r pos frontier live tag(i::rest)root ->YzT tab ord cap key size ->w2n key+size<=dimword 64 ->mapped s ->Ya s(strlit "t")tab ->Ya s(strlit "d")d ->FLOOKUP(locals s)(strlit "value")=Some(Val value) ->Ya s(strlit "key")key ->w2n d<w2n bits ->tag leaf=bits ->YcU s key d=Some side ->YcU s(stored leaf)d=Some(negb side) ->(forall q,w2n q<w2n d ->YcU s key q=YcU s(stored leaf)q) ->lookup_path(Yt0 s ns key tag)(fun j=>j=n2w 0 \/tag j=bits)root leaf ->evaluate(YE1 YjH,s)=(Some(panSem.Return ret),t) ->forall base bytes cell,YnJ base bytes tab(array_keys a)ns ord cap(table_stride r) ->YB base bytes cell ->memory t cell=memory s cell.
Proof.
intros a ns tab size ord cap ni bits stored Low Al Pos Row Above SR M T D V Key Cut Leaf Query Opp Earlier Path Run.
pose proof Row as(Lay&Head&Pool&Bal&Nx&Before& (Index&_) &Parts&Prefix).
change(YKo s ns live tag stored(n2w(size*8)))in Parts;change(YPd s ns live tag stored(n2w(size*8)))in Prefix;rewrite<-word_mul_n2w in Parts,Prefix;fold bits in Parts,Prefix.
pose proof Index as((Lo&NR&OR) &_&_&_& [ND NV] &_& [RD RV] & (Tree&Top&_) &_).
assert(NZ:forall j,live j ->j<>n2w 0)by(intros j L Eq;specialize(Before j L);rewrite Eq in Before;change(0<0<w2n frontier)in Before;lia).
destruct(YbaN s t YjH ns root bits live tag d key stored leaf ret NZ Tree Top D Cut Key Leaf Parts ltac:(rewrite Query,Opp;destruct side;discriminate)Path(Ydj s tab 40 ns T ND NV)(Ydj s tab 56 root T RD RV)Run)as(u&fin& (n&p&I&L&P&Par&Strict&Located) &Fr&Loc&Tail&Final).
assert(Tu:Ya u(strlit "t")tab)by(unfold Ya;rewrite(Loc(strlit "t")eq_refl ltac:(discriminate)ltac:(discriminate)ltac:(discriminate));exact T).
assert(Du:Ya u(strlit "d")d)by(unfold Ya;rewrite(Loc(strlit "d")eq_refl ltac:(discriminate)ltac:(discriminate)ltac:(discriminate));exact D).
assert(Vu:FLOOKUP(locals u)(strlit "value")=Some(Val value))by(rewrite(Loc(strlit "value")eq_refl ltac:(discriminate)ltac:(discriminate)ltac:(discriminate));exact V).
assert(Ku:Ya u(strlit "key")key)by(unfold Ya;rewrite(Loc(strlit "key")eq_refl ltac:(discriminate)ltac:(discriminate)ltac:(discriminate));exact Key).
assert(Facts:YCv s ns bits live tag stored n leaf d side).
{ split;[exact Located|split;[exact Leaf|split;[exact Parts|split;[exact Prefix|]]]].
intros x X Desc;rewrite(Prefix n x leaf L X Leaf Desc Located d Strict);exact Opp. }
assert(Ru:Yrl u r pos frontier live tag(i::rest)root).
{ apply(YJC s u);[exact(f_equal(@memory 64 F)Fr)|exact(f_equal(@memaddrs 64 F)Fr)|exact(f_equal(@be 64 F)Fr)|exact Row]. }
assert(Fu:YCv u ns bits live tag stored n leaf d side)by(change(YCv(Yl u)ns bits live tag stored n leaf d side);rewrite Fr;exact Facts).
assert(Ju:insertion_parent live tag(Yli u ns)root d p n)by(change(insertion_parent live tag(Yli(Yl u)ns)root d p n);rewrite Fr;exact Par).
assert(Qu:YcU u key d=Some side)by(change(YcU(Yl u)key d=Some side);rewrite Fr;exact Query).
assert(Eu:forall q,w2n q<w2n d ->YcU u key q=YcU u(stored leaf)q)by(change(forall q,w2n q<w2n d ->YcU(Yl u)key q=YcU(Yl u)(stored leaf)q);rewrite Fr;exact Earlier).
assert(Mu:mapped u)by(change(mapped(Yl u));rewrite Fr;exact M).
intros base bytes cell Apart Own.
rewrite<-(f_equal(@memory 64 F)Final:memory fin=memory t).
transitivity(memory u cell);[exact(Yd6t u fin r pos frontier live tag i rest root n p d value ret Low Al Pos Ru L Ju Strict Mu Tu Du Vu I P Tail base bytes cell Apart Own)|].
now rewrite(f_equal(@memory 64 F)Fr:memory u=memory s).
Qed.
End QabT.
Module QabU.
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
Import QT QU QN Qaw Qat QaE Qxa QnU QeP QQ QbM Ql2 QgQ QY Qak QfF.
Open Scope N_scope.
Local Opaque evaluate Yh.
Import Qae Qg1 QZ Qad QaG QaL QaY Qay Qak QaC QN QT QgA Qos Qa5 Qbc Qa0 Qap QdI Qi6 Qbb Qmk Qgy QnU QdO QlC QiO Qnl Qvk Qeo Qef QaH QxB Qph Qy3 Qec.
Import Q1a Qx4 Q3n QJC Q27 QjQ QgZ Qjl Q4t QK3 Q4f Q56 Qy5 Q57 Q7N Q3w Q8j Qx0 Qs6 Qdi QaBS Q7l QLU Q2e Qmc QZV QZQ.
Import alignment.
Import Parameters.
Import Q6n.
Import QaBo Q58 Qlu Q8R QwP QAQ QOB QZv Q4I QKb Qlm QaC8 QaCF QJk QMB Qac QaCK QaCe Q3d Qdy Qab5 QIE QabO QCD Qas Qa3 QabT Qkt Qaq.
Theorem Yd6v {F}(s t:state 64 F)r pos frontier live tag i rest root value key leaf ret:let a:=table_arrays_at r in let nodes:=array_nodes a in let tab:=Yx r in let size:=Yau r in let order:=array_order a in
let cap:=YcX a in let stored:=fun j=>slot_address(array_keys a)j(table_stride r)in let bits:=(n2w size*n2w 8)%w in
sourceBase<=w2n tab ->aligned 3 nodes ->0<w2n pos ->Yrl s r pos frontier live tag(i::rest)root ->YzT tab order cap key size ->w2n key+size<=dimword 64 ->mapped s ->Ya s(strlit "t")tab ->FLOOKUP(locals s)(strlit "value")=Some(Val value) ->Ya s(strlit "key")key ->Ya s(strlit "klen")(n2w size) ->YkF size ->Ya s(strlit "leaf")leaf ->live leaf ->tag leaf=bits ->eval s Yok=Some(ValWord(stored leaf)) ->lookup_path(Yt0 s nodes key tag)(fun j=>j=n2w 0 \/tag j=bits)root leaf ->evaluate(Yrd,s)=(Some(panSem.Return ret),t) ->forall base bytes cell,YnJ base bytes tab(array_keys a)nodes order cap(table_stride r) ->YB base bytes cell ->memory t cell=memory s cell.
Proof.
intros a nodes tab size order cap stored bits Low Al Pos Row Above SR M T V Key Len Width Leaf Live Tag A Path Run.
destruct(YbbI s t(stored leaf)key size ret M Key A Len Width Run)as[(f&w&fin&Ne&Up&Frame)|(f&g&d&fin&side&Small&Side&Opp&Earlier&New&Frame)].
- lazymatch type of Up with evaluate(_,?st)=_=>set(pre:=st)in Up end.
assert(Ru:Yrl pre r pos frontier live tag(i::rest)root)by(exact(YJC s pre _ _ _ _ _ _ _ eq_refl eq_refl eq_refl Row)).
assert(Tu:Ya pre(strlit "t")tab)by(unfold pre,Ya;cbn[set_clock set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact T).
assert(Iu:Ya pre(strlit "leaf")leaf)by(unfold pre,Ya;cbn[set_clock set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact Leaf).
assert(Vu:eval pre(Var Local(strlit "value"))=Some(Val value))by(unfold pre;cbn[eval set_clock set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact V).
pose proof(proj2(Yd6k pre fin r pos frontier live tag(i::rest)root leaf value ret Ru Live ltac:(rewrite<-word_mul_n2w;exact Tag)Tu Iu Vu Up))as Writes.
intros base bytes cell(HT&KS&NS&OS)Own.
rewrite(f_equal(@memory 64 F)Frame:memory t=memory fin);apply Writes.
intros(b&len&Seg&At);unfold YB in At,Own;unfold YV in HT,KS,NS,OS.
destruct Seg as[(-> & ->)|[(-> & ->)|[(-> & ->)|(-> & ->)]]];unfold tab,nodes,order,cap,a in*;lia.
- lazymatch type of New with evaluate(_,?st)=_=>set(pre:=st)in New end.
assert(Ru:Yrl pre r pos frontier live tag(i::rest)root)by(exact(YJC s pre _ _ _ _ _ _ _ eq_refl eq_refl eq_refl Row)).
assert(Cut:w2n d<w2n bits)by(unfold bits;rewrite word_mul_n2w,w2n_n2w,N.mod_small;[exact Small|destruct Width as[[->|[->|[->| ->]]]| ->];reflexivity]).
assert(Tu:Ya pre(strlit "t")tab)by(unfold pre,Ya;cbn[set_clock set_var set_locals locals];rewrite !FLOOKUP_UPDATE;exact T).
assert(Ku:Ya pre(strlit "key")key)by(unfold pre,Ya;cbn[set_clock set_var set_locals locals];rewrite !FLOOKUP_UPDATE;exact Key).
assert(Vu:FLOOKUP(locals pre)(strlit "value")=Some(Val value))by(unfold pre;cbn[set_clock set_var set_locals locals];rewrite !FLOOKUP_UPDATE;exact V).
assert(Du:Ya pre(strlit "d")d)by apply YaS.
intros base bytes cell Apart Own;rewrite(f_equal(@memory 64 F)Frame:memory t=memory fin).
exact(Yd6u pre fin r pos frontier live tag i rest root d value key side leaf ret Low Al Pos Ru Above SR M Tu Du Vu Ku Cut Tag Side Opp Earlier Path New base bytes cell Apart Own).
Qed.
End QabU.
Module QabV.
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
Import QT QU QN Qaw Qat QaE Qxa QnU QeP QQ QbM Ql2 QgQ QY Qak QfF.
Open Scope N_scope.
Local Opaque evaluate Yh.
Import Qae Qg1 QZ Qad QaG QaL QaY Qay Qak QaC QN QT QgA Qos Qa5 Qbc Qa0 Qap QdI Qi6 Qbb Qmk Qgy QnU QdO QlC QiO Qnl Qvk Qeo Qef QaH QxB Qph Qy3 Qec.
Import Q1a Qx4 Q3n QJC Q27 QjQ QgZ Qjl Q4t QK3 Q4f Q56 Qy5 Q57 Q7N Q3w Q8j Qx0 Qs6 Qdi QaBS Q7l QLU Q2e Qmc QZV QZQ.
Import alignment.
Import Parameters.
Import Q6n.
Import QaBo Q58 Qlu Q8R QwP QAQ QOB QZv Q4I QKb Qlm QaC8 QaCF QJk QMB Qac QaCK QaCL QRf Qou QuW Qef Q4Y QaCf Q3d Qdy QIE Qab5 QCD Qas Qa3 QabU Qaq.
Theorem Yd6w {F}(s t:state 64 F)r pos frontier live tag i rest root value key ret:let a:=table_arrays_at r in let nodes:=array_nodes a in let tab:=Yx r in let size:=Yau r in let order:=array_order a in
let cap:=YcX a in let keys:=array_keys a in let stride:=table_stride r in let stored:=fun j=>slot_address keys j stride in
sourceBase<=w2n tab ->aligned 3 nodes ->0<w2n pos ->Yrl s r pos frontier live tag(i::rest)root ->YzT tab order cap key size ->w2n key+size<=dimword 64 ->mapped s ->Ya s(strlit "t")tab ->FLOOKUP(locals s)(strlit "value")=Some(Val value) ->Ya s(strlit "key")key ->YkF size ->evaluate(Yi guestFn_htab_set,s)=(Some(panSem.Return ret),t) ->forall base bytes cell,YnJ base bytes tab keys nodes order cap stride ->YB base bytes cell ->memory t cell=memory s cell.
Proof.
intros a nodes tab size order cap keys stride stored Low Al Pos Row Above SR M T V K Width Run.
pose proof Row as(Lay&Head&Pool&Bal&Nx&Before& (Index&_) &Parts&Prefix).
pose proof Index as(R&_&Len&_&Ns&_&Root& (Tree&Top&_) &_).
pose proof Lay as(_&_&_&_&_&_&Str&Ks&_).
destruct(returned_decl _ _ _ _ _ _ _ Run)as(len&last1&Read&R1& ->).
change(eval s(YeB 0)=Some len)in Read;rewrite(Ydj _ _ _ _ T(proj1 Len) (proj2 Len))in Read;injection Read as<-.
destruct(returned_decl _ _ _ _ _ _ _ R1)as(str&last2&ReadS&R2& ->).
assert(T1:Ya(set_var(strlit "klen")(ValWord(n2w size))s)(strlit "t")tab)by(apply Yat;[discriminate|exact T]).
change(eval(set_var(strlit "klen")(ValWord(n2w size))s)(YeB 8)=Some str)in ReadS.
rewrite(Ydj _ _ _ _ T1(proj1 Str)(proj2 Str))in ReadS;injection ReadS as<-.
lazymatch type of R2 with evaluate(_,?st)=_=>set(before:=st)in*end.
assert(Tb:Ya before(strlit "t")tab)by(unfold before,Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;exact T).
destruct(Ybb _ _ _ _ _ _ _ _ R2)as(vs&b&ls&rt&val&z&u&A&L&Call&Tail& ->);clear Run R1 R2.
assert(Kb:Ya before(strlit "key")key)by(unfold before,Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;exact K).
cbn[extra.OPT_MMAP eval]in A;rewrite Tb,Kb in A;injection A as<-.
assert(Fn:FLOOKUP Yh(strlit "htab_find_leaf")=Some([(strlit "t",One);(strlit "key",One)],(Yi guestFn_htab_find_leaf,One)))by(vm_compute;reflexivity).
unfold lookup_code in L;change(code before)with(code s)in L;rewrite(proj1 M),Fn in L;destruct(_&&_)%bool in L;[|discriminate L].
injection L as B LS RT;subst b ls rt.
lazymatch type of Call with evaluate(_,?st)=_=>set(entry:=st)in*end.
destruct(YbbQ entry z tab(n2w size)nodes root live tag key val eq_refl eq_refl Len Ns Root Tree Top Call)as(leaf& -> &Valid&Path).
destruct(YbXL entry z tab(n2w size)nodes root live tag _ eq_refl Len Ns Root Tree Top Call)as(other&Eq&_&Terminal);injection Eq as<-.
assert(NZ:leaf<>n2w 0)by(intro Eq;pose proof(Before leaf Valid)as B;rewrite Eq in B;change(0<0<w2n frontier)in B;lia).
destruct Terminal as[Zero|Tag];[contradiction|].
pose proof(YyQ entry z _(proj1 M)Call)as Frame.
destruct(returned_decl _ _ _ _ _ _ _ Tail)as(keyptr&last&KR&End& ->).
lazymatch type of KR with eval ?q _=_=>set(lookup_end:=q)in*end.
assert(Tl:Ya lookup_end(strlit "t")tab)by(unfold lookup_end,before,Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;exact T).
assert(KSlot:Yan lookup_end tab 32 keys)by(change(Yan(Yl z)tab 32 keys);rewrite Frame;exact Ks).
change(eval lookup_end(YeB 32)=Some keyptr)in KR;rewrite(Ydj _ _ _ _ Tl(proj1 KSlot)(proj2 KSlot))in KR;injection KR as<-.
lazymatch type of End with evaluate(_,?st)=_=>set(st0:=st)in*end.
assert(F0:Yl st0=Yl s)by exact Frame.
assert(L:Ya st0(strlit "leaf")leaf)by(unfold st0,lookup_end,Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;reflexivity).
change(evaluate(Seq(If Yms YrL panLang.Skip)Yrd,st0)=(Some(panSem.Return ret),last))in End.
rewrite evaluate_eqn in End;cbn[evaluate_body]in End;rewrite fix_clock_evaluate,(evaluate_eqn(If _ _ _))in End;cbn[evaluate_body]in End.
assert(Z:eval st0 Yms=Some(ValWord(n2w 0))).
{ cbn[Yms eval];rewrite L;cbn[ValWord word_cmp];destruct(bool_decide(leaf=n2w 0))eqn:Q;[apply bool_decide_spec in Q;contradiction|reflexivity]. }
rewrite Z in End;change(negb(bool_decide((n2w 0:word 64)=n2w 0)))with false in End.
rewrite(evaluate_eqn panLang.Skip)in End;cbn[evaluate_body]in End.
assert(Adr:eval st0 Yok=Some(ValWord(stored leaf))).
{ unfold Yok,st0,lookup_end,before;cbn[eval extra.OPT_MMAP set_var set_locals locals];rewrite !FLOOKUP_UPDATE.
change(Some(ValWord(keys+(leaf*n2w stride+n2w 0))%w)=Some(ValWord(slot_address keys leaf stride))).
unfold slot_address,byte_offset;rewrite(proj1 WORD_ADD_0),<-(n2w_w2n leaf)at 1;rewrite word_mul_n2w;reflexivity. }
intros base bytes cell Apart Own;change(memory last cell=memory s cell);rewrite<-(f_equal(@memory 64 F)F0:memory st0=memory s).
refine(Yd6v st0 last r pos frontier live tag i rest root value key leaf ret _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ base bytes cell Apart Own).
- exact Low.
- exact Al.
- exact Pos.
- apply(YJC s st0);[exact(f_equal(@memory 64 F)F0)|exact(f_equal(@memaddrs 64 F)F0)|exact(f_equal(@be 64 F)F0)|exact Row].
- exact Above.
- exact SR.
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
- change(lookup_path(Yt0(Yl st0)nodes key tag)(fun j=>j=n2w 0 \/tag j=(n2w size*n2w 8)%w)root leaf);rewrite F0;exact Path.
- exact End.
Qed.
End QabV.
Module QabW.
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
Import QT QU QN Qaw Qat QaE Qxa QnU QeP QQ QbM Ql2 QgQ QY Qak.
Open Scope N_scope.
Local Opaque evaluate Yh.
Import Qae Qg1 QZ Qad QaG QaL QaY Qay Qak QaC QN QT QgA Qos Qa5 Qbc Qa0 Qap Qi6 Qbb Qmk Qgy QnU QdO QlC QiO Qnl Qvk Qeo Qef QaH QxB Qph Qy3 Qdi QPu QLC QuW QdI QcQ Qou Qac Qs6 Qx0 QaCj Qly Qk0 Qaq QaDm QCg.
Lemma Yd6x {F} (s t:state 64 F)tab idx size stride keys nodes order pos cap value ret:mapped s ->Ya s(strlit "t")tab ->FLOOKUP(locals s)(strlit "value")=Some(Val value) ->Ydh s tab(n2w 0)idx cap stride ->w2n idx<=cap ->w2n pos<cap ->YdI s tab keys nodes order pos size stride cap ->evaluate(YrL,s)=(Some(panSem.Return ret),t) ->forall base bytes cell,YnJ base bytes tab keys nodes order cap stride ->YB base bytes cell ->memory t cell=memory s cell.
Proof.
intros M T V Head Ix Bound Layout Run.
destruct(Ybb _ _ _ _ _ _ _ _ Run)as(vs&b&ls&rt&val&z&u&A&L&Call&Tail& ->).
cbn[extra.OPT_MMAP eval]in A;rewrite T,V in A;destruct(FLOOKUP(locals s)(strlit "key"));[injection A as<-|discriminate].
assert(Fn:FLOOKUP Yh(strlit "htab_new_leaf")=Some([(strlit "t",One);(strlit "key",One);(strlit "value",One)],(Yi guestFn_htab_new_leaf,One)))by(vm_compute;reflexivity).
unfold lookup_code in L.
rewrite(proj1 M),Fn in L.
destruct(_&&_)%bool in L;[|discriminate L].
injection L as B LS RT;subst b ls rt.
lazymatch type of Call with evaluate(_,?st)=_=>set(entry:=st)in*end.
destruct(Y5F entry z tab idx size stride keys nodes order pos cap value val M eq_refl eq_refl Head Ix Bound Layout Call)as(Id&G&H&Lay).
subst val;lazymatch type of Tail with evaluate(_,?st)=_=>set(pre:=st)in*end.
assert(Tp:Ya pre(strlit "t")tab)by(apply Yat;[discriminate|exact T]).
destruct(YcO _ _ _ _ _ _ Tail)as(post&Put&End).
destruct(YbK pre post _(Var Local(strlit "nl"))_ _(Ybe pre _ _(n2w 56)Tp) (YaS _ _ _)Put)as(_&_&Else).
rewrite evaluate_eqn in End;cbn[evaluate_body eval]in End;destruct(_<=?_)in End;[injection End as<- <-|discriminate].
intros base bytes cell(HT&KS&NS&OS) (Lo&Hi).
unfold YV in HT,KS,NS,OS;pose proof Layout as((HR&NR&OR) &KL&KR&Pos&Width&_).
assert(Header:forall off,off<88 ->cell<>(tab+n2w off)%w).
{ intros off Small Eq;apply(f_equal w2n)in Eq;rewrite Yq in Eq by(pose proof(w2n_lt nodes);lia);lia. }
change(memory post cell=memory s cell);rewrite Else by(apply Header;lia).
apply(YbjO entry z tab idx size stride keys nodes order pos cap value _ M eq_refl eq_refl Head Ix Bound Layout Call cell).
- destruct KS as[K|K];[left;lia|right];pose proof(N.mul_le_mono_r _ _ stride Ix);rewrite N.mul_add_distr_r,N.mul_1_l in K;lia.
- apply(Ybjg tab nodes order cap idx cell(proj1 Layout)Ix);unfold YvI;lia.
- intro Eq;apply(f_equal w2n)in Eq;rewrite(YMW order pos cap OR Pos)in Eq;lia.
- apply Header;lia.
- apply Header;lia.
Qed.
Theorem Yd6y {F} (s t:state 64 F)tab idx size stride keys nodes order pos cap value ret:mapped s ->Ya s(strlit "t")tab ->FLOOKUP(locals s)(strlit "value")=Some(Val value) ->Yd7 s tab ->Ydh s tab(n2w 0)idx cap stride ->w2n idx<=cap ->w2n pos<cap ->YdI s tab keys nodes order pos size stride cap ->evaluate(Yi guestFn_htab_set,s)=(Some(panSem.Return ret),t) ->forall base bytes cell,YnJ base bytes tab keys nodes order cap stride ->YB base bytes cell ->memory t cell=memory s cell.
Proof.
intros M T V Empty Head Ix Bound Layout Run.
destruct(returned_decl _ _ _ _ _ _ _ Run)as(len&last1&_&R1& ->).
destruct(returned_decl _ _ _ _ _ _ _ R1)as(str&last2&_&R2& ->).
lazymatch type of R2 with evaluate(_,?st)=_=>set(before:=st)in*end.
assert(Tb:Ya before(strlit "t")tab)by(unfold before,Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;exact T).
destruct(Ybb _ _ _ _ _ _ _ _ R2)as(vs&b&ls&rt&val&z&u&A&L&Call&Tail& ->);clear Run R1 R2.
cbn[extra.OPT_MMAP eval]in A;rewrite Tb in A;destruct(FLOOKUP(locals before)(strlit "key"));[injection A as<-|discriminate A].
assert(Fn:FLOOKUP Yh(strlit "htab_find_leaf")=Some([(strlit "t",One);(strlit "key",One)],(Yi guestFn_htab_find_leaf,One)))by(vm_compute;reflexivity).
unfold lookup_code in L;change(code before)with(code s)in L;rewrite(proj1 M),Fn in L;destruct(_&&_)%bool in L;[|discriminate L].
injection L as B LS RT;subst b ls rt.
lazymatch type of Call with evaluate(_,?st)=_=>set(entry:=st)in*end.
pose proof(YaZH entry z tab val eq_refl Empty Call)as ->.
pose proof(YyQ entry z _(proj1 M)Call)as Frame.
assert(Mem:memory z=memory s)by exact(f_equal(@memory 64 F)Frame).
assert(Gl:globals z=globals s)by exact(f_equal(@globals 64 F)Frame).
pose proof(proj1(evaluate_invariants _ _ _ _ Call))as Dom;change(memaddrs z=memaddrs s)in Dom.
destruct(returned_decl _ _ _ _ _ _ _ Tail)as(kptr&fin&_&Branch& ->).
lazymatch type of Branch with evaluate(_,?st)=_=>set(st0:=st)in*end.
assert(T0:Ya st0(strlit "t")tab)by(unfold st0,Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;exact Tb).
assert(V0:FLOOKUP(locals st0)(strlit "value")=Some(Val value))by(unfold st0,before;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;exact V).
assert(Zero:Ya st0(strlit "leaf") (n2w 0))by(unfold st0,Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;reflexivity).
assert(G:eval st0 Yms=Some(ValWord(n2w 1)))by(cbn[Yms eval];rewrite Zero;reflexivity).
lazymatch type of Branch with evaluate(Seq _ ?other,_) =_=>change(evaluate(Seq(If Yms YrL panLang.Skip)other,st0)=(Some(panSem.Return ret),fin))in Branch end.
rewrite evaluate_eqn in Branch;cbn[evaluate_body]in Branch;rewrite fix_clock_evaluate,(evaluate_eqn(If _ _ _))in Branch;cbn[evaluate_body]in Branch;rewrite G in Branch.
change(negb(bool_decide((n2w 1:word 64)=n2w 0)))with true in Branch.
destruct(evaluate(YrL,st0))as[[r|]finish]eqn:R;[injection Branch as -> ->|exact(False_ind _(YaaK st0 finish R))].
assert(Head0:Ydh st0 tab(n2w 0)idx cap stride)by(unfold Ydh,Yj;change(memaddrs st0)with(memaddrs z);change(memory st0)with(memory z);rewrite Dom,Mem;exact Head).
assert(Layout0:YdI st0 tab keys nodes order pos size stride cap)by(change(YdI z tab keys nodes order pos size stride cap);unfold YdI,Yan,Yj;rewrite Dom,Mem;exact Layout).
intros base bytes cell Apart Within;change(memory fin cell=memory s cell);rewrite<-Mem.
exact(Yd6x st0 fin tab idx size stride keys nodes order pos cap value ret(YQ _ entry _ _ Call M)T0 V0 Head0 Ix Bound Layout0 R base bytes cell Apart Within).
Qed.
End QabW.
Module QabX.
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
Import QT QU QN Qaw Qat QaE Qxa QnU QeP QQ QbM Ql2 QgQ QY Qak.
Open Scope N_scope.
Local Opaque evaluate Yh.
Import Qae Qg1 QZ Qad QaG QaL QaY Qay Qak QaC QN QT QgA Qos Qa5 Qbc Qa0 Qap Qi6 Qbb Qmk Qgy QnU QdO QlC QiO Qnl Qvk Qeo Qef QaH QxB Qph Qy3 Qdi QPu QLC QuW QdI QcQ Qou Qac QSs QRW QSF Qv2 QSG QyO QLR.
Import Parameters.
Import Qgj QeW Qs6 QPK QgZ QSp Qx4 Qfh QTa Qs1 QSH Qa3.
Import alignment.
Import Qas QTI QaI Ql5 Qfh QKb QTB QgH QaA Qa9 QcQ QQL QJC QK3 Qk0 QT6 QTQ QTC Qs1 QTp Qy5 QCG Qkt QIE QjQ QWT QWU QCD QUi QabF QCg Qaq.
Theorem Yd6z {F}(s t:state 64 F)r next i rest value ret:let a:=table_arrays_at r in let tab:=Yx r in let ks:=array_keys a in let ns:=array_nodes a in let ord:=array_order a in
let size:=Yau r in let stride:=table_stride r in let cap:=YcX a in
sourceBase<=w2n tab ->aligned 3 ns ->YdI s tab ks ns ord(n2w 0)size stride cap ->Ydh s tab i next cap stride ->Yvf s tab ns next(fun _=>False)(i::rest) ->YtN(n2w 0)next(i::rest) ->w2n next<=cap ->mapped s ->Ya s(strlit "t")tab ->FLOOKUP(locals s)(strlit "value")=Some(Val value) ->evaluate(YrL,s)=(Some(panSem.Return ret),t) ->forall base bytes cell,YnJ base bytes tab ks ns ord cap stride ->YB base bytes cell ->memory t cell=memory s cell.
Proof.
intros a tab ks ns ord size stride cap Low Align Layout Head Pool Bal Max M T V Run.
pose proof Pool as(_&_&All&_);inversion All as[|? ? [Inside _]TailFree];subst.
destruct(Ybb _ _ _ _ _ _ _ _ Run)as(vs&b&ls&rt&val&z&u&A&L&Call&Tail& ->).
cbn[extra.OPT_MMAP eval]in A;rewrite T,V in A;destruct(FLOOKUP(locals s)(strlit "key"));[injection A as<-|discriminate].
assert(Fn:FLOOKUP Yh(strlit "htab_new_leaf")=Some([(strlit "t",One);(strlit "key",One);(strlit "value",One)],(Yi guestFn_htab_new_leaf,One)))by(vm_compute;reflexivity).
unfold lookup_code in L.
rewrite(proj1 M),Fn in L.
destruct(_&&_)%bool in L;[|discriminate L].
injection L as B LS RT;subst b ls rt.
lazymatch type of Call with evaluate(_,?st)=_=>set(entry:=st)in*end.
assert(PoolEn:Yvf entry tab ns next(fun _=>False)(i::rest))by(exact(Yd5h s entry _ _ _ _ _ eq_refl eq_refl Pool)).
destruct(Yd5r entry z r next i rest value val Low Align Layout Head PoolEn Bal Max M eq_refl eq_refl Call)as(Id&G&Lay&H&New&B&Tag&Cell&Back&Parent).
subst val;lazymatch type of Tail with evaluate(_,?st)=_=>set(pre:=st)in*end.
assert(Tp:Ya pre(strlit "t")tab)by(apply Yat;[discriminate|exact T]).
destruct(YcO _ _ _ _ _ _ Tail)as(post&Put&End).
destruct(YbK pre post _(Var Local(strlit "nl"))_ _(Ybe pre _ _(n2w 56)Tp) (YaS _ _ _)Put)as(_&_&Else).
rewrite evaluate_eqn in End;cbn[evaluate_body eval]in End;destruct(_<=?_)in End;[injection End as<- <-|discriminate].
intros base bytes cell(HT&KS&NS&OS) (Lo&Hi).
unfold YV in HT,KS,NS,OS;pose proof Layout as((HR&NR&OR) &KL&KR&Pos&Width&_).
assert(Header:forall off,off<88 ->cell<>(tab+n2w off)%w).
{ intros off Small Eq;apply(f_equal w2n)in Eq;rewrite Yq in Eq by(pose proof(w2n_lt ns);lia);lia. }
change(memory post cell=memory s cell);rewrite Else by(apply Header;lia).
assert(Nz:i<>n2w 0)by(intro E;rewrite E in Inside;change(0<0<w2n next)in Inside;lia).
apply(Yd6T entry z tab i next size stride ks ns ord(n2w 0)cap value _ M eq_refl eq_refl Head Nz ltac:(lia)ltac:(change(0<cap);lia)Layout Call cell).
- destruct KS as[K|K];[left;lia|right];assert(Bd:w2n i*stride<=cap*stride)by(apply N.mul_le_mono_r;lia).
rewrite N.mul_add_distr_r,N.mul_1_l in K;lia.
- apply(Ybjg tab ns ord cap i cell(proj1 Layout)ltac:(lia));unfold YvI;lia.
- intro Eq;apply(f_equal w2n)in Eq;rewrite(YMW ord(n2w 0)cap OR(N.le_0_l _))in Eq;change(w2n(n2w 0:word 64))with 0 in Eq;lia.
- apply Header;lia.
- apply Header;lia.
Qed.
End QabX.
Module QabY.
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
Import QT QU QN Qaw Qat QaE Qxa QnU QeP QQ QbM Ql2 QgQ QY Qak.
Open Scope N_scope.
Local Opaque evaluate Yh.
Import Qae Qg1 QZ Qad QaG QaL QaY Qay Qak QaC QN QT QgA Qos Qa5 Qbc Qa0 Qap Qi6 Qbb Qmk Qgy QnU QdO QlC QiO Qnl Qvk Qeo Qef QaH QxB Qph Qy3 Qdi QPu QLC QuW QdI QcQ Qou Qac QSs QRW QSF Qv2 QSG QyO QLR.
Import Parameters.
Import Qgj QeW Qs6 QPK QgZ QSp Qx4 Qfh QTa Qs1 QSH Qa3.
Import alignment.
Import Qas QTI QaI Ql5 Qfh QKb QTB QgH QaA Qa9 QQL QJC QK3 Qk0 QT6 QTQ QTC Qs1 QTp Qy5 QCG Qkt QIE QjQ QWT QWU QCD QUi QXl QcQ QeW QabX Qaq.
Theorem Yd70 {F}(s t:state 64 F)r next i rest value ret:let a:=table_arrays_at r in let tab:=Yx r in let ks:=array_keys a in let ns:=array_nodes a in let ord:=array_order a in
let size:=Yau r in let stride:=table_stride r in let cap:=YcX a in
sourceBase<=w2n tab ->aligned 3 ns ->YdI s tab ks ns ord(n2w 0)size stride cap ->Ydh s tab i next cap stride ->Yvf s tab ns next(fun _=>False)(i::rest) ->YtN(n2w 0)next(i::rest) ->w2n next<=cap ->mapped s ->Ya s(strlit "t")tab ->FLOOKUP(locals s)(strlit "value")=Some(Val value) ->Yd7 s tab ->evaluate(Yi guestFn_htab_set,s)=(Some(panSem.Return ret),t) ->forall base bytes cell,YnJ base bytes tab ks ns ord cap stride ->YB base bytes cell ->memory t cell=memory s cell.
Proof.
intros a tab ks ns ord size stride cap Low Align Layout Head Pool Bal Max M T V Empty Run.
destruct(returned_decl _ _ _ _ _ _ _ Run)as(len&last1&_&R1& ->).
destruct(returned_decl _ _ _ _ _ _ _ R1)as(str&last2&_&R2& ->).
lazymatch type of R2 with evaluate(_,?st)=_=>set(before:=st)in*end.
assert(Tb:Ya before(strlit "t")tab)by(unfold before,Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;exact T).
destruct(Ybb _ _ _ _ _ _ _ _ R2)as(vs&b&ls&rt&val&z&u&A&L&Call&Tail& ->);clear Run R1 R2.
cbn[extra.OPT_MMAP eval]in A;rewrite Tb in A;destruct(FLOOKUP(locals before)(strlit "key"));[injection A as<-|discriminate A].
assert(Fn:FLOOKUP Yh(strlit "htab_find_leaf")=Some([(strlit "t",One);(strlit "key",One)],(Yi guestFn_htab_find_leaf,One)))by(vm_compute;reflexivity).
unfold lookup_code in L;change(code before)with(code s)in L;rewrite(proj1 M),Fn in L;destruct(_&&_)%bool in L;[|discriminate L].
injection L as B LS RT;subst b ls rt.
lazymatch type of Call with evaluate(_,?st)=_=>set(entry:=st)in*end.
pose proof(YaZH entry z tab val eq_refl Empty Call)as ->.
pose proof(YyQ entry z _(proj1 M)Call)as Frame.
assert(Mem:memory z=memory s)by exact(f_equal(@memory 64 F)Frame).
assert(Gl:globals z=globals s)by exact(f_equal(@globals 64 F)Frame).
pose proof(proj1(evaluate_invariants _ _ _ _ Call))as Dom;change(memaddrs z=memaddrs s)in Dom.
destruct(returned_decl _ _ _ _ _ _ _ Tail)as(kptr&fin&_&Branch& ->).
lazymatch type of Branch with evaluate(_,?st)=_=>set(st0:=st)in*end.
assert(T0:Ya st0(strlit "t")tab)by(unfold st0,Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;exact Tb).
assert(V0:FLOOKUP(locals st0)(strlit "value")=Some(Val value))by(unfold st0,before;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;exact V).
assert(Zero:Ya st0(strlit "leaf") (n2w 0))by(unfold st0,Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;reflexivity).
assert(G:eval st0 Yms=Some(ValWord(n2w 1)))by(cbn[Yms eval];rewrite Zero;reflexivity).
lazymatch type of Branch with evaluate(Seq _ ?other,_) =_=>change(evaluate(Seq(If Yms YrL panLang.Skip)other,st0)=(Some(panSem.Return ret),fin))in Branch end.
rewrite evaluate_eqn in Branch;cbn[evaluate_body]in Branch;rewrite fix_clock_evaluate,(evaluate_eqn(If _ _ _))in Branch;cbn[evaluate_body]in Branch;rewrite G in Branch.
change(negb(bool_decide((n2w 1:word 64)=n2w 0)))with true in Branch.
destruct(evaluate(YrL,st0))as[[res|]finish]eqn:R;[injection Branch as -> ->|exact(False_ind _(YaaK st0 finish R))].
assert(Head0:Ydh st0 tab i next cap stride)by(unfold Ydh,Yj;change(memaddrs st0)with(memaddrs z);change(memory st0)with(memory z);rewrite Dom,Mem;exact Head).
assert(Layout0:YdI st0 tab ks ns ord(n2w 0)size stride cap)by(change(YdI z tab ks ns ord(n2w 0)size stride cap);unfold YdI,Yan,Yj;rewrite Dom,Mem;exact Layout).
assert(Pool0:Yvf st0 tab ns next(fun _=>False)(i::rest))by(exact(Yd5h s st0 _ _ _ _ _ Mem Dom Pool)).
intros base bytes cell Away In;change(memory fin cell=memory s cell);rewrite<-Mem.
exact(Yd6z st0 fin r next i rest value ret Low Align Layout0 Head0 Pool0 Bal Max(YQ _ entry _ _ Call M)T0 V0 R base bytes cell Away In).
Qed.
End QabY.
Module QSl.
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
Import QT QU QN Qaw Qat QaE Qxa QnU QeP QQ QbM Ql2 QgQ QY Qak.
Open Scope N_scope.
Local Opaque evaluate Yh.
Import Qae Qg1 QZ Qad QaG QaL QaY Qay Qak QaC QN QT QgA Qos Qa5 Qbc Qa0 Qap Qi6 Qbb Qmk Qgy QnU QdO QlC QiO Qnl Qvk Qeo Qef QaH QxB Qph Qy3 Qdi QPu QLC QuW QdI QcQ Qou Qac QSs QRW QSF Qv2 QSG QyO QLR.
Import Parameters.
Import Qgj QeW Qs6 QPK QgZ QSp Qx4 Qfh QTa Qs1 QSH Qa3.
Import alignment.
Import Qas QTI QaI Ql5 Qfh QKb QTB QgH QaA Qa9 QQL QJC QK3 Qk0 QT6 QTQ QTC Qs1 QTp Qy5 QCG Qkt QIE QjQ QWT QWU QCD QUi QXl QcQ QeW QXx QXu Qcp Qo0 QabW QabY Qaq.
Theorem Yd71 {F}(s t:state 64 F)hp r value ret:Ybd s hp r ->Yd7 s(Yx r) ->mapped s ->Ya s(strlit "t")(Yx r) ->FLOOKUP(locals s)(strlit "value")=Some(Val value) ->evaluate(Yi guestFn_htab_set,s)=(Some(panSem.Return ret),t) ->forall base bytes cell,let a:=table_arrays_at r in YnJ base bytes(Yx r)(array_keys a)(array_nodes a)(array_order a)(YcX a)(table_stride r) ->YB base bytes cell ->memory t cell=memory s cell.
Proof.
intros(Base&Width&Wide&Min&Ak&An&Ao&End&pos&next&live&slots&Lay&Head&Pool&Bal&Nx&Bound&Shape)Empty M T V Run.
assert(Zero:pos=n2w 0).
{ destruct Shape as[(Z&_)|(_&root&tag&Index&_)];[exact Z|].
destruct Index as(_&_&_&_&_&_& (_&Root) & (_&Top&_) &_);unfold Yd7 in Empty;rewrite Empty in Root;injection Root as Eq;pose proof(Bound _ Top)as B;rewrite<-Eq in B;change(0<0<w2n next)in B;lia. }
subst pos.
intros base bytes cell a Apart Within;destruct slots as[|i rest].
- assert(E:next=n2w 1)by(unfold YtN in Bal;change(w2n next=1)in Bal;rewrite<-(n2w_w2n next),Bal;reflexivity);subst next.
exact(Yd6y s t(Yx r)(n2w 1)(Yau r)(table_stride r)(array_keys a)(array_nodes a)(array_order a)(n2w 0)(YcX a)value ret M T V Empty Head(proj2 Nx)ltac:(change(0<YcX a);unfold a;lia)Lay Run base bytes cell Apart Within).
- assert(Pool':Yvf s(Yx r)(array_nodes(table_arrays_at r))next(fun _=>False)(i::rest)).
{ destruct Pool as(H&U&A&Links);split;[exact H|split;[exact U|split;[|exact Links]]].
eapply Forall_impl;[|exact A];intros j[B _];split;[exact B|tauto]. }
exact(Yd70 s t r next i rest value ret Base An Lay Head Pool' Bal(proj2 Nx)M T V Empty Run base bytes cell Apart Within).
Qed.
End QSl.
Module QVz.
Import QaV Qgs Qai QfD QZ Qha Qg3.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ Qaf QaN Qeu Qag QcG Qe6 Qfk Qc1 Qdq QbN Qbr QdJ QU QaS Qdx Qc4 ProtectedGlobal Qbv Qck Qax.
Open Scope N_scope.
Import Parameters.
Import Qa7 Qbi Qf3 QbC QbE QfC Qay Qam QaZ Qah Qak QQ Qaa Qbz QaT Qda Qfy Qf2 Qdg QeG Qbw QaX QG Qa4 Qae Qad Qao QbL.
Import SourceSemantics.
Import Qab Qaj QcU QeB Qbd QbQ Qd4 QaQ QaH Qdn QZ Qbj QG Qc6 QdQ QeK QcC.
Local Opaque guestAst Yh.
Import Qem.
Import lemmas.
Import Qav QY QU Qaw Qak QZ Qdl Qc9 QcE QfB QaT Qbi QeL QbC Qft Qf8 QdS Qgb Qbj Qab Qam QcV Qah Qhb Qgm Qg6 Qge Qhj QfY Qhl Qg0 Qhn Qhg Qg4 Qho Qhf QgD QgL QeV QfW QgW Qan Qhu Qhw QaM Qhk Qhq Qcn QhE QhA QhB Qgi QaB QhG Qhx QcO Qg9 QdK Qay QhJ Qht Qg7 QgX QgY Qbp Qcf Qd9 Qbz Qfj Qau Qag QhM QbW QeC Qhp Qgz QbT QhY Qb2 QhR Qd7 Qhh QhV Qhc QhX QhZ QhP QeR Qfx Qcq QhL Qdw Qdp Qex Qac Qaz QfA Qff Qa9 Qas Qb7 QeS Qev Qf0 QaD QbA QaW Qdc Qdy Qa3 QfV Qh3 Qb3 Qaq.
Import alignment.
Import Qkt QaI Qbh Ql7 Qfh QaP.
Theorem Yd72 {F}(s t:state 64 F)hp owns prefix r suffix:let members:=prefix++r::suffix in
Yc1 s hp owns members ->List.NoDup(map Yx members) ->memaddrs t=memaddrs s ->be t=be s ->(forall b n a,YnJ b n(Yx r)(array_keys(table_arrays_at r))(array_nodes(table_arrays_at r))(array_order(table_arrays_at r))(YcX(table_arrays_at r))(table_stride r) ->YB b n a ->memory t a=memory s a) ->YYI t hp(Yx r)(Yau r)(table_stride r)(table_arrays_at r) ->Yc1 t hp owns members/\
forall b n a,owns b n ->YB b n a ->memory t a=memory s a.
Proof.
intros members(Items&Pairs)Unique Dom Byte Writes New.
assert(R:List.In r members)by(unfold members;apply in_or_app;right;left;reflexivity).
split.
- split;[|exact Pairs];intros q Q;destruct(Items q Q)as((Base&Width&Wide&Rep) &Apart);split;[|exact Apart].
split;[exact Base|split;[exact Width|split;[exact Wide|]]].
destruct(classical_dec(q=r))as[->|Other];[exact New|].
assert(InRest:List.In q(prefix++suffix)).
{ unfold members in Q;apply in_app_or in Q as[Left|[Eq|Right]];apply in_or_app;auto;congruence. }
assert(Diff:Yx r<>Yx q).
{ intro Eq;unfold members in Unique;rewrite map_app in Unique;cbn[map]in Unique.
apply(List.NoDup_remove_2(map Yx prefix)(map Yx suffix)(Yx r)Unique);rewrite<-map_app,Eq;apply in_map;exact InRest. }
apply(YlA s t hp hp _ _ _(table_lanes q)_ Rep(N.le_refl _)Width eq_refl Dom Byte).
intros b n a Seg Cell;apply(Writes b n a);[exact(proj1(Yfk _ _)(Pairs r q R Q Diff)b n Seg)|exact Cell].
- intros b n a O Cell;apply(Writes b n a);[exact(proj1(Yfk _ _)(proj2(Items r R))b n O)|exact Cell].
Qed.
End QVz.
Module QabZ.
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
Import QT QU QN Qaw Qat QaE Qxa QnU QeP QQ QbM Ql2 QgQ QY Qak QfF.
Open Scope N_scope.
Local Opaque evaluate Yh.
Import Qae Qg1 QZ Qad QaG QaL QaY Qay Qak QaC QN QT QgA Qos Qa5 Qbc Qa0 Qap QdI Qi6 Qbb Qmk Qgy QnU QdO QlC QiO Qnl Qvk Qeo Qef QaH QxB Qph Qy3 Qec.
Import Q1a Qx4 Q3n QJC Q27 QjQ QgZ Qjl Q4t QK3 Q4f Q56 Qy5 Q57 Q7N Q3w Q8j Qx0 Qs6 Qdi QaBS Q7l QLU Q2e Qmc QZV QZQ.
Import alignment.
Import Parameters.
Import Q6n.
Import QaBo Q58 Qlu Q8R QwP Qac QAQ QOB QZv Q4I QaCd QaCM QKb QaBs Qlm Q3d.
Import alignment.
Import Parameters.
Import QIE QabM Qab5 QCD Qas Qa3 QabS Qaq.
Theorem Yd73 {F}(s t:state 64 F)r pos frontier live tag i rest root d value key side leaf ret:let a:=table_arrays_at r in let ns:=array_nodes a in let tab:=Yx r in let size:=Yau r in let ord:=array_order a in
let cap:=YcX a in let ni:=YRz frontier rest in let bits:=(n2w size*n2w 8)%w in let stored:=fun j=>slot_address(array_keys a)j(table_stride r)in
sourceBase<=w2n tab ->aligned 3 ns ->0<w2n pos ->Yrl s r pos frontier live tag(i::rest)root ->mapped s ->Ya s(strlit "t")tab ->Ya s(strlit "d")d ->FLOOKUP(locals s)(strlit "value")=Some(Val value) ->Ya s(strlit "key")key ->w2n d<w2n bits ->tag leaf=bits ->YcU s key d=Some side ->YcU s(stored leaf)d=Some(negb side) ->(forall q,w2n q<w2n d ->YcU s key q=YcU s(stored leaf)q) ->lookup_path(Yt0 s ns key tag)(fun j=>j=n2w 0 \/tag j=bits)root leaf ->evaluate(YE1 YjH,s)=(Some(panSem.Return ret),t) ->forall base bytes cell,YnJ base bytes tab(array_keys a)ns ord cap(table_stride r) ->YB base bytes cell ->memory t cell=memory s cell.
Proof.
intros a ns tab size ord cap ni bits stored Low Al Pos Row M T D V Key Cut Leaf Query Opp Earlier Path Run.
pose proof Row as(Lay&Head&Pool&Bal&Nx&Before& (Index&_) &Parts&Prefix).
change(YKo s ns live tag stored(n2w(size*8)))in Parts;change(YPd s ns live tag stored(n2w(size*8)))in Prefix;rewrite<-word_mul_n2w in Parts,Prefix;fold bits in Parts,Prefix.
pose proof Index as((Lo&NR&OR) &_&_&_& [ND NV] &_& [RD RV] & (Tree&Top&_) &_).
assert(NZ:forall j,live j ->j<>n2w 0)by(intros j L Eq;specialize(Before j L);rewrite Eq in Before;change(0<0<w2n frontier)in Before;lia).
destruct(YbaN s t YjH ns root bits live tag d key stored leaf ret NZ Tree Top D Cut Key Leaf Parts ltac:(rewrite Query,Opp;destruct side;discriminate)Path(Ydj s tab 40 ns T ND NV)(Ydj s tab 56 root T RD RV)Run)as(u&fin& (n&p&I&L&P&Par&Strict&Located) &Fr&Loc&Tail&Final).
assert(Tu:Ya u(strlit "t")tab)by(unfold Ya;rewrite(Loc(strlit "t")eq_refl ltac:(discriminate)ltac:(discriminate)ltac:(discriminate));exact T).
assert(Du:Ya u(strlit "d")d)by(unfold Ya;rewrite(Loc(strlit "d")eq_refl ltac:(discriminate)ltac:(discriminate)ltac:(discriminate));exact D).
assert(Vu:FLOOKUP(locals u)(strlit "value")=Some(Val value))by(rewrite(Loc(strlit "value")eq_refl ltac:(discriminate)ltac:(discriminate)ltac:(discriminate));exact V).
assert(Ru:Yrl u r pos frontier live tag(i::rest)root).
{ apply(YJC s u);[exact(f_equal(@memory 64 F)Fr)|exact(f_equal(@memaddrs 64 F)Fr)|exact(f_equal(@be 64 F)Fr)|exact Row]. }
assert(Ju:insertion_parent live tag(Yli u ns)root d p n)by(change(insertion_parent live tag(Yli(Yl u)ns)root d p n);rewrite Fr;exact Par).
assert(Mu:mapped u)by(change(mapped(Yl u));rewrite Fr;exact M).
intros base bytes cell Apart Own.
rewrite<-(f_equal(@memory 64 F)Final:memory fin=memory t).
transitivity(memory u cell);[exact(Yd6t u fin r pos frontier live tag i rest root n p d value ret Low Al Pos Ru L Ju Strict Mu Tu Du Vu I P Tail base bytes cell Apart Own)|].
now rewrite(f_equal(@memory 64 F)Fr:memory u=memory s).
Qed.
End QabZ.
Module Qaba.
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
Import QT QU QN Qaw Qat QaE Qxa QnU QeP QQ QbM Ql2 QgQ QY Qak QfF.
Open Scope N_scope.
Local Opaque evaluate Yh.
Import Qae Qg1 QZ Qad QaG QaL QaY Qay Qak QaC QN QT QgA Qos Qa5 Qbc Qa0 Qap QdI Qi6 Qbb Qmk Qgy QnU QdO QlC QiO Qnl Qvk Qeo Qef QaH QxB Qph Qy3 Qec.
Import Q1a Qx4 Q3n QJC Q27 QjQ QgZ Qjl Q4t QK3 Q4f Q56 Qy5 Q57 Q7N Q3w Q8j Qx0 Qs6 Qdi QaBS Q7l QLU Q2e Qmc QZV QZQ.
Import alignment.
Import Parameters.
Import Q6n.
Import QaBo Q58 Qlu Q8R QwP QAQ QOB QZv Q4I QKb Qlm QaC8 QaCF QJk QMB Qac QaCK QaCe Q3d Qdy Qab5 QIE QabO QCD Qas Qa3 QabZ Qkt Qaq.
Theorem Yd74 {F}(s t:state 64 F)r pos frontier live tag i rest root value key leaf ret:let a:=table_arrays_at r in let nodes:=array_nodes a in let tab:=Yx r in let size:=Yau r in let order:=array_order a in
let cap:=YcX a in let stored:=fun j=>slot_address(array_keys a)j(table_stride r)in let bits:=(n2w size*n2w 8)%w in
sourceBase<=w2n tab ->aligned 3 nodes ->0<w2n pos ->Yrl s r pos frontier live tag(i::rest)root ->mapped s ->Ya s(strlit "t")tab ->FLOOKUP(locals s)(strlit "value")=Some(Val value) ->Ya s(strlit "key")key ->Ya s(strlit "klen")(n2w size) ->YkF size ->Ya s(strlit "leaf")leaf ->live leaf ->tag leaf=bits ->eval s Yok=Some(ValWord(stored leaf)) ->lookup_path(Yt0 s nodes key tag)(fun j=>j=n2w 0 \/tag j=bits)root leaf ->evaluate(Yrd,s)=(Some(panSem.Return ret),t) ->forall base bytes cell,YnJ base bytes tab(array_keys a)nodes order cap(table_stride r) ->YB base bytes cell ->memory t cell=memory s cell.
Proof.
intros a nodes tab size order cap stored bits Low Al Pos Row M T V Key Len Width Leaf Live Tag A Path Run.
destruct(YbbI s t(stored leaf)key size ret M Key A Len Width Run)as[(f&w&fin&Ne&Up&Frame)|(f&g&d&fin&side&Small&Side&Opp&Earlier&New&Frame)].
- lazymatch type of Up with evaluate(_,?st)=_=>set(pre:=st)in Up end.
assert(Ru:Yrl pre r pos frontier live tag(i::rest)root)by(exact(YJC s pre _ _ _ _ _ _ _ eq_refl eq_refl eq_refl Row)).
assert(Tu:Ya pre(strlit "t")tab)by(unfold pre,Ya;cbn[set_clock set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact T).
assert(Iu:Ya pre(strlit "leaf")leaf)by(unfold pre,Ya;cbn[set_clock set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact Leaf).
assert(Vu:eval pre(Var Local(strlit "value"))=Some(Val value))by(unfold pre;cbn[eval set_clock set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact V).
pose proof(proj2(Yd6k pre fin r pos frontier live tag(i::rest)root leaf value ret Ru Live ltac:(rewrite<-word_mul_n2w;exact Tag)Tu Iu Vu Up))as Writes.
intros base bytes cell(HT&KS&NS&OS)Own.
rewrite(f_equal(@memory 64 F)Frame:memory t=memory fin);apply Writes.
intros(b&len&Seg&At);unfold YB in At,Own;unfold YV in HT,KS,NS,OS.
destruct Seg as[(-> & ->)|[(-> & ->)|[(-> & ->)|(-> & ->)]]];unfold tab,nodes,order,cap,a in*;lia.
- lazymatch type of New with evaluate(_,?st)=_=>set(pre:=st)in New end.
assert(Ru:Yrl pre r pos frontier live tag(i::rest)root)by(exact(YJC s pre _ _ _ _ _ _ _ eq_refl eq_refl eq_refl Row)).
assert(Cut:w2n d<w2n bits)by(unfold bits;rewrite word_mul_n2w,w2n_n2w,N.mod_small;[exact Small|destruct Width as[[->|[->|[->| ->]]]| ->];reflexivity]).
assert(Tu:Ya pre(strlit "t")tab)by(unfold pre,Ya;cbn[set_clock set_var set_locals locals];rewrite !FLOOKUP_UPDATE;exact T).
assert(Ku:Ya pre(strlit "key")key)by(unfold pre,Ya;cbn[set_clock set_var set_locals locals];rewrite !FLOOKUP_UPDATE;exact Key).
assert(Vu:FLOOKUP(locals pre)(strlit "value")=Some(Val value))by(unfold pre;cbn[set_clock set_var set_locals locals];rewrite !FLOOKUP_UPDATE;exact V).
assert(Du:Ya pre(strlit "d")d)by apply YaS.
intros base bytes cell Apart Own;rewrite(f_equal(@memory 64 F)Frame:memory t=memory fin).
exact(Yd73 pre fin r pos frontier live tag i rest root d value key side leaf ret Low Al Pos Ru M Tu Du Vu Ku Cut Tag Side Opp Earlier Path New base bytes cell Apart Own).
Qed.
End Qaba.
Module Qabb.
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
Import QT QU QN Qaw Qat QaE Qxa QnU QeP QQ QbM Ql2 QgQ QY Qak QfF.
Open Scope N_scope.
Local Opaque evaluate Yh.
Import Qae Qg1 QZ Qad QaG QaL QaY Qay Qak QaC QN QT QgA Qos Qa5 Qbc Qa0 Qap QdI Qi6 Qbb Qmk Qgy QnU QdO QlC QiO Qnl Qvk Qeo Qef QaH QxB Qph Qy3 Qec.
Import Q1a Qx4 Q3n QJC Q27 QjQ QgZ Qjl Q4t QK3 Q4f Q56 Qy5 Q57 Q7N Q3w Q8j Qx0 Qs6 Qdi QaBS Q7l QLU Q2e Qmc QZV QZQ.
Import alignment.
Import Parameters.
Import Q6n.
Import QaBo Q58 Qlu Q8R QwP QAQ QOB QZv Q4I QKb Qlm QaC8 QaCF QJk QMB Qac QaCK QaCL QRf Qou QuW Qef Q4Y QaCf Q3d Qdy QIE Qab5 QCD Qas Qa3 Qaba Qaq.
Theorem Yd75 {F}(s t:state 64 F)r pos frontier live tag i rest root value key ret:let a:=table_arrays_at r in let nodes:=array_nodes a in let tab:=Yx r in let size:=Yau r in let order:=array_order a in
let cap:=YcX a in let keys:=array_keys a in let stride:=table_stride r in let stored:=fun j=>slot_address keys j stride in
sourceBase<=w2n tab ->aligned 3 nodes ->0<w2n pos ->Yrl s r pos frontier live tag(i::rest)root ->mapped s ->Ya s(strlit "t")tab ->FLOOKUP(locals s)(strlit "value")=Some(Val value) ->Ya s(strlit "key")key ->YkF size ->evaluate(Yi guestFn_htab_set,s)=(Some(panSem.Return ret),t) ->forall base bytes cell,YnJ base bytes tab keys nodes order cap stride ->YB base bytes cell ->memory t cell=memory s cell.
Proof.
intros a nodes tab size order cap keys stride stored Low Al Pos Row M T V K Width Run.
pose proof Row as(Lay&Head&Pool&Bal&Nx&Before& (Index&_) &Parts&Prefix).
pose proof Index as(R&_&Len&_&Ns&_&Root& (Tree&Top&_) &_).
pose proof Lay as(_&_&_&_&_&_&Str&Ks&_).
destruct(returned_decl _ _ _ _ _ _ _ Run)as(len&last1&Read&R1& ->).
change(eval s(YeB 0)=Some len)in Read;rewrite(Ydj _ _ _ _ T(proj1 Len) (proj2 Len))in Read;injection Read as<-.
destruct(returned_decl _ _ _ _ _ _ _ R1)as(str&last2&ReadS&R2& ->).
assert(T1:Ya(set_var(strlit "klen")(ValWord(n2w size))s)(strlit "t")tab)by(apply Yat;[discriminate|exact T]).
change(eval(set_var(strlit "klen")(ValWord(n2w size))s)(YeB 8)=Some str)in ReadS.
rewrite(Ydj _ _ _ _ T1(proj1 Str)(proj2 Str))in ReadS;injection ReadS as<-.
lazymatch type of R2 with evaluate(_,?st)=_=>set(before:=st)in*end.
assert(Tb:Ya before(strlit "t")tab)by(unfold before,Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;exact T).
destruct(Ybb _ _ _ _ _ _ _ _ R2)as(vs&b&ls&rt&val&z&u&A&L&Call&Tail& ->);clear Run R1 R2.
assert(Kb:Ya before(strlit "key")key)by(unfold before,Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;exact K).
cbn[extra.OPT_MMAP eval]in A;rewrite Tb,Kb in A;injection A as<-.
assert(Fn:FLOOKUP Yh(strlit "htab_find_leaf")=Some([(strlit "t",One);(strlit "key",One)],(Yi guestFn_htab_find_leaf,One)))by(vm_compute;reflexivity).
unfold lookup_code in L;change(code before)with(code s)in L;rewrite(proj1 M),Fn in L;destruct(_&&_)%bool in L;[|discriminate L].
injection L as B LS RT;subst b ls rt.
lazymatch type of Call with evaluate(_,?st)=_=>set(entry:=st)in*end.
destruct(YbbQ entry z tab(n2w size)nodes root live tag key val eq_refl eq_refl Len Ns Root Tree Top Call)as(leaf& -> &Valid&Path).
destruct(YbXL entry z tab(n2w size)nodes root live tag _ eq_refl Len Ns Root Tree Top Call)as(other&Eq&_&Terminal);injection Eq as<-.
assert(NZ:leaf<>n2w 0)by(intro Eq;pose proof(Before leaf Valid)as B;rewrite Eq in B;change(0<0<w2n frontier)in B;lia).
destruct Terminal as[Zero|Tag];[contradiction|].
pose proof(YyQ entry z _(proj1 M)Call)as Frame.
destruct(returned_decl _ _ _ _ _ _ _ Tail)as(keyptr&last&KR&End& ->).
lazymatch type of KR with eval ?q _=_=>set(lookup_end:=q)in*end.
assert(Tl:Ya lookup_end(strlit "t")tab)by(unfold lookup_end,before,Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;exact T).
assert(KSlot:Yan lookup_end tab 32 keys)by(change(Yan(Yl z)tab 32 keys);rewrite Frame;exact Ks).
change(eval lookup_end(YeB 32)=Some keyptr)in KR;rewrite(Ydj _ _ _ _ Tl(proj1 KSlot)(proj2 KSlot))in KR;injection KR as<-.
lazymatch type of End with evaluate(_,?st)=_=>set(st0:=st)in*end.
assert(F0:Yl st0=Yl s)by exact Frame.
assert(L:Ya st0(strlit "leaf")leaf)by(unfold st0,lookup_end,Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;reflexivity).
change(evaluate(Seq(If Yms YrL panLang.Skip)Yrd,st0)=(Some(panSem.Return ret),last))in End.
rewrite evaluate_eqn in End;cbn[evaluate_body]in End;rewrite fix_clock_evaluate,(evaluate_eqn(If _ _ _))in End;cbn[evaluate_body]in End.
assert(Z:eval st0 Yms=Some(ValWord(n2w 0))).
{ cbn[Yms eval];rewrite L;cbn[ValWord word_cmp];destruct(bool_decide(leaf=n2w 0))eqn:Q;[apply bool_decide_spec in Q;contradiction|reflexivity]. }
rewrite Z in End;change(negb(bool_decide((n2w 0:word 64)=n2w 0)))with false in End.
rewrite(evaluate_eqn panLang.Skip)in End;cbn[evaluate_body]in End.
assert(Adr:eval st0 Yok=Some(ValWord(stored leaf))).
{ unfold Yok,st0,lookup_end,before;cbn[eval extra.OPT_MMAP set_var set_locals locals];rewrite !FLOOKUP_UPDATE.
change(Some(ValWord(keys+(leaf*n2w stride+n2w 0))%w)=Some(ValWord(slot_address keys leaf stride))).
unfold slot_address,byte_offset;rewrite(proj1 WORD_ADD_0),<-(n2w_w2n leaf)at 1;rewrite word_mul_n2w;reflexivity. }
intros base bytes cell Apart Own;change(memory last cell=memory s cell);rewrite<-(f_equal(@memory 64 F)F0:memory st0=memory s).
refine(Yd74 st0 last r pos frontier live tag i rest root value key leaf ret _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ base bytes cell Apart Own).
- exact Low.
- exact Al.
- exact Pos.
- apply(YJC s st0);[exact(f_equal(@memory 64 F)F0)|exact(f_equal(@memaddrs 64 F)F0)|exact(f_equal(@be 64 F)F0)|exact Row].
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
- change(lookup_path(Yt0(Yl st0)nodes key tag)(fun j=>j=n2w 0 \/tag j=(n2w size*n2w 8)%w)root leaf);rewrite F0;exact Path.
- exact End.
Qed.
End Qabb.
Module Qabc.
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
Import QT QU QN Qaw Qat QaE Qxa QnU QeP QQ QbM Ql2 QgQ QY Qak.
Open Scope N_scope.
Local Opaque evaluate Yh.
Import Qae Qg1 QZ Qad QaG QaL QaY Qay Qak QaC QN QT QgA Qos Qa5 Qbc Qa0 Qap Qi6 Qbb Qmk Qgy QnU QdO QlC QiO Qnl Qvk Qeo Qef QaH QxB Qph Qy3 Qdi QPu QLC QuW QdI QcQ Qou Qac QSs QRW QSF Qv2 QSG QyO QLR.
Import Parameters.
Import Qgj QeW Qs6 QPK QgZ QSp Qx4 Qfh QTa Qs1 QSH Qa3.
Import alignment.
Import Qas QTI QaI Ql5 Qfh QTB QgH QaA Qa9 QcQ QQL QJC QK3 Qk0 QT6 QTQ QTC Qs1 QTp Qy5 QCG Qkt QIE QjQ QZV QZQ QLU Q2e Qvk Qab4 QKb QXt QUi QabA QabB Qab5 Qaq QabP QabR.
Definition Yd76 {F}(s:state 64 F)r pos next live tag slots root:=let a:=table_arrays_at r in let tab:=Yx r in let ks:=array_keys a in let ns:=array_nodes a in let ord:=array_order a in
let size:=Yau r in let stride:=table_stride r in let cap:=YcX a in
YdI s tab ks ns ord pos size stride cap/\Ydh s tab(YrQ slots)next cap stride/\
Yvf s tab ns next live slots/\YtN pos next slots/\0<w2n next<=cap/\(forall i,live i ->0<w2n i<w2n next) /\
YuT s tab ns ord root size pos cap live tag(fun i=>Qlm.slot_address ks i stride).
Theorem Yd77 {F}(s t:state 64 F)r pos frontier live tag i rest root n p d value ret:let a:=table_arrays_at r in let ns:=array_nodes a in let tab:=Yx r in let size:=Yau r in let ord:=array_order a in
let cap:=YcX a in let ni:=YRz frontier rest in
sourceBase<=w2n tab ->aligned 3 ns ->0<w2n pos ->Yd76 s r pos frontier live tag(i::rest)root ->live n ->insertion_parent live tag(Yli s ns)root d p n ->w2n d<w2n(tag n) ->mapped s ->Ya s(strlit "t")tab ->Ya s(strlit "d")d ->FLOOKUP(locals s)(strlit "value")=Some(Val value) ->Ya s(strlit "n")n ->Ya s(strlit "p")p ->evaluate(YjH,s)=(Some(panSem.Return ret),t) ->forall base bytes cell,YnJ base bytes tab(array_keys a)ns ord cap(table_stride r) ->YB base bytes cell ->memory t cell=memory s cell.
Proof.
intros a ns tab size ord cap ni Low Al Pos Row Sub Path Cut M T D V N P Run.
destruct Row as(Lay&Head&Pool&Bal&Nx&Bound&Routed).
pose proof Pool as(_&_&All&_);inversion All as[|? ? [Ix _]Others];subst.
change(0<w2n frontier<=cap)in Nx.
assert(Room:w2n pos<cap)by(unfold YtN in Bal;assert(E:(w2n pos=?0)=false)by(apply N.eqb_neq;lia);rewrite E in Bal;lia).
assert(BI:w2n ni<=cap)by(destruct rest as[|j tail];[exact(proj2 Nx)|inversion Others as[|? ? [J _]_];subst;unfold ni,YRz;lia]).
assert(BN:w2n n<=cap)by(pose proof(Bound _ Sub);lia).
assert(BP:w2n p<=cap)by(destruct Path as[(-> &_)|(Alive&_)];[apply N.le_0_l|pose proof(Bound _ Alive);lia]).
change YjH with(DecCall(strlit "nl")One(strlit "htab_new_leaf")[Var Local(strlit "t");Var Local(strlit "key");Var Local(strlit "value")]Yox)in Run.
destruct(Ybb _ _ _ _ _ _ _ _ Run)as(vs&pc&ls&sh&id&z&fin&Args&Look&Call&Tail& ->).
cbn[extra.OPT_MMAP eval]in Args;rewrite T,V in Args;destruct(FLOOKUP(locals s)(strlit "key"));[injection Args as<-|discriminate Args].
assert(Fn:FLOOKUP Yh(strlit "htab_new_leaf")=Some([(strlit "t",One);(strlit "key",One);(strlit "value",One)],(Yi guestFn_htab_new_leaf,One)))by(vm_compute;reflexivity).
unfold lookup_code in Look;rewrite(proj1 M),Fn in Look;destruct(_&&_)%bool in Look;[injection Look as<- <- <-|discriminate Look].
lazymatch type of Call with evaluate(_,?st)=_=>set(entry:=st)in*end.
destruct(Yd6P entry z r pos frontier i rest live value id Low Al Lay Head(Yd5h s entry _ _ _ _ _ eq_refl eq_refl Pool)(proj2 Nx)Room M eq_refl eq_refl Call)as(-> &G&Lz&Hz&Pz).
lazymatch type of Tail with evaluate(_,?st)=_=>set(pre:=st)in*end.
assert(PoolPre:Yvf pre tab ns frontier(fun j=>live j \/j=i)rest)by(exact(Yd5h z pre _ _ _ _ _ eq_refl eq_refl Pz)).
assert(Mp:mapped pre)by(exact(YQ _ entry _ _ Call M)).
assert(Tp:Ya pre(strlit "t")tab)by(apply Yat;[discriminate|exact T]).
assert(Dp:Ya pre(strlit "d")d)by(apply Yat;[discriminate|exact D]).
assert(Ip:Ya pre(strlit "nl")i)by(apply YaS).
assert(Np:Ya pre(strlit "n")n)by(apply Yat;[discriminate|exact N]).
assert(Pp:Ya pre(strlit "p")p)by(apply Yat;[discriminate|exact P]).
assert(Fit:w2n(YRP frontier rest)<=cap+1).
{ destruct rest;cbn[YRP];[rewrite Yq;[lia|pose proof Lay as((_&_&OR) &_);change(w2n Yz)with 2952790016 in OR;change(dimword 64)with 18446744073709551616;change(w2n ord+(cap+1)*8<=2952790016)in OR;lia]|lia]. }
assert(IL:w2n i<=cap)by lia.
intros base bytes cell Apart Own;transitivity(memory pre cell).
- exact(Yd6s pre fin r(pos+n2w 1)%w frontier live i rest n p d ret Low Al Lz Hz PoolPre(proj2 Nx)Fit Sub BI IL BN BP Mp Tp Dp Ip Np Pp Tail base bytes cell Apart Own).
- change(memory z cell=memory entry cell).
assert(Nz:i<>n2w 0)by(intro E;rewrite E in Ix;change(0<0<w2n frontier)in Ix;lia).
exact(Yd6p entry z tab i frontier size(table_stride r)(array_keys a)ns ord pos cap value _ M eq_refl eq_refl Head Nz IL Room Lay Call base bytes cell Apart Own).
Qed.
End Qabc.
Module Qabd.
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
Import QT QU QN Qaw Qat QaE Qxa QnU QeP QQ QbM Ql2 QgQ QY Qak QfF.
Open Scope N_scope.
Local Opaque evaluate Yh.
Import Qae Qg1 QZ Qad QaG QaL QaY Qay Qak QaC QN QT QgA Qos Qa5 Qbc Qa0 Qap QdI Qi6 Qbb Qmk Qgy QnU QdO QlC QiO Qnl Qvk Qeo Qef QaH QxB Qph Qy3 Qec.
Import Q1a Qx4 Q3n QJC Q27 QjQ QgZ Qjl Q4t QK3 Q4f Q56 Qy5 Q57 Q7N Q3w Q8j Qx0 Qs6 Qdi QaBS Q7l QLU Q2e Qmc QZV QZQ.
Import alignment.
Import Parameters.
Import Q6n.
Import QaBo Q58 Qlu Q8R QwP Qac QAQ QOB QZv Q4I QaCd QaCM QKb QaBs Qlm Q3d.
Import alignment.
Import Parameters.
Import QIE QabM Qab5 QCD Qas Qa3 QabS Qaq QUi Qabc.
Lemma Yd78 {F}(s t:state 64 F)r pos next live tag slots root:memory t=memory s ->memaddrs t=memaddrs s ->be t=be s ->Yd76 s r pos next live tag slots root ->Yd76 t r pos next live tag slots root.
Proof.
intros M D B(Layout&Head&Pool&Balance&Nx&Bound&Tree).
pose proof(Yd5h s t _ _ _ _ _ M D Pool)as Freed.
destruct s,t;cbn[panSem.memory panSem.memaddrs panSem.be]in M,D,B;subst.
split;[exact Layout|split;[exact Head|split;[exact Freed|split;[exact Balance|split;[exact Nx|split;[exact Bound|exact Tree]]]]]].
Qed.
Theorem Yd79 {F}(s t:state 64 F)r pos frontier live tag i rest root d value key side leaf ret:let a:=table_arrays_at r in let ns:=array_nodes a in let tab:=Yx r in let size:=Yau r in let ord:=array_order a in
let cap:=YcX a in let ni:=YRz frontier rest in let bits:=(n2w size*n2w 8)%w in let stored:=fun j=>slot_address(array_keys a)j(table_stride r)in
sourceBase<=w2n tab ->aligned 3 ns ->0<w2n pos ->Yd76 s r pos frontier live tag(i::rest)root ->mapped s ->Ya s(strlit "t")tab ->Ya s(strlit "d")d ->FLOOKUP(locals s)(strlit "value")=Some(Val value) ->Ya s(strlit "key")key ->w2n d<w2n bits ->tag leaf=bits ->YcU s key d=Some side ->YcU s(stored leaf)d=Some(negb side) ->(forall q,w2n q<w2n d ->YcU s key q=YcU s(stored leaf)q) ->lookup_path(Yt0 s ns key tag)(fun j=>j=n2w 0 \/tag j=bits)root leaf ->evaluate(YE1 YjH,s)=(Some(panSem.Return ret),t) ->forall base bytes cell,YnJ base bytes tab(array_keys a)ns ord cap(table_stride r) ->YB base bytes cell ->memory t cell=memory s cell.
Proof.
intros a ns tab size ord cap ni bits stored Low Al Pos Row M T D V Key Cut Leaf Query Opp Earlier Path Run.
pose proof Row as(Lay&Head&Pool&Bal&Nx&Before&Index&Parts&Prefix).
change(YKo s ns live tag stored(n2w(size*8)))in Parts;change(YPd s ns live tag stored(n2w(size*8)))in Prefix;rewrite<-word_mul_n2w in Parts,Prefix;fold bits in Parts,Prefix.
pose proof Index as((Lo&NR&OR) &_&_&_& [ND NV] &_& [RD RV] & (Tree&Top&_) &_).
assert(NZ:forall j,live j ->j<>n2w 0)by(intros j L Eq;specialize(Before j L);rewrite Eq in Before;change(0<0<w2n frontier)in Before;lia).
destruct(YbaN s t YjH ns root bits live tag d key stored leaf ret NZ Tree Top D Cut Key Leaf Parts ltac:(rewrite Query,Opp;destruct side;discriminate)Path(Ydj s tab 40 ns T ND NV)(Ydj s tab 56 root T RD RV)Run)as(u&fin& (n&p&I&L&P&Par&Strict&Located) &Fr&Loc&Tail&Final).
assert(Tu:Ya u(strlit "t")tab)by(unfold Ya;rewrite(Loc(strlit "t")eq_refl ltac:(discriminate)ltac:(discriminate)ltac:(discriminate));exact T).
assert(Du:Ya u(strlit "d")d)by(unfold Ya;rewrite(Loc(strlit "d")eq_refl ltac:(discriminate)ltac:(discriminate)ltac:(discriminate));exact D).
assert(Vu:FLOOKUP(locals u)(strlit "value")=Some(Val value))by(rewrite(Loc(strlit "value")eq_refl ltac:(discriminate)ltac:(discriminate)ltac:(discriminate));exact V).
assert(Ru:Yd76 u r pos frontier live tag(i::rest)root).
{ apply(Yd78 s u);[exact(f_equal(@memory 64 F)Fr)|exact(f_equal(@memaddrs 64 F)Fr)|exact(f_equal(@be 64 F)Fr)|exact Row]. }
assert(Ju:insertion_parent live tag(Yli u ns)root d p n)by(change(insertion_parent live tag(Yli(Yl u)ns)root d p n);rewrite Fr;exact Par).
assert(Mu:mapped u)by(change(mapped(Yl u));rewrite Fr;exact M).
intros base bytes cell Apart Own.
rewrite<-(f_equal(@memory 64 F)Final:memory fin=memory t).
transitivity(memory u cell);[exact(Yd77 u fin r pos frontier live tag i rest root n p d value ret Low Al Pos Ru L Ju Strict Mu Tu Du Vu I P Tail base bytes cell Apart Own)|].
now rewrite(f_equal(@memory 64 F)Fr:memory u=memory s).
Qed.
End Qabd.
Module Qabe.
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
Import QT QU QN Qaw Qat QaE Qxa QnU QeP QQ QbM Ql2 QgQ QY Qak QfF.
Open Scope N_scope.
Local Opaque evaluate Yh.
Import Qae Qg1 QZ Qad QaG QaL QaY Qay Qak QaC QN QT QgA Qos Qa5 Qbc Qa0 Qap QdI Qi6 Qbb Qmk Qgy QnU QdO QlC QiO Qnl Qvk Qeo Qef QaH QxB Qph Qy3 Qec.
Import Q1a Qx4 Q3n QJC Q27 QjQ QgZ Qjl Q4t QK3 Q4f Q56 Qy5 Q57 Q7N Q3w Q8j Qx0 Qs6 Qdi QaBS Q7l QLU Q2e Qmc QZV QZQ.
Import alignment.
Import Parameters.
Import Q6n.
Import QaBo Q58 Qlu Q8R QwP QAQ QOB QZv Q4I QKb Qlm QaC8 QaCF QJk QMB Qac QaCK QaCe Q3d Qdy Qab5 QIE QabO QCD Qas Qa3 QabZ Qkt Qaq Qabc Qabd QaC3 QCg.
Theorem Yd7A {F}(s t:state 64 F)r pos frontier live tag i rest root value key leaf ret:let a:=table_arrays_at r in let nodes:=array_nodes a in let tab:=Yx r in let size:=Yau r in let order:=array_order a in
let cap:=YcX a in let stored:=fun j=>slot_address(array_keys a)j(table_stride r)in let bits:=(n2w size*n2w 8)%w in
sourceBase<=w2n tab ->aligned 3 nodes ->0<w2n pos ->Yd76 s r pos frontier live tag(i::rest)root ->mapped s ->Ya s(strlit "t")tab ->FLOOKUP(locals s)(strlit "value")=Some(Val value) ->Ya s(strlit "key")key ->Ya s(strlit "klen")(n2w size) ->YkF size ->Ya s(strlit "leaf")leaf ->live leaf ->tag leaf=bits ->eval s Yok=Some(ValWord(stored leaf)) ->lookup_path(Yt0 s nodes key tag)(fun j=>j=n2w 0 \/tag j=bits)root leaf ->evaluate(Yrd,s)=(Some(panSem.Return ret),t) ->forall base bytes cell,YnJ base bytes tab(array_keys a)nodes order cap(table_stride r) ->YB base bytes cell ->memory t cell=memory s cell.
Proof.
intros a nodes tab size order cap stored bits Low Al Pos Row M T V Key Len Width Leaf Live Tag A Path Run.
destruct(YbbI s t(stored leaf)key size ret M Key A Len Width Run)as[(f&w&fin&Ne&Up&Frame)|(f&g&d&fin&side&Small&Side&Opp&Earlier&New&Frame)].
- lazymatch type of Up with evaluate(_,?st)=_=>set(pre:=st)in Up end.
assert(Ru:Yd76 pre r pos frontier live tag(i::rest)root)by(exact(Yd78 s pre _ _ _ _ _ _ _ eq_refl eq_refl eq_refl Row)).
assert(Tu:Ya pre(strlit "t")tab)by(unfold pre,Ya;cbn[set_clock set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact T).
assert(Iu:Ya pre(strlit "leaf")leaf)by(unfold pre,Ya;cbn[set_clock set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact Leaf).
assert(Vu:eval pre(Var Local(strlit "value"))=Some(Val value))by(unfold pre;cbn[eval set_clock set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact V).
destruct Ru as(Lay&Head&Pool&Bal&Nx&Bound&Tree).
pose proof Lay as(Ranges&_&_&_&_&_&_&_&Ns&_).
destruct(Ybas _ _ _ _ _ _(Ydj pre tab 40 nodes Tu(proj1 Ns)(proj2 Ns))Iu Vu Up)as(Dom&Writes).
intros base bytes cell(_&_&NS&_) (Lo&Hi).
rewrite(f_equal(@memory 64 F)Frame:memory t=memory fin);apply Writes.
intros Eq;apply(Ybjg tab nodes order cap leaf cell Ranges ltac:(change(0<w2n frontier<=cap)in Nx;pose proof(Bound _ Live);lia)ltac:(unfold YvI,YV in*;lia)).
exists 8;split;[cbn;auto|exact Eq].
- lazymatch type of New with evaluate(_,?st)=_=>set(pre:=st)in New end.
assert(Ru:Yd76 pre r pos frontier live tag(i::rest)root)by(exact(Yd78 s pre _ _ _ _ _ _ _ eq_refl eq_refl eq_refl Row)).
assert(Cut:w2n d<w2n bits)by(unfold bits;rewrite word_mul_n2w,w2n_n2w,N.mod_small;[exact Small|destruct Width as[[->|[->|[->| ->]]]| ->];reflexivity]).
assert(Tu:Ya pre(strlit "t")tab)by(unfold pre,Ya;cbn[set_clock set_var set_locals locals];rewrite !FLOOKUP_UPDATE;exact T).
assert(Ku:Ya pre(strlit "key")key)by(unfold pre,Ya;cbn[set_clock set_var set_locals locals];rewrite !FLOOKUP_UPDATE;exact Key).
assert(Vu:FLOOKUP(locals pre)(strlit "value")=Some(Val value))by(unfold pre;cbn[set_clock set_var set_locals locals];rewrite !FLOOKUP_UPDATE;exact V).
assert(Du:Ya pre(strlit "d")d)by apply YaS.
intros base bytes cell Apart Own;rewrite(f_equal(@memory 64 F)Frame:memory t=memory fin).
exact(Yd79 pre fin r pos frontier live tag i rest root d value key side leaf ret Low Al Pos Ru M Tu Du Vu Ku Cut Tag Side Opp Earlier Path New base bytes cell Apart Own).
Qed.
End Qabe.
Module Qabf.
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
Import QT QU QN Qaw Qat QaE Qxa QnU QeP QQ QbM Ql2 QgQ QY Qak QfF.
Open Scope N_scope.
Local Opaque evaluate Yh.
Import Qae Qg1 QZ Qad QaG QaL QaY Qay Qak QaC QN QT QgA Qos Qa5 Qbc Qa0 Qap QdI Qi6 Qbb Qmk Qgy QnU QdO QlC QiO Qnl Qvk Qeo Qef QaH QxB Qph Qy3 Qec.
Import Q1a Qx4 Q3n QJC Q27 QjQ QgZ Qjl Q4t QK3 Q4f Q56 Qy5 Q57 Q7N Q3w Q8j Qx0 Qs6 Qdi QaBS Q7l QLU Q2e Qmc QZV QZQ.
Import alignment.
Import Parameters.
Import Q6n.
Import QaBo Q58 Qlu Q8R QwP QAQ QOB QZv Q4I QKb Qlm QaC8 QaCF QJk QMB Qac QaCK QaCL QRf Qou QuW Qef Q4Y QaCf Q3d Qdy QIE Qab5 QCD Qas Qa3 Qaba Qaq Qabc Qabd Qabe.
Theorem Yd7B {F}(s t:state 64 F)r pos frontier live tag i rest root value key ret:let a:=table_arrays_at r in let nodes:=array_nodes a in let tab:=Yx r in let size:=Yau r in let order:=array_order a in
let cap:=YcX a in let keys:=array_keys a in let stride:=table_stride r in let stored:=fun j=>slot_address keys j stride in
sourceBase<=w2n tab ->aligned 3 nodes ->0<w2n pos ->Yd76 s r pos frontier live tag(i::rest)root ->mapped s ->Ya s(strlit "t")tab ->FLOOKUP(locals s)(strlit "value")=Some(Val value) ->Ya s(strlit "key")key ->YkF size ->evaluate(Yi guestFn_htab_set,s)=(Some(panSem.Return ret),t) ->forall base bytes cell,YnJ base bytes tab keys nodes order cap stride ->YB base bytes cell ->memory t cell=memory s cell.
Proof.
intros a nodes tab size order cap keys stride stored Low Al Pos Row M T V K Width Run.
pose proof Row as(Lay&Head&Pool&Bal&Nx&Before&Index&Parts&Prefix).
pose proof Index as(R&_&Len&_&Ns&_&Root& (Tree&Top&_) &_).
pose proof Lay as(_&_&_&_&_&_&Str&Ks&_).
destruct(returned_decl _ _ _ _ _ _ _ Run)as(len&last1&Read&R1& ->).
change(eval s(YeB 0)=Some len)in Read;rewrite(Ydj _ _ _ _ T(proj1 Len) (proj2 Len))in Read;injection Read as<-.
destruct(returned_decl _ _ _ _ _ _ _ R1)as(str&last2&ReadS&R2& ->).
assert(T1:Ya(set_var(strlit "klen")(ValWord(n2w size))s)(strlit "t")tab)by(apply Yat;[discriminate|exact T]).
change(eval(set_var(strlit "klen")(ValWord(n2w size))s)(YeB 8)=Some str)in ReadS.
rewrite(Ydj _ _ _ _ T1(proj1 Str)(proj2 Str))in ReadS;injection ReadS as<-.
lazymatch type of R2 with evaluate(_,?st)=_=>set(before:=st)in*end.
assert(Tb:Ya before(strlit "t")tab)by(unfold before,Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;exact T).
destruct(Ybb _ _ _ _ _ _ _ _ R2)as(vs&b&ls&rt&val&z&u&A&L&Call&Tail& ->);clear Run R1 R2.
assert(Kb:Ya before(strlit "key")key)by(unfold before,Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;exact K).
cbn[extra.OPT_MMAP eval]in A;rewrite Tb,Kb in A;injection A as<-.
assert(Fn:FLOOKUP Yh(strlit "htab_find_leaf")=Some([(strlit "t",One);(strlit "key",One)],(Yi guestFn_htab_find_leaf,One)))by(vm_compute;reflexivity).
unfold lookup_code in L;change(code before)with(code s)in L;rewrite(proj1 M),Fn in L;destruct(_&&_)%bool in L;[|discriminate L].
injection L as B LS RT;subst b ls rt.
lazymatch type of Call with evaluate(_,?st)=_=>set(entry:=st)in*end.
destruct(YbbQ entry z tab(n2w size)nodes root live tag key val eq_refl eq_refl Len Ns Root Tree Top Call)as(leaf& -> &Valid&Path).
destruct(YbXL entry z tab(n2w size)nodes root live tag _ eq_refl Len Ns Root Tree Top Call)as(other&Eq&_&Terminal);injection Eq as<-.
assert(NZ:leaf<>n2w 0)by(intro Eq;pose proof(Before leaf Valid)as B;rewrite Eq in B;change(0<0<w2n frontier)in B;lia).
destruct Terminal as[Zero|Tag];[contradiction|].
pose proof(YyQ entry z _(proj1 M)Call)as Frame.
destruct(returned_decl _ _ _ _ _ _ _ Tail)as(keyptr&last&KR&End& ->).
lazymatch type of KR with eval ?q _=_=>set(lookup_end:=q)in*end.
assert(Tl:Ya lookup_end(strlit "t")tab)by(unfold lookup_end,before,Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;exact T).
assert(KSlot:Yan lookup_end tab 32 keys)by(change(Yan(Yl z)tab 32 keys);rewrite Frame;exact Ks).
change(eval lookup_end(YeB 32)=Some keyptr)in KR;rewrite(Ydj _ _ _ _ Tl(proj1 KSlot)(proj2 KSlot))in KR;injection KR as<-.
lazymatch type of End with evaluate(_,?st)=_=>set(st0:=st)in*end.
assert(F0:Yl st0=Yl s)by exact Frame.
assert(L:Ya st0(strlit "leaf")leaf)by(unfold st0,lookup_end,Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;reflexivity).
change(evaluate(Seq(If Yms YrL panLang.Skip)Yrd,st0)=(Some(panSem.Return ret),last))in End.
rewrite evaluate_eqn in End;cbn[evaluate_body]in End;rewrite fix_clock_evaluate,(evaluate_eqn(If _ _ _))in End;cbn[evaluate_body]in End.
assert(Z:eval st0 Yms=Some(ValWord(n2w 0))).
{ cbn[Yms eval];rewrite L;cbn[ValWord word_cmp];destruct(bool_decide(leaf=n2w 0))eqn:Q;[apply bool_decide_spec in Q;contradiction|reflexivity]. }
rewrite Z in End;change(negb(bool_decide((n2w 0:word 64)=n2w 0)))with false in End.
rewrite(evaluate_eqn panLang.Skip)in End;cbn[evaluate_body]in End.
assert(Adr:eval st0 Yok=Some(ValWord(stored leaf))).
{ unfold Yok,st0,lookup_end,before;cbn[eval extra.OPT_MMAP set_var set_locals locals];rewrite !FLOOKUP_UPDATE.
change(Some(ValWord(keys+(leaf*n2w stride+n2w 0))%w)=Some(ValWord(slot_address keys leaf stride))).
unfold slot_address,byte_offset;rewrite(proj1 WORD_ADD_0),<-(n2w_w2n leaf)at 1;rewrite word_mul_n2w;reflexivity. }
intros base bytes cell Apart Own;change(memory last cell=memory s cell);rewrite<-(f_equal(@memory 64 F)F0:memory st0=memory s).
refine(Yd7A st0 last r pos frontier live tag i rest root value key leaf ret _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ base bytes cell Apart Own).
- exact Low.
- exact Al.
- exact Pos.
- apply(Yd78 s st0);[exact(f_equal(@memory 64 F)F0)|exact(f_equal(@memaddrs 64 F)F0)|exact(f_equal(@be 64 F)F0)|exact Row].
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
- change(lookup_path(Yt0(Yl st0)nodes key tag)(fun j=>j=n2w 0 \/tag j=(n2w size*n2w 8)%w)root leaf);rewrite F0;exact Path.
- exact End.
Qed.
End Qabf.
Module QzI.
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
Import QT QU QN Qaw Qat QaE Qxa QnU QeP QQ QbM Ql2 QgQ QY Qak.
Open Scope N_scope.
Local Opaque evaluate Yh.
Import Qae Qg1 QZ Qad QaG QaL QaY Qay Qak QaC QN QT QgA Qos Qa5 Qbc Qa0 Qap Qi6 Qbb Qmk Qgy QnU QdO QlC QiO Qnl Qvk Qeo Qef QaH QxB Qph Qy3 Qdi QPu QLC QuW QdI QcQ Qou Qac QSs QRW QSF Qv2 QSG QyO QLR.
Import Parameters.
Import Qgj QeW Qs6 QPK QgZ QSp Qx4 Qfh QTa Qs1 QSH Qa3.
Import alignment.
Import Qas QTI QaI Ql5 Qfh QKb QTB QgH QaA Qa9 QQL QJC QK3 Qk0 QT6 QTQ QTC Qs1 QTp Qy5 QCG Qkt QIE QjQ QWT QWU QCD QUi QXl QcQ QeW QXx QXu Qcp Qo0 QD0 QfF Qp2 QX7 QXm QX4 QfV Qb3 Qme QabV QSl Qaq QfU QYN Q3G Qbh QVz Qabb Qabf Qabc.
Theorem YLl {F}(s t:state 64 F)hp r key value ret:let a:=table_arrays_at r in let tab:=Yx r in let size:=Yau r in let cap:=YcX a in
Ybd s hp r ->Yo s hp ->w2n hp<=w2n Yz ->mapped s ->Ya s(strlit "t")tab ->Ya s(strlit "key")key ->Ya s(strlit "value")value ->evaluate(Yi guestFn_htab_set,s)=(Some(panSem.Return ret),t) ->forall cell,w2n Yz<=w2n cell ->memory t cell=memory s cell.
Proof.
intros a tab size cap Ready Heap Limit M T K V Run cell High.
assert(Apart:YnJ cell 8 tab(array_keys a)(array_nodes a)(array_order a)cap(Qas.table_stride r)).
{ apply(proj1(Yfk(fun b n=>b=cell/\n=8)r));[|exact(conj eq_refl eq_refl)].
intros b n c w[-> ->]Seg;right;destruct Ready as(Base&Width&Wide&Contents);pose proof(Ycw s hp _ _ _ _ Contents Base Wide c w Seg)as(_&_&End);lia. }
assert(Own:YB cell 8 cell)by(unfold YB;lia).
pose proof Ready as(Low&Width&Wide&Min&Ak&An&Ao&End&pos&frontier&live&slots&Lay&Head&Pool&Bal&Nx&Bound&Shape).
destruct Shape as[(_&Empty&_)|(Pos&root&tag&Routed)].
- exact(Yd71 s t hp r _ ret Ready Empty M T V Run cell 8 cell Apart Own).
- change(0<w2n frontier<=cap)in Nx;destruct slots as[|i rest].
+assert(Room:w2n pos<cap)by(unfold YtN in Bal;assert(E:(w2n pos=?0)=false)by(apply N.eqb_neq;lia);rewrite E in Bal;cbn[length]in Bal;lia).
pose proof Lay as((HR&NR&OR) &KL&KN&_);change(w2n(array_order a)+(cap+1)*8<=w2n hp)in End.
refine(YcPS s t tab hp(array_keys a)(array_nodes a)(array_order a)pos size(Qas.table_stride r)cap frontier(Word value)key ret _(proj1 Nx)ltac:(lia)ltac:(lia)_ Heap _ Limit M T V K Width Run cell High).
*split;[exact(conj Lay Head)|exists root,live,tag;auto].
*change(1<=array_half a)in Min;unfold cap,YcX;lia.
*change(w2n tab+88<=w2n hp);change(w2n tab+88<=w2n(array_nodes a))in HR;change(w2n(array_nodes a)+(cap+1)*32<=w2n(array_order a))in NR;lia.
+refine(Yd7B s t r pos frontier live tag i rest root(Word value)key ret Low An Pos _ M T V K Width Run cell 8 cell Apart Own).
exact(conj Lay(conj Head(conj Pool(conj Bal(conj Nx(conj Bound Routed)))))).
Qed.
End QzI.
Module Qabg.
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
Import QT QU QN Qaw Qat QaE Qxa QnU QeP QQ QbM Ql2 QgQ QY Qak.
Open Scope N_scope.
Local Opaque evaluate Yh.
Import Qae Qg1 QZ Qad QaG QaL QaY Qay Qak QaC QN QT QgA Qos Qa5 Qbc Qa0 Qap Qi6 Qbb Qmk Qgy QnU QdO QlC QiO Qnl Qvk Qeo Qef QaH QxB Qph Qy3 Qdi QPu QLC QuW QdI QcQ Qou Qac QSs QRW QSF Qv2 QSG QyO QLR.
Import Parameters.
Import Qgj QeW Qs6 QPK QgZ QSp Qx4 Qfh QTa Qs1 QSH Qa3.
Import alignment.
Import Qas QTI QaI Ql5 Qfh QKb QTB QgH QaA Qa9 QQL QJC QK3 Qk0 QT6 QTQ QTC Qs1 QTp Qy5 QCG Qkt QIE QjQ QWT QWU QCD QUi QXl QcQ QeW QXx QXu Qcp Qo0 QD0 QfF Qp2 QX7 QXm QX4 QfV Qb3 Qme Qbh QabV QSl Qaq QfU QYN.
Theorem Yd7C {F}(s t:state 64 F)hp r key value ret:let a:=table_arrays_at r in let tab:=Yx r in let size:=Yau r in let cap:=YcX a in
YaP s hp r ->Yo s hp ->w2n hp<=w2n Yz ->w2n key+size+7<=w2n tab ->mapped s ->Ya s(strlit "t")tab ->Ya s(strlit "key")key ->Ya s(strlit "value")value ->evaluate(Yi guestFn_htab_set,s)=(Some(panSem.Return ret),t) ->forall base bytes cell,88<=w2n base ->24<=bytes ->w2n base+bytes<=w2n hp ->YnJ base bytes tab(array_keys a)(array_nodes a)(array_order a)cap(Qas.table_stride r) ->YB base bytes cell ->memory t cell=memory s cell.
Proof.
intros a tab size cap(Ready&Shape)Heap Limit Older M T K V Run base bytes cell Base Len Top Apart Own.
destruct Shape as[Empty|(pos&frontier&live&tag&slots&root&Pos&Row)].
- exact(Yd71 s t hp r _ ret Ready Empty M T V Run base bytes cell Apart Own).
- destruct Ready as(Low&Width&Wide&Min&Ak&An&Ao&End&Rep).
destruct slots as[|i rest].
+destruct(Yd6C s r pos frontier live tag root Row)as(Fresh&rt&l&g& (Routed&Journal) &Bound).
destruct Row as(Lay&Head&Pool&Bal&Nx&_);change(0<w2n frontier<=cap)in Nx.
assert(Room:w2n pos<cap)by(unfold YtN in Bal;assert(E:(w2n pos=?0)=false)by(apply N.eqb_neq;lia);rewrite E in Bal;cbn[length]in Bal;lia).
pose proof Lay as((HR&NR&OR) &KL&KN&_);change(w2n(array_order a)+(cap+1)*8<=w2n hp)in End.
refine(Yblg s t tab(array_keys a)(array_nodes a)(array_order a)pos size(Qas.table_stride r)cap frontier hp key value ret base bytes M Heap _ Limit _ T K V _ Base Len Top Apart Run cell Own).
*change(w2n tab+88<=w2n hp);change(w2n tab+88<=w2n(array_nodes a))in HR;change(w2n(array_nodes a)+(cap+1)*32<=w2n(array_order a))in NR;lia.
*change(1<=array_half a)in Min;unfold cap,YcX;lia.
*right;split;[exact Width|split;[split;[exact Fresh|exists rt,l,g;auto]|lia|| (repeat split;lia)]].
+exact(Yd6w s t r pos frontier live tag i rest root(Word value)key ret Low An Pos Row(or_intror Older)ltac:(pose proof(w2n_lt tab);lia)M T V K Width Run base bytes cell Apart Own).
Qed.
End Qabg.
Module Qabh.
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
Import QT QU QN Qaw Qat QaE Qxa QnU QeP QQ QbM Ql2 QgQ QY Qak.
Open Scope N_scope.
Local Opaque evaluate Yh.
Import Qae Qg1 QZ Qad QaG QaL QaY Qay Qak QaC QN QT QgA Qos Qa5 Qbc Qa0 Qap Qi6 Qbb Qmk Qgy QnU QdO QlC QiO Qnl Qvk Qeo Qef QaH QxB Qph Qy3 Qdi QPu QLC QuW QdI QcQ Qou Qac QSs QRW QSF Qv2 QSG QyO QLR.
Import Parameters.
Import Qgj QeW Qs6 QPK QgZ QSp Qx4 Qfh QTa Qs1 QSH Qa3.
Import alignment.
Import Qas QTI QaI Ql5 Qfh QKb QTB QgH QaA Qa9 QQL QJC QK3 Qk0 QT6 QTQ QTC Qs1 QTp Qy5 QCG Qkt QIE QjQ QWT QWU QCD QUi QXl QcQ QeW QXx QXu Qcp Qo0 QD0 QfF Qp2 QX7 QXm QX4 QfV Qb3 Qme Qbh.
Theorem Yd7D {F}(s t:state 64 F)hp r key value ret:let a:=table_arrays_at r in let tab:=Yx r in let size:=Yau r in
YaP s hp r ->Yo s hp ->aligned 3 hp ->w2n hp<=w2n Yz ->w2n key+size+7<=w2n tab ->mapped s ->Ya s(strlit "t")tab ->Ya s(strlit "key")key ->FLOOKUP(locals s)(strlit "value")=Some(Val value) ->evaluate(Yi guestFn_htab_set,s)=(Some(panSem.Return ret),t) ->YaP t hp r \/exists nodes order stop,Yo t stop/\aligned 3 stop/\YaP t stop(relocated_row r hp nodes order).
Proof.
intros a tab size(Ready&Shape)Heap Al Lim Older M T K V Run.
destruct Shape as[Empty|(pos&frontier&live&tag&slots&root&Pos&Row)].
{ left;exact(proj2(Yd6B s t hp r value ret Ready Empty M T V Run)). }
set(cap:=YcX a).
destruct(classical_dec(slots=[] /\w2n frontier=cap))as[(-> &Full)|Spare].
- assert(Q:YoU tab hp(array_keys a)(array_nodes a)(array_order a)cap(Qas.table_stride r)key size).
{ pose proof(proj1 Row)as Lay;pose proof Lay as((_&NR&_) &KL&_).
destruct Ready as(_&_&_&_&_&_&_&End&_).
change(w2n tab+88<=w2n(array_keys a))in KL;change(w2n(array_nodes a)+(cap+1)*32<=w2n(array_order a))in NR.
pose proof(proj1(proj1 Lay))as Lo;change(w2n tab+88<=w2n(array_nodes a))in Lo.
change(w2n(array_order a)+(cap+1)*8<=w2n hp)in End.
split;[apply Ybkz;lia|split;[lia|apply(Ybl1 s tab(array_keys a)(array_nodes a)(array_order a)pos size(Qas.table_stride r)cap key Lay);[apply Ybkz;lia|lia]]]. }
exact(Yd6E s t hp r pos frontier live tag root key value ret Ready Pos Row Full Heap Al Lim Q M T K V Run).
- left;pose proof Row as(Lay&Head&Pool&Bal&Nx&Rest);change(0<w2n frontier<=cap)in Nx.
assert(Room:Yd6h frontier slots cap).
{ intro E;subst slots;assert(Ne:w2n frontier<>cap)by tauto.
unfold YtN in Bal;assert(Z:(w2n pos=?0)=false)by(apply N.eqb_neq;lia);rewrite Z in Bal;change(w2n frontier=2*w2n pos+0)in Bal.
unfold cap,YcX in*;lia. }
destruct Ready as(Base&Width&Step&Min&Ak&An&Ao&End&Rep).
assert(Fit:w2n key+size<=dimword 64)by(pose proof(w2n_lt tab);lia).
destruct(Yd6o s t r pos frontier live tag slots root value key ret Base An Pos Row Room(or_intror Older)Fit M T V K Width Run)as[Old|(p&d&New)].
+split;[exact(conj Base(conj Width(conj Step(Yd5y t r hp _ _ _ _ _ _ Min Ak An Ao End Pos Old))))|right;do 6 eexists;exact(conj Pos Old)].
+pose proof Lay as((_&_&Limit) &_&_&Bound&_);change(w2n Yz)with 2952790016 in Limit.
assert(P:0<w2n(pos+n2w 1)%w)by(rewrite Yq;[lia|change(dimword 64)with 18446744073709551616;lia]).
split;[exact(conj Base(conj Width(conj Step(Yd5y t r hp _ _ _ _ _ _ Min Ak An Ao End P New))))|right;do 6 eexists;exact(conj P New)].
Qed.
End Qabh.
Module Qabi.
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
Import QJ Qaf Qbf Qc1 Qlj QbN QgO Qai QbE QG.
Import QgM QfZ Qck Qaa QlG QmD QmE Qjf Qdy QcQ Qdi QdO Qae QlI Qiw Qjm Qac Qdn Qgj QiU QaS QhS QfU QfF.
Import alignment.
Import QmC Qip Qdk Ql6 QmK QeW Qg8.
Import QkH Ql1.
Import QmM QmN.
Local Abbreviation union_body:= (Yi guestFn_htab_union_into).
Local Abbreviation setter:= (Yi guestFn_htab_set).
Import Qma Qfp Qaq Qgh QdB Qef QaH Qb3 Qnt Qeo Qk0 QgZ QjQ Qmc Qnb Qlu QjY Qlm Qjl QY QKb Qiv Qfh Qa3 Qs1 QaZu QaZg QIE QaI Qo0 Qcp QCD Qas Ql7 QXt QaJq.
Theorem Yd7E {F}(s t:state 64 F)r pos next live tag slots root:let a:=table_arrays_at r in let tab:=Yx r in let size:=Yau r in let stride:=table_stride r in let lanes:=table_lanes r in
let ks:=array_keys a in let ns:=array_nodes a in let ord:=array_order a in let cap:=YcX a in
aligned 3 ks ->YkF size ->memaddrs t=memaddrs s ->be t=be s ->
(forall b len cell,YZ r b len ->YB b len cell ->memory t cell=memory s cell) ->Yrl s r pos next live tag slots root ->Yrl t r pos next live tag slots root.
Proof.
intros a tab size stride lanes ks ns ord cap Al Width Dom Endian Same(Layout&Head&Pool&Balance&Nx&Bound& (Idx&Parents&Entries) &Part&Prefix).
change(YdI s tab ks ns ord pos size stride cap)in Layout;change(0<w2n next<=cap)in Nx.
assert(Step:stride=8*lanes)by reflexivity.
change(forall b n cell,YtA tab ks ns ord cap stride b n ->YB b n cell ->memory t cell=memory s cell)in Same.
pose proof Layout as((Floor&NR&OR) &KF&KN&Pc&Small&Len&Str&Ks&Ns&Count&Ord).
assert(Slot:forall off v,off<=80 ->Yan s tab off v ->Yan t tab off v).
{ intros off v O[D V];split;[rewrite Dom;exact D|unfold Yj;rewrite(Same tab 88 _(or_introl(conj eq_refl eq_refl)));[exact V|]].
unfold YB;rewrite Yq by(pose proof(w2n_lt ns);lia);lia. }
assert(AnyNode:forall i off,0<w2n i<w2n next ->off<32 ->memory t(YbQ ns i(n2w off))=memory s(YbQ ns i(n2w off))).
{ intros i off Valid O;apply(Same ns((cap+1)*32));[right;right;left;auto|].
assert(Of:w2n(n2w off:word 64)=off)by(rewrite w2n_n2w,N.mod_small;[reflexivity|change(off<18446744073709551616);lia]).
unfold YB;rewrite(Yri ns i(n2w off)cap ltac:(pose proof(w2n_lt ord);lia)ltac:(lia)ltac:(lia)),Of;lia. }
assert(Node:forall i off,live i ->off<32 ->memory t(YbQ ns i(n2w off))=memory s(YbQ ns i(n2w off)))by(intros;eapply AnyNode;auto).
assert(Routed:YuT t tab ns ord root size pos cap live tag(fun i=>Qlm.slot_address ks i stride)).
{ pose proof Idx as(_&_&_&_&_&_&Root&Tree&Rows).
split.
+split;[exact(proj1 Layout)|split;[exact Pc|]].
repeat first[split;[apply Slot;[lia|assumption]|]|split;[apply(Y0q s t ns ns root _ cap live tag Tree);intros i off Alive O;split;[apply Node;assumption|rewrite Dom;auto]|]].
intros j In;destruct(Rows j In)as(i&Read&Alive);exists i;split;[|exact Alive].
rewrite(Same ord((cap+1)*8));[exact Read|right;right;right;auto|].
unfold YB;rewrite(YMW ord j cap OR ltac:(lia));lia.
+set(bits:=n2w(size*8):word 64)in*.
assert(Tree0:Yq8 s ns bits live tag)by(unfold bits;rewrite<-word_mul_n2w;exact(proj1 Tree)).
apply(Ybaw s t ns ns bits live tag Tree0(fun i=>Qlm.slot_address ks i stride)(fun i=>Qlm.slot_address ks i stride));[| |exact Part|exact Prefix].
*intros i side Alive _;unfold Ykl;destruct side;rewrite Node by(assumption||lia);reflexivity.
*intros i q Alive Tag Cut;pose proof(Bound i Alive)as Valid.
assert(Fit:w2n ks+(cap+1)*stride<dimword 64)by(pose proof(w2n_lt ns);lia).
destruct(Yblm ks i size stride lanes cap Al Step Small ltac:(lia)Fit)as(_&Cells).
assert(A:Qlm.slot_address ks i stride=(ks+i*n2w stride)%w).
{ unfold Qlm.slot_address,byte_offset;rewrite<-(n2w_w2n i)at 2;rewrite word_mul_n2w;reflexivity. }
assert(J:w2n q/8<size).
{ unfold bits in Cut;rewrite w2n_n2w in Cut;apply N.Div0.div_lt_upper_bound;pose proof(N.mod_le(size*8)(dimword 64)ltac:(discriminate));lia. }
unfold YcU,Yhv,mem_load_byte;rewrite Dom,Endian,A.
rewrite(Same ks((cap+1)*stride));[reflexivity|right;left;auto|apply Cells;exists(w2n q/8);auto]. }
split.
- change(YdI t tab ks ns ord pos size stride cap);pose proof(proj1 Layout)as Range;unfold YdI;repeat first[assumption|solve[eapply Slot;[lia|assumption]]|split;[apply Slot;[lia|assumption]|]|split;[assumption|]].
- split;[|].
+intros off v Cases;apply Slot;[destruct Cases as[[= -> ->]|[[= -> ->]|[[= -> ->]|[= -> ->]]]];lia|apply Head;exact Cases].
+split.
*destruct Pool as(H&U&All&Links);split;[apply Slot;[lia|exact H]|split;[exact U|split;[exact All|]]].
apply(YcTY s t ns slots Links);intros i I;apply AnyNode;[rewrite Forall_forall in All;exact(proj1(All i I))|lia].
*split;[exact Balance|split;[exact Nx|split;[exact Bound|]]].
split;[|exact(proj2 Routed)];split;[exact(proj1 Routed)|split].
-- pose proof Idx as(_&_&_&_&_&_&_& (Tree&Top&_) &_).
exact(Yd27 s(memory t)ns ns root(n2w size*n2w 8)%w live tag Parents Tree Top Node).
-- intros j J;destruct(Entries j J)as(i&E&I&Tag&Back);exists i;split.
++change(memory t(Yfq ord j)=Word i);rewrite(Same ord((cap+1)*8));[exact E|right;right;right;auto|].
unfold YB;rewrite(YMW ord j cap OR ltac:(lia));lia.
++split;[exact I|split;[exact Tag|change(YfW(memory t)ns i 16=j);unfold YfW;rewrite Node by(exact I||lia);exact Back]].
Qed.
End Qabi.
Module QeQ.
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
Import QJ Qaf Qbf Qc1 Qlj QbN QgO Qai QbE QG.
Import QgM QfZ Qck Qaa QlG QmD QmE Qjf Qdy QcQ Qdi QdO Qae QlI Qiw Qjm Qac Qdn Qgj QiU QaS QhS QfU QfF.
Import alignment.
Import QmC Qip Qdk Ql6 QmK QeW Qg8.
Import QkH Ql1.
Import QmM QmN.
Local Abbreviation union_body:= (Yi guestFn_htab_union_into).
Local Abbreviation setter:= (Yi guestFn_htab_set).
Import Qma Qfp Qaq Qgh QdB Qef QaH Qb3 Qnt Qeo Qk0 QgZ QjQ Qmc Qnb Qlu QjY Qlm Qjl QY QKb Qiv Qfh Qa3 Qs1 QaZu QaZg QIE QaI Qo0 Qcp QCD Qas Ql7 QXt QaJq QaP Qabi QCw Qkt Qbh.
Lemma Yeq {F}(s t:state 64 F)hp r:YaP s hp r ->memaddrs t=memaddrs s ->be t=be s ->
(forall b len cell,YZ r b len ->YB b len cell ->memory t cell=memory s cell) ->YaP t hp r.
Proof.
intros((Base&Width&Wide&Rep) &Shape)Dom Byte Same;pose proof Rep as(Min&Al&An&Ao&End&pos&next&live&slots&Layout&_).
split.
- split;[exact Base|split;[exact Width|split;[exact Wide|exact(YlA s t hp hp _ _ _(table_lanes r)_ Rep(N.le_refl _)Width eq_refl Dom Byte Same)]]].
- destruct Shape as[Empty|(p&q&vl&tag&free&root&Pos&Linked)].
+left;unfold Yd7,Yj in*.
rewrite(Same(Yx r)88 _(or_introl(conj eq_refl eq_refl)));[exact Empty|].
destruct Layout as((Floor&NR&OR) &_);unfold YB;rewrite Yq by(pose proof(w2n_lt(array_nodes(table_arrays_at r)));lia);lia.
+right;exists p,q,vl,tag,free,root;split;[exact Pos|exact(Yd7E s t r p q vl tag free root Al Width Dom Byte Same Linked)].
Qed.
Lemma Yd7F {F}(s t:state 64 F)hp changed other:YaP s hp other ->Yaw(YZ other)changed ->memaddrs t=memaddrs s ->be t=be s ->YvQ(YD2 changed)(memory s)(memory t) ->YaP t hp other.
Proof.
intros Row Sep D B W;apply(Yeq s t hp other Row D B).
intros b len addr Seg Cell;apply W;apply(Yd4z changed b len addr);[intros c k e n[-> ->]S;exact(Sep b len e n Seg S)|exact Cell].
Qed.
End QeQ.
Module Qabj.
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
Import QT QU QN Qaw Qat QaE Qxa QnU QeP QQ QbM Ql2 QgQ QY Qak.
Open Scope N_scope.
Local Opaque evaluate Yh.
Import Qae Qg1 QZ Qad QaG QaL QaY Qay Qak QaC QN QT QgA Qos Qa5 Qbc Qa0 Qap Qi6 Qbb Qmk Qgy QnU QdO QlC QiO Qnl Qvk Qeo Qef QaH QxB Qph Qy3 Qdi QPu QLC QuW QdI QcQ Qou Qac QSs QRW QSF Qv2 QSG QyO QLR.
Import Parameters.
Import Qgj QeW Qs6 QPK QgZ QSp Qx4 Qfh QTa Qs1 QSH Qa3.
Import alignment.
Import Qas QTI QaI Ql5 Qfh QKb QTB QgH QaA Qa9 QQL QJC QK3 Qk0 QT6 QTQ QTC Qs1 QTp Qy5 QCG Qkt QIE QjQ QWT QWU QCD QUi QXl QcQ QeW QXx QXu Qcp Qo0 QD0 QfF QX7 QXm QX4 QfV Qb3 Qme QabV QSl Qaq QfU QYN Qabg Qabh Qp2 QeQ Qbh QVz.
Lemma Yd7G {F}(s t:state 64 F)hp stop row peer ns ord:Ybd s hp peer ->Ybd t stop(relocated_row row hp ns ord) ->Yaw(YZ peer)row ->Yaw(YZ peer)(relocated_row row hp ns ord).
Proof.
intros(Base&Width&Wide&Rep)(_&_&_&Min&Ak&An&Ao&End&pos&next&live&slots&Layout&_)Old.
pose proof Layout as((H&NR&OR) &KL&KN&_).
intros b len c n Seg Target;pose proof(Ycw s hp _ _ _ _ Rep Base Wide b len Seg)as(_&_&Below).
destruct Target as[(-> & ->)|[(-> & ->)|[(-> & ->)|(-> & ->)]]].
- apply(Old b len(Yx row)88 Seg);left;auto.
- left;exact Below.
- left;cbn[relocated_row table_arrays_at array_keys array_nodes]in KN|-*;lia.
- left;cbn[relocated_row table_arrays_at array_keys array_nodes array_order]in KN,NR|-*;lia.
Qed.
Theorem Yd7H {F}(s t:state 64 F)hp r peer key value ret:YaP s hp r ->YaP s hp peer ->Yaw(YZ peer)r ->Yo s hp ->aligned 3 hp ->w2n hp<=w2n Yz ->w2n key+Yau r+7<=w2n(Yx r) ->mapped s ->Ya s(strlit "t")(Yx r) ->Ya s(strlit "key")key ->Ya s(strlit "value")value ->evaluate(Yi guestFn_htab_set,s)=(Some(panSem.Return ret),t) ->YaP t hp peer/\(YaP t hp r \/exists ns ord stop,Yo t stop/\aligned 3 stop/\
YaP t stop(relocated_row r hp ns ord) /\Yaw(YZ peer)(relocated_row r hp ns ord)).
Proof.
intros Row Peer Apart Ptr Al Limit Older M T K V Run.
pose proof(Yd7C s t hp r key value ret Row Ptr Limit Older M T K V Run)as W.
pose proof Peer as((Base&Width&Wide&Contents) &_).
split.
- apply(Yeq s t hp peer Peer(proj1(evaluate_invariants _ _ _ _ Run))(proj1(proj2(proj2(evaluate_invariants _ _ _ _ Run))))).
intros b len c Seg Own;destruct(Ycw s hp _ _ _ _ Contents Base Wide b len Seg)as(Low&Len&Top).
exact(W b len c Low Len Top(proj1(Yfk _ _)Apart b len Seg)Own).
- destruct(Yd7D s t hp r key(Word value)ret Row Ptr Al Limit Older M T K V Run)as[Same|(ns&ord&stop&Hp&Align&New)].
+left;exact Same.
+right;exists ns,ord,stop;exact(conj Hp(conj Align(conj New(Yd7G s t hp stop r peer ns ord(proj1 Peer)(proj1 New)Apart)))).
Qed.
End Qabj.
Module QZW.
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
Import QT QU QN Qaw Qat QaE Qxa QnU QeP QQ QbM Ql2 QgQ QY Qak.
Open Scope N_scope.
Local Opaque evaluate Yh.
Import Qae Qg1 QZ Qad QaG QaL QaY Qay Qak QaC QN QT QgA Qos Qa5 Qbc Qa0 Qap Qi6 Qbb Qmk Qgy QnU QdO QlC QiO Qnl Qvk Qeo Qef QaH QxB Qph Qy3 Qdi QPu QLC QuW QdI QcQ Qou Qac QSs QRW QSF Qv2 QSG QyO QLR.
Import Parameters.
Import Qgj QeW Qs6 QPK QgZ QSp Qx4 Qfh QTa Qs1 QSH Qa3.
Import alignment.
Import Qas QTI QaI Ql5 Qfh QKb QTB QgH QaA Qa9 QQL QJC QK3 Qk0 QT6 QTQ QTC Qs1 QTp Qy5 QCG Qkt QIE QjQ QWT QWU QCD QUi QXl QcQ QeW QXx QXu Qcp Qo0 QD0 QfF QX7 QXm QX4 QfV Qb3 Qme QabV QSl Qaq QfU QYN Qabg Qabh Qp2 QeQ Qbh QVz QCw.
Lemma Yd7I {F}(t:state 64 F)r hp ns ord stop base bytes:Ybd t stop(relocated_row r hp ns ord) ->w2n base+bytes<=w2n hp ->YV base bytes(Yx r)88 ->Yaw(fun b n=>b=base/\n=bytes)(relocated_row r hp ns ord).
Proof.
intros(_&_&_&Min&Ak&An&Ao&End&pos&next&live&slots&Layout&_)Below Header.
pose proof Layout as((H&NR&OR) &KL&KN&_).
intros b len c n[-> ->]Target;destruct Target as[(-> & ->)|[(-> & ->)|[(-> & ->)|(-> & ->)]]].
- exact Header.
- left;exact Below.
- left;cbn[relocated_row table_arrays_at array_keys array_nodes]in KN|-*;lia.
- left;cbn[relocated_row table_arrays_at array_keys array_nodes array_order]in KN,NR|-*;lia.
Qed.
Lemma Yd7J r child:w2n child+280<=dimword 64 ->Yaw(fun b n=>b=child/\n=280)r ->
~YD2 r(child+n2w 176)%w/\ ~YD2 r(child+n2w 272)%w.
Proof.
intros Room Apart;split;apply(Yd4z r child 280);try exact Apart;unfold YB;rewrite Yq by lia;lia.
Qed.
End QZW.
Module QjS.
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
Import QT QU QN Qaw Qat QaE Qxa QnU QeP QQ QbM Ql2 QgQ QY Qak.
Open Scope N_scope.
Local Opaque evaluate Yh.
Import Qae Qg1 QZ Qad QaG QaL QaY Qay Qak QaC QN QT QgA Qos Qa5 Qbc Qa0 Qap Qi6 Qbb Qmk Qgy QnU QdO QlC QiO Qnl Qvk Qeo Qef QaH QxB Qph Qy3 Qdi QPu QLC QuW QdI QcQ Qou Qac QSs QRW QSF Qv2 QSG QyO QLR.
Import Parameters.
Import Qgj QeW Qs6 QPK QgZ QSp Qx4 Qfh QTa Qs1 QSH Qa3.
Import alignment.
Import Qas QTI QaI Ql5 Qfh QKb QTB QgH QaA Qa9 QQL QJC QK3 Qk0 QT6 QTQ QTC Qs1 QTp Qy5 QCG Qkt QIE QjQ QWT QWU QCD QUi QXl QcQ QeW QXx QXu Qcp Qo0 QD0 QfF QX7 QXm QX4 QfV Qb3 Qme QabV QSl Qaq QfU QYN Qabg Qabh Qp2 QeQ Qbh QVz QCw Qabj QZW Qby.
Lemma YqF {F}(s:state 64 F)hp stop r:w2n hp<=w2n stop ->YaP s hp r ->YaP s stop r.
Proof.
intros H((Base&W&S&Min&Ak&An&Ao&End&Rest) &Link).
exact(conj(conj Base(conj W(conj S(conj Min(conj Ak(conj An(conj Ao(conj(N.le_trans _ _ _ End H)Rest))))))))Link).
Qed.
End QjS.
Module QZp.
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
Import Qvz QBW QbU Qfe QwF.
Open Scope N_scope.
Import Qd5 Qsk Qx3 Qak QY QN QT QU QbZ Qbk Qat QaC.
Import QG3 Qvz FrameIterationWork Qeh Qfe.
Import QcZ Qto QcY Qa5 Qa8 QCo QCp Qba QFH QGK Qju Qyi QJ QiD.
Import Qa2 ProtectedGlobal Qde QGD QGh Qf9.
Import Qf5 Qd2 Qi1 Qjo QbV Qbl QQ QGW QnO QbD QZ QIN QzM QxC QdG Qe5 QaJ Qah Qac QbG Qui QqB.
Local Opaque evaluate.
Import QcP Qq5 QaK Qb4 Qay QdM Qbf Qaf QG.
Import SourceSemantics.
Import Qaj Qam Qag Qcc Qbt QbX Qbu Qao QaU Qct Qw2 Qq5 QbG QcP QD5 QnJ QjM QbC QgP QJm QcZ Qab QNd QWG Qdd QaA5 QgI Q89 QdN QA0 Qbe QcD QaA3 Qbn Qap QaG QaL Qn3 Qdj QbY QhO QQB QaA8 QjO Qax Qbj QaO Qbw QZ Qmy QaA9.
Import asm.
Import panLang.
Import Qga Q1p QVq.
Import Parameters.
Import QoM QBc QrE Qt4 Qaa QJs QJx QQv Qbv QwY Qzv QbG QjC Qaj Qav.
Import SourceSemantics Parameters.
Import QaEr Quf QKd QqG QCM QNJ QNZ QtK QQ7 QaEu QaP QaEv Qc6 Qgg QvB QaMq Qa4 Qbf QaMn Qvu QaMu Qi0 QaMo QaMv QaN4 QzI QaI QjS Qae Qcp Qas Qad.
Definition Yd7K {F}(s:state 64 F)tab:=exists hp r,Yo s hp/\w2n hp<=w2n Yz/\Yx r=tab/\Ybd s hp r.
Lemma Yd7L {F}(s t:state 64 F)field holder tab key addr r:mapped s ->YDU s field holder tab key ->Yd7K s tab ->w2n Yz<=w2n addr ->evaluate(Yi guestFn_htab_set,s)=(r,t) ->Yaf r ->memory t addr=memory s addr.
Proof.
intros M Fields(hp&row&Ptr&Limit& <- &Row)High Run Flow.
destruct(YcNj s t r(proj1 M)Run Flow)as(rv& ->).
unfold YDU in Fields;destruct(YUy field)as[[g off]name];destruct Fields as(_&_&_&T&K&V).
exact(YLl s t hp row key(n2w 1)rv Row Ptr Limit M T K V Run addr High).
Qed.
Definition Yd7M {F}(en:state 64 F)addr:=forall site s xs b ls rt,reached YaI en site s ->YN site(strlit "htab_set")xs ->QJ.entry_call s(strlit "htab_set")xs b ls rt ->forall field h tab key,YDU(set_locals ls(dec_clock s))field h tab key ->
(YcPT(set_locals ls(dec_clock s))tab \/Yd7K(set_locals ls(dec_clock s))tab) \/Ye0 b(set_locals ls(dec_clock s))addr.
Theorem Yd7N input ctxt s0 k en addr initial:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start YaI en ->scratchStart<=w2n addr ->Yge en addr ->Yd7M en addr ->YcOa en addr initial.
Proof.
intros D start Root Floor Order Htab.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YR guestAst _ s0 D)]).
assert(Base:base_addr start=n2w sourceBase)by exact(Yae _ _ _ D).
refine(YcP4 input ctxt s0 k en addr initial D Root Floor _ _).
- intros site xs Here u b ls rt r t Visit Prior Enter E Flow.
assert(Cu:code u=Yh)by(rewrite(Ylt _ _ _ _ Visit),(Ylt _ _ _ _ Root);exact(proj1 M)).
destruct(YcNf en u site xs(YP _ _(proj1 M)_ _ Root)Visit Here)as(field& ->).
destruct(YAl u field b ls rt Cu Enter)as(-> &h&tab&key&Fields&_).
destruct(Htab _ _ _ _ _ _ Visit Here Enter field h tab key Fields)as[Layout|Writes].
+assert(Mu:mapped(set_locals ls(dec_clock u)))by(split;[exact Cu|change(memaddrs u=ordinaryDomain);rewrite(YbD _ _ _ _ Visit),(YbD _ _ _ _ Root);exact(proj2 M)]).
destruct Layout as[Fresh|Linked];unfold YmB in*;[rewrite(YcPU _ t field h tab key addr r Mu Fields Fresh Floor E Flow)|rewrite(Yd7L _ t field h tab key addr r Mu Fields Linked Floor E Flow)];exact Prior.
+unfold YmB in*;rewrite(Yg3 _(set_locals ls(dec_clock u))addr Cu Writes(_,_) (reached_root _ _) (Qbt.checked_callee _ _ _ _ _ _ Cu Enter)r t E);exact Prior.
- intros site xs Here u b ls rt r t Visit Prior Enter E Flow.
pose proof(Yn _ _ _ _ _ _ Root Visit)as All;assert(Lane:=YcP1 start u site xs _ ls rt M Base All Here Enter).
destruct(Order _ _ Visit(YbqN _ _ _ Here(or_intror eq_refl)))as[(lo&hi&_&Sp&Bound)(hp&fp&sp&Ptr&Ordered)].
assert(Arenas:YcOO(set_locals ls(dec_clock u))addr).
{ destruct(proj2 Ptr)as(_&S);change(FLOOKUP(globals u)(strlit "scratch_ptr")=Some(ValWord sp))in S.
rewrite S in Sp;injection Sp as<-;exists hp,fp,sp;exact(conj Ptr(conj Ordered(proj2 Bound))). }
assert(Fields:YcON(set_locals ls(dec_clock u))).
{ split;[|exact Lane];intros i e st val In Seen Read.
assert(Cs:code u=Yh)by exact(YP _ _(proj1 M)_ _ All).
pose proof Enter as(vs&Args&Look&Tick);pose proof(Yaj _ _ _ _ _ _ _ _ _ Cs decoder_code Look)as Eq;subst b.
exact(YcOY start u st site xs _ ls rt i e val(proj1 M)
(YZG input ctxt s0 k D)All Here Enter Seen Read). }
unfold YmB in*;rewrite(YcOQ start u t site xs b ls rt r addr M Base All Here Enter Floor Arenas Fields E Flow);exact Prior.
Qed.
End QZp.
Module Qabk.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QdU QaC QT QN QU Qak Qdr Qap Qac QaY Qaw Qfi QgQ QaO.
Open Scope N_scope.
Local Opaque Yh evaluate.
Import Qou Qec QY QaG QcJ.
Import asm.
Import QQc Quc QaL QjU QQA Qg5 Qeo Qbc QSd QIp QQ QbR Qa1 Qat QaE QfN Qr5 QJ QQ6 QaAr Qae QaH Qos Qx4 QaAs Qef QaAt Qad QaAw QaAx Qjl QaAy Qk0 QaAz QaAq QaB0 QaB1 QgZ QaB2 QPK Qa30 QaAl QaJQ QaJR.
Lemma Yd7O {F} (s u t:state 64 F)tab current r:code s=Yh ->Ya s(strlit "t")tab ->Yan s tab 24 current ->YbXN s tab current ->Yam YNf s=true ->evaluate(truncate_body,dec_clock s)=(None,u) ->evaluate(YS7,s)=(r,t) ->r<>Some TimeOut ->Ya u(strlit "t")tab/\Yan u tab 24(current-n2w 1)%w.
Proof.
intros Code T Count Layout On Body Loop Good.
destruct(YaXy s u t r Code On Body Loop Good)as(args&ls&sh&entry&fin&_&Fr&_&Delete&Out&Arg).
pose proof(f_equal(@memory 64 F)Fr:memory entry=memory s)as Mem.
pose proof(f_equal(@memaddrs 64 F)Fr:memaddrs entry=memaddrs s)as Dom.
assert(CodeE:code entry=Yh)by(rewrite(f_equal(@code 64 F)Fr:code entry=code s);exact Code).
assert(CountE:Yan entry tab 24 current)by(unfold Yan,Yj;rewrite Dom,Mem;exact Count).
pose proof(YbXP entry fin tab current CodeE(Arg tab T)CountE(YbXO s entry _ _ Mem Dom Layout)Delete)as New.
split;[unfold Ya;rewrite(proj1(YaXx(dec_clock s)u Code Body));exact T|].
unfold Yan,Yj;rewrite(f_equal(@memory 64 F)Out:memory u=memory fin),(f_equal(@memaddrs 64 F)Out:memaddrs u=memaddrs fin);exact New.
Qed.
End Qabk.
Module Qabl.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QdU QaC QT QN QU Qak Qdr Qap Qac QaY Qaw Qfi QgQ QaO.
Open Scope N_scope.
Local Opaque Yh evaluate.
Import Qou Qec QY QaG QcJ.
Import asm.
Import QQc Quc QaL QjU QQA Qg5 Qeo Qbc QSd QIp QQ QbR Qa1 Qat QaE QfN Qr5 QJ QQ6 QaAr Qae QaH Qos Qx4 QaAs Qef QaAt Qad QaAw QaAx Qjl QaAy Qk0 QaAz QaAq QaB0 QaB1 QaB2 QaAl QaJQ QaJR Qabk Qa2z Qcp Qo0 Qfh QaI Qas QjQ QaJt Qby Qdi Qa3 QKb QPK QgZ Qa30.
Lemma Yd7P {F}(s:state 64 F)hp r:Ybd s hp r ->Yan s(Yx r)24(Yaa(memory s)(Yx r)24).
Proof.
intros(_&_&_&_&_&_&_&_&pos&next&live&slots&Layout&_).
destruct Layout as(_&_&_&_&_&_&_&_&_& (D&Cell) &_);unfold Yaa,Yj in*;rewrite Cell;exact(conj D Cell).
Qed.
Lemma Yd7Q {F}(s:state 64 F)hp r current:Ybd s hp r ->Yj s(Yx r)24=Word current ->0<w2n current ->YbXN s(Yx r)current/\YaaE s(Yx r)(Yau r).
Proof.
intros(_&_&_&_&_&_&_&_&pos&next&live&slots&Layout&_&_&_&_&_&Shape)Cell Positive.
destruct Layout as(_&_&_&_&_&Len&_&_&Ns& (_&Count) &_);rewrite Cell in Count;injection Count as Eq;subst pos.
destruct Shape as[(Zero&_)|(Pos&root&tag&Index&_)].
{ rewrite Zero in Positive;change(0<0)in Positive;lia. }
split;[exact(YbXR _ _ _ _ _ _ _ _ _ _ Positive Index)|].
destruct Index as(_&_&_&_&_&_&Root& (Tree&Top&_) &_).
do 2 eexists;exists live,tag;split;[intros off w[E|[E|E]];injection E as -> ->;first[exact Len|exact Ns|exact Root]|auto].
Qed.
Theorem Yd7R {F}(start finish:state 64 F)hp row saved n price r k:YaP start hp row ->Yaa8 start(Yx row)saved n ->Yau row+32<dimword 64 ->YaZy(YNS(n2w 1)(Yau row*8))(Yau row)=Some price ->evaluate(YS7,start)=(r,finish) ->r<>Some TimeOut ->source_work YI YS7 start=Some k ->k<=7+(7+(27+price))*n.
Proof.
intros Live Header Fit Calc Run Good Work;set(tab:=Yx row)in*.
pose proof Header as(M0&T0&N0&_).
eapply(Ynt YI YNf truncate_body(fun s j=>truncate_reached start s/\ evaluate(YS7,s)=(r,finish) /\ Yaa8 s tab saved j) (27+price));
[|exact(conj(truncate_first start) (conj Run Header))|exact Run|exact Good|exact Work].
intros s j v res u(Reach&Loop&Mapped&T&N&D&current&Cell& ->)Guard NZ Clock Body Ok.
pose proof(Yaa5 _ _ _ _ _ T N D Cell Guard NZ)as Above.
destruct(Yd6A start s hp row saved M0 T0 N0 Live Reach)as(_&_&_&Ready&Shape).
destruct(Yd7Q s hp row current Ready Cell ltac:(lia))as(Layout&Ordered).
split;[intros h W;exact(YaaF(dec_clock s)tab(Yau row)price Mapped T Fit Ordered Calc res u h Body Ok W)|].
destruct res as[res|];[destruct res;try lia;exfalso;eapply Yaa6;exact Body|].
assert(On:Yam YNf s=true).
{ unfold Yam;rewrite Guard;cbn[ValWord];destruct(bool_decide(v=n2w 0))eqn:Z;[apply bool_decide_spec in Z;contradiction|].
destruct(clock s=?0)eqn:C;[apply N.eqb_eq in C;lia|reflexivity]. }
destruct(Yd7O s u finish tab current r(proj1 Mapped)T(conj D Cell)Layout On Body Loop Good)as(Tu&Du&New).
set(next:=(current-n2w 1)%w)in*.
assert(Rank:w2n next+1=w2n current)by(unfold next;rewrite word_sub_w2n by(apply WORD_LS;change(1<=w2n current);lia);change(w2n current-1+1=w2n current);lia).
destruct(YaXx(dec_clock s)u(proj1 Mapped)Body)as(Loc&_).
exists(w2n next-w2n saved);split;[lia|split;[eapply truncate_next;eassumption|]].
split.
{ change(evaluate(While YNf truncate_body,s)=(r,finish))in Loop;rewrite evaluate_eqn in Loop;cbn[evaluate_body]in Loop;rewrite Guard in Loop;cbn[ValWord]in Loop.
destruct(bool_decide(v=n2w 0))eqn:Z;[apply bool_decide_spec in Z;contradiction|];destruct(clock s=?0)eqn:X;[apply N.eqb_eq in X;lia|].
cbn[negb]in Loop;rewrite fix_clock_evaluate,Body in Loop;exact Loop. }
split;[exact(YQ truncate_body(dec_clock s)u None Body Mapped)|split;[unfold Ya;rewrite Loc;exact T|split;[unfold Ya;rewrite Loc;exact N|]]].
split;[rewrite(proj1(evaluate_invariants _ _ _ _ Body));exact D|exists next;split;[exact New|reflexivity]].
Qed.
Theorem Yd7S {F}(s:state 64 F)hp row saved price:mapped s ->Ya s(strlit "t")(Yx row) ->Ya s(strlit "n")saved ->YaP s hp row ->Yau row+32<dimword 64 ->YaZy(YNS(n2w 1)(Yau row*8))(Yau row)=Some price ->QcT.YbM s(Yi guestFn_htab_truncate)
(15+(7+(27+price))*(w2n(Yaa(memory s)(Yx row)24)-w2n saved)).
Proof.
intros M T N Live Fit Calc.
set(excess:=w2n(Yaa(memory s)(Yx row)24)-w2n saved).
replace(15+(7+(27+price))*excess)with(5+(1+((7+(7+(27+price))*excess)+2)))by lia.
apply Yaa9;intros v Read t u k Run Good Work.
set(en:=set_var(strlit "stride")v s)in*.
apply(Yd7R en u hp row saved excess price t k);try assumption.
- apply(Yib s en hp row);[unfold en,Yl,set_var;destruct s;reflexivity|exact Live].
- destruct(Yd7P s hp row(proj1 Live))as(D&Cell).
split;[exact M|split;[apply Yat;[discriminate|exact T]|split;[apply Yat;[discriminate|exact N]|split;[exact D|eexists;split;[exact Cell|reflexivity]]]]].
Qed.
Definition Yd7T size excess:=option_map(fun price=>15+(7+(27+price))*excess)(YaZy(YNS(n2w 1)(size*8))size).
Theorem Yd7U {F}(s:state 64 F)hp row saved bound:mapped s ->Ya s(strlit "t")(Yx row) ->Ya s(strlit "n")saved ->YaP s hp row ->Yau row+32<dimword 64 ->Yd7T(Yau row)(w2n(Yaa(memory s)(Yx row)24)-w2n saved)=Some bound ->QcT.YbM s(Yi guestFn_htab_truncate)bound.
Proof.
intros M T N Live Fit Quote;unfold Yd7T in Quote;destruct(YaZy _ _)as[price|]eqn:Q;[injection Quote as<-|discriminate].
exact(Yd7S s hp row saved price M T N Live Fit Q).
Qed.
End Qabl.
Module Qabm.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map.
Import string.
Import extra.
Import option.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QU QQ QgQ QbR QaaO QaJs QaaP Qou Qby Qak Qjl QaJn QaP QXt QaaQ QaZW QYh QaZV QaJr QaJq QjQ QaZd QaY QaL Qaw QT QN Qr5 Qa1 Qay Qbc QaMw QpU QY.
Open Scope N_scope.
Local Opaque evaluate.
Import Qac Qcp Qkt QaI Qas Qo0 Ql5 QaP Qabl.
Lemma Yd7V {F}(s t:state 64 F)hp row:mapped s ->Ya s(strlit "t")(Yx row) ->YaP s hp row ->evaluate(truncate_body,s)=(None,t) ->YvQ(YD2 row)(memory s)(memory t).
Proof.
intros M T Row Run;destruct(YaXx s t(proj1 M)Run)as(_&ret& (args&ls&sh&en&last&Lookup&At&Vars&Del&End&Tab) &_).
destruct(Yib s en hp row At Row)as(Ready&_).
assert(Code:code en=Yh)by(rewrite(f_equal(@code 64 F)At:code en=code s);exact(proj1 M)).
intros addr Out;rewrite(f_equal(@memory 64 F)End:memory t=memory last),(YvN en last row hp ret Ready Code(Tab _ T)Del addr Out),(f_equal(@memory 64 F)At:memory en=memory s);reflexivity.
Qed.
Theorem Yd7W {F}(s t:state 64 F)hp row:mapped s ->Ya s(strlit "t")(Yx row) ->YaP s hp row ->evaluate(YS7,s)=(None,t) ->YaP t hp row/\YvQ(YD2 row)(memory s)(memory t).
Proof.
remember(clock s)as fuel;revert s Heqfuel;induction fuel as[fuel IH]using(well_founded_induction N.lt_wf_0).
intros s ->Map T Row Run.
change(evaluate(While YNf truncate_body,s)=(None,t))in Run;rewrite evaluate_eqn in Run;cbn[evaluate_body]in Run.
destruct(eval s YNf)as[[[v]| | ]|]eqn:G;try discriminate Run.
destruct(negb(bool_decide(v=n2w 0)))eqn:Take in Run;[|injection Run as<-;split;[exact Row|intros a _;reflexivity]].
destruct(clock s=?0)eqn:C in Run;[discriminate Run|];rewrite fix_clock_evaluate in Run.
destruct(evaluate(truncate_body,dec_clock s))as[[exit|]u]eqn:Body in Run.
{ destruct exit;try discriminate Run;exfalso;first[exact(Yd32 _ _ Body)|exact(Yaa6 _ _ Body)]. }
assert(Dec:YaP(dec_clock s)hp row)by(apply(Yib s _ hp row);[unfold Yl,dec_clock;destruct s;reflexivity|exact Row]).
destruct(Yd69(dec_clock s)u hp row Map T Dec Body)as(Loc&Next).
pose proof(Yd7V(dec_clock s)u hp row Map T Dec Body)as First.
pose proof(evaluate_clock _ _ _ _ Body)as Clock;change(clock u<=clock s-1)in Clock;apply N.eqb_neq in C.
destruct(IH(clock u)ltac:(lia)u eq_refl(YQ _ _ _ _ Body Map)ltac:(unfold Ya;rewrite Loc;exact T)Next Run)as(Final&More).
split;[exact Final|intros addr Out;rewrite(More addr Out);exact(First addr Out)].
Qed.
Theorem Yd7X {F}(s t:state 64 F)hp row ret:mapped s ->Ya s(strlit "t")(Yx row) ->YaP s hp row ->evaluate(Yi guestFn_htab_truncate,s)=(Some(panSem.Return ret),t) ->YaP t hp row/\YvQ(YD2 row)(memory s)(memory t).
Proof.
intros M T Row Run.
destruct(returned_decl _ _ _ _ _ _ _ Run)as(v&fin&_&Tail& ->).
set(entry:=set_var(strlit "stride")v s)in*.
destruct(Ydv YS7(panLang.Return(panLang.Const(n2w 0)))entry fin ret(fun a b w=>Yd37 YNf truncate_body a b w eq_refl)Tail)as(u&Loop&End).
rewrite evaluate_eqn in End;cbn[evaluate_body eval]in End;destruct(_<=?_)in End;[injection End as _<-|discriminate End].
assert(RowEn:YaP entry hp row)by(apply(Yib s entry hp row);[unfold entry,Yl,set_var;destruct s;reflexivity|exact Row]).
destruct(Yd7W entry u hp row M(Yat s(strlit "stride")v(strlit "t")_ ltac:(discriminate)T)RowEn Loop)as(L&W).
split;[apply(Yib u _ hp row);[unfold Yl,empty_locals;destruct u;reflexivity|exact L]|exact W].
Qed.
End Qabm.
Module Qabn.
Import Base Classical.
Import words.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import Ast.
Import QG QN QT QU QQ QJ Qab QaMw QaZ QgQ Q42 QaaR QaaS QaaT QYh Qby QaP.
Open Scope N_scope.
Local Opaque evaluate Yh.
Import QY Qae Qak QcS QpU QCL Qmf QeP QcJ Qap Qat QaE Qa0 QaJv QaJt Qr5 QaAl QQ6 Qab1 Qcp QeQ Qabm Qabl Qkt Qas Qbh Qfh Qa2z Qos Qac.
Theorem Yd7Y {F}(s t:state 64 F)child ti ni hp row price k:mapped s ->Ya s(strlit "child")child ->Yx row=Yaa(memory s)child ti ->YaP s hp row ->Yau row+32<dimword 64 ->YaZy(YNS(n2w 1)(Yau row*8))(Yau row)=Some price ->evaluate(YVY ti ni,s)=(None,t) ->source_work YI(YVY ti ni)s=Some k ->locals t=locals s/\YaP t hp row/\YvQ(YD2 row)(memory s)(memory t) /\
k<=24+(7+(27+price))*Yd66(memory s)child ti ni.
Proof.
intros Map Child Addr Live Fit Calc Run Work.
set(tab:=Yaa(memory s)child ti)in*;set(saved:=Yaa(memory s)child ni).
destruct(YCf _ _ _ _ _ Run Work)as(vs&b&ls&sh&rv&z&j&Args&L&Call&J& -> & ->).
change(extra.OPT_MMAP(eval s)[Yk4 ti;Yk4 ni]=Some vs)in Args;cbn[extra.OPT_MMAP]in Args.
destruct(eval s(Yk4 ti))as[x|]eqn:A;try discriminate Args.
destruct(eval s(Yk4 ni))as[y|]eqn:B;try discriminate Args;injection Args as<-.
destruct(YcPE s child ti x Child A)as(_& ->);destruct(YcPE s child ni y Child B)as(_& ->).
unfold lookup_code in L;rewrite(proj1 Map),truncate_decl in L;destruct(_&&_)%bool in L;[injection L as<- <- <-|discriminate L].
lazymatch type of Call with evaluate(_,?st)=_=>set(en:=st)in*end.
assert(Row:YaP en hp row)by(apply(YhF s en hp row);[reflexivity|reflexivity|reflexivity|exact Live]).
assert(Tab:Ya en(strlit "t")(Yx row))by(rewrite Addr;reflexivity).
pose proof(Yd7S en hp row saved price Map Tab eq_refl Row Fit Calc(Some(panSem.Return rv))z j Call ltac:(discriminate)J)as Bound.
destruct(Yd7X en z hp row rv Map Tab Row Call)as(Kept&Frame).
split;[reflexivity|split;[apply(YhF z _ hp row);[reflexivity|reflexivity|reflexivity|exact Kept]|split;[exact Frame|]]].
unfold Yd66;fold tab saved;change(9+j<=24+(7+(27+price))*(w2n(Yaa(memory s)tab 24)-w2n saved)).
change(j<=15+(7+(27+price))*(w2n(Yaa(memory s)(Yx row)24)-w2n saved))in Bound;rewrite Addr in Bound;lia.
Qed.
End Qabn.
Module QAJ.
Import Base Classical.
Import words.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QG QN QT QU QQ QJ Qab QaMw QaZ QgQ Q42 QaaR QaaS QaaT QYh Qby QaP.
Open Scope N_scope.
Local Opaque evaluate Yh.
Import QY Qae Qak QcS QpU Qmf QeP QcJ Qap Qat QaE Qa0 QaJv QaJt Qr5 QaAl QQ6 Qab1 Qcp QeQ Qabm Qabl Qkt Qas Qbh Qfh Qa2z Qos Qac Qabn QCw QaI Qaq Qa3 QZ Qdi Qdc QCL Qab2 QaMx QaJa.
Definition Yd7Z {F}(start:state 64 F):=forall s child,reached QG.entry_call start(Yi guestFn_rollback_child_access)s ->Ya s(strlit "child")child ->exists hp account storage,~YD2 account(child+n2w 176)%w/\
Yx account=Yaa(memory s)child 168/\Yx storage=Yaa(memory s)child 176/\
Yau account=20/\Yau storage=52/\YaP s hp account/\YaP s hp storage/\
Yaw(YZ storage)account.
Theorem Yd7a {F}(start:state 64 F):mapped start ->Yd7Z start ->YcPG start.
Proof.
intros Map Rows caller child ti ni entry Prefix Ch Reach Mem m tab saved T N Paid Live.
assert(J:exists bytes,@Yd3C F tab bytes m).
{ unfold tab,m;destruct Prefix as[(-> & -> &Here)|(-> & -> &s&Here&A)].
- destruct(Rows caller child Here Ch)as(hp&account&storage&Outside&Ac&St&A20&S52&AR&SR&Away).
rewrite<-Ac;eexists;apply Yd68;exact(proj2 AR).
- assert(C:Ya s(strlit "child")child)by(unfold Ya in*;rewrite(YhL _ _ _ _ A)in Ch;exact Ch).
destruct(Rows s child Here C)as(hp&account&storage&Outside&Ac&St&A20&S52&AR&SR&Away).
pose proof(path_mapped _ _ _ _ Map Here)as M.
destruct(YaL YI(YVY 168 264)s)as(j&J).
destruct(Yd7Y s caller child 168 264 hp account 8234 j M C Ac AR ltac:(rewrite A20;reflexivity)ltac:(rewrite A20;vm_compute;reflexivity)A J)as(Loc&AM&Write&AC).
pose proof(Yd7F s caller hp account storage SR Away(proj1(evaluate_invariants _ _ _ _ A))(proj1(proj2(proj2(evaluate_invariants _ _ _ _ A))))Write)as SM.
assert(Slot:Yaa(memory caller)child 176=Yaa(memory s)child 176).
{ unfold Yaa;f_equal;exact(Write _ Outside). }
rewrite Slot,<-St;eexists;apply Yd68;exact(proj2 SM). }
destruct J as(bytes&Journal).
destruct(Yd67 tab bytes saved m Journal)as(fuel&n&Calc&Cap&Delta).
left;eexists _,_,n;split;[exact Calc|rewrite reflected_heap_node_limit in Cap;change(N.of_nat n<=18446744073709551616);lia].
Qed.
End QAJ.
Module Qdv.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QT QN QU QbU Qa2 Qbt Qbk QdL Qi7 QaP Qap QZ QY QaF Qjx Qeh QaK QaJ FrameIterationWork QJ Qac.
Open Scope N_scope.
Import Parameters.
Import QkP QaA Qc0 Qbo QQ Qag ProtectedGlobal QbX Qae Qad Qaa.
Definition Yl2:=List.map strlit["heap_ptr";"bs";"ts"].
Example table_helper_keys:forallb(fun k=>forallb(entry_ok k(Ydx Y7Y))(functions guestAst))Yl2=true.
Proof. vm_compute;reflexivity. Qed.
Local Opaque dispatcher evaluate Yh.
End Qdv.
Module QLW.
Import Qar QaV Qgs Qai QfD QZ Qha Qg3.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ Qaf QaN Qeu Qag QcG Qe6 Qfk Qc1 Qdq QbN Qbr QdJ QU QaS Qdx Qc4 ProtectedGlobal Qbv Qck Qax.
Open Scope N_scope.
Import Parameters.
Import Qa7 Qbi Qf3 QbC QbE QfC Qay Qam QaZ Qah Qak QQ Qaa Qbz QaT Qda Qfy Qf2 Qdg QeG Qbw QaX QG Qa4 Qae Qad Qao QbL.
Import SourceSemantics.
Import Qab Qaj QcU QeB Qbd QbQ Qd4 QaQ QaH Qdn QZ Qbj QG Qc6 QdQ QeK QcC.
Local Opaque guestAst Yh.
Import Qem.
Import lemmas.
Import Qav QY QU Qaw Qak QZ Qdl Qc9 QcE QfB QaT Qbi QeL QbC Qft Qf8 QdS Qgb Qbj Qab Qam QcV Qah Qhb Qgm Qg6 Qge Qhj QfY Qhl Qg0 Qhn Qhg Qg4 Qho Qhf QgD QgL QeV QfW QgW Qan Qhu Qhw QaM Qhk Qhq Qcn QhE QhA QhB Qgi QaB QhG Qhx QcO Qg9 QdK Qay QhJ Qht Qg7 QgX QgY Qbp Qcf Qd9 Qbz Qfj Qau Qag QhM QbW QeC Qhp Qgz QbT QhY Qb2 QhR Qd7 Qhh QhV Qhc QhX QhZ QhP QeR Qfx Qcq QhL Qdw Qdp Qex Qac Qaz QfA Qff Qa9 Qas Qb7 QeS Qev Qf0 QaD QbA QaW Qdc Qdy Qa3 QfV Qh3 Qb3 Qaq.
Import alignment.
Import Qcm Qbs Qf6 Qeb Qbq Qb1 Qgr QcK QiS.
Lemma Yd7b {F}(s t:state 64 F)bs pl rows n bo arr tx log builder addr:mapped s ->Ya1 s bs pl rows n bo arr tx log builder ->96<=w2n addr ->w2n addr+20<=w2n bs ->Ya s(strlit "addr")addr ->evaluate(YdZ 8 "addr",s)=(None,t) ->Ya1 t bs pl rows n bo arr tx log builder/\
forall b len a,Ydo(Ybq bs pl rows n log bo arr builder tx)tx b len ->YB b len a ->memory t a=memory s a.
Proof.
intros M G Low High Addr Run;pose proof G as(hp&old&fresh&H&Al&End&BsFit&TxFit&Bs&Ts&Block&Tx&Unique&Gr&Bounds).
set(row:=Build_record_table 8 20 24 32).
assert(Member:List.In row tx_rows)by(left;reflexivity).
destruct(Ybn s tx tx_rows fresh row Tx Member)as(pre&item&post&_& (Slot&_)).
destruct(Ylk s t 8 "addr" tx(Yx item)addr(proj1 M)Ts Slot Addr Run)as(en&fin&rv&T&K&V&Entry&Body&Exit).
assert(Ge:Ya1 en bs pl rows n bo arr tx log builder)by(change(Ya1(Yl en)bs pl rows n bo arr tx log builder);rewrite Entry;exact G).
assert(Se:Yj en tx(record_offset row)=Word(Yx item))by(change(Yj(Yl en)tx(record_offset row)=Word(Yx item));rewrite Entry;exact(proj2 Slot)).
assert(Me:mapped en)by(change(mapped(Yl en));rewrite Entry;exact M).
assert(Fit:w2n bs+80<=dimword 64)by(pose proof(w2n_lt tx);lia).
destruct(Yd0T en fin bs pl rows n bo arr tx log builder row(Yx item)addr(n2w 1)rv Ge Member Se Me T K V
ltac:(change(w2n addr+20<=dimword 64);lia) (Yxw bs pl rows n log bo arr builder tx addr 20 Low High Fit)Body)as(Done&Words).
split;[change(Ya1(Yl t)bs pl rows n bo arr tx log builder);rewrite Exit;exact Done|].
intros b len a O C;change(memory(Yl t)a=memory(Yl s)a);rewrite Exit,<-Entry;exact(Words b len a O C).
Qed.
End QLW.
Module Qwr.
Import Qar QjR Qcm Qaz QaV Qgs Qai QfD QZ Qha Qg3.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ Qaf QaN Qeu Qag QcG Qe6 Qfk Qc1 Qdq QbN Qbr QdJ QU QaS Qdx Qc4 ProtectedGlobal Qbv Qck Qax.
Open Scope N_scope.
Import Parameters.
Import Qa7 Qbi Qf3 QbC QbE QfC Qay Qam QaZ Qah Qak QQ Qaa Qbz QaT Qda Qfy Qf2 Qdg QeG Qbw QaX QG Qa4 Qae Qad Qao QbL.
Import SourceSemantics.
Import Qab Qaj QcU QeB Qbd QbQ Qd4 QaQ QaH Qdn QZ Qbj QG Qc6 QdQ QeK QcC.
Local Opaque guestAst Yh.
Import Qem.
Import lemmas.
Import Qav QY QU Qaw Qak QZ Qdl Qc9 QcE QfB QaT Qbi QeL QbC Qft Qf8 QdS Qgb Qbj Qab Qam QcV Qah Qhb Qgm Qg6 Qge Qhj QfY Qhl Qg0 Qhn Qhg Qg4 Qho Qhf QgD QgL QeV QfW QgW Qan Qhu Qhw QaM Qhk Qhq Qcn QhE QhA QhB Qgi QaB QhG Qhx QcO Qg9 QdK Qay QhJ Qht Qg7 QgX QgY Qbp Qcf Qd9 Qbz Qfj Qau Qag QhM QbW QeC Qhp Qgz QbT QhY Qb2 QhR Qd7 Qhh QhV Qhc QhX QhZ QhP QeR Qfx Qcq QhL Qdw Qdp Qex Qac Qaz QfA Qff Qa9 Qas Qb7 QeS Qev Qf0 QaD QbA QaW Qdc Qdy Qa3 QfV Qh3 Qb3 Qaq.
Import alignment.
Import Qcm Qbs Qf6 Qeb Qbq Qb1 Qgr QcK QiS QgG QbB QLW Qof QiH QpV Qp3 QGu Qbm.
Lemma returning_ext_target {F}(s t:state 64 F)ret:code s=Yh ->evaluate(Y4z,s)=(Some(panSem.Return ret),t) ->exists target,Ya s(strlit "target")target.
Proof.
intros C Run;change(evaluate(DecCall(strlit "code")(Comb[One;One])(strlit "ext_code_of")[Var Local(strlit "target")](local_tail Y4z),s)=(Some(panSem.Return ret),t))in Run.
destruct(Ybb _ _ _ _ _ _ _ _ Run)as(vs&pc&ls&rt&v&z&u&Args&Look&_).
cbn[extra.OPT_MMAP eval]in Args;destruct(FLOOKUP(locals s)(strlit "target"))as[arg|]eqn:Arg;[injection Args as<-|discriminate Args].
assert(Fn:FLOOKUP Yh(strlit "ext_code_of")=Some([(strlit "addr",One)],(Yi guestFn_ext_code_of,Comb[One;One])))by(vm_compute;reflexivity).
unfold lookup_code in Look;rewrite C,Fn in Look;destruct(_&&_)%bool eqn:Check;[|discriminate Look].
apply andb_true_iff in Check as(_&Sh);apply bool_decide_spec in Sh;inversion Sh as[|a a' l l' Shape Nil];subst.
destruct(Yfh arg(eq_sym Shape))as[target ->];exists target;exact Arg.
Qed.
Import QBY.
Definition Yd7c {F}(sys codefin fin:state 64 F)(ret:v 64):Prop:=exists ready last,reached(Yi guestFn_process_unchecked_system_transaction)sys Yll ready/\Yl ready=Yl codefin/\evaluate(Yll,ready)=(Some(panSem.Return ret),last) /\Yl fin=Yl last/\clock fin=clock last.
Definition Yd7d {F}(sys result fin:state 64 F)(target:word 64)(ret:v 64):Prop:=exists lookup codefin cv,reached(Yi guestFn_process_unchecked_system_transaction)sys(Yi guestFn_get_code)lookup/\
evaluate(Yi guestFn_get_code,lookup)=(Some(panSem.Return cv),codefin) /\Ya lookup(strlit "addr")target/\Yd7c sys codefin fin ret/\
forall hp,Yo result hp ->w2n hp<=w2n Yz ->exists next,Yo lookup next/\w2n hp<=w2n next<=w2n Yz/\FLOOKUP(globals lookup)(strlit "ts")=FLOOKUP(globals result)(strlit "ts") /\memaddrs lookup=memaddrs result/\be lookup=be result/\(forall a,w2n a+8<=w2n hp ->memory lookup a=memory result a).
Theorem Yd7e input ctxt s0 k sys fin lower bs pl rows n bo arr ret:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start(Yi guestFn_process_unchecked_system_transaction)sys ->YD QG.entry_call start lower ->YC QG.entry_call start lower ->lower<=clock sys ->evaluate(Yi guestFn_process_unchecked_system_transaction,sys)=(Some(panSem.Return ret),fin) ->sourceBase<=w2n bs ->FLOOKUP(globals sys)(strlit "bs")=Some(ValWord bs) ->YFH sys bs pl rows n bo arr ->exists mid mark after target tx log builder,evaluate(Qc2.fresh_tx_call,sys)=(None,mid) /\
Ya sys(strlit "target")target/\Yl mark=Yl mid/\Ya mark(strlit "addr")target/\
evaluate(YdZ 8 "addr",mark)=(None,after) /\Ya1 after bs pl rows n bo arr tx log builder/\
(forall b len a,Ydo(Ybq bs pl rows n log bo arr builder tx)tx b len ->YB b len a ->memory after a=memory mid a) /\
w2n(YE bs)+64<=w2n tx/\96<=w2n target/\w2n target+24<=w2n bs/\reached(Yi guestFn_process_unchecked_system_transaction)sys(YmT(Yi guestFn_get_account_optional))after/\exists result value,evaluate(YmT(Yi guestFn_get_account_optional),after)=(Some(panSem.Return value),result) /\Yd7d sys result fin target ret.
Proof.
intros D start At U P Cut Run Base Bs Init;assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YR guestAst _ s0 D)]).
pose proof(path_mapped _ _ _ _ M At)as Ms;pose proof(Yae _ _ _ D)as Bs0.
change(evaluate(Seq Qc2.fresh_tx_call Y4z,sys)=(Some(panSem.Return ret),fin))in Run.
destruct(YaD Qc2.fresh_tx_call _ _ _ _ eq_refl Run)as(mid&Fresh&Tail).
assert(R:reached QG.entry_call start Qc2.fresh_tx_call sys)by(eapply reached_child;[exact At|apply seq_left_run]).
destruct(YczY start sys mid lower bs pl rows n bo arr M Bs0 R U P Cut Fresh Base Bs Init)as(tx&log&builder&Ready).
assert(EndKey:w2n(YE bs)+64<=w2n tx).
{ pose proof Init as(h&lo&b&buf&olds&Ptr&_&_&_&_&_&_&_&_&Bounds).
pose proof Ready as(stop&old&new&_&_&_&_&_&_&Ts&_).
destruct(YtW start sys mid lower M Bs0 R U P Cut Fresh)as(v&H&T&_).
unfold Yo in H;rewrite Ptr in H;injection H as<-;rewrite Ts in T;injection T as<-.
apply(proj2(proj2(Bounds(YE bs)64 ltac:(right;right;right;left;left;left;split;reflexivity)))).
}
pose proof(YQ _ _ _ _ Fresh Ms)as Mm.
destruct(returning_ext_target mid fin ret(proj1 Mm)Tail)as(target&Key).
assert(KeyS:Ya sys(strlit "target")target).
{ destruct(Yc5 sys mid None _ _ Fresh)as(sub&lk&rk&vk&fk&En&Body&Fr&Names).
unfold Ya in Key|-*;rewrite Names in Key;exact Key. }
destruct(YcRU start sys target(proj1 M)At KeyS)as(g&Member&Actual).
destruct(YcRX start sys g M Bs0 At Member)as(ptr&G&Lo&_);rewrite Actual in G;injection G as<-.
destruct(Y7D input ctxt s0 k sys target D At KeyS)as(owner&B&Hi);rewrite Bs in B;injection B as<-.
assert(Fn:FLOOKUP(code mid)(strlit "ext_code_of")=Some([(strlit "addr",One)],(Yi guestFn_ext_code_of,Comb[One;One])))by(rewrite(proj1 Mm);vm_compute;reflexivity).
change(evaluate(DecCall(strlit "code")(Comb[One;One])(strlit "ext_code_of")[Var Local(strlit "target")](local_tail Y4z),mid)=(Some(panSem.Return ret),fin))in Tail.
assert(Mid:reached(Yi guestFn_process_unchecked_system_transaction)sys Y4z mid)by(eapply reached_child;[apply reached_root|exact(seq_right_run _ _ _ _ Fresh)]).
destruct(YKa _ _ _ _ _ _ _ _ _ _ Mid Tail)as(vs&pc&ls&rt&ev&ef&last&Args&Look&SiteEx&Call&Post&Running&Exit).
cbn[extra.OPT_MMAP eval]in Args;rewrite Key in Args;injection Args as<-.
unfold lookup_code in Look;rewrite Fn in Look;destruct(_&&_)%bool in Look;[injection Look as<- <- <-|discriminate Look].
destruct(YcvL _ _ _ _ target ev SiteEx(proj1 Mm)eq_refl Call)as(mark&after&result&value&lookup&codefin&cv&Addr&Frame&Mark&AfterAt&After&Site&Code&CodeKey&Ef&Credit&Slice&Memory&Carry).
assert(Done:Yd7c sys codefin fin ret).
{ lazymatch type of Running with evaluate(_,?ready)=_=>exists ready,last end;split;[exact Post|split;[exact Ef|split;[exact Running|split;[exact Exit|]]]].
destruct(Ybb _ _ _ _ _ _ _ _ Tail)as(vs1&b1&ls1&rt1&val1&end1&last1&A1&L1&E1&T1&Close).
cbn[extra.OPT_MMAP eval]in A1;rewrite Key in A1;injection A1 as<-.
unfold lookup_code in L1;rewrite Fn in L1;destruct(_&&_)%bool in L1;[injection L1 as<- <- <-|discriminate L1].
rewrite Call in E1;injection E1 as<- <-;change(evaluate(Yll,set_var(strlit "code")ev(set_locals(locals mid)ef))=(Some(panSem.Return ret),last1))in T1;change(evaluate(Yll,set_var(strlit "code")ev(set_locals(locals mid)ef))=(Some(panSem.Return ret),last))in Running;rewrite Running in T1;injection T1 as<-;now rewrite Close.
}
assert(Cont:Yd7d sys result fin target ret)by(exists lookup,codefin,cv;split;[exact Site|split;[exact Code|split;[exact CodeKey|split;[exact Done|intros hp;exact(Memory hp Mm)]]]]).
assert(Gm:Ya1 mark bs pl rows n bo arr tx log builder)by(change(Ya1(Yl mark)bs pl rows n bo arr tx log builder);rewrite Frame;exact Ready).
assert(Map:mapped mark)by(change(mapped(Yl mark));rewrite Frame;exact Mm).
destruct(Yd7b mark after bs pl rows n bo arr tx log builder target Map Gm ltac:(unfold sourceBase in Lo;lia)ltac:(lia)Addr Mark)as(Result&Kept).
exists mid,mark,after,target,tx,log,builder;split;[exact Fresh|split;[exact KeyS|split;[exact Frame|split;[exact Addr|split;[exact Mark|split;[exact Result|]]]]]].
split;[|split;[exact EndKey|split;[unfold sourceBase in Lo;lia|split;[exact Hi|split;[exact AfterAt|exists result,value;auto]]]]].
intros b len a O Cell;rewrite(Kept b len a O Cell);change(memory(Yl mark)a=memory mid a);rewrite Frame;reflexivity.
Qed.
End Qwr.
Module Q6r.
Import Qaz QaV Qgs Qai QfD QZ Qha Qg3.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ Qaf QaN Qeu Qag QcG Qe6 Qfk Qc1 Qdq QbN Qbr QdJ QU QaS Qdx Qc4 ProtectedGlobal Qbv Qck Qax.
Open Scope N_scope.
Import Parameters.
Import Qa7 Qbi Qf3 QbC QbE QfC Qay Qam QaZ Qah Qak QQ Qaa Qbz QaT Qda Qfy Qf2 Qdg QeG Qbw QaX QG Qa4 Qae Qad Qao QbL.
Import SourceSemantics.
Import Qab Qaj QcU QeB Qbd QbQ Qd4 QaQ QaH Qdn QZ Qbj QG Qc6 QdQ QeK QcC.
Local Opaque guestAst.
Local Transparent Yh.
Import Qem.
Import lemmas.
Import Qav QY QU Qaw Qak QZ Qdl Qc9 QcE QfB QaT Qbi QeL QbC Qft Qf8 QdS Qgb Qbj Qab Qam QcV Qah Qhb Qgm Qg6 Qge Qhj QfY Qhl Qg0 Qhn Qhg Qg4 Qho Qhf QgD QgL QeV QfW QgW Qan Qhu Qhw QaM Qhk Qhq Qcn QhE QhA QhB Qgi QaB QhG Qhx QcO Qg9 QdK Qay QhJ Qht Qg7 QgX QgY Qbp Qcf Qd9 Qbz Qfj Qau Qag QhM QbW QeC Qhp Qgz QbT QhY Qb2 QhR Qd7 Qhh QhV Qhc QhX QhZ QhP QeR Qfx Qcq QhL Qdw Qdp Qex Qac Qaz QfA Qff Qa9 Qas Qb7 QeS Qev Qf0 QaD QbA QaW Qdc Qdy Qa3 QfV Qh3 Qb3 Qaq.
Import alignment.
Import Qcm Qbs Qf6 Qeb Qbq Qb1 Qgr QcK QiS QgG QbB QLW Qof QiH QpV Qp3 QGu Qbm Qwr Qvb QxH Qcy QdQ Q41 QjR.
Theorem Yd7f input ctxt s0 k sys fin lower bs pl rows n bo arr ret:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start(Yi guestFn_process_unchecked_system_transaction)sys ->YD QG.entry_call start lower ->YC QG.entry_call start lower ->lower<=clock fin ->evaluate(Yi guestFn_process_unchecked_system_transaction,sys)=(Some(panSem.Return ret),fin) ->sourceBase<=w2n bs ->FLOOKUP(globals sys)(strlit "bs")=Some(ValWord bs) ->YFH sys bs pl rows n bo arr ->exists st last rv target tx log builder,reached(Yi guestFn_process_unchecked_system_transaction)sys block_lookup_tail st/\
evaluate(block_lookup_tail,st)=(Some(panSem.Return rv),last) /\lower<=clock last/\
Ya st(strlit "addr")target/\w2n(YE bs)+64<=w2n tx/\96<=w2n target/\w2n target+24<=w2n bs/\Ya1 st bs pl rows n bo arr tx log builder/\
(exists owner,Yo sys owner/\ (112<=w2n owner ->block_prefix_frame sys st owner)) /\
exists result,Yl result=Yl last/\Yd7d sys result fin target ret.
Proof.
intros D start At U P Cut Run Base Bs Init;assert(M:mapped start).
{ split;[change(code s0=Yh);unfold Yh;exact(evaluate_decls_functions _ guestAst s0 D)|exact(YR guestAst _ s0 D)]. }
destruct(Yd7e input ctxt s0 k sys fin lower bs pl rows n bo arr ret D At U P ltac:(pose proof(evaluate_clock _ _ _ _ Run);lia)Run Base Bs Init)as(mid&mark&after&target&tx&log&builder&Fresh&Target&Frame&Addr&Mark&Group&_&KeyEnd&Low&High&AfterAt&result&value&Tail&Cont).
destruct(ProofBatch0049.Qvb.YcaR start sys mid mark after target M(Yae _ _ _ D)At Fresh Frame Addr Mark)as(owner&hp&src&frontier&Ma&OwnerLo&Span&Span' &Hi&Ts&H&Src&Live&Later).
set(wr:=Build_record_table 16 20 24 32).
destruct(Later wr ltac:(unfold wr;cbn[tx_rows List.tl List.In];tauto)ltac:(reflexivity|| (vm_compute;discriminate)))as(tab&stop& (Field&Fit&ks&ns&ord&half&Lay&Head&Empty&_) &_).
assert(AddrA:Ya after(strlit "addr")target).
{ destruct(Yc5 mark after None _ _ Mark)as(pc&l&sh&v&m&Ent&Ev&Eq&Names);unfold Ya;rewrite Names;exact Addr. }
destruct(Ycvy _ _ after result owner tab target value AfterAt(proj1 Ma)Ts Field Empty AddrA Tail)as(second&st&last&rv&SecondAddr&Entry&Second&St&Read&Final).
assert(Ms:mapped second)by(change(mapped(Yl second));rewrite Entry;exact Ma).
assert(Gs:Ya1 second bs pl rows n bo arr tx log builder)by(change(Ya1(Yl second)bs pl rows n bo arr tx log builder);rewrite Entry;exact Group).
destruct(Yd7b second st bs pl rows n bo arr tx log builder target Ms Gs Low ltac:(lia)SecondAddr Second)as(Post&Keep).
assert(AddrS:Ya st(strlit "addr")target).
{ destruct(Yc5 second st None _ _ Second)as(pc&l&sh&v&m&Ent&Ev&Eq&Names);unfold Ya;rewrite Names;exact SecondAddr. }
pose proof(YaO _ _ _ _ St)as End;rewrite Run,Read in End;cbn[snd]in End.
assert(Enough:lower<=clock last)by lia.
assert(SecondOwner:FLOOKUP(globals second)(strlit "ts")=Some(ValWord owner)).
{ change(FLOOKUP(globals(Yl second))(strlit "ts")=Some(ValWord owner));now rewrite Entry. }
assert(SecondHeap:Yo second hp).
{ change(Yo(Yl second)hp);now rewrite Entry. }
pose proof(Ycw9 start sys mid mark after second st target lower owner hp M(Yae _ _ _ D)At Fresh Frame Addr Mark Entry SecondAddr Second SecondOwner SecondHeap
U P ltac:(pose proof(evaluate_clock _ _ _ _ Run);lia))as Old.
exists st,last,rv,target,tx,log,builder;split;[exact St|split;[exact Read|split;[exact Enough|]]].
split;[exact AddrS|split;[exact KeyEnd|split;[exact Low|split;[exact High|split;[exact Post|]]]]].
split;[exists owner;exact Old|exists result;exact(conj Final Cont)].
Qed.
Theorem Yd7g input ctxt s0 k sys fin lower bs pl rows n bo arr ret:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start(Yi guestFn_process_unchecked_system_transaction)sys ->YD QG.entry_call start lower ->YC QG.entry_call start lower ->lower<=clock fin ->evaluate(Yi guestFn_process_unchecked_system_transaction,sys)=(Some(panSem.Return ret),fin) ->sourceBase<=w2n bs ->FLOOKUP(globals sys)(strlit "bs")=Some(ValWord bs) ->YFH sys bs pl rows n bo arr ->exists st last rv target tx log builder,reached(Yi guestFn_process_unchecked_system_transaction)sys block_lookup_tail st/\
evaluate(block_lookup_tail,st)=(Some(panSem.Return rv),last) /\lower<=clock last/\
Ya st(strlit "addr")target/\w2n(YE bs)+64<=w2n tx/\96<=w2n target/\w2n target+24<=w2n bs/\Ya1 st bs pl rows n bo arr tx log builder/\exists result,Yl result=Yl last/\Yd7d sys result fin target ret.
Proof.
intros D start At U P Cut Run Base Bs Init.
destruct(Yd7f input ctxt s0 k sys fin lower bs pl rows n bo arr ret
D At U P Cut Run Base Bs Init)as(st&last&rv&target&tx&log&builder&Site&Read&Enough&Addr&Order&Lo&Hi&Post&_&Continuation).
exists st,last,rv,target,tx,log,builder;exact(conj Site(conj Read(conj Enough(conj Addr(conj Order(conj Lo(conj Hi(conj Post Continuation)))))))).
Qed.
End Q6r.
Module Qog.
Import QaV Qgs Qai QfD QZ Qha Qg3.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ Qaf QaN Qeu Qag QcG Qe6 Qfk Qc1 Qdq QbN Qbr QdJ QU QaS Qdx Qc4 ProtectedGlobal Qbv Qck Qax.
Open Scope N_scope.
Import Parameters.
Import Qa7 Qbi Qf3 QbC QbE QfC Qay Qam QaZ Qah Qak QQ Qaa Qbz QaT Qda Qfy Qf2 Qdg QeG Qbw QaX QG Qa4 Qae Qad Qao QbL.
Import SourceSemantics.
Import Qab Qaj QcU QeB Qbd QbQ Qd4 QaQ QaH Qdn QZ Qbj QG Qc6 QdQ QeK QcC.
Local Opaque guestAst Yh.
Import Qem.
Import lemmas.
Import Qav QY QU Qaw Qak QZ Qdl Qc9 QcE QfB QaT Qbi QeL QbC Qft Qf8 QdS Qgb Qbj Qab Qam QcV Qah Qhb Qgm Qg6 Qge Qhj QfY Qhl Qg0 Qhn Qhg Qg4 Qho Qhf QgD QgL QeV QfW QgW Qan Qhu Qhw QaM Qhk Qhq Qcn QhE QhA QhB Qgi QaB QhG Qhx QcO Qg9 QdK Qay QhJ Qht Qg7 QgX QgY Qbp Qcf Qd9 Qbz Qfj Qau Qag QhM QbW QeC Qhp Qgz QbT QhY Qb2 QhR Qd7 Qhh QhV Qhc QhX QhZ QhP QeR Qfx Qcq QhL Qdw Qdp Qex Qac Qaz QfA Qff Qa9 Qas Qb7 QeS Qev Qf0 QaD QbA QaW Qdc Qdy Qa3 QfV Qh3 Qb3 Qaq.
Import alignment.
Import Qcm Qbs Qf6 Qeb Qbq Qb1 Qgr QcK QiS Qkn QfX Qao Qco Qcs QdA Qcn Qgc Qgn Qcz Qcy Qj5.
Import alignment.
Import QgN.
Theorem Yd7h input ctxt s0 k en last lower bs pl rows n bo arr tx log builder nib rv:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start after_block_read en ->FLOOKUP(globals en)YaH=Some(ValWord nib) ->w2n nib+64<=w2n bs ->YD QG.entry_call start lower ->YC QG.entry_call start lower ->Ya1 en bs pl rows n bo arr tx log builder ->w2n YG<=w2n bs ->evaluate(after_block_read,en)=(Some(panSem.Return rv),last) ->lower<=clock last ->Ya1 last bs pl rows n bo arr tx log builder.
Proof.
intros D start At Nib Nlo U P G Floor Run Time.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YR guestAst _ s0 D)]).
pose proof(Yae _ _ _ D)as Base;pose proof(YP _ _(proj1 M)_ _ At)as C.
pose proof G as(hp&old&fresh&Hp&Al&Hi&BsFit&TxFit&Bs&Ts&Block&Tx&Unique&Gr&Bounds).
assert(Old:forall x,w2n bs<=w2n x ->w2n x+8<=w2n hp ->memory last x=memory en x).
{ intros x L H;apply(YjW en last x rv C);[|exact Run].
apply(initialized_witness_word input ctxt s0 k en last hp nib x lower rv D At Hp Hi H Nib);try assumption;lia. }
destruct(Yhw after_block_read en last(w2n hp)rv C eq_refl eq_refl eq_refl(ex_intro _ hp(conj Hp(conj(N.le_refl _)Hi)))Run)as(next&H&Span).
assert(Range:Ygg en).
{ exists hp;split;[exact Hp|unfold YtC;change(w2n hp<=scratchStart)in Hi;assert(sourceBase<=w2n YG)by(vm_compute;discriminate);split;[lia|exact(conj Hi Al)]]. }
destruct(Ywf QG.entry_call start 0(proj1 M)Base(Yvw start M Base)(after_block_read,en)At eq_refl _ _ Run Logic.I(N.le_0_l _)Range)as(other&Ptr&_&_&Align).
unfold Yo in H;rewrite H in Ptr;injection Ptr as<-.
destruct(evaluate_invariants _ _ _ _ Run)as(Dom&_&Byte&_).
assert(Gl:Y2z en last).
{ intros g In;pose proof witness_withdrawal_globals as All;rewrite forallb_forall in All;specialize(All g In);apply andb_true_iff in All as(OK&Check);exact(Yar _ _ OK(_,en)C Check _ _ Run). }
apply(Yd4u en last bs pl rows n bo arr tx log builder hp next G Hp H Align Span);try assumption;apply Gl;unfold YwN;cbn[List.map List.In];tauto.
Qed.
End Qog.
Module QFI.
Import QaV Qgs Qai QfD QZ Qha Qg3.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ Qaf QaN Qeu Qag QcG Qe6 Qfk Qc1 Qdq QbN Qbr QdJ QU QaS Qdx Qc4 ProtectedGlobal Qbv Qck Qax.
Open Scope N_scope.
Import Parameters.
Import Qa7 Qbi Qf3 QbC QbE QfC Qay Qam QaZ Qah Qak QQ Qaa Qbz QaT Qda Qfy Qf2 Qdg QeG Qbw QaX QG Qa4 Qae Qad Qao QbL.
Import SourceSemantics.
Import Qab Qaj QcU QeB Qbd QbQ Qd4 QaQ QaH Qdn QZ Qbj QG Qc6 QdQ QeK QcC.
Local Opaque guestAst Yh.
Import Qem.
Import lemmas.
Import Qav QY QU Qaw Qak QZ Qdl Qc9 QcE QfB QaT Qbi QeL QbC Qft Qf8 QdS Qgb Qbj Qab Qam QcV Qah Qhb Qgm Qg6 Qge Qhj QfY Qhl Qg0 Qhn Qhg Qg4 Qho Qhf QgD QgL QeV QfW QgW Qan Qhu Qhw QaM Qhk Qhq Qcn QhE QhA QhB Qgi QaB QhG Qhx QcO Qg9 QdK Qay QhJ Qht Qg7 QgX QgY Qbp Qcf Qd9 Qbz Qfj Qau Qag QhM QbW QeC Qhp Qgz QbT QhY Qb2 QhR Qd7 Qhh QhV Qhc QhX QhZ QhP QeR Qfx Qcq QhL Qdw Qdp Qex Qac Qaz QfA Qff Qa9 Qas Qb7 QeS Qev Qf0 QaD QbA QaW Qdc Qdy Qa3 QfV Qh3 Qb3 Qaq.
Import alignment.
Import Qcm Qbs Qf6 Qeb Qbq Qb1 Qgr QcK QiS Qkn QfX Qao Qco Qcs QdA Qcn Qgc Qgn Qcz Qcy Qj5.
Import alignment.
Import QgN Qog.
Theorem Yd7i input ctxt s0 k sys en last lower bs pl rows n bo arr tx log builder rv:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start(Yi guestFn_process_unchecked_system_transaction)sys ->reached(Yi guestFn_process_unchecked_system_transaction)sys after_block_read en ->YD QG.entry_call start lower ->YC QG.entry_call start lower ->Ya1 en bs pl rows n bo arr tx log builder ->w2n YG<=w2n bs ->evaluate(after_block_read,en)=(Some(panSem.Return rv),last) ->lower<=clock last ->Ya1 last bs pl rows n bo arr tx log builder.
Proof.
intros D start Sys Site U P G Floor Run Time.
pose proof G as(hp&old&fresh&_&_&_&_&_&Bs&_).
destruct(Ycx3 input ctxt s0 k sys after_block_read en D Sys Site)as(owner&nib&B&Nib&Nlo).
rewrite Bs in B;injection B as<-.
exact(Yd7h input ctxt s0 k en last lower bs pl rows n bo arr tx log builder nib rv
D(Yn _ _ _ _ _ _ Sys Site)Nib Nlo U P G Floor Run Time).
Qed.
End QFI.
Module Q59.
Import QaV Qgs Qai QfD QZ Qha Qg3.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ Qaf QaN Qeu Qag QcG Qe6 Qfk Qc1 Qdq QbN Qbr QdJ QU QaS Qdx Qc4 ProtectedGlobal Qbv Qck Qax.
Open Scope N_scope.
Import Parameters.
Import Qa7 Qbi Qf3 QbC QbE QfC Qay Qam QaZ Qah Qak QQ Qaa Qbz QaT Qda Qfy Qf2 Qdg QeG Qbw QaX QG Qa4 Qae Qad Qao QbL.
Import SourceSemantics.
Import Qab Qaj QcU QeB Qbd QbQ Qd4 QaQ QaH Qdn QZ Qbj QG Qc6 QdQ QeK QcC.
Local Opaque guestAst Yh.
Import Qem.
Import lemmas.
Import Qav QY QU Qaw Qak QZ Qdl Qc9 QcE QfB QaT Qbi QeL QbC Qft Qf8 QdS Qgb Qbj Qab Qam QcV Qah Qhb Qgm Qg6 Qge Qhj QfY Qhl Qg0 Qhn Qhg Qg4 Qho Qhf QgD QgL QeV QfW QgW Qan Qhu Qhw QaM Qhk Qhq Qcn QhE QhA QhB Qgi QaB QhG Qhx QcO Qg9 QdK Qay QhJ Qht Qg7 QgX QgY Qbp Qcf Qd9 Qbz Qfj Qau Qag QhM QbW QeC Qhp Qgz QbT QhY Qb2 QhR Qd7 Qhh QhV Qhc QhX QhZ QhP QeR Qfx Qcq QhL Qdw Qdp Qex Qac Qaz QfA Qff Qa9 Qas Qb7 QeS Qev Qf0 QaD QbA QaW Qdc Qdy Qa3 QfV Qh3 Qb3 Qaq.
Import alignment.
Import Qcm Qbs Qf6 Qeb Qbq Qb1 Qgr QcK QiS Qkn QfX Qao Qco Qcs QdA Qcn Qgc Qgn Qcz Qcy Qj5.
Import alignment.
Import QgN QFI QsV QiQ.
Theorem Yd7j input ctxt s0 k sys st last lower bs pl rows n bo arr tx log builder target rv:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start(Yi guestFn_process_unchecked_system_transaction)sys ->reached(Yi guestFn_process_unchecked_system_transaction)sys block_lookup_tail st ->YD QG.entry_call start lower ->YC QG.entry_call start lower ->Ya1 st bs pl rows n bo arr tx log builder ->w2n YG<=w2n bs ->Ya st(strlit "addr")target ->96<=w2n target ->w2n target+20<=w2n bs ->evaluate(block_lookup_tail,st)=(Some(panSem.Return rv),last) ->lower<=clock(snd(evaluate(Yi guestFn_process_unchecked_system_transaction,sys))) ->Ya1 last bs pl rows n bo arr tx log builder.
Proof.
intros D start Sys Site U P G Floor Addr Low High Run Time.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YR guestAst _ s0 D)]).
pose proof(path_mapped _ _ _ _ M(Yn _ _ _ _ _ _ Sys Site))as Ms.
destruct(Ypq _ _ st last target rv Site(proj1 Ms)Addr Run)as[Eq|(en&fin&before&done_&v&AtMark&Entry&Key&Mark&Next&_&AtW&Read&Exit)].
- change(Ya1(Yl last)bs pl rows n bo arr tx log builder);rewrite Eq;exact G.
- assert(MarkG:Ya1 en bs pl rows n bo arr tx log builder)by(change(Ya1(Yl en)bs pl rows n bo arr tx log builder);rewrite Entry;exact G).
assert(Me:mapped en)by(change(mapped(Yl en));rewrite Entry;exact Ms).
destruct(Yd5G en fin bs pl rows n bo arr tx log builder target v Me MarkG Low High Key Mark)as(Fin&Kept).
assert(Gw:Ya1 before bs pl rows n bo arr tx log builder)by(change(Ya1(Yl before)bs pl rows n bo arr tx log builder);rewrite Next;exact Fin).
pose proof(YaO _ _ _ _ AtW)as End;rewrite Read in End;cbn[snd]in End.
pose proof(Yd7i input ctxt s0 k sys before done_ lower bs pl rows n bo arr tx log builder rv D Sys AtW U P Gw Floor Read ltac:(lia))as Gt.
change(Ya1(Yl last)bs pl rows n bo arr tx log builder);rewrite Exit;exact Gt.
Qed.
End Q59.
Module Qym.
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
Import Qpk Qmx Qfz Qa2 Qp8 Qpo Qjy QnL QoC Qp9 Qo2 QaN Ql4 QoK Qau Qrm Qpl Qrp QrP QrQ QrZ QqC Qoi Qax Qbj Qan Qkc Qcd Qj1 QmV QG QcU Qaj Qav QbL Qld Qll Qi3 Qao QaM Qcs Qco QfX QfR QsC Qbr.
Import QN QJ QbX Qaf Qbt ProtectedGlobal.
Import string.
Open Scope N_scope.
Import Qag Qcs.
Import Parameters.
Import Qco Qqp QaM Qow QqO Qao QbL Qld Qll Qax Qaa Qae Qad Qv6 QMQ QiU Qfl Qy8 Qrj.
Import alignment.
Import Qqs Qan Qkc QcU Qcd Qvi Qga QwQ QbC QaT Qaw.
Import panLang.
Definition Yd7k(p:prog 64):=match p with DecCall _ _ f[Var Local h;Var Global g;_]_=>bool_decide(f=strlit "memeq")&&bool_decide(h=strlit "code_hash")&&bool_decide(g=strlit "empty_code_hash")|_=>false end.
Example code_lookup_observer:forallb(YaG Yd7k writer_family)(functions guestAst)=true/\
forallb(YaG Yd7k Yjn)(functions guestAst)=true.
Proof. vm_compute;split;reflexivity. Qed.
Theorem YYq {F}(start s:state 64 F)hp:mapped start ->base_addr start=n2w sourceBase ->reached QG.entry_call start(Yi guestFn_get_code)s ->Yo s hp ->aligned 3 hp.
Proof.
intros M Base At H;destruct(YB1 Yd7k(proj1 code_lookup_observer)(proj2 code_lookup_observer)eq_refl eq_refl eq_refl start s(Yi guestFn_get_code)M Base eq_refl At)as(p&Ptr&_&_&Al).
unfold Yo in H;rewrite H in Ptr;injection Ptr as<-;exact Al.
Qed.
End Qym.
Module Q6L.
Import Qaz QaV Qgs Qai QfD QZ Qha Qg3.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ Qaf QaN Qeu Qag QcG Qe6 Qfk Qc1 Qdq QbN Qbr QdJ QU QaS Qdx Qc4 ProtectedGlobal Qbv Qck Qax.
Open Scope N_scope.
Import Parameters.
Import Qa7 Qbi Qf3 QbC QbE QfC Qay Qam QaZ Qah Qak QQ Qaa Qbz QaT Qda Qfy Qf2 Qdg QeG Qbw QaX QG Qa4 Qae Qad Qao QbL.
Import SourceSemantics.
Import Qab Qaj QcU QeB Qbd QbQ Qd4 QaQ QaH Qdn QZ Qbj QG Qc6 QdQ QeK QcC.
Local Opaque guestAst Yh.
Import Qem.
Import lemmas.
Import Qav QY QU Qaw Qak QZ Qdl Qc9 QcE QfB QaT Qbi QeL QbC Qft Qf8 QdS Qgb Qbj Qab Qam QcV Qah Qhb Qgm Qg6 Qge Qhj QfY Qhl Qg0 Qhn Qhg Qg4 Qho Qhf QgD QgL QeV QfW QgW Qan Qhu Qhw QaM Qhk Qhq Qcn QhE QhA QhB Qgi QaB QhG Qhx QcO Qg9 QdK Qay QhJ Qht Qg7 QgX QgY Qbp Qcf Qd9 Qbz Qfj Qau Qag QhM QbW QeC Qhp Qgz QbT QhY Qb2 QhR Qd7 Qhh QhV Qhc QhX QhZ QhP QeR Qfx Qcq QhL Qdw Qdp Qex Qac Qaz QfA Qff Qa9 Qas Qb7 QeS Qev Qf0 QaD QbA QaW Qdc Qdy Qa3 QfV Qh3 Qb3 Qaq.
Import alignment.
Import Qcm Qbs Qf6 Qeb Qbq Qb1 Qgr QcK QiS QgG QbB QLW Qof QiH QpV Qp3 QGu Qbm Qwr Qvb QxH Qcy QdQ Q6r Q59 QgN Qym.
Theorem Yd7l input ctxt s0 k sys fin lower bs pl rows n bo arr ret:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start(Yi guestFn_process_unchecked_system_transaction)sys ->YD QG.entry_call start lower ->YC QG.entry_call start lower ->lower<=clock fin ->evaluate(Yi guestFn_process_unchecked_system_transaction,sys)=(Some(panSem.Return ret),fin) ->sourceBase<=w2n bs ->FLOOKUP(globals sys)(strlit "bs")=Some(ValWord bs) ->YFH sys bs pl rows n bo arr ->w2n YG<=w2n bs ->exists lookup codefin cv target tx log builder,reached(Yi guestFn_process_unchecked_system_transaction)sys(Yi guestFn_get_code)lookup/\
evaluate(Yi guestFn_get_code,lookup)=(Some(panSem.Return cv),codefin) /\Ya lookup(strlit "addr")target/\
w2n(YE bs)+64<=w2n tx/\96<=w2n target/\w2n target+24<=w2n bs/\Ya1 lookup bs pl rows n bo arr tx log builder/\Yd7c sys codefin fin ret.
Proof.
intros D start At U P Cut Run Base Bs Init Floor.
destruct(Yd7g input ctxt s0 k sys fin lower bs pl rows n bo arr ret D At U P Cut Run Base Bs Init)as(st&last&rv&target&tx&log&builder&Site&Read&Enough&Addr&KeyEnd&Low&High&G&result&Final&lookup&codefin&cv&CodeAt&Code&Key&Done&Memory).
assert(End:lower<=clock(snd(evaluate(Yi guestFn_process_unchecked_system_transaction,sys))))by(rewrite Run;exact Cut).
pose proof(Yd7j input ctxt s0 k sys st last lower bs pl rows n bo arr tx log builder target rv D At Site U P G Floor Addr Low ltac:(lia)Read End)as After.
assert(Gr:Ya1 result bs pl rows n bo arr tx log builder)by(change(Ya1(Yl result)bs pl rows n bo arr tx log builder);rewrite Final;exact After).
pose proof Gr as(hp&old&fresh&Ptr&Al&Hi&Fit&TFit&B&_).
destruct(Memory hp Ptr Hi)as(next&Hn&Span&Ts&Dom&Byte&Keep).
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YR guestAst _ s0 D)]).
assert(Aln:aligned 3 next)by(exact(YYq start lookup next M(Yae _ _ _ D) (Yn _ _ _ _ _ _ At CodeAt)Hn)).
assert(Bn:FLOOKUP(globals lookup)(strlit "bs")=FLOOKUP(globals result)(strlit "bs")).
{ rewrite B,<-Bs;exact(proj2(Yal _ _(proj1 Qc9.block_pointer_after_init) (Yi guestFn_process_unchecked_system_transaction)sys _ lookup(proj1(path_mapped _ _ _ _ M At))eq_refl CodeAt)). }
exists lookup,codefin,cv,target,tx,log,builder;split;[exact CodeAt|split;[exact Code|split;[exact Key|split;[exact KeyEnd|split;[exact Low|split;[exact High|]]]]]].
split;[|exact Done].
apply(Yd4u result lookup bs pl rows n bo arr tx log builder hp next);try assumption.
intros a _ Bound;exact(Keep a Bound).
Qed.
End Q6L.
Module QQC.
Import QaV Qgs Qai QfD QZ Qha Qg3.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ Qaf QaN Qeu Qag QcG Qe6 Qfk Qc1 Qdq QbN Qbr QdJ QU QaS Qdx Qc4 ProtectedGlobal Qbv Qck Qax.
Open Scope N_scope.
Import Parameters.
Import Qa7 Qbi Qf3 QbC QbE QfC Qay Qam QaZ Qah Qak QQ Qaa Qbz QaT Qda Qfy Qf2 Qdg QeG Qbw QaX QG Qa4 Qae Qad Qao QbL.
Import SourceSemantics.
Import Qab Qaj QcU QeB Qbd QbQ Qd4 QaQ QaH Qdn QZ Qbj QG Qc6 QdQ QeK QcC.
Local Opaque guestAst Yh.
Import Qem.
Import lemmas.
Import Qav QY QU Qaw Qak QZ Qdl Qc9 QcE QfB QaT Qbi QeL QbC Qft Qf8 QdS Qgb Qbj Qab Qam QcV Qah Qhb Qgm Qg6 Qge Qhj QfY Qhl Qg0 Qhn Qhg Qg4 Qho Qhf QgD QgL QeV QfW QgW Qan Qhu Qhw QaM Qhk Qhq Qcn QhE QhA QhB Qgi QaB QhG Qhx QcO Qg9 QdK Qay QhJ Qht Qg7 QgX QgY Qbp Qcf Qd9 Qbz Qfj Qau Qag QhM QbW QeC Qhp Qgz QbT QhY Qb2 QhR Qd7 Qhh QhV Qhc QhX QhZ QhP QeR Qfx Qcq QhL Qdw Qdp Qex Qac Qaz QfA Qff Qa9 Qas Qb7 QeS Qev Qf0 QaD QbA QaW Qdc Qdy Qa3 QfV Qh3 Qb3 Qaq.
Import alignment.
Import Qcm Qbs Qf6 Qeb Qbq Qb1 Qgr QcK QiS QgG QbB QLW Qof QpV Qp3 QGu Qbm QcJ Q0C QaB QiH Qdm.
Fixpoint returning_tail_at(ds:list lexical_edge)(p:prog 64):option(prog 64):=match ds with|[]=>Some p|d::more=>match d,p with|seq_second,Seq a q=>if falls_through a then returning_tail_at more q else None|binding_tail,DecCall _ _ _ _ q=>returning_tail_at more q|_,_=>None end end.
Lemma Yd7m {F} ds p goal(s t:state 64 F)ret:returning_tail_at ds p=Some goal ->evaluate(p,s)=(Some(panSem.Return ret),t) ->exists en last,follows_route ds p s goal en/\evaluate(goal,en)=(Some(panSem.Return ret),last) /\Yl t=Yl last/\clock t=clock last.
Proof.
revert p s t;induction ds as[|d ds IH];intros p s t Path Run.
- injection Path as<-;exists s,t;repeat split;auto.
- destruct d,p;cbn[returning_tail_at]in Path;try discriminate Path.
+lazymatch type of Path with context[falls_through ?q]=>destruct(falls_through q)eqn:Fall;[|discriminate Path]end.
destruct(YaD _ _ _ _ _ Fall Run)as(mid&Pre&Tail).
destruct(IH _ _ _ Path Tail)as(en&last&Route&E&Frame&Time).
exists en,last;split;[do 2 eexists;split;[reflexivity|split;[apply seq_right_run;exact Pre|exact Route]]|auto].
+destruct(YcHw _ _ _ _ _ _ _ _ Run)as(mid&done_&Edge&Tail& ->).
destruct(IH _ _ _ Path Tail)as(en&last&Route&E&Frame&Time).
exists en,last;split;[do 2 eexists;split;[reflexivity|exact(conj Edge Route)]|exact(conj E(conj Frame Time))].
Qed.
Example returning_system_constructor_path:returning_tail_at YGu Yll=Some Yhl.
Proof. reflexivity. Qed.
End QQC.
Module QK5.
Import QaV Qgs Qai QfD QZ Qha Qg3.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ Qaf QaN Qeu Qag QcG Qe6 Qfk Qc1 Qdq QbN Qbr QdJ QU QaS Qdx Qc4 ProtectedGlobal Qbv Qck Qax.
Open Scope N_scope.
Import Parameters.
Import Qa7 Qbi Qf3 QbC QbE QfC Qay Qam QaZ Qah Qak QQ Qaa Qbz QaT Qda Qfy Qf2 Qdg QeG Qbw QaX QG Qa4 Qae Qad Qao QbL.
Import SourceSemantics.
Import Qab Qaj QcU QeB Qbd QbQ Qd4 QaQ QaH Qdn QZ Qbj QG Qc6 QdQ QeK QcC.
Local Opaque guestAst Yh.
Import Qem.
Import lemmas.
Import Qav QY QU Qaw Qak QZ Qdl Qc9 QcE QfB QaT Qbi QeL QbC Qft Qf8 QdS Qgb Qbj Qab Qam QcV Qah Qhb Qgm Qg6 Qge Qhj QfY Qhl Qg0 Qhn Qhg Qg4 Qho Qhf QgD QgL QeV QfW QgW Qan Qhu Qhw QaM Qhk Qhq Qcn QhE QhA QhB Qgi QaB QhG Qhx QcO Qg9 QdK Qay QhJ Qht Qg7 QgX QgY Qbp Qcf Qd9 Qbz Qfj Qau Qag QhM QbW QeC Qhp Qgz QbT QhY Qb2 QhR Qd7 Qhh QhV Qhc QhX QhZ QhP QeR Qfx Qcq QhL Qdw Qdp Qex Qac Qaz QfA Qff Qa9 Qas Qb7 QeS Qev Qf0 QaD QbA QaW Qdc Qdy Qa3 QfV Qh3 Qb3 Qaq.
Import alignment.
Import Qcm Qbs Qf6 Qeb Qbq Qb1 Qgr QcK QiS QgG QbB QLW Qof QpV Qp3 QGu Qbm QcJ Q0C QaB QiH Qdm Qa2.
Fixpoint tail_key_check key depth(ds:list lexical_edge)(p:prog 64):bool:=match ds with|[]=>true|d::rest=>match d,p with|seq_second,Seq a q=>call_global_check key(preserves_key key depth)a&&tail_key_check key depth rest q|declaration_tail,Dec _ _ _ q=>true&&tail_key_check key depth rest q|binding_tail,DecCall _ _ f _ q=>preserves_key key depth f&&tail_key_check key depth rest q|_,_=>false end end.
Lemma YHU {F} key depth ds p(s:state 64 F)goal t:code s=Yh ->tail_key_check key depth ds p=true ->follows_route ds p s goal t ->FLOOKUP(globals t)key=FLOOKUP(globals s)key.
Proof.
revert p s;induction ds as[|d ds IH];intros p s C Check Route;[destruct Route as[_<-];reflexivity|].
destruct Route as(b&u&Below&Edge&Tail).
destruct d,p;cbn[tail_key_check]in Check;try discriminate Check;injection Below as<-;apply Bool.andb_true_iff in Check as[First More];rewrite(IH _ u(Yfi _ _ _ _ C Edge)More Tail).
- inversion Edge;subst;try reflexivity.
eapply(YbI key _(Ybx key depth));eassumption.
- inversion Edge;reflexivity.
- inversion Edge;subst;try reflexivity.
lazymatch goal with En:QJ.entry_call s ?f _ ?body ?ls ?rt,R:evaluate(?body,_)=(Some(panSem.Return _),?z) |- _=>destruct En as(vs&_&Look&_);rewrite C in Look;exact(Ybx key depth f First vs body ls rt Look(set_locals ls(dec_clock s))z _ C R)end.
Qed.
Example system_constructor_keys:tail_key_check(strlit "bs")6 YGu Yll=true/\
tail_key_check(strlit "ts")6 YGu Yll=true.
Proof. vm_compute;split;reflexivity. Qed.
End QK5.
Module Qabo.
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
Import QG QN QT QJ QQ Qab Qad Qae QcK QbQ Qd4 QaQ QaW QaKS Qc2 QPP QaN7 Qay QaH Qbm Qof Qeb Qac QU Qaw Qdn Qda QaB.
Open Scope N_scope.
Local Opaque evaluate Yh.
Import QdQ Qgh Qdy Qaf Qaa QcQ QcC QaRE QiH Qdm QaRF Qvb QaRG Qcy Qfn QaX QAe Qag QvB QeK QiT QLV.
Import QaNW Q9V Qbw Qdg Qam.
Import QaRY QUh QaRZ QOb QaS QlD QaRd QoL QaY QaRe Qsh Qa7 QaRI Qxx QHX Q28.
Local Abbreviation sysbody:=(Yi guestFn_process_unchecked_system_transaction).
Local Definition ctor(env:bool):=if env then Yi guestFn_te_new else Yi guestFn_msg_new.
Lemma Yd7n {F} env(s t:state 64 F)hp ret:code s=Yh ->Yo s hp ->w2n hp<=w2n Yz ->evaluate(ctor env,s)=(Some(panSem.Return ret),t) ->forall a,w2n a+8<=w2n hp ->memory t a=memory s a.
Proof.
intros C Hp Hi Run.
destruct env.
- destruct(new_environment_heap_prefix s t ret C Run)as(base&Hb&_&Keep).
unfold Yo in Hb,Hp;rewrite Hp in Hb;injection Hb as<-;apply Keep;change(w2n hp+200<=18446744073709551616);change(w2n hp<=2952790016)in Hi;lia.
- destruct(Ybvq s t ret C Run)as(base&Hb&_&Keep).
unfold Yo in Hb,Hp;rewrite Hp in Hb;injection Hb as<-;apply Keep;change(w2n hp+176<=18446744073709551616);change(w2n hp<=2952790016)in Hi;lia.
Qed.
Lemma Yd7o {F}(sys ready wrapper:state 64 F)hp:mapped ready ->Yo ready hp ->w2n hp<=w2n Yz ->reached sysbody sys YbSL ready ->follows_route YbSM YbSL ready Yhl wrapper ->exists warm,reached sysbody sys YcbS warm/\
follows_route Ycbr YcbS warm Yhl wrapper/\
(exists msg,Ya warm(strlit "m")msg/\w2n hp<=w2n msg/\w2n msg<=w2n Yz/\YaJ(w2n msg)(globals warm)) /\
forall a,w2n a+8<=w2n hp ->memory warm a=memory ready a.
Proof.
intros M Hp Hi At Path.
change(follows_route(binding_tail::QUh.system_field_steps)YbSL ready Yhl wrapper)in Path.
destruct Path as(q&en& [= <-] &Edge&Rest);pose proof(reached_child _ _ _ _ _ _ At Edge)as Entry.
destruct(Yma _ _ _ _ _ _ _ _ ready en system_constructor_route(proj1 M)Edge)as(pc&ls&rt&ret&z& (vs&Args&Look&_) &Run& ->).
assert(Fn:FLOOKUP Yh(strlit "msg_new")=Some([],(Yi guestFn_msg_new,One)))by(vm_compute;reflexivity).
pose proof(Yaj _ _ _ _ _ _ _ _ _(proj1 M)Fn Look)as ->.
lazymatch type of Run with evaluate(_,?s)=_=>pose proof(Ycbq s z hp ret(proj1 M)Hp Hi Run)as FitMsg;destruct(Ycbo s z ret(proj1 M)Run)as(base&Old& -> &EndHp&_)end.
change(Yo ready base)in Old;unfold Yo in Old;rewrite Hp in Old;injection Old as<-.
lazymatch type of Rest with follows_route _ _ ?st _ _=>set(en:=st)in*end.
assert(K:Ya en(strlit "m")hp)by(unfold en,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity).
assert(Me:mapped en)by(exact(YQ _ _ _ _ Run M)).
destruct(YcbR _ _ _ _ _ system_message_store_check en wrapper hp Ycbr Yhl Me K ltac:(change(w2n hp+176<=18446744073709551616);change(w2n hp<=2952790016)in Hi;lia)Rest)as(warm&Site&Tail&Loc&Glob&_&Keep).
exists warm;split;[exact(Yn _ _ _ _ _ _ Entry Site)|split;[exact Tail|split]].
{ exists hp;split;[unfold Ya;rewrite Loc;exact K|split;[lia|split;[exact Hi|]]].
rewrite Glob;change(YaJ(w2n hp)(globals z)).
exists(Yab hp(n2w 176));split;[exact EndHp|change(w2n hp+176<=w2n(Yab hp(n2w 176))<=w2n Yz)in FitMsg;lia]. }
intros a Fit;rewrite Keep by lia;exact(Yd7n false(set_locals ls(dec_clock ready))z hp _(proj1 M)Hp Hi Run a Fit).
Qed.
Lemma Yd7p {F}(sys ready wrapper:state 64 F)hp:mapped ready ->Yo ready hp ->w2n hp<=w2n Yz ->reached sysbody sys Yll ready ->follows_route YGu Yll ready Yhl wrapper ->exists warm,reached sysbody sys YcbS warm/\
follows_route Ycbr YcbS warm Yhl wrapper/\
(exists msg,Ya warm(strlit "m")msg/\w2n hp<=w2n msg/\w2n msg<=w2n Yz/\YaJ(w2n msg)(globals warm)) /\
forall a,w2n a+8<=w2n hp ->memory warm a=memory ready a.
Proof.
intros M Hp Hi At Path;change(follows_route(binding_tail::YcbT)YcRm ready Yhl wrapper)in Path.
destruct Path as(q&env& [= <-] &Edge&Rest);pose proof(reached_child _ _ _ _ _ _ At Edge)as Entry.
destruct(Yma _ _ _ _ _ _ _ _ ready env environment_route_to_output(proj1 M)Edge)as(pc&ls&rt&ret&z& (vs&Args&Look&_) &Run& ->).
assert(Fn:FLOOKUP Yh(strlit "te_new")=Some([],(Yi guestFn_te_new,One)))by(vm_compute;reflexivity).
pose proof(Yaj _ _ _ _ _ _ _ _ _(proj1 M)Fn Look)as ->.
lazymatch type of Run with evaluate(_,?s)=_=>destruct(YbxD s z ret(proj1 M)Run)as(base&Old& -> &Next&_);pose proof(YcRp s z hp _(proj1 M)Hp Hi Run)as Bounds end.
change(Yo ready base)in Old;unfold Yo in Old;rewrite Hp in Old;injection Old as<-.
lazymatch type of Rest with follows_route _ _ ?st _ _=>set(en:=st)in*end.
assert(K:Ya en(strlit "te")hp)by(unfold en,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity).
assert(Me:mapped en)by(exact(YQ _ _ _ _ Run M)).
destruct(YcbR _ _ _ _ _ system_environment_store_check en wrapper hp YbSM Yhl Me K ltac:(change(w2n hp+200<=18446744073709551616);change(w2n hp<=2952790016)in Hi;lia)Rest)as(msg&Site&Tail&_&Globals&_&Keep).
assert(Heap:Yo msg(Yab hp(n2w 200)))by(unfold Yo;rewrite Globals;exact Next).
destruct(Yd7o sys msg wrapper _(path_mapped _ _ _ _ Me Site)Heap(proj2 Bounds) (Yn _ _ _ _ _ _ Entry Site)Tail)as(warm&WarmAt&Final& (m&Msg&Gap&HiMsg&Credit) &FinalKeep).
exists warm;split;[exact WarmAt|split;[exact Final|split]].
{ exists m;split;[exact Msg|split;[lia|auto]]. }
intros a Fit;rewrite FinalKeep by lia;rewrite Keep by lia;exact(Yd7n true(set_locals ls(dec_clock ready))z hp _(proj1 M)Hp Hi Run a Fit).
Qed.
End Qabo.
Module QOD.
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
Import QG QN QT QJ QQ Qab Qad Qae QcK QbQ Qd4 QaQ QaW QaKS Qc2 QPP QaN7 Qay QaH Qbm Qof Qeb Qac QU Qaw Qdn Qda QaB.
Open Scope N_scope.
Local Opaque evaluate Yh.
Import QdQ Qgh Qdy Qaf Qaa QcQ QcC QaRE QiH Qdm QaRF Qvb QaRG Qcy Qfn QaX QAe QvB QeK QiT QLV.
Import QaRI QaNW Q9V Qbw Qdg Qam.
Import QaRY QUh QaRZ QOb Qxx.
Import QgM QAc QaS QaHJ QoM Qag QaRH QaG QaRb QSW QaO QbC QjO QlD QaRe QaL QaYD Qsh QHX Q28 Qabo.
Section MemoryWarm.
Context {F:Type}(msg limit:word 64)(orig:state 64 F).
Hypothesis Fits:w2n msg+176<=dimword 64.
Hypothesis Cut:w2n limit<=w2n msg.
Definition warm_inputs(s:state 64 F):=mapped s/\Ya s(strlit "m")msg/\YaJ(w2n msg)(globals s) /\(forall a,w2n a+8<=w2n limit ->memory s a=memory orig a).
Definition warm_route_frame ds p:=forall(s last:state 64 F),warm_inputs s ->follows_route ds p s Yhl last ->warm_inputs last.
Lemma warm_frame_store ds p addr e off:Yyo(strlit "m")addr=Some off ->off<176 ->p<>Store addr e ->warm_route_frame ds p ->warm_route_frame(seq_second::ds)(Seq(Store addr e)p).
Proof.
intros A O Ne More s last(M&Msg&Hp&R)(q&u& [= <-] &Edge&Tail);inversion Edge;subst;[congruence|].
lazymatch goal with E:evaluate(Store _ _,s)=(None,u) |- _=>pose proof(Ybl _ _ _ _ E)as(L&G);destruct(evaluate_invariants _ _ _ _ E)as(D&_&Byte&_);apply(More u last);[|exact Tail];split;[exact(YQ _ _ _ _ E M)|split;[unfold Ya;rewrite L;exact Msg|split;[rewrite G;exact Hp|]]];intros a Below;rewrite<-(R a Below);exact(proj1(record_store _ _ _ _ _ A O F s u None msg a M Msg Fits ltac:(lia)E))end.
Qed.
Lemma warm_frame_binding ds bind sh args tail:bind<>strlit "m" ->unique_route(binding_tail::ds)YMh(DecCall bind sh(strlit "htab_new")args tail)Yhl ->warm_route_frame ds tail ->warm_route_frame(binding_tail::ds)(DecCall bind sh(strlit "htab_new")args tail).
Proof.
intros Ne Unique More s last(M&Msg&Hp&R)(q&u& [= <-] &Edge&Tail).
destruct(Yma _ _ _ _ _ _ _ _ s u Unique(proj1 M)Edge)as(pc&ls&rt&ret&z& (vs&Args&Look&_) &Run& ->).
assert(Fn:FLOOKUP Yh(strlit "htab_new")=Some([(strlit "key_len",One);(strlit "cap",One)],(Yi guestFn_htab_new,One)))by(vm_compute;reflexivity).
pose proof(Yaj _ _ _ _ _ _ _ _ _(proj1 M)Fn Look)as ->.
apply(More(set_var bind ret(set_locals(locals s)z))last);[|exact Tail];split;[exact(YQ _ _ _ _ Run M)|split].
- unfold Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide _);[congruence|exact Msg].
- rewrite(proj1 M)in Look;split.
+eapply(Y2v(set_locals ls(dec_clock s))z(Yi guestFn_htab_new) (Some(panSem.Return ret))_ ltac:(vm_compute;reflexivity)M Hp Run);eauto.
+destruct Hp as(hp&P&Floor&Hi);destruct(evaluate_invariants _ _ _ _ Run)as(D&_&Byte&_).
intros a Below;rewrite<-(R a Below);exact(YbjJ(set_locals ls(dec_clock s))z hp _ a M P Hi ltac:(lia)Run).
Qed.
Lemma warm_to_wrapper:warm_route_frame Ycbr YcbS.
Proof.
change(warm_route_frame[binding_tail;seq_second;binding_tail;seq_second;seq_second]
(DecCall(strlit "aa")One(strlit "htab_new")(YGU 20 4)
(Seq(Store(increment(strlit "m")(n2w 152))(Var Local(strlit "aa")))
(DecCall(strlit "ak")One(strlit "htab_new")(YGU 52 4)
(Seq(Store(increment(strlit "m")(n2w 160))(Var Local(strlit "ak")))(Seq Skip Yhl)))))).
repeat first[apply warm_frame_binding;[discriminate|vm_compute;repeat split;reflexivity|]|eapply warm_frame_store;[reflexivity|vm_compute;reflexivity|discriminate|]].
intros s last Row(q&u& [= <-] &Edge&_& <-);inversion Edge;subst;try discriminate.
match goal with E:evaluate(Skip,_)=(None,_) |- _=>rewrite evaluate_eqn in E;injection E as<-;exact Row end.
Qed.
End MemoryWarm.
Theorem Y1k {F}(sys ready wrapper:state 64 F)hp:mapped sys ->mapped ready ->Yo ready hp ->w2n hp<=w2n Yz ->reached(Yi guestFn_process_unchecked_system_transaction)sys Yll ready ->follows_route YGu Yll ready Yhl wrapper ->exists msg,Ya wrapper(strlit "m")msg/\w2n hp<=w2n msg/\YaJ(w2n msg)(globals wrapper) /\(forall a,w2n a+8<=w2n hp ->memory wrapper a=memory ready a).
Proof.
intros Msys M Hp Hi At Path.
destruct(Yd7p sys ready wrapper hp M Hp Hi At Path)as(warm&Warm&Tail& (msg&Msg&Low&Limit&Credit) &Keep).
assert(W:warm_inputs msg hp ready warm)by(exact(conj(path_mapped _ _ _ _ Msys Warm)(conj Msg(conj Credit Keep)))).
destruct(warm_to_wrapper msg hp ready ltac:(change(w2n msg+176<=18446744073709551616);change(w2n msg<=2952790016)in Limit;lia)ltac:(lia)warm wrapper W Tail)as(_&Name&Floor&End).
exists msg;auto.
Qed.
End QOD.
Module QPv.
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
Import Qpk Qmx Qfz Qa2 Qp8 Qpo Qjy QnL QoC Qp9 Qo2 QaN Ql4 QoK Qau Qrm Qpl Qrp QrP QrQ QrZ QqC Qoi Qax Qbj Qan Qkc Qcd Qj1 QmV QG QcU Qaj Qav QbL Qld Qll Qi3 Qao QaM Qcs Qco QfX QfR QsC Qbr.
Import QN QJ QbX Qaf Qbt ProtectedGlobal.
Import string.
Open Scope N_scope.
Import Qag Qcs.
Import Parameters.
Import Qco Qqp QaM Qow QqO Qao QbL Qld Qll Qax Qaa Qae Qad Qv6 QMQ QiU Qfl Qy8 Qrj.
Import alignment.
Import Qqs Qan Qkc QcU Qcd Qvi Qga QwQ QbC QaT Qaw.
Import panLang.
Import Qdg Qdm.
Example system_wrapper_heap_observer:forallb(YaG YMh writer_family)(functions guestAst)=true/\
forallb(YaG YMh Yjn)(functions guestAst)=true.
Proof. vm_compute;split;reflexivity. Qed.
Theorem Yd7q {F}(start s:state 64 F)hp:mapped start ->base_addr start=n2w sourceBase ->reached QG.entry_call start Yhl s ->Yo s hp ->aligned 3 hp.
Proof.
intros M Base At H;destruct(YB1 YMh(proj1 system_wrapper_heap_observer)(proj2 system_wrapper_heap_observer)eq_refl eq_refl eq_refl start s Yhl M Base eq_refl At)as(p&Ptr&_&_&Al).
unfold Yo in H;rewrite H in Ptr;injection Ptr as<-;exact Al.
Qed.
End QPv.
Module QEA.
Import Base Classical.
Import words.
Import finite_map alist.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ Qaf Qax Qao Qcl Qb4 QaK QdM QG Qam Qah.
Open Scope N_scope.
Import asm.
Import panLang.
Import QcP QgE Qaf QU QgP QaT Qfe Qc5 QaN QcH QlW QcV Qa4 Qdm QaX QaO QY Qa8 Qaw Qa5 Qfn Qau Qad Qhi Qah Qnh QoL Qak QZ Qbb QQ QoV Qbr QbB.
Import Parameters.
Import lemmas.
Import QmT QiY QdU QaL Qae QaAD Qnh QaY QaG Qdr Qad.
Local Opaque evaluate Yh.
Import QLV QeK Qem Qgh Qiv QfU Qdn Qgj QaH QcC Qxx QaQ Qly Qdi Qag QZ Qdy Qlh QU.
Theorem new_environment_heap_prefix {F}(s t:state 64 F)ret:code s=Yh ->evaluate(Yi guestFn_te_new,s)=(Some(panSem.Return ret),t) ->exists m,Yo s m/\ret=ValWord m/\
(w2n m+200<=dimword 64 ->forall cell,w2n cell+8<=w2n m ->memory t cell=memory s cell).
Proof.
intros C E;destruct(Ybb _ _ _ _ _ _ _ _ E)as(vs&pc&ls&rt&val&u&last&A&L&B&Body& ->).
injection A as<-;unfold lookup_code in L;rewrite C,Yew in L;destruct(_&&_)%bool in L;[injection L as BP LS RT;subst pc ls rt|discriminate].
lazymatch type of B with evaluate(_,?st)=_=>destruct(YdU st u(n2w 200)val C eq_refl B)as(m&Hp&Space&Lim& -> &Mem&G)end.
lazymatch type of Body with evaluate(_,?st)=_=>set(entry:=st)in Body end.
assert(M:Ya entry(strlit "te")m)by(unfold entry,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity).
destruct(Yqx _ _ _ _ _ _ Body)as(args&p&ls2&rt2&val&z&A&L2&Clear&End).
cbn[extra.OPT_MMAP eval]in A;rewrite M in A;injection A as<-.
pose proof(Yt3 _ _ _ _ End)as V;change(FLOOKUP(locals entry)(strlit "te")=Some ret)in V;rewrite M in V;injection V as<-.
apply YLk in End;subst last;exists m;split;[exact Hp|split;[reflexivity|]].
assert(Ce:code entry=Yh)by exact(eq_trans(evaluate_code_invariant _ _ _ _ B)C).
unfold lookup_code in L2;rewrite Ce,YWO in L2;destruct(_&&_)%bool in L2;[injection L2 as BP LS RT;subst p ls2 rt2|discriminate L2].
intros Room cell Low;lazymatch type of Clear with evaluate(_,?st)=_=>pose proof(YbS0 st z m 200 _ eq_refl eq_refl ltac:(reflexivity)Room Clear)as Keep end.
change(memory z cell=memory s cell);rewrite Keep by(left;exact Low);change(memory u cell=memory s cell);rewrite Mem;reflexivity.
Qed.
Import QaRH.
Local Definition ctor(env:bool):=(if env then Yi guestFn_te_new else Yi guestFn_msg_new).
End QEA.
Module Q5O.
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
Import QT QU QN Qaw Qat QaE Qxa QnU QeP QQ QbM Ql2 QgQ QY Qak QfF.
Open Scope N_scope.
Local Opaque evaluate Yh.
Import Qae Qg1 QZ Qad QaG QaL QaY Qay Qak QaC QN QT QgA Qos Qa5 Qbc Qa0 Qap QdI Qi6 Qbb Qmk Qgy QnU QdO QlC QiO Qnl Qvk Qeo Qef QaH QxB Qph Qy3 Qec.
Import Q1a Qx4 Q3n QJC Q27 QjQ QgZ Qjl Q4t QK3 Q4f Q56 Qy5 Q57 Q7l QLU Q2e Qmc QZV QZQ.
Import alignment.
Import Qlu QaCM Qnb Qlm QaC6 Q4Y QaBB Q3d QaCQ Q6n QKb QaBs Q58 QfU QBM Q3n Qk0 Qbb QjY QaEf QcY.
Lemma YQh {F} (s t:state 64 F)buf ret:code s=Yh ->FLOOKUP(globals s)(strlit "sk_buf")=Some(ValWord buf) ->w2n buf+52<=dimword 64 ->evaluate(Yi guestFn_sk_make,s)=(Some(panSem.Return ret),t) ->ret=ValWord buf.
Proof.
intros C Buf Fit E.
pose proof(globals_check_sound _ YAP(Yi guestFn_sk_make)eq_refl s t _ C E)as G.
change(evaluate(Seq Yabf(Seq Yabg Yabh),s)=(Some(panSem.Return ret),t))in E.
destruct(Ydv _ _ _ _ _(Ymq Yabf eq_refl)E)as(u&One&Tail).
destruct(Ydv _ _ _ _ _(Ymq Yabg eq_refl)Tail)as(v&Two&End).
assert(Cu:code u=Yh)by exact(eq_trans(evaluate_code_invariant _ _ _ _ One)C).
assert(Gu:globals u=globals s)by exact(globals_check_sound _ YAP Yabf eq_refl _ _ _ C One).
assert(Gv:globals v=globals u)by exact(globals_check_sound _ YAP Yabg eq_refl _ _ _ Cu Two).
unfold Yabh in End;rewrite evaluate_eqn in End;cbn[evaluate_body eval]in End;rewrite Gv,Gu,Buf in End;destruct(_<=?_)in End;[injection End as<- _;reflexivity|discriminate End].
Qed.
End Q5O.
Module Q8C.
Import Qar QaV Qgs Qai QfD QZ Qha Qg3.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ Qaf QaN Qeu Qag QcG Qe6 Qfk Qc1 Qdq QbN Qbr QdJ QU QaS Qdx Qc4 ProtectedGlobal Qbv Qck Qax.
Open Scope N_scope.
Import Parameters.
Import Qa7 Qbi Qf3 QbC QbE QfC Qay Qam QaZ Qah Qak QQ Qaa Qbz QaT Qda Qfy Qf2 Qdg QeG Qbw QaX QG Qa4 Qae Qad Qao QbL.
Import SourceSemantics.
Import Qab Qaj QcU QeB Qbd QbQ Qd4 QaQ QaH Qdn QZ Qbj QG Qc6 QdQ QeK QcC.
Local Opaque guestAst Yh.
Import Qem.
Import lemmas.
Import Qav QY QU Qaw Qak QZ Qdl Qc9 QcE QfB QaT Qbi QeL QbC Qft Qf8 QdS Qgb Qbj Qab Qam QcV Qah Qhb Qgm Qg6 Qge Qhj QfY Qhl Qg0 Qhn Qhg Qg4 Qho Qhf QgD QgL QeV QfW QgW Qan Qhu Qhw QaM Qhk Qhq Qcn QhE QhA QhB Qgi QaB QhG Qhx QcO Qg9 QdK Qay QhJ Qht Qg7 QgX QgY Qbp Qcf Qd9 Qbz Qfj Qau Qag QhM QbW QeC Qhp Qgz QbT QhY Qb2 QhR Qd7 Qhh QhV Qhc QhX QhZ QhP QeR Qfx Qcq QhL Qdw Qdp Qex Qac Qaz QfA Qff Qa9 Qas Qb7 QeS Qev Qf0 QaD QbA QaW Qdc Qdy Qa3 QfV Qh3 Qb3 Qaq.
Import alignment.
Import Qcm Qbs Qf6 Qeb Qbq Qb1 Qgr QcK QiS QgJ Qaz.
Import alignment.
Lemma Yd7r {F}(s t:state 64 F)bs pl rows n bo arr tx log builder:mapped s ->Ya1 s bs pl rows n bo arr tx log builder ->let addr:=YE bs in w2n addr+64<=dimword 64 ->Ya s(strlit "k")addr ->evaluate(YdZ 40 "k",s)=(None,t) ->Ya1 t bs pl rows n bo arr tx log builder/\
forall b len a,Ydo(Ybq bs pl rows n log bo arr builder tx)tx b len ->YB b len a ->memory t a=memory s a.
Proof.
intros M G addr FitKey Addr Run;pose proof G as(hp&old&fresh&H&Al&End&BsFit&TxFit&Bs&Ts&Block&Tx&Unique&Gr&Bounds).
set(row:=Build_record_table 40 52 56 8).
assert(Member:List.In row tx_rows)by(unfold row,tx_rows;cbn[List.In];tauto).
destruct(Ybn s tx tx_rows fresh row Tx Member)as(pre&item&post&_& (Slot&_)).
destruct(Ylk s t 40 "k" tx(Yx item)addr(proj1 M)Ts Slot Addr Run)as(en&fin&rv&T&K&V&Entry&Body&Exit).
assert(Ge:Ya1 en bs pl rows n bo arr tx log builder)by(change(Ya1(Yl en)bs pl rows n bo arr tx log builder);rewrite Entry;exact G).
assert(Se:Yj en tx(record_offset row)=Word(Yx item))by(change(Yj(Yl en)tx(record_offset row)=Word(Yx item));rewrite Entry;exact(proj2 Slot)).
assert(Me:mapped en)by(change(mapped(Yl en));rewrite Entry;exact M).
assert(Fit:w2n bs+80<=dimword 64)by(pose proof(w2n_lt tx);lia).
assert(Covered:forall a,Ycz addr(record_key_size row)a ->exists b len,Ydo(Ybq bs pl rows n log bo arr builder tx)tx b len/\YB b len a).
{ intros cell(j&J& ->);change(j<52)in J;exists addr,64;split;[apply active_key_region|].
unfold YB;rewrite(YnA addr 52 j ltac:(lia)J).
assert(A:aligned 3 addr)by(apply aligned_align);apply aligned_w2n in A;change(w2n addr mod 8=0)in A.
pose proof(N.div_mod(w2n addr)8 ltac:(discriminate));lia. }
destruct(Yd0T en fin bs pl rows n bo arr tx log builder row(Yx item)addr(n2w 1)rv Ge Member Se Me T K V
ltac:(change(w2n addr+52<=dimword 64);lia)Covered Body)as(Done&Words).
split;[change(Ya1(Yl t)bs pl rows n bo arr tx log builder);rewrite Exit;exact Done|].
intros b len a O C;change(memory(Yl t)a=memory(Yl s)a);rewrite Exit,<-Entry;exact(Words b len a O C).
Qed.
End Q8C.
Module QA4.
Import Qar.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import QN QT QJ QG QQ Qeb QbQ QaQ QcC QeW Qae Qad Qac QaH QU Qaq Qfp QZ QY.
Open Scope N_scope.
Local Opaque evaluate Yh.
Import Qdn QfU Qgj Qgh Qg8 Qjf QCg Qdy QdO QcQ Qgg Qc6 QaG QqE Qp5 Qly Qdi QfF.
Import lemmas.
Import Qbm QaB Qfs Qaw Qv2 Qly.
Import panLang.
Import QnK Qfp Qb3 Qag QvB.
Import Parameters.
Import alignment.
Import Qfn QaX QiH Qcy QAe Qdm QaW.
Local Abbreviation code_row:=(Build_record_table 40 52 56 8).
Import QeK Qaq Qgh Qbc Qam Q0O QLV Qbe Qah Qaf Qab QdI Qvb QcH QbB QgG.
Local Abbreviation getcode:=(Yi guestFn_get_code).
Import QMS Qk2 Qbb Q9r QQq QEA QvJ Q5O QgN QgJ Q8C Qb1 Qaz.
Lemma active_same_data {F}(s t:state 64 F)bs pl rows n bo arr tx log builder:Ya1 s bs pl rows n bo arr tx log builder ->Yy t=Yy s ->memaddrs t=memaddrs s ->be t=be s ->Ya1 t bs pl rows n bo arr tx log builder.
Proof.
intros G Data Dom Byte;pose proof G as(hp&old&fresh&Ptr&Al&Hi&_).
pose proof(f_equal snd Data:globals t=globals s)as Gl.
apply(Yd4u s t bs pl rows n bo arr tx log builder hp hp);try assumption;try lia;try now rewrite Gl.
- unfold Yo;rewrite Gl;exact Ptr.
- intros;now rewrite(f_equal fst Data:memory t=memory s).
Qed.
Import Qem Qaq Qbs.
Theorem Yd7s {F}(s t:state 64 F)bs pl rows n bo arr tx log builder ret:let buf:=YE bs in mapped s ->Ya1 s bs pl rows n bo arr tx log builder ->FLOOKUP(globals s)(strlit "sk_buf")=Some(ValWord buf) ->w2n bs+80<=w2n buf ->w2n buf+64<=w2n tx ->evaluate(getcode,s)=(Some(panSem.Return ret),t) ->Ya1 t bs pl rows n bo arr tx log builder/\ Qem.older_words s t bs.
Proof.
intros buf M G Buf Lo Floor Run.
pose proof(proj1(evaluate_invariants _ _ _ _ Run))as Dom.
pose proof(proj1(proj2(proj2(evaluate_invariants _ _ _ _ Run))))as Byte.
destruct(YN7 _(YbV 8)_ _ _(proj1 get_code_read_prefix)s t ret(proj1 M)Run)as[Data|(en&last&At&Body&Before&Final)].
- split;[exact(active_same_data s t bs pl rows n bo arr tx log builder G Data Dom Byte)|].
intros addr _ _;now rewrite(f_equal fst Data:memory t=memory s).
- pose proof(path_mapped _ _ _ _ M At)as Me.
assert(De:memaddrs en=memaddrs s)by(rewrite(proj2 Me);exact(eq_sym(proj2 M))).
assert(Be:be en=be s).
{ clear -At;induction At;[reflexivity|];rewrite<-IHAt;destruct H;try reflexivity;try match goal with E:evaluate(_,_) = (_,_) |- _=>exact(proj1(proj2(proj2(evaluate_invariants _ _ _ _ E))))end. }
pose proof(active_same_data s en bs pl rows n bo arr tx log builder G Before De Be)as Ge0.
rewrite(proj1 code_insert_suffix)in Body.
destruct(Ybb _ _ _ _ _ _ _ _ Body)as(vs&b&ls&rt&val&z&last' &A&L&Make&Tail&Close).
destruct(Yfh val(Yo8 _ _ _ _ _ _ _ _ _ _ _ _ _ Body A L Make))as[key ->].
assert(Fn:FLOOKUP Yh(strlit "sk_make")=Some([(strlit "addr",One);(strlit "key",One)],(Yi guestFn_sk_make,One)))by(vm_compute;reflexivity).
pose proof(Yaj _ _ _ _ _ _ _ _ _(proj1 Me)Fn L)as ->.
pose proof(f_equal snd Before:globals en=globals s)as Ge.
lazymatch type of Make with evaluate(_,?entry)=_=>assert(Sk:FLOOKUP(globals entry)(strlit "sk_buf")=Some(ValWord buf))by(change(FLOOKUP(globals en)(strlit "sk_buf")=Some(ValWord buf));rewrite Ge;exact Buf);pose proof(YQh entry z buf(ValWord key)(proj1 Me)Sk ltac:(pose proof(w2n_lt tx);lia)Make)as Id;assert(EqualKey:key=buf)by(now injection Id);destruct(Yjw entry z buf(ValWord key)(proj1 Me)Sk ltac:(pose proof(w2n_lt tx);lia)Make)as(Gz&Around);pose proof(Y4O entry z bs pl rows n bo arr tx log builder Ge0 Lo Floor Gz(proj1(evaluate_invariants _ _ _ _ Make)) (proj1(proj2(proj2(evaluate_invariants _ _ _ _ Make))))Around)as Gz0 end.
lazymatch type of Tail with evaluate(_,?bound)=_=>set(u:=bound)in*end.
destruct(YaD(YdZ 40 "k")_ _ _ _ eq_refl Tail)as(mid&Write&Last).
assert(Mu:mapped u)by exact(YQ _ _ _ _ Make Me).
assert(Key:Ya u(strlit "k")buf)by(rewrite<-EqualKey;unfold u;apply YaS).
destruct(Yd7r u mid bs pl rows n bo arr tx log builder Mu Gz0 ltac:(change(w2n buf+64<=dimword 64);pose proof(w2n_lt tx);lia)Key Write)as(Gm&KeepMark).
pose proof(YQ _ _ _ _ Write Mu)as Mm;pose proof(YQ _ _ _ _ Run M)as Mt.
pose proof(Ydq _(YbV 8)YIy(proj2 code_insert_suffix)_ _ _(proj1 Mm)Last)as LastData.
assert(All:Yy t=Yy mid)by(rewrite Final,Close;exact LastData).
pose proof(f_equal fst All:memory t=memory mid)as Mem;pose proof(f_equal snd All:globals t=globals mid)as Gl.
split.
+apply(active_same_data mid t bs pl rows n bo arr tx log builder Gm All);[now rewrite(proj2 Mt),(proj2 Mm)|].
pose proof(proj1(proj2(proj2(evaluate_invariants _ _ _ _ Write))))as Bm;pose proof(proj1(proj2(proj2(evaluate_invariants _ _ _ _ Make))))as Bz.
rewrite Byte,Bm;change(be s=be z);rewrite Bz;exact(eq_sym Be).
+intros addr Low Bound.
rewrite Mem,(KeepMark(n2w 88)(w2n bs+80-88)addr).
*change(memory z addr=memory s addr).
rewrite Around by(left;lia);change(memory en addr=memory s addr).
now rewrite(f_equal fst Before:memory en=memory s).
*left;unfold Ybq;right;right;right;right;right;auto.
*unfold YB;change(w2n(n2w 88:word 64))with 88;lia.
Qed.
Theorem Yd7t {F}(s t:state 64 F)bs pl rows n bo arr tx log builder ret:let buf:=YE bs in mapped s ->Ya1 s bs pl rows n bo arr tx log builder ->FLOOKUP(globals s)(strlit "sk_buf")=Some(ValWord buf) ->w2n bs+80<=w2n buf ->w2n buf+64<=w2n tx ->evaluate(getcode,s)=(Some(panSem.Return ret),t) ->Ya1 t bs pl rows n bo arr tx log builder.
Proof.
intros buf M G Buf Lo Floor Run.
exact(proj1(Yd7s s t bs pl rows n bo arr tx log builder ret M G Buf Lo Floor Run)).
Qed.
End QA4.
Module Qabp.
Import QaA QCB Qbo Qaz QaV Qgs Qai QfD QZ Qha Qg3.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ Qaf QaN Qeu Qag QcG Qe6 Qfk Qc1 Qdq QbN Qbr QdJ QU QaS Qdx Qc4 ProtectedGlobal Qbv Qck Qax.
Open Scope N_scope.
Import Parameters.
Import Qa7 Qbi Qf3 QbC QbE QfC Qay Qam QaZ Qah Qak QQ Qaa Qbz QaT Qda Qfy Qf2 Qdg QeG Qbw QaX QG Qa4 Qae Qad Qao QbL.
Import SourceSemantics.
Import Qab Qaj QcU QeB Qbd QbQ Qd4 QaQ QaH Qdn QZ Qbj QG Qc6 QdQ QeK QcC.
Local Opaque guestAst Yh.
Import Qem.
Import lemmas.
Import Qav QY QU Qaw Qak QZ Qdl Qc9 QcE QfB QaT Qbi QeL QbC Qft Qf8 QdS Qgb Qbj Qab Qam QcV Qah Qhb Qgm Qg6 Qge Qhj QfY Qhl Qg0 Qhn Qhg Qg4 Qho Qhf QgD QgL QeV QfW QgW Qan Qhu Qhw QaM Qhk Qhq Qcn QhE QhA QhB Qgi QaB QhG Qhx QcO Qg9 QdK Qay QhJ Qht Qg7 QgX QgY Qbp Qcf Qd9 Qbz Qfj Qau Qag QhM QbW QeC Qhp Qgz QbT QhY Qb2 QhR Qd7 Qhh QhV Qhc QhX QhZ QhP QeR Qfx Qcq QhL Qdw Qdp Qex Qac Qaz QfA Qff Qa9 Qas Qb7 QeS Qev Qf0 QaD QbA QaW Qdc Qdy Qa3 QfV Qh3 Qb3 Qaq.
Import alignment.
Import Qcm Qbs Qf6 Qeb Qbq Qb1 Qgr QcK QiS QgG QbB QLW Qof QiH QpV Qp3 QGu Qbm Qvb QxH Qcy QdQ Q6r Q59 QgN Qym Q6L Qwr QQC QK5 QOD QPv QA4 Qb7 Qdm Qdg Qa6.
Theorem Yd7u input ctxt s0 k sys fin lower bs pl rows n bo arr ret:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start(Yi guestFn_process_unchecked_system_transaction)sys ->YD QG.entry_call start lower ->YC QG.entry_call start lower ->lower<=clock fin ->evaluate(Yi guestFn_process_unchecked_system_transaction,sys)=(Some(panSem.Return ret),fin) ->sourceBase<=w2n bs ->FLOOKUP(globals sys)(strlit "bs")=Some(ValWord bs) ->YFH sys bs pl rows n bo arr ->w2n YG<=w2n bs ->w2n bs+80<=w2n(YE bs) ->exists wrapper last msg tx log builder,reached(Yi guestFn_process_unchecked_system_transaction)sys Yhl wrapper/\
evaluate(Yhl,wrapper)=(Some(panSem.Return ret),last) /\Yl fin=Yl last/\clock fin=clock last/\
Ya wrapper(strlit "m")msg/\(Yak bs tx/\w2n YG<=w2n bs) /\Ya1 wrapper bs pl rows n bo arr tx log builder/\exists fence first,YcW wrapper bs pl rows n bo arr tx log builder msg fence first.
Proof.
intros D start At U P Cut Run Base Bs Init Floor Lo.
destruct(Yd7l input ctxt s0 k sys fin lower bs pl rows n bo arr ret D At U P Cut Run Base Bs Init Floor)as(lookup&codefin&cv&target&tx&log&builder&CodeAt&Code&Key&End&Low&High&Group&ready&extlast&Ready&Frame&Ext&Exit&Time).
destruct(YmG input ctxt s0 k sys _ lookup D At CodeAt)as(owner&B&Buf).
pose proof Group as(h&old&fresh&_&_&_&_&_&BG&_);rewrite BG in B;injection B as<-.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YR guestAst _ s0 D)]).
pose proof(path_mapped _ _ _ _ M At)as Ms;pose proof(path_mapped _ _ _ _ Ms Ready)as Mr.
pose proof(Yd7t lookup codefin bs pl rows n bo arr tx log builder cv(path_mapped _ _ _ _ Ms CodeAt)Group Buf Lo End Code)as Fin.
assert(Gr:Ya1 ready bs pl rows n bo arr tx log builder)by(change(Ya1(Yl ready)bs pl rows n bo arr tx log builder);rewrite Frame;exact Fin).
destruct(Yd7m YGu Yll Yhl ready extlast ret returning_system_constructor_path Ext)as(wrapper&last&Route&Wrap&Frames&Times).
pose proof(YdJ _ _ _ _ _ Route)as From.
pose proof(Yn _ _ _ _ _ _ Ready From)as W;pose proof(path_mapped _ _ _ _ Ms W)as Mw.
pose proof Gr as(hp&o&f&Ptr&Al&Hi&_).
destruct(Y1k sys ready wrapper hp Ms Mr Ptr Hi Ready Route)as(msg&Name&LowMsg& (next&Hn&Span) &Keep).
pose proof(Yd7q start wrapper next M(Yae _ _ _ D) (Yn _ _ _ _ _ _ At W)Hn)as Aln.
pose proof(YaO _ _ _ _ W)as T;rewrite Run,Wrap in T;cbn[snd]in T.
pose proof(evaluate_clock _ _ _ _ Wrap)as Tw.
destruct(YczU input ctxt s0 k wrapper msg lower D(Yn _ _ _ _ _ _ At W)U P ltac:(lia)Name)as(first&ak&stop&P1&P2&BaseF&BeforeF&GapF&Cold&Storage).
pose proof(proj1 Storage)as Hs;unfold Yo in Hs;rewrite Hn in Hs;injection Hs as<-.
assert(Fr:table_heap_frame ready wrapper hp next).
{ constructor;try assumption;try lia.
- exact(YHU _ _ _ _ _ _ _(proj1 Mr)(proj1 system_constructor_keys)Route).
- exact(YHU _ _ _ _ _ _ _(proj1 Mr)(proj2 system_constructor_keys)Route).
- now rewrite(proj2 Mw),(proj2 Mr).
- clear -From;induction From;[reflexivity|];rewrite<-IHFrom;destruct H;try reflexivity;try match goal with E:evaluate(_,_) = (_,_) |- _=>exact(proj1(proj2(proj2(evaluate_invariants _ _ _ _ E))))end.
}
exists wrapper,last,msg,tx,log,builder;split;[exact W|split;[exact Wrap|split;[now rewrite Exit|split;[lia|split;[exact Name|]]]]].
split;[exact(conj(conj Lo End)Floor)|].
split;[exact(Y5w ready wrapper bs pl rows n bo arr tx log builder hp next Gr Fr)|].
exists hp,first;destruct Fr as[_ _ _ _ Bsg Tsg Dom Byte _].
exact(YczZ ready wrapper bs pl rows n bo arr tx log builder msg hp first ak next Gr Ptr LowMsg Dom Byte Keep Bsg Tsg P1 P2 BaseF BeforeF GapF Cold Storage).
Qed.
End Qabp.
Module Q50.
Import Base Classical.
Import words.
Import finite_map alist.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ Qaf Qax Qao Qcl Qb4 QaK QdM QG Qam Qah.
Open Scope N_scope.
Import asm.
Import panLang.
Import QcP QgE Qaf QU QgP QaT Qfe Qc5 QaN QcH QlW QcV Qa4 Qdm QaX QaO QY Qa8 Qaw Qa5 Qfn Qau Qad Qhi Qah Qnh QoL Qak QZ Qbb QQ QoV Qbr QbB.
Import Parameters.
Import lemmas.
Import QmT QiV Qdg Qhm Qe8.
Local Opaque YdG evaluate guestAst Yh.
Import QuT.
Lemma Yd7v {F}(s t:state 64 F)q msg:code s=Yh ->YpF s msg ->follows_route YoK Yho s q t ->forall a,w2n a+8<=w2n msg+176 ->memory t a=memory s a.
Proof.
intros C(hp&fp&sp&P&O&End)H cell Below;rewrite YbS7 in H.
destruct H as(p&a& [= <-] &Skip&b&v& [= <-] &Alloc&c&z& [= <-] &Clear&f&last& [= <-] &Decl&Q&T);subst q t.
inversion Skip;subst;match goal with E:evaluate(panLang.Skip,_)=(None,_) |- _=>rewrite evaluate_eqn in E;injection E as<- end.
unfold YbS6 in Alloc;inversion Alloc;subst.
- match goal with E:QJ.entry_call _ _ _ _ _ _|- _=>destruct E as(vs&Args&L&_);injection Args as<-;unfold lookup_code in L;rewrite C,Yew in L;destruct(_&&_)%bool in L;discriminate L end.
- match goal with Enter:QJ.entry_call _ _ _ _ _ _,Body:evaluate(_,_)=(Some(panSem.Return _),_) |- _=>destruct Enter as(vs&A&L&_);injection A as<-;rewrite C in L;destruct(YzZ _ _ _ _(dec_clock s)_ hp fp sp _ C P O L Body)as(-> &Room&New&Order&Mem)end.
change(w2n hp+96<=w2n(Yab hp(n2w 96)))in Room.
unfold YbS5 in Clear;inversion Clear;subst.
assert(Cu:code u=Yh)by exact(eq_trans(evaluate_code_invariant _ _ _ _ H7)C).
lazymatch goal with E:evaluate(YbS3,?st)=(None,?u) |- _=>assert(AtOut:eval st(loc "out")=Some(ValWord hp))by(unfold loc;cbn[eval set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity);pose proof(YPC st u(loc "out")(Const(n2w 96))hp 96
Cu AtOut eq_refl ltac:(vm_compute;reflexivity)ltac:(pose proof(w2n_lt(Yab hp(n2w 96)));lia)E)as(Loc&Glob&Clean)end.
unfold YbS4 in Decl;inversion Decl;subst;cbn[set_var set_locals memory];rewrite Clean.
+cbn[set_var set_locals memory];rewrite Mem;reflexivity.
+left;lia.
Qed.
End Q50.
Module Qabq.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import asm.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QU Qak QaG QaL QaC QbJ QaY QfN QcX Qgy Qa5 QY.
Open Scope N_scope.
Local Opaque evaluate Yh.
Import Qaw Qay Qa4 Qc5 QmJ QjL Qhm QZB Qtl QaO QZP Qam Qah QcD Qbr QyE Qe8 Qaa QaN QQ QaK QJ Qfv.
Local Opaque Ybf YdG YkN evaluate Yh guestAst.
Import QzF QbD QcJ QEx Qa0 Qpc.
Local Opaque create_branch YCL Ys6 evaluate Yh.
Import QPV QaF1 QaF0 Qad QaF2 QaP QgO QG QMQ QbG Qaj QgM QfZ.
Import SourceSemantics Parameters.
Import alignment.
Import QcH Qac Qaf Qae QsC Qav QaP.
Import ffi.
Import Qfn QaX Qdm QiT QuT QiV QmT Qdg Qkr QZ QC0 Q50.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import asm.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QU Qak QaG QaL QaC QbJ QaY QfN QcX Qgy Qa5 QY.
Open Scope N_scope.
Local Opaque evaluate Yh.
Import Qaw Qay Qa4 Qc5 QmJ QjL Qhm QZB Qtl QaO QZP Qam Qah QcD Qbr QyE Qe8 Qaa QaN QQ QaK QJ Qfv.
Local Opaque Ybf YdG YkN evaluate Yh guestAst.
Import QT.
Local Lemma Yd7w {F} (s t:state 64 F)rv msg:Ya s(strlit "msg")msg ->code s=Yh ->eval s YLm=Some(ValWord(n2w 0)) ->evaluate(YdG,s)=(Some(panSem.Return rv),t) ->exists entry mid out frame,Ya s(strlit "out")out/\reached YdG s Ycj entry/\
evaluate(Ycj,entry)=(Some(panSem.Return(ValWord frame)),mid) /\
Yl entry=Yl s/\Ya entry(strlit "msg")msg.
Proof.
intros Msg C Guard E;rewrite(proj2 Yq1)in E.
set(sel:=If YLm create_branch YJM).
assert(Route:evaluate(sel,s)=evaluate(YJM,s))by(unfold sel;rewrite(evaluate_eqn(If _ _ _));cbn[evaluate_body];rewrite Guard;reflexivity).
rewrite evaluate_eqn in E;cbn[evaluate_body]in E;rewrite fix_clock_evaluate in E;fold sel in E;rewrite Route in E.
destruct(evaluate(YJM,s))as[[r|]u]eqn:Call.
{ injection E as -> ->;exfalso;exact(QcJ.Yiq YJM eq_refl _ _ _ Call). }
destruct(Yrh _ _ _ _ _ Call)as(vs&p&ls&rt&ret&mid&Args&Look&Exec& ->).
assert(D:FLOOKUP Yh(strlit "process_message")=Some([(strlit "msg",One)],(Ycj,One)))by(vm_compute;reflexivity).
pose proof(Yaj _ _ _ _ _ _ _ _ _ C D Look)as ->.
assert(Clock:clock s<>0)by(intro Z;unfold YJM in Call;rewrite evaluate_eqn in Call;cbn[evaluate_body]in Call;rewrite Args,Look,Z in Call;discriminate Call).
set(entry:=set_locals ls(dec_clock s))in*;set(post:=set_var(strlit "frame")ret(set_locals(locals s)mid))in*.
destruct(YbCt post t rv E)as(out&frame&Out&Frame).
assert(Ret:ret=ValWord frame)by(unfold post,Ya in Frame;cbn[set_var set_locals locals]in Frame;rewrite FLOOKUP_UPDATE in Frame;injection Frame as Eq;exact Eq).
subst ret.
assert(Reach:reached YdG s Ycj entry).
{ rewrite(proj2 Yq1);eapply reached_child;[eapply reached_child;[eapply reached_child;[apply reached_root|apply seq_left_run]|exact(branch_run _ _ _ _ _ Guard)]|].
eapply(called_run _ _ _ _ Ycj ls rt);exists vs;auto. }
exists entry,mid,out,frame;split;[exact Out|split;[exact Reach|split;[exact Exec|]]].
split;[reflexivity|].
cbn[extra.OPT_MMAP eval]in Args;rewrite Msg in Args;injection Args as<-.
unfold lookup_code in Look;rewrite C,D in Look;destruct(_&&_)%bool in Look;[injection Look as Ls _;unfold entry;rewrite<-Ls;reflexivity|discriminate Look].
Qed.
Import Qau Qab QrL QSW QaQ QbQ QaRa QaH Qdn.
Import QXk QbN QpN Qo9 QbE Qai QaM Qav QJ6 QNF Qmi.
End Qabq.
Module Q70.
Import Qbo Qmi.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import asm.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QU Qak QaG QaL QaC QbJ QaY QfN QcX Qgy Qa5 QY.
Open Scope N_scope.
Local Opaque evaluate Yh.
Import Qaw Qay Qa4 Qc5 QmJ QjL Qhm QZB Qtl QaO QZP Qam Qah QcD Qbr QyE Qe8 Qaa QaN QQ QaK QJ Qfv.
Local Opaque Ybf YdG YkN evaluate Yh guestAst.
Import QzF QbD QcJ QEx Qa0 Qpc.
Local Opaque create_branch YCL Ys6 evaluate Yh.
Import QPV QaF1 QaF0 Qad QaF2 QaP QgO QG QMQ QbG Qaj QgM QfZ.
Import SourceSemantics Parameters.
Import alignment.
Import QcH Qac Qaf Qae QsC Qav QaP.
Import ffi.
Import Qfn QaX Qdm QiT QuT QiV QmT Qdg Qkr QZ QC0 Q50.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import asm.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QU Qak QaG QaL QaC QbJ QaY QfN QcX Qgy Qa5 QY.
Open Scope N_scope.
Local Opaque evaluate Yh.
Import Qaw Qay Qa4 Qc5 QmJ QjL Qhm QZB Qtl QaO QZP Qam Qah QcD Qbr QyE Qe8 Qaa QaN QQ QaK QJ Qfv.
Local Opaque Ybf YdG YkN evaluate Yh guestAst.
Import QT QgN Qb1 QK5.
Example wrapper_allocation_keys:tail_key_check(strlit "bs")5 YoK Yho=true/\tail_key_check(strlit "ts")5 YoK Yho=true.
Proof. vm_compute;split;reflexivity. Qed.
Import Qabq QrL Qab Qau.
Lemma Yd7x {F}(s t:state 64 F)msg ptr te bs pl rows n bo arr tx log builder out:mapped s ->Ya s(strlit "msg")msg ->YpF s msg ->Yj s msg 24=panSem.Word ptr ->sourceBase<=w2n ptr ->Yg1 s msg te ->Ya1 s bs pl rows n bo arr tx log builder ->evaluate(Ybf,s)=(Some(panSem.Return(ValWord out)),t) ->exists en mid frame,reached Ybf s Ycj en/\evaluate(Ycj,en)=(Some(panSem.Return(ValWord frame)),mid) /\
Ya en(strlit "msg")msg/\Yg1 en msg te/\Ya1 en bs pl rows n bo arr tx log builder/\exists hp stop,table_heap_frame s en hp stop.
Proof.
intros M Msg Region Cell Bound Empty G Run;pose proof(proj1 M)as C.
destruct(YgK _ _ _ _(proj1 Yq1)_ _ _ _ _(reached_root Ybf s)Run)as(route&last&Path&Visit&_&R).
pose proof(Y41 _ _ _ _ _ Path)as Steps;change(follows_route YoK Yho s YdG route)in Steps.
destruct(YPY s route YdG msg ptr C Msg Region Cell Steps)as(_&Arg&Read&base&Out&Fit).
destruct(Qabq.Yd7w route last _ msg Arg(YP _ _ C _ _ Visit) (Yd0Z route last msg ptr _ Arg Read Bound R)R)as(en&mid&base' &frame&Out' &Sub&Call&Frame&In).
pose proof(Yn _ _ _ _ _ _ Visit Sub)as RR.
destruct Region as(hp&fp&sp&P&O&End).
pose proof G as(h&old&fresh&H&Al&Hi&_);pose proof(proj1 P)as Hp;unfold Yo in H;rewrite Hp in H;injection H as<-.
destruct(YK8 s route YdG hp fp sp C P O Steps)as(Ptrs&Order&Span&Keep).
set(stop:=Yab hp(n2w 96))in*.
pose proof(path_mapped _ _ _ _ M Visit)as Mr.
assert(Gr:table_heap_frame s route hp stop).
{ constructor;[exact(proj1 P)|exact(proj1 Ptrs)|..].
- destruct Order as(_&_&_&_&_&Aln&_);exact Aln.
- change(w2n hp<=w2n stop<=scratchStart);destruct Order as(_&HiStop&_);lia.
- exact(YHU _ _ _ _ _ _ _ C(proj1 wrapper_allocation_keys)Steps).
- exact(YHU _ _ _ _ _ _ _ C(proj2 wrapper_allocation_keys)Steps).
- now rewrite(proj2 Mr),(proj2 M).
- clear -Visit;induction Visit;[reflexivity|];rewrite<-IHVisit;destruct H;try reflexivity;try match goal with E:evaluate(_,_) = (_,_) |- _=>exact(proj1(proj2(proj2(evaluate_invariants _ _ _ _ E))))end.
- exact Keep. }
exists en,mid,frame;split;[exact RR|split;[exact Call|split;[exact In|]]].
split.
- destruct Empty as(Sz&Gap&Link&Zero);split;[exact Sz|split;[exact Gap|]].
assert(W:forall a,w2n a+8<=w2n hp ->memory en a=memory s a)by(intros a B;change(memory(Yl en)a=memory s a);rewrite Frame;exact(Keep a B)).
split;unfold Yj in*;rewrite W;first[assumption|rewrite Yq by(pose proof(w2n_lt hp);lia);lia].
- assert(Ge:table_heap_frame s en hp stop)by(exact(Yd4w s route en hp stop Frame Gr)).
split;[exact(Y5w s en bs pl rows n bo arr tx log builder hp stop G Ge)|exists hp,stop;exact Ge].
Qed.
End Q70.
Module QxS.
Import Base Classical.
Import string.
Import words.
Import finite_map.
Import mlstring.
Import panLang.
Import panSem panProps.
Import QN QU QJ Qaf QG QbC Qmn QbE QDB QaD0 QVy Qkr QY QDW QaNc QbN Qe6 Qbr QaO Qam.
Import Parameters.
Import QN QQ QU QJ Qaf Qao Qco Qc4 Qdx Qmd Qax Qrh Qfl Qeu Qfk Qe6 Qbr QdJ Qdq QAd QDB QEu QDW Qmn QbE Qai QG QY Qab QaDk QbN QaD0 Qkr QaO QaNc QaNe QaNd.
Open Scope N_scope.
Local Opaque evaluate Yh.
Import Qac Qdm QV3 QbB QZ.
Import extra.
Example actual_system_out_bind:YbfI=Yhl/\YbfI=DecCall(strlit "out")One(strlit "process_message_call")[Var Local(strlit "m")]YbfH.
Proof. split;reflexivity. Qed.
End QxS.
Module Qabr.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ Qaf QaN Qeu Qag QcG Qe6 Qfk Qc1 Qdq QbN Qbr QdJ QU QaS Qdx Qc4 ProtectedGlobal Qbv Qck Qax.
Open Scope N_scope.
Import Parameters.
Import Qa7 Qbi Qf3 QbC QbE QfC Qay Qam QaZ Qah Qak QQ Qaa Qbz QaT Qda Qfy Qf2 Qdg QeG Qbw QaX QG Qa4 Qae Qad Qao QbL.
Import SourceSemantics.
Import Qab Qaj QcU QeB Qbd QbQ Qd4 QaQ QaH Qdn QZ Qbj QG Qc6 QdQ QeK QcC.
Local Opaque guestAst Yh.
Import Qem.
Import lemmas.
Import Qav QY QU Qaw Qak QZ Qan Qc9 QcE Qyl QjC QdK Qdl QaT QeL QbC QaB QxM Qxj Qp3 QqW Qrh Qfy Qbi Qm2.
Local Opaque functions keeps_key Qag.entry_ok YEi forallb.
Import QQK Qcz Qjg Qii Qaz QGu QxR Qsh QcE QaNU Qbw QiH Qdg Qdm QiT Qm2 Qai.
Theorem Yd7y input ctxt s0 k call msg lower:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start Yhl call ->Ya call(strlit "m")msg ->lower<=clock call ->YD QG.entry_call start lower ->YC QG.entry_call start lower ->exists target bs,Yj call msg 24=panSem.Word target/\FLOOKUP(globals call)(strlit "bs")=Some(ValWord bs) /\w2n target+24<=w2n bs.
Proof.
intros D start Site Msg Cut U P.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YR guestAst _ s0 D)]).
destruct(YcR3 start call(proj1 M)Site)as(sys&mid&ex&ef&target&ev&mark&after&Root&Route&_&_&_&Target&_).
destruct(Y7D input ctxt s0 k sys target D Root Target)as(bs&B&Old).
destruct(YcRb start call msg lower M(Yae _ _ _ D)Site U P Cut Msg)as(p&Name&_&_&Cell&_).
assert(T:Ya call(strlit "target")target)by(unfold Ya;rewrite(Ymc _ _ _ _(strlit "target")_ _ system_prefix_to_out ltac:(vm_compute;reflexivity) (YP _ _(proj1 M)_ _ Root)Route);exact Target).
unfold Ya in Name,T;rewrite T in Name;injection Name as<-.
exists target,bs;split;[exact Cell|split;[|exact Old]].
rewrite(proj2(Yal _ _(proj1 Qm2.block_pointer_after_init)_ _ _ _(YP _ _(proj1 M)_ _ Root) (eq_refl:keeps_key(strlit "bs")Ydm(Yi guestFn_process_unchecked_system_transaction)=true) (YdJ _ _ _ _ _ Route)));exact B.
Qed.
End Qabr.
Module QB1.
Import QaA Qbo Qbc QaK QcH Qaz QaV Qgs Qai QfD QZ Qha Qg3.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ Qaf QaN Qeu Qag QcG Qe6 Qfk Qc1 Qdq QbN Qbr QdJ QU QaS Qdx Qc4 ProtectedGlobal Qbv Qck Qax.
Open Scope N_scope.
Import Parameters.
Import Qa7 Qbi Qf3 QbC QbE QfC Qay Qam QaZ Qah Qak QQ Qaa Qbz QaT Qda Qfy Qf2 Qdg QeG Qbw QaX QG Qa4 Qae Qad Qao QbL.
Import SourceSemantics.
Import Qab Qaj QcU QeB Qbd QbQ Qd4 QaQ QaH Qdn QZ Qbj QG Qc6 QdQ QeK QcC.
Local Opaque guestAst Yh.
Import Qem.
Import lemmas.
Import Qav QY QU Qaw Qak QZ Qdl Qc9 QcE QfB QaT Qbi QeL QbC Qft Qf8 QdS Qgb Qbj Qab Qam QcV Qah Qhb Qgm Qg6 Qge Qhj QfY Qhl Qg0 Qhn Qhg Qg4 Qho Qhf QgD QgL QeV QfW QgW Qan Qhu Qhw QaM Qhk Qhq Qcn QhE QhA QhB Qgi QaB QhG Qhx QcO Qg9 QdK Qay QhJ Qht Qg7 QgX QgY Qbp Qcf Qd9 Qbz Qfj Qau Qag QhM QbW QeC Qhp Qgz QbT QhY Qb2 QhR Qd7 Qhh QhV Qhc QhX QhZ QhP QeR Qfx Qcq QhL Qdw Qdp Qex Qac Qaz QfA Qff Qa9 Qas Qb7 QeS Qev Qf0 QaD QbA QaW Qdc Qdy Qa3 QfV Qh3 Qb3 Qaq.
Import alignment.
Import Qcm Qbs Qf6 Qeb Qbq Qb1 Qgr QcK QiS QgG QbB QLW Qof QiH QpV Qp3 QGu Qbm Qvb QxH Qcy QdQ Q6r Q59 QgN Qym Q6L Qwr QQC QK5 QOD QPv QA4 Qb7 Qdm Qdg Qmi QJ6 Qabp Q70 QxS QbN Qo9 QyE Qbr Qe6 Qabr QaNU QTo QTu QUh Q4Q.
Definition YfZ {F}(s:state 64 F)(msg bs:word 64):=exists ptr,sourceBase<=w2n ptr/\w2n ptr+24<=w2n bs/\Yj s msg 24=Word ptr/\Yj s msg 32=Word ptr/\
Yj s msg 104=Word ptr/\Yj s msg 136=Word(n2w 0) /\forall j,7<=j<=10 ->Yj s msg(8*j)=Word(n2w 0).
Lemma YEL {F}(s:state 64 F)msg bs:YfZ s msg bs ->Yd3t s msg.
Proof. intros(ptr&L&_&V&R&_&_&Z);split;[exists ptr;auto|exact Z]. Qed.
Lemma Y0H {F}(s t:state 64 F)msg bs hp stop:YfZ s msg bs ->table_heap_frame s t hp stop ->w2n msg+176<=w2n hp ->YfZ t msg bs.
Proof.
intros(ptr&L&End&V&R&Code&Flag&Z)[_ _ _ _ _ _ _ _ Keep]Fit.
exists ptr;split;[exact L|split;[exact End|]];unfold Yj in*.
assert(K:forall off,off+8<=176 ->memory t(msg+n2w off)%w=memory s(msg+n2w off)%w).
{ intros off Small;apply Keep;rewrite Yq by(pose proof(w2n_lt hp);lia);lia. }
split;[rewrite K by lia;exact V|split;[rewrite K by lia;exact R|split;[rewrite K by lia;exact Code|split;[rewrite K by lia;exact Flag|intros j J;rewrite K by lia;exact(Z j J)]]]].
Qed.
Lemma YOU {F}(s t:state 64 F)bs pl rows n bo arr tx log builder msg fence first hp stop:YcW s bs pl rows n bo arr tx log builder msg fence first ->table_heap_frame s t hp stop ->w2n msg+176<=w2n hp.
Proof.
intros(h&old&fresh&warm&H&_&_&_&_&_&Top&Limit&_) [P _ _ _ _ _ _ _ _].
unfold Yo in H;rewrite P in H;injection H as<-;lia.
Qed.
Theorem Yd7z input ctxt s0 k wrapper msg lower bs:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start Yhl wrapper ->YD QG.entry_call start lower ->YC QG.entry_call start lower ->lower<=clock wrapper ->Ya wrapper(strlit "m")msg ->FLOOKUP(globals wrapper)(strlit "bs")=Some(ValWord bs) ->YfZ wrapper msg bs.
Proof.
intros D start At U P Time Msg Bs;assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YR guestAst _ s0 D)]).
destruct(YcRb start wrapper msg lower M(Yae _ _ _ D)At U P Time Msg)as(ptr&Target&L&_&V&Rec).
destruct(Yd7y input ctxt s0 k wrapper msg lower D At Msg Time U P)as(v&base&Q&B&End).
rewrite V in Q;injection Q as<-;rewrite Bs in B;injection B as<-.
exists ptr;split;[exact L|split;[exact End|split;[exact V|split;[exact Rec|split;[exact(YcbQ start wrapper msg ptr lower M(Yae _ _ _ D)At U P Time Msg Target)|split;[exact(YcSO input ctxt s0 k wrapper msg lower D At U P Time Msg)|]]]]]].
intros j J;exact(Yd3s input ctxt s0 k wrapper msg lower j J D At U P Time Msg).
Qed.
End QB1.
Module Qabs.
Import QaV Qgs Qai QfD QZ Qha Qg3.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ Qaf QaN Qeu Qag QcG Qe6 Qfk Qc1 Qdq QbN Qbr QdJ QU QaS Qdx Qc4 ProtectedGlobal Qbv Qck Qax.
Open Scope N_scope.
Import Parameters.
Import Qa7 Qbi Qf3 QbC QbE QfC Qay Qam QaZ Qah Qak QQ Qaa Qbz QaT Qda Qfy Qf2 Qdg QeG Qbw QaX QG Qa4 Qae Qad Qao QbL.
Import SourceSemantics.
Import Qab Qaj QcU QeB Qbd QbQ Qd4 QaQ QaH Qdn QZ Qbj QG Qc6 QdQ QeK QcC.
Local Opaque guestAst Yh.
Import Qem.
Import lemmas.
Import Qav QY QU Qaw Qak QZ Qdl Qc9 QcE QfB QaT Qbi QeL QbC Qft Qf8 QdS Qgb Qbj Qab Qam QcV Qah Qhb Qgm Qg6 Qge Qhj QfY Qhl Qg0 Qhn Qhg Qg4 Qho Qhf QgD QgL QeV QfW QgW Qan Qhu Qhw QaM Qhk Qhq Qcn QhE QhA QhB Qgi QaB QhG Qhx QcO Qg9 QdK Qay QhJ Qht Qg7 QgX QgY Qbp Qcf Qd9 Qbz Qfj Qau Qag QhM QbW QeC Qhp Qgz QbT QhY Qb2 QhR Qd7 Qhh QhV Qhc QhX QhZ QhP QeR Qfx Qcq QhL Qdw Qdp Qex Qac Qaz QfA Qff Qa9 Qas Qb7 QeS Qev Qf0 QaD Qbs.
Theorem Yd80 input ctxt s0 k sys lower:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start(Yi guestFn_process_unchecked_system_transaction)sys ->lower<=clock sys ->YD QG.entry_call start lower ->YC QG.entry_call start lower ->exists b first bo arr pl rows n bs,reached QG.entry_call start YaV b/\
reached YaV b(Yi guestFn_process_unchecked_system_transaction)first/\
Yl first=Yl b/\(first=sys \/Y2L YkW b YoZ first sys) /\
YFw first bo arr(n2w 0) /\withdrawal_inputs b pl rows n bs/\w2n bs+80<=w2n(YE bs) /\YFH first bs pl rows n bo arr.
Proof.
intros D start Sys Cut U P.
destruct(YczG input ctxt s0 k sys lower D Sys Cut U P)as(b&first&hdr&bo&arr&pl&rows&n&bs&Visit&At&Frame&Which&J&W&KeyEnd&Low&Group&Builder).
pose proof(YmG input ctxt s0 k first _ first D(Yn _ _ _ _ _ _ Visit At)(reached_root _ _))as Key.
exists b,first,bo,arr,pl,rows,n,bs;exact(conj Visit(conj At(conj Frame(conj Which(conj J(conj W(conj(proj1(proj2 Group))(YczP b first hdr bs pl rows n bo arr Frame W Group KeyEnd Low Key J Builder)))))))).
Qed.
End Qabs.
Module Qabt.
Import Base Classical.
Import words.
Import finite_map.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import QJ QaN QaC Qaw Qac QU.
Open Scope N_scope.
Local Opaque evaluate.
Import QN QT QqJ QwG.
Lemma Yd81 {F} root(start s t:state 64 F)key sh f args q ret:code s=Yh ->@Y9w F f ->reached root start(DecCall key sh f args q)s ->evaluate(DecCall key sh f args q,s)=(Some(Exception(strlit "EvmErr")ret),t) ->exists vs b ls rt v mid last,extra.OPT_MMAP(eval s)args=Some vs/\lookup_code(code s)f vs=Some(b,(ls,rt)) /\
reached root start b(set_locals ls(dec_clock s)) /\evaluate(b,set_locals ls(dec_clock s))=(Some(panSem.Return v),mid) /\
reached root start q(set_var key v(set_locals(locals s)mid)) /\
evaluate(q,set_var key v(set_locals(locals s)mid))=(Some(Exception(strlit "EvmErr")ret),last) /\Yl t=Yl last.
Proof.
intros Cs Safe R E;rewrite evaluate_eqn in E;cbn[evaluate_body]in E.
destruct(extra.OPT_MMAP _ _)as[vs|]eqn:A;[|discriminate].
destruct(lookup_code _ _ _)as[[b[ls rt]]|]eqn:L;[|discriminate].
destruct(clock s=?0)eqn:C;[discriminate|apply N.eqb_neq in C];rewrite fix_clock_evaluate in E.
destruct(evaluate(b,set_locals ls(dec_clock s)))as[[r|]z]eqn:Call;[destruct r|];try discriminate E.
2:{ injection E as Tag Val _;subst;rewrite Cs in L;exact(False_rect _(Safe _ _ _ _ L(set_locals ls(dec_clock s))z _ Cs Call)). }
destruct(_&&_)%bool eqn:Sh;[|discriminate];apply Bool.andb_true_iff in Sh as[S T];apply bool_decide_spec in S,T.
destruct(evaluate(q,_))as[r last]eqn:Tail;injection E as -> <-.
assert(Entry:entry_call s f args b ls rt)by(exists vs;auto).
eexists vs,b,ls,rt,_,z,last;split;[reflexivity|split;[exact L|split;[eapply reached_child;[exact R|eapply bound_run;exact Entry]|split;[exact Call|split;[eapply reached_child;[exact R|eapply continuation_run;eassumption]|split;[exact Tail|reflexivity]]]]]].
Qed.
End Qabt.
Module Qjz.
Import Base Classical.
Import words.
Import finite_map.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import QJ QaN QaC Qaw Qac QU.
Open Scope N_scope.
Local Opaque evaluate.
Import QN QT QqJ QwG Qabt QgG QaY Qaf.
Definition Ydy(raised:bool)(v:panSem.v 64):option(result 64):=Some(if raised then Exception(strlit "EvmErr")v else panSem.Return v).
Lemma Yd82 {F} raised root(start s t:state 64 F)key sh f args q ret:code s=Yh ->@Y9w F f ->reached root start(DecCall key sh f args q)s ->evaluate(DecCall key sh f args q,s)=(Ydy raised ret,t) ->exists vs b ls rt v mid last,extra.OPT_MMAP(eval s)args=Some vs/\lookup_code(code s)f vs=Some(b,(ls,rt)) /\
reached root start b(set_locals ls(dec_clock s)) /\evaluate(b,set_locals ls(dec_clock s))=(Some(panSem.Return v),mid) /\
reached root start q(set_var key v(set_locals(locals s)mid)) /\
evaluate(q,set_var key v(set_locals(locals s)mid))=(Ydy raised ret,last) /\Yl t=Yl last.
Proof. intros C Safe;destruct raised;[apply Yd81;assumption|apply YKa]. Qed.
Lemma Yd83 {F} raised name sh e p(s t:state 64 F)value:evaluate(Dec name sh e p,s)=(Ydy raised value,t) ->exists v u,eval s e=Some v/\ evaluate(p,set_var name v s)=(Ydy raised value,u) /\
t=set_locals(res_var(locals u) (name,FLOOKUP(locals s)name))u.
Proof.
destruct raised;[|apply returned_decl]. cbn[Ydy];rewrite evaluate_eqn;cbn[evaluate_body]. destruct(eval s e)as[v|];[|discriminate];destruct(bool_decide _);[|discriminate]. destruct(evaluate(p,_))as[r u]eqn:B;intros[= -> <-];exists v,u;auto.
Qed.
Lemma Yd84 {F} raised(s t:state 64 F)g arm q ret:
(forall w,eval s g=Some(ValWord w) ->w=n2w 0) ->evaluate(Seq(If g arm Skip)q,s)=(Ydy raised ret,t) ->evaluate(q,s)=(Ydy raised ret,t).
Proof.
all:destruct raised;cbn[Ydy];intros Zero Run;rewrite evaluate_eqn in Run;cbn[evaluate_body]in Run;rewrite fix_clock_evaluate,(evaluate_eqn(If _ _ _))in Run;cbn[evaluate_body]in Run.
all:destruct(eval s g)as[[[w]| |]|]eqn:V;try discriminate Run;specialize(Zero w eq_refl);subst w.
all:change(negb(bool_decide((n2w 0:word 64)=n2w 0)))with false in Run;rewrite(evaluate_eqn Skip)in Run;exact Run.
Qed.
Lemma Yd85 {F} raised root(start s t:state 64 F)g arm q ret:reached root start(Seq(If g arm Skip)q)s ->(forall w,eval s g=Some(ValWord w) ->w=n2w 0) ->evaluate(Seq(If g arm Skip)q,s)=(Ydy raised ret,t) ->reached root start q s.
Proof.
all:destruct raised;cbn[Ydy];intros At Zero Run;apply(reached_child _ _ _ _ _ _ At);apply seq_right_run.
all:rewrite evaluate_eqn in Run;cbn[evaluate_body]in Run;rewrite fix_clock_evaluate,(evaluate_eqn(If _ _ _))in Run;cbn[evaluate_body]in Run.
all:rewrite evaluate_eqn;cbn[evaluate_body];destruct(eval s g)as[[[w]| |]|]eqn:V;try discriminate Run.
all:specialize(Zero w eq_refl);subst;reflexivity.
Qed.
End Qjz.
Module Qabu.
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
Import Qvz QBW QbU Qfe QwF.
Open Scope N_scope.
Import Qd5 Qsk Qx3 Qak QY QN QT QU QbZ Qbk Qat QaC.
Import QG3 Qvz FrameIterationWork Qeh Qfe.
Import QcZ Qto QcY Qa5 Qa8 QCo QCp Qba QFH QGK Qju Qyi QJ QiD.
Import Qa2 ProtectedGlobal Qde QGD QGh Qf9.
Import Qf5 Qd2 Qi1 Qjo QbV Qbl QQ QGW QnO QbD QZ QIN QzM QxC QdG Qe5 QaJ Qah Qac QbG Qui QqB.
Local Opaque evaluate.
Import QcP Qq5 QaK Qb4 Qay QdM Qbf Qaf QG.
Import SourceSemantics.
Import Qaj Qam Qag Qcc Qbt QbX Qbu Qao QaU Qct Qw2 Qq5 QbG QcP QD5 QnJ QjM QbC QgP QJm QcZ Qab QNd QWG Qdd QaA5 QgI Q89 QdN QA0 Qbe QcD QaA3 Qbn Qap QaG QaL Qn3 Qdj QbY QhO QQB QaA8 QjO Qax Qbj QaO Qbw QZ Qmy QaA9.
Import asm.
Import panLang.
Import Qga Q1p QVq.
Import Parameters.
Import QoM QBc QrE Qt4 Qaa QJs QJx QQv Qbv QwY Qzv QbG QjC Qaj Qav.
Import SourceSemantics Parameters.
Import QaEr Quf QKd QqG Qjx QaF QRm QdS QaBN.
Import Qjz QgG QyM Q9h.
Definition Yd86:prog 64:=Call(Some(None,None))(strlit "prepare_dispatch")[].
Definition Yd87:prog 64:=Seq Skip(panLang.Return(Const(n2w 0))).
Lemma Y6w {F}(s:state 64 F)q:evaluate(Seq Skip q,s)=evaluate(q,s).
Proof. rewrite evaluate_eqn;cbn[evaluate_body];rewrite fix_clock_evaluate,(evaluate_eqn Skip);reflexivity. Qed.
Lemma Yd88 {F}(s:state 64 F):evaluate(Yd87,s)=(Some(panSem.Return(ValWord(n2w 0))),empty_locals s).
Proof. unfold Yd87;rewrite Y6w,evaluate_eqn;reflexivity. Qed.
Lemma Yd89 {F} raised(s t:state 64 F)rv:code s=Yh ->evaluate(Seq Yd86 Yd87,s)=(Ydy raised rv,t) ->exists en fin v,reached(Seq Yd86 Yd87)s YaI en/\Yl en=Yl s/\
evaluate(YaI,en)=(Ydy raised v,fin) /\Yl t=Yl fin.
Proof.
intros C Run;rewrite evaluate_eqn in Run;cbn[evaluate_body]in Run;rewrite fix_clock_evaluate in Run.
assert(Fn:FLOOKUP Yh(strlit "prepare_dispatch")=Some([],(YaI,One)))by(vm_compute;reflexivity).
unfold Yd86 in Run;rewrite(evaluate_eqn(Call _ _ _))in Run;cbn[evaluate_body extra.OPT_MMAP]in Run.
assert(L:lookup_code(code s)(strlit "prepare_dispatch")([]:list(panSem.v 64))=Some(YaI,(FEMPTY,One))).
{ unfold lookup_code;rewrite C,Fn;cbn[list.LENGTH list.ZIP List.map fst snd].
assert(Distinct:list.LIST_REL(fun(arg:varname*shape)(v:panSem.v 64)=>snd arg=shape_of v)[][])by constructor.
now rewrite((proj2(bool_decide_spec _))Distinct). }
rewrite L in Run.
destruct(clock s=?0)eqn:Tick;[destruct raised;discriminate Run|];apply N.eqb_neq in Tick;rewrite fix_clock_evaluate in Run.
set(en:=set_locals FEMPTY(dec_clock s)).
assert(At:reached(Seq Yd86 Yd87)s YaI en).
{ eapply reached_child;[eapply reached_child;[apply reached_root|apply seq_left_run]|];unfold Yd86;apply called_run with(rt:=One);exists[];split;[reflexivity|split;[exact L|exact Tick]]. }
lazymatch type of Run with context[evaluate(YaI,?st)]=>change st with en in Run end.
destruct(evaluate(YaI,en))as[[r|]fin]eqn:R;[destruct r|];try(destruct raised;discriminate Run).
all:try match type of Run with context[negb ?test]=>destruct(negb test)eqn:Check;[destruct raised;discriminate Run|]end.
all:try rewrite Yd88 in Run.
all:destruct raised;cbn[Ydy]in Run;try discriminate Run;injection Run as Eq End;subst;do 3 eexists;split;[exact At|split;[reflexivity|split;[exact R|reflexivity]]].
Qed.
End Qabu.
Module Qabv.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Qac QJ QaN QcH Q6E QN QT Qdj QaK QQ Qrn Qe2 QdL Qah QG Qaf Qam.
Open Scope N_scope.
Local Opaque evaluate Yh.
Lemma Yd8A {F}(s t:state 64 F)ret:code s=Yh ->evaluate(YJs,s)=(Some(panSem.Return ret),t) ->exists en failed exn handler,Yl en=Yl s/\ reached YJs s YaY en/\
evaluate(YaY,en)=(Some(Exception(strlit "EvmErr")exn),failed) /\
Yl handler=Yl failed/\ reached YJs s Yj6 handler/\
evaluate(Yj6,handler)=(Some(panSem.Return ret),t).
Proof.
intros C Run;unfold YJs in Run;rewrite evaluate_eqn in Run;cbn[evaluate_body extra.OPT_MMAP]in Run.
destruct(lookup_code _ _ _)as[[b[ls rt]]|]eqn:L;[|discriminate Run].
assert(Fn:FLOOKUP Yh(strlit "depth0_prepare")=Some([],(YaY,One)))by(vm_compute;reflexivity).
pose proof(Yaj _ _ _ _ _ _ _ _ _ C Fn L)as ->.
destruct(clock s=?0)eqn:Cl;[discriminate Run|apply N.eqb_neq in Cl];rewrite fix_clock_evaluate in Run.
assert(Enter:QJ.entry_call s(strlit "depth0_prepare")[]YaY ls rt)by(exists[];auto).
set(en:=set_locals ls(dec_clock s))in*;destruct(evaluate(YaY,en))as[[res|]failed]eqn:E;[destruct res|];try discriminate Run.
all:try solve[destruct(negb _)in Run;discriminate Run].
destruct(bool_decide _)eqn:Tag in Run;[apply bool_decide_spec in Tag;subst|discriminate Run].
destruct(FLOOKUP _ _)as[sh|]eqn:Shape in Run;[|discriminate Run];destruct(_&&_)%bool eqn:Good in Run;[|discriminate Run].
apply andb_true_iff in Good as(S&V);apply bool_decide_spec in S.
lazymatch type of Run with evaluate(_,?h)=_=>exists en,failed,v,h end.
split;[reflexivity|split;[eapply reached_child;[apply reached_root|eapply called_run;exact Enter]|]].
split;[exact E|split;[reflexivity|split;[eapply reached_child;[apply reached_root|eapply handler_run;eassumption]|exact Run]]].
Qed.
Import Qi7 QaP QbX Qbt Qg2 Qa2 QY Qaa.
End Qabv.
Module QXv.
Import Qaa QaE Qat.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Qac QJ QaN QcH Q6E QN QT Qdj QaK QQ Qrn Qe2 QdL Qah QG Qaf Qam.
Open Scope N_scope.
Local Opaque evaluate Yh.
Import Qabu Qjz Qdj Qe9 Qabv.
Definition Yd8B {F} (raised:bool) (s finish t:state 64 F)(ret:panSem.v 64):Prop:=if raised then exists h last,reached Yay s Yj6 h/\Yl h=Yl finish/\evaluate(Yj6,h)=(Some(panSem.Return ret),last) /\memory t=memory last
else exists post,reached Yay s prepared post/\Yy post=Yy finish/\evaluate(prepared,post)=(Some(panSem.Return ret),t).
End QXv.
Module Qnm.
Import Base Classical.
Import words.
Import string.
Import finite_map.
Import mlstring.
Import panLang.
Import Ast.
Import QN Qax Qdj.
Open Scope N_scope.
Import panSem.
Import Q0h QqJ QwG QJ.
Definition Yd8C:=map strlit[
"_rlp_validate_items_body";"acct_empty";"acct_is_empty";"acct_new";"add_sat";
"alloc";"compute_jumpdests";"decode_account_from_leaf";"ext_code_of";"get_account";
"get_account_optional";"get_code";"get_delegated_code_address";"get_pre_state_account";"get_pre_state_account_optional";
"heap_mark";"heap_release";"htab_find_leaf";"htab_first_diff";"htab_get";
"htab_grow";"htab_has";"htab_new_internal";"htab_new_leaf";"htab_new_node";
"htab_set";"is_account_alive";"is_valid_delegation";"is_warm_address";"keccak256";
"keccak_absorb_block";"keccak_f1600";"key_to_nibbles";"memcpy";"memeq";
"memzero";"mpt_fail";"nodedb_lookup";"record_pre_state_read";"rlp_decode_fully";
"rlp_fail";"rlp_item";"rlp_item_header";"rlp_item_total";"rlp_item_total_unchecked";
"rlp_list_count";"rlp_list_to_slices";"rlp_read_length";"rlp_validate_items";"scratch_alloc";
"scratch_mark";"scratch_release";"sk_make";"trap_with";"trie_lookup";
"trie_walk";"u256_is_zero";"warm_address";"ws_account_leaf";"ws_get_account_optional";
"ws_get_code"].
Definition YoO(f:funname):=existsb(fun n=>bool_decide(f=n))Yd8C.
Definition Y6d(p:prog 64):=match p with Raise tag _=>bool_decide(tag=strlit "EvmErr")|_=>false end.
Example dispatch_nonfee_closed:forallb(YaG Y6d YoO)(functions guestAst)=true.
Proof. vm_compute;reflexivity. Qed.
Local Opaque Yh guestAst evaluate.
Lemma YhT {F} f:YoO f=true ->@Y9w F f.
Proof.
intros Name args p ls rt L s t err C E.
unfold lookup_code in L;destruct(FLOOKUP Yh f)as[[ps[b sh]]|]eqn:Decl;[|discriminate L].
destruct(_&&_)%bool in L;[injection L as<- _<-|discriminate L].
pose proof(Yayx Y6d YoO dispatch_nonfee_closed f ps b sh Decl Name)as Check.
destruct(YcCu(strlit "EvmErr")err(b,s)t E)as(label&e&u&At& -> &_).
pose proof(YaU Y6d YoO dispatch_nonfee_closed b s(Raise(strlit "EvmErr")e)u C Check At)as Abs;discriminate Abs.
Qed.
End Qnm.
Module Q9b.
Import Base Classical.
Import words alignment.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import Parameters.
Import QG QT QN QJ QQ QbN Qbr Qaf QU Qai QbE Qmn Qkr QVy QY QaP QgO QjL Qc8 QL5 QgM QdR QV3 Qck.
Open Scope N_scope.
Local Opaque evaluate Yh.
Import finite_map.
Import panLang.
Import Qjw Qgg Qc6 Qdn Qjm Qad QZ Qae QWd Qaa Qda.
Import SourceSemantics.
Import QiT QAl Qvg QmJ QaK QcH QyE Qfw Qac Qaj Qav Qap QXk Qo9 QC0 Qrn QiV QdL Qe9.
Local Opaque guestAst.
Import Qab QdL QvC.
Import Qeg Qmi QNF QJ6 QyM Qbl QbY Qn3 QbX Qao QaF QXd Qb4 Qah Q5z Qjx QnZ FrameIterationWork QdG Qe2 Qdj Qac QbG QrE Qga.
Import QUh Q4Q QSW QaQ QbQ QaH Qae Qau QPP QrL QZ.
Import alignment.
Import QTo QTu QFj Qga QC0 Q2d Qfv.
Import lemmas.
Import asm.
Import panLang.
Import Qaad Qkr QbB Qam Qbj Qax Qao QcY QaY Qaw QMr Qof QiH.
Local Opaque guestAst Yh evaluate.
Import QgG QaN QPk Qac QKN Qabt Qnm.
Lemma Yd8D {F} root(start s t:state 64 F)key sh e q err:reached root start(Dec key sh e q)s ->evaluate(Dec key sh e q,s)=(Some(Exception(strlit "EvmErr")err),t) ->exists v u,reached root start q(set_var key v s) /\ evaluate(q,set_var key v s)=(Some(Exception(strlit "EvmErr")err),u) /\Yl t=Yl u.
Proof.
intros At E;rewrite evaluate_eqn in E;cbn[evaluate_body]in E;destruct(eval s e)as[v|]eqn:V;[|discriminate].
destruct(bool_decide _)eqn:S;[apply bool_decide_spec in S|discriminate].
destruct(evaluate(q,_))as[r u]eqn:R;injection E as -> <-;exists v,u;split;[eapply reached_child;[exact At|apply dec_run;assumption]|split;[exact R|reflexivity]].
Qed.
Theorem Yd8E {F} root(start s t:state 64 F)msg ret:code s=Yh ->reached root start Yd4B s ->Ya s(strlit "msg")msg ->evaluate(Yd4B,s)=(Some(Exception(strlit "EvmErr")ret),t) ->exists u z,reached root start Yfl u/\Ya u(strlit "msg")msg/\Yl u=Yl s/\evaluate(Yfl,u)=(Some(Exception(strlit "EvmErr")ret),z) /\Yl t=Yl z.
Proof.
intros C At Msg Run;rewrite code_resume_shape in At,Run.
destruct(Yd8D _ _ _ _ _ _ _ _ _ At Run)as(v&l&A&Body&Exit).
destruct(Yd8D _ _ _ _ _ _ _ _ _ A Body)as(n&l' &A' &Next&Exit').
destruct(Yd81 _ _ _ _ _ _ _ _ _ _(C:code(set_var(strlit "code_n")n(set_var(strlit "code")v s))=Yh) (YhT(strlit "get_delegated_code_address")eq_refl)A' Next)as(vs&pc&ls&rt&val&z&last&Args&Look&_&Test&Post&Tail&Final).
assert(Fn:FLOOKUP Yh(strlit "get_delegated_code_address")=Some([(strlit "code",One);(strlit "n",One)],(Yi guestFn_get_delegated_code_address,One)))by(vm_compute;reflexivity).
change(lookup_code(code s)(strlit "get_delegated_code_address")vs=Some(pc,(ls,rt)))in Look;pose proof(Yaj _ _ _ _ _ _ _ _ _ C Fn Look)as ->.
lazymatch type of Tail with evaluate(_,?post)=_=>exists post,last end;split;[exact Post|split].
- unfold Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;exact Msg.
- split;[lazymatch type of Test with evaluate(_,?callee)=_=>exact(Yd4E callee _ _ C Test)end|split;[exact Tail|now rewrite Exit,Exit',Final]].
Qed.
End Q9b.
Module Qabw.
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
Import Qvz QBW QbU Qfe QwF.
Open Scope N_scope.
Import Qd5 Qsk Qx3 Qak QY QN QT QU QbZ Qbk Qat QaC.
Import QG3 Qvz FrameIterationWork Qeh Qfe.
Import QcZ Qto QcY Qa5 Qa8 QCo QCp Qba QFH QGK Qju Qyi QJ QiD.
Import Qa2 ProtectedGlobal Qde QGD QGh Qf9.
Import Qf5 Qd2 Qi1 Qjo QbV Qbl QQ QGW QnO QbD QZ QIN QzM QxC QdG Qe5 QaJ Qah Qac QbG Qui QqB.
Local Opaque evaluate.
Import QcP Qq5 QaK Qb4 Qay QdM Qbf Qaf QG.
Import SourceSemantics.
Import Qaj Qam Qag Qcc Qbt QbX Qbu Qao QaU Qct Qw2 Qq5 QbG QcP QD5 QnJ QjM QbC QgP QJm QcZ Qab QNd QWG Qdd QaA5 QgI Q89 QdN QA0 Qbe QcD QaA3 Qbn Qap QaG QaL Qn3 Qdj QbY QhO QQB QaA8 QjO Qax Qbj QaO Qbw QZ Qmy QaA9.
Import asm.
Import panLang.
Import Qga Q1p QVq.
Import Parameters.
Import QoM QBc QrE Qt4 Qaa QJs QJx QQv Qbv QwY Qzv QbG QjC Qaj Qav.
Import SourceSemantics Parameters.
Import QaEr Quf QKd QqG QCM QNJ QNZ QtK QQ7 QaEu QaP QaEv QaEw QaF Qjx Qi0 QaMv Qbl.
Theorem Yd8F {F}(en s:state 64 F)ev msg addr a e dst value:code en=Yh ->FLOOKUP(globals en)(strlit "ev")=Some(ValWord ev) ->memaddrs en(ev+n2w 112)%w ->Yj en ev 112=panSem.Word msg ->
(forall i,List.In i[104;112;120;168] ->addr<>(msg+n2w i)%w) ->reached YaI en(Store a e)s ->YWr(Store a e)=true ->eval s a=Some(ValWord dst) ->eval s e=Some value ->misses_words addr dst(flatten value).
Proof.
intros C Ev D Cell Away At Mark Dest Value.
pose proof(YbRA en s ev msg(Store a e)C Ev D Cell At Mark)as M.
destruct(YKz YWr Yob dispatch_writer_exclusion YaI
FEMPTY dispatch_message_shapes en s a e C ltac:(intros k sh Bad;discriminate Bad)At Mark value Value)as(w& ->).
destruct(YbRB a e Mark)as(i&In& ->).
rewrite(Ybe s _ msg _ M)in Dest;injection Dest as<-;split;[|exact Logic.I].
exact(Away i In).
Qed.
Lemma Yd8G {F}(en s t:state 64 F)ev msg addr a e r:mapped en ->FLOOKUP(globals en)(strlit "ev")=Some(ValWord ev) ->YdT ev ->Yj en ev 112=panSem.Word msg ->(forall i,List.In i[104;112;120;168] ->addr<>(msg+n2w i)%w) ->(forall i,i<=192 ->addr<>(ev+n2w i)%w) ->reached YaI en(Store a e)s ->YbRL a e=true ->evaluate(Store a e,s)=(r,t) ->memory t addr=memory s addr.
Proof.
intros M Ev Cells V Away Below At Q E;pose proof(proj1 M)as C.
assert(Sep:forall dst v,eval s a=Some(ValWord dst) ->eval s e=Some v ->misses_words addr dst(flatten v)).
{ intros dst v Dest Val;unfold YbRL in Q;apply Bool.orb_true_iff in Q as[Message|Frame].
+apply(Yd8F en s ev msg addr a e dst v C Ev);try assumption.
rewrite(proj2 M);apply(proj2 Cells);try lia;reflexivity.
+destruct(YKz Y27 Yob dispatch_frame_nested YaI FEMPTY dispatch_frame_shapes
en s a e C ltac:(intros k sh Bad;discriminate Bad)At Frame v Val)as(w& ->).
destruct(YbRH a e Frame)as(i&Inside& ->).
pose proof(proj2(Yal _ _(proj1 active_writer_table)_ en _ _ C dispatch_keeps_ev At))as G.
change(eval s(Yfs(strlit "ev")i)=Some(ValWord dst))in Dest;rewrite(YdC s _ ev i(eq_trans G Ev))in Dest;injection Dest as<-;split;[|exact Logic.I].
assert(B:i<=80)by(destruct Inside as[<-|[<-|[<-|[]]]];lia).
apply Below;lia. }
rewrite evaluate_eqn in E;cbn[evaluate_body]in E.
destruct(eval s a)as[[[dst]| | ]|]eqn:A in E;try solve[injection E as<- <-;reflexivity].
destruct(eval s e)as[v|]eqn:Val in E;[|injection E as<- <-;reflexivity].
destruct(mem_stores _ _ _ _)as[m|]eqn:Put in E;injection E as<- <-;[|reflexivity].
exact(YCn _ _ _ _ _ _(Sep dst v A Val)Put).
Qed.
End Qabw.
Module QZ8.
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
Import Qvz QBW QbU Qfe QwF.
Open Scope N_scope.
Import Qd5 Qsk Qx3 Qak QY QN QT QU QbZ Qbk Qat QaC.
Import QG3 Qvz FrameIterationWork Qeh Qfe.
Import QcZ Qto QcY Qa5 Qa8 QCo QCp Qba QFH QGK Qju Qyi QJ QiD.
Import Qa2 ProtectedGlobal Qde QGD QGh Qf9.
Import Qf5 Qd2 Qi1 Qjo QbV Qbl QQ QGW QnO QbD QZ QIN QzM QxC QdG Qe5 QaJ Qah Qac QbG Qui QqB.
Local Opaque evaluate.
Import QcP Qq5 QaK Qb4 Qay QdM Qbf Qaf QG.
Import SourceSemantics.
Import Qaj Qam Qag Qcc Qbt QbX Qbu Qao QaU Qct Qw2 Qq5 QbG QcP QD5 QnJ QjM QbC QgP QJm QcZ Qab QNd QWG Qdd QaA5 QgI Q89 QdN QA0 Qbe QcD QaA3 Qbn Qap QaG QaL Qn3 Qdj QbY QhO QQB QaA8 QjO Qax Qbj QaO Qbw QZ Qmy QaA9.
Import asm.
Import panLang.
Import Qga Q1p QVq.
Import Parameters.
Import QoM QBc QrE Qt4 Qaa QJs QJx QQv Qbv QwY Qzv QbG QjC Qaj Qav.
Import SourceSemantics Parameters.
Import QaEr Quf QKd QqG QCM QNJ QNZ QtK QQ7 QaEu QaP QaEv QaEw QaF Qjx Qi0 QaMv Qbl Qabw.
Import asm.
Import QKN QbJ QaB.
Import panLang.
Definition Yd8H:=match Yfl with Seq(If _ p _)_=>p|_=>panLang.Skip end.
Definition YfD:=match Yfl with Seq _ p=>p|_=>panLang.Skip end.
Definition Yd8I:exp 64:=Cmp asm.NotEqual(Var Local(strlit "da"))(Const(n2w 0)).
Example delegation_tail_shape:Yfl=Seq(If Yd8I Yd8H panLang.Skip)YfD.
Proof. reflexivity. Qed.
Definition Y1g(p:prog 64):=Ylr p||match p with Store a e=>YbRL a e|_=>false end.
Example dispatch_final_check:YeN Y1g(fun f=>bool_decide(f=strlit "compute_jumpdests"))YfD=true.
Proof. vm_compute;reflexivity. Qed.
End QZ8.
Module Qabx.
Import Base.
Import words.
Import finite_map.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Qac QfI Qah QcD QJ QT QN.
Open Scope N_scope.
Import Qaf Qfw.
Import Ast.
Import Qew Qax.
Import string.
Import QaE1 Ql1 QdR Qiw Qao Qcl QGn QU QPf QaX QbC QG.
Import asm.
Import QvQ QaE2 Q3x QaE3 Qac QXA QgQ Qah QGA QaE1 Qew QGn Qou QdR QqF QgZ Q8R QaES Qos QaCL Qaw QaH Qeo Qdi QZ QgO QaER Qa0L.
Import lemmas.
Import QcQ QcY QhO Qbe.
Local Abbreviation has_body:= (Yi guestFn_htab_has).
Local Abbreviation find_body:= (Yi guestFn_htab_find_leaf).
Local Opaque evaluate Yh.
Lemma Yd8J {F}:@Y3U F(Yi guestFn_is_warm_address).
Proof. apply(Ydq _(YbV 3));vm_compute;reflexivity. Qed.
End Qabx.
Module QWJ.
Import Base Classical.
Import words alignment.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import Parameters.
Import QG QT QN QJ QQ QbN Qbr Qaf QU Qai QbE Qmn Qkr QVy QY QaP QgO QjL Qc8 QL5 QgM QdR QV3 Qck.
Open Scope N_scope.
Local Opaque evaluate Yh.
Import finite_map.
Import panLang.
Import Qjw Qgg Qc6 Qdn Qjm Qad QZ Qae QWd Qaa Qda.
Import SourceSemantics.
Import QiT QAl Qvg QmJ QaK QcH QyE Qfw Qac Qaj Qav Qap QXk Qo9 QC0 Qrn QiV QdL Qe9.
Local Opaque guestAst.
Import Qab QdL QvC.
Import Qeg Qmi QNF QJ6 QyM Qbl QbY Qn3 QbX Qao QaF QXd Qb4 Qah Q5z Qjx QnZ FrameIterationWork QdG Qe2 Qdj Qac QbG QrE Qga.
Import QUh Q4Q QSW QaQ QbQ QaH Qae Qau QPP QrL QZ.
Import alignment.
Import QTo QTu QFj Qga QC0 Q2d Qfv.
Import lemmas.
Import asm.
Import panLang.
Import Qaad Qkr QbB Qam Qbj Qax Qao QcY QaY Qaw QMr Qof QiH.
Local Opaque guestAst Yh evaluate.
Import QgG QaN QPk Qac QZ8 Qt4 QCe Qbm Qa0 Qad Qae Qpm Qbb QdI Qabx QaH QcQ Qih Qbe Qak Qah.
Definition Yd8K:=local_tail Ykt.
Definition Yjm:=match Yd8K with Seq _ p=>p|_=>Skip end.
Definition Yd8L(n:N):prog 64:=Call(Some(None,None))(strlit "charge_gas")[Const(n2w n)].
Definition delegated_warm:=Call(Some(None,None))(strlit "warm_address")[Var Local(strlit "daddr")]:prog 64.
Definition warm_test:exp 64:=Cmp asm.NotEqual(Var Local(strlit "warm"))(Const(n2w 0)).
Example cold_access_shape:Ykt=DecCall(strlit "warm")One(strlit "is_warm_address")[Var Local(strlit "daddr")]Yd8K/\
Yd8K=Seq(If warm_test(Yd8L 100)(Seq(Yd8L 3000)delegated_warm))Yjm.
Proof. split;reflexivity. Qed.
End QWJ.
Module Q68.
Import Base Classical.
Import words alignment.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import Parameters.
Import QG QT QN QJ QQ QbN Qbr Qaf QU Qai QbE Qmn Qkr QVy QY QaP QgO QjL Qc8 QL5 QgM QdR QV3 Qck.
Open Scope N_scope.
Local Opaque evaluate Yh.
Import finite_map.
Import panLang.
Import Qjw Qgg Qc6 Qdn Qjm Qad QZ Qae QWd Qaa Qda.
Import SourceSemantics.
Import QiT QAl Qvg QmJ QaK QcH QyE Qfw Qac Qaj Qav Qap QXk Qo9 QC0 Qrn QiV QdL Qe9.
Local Opaque guestAst.
Import Qab QdL QvC.
Import Qeg Qmi QNF QJ6 QyM Qbl QbY Qn3 QbX Qao QaF QXd Qb4 Qah Q5z Qjx QnZ FrameIterationWork QdG Qe2 Qdj Qac QbG QrE Qga.
Import QUh Q4Q QSW QaQ QbQ QaH Qae Qau QPP QrL QZ.
Import alignment.
Import QTo QTu QFj Qga QC0 Q2d Qfv.
Import lemmas.
Import asm.
Import panLang.
Import Qaad Qkr QbB Qam Qbj Qax Qao QcY QaY Qaw QMr Qof QiH.
Local Opaque guestAst Yh evaluate.
Import QgG QaN QPk Qac QZ8 Qt4 QCe Qbm Qa0 Qad Qae Qpm Qbb QdI Qabx QaH QcQ Qih Qbe Qak Qah.
Import QeW QWJ QaQ QcC QqE Qly QaB QhO QcY.
Definition warm_mark_args:list(exp 64):=[Ygp 168;Var Local(strlit "addr");Const(n2w 1)].
Definition warm_mark:=Call(Some(None,None))(strlit "htab_set")warm_mark_args.
Import Qc0 QgH QaA Qdy Qa3 QaW Qb3 Qaq.
Lemma Yd8M {F}(s t:state 64 F)child tab key:mapped s ->Ya s(strlit "daddr")key ->FLOOKUP(globals s)(strlit "ev")=Some(ValWord child) ->Yan s child 168 tab ->evaluate(delegated_warm,s)=(None,t) ->exists setter_entry fin rv,Yl setter_entry=Yl s/\Yl t=Yl fin/\locals t=locals s/\
Ya setter_entry(strlit "t")tab/\Ya setter_entry(strlit "key")key/\
Ya setter_entry(strlit "value")(n2w 1) /\
evaluate(Yi guestFn_htab_set,setter_entry)=(Some(panSem.Return rv),fin).
Proof.
intros M K Ev(D&Slot)Run.
destruct(Yc5 s t None _ _ Run)as(b&ls&sh&ret&z& (vs&Args&Look&_) &Call&Outer&Names).
cbn[extra.OPT_MMAP eval]in Args;rewrite K in Args;injection Args as<-.
assert(Fn:FLOOKUP Yh(strlit "warm_address")=Some([(strlit "addr",One)],(Yi guestFn_warm_address,One)))by(vm_compute;reflexivity).
unfold lookup_code in Look;rewrite(proj1 M),Fn in Look;destruct(_&&_)%bool in Look;[injection Look as<- <- <-|discriminate Look].
lazymatch type of Call with evaluate(_,?st)=_=>set(entry:=st)in*end.
change(evaluate(Seq warm_mark(panLang.Return(Const(n2w 0))),entry)=(Some(panSem.Return ret),z))in Call;destruct(YaD warm_mark _ entry z ret eq_refl Call)as(mid&Write&End).
assert(EndFrame:Yl z=Yl mid).
{ rewrite evaluate_eqn in End;cbn[evaluate_body eval]in End;destruct(_<=?_)in End;injection End as _<-;reflexivity. }
destruct(Yc5 entry mid None _ _ Write)as(pc&l&rt&rv&fin& (vals&Read&L&_) &SetCall&Inner&_).
change(extra.OPT_MMAP(eval entry)[Ygp 168;Var Local(strlit "addr");Const(n2w 1)]=Some vals)in Read.
cbn[extra.OPT_MMAP]in Read;rewrite(YeI entry child 168 tab Ev D Slot)in Read.
change(eval entry(Var Local(strlit "addr")))with(Some(ValWord key))in Read;injection Read as<-.
assert(Fs:FLOOKUP Yh(strlit "htab_set")=Some([(strlit "t",One);(strlit "key",One);(strlit "value",One)],(Yi guestFn_htab_set,One)))by(vm_compute;reflexivity).
unfold lookup_code in L;change(code entry)with(code s)in L;rewrite(proj1 M),Fs in L;destruct(_&&_)%bool in L;[injection L as<- <- <-|discriminate L].
lazymatch type of SetCall with evaluate(_,?st)=_=>set(setter_entry:=st)in*end.
exists setter_entry,fin,rv.
split;[reflexivity|split;[now rewrite Outer,EndFrame,Inner|split;[exact Names|]]].
exact(conj eq_refl(conj eq_refl(conj eq_refl SetCall))).
Qed.
Theorem Yd8N {F}(s t:state 64 F)child tab key bs tx msg fence first owns:mapped s ->Ya s(strlit "daddr")key ->FLOOKUP(globals s)(strlit "ev")=Some(ValWord child) ->Yan s child 168 tab ->Yj s msg 152=Word tab ->YaT s bs tx msg fence first owns ->owns bs 80 ->owns tx 72 ->owns fence(w2n first-w2n fence) ->w2n key+20<=dimword 64 ->
(forall a,Ycz key 20 a ->exists b len,owns b len/\YB b len a) ->evaluate(delegated_warm,s)=(None,t) ->locals t=locals s/\YaT t bs tx msg fence first owns/\
forall b len a,owns b len ->YB b len a ->memory t a=memory s a.
Proof.
intros M K Ev Slot MsgSlot G Bs Tx Fam Fit Q Run.
destruct(Yd8M s t child tab key M K Ev Slot Run)as(setter_entry&fin&rv&Input&Output&Names&Table&Key&Value&SetCall).
assert(Gs:YaT setter_entry bs tx msg fence first owns).
{ change(YaT(Yl setter_entry)bs tx msg fence first owns);rewrite Input;exact G. }
assert(Ms:mapped setter_entry).
{ change(mapped(Yl setter_entry));rewrite Input;exact M. }
assert(SlotS:Yj setter_entry msg 152=Word tab).
{ change(Yj(Yl setter_entry)msg 152=Word tab);rewrite Input;exact MsgSlot. }
set(row:=Build_record_table 152 20 24 4).
destruct(Yd51 setter_entry fin bs tx msg fence first owns warm_fields row tab key(n2w 1)rv
Bs Tx Fam Gs(or_introl eq_refl)SlotS Ms Table Key Value Fit Q SetCall)as(Group&Keep).
split;[exact Names|split].
- change(YaT(Yl t)bs tx msg fence first owns);rewrite Output;exact Group.
- intros b len a O C;change(memory(Yl t)a=memory(Yl s)a).
rewrite Output,<-Input;exact(Keep b len a O C).
Qed.
End Q68.
Module Qaby.
Import Base Classical.
Import words alignment.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import Parameters.
Import QG QT QN QJ QQ QbN Qbr Qaf QU Qai QbE Qmn Qkr QVy QY QaP QgO QjL Qc8 QL5 QgM QdR QV3 Qck.
Open Scope N_scope.
Local Opaque evaluate Yh.
Import finite_map.
Import panLang.
Import Qjw Qgg Qc6 Qdn Qjm Qad QZ Qae QWd Qaa Qda.
Import SourceSemantics.
Import QiT QAl Qvg QmJ QaK QcH QyE Qfw Qac Qaj Qav Qap QXk Qo9 QC0 Qrn QiV QdL Qe9.
Local Opaque guestAst.
Import Qab QdL QvC.
Import Qeg Qmi QNF QJ6 QyM Qbl QbY Qn3 QbX Qao QaF QXd Qb4 Qah Q5z Qjx QnZ FrameIterationWork QdG Qe2 Qdj Qac QbG QrE Qga.
Import QUh Q4Q QSW QaQ QbQ QaH Qae Qau QPP QrL QZ.
Import alignment.
Import QTo QTu QFj Qga QC0 Q2d Qfv.
Import lemmas.
Import asm.
Import panLang.
Import Qaad Qkr QbB Qam Qbj Qax Qao QcY QaY Qaw QMr Qof QiH.
Local Opaque guestAst Yh evaluate.
Import QgG QaN QPk Qac QZ8 Qt4 QCe Qbm Qa0 Qad Qae Qpm Qbb QdI.
Example delegation_alloc_shape:Yd8H=Yy8. Proof. reflexivity. Qed.
Lemma Yd8O {F}(s t:state 64 F)dst:mapped s ->Ya s(strlit "daddr")dst ->w2n dst+20<=dimword 64 ->evaluate(YbeO,s)=(None,t) ->locals t=locals s/\globals t=globals s/\YdH s t(w2n dst)20.
Proof.
intros M Key Room Run;destruct(Yc5 s t None _ _ Run)as(b&ls&rt&ret&z& (vs&Args&Look&_) &Body&Frame&Loc).
cbn[YbeN extra.OPT_MMAP eval]in Args;rewrite Key in Args;destruct(FLOOKUP(locals s)(strlit "da"))as[v|]in Args;[injection Args as<-|discriminate Args].
unfold lookup_code in Look;rewrite(proj1 M),(proj2 scan_code_lookup)in Look;destruct(_&&_)%bool in Look;[injection Look as<- <- <-|discriminate Look].
lazymatch type of Body with evaluate(_,?en)=_=>pose proof(YXF en z dst 20 ret eq_refl eq_refl ltac:(reflexivity)Room Body)as Cells;pose proof(YNT en z _(proj1 M)Body)as Globals end.
split;[exact Loc|split;[change(globals(Yl t)=globals s);rewrite Frame;exact Globals|]].
intros a Away;change(memory(Yl t)a=memory s a);rewrite Frame;exact(Cells a Away).
Qed.
End Qaby.
Module Qabz.
Import Base Classical.
Import words alignment.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import Parameters.
Import QG QT QN QJ QQ QbN Qbr Qaf QU Qai QbE Qmn Qkr QVy QY QaP QgO QjL Qc8 QL5 QgM QdR QV3 Qck.
Open Scope N_scope.
Local Opaque evaluate Yh.
Import finite_map.
Import panLang.
Import Qjw Qgg Qc6 Qdn Qjm Qad QZ Qae QWd Qaa Qda.
Import SourceSemantics.
Import QiT QAl Qvg QmJ QaK QcH QyE Qfw Qac Qaj Qav Qap QXk Qo9 QC0 Qrn QiV QdL Qe9.
Local Opaque guestAst.
Import Qab QdL QvC.
Import Qeg Qmi QNF QJ6 QyM Qbl QbY Qn3 QbX Qao QaF QXd Qb4 Qah Q5z Qjx QnZ FrameIterationWork QdG Qe2 Qdj Qac QbG QrE Qga.
Import QUh Q4Q QSW QaQ QbQ QaH Qae Qau QPP QrL QZ.
Import alignment.
Import QTo QTu QFj Qga QC0 Q2d Qfv.
Import lemmas.
Import asm.
Import panLang.
Import Qaad Qkr QbB Qam Qbj Qax Qao QcY QaY Qaw QMr Qof QiH.
Local Opaque guestAst Yh evaluate.
Import QgG QaN QPk Qac QZ8 Qt4 QCe Qbm Qa0 Qad Qae Qpm Qbb QdI Qabx QaH QcQ Qih Qbe Qak Qah.
Import QWJ QWG Qa9c QaMe Qkx Qnm QqJ Qabt.
Lemma Yd8P {F} p:evm_error_free YoO p=true ->@YDO F p.
Proof. exact(YAt YoO(@YhT F)p). Qed.
Import QGi.
Lemma Yd8Q {F}(s t:state 64 F)f name arg w body tag err:FLOOKUP(code s)f=Some([(name,One)],(body,One)) ->eval s arg=Some(ValWord w) ->evaluate(Y4F f arg,s)=(Some(Exception tag err),t) ->exists last,evaluate(body,unary_entry s name w)=(Some(Exception tag err),last) /\memory t=memory last.
Proof.
intros Fn A E;rewrite evaluate_eqn in E;cbn[Y4F evaluate_body extra.OPT_MMAP]in E;rewrite A in E;cbn[option.OPTION_BIND Basics.compose]in E.
unfold lookup_code in E;rewrite Fn in E;destruct(_&&_)%bool in E;[|discriminate].
destruct(clock s=?0)in E;[discriminate|];rewrite fix_clock_evaluate in E.
destruct(evaluate(body,_))as[[r|]last]eqn:B;[destruct r|];try discriminate E.
- destruct(negb _)in E;discriminate E.
- injection E as -> -> <-;exists last;split;reflexivity.
Qed.
End Qabz.
Module Qac0.
Import Base Classical.
Import words alignment.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import Parameters.
Import QG QT QN QJ QQ QbN Qbr Qaf QU Qai QbE Qmn Qkr QVy QY QaP QgO QjL Qc8 QL5 QgM QdR QV3 Qck.
Open Scope N_scope.
Local Opaque evaluate Yh.
Import finite_map.
Import panLang.
Import Qjw Qgg Qc6 Qdn Qjm Qad QZ Qae QWd Qaa Qda.
Import SourceSemantics.
Import QiT QAl Qvg QmJ QaK QcH QyE Qfw Qac Qaj Qav Qap QXk Qo9 QC0 Qrn QiV QdL Qe9.
Local Opaque guestAst.
Import Qab QdL QvC.
Import Qeg Qmi QNF QJ6 QyM Qbl QbY Qn3 QbX Qao QaF QXd Qb4 Qah Q5z Qjx QnZ FrameIterationWork QdG Qe2 Qdj Qac QbG QrE Qga.
Import QUh Q4Q QSW QaQ QbQ QaH Qae Qau QPP QrL QZ.
Import alignment.
Import QTo QTu QFj Qga QC0 Q2d Qfv.
Import lemmas.
Import asm.
Import panLang.
Import Qaad Qkr QbB Qam Qbj Qax Qao QcY QaY Qaw QMr Qof QiH.
Local Opaque guestAst Yh evaluate.
Import QgG QaN QPk Qac QZ8 Qt4 QCe Qbm Qa0 Qad Qae Qpm Qbb QdI.
Import QKN Qaby Qabz Qabt Qnm QqJ QaMe.
Lemma Yd8R {F} p q(s t:state 64 F)err:code s=Yh ->@YDO F p ->evaluate(Seq p q,s)=(Some(Exception(strlit "EvmErr")err),t) ->exists mid,evaluate(p,s)=(None,mid) /\evaluate(q,mid)=(Some(Exception(strlit "EvmErr")err),t).
Proof.
intros C Safe E;rewrite evaluate_eqn in E;cbn[evaluate_body]in E;rewrite fix_clock_evaluate in E.
destruct(evaluate(p,s))as[[r|]mid]eqn:Run;[injection E as -> <-;exfalso;exact(Safe _ _ _ C Run)|exists mid;auto].
Qed.
Lemma Yd8S {F} root(start s t:state 64 F)err:reached root start Yfl s ->code s=Yh ->evaluate(Yfl,s)=(Some(Exception(strlit "EvmErr")err),t) ->reached root start Yd8H s/\ evaluate(Yd8H,s)=(Some(Exception(strlit "EvmErr")err),t).
Proof.
intros Site C Run;rewrite delegation_tail_shape in Site,Run.
pose proof(YcMv _ _ s t err C(Yd8P YfD eq_refl)Run)as Branch.
rewrite evaluate_eqn in Branch;cbn[evaluate_body]in Branch;destruct(eval s Yd8I)as[[[w]| |]|]eqn:G;try discriminate Branch.
pose proof(branch_run Yd8I Yd8H panLang.Skip s w G)as B.
destruct(negb _)eqn:Which in Branch,B;[split;[eapply reached_child;[eapply reached_child;[exact Site|apply seq_left_run]|exact B]|exact Branch]|rewrite evaluate_eqn in Branch;discriminate].
Qed.
End Qac0.
Module Qac1.
Import Base Classical.
Import words alignment.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import Parameters.
Import QG QT QN QJ QQ QbN Qbr Qaf QU Qai QbE Qmn Qkr QVy QY QaP QgO QjL Qc8 QL5 QgM QdR QV3 Qck.
Open Scope N_scope.
Local Opaque evaluate Yh.
Import finite_map.
Import panLang.
Import Qjw Qgg Qc6 Qdn Qjm Qad QZ Qae QWd Qaa Qda.
Import SourceSemantics.
Import QiT QAl Qvg QmJ QaK QcH QyE Qfw Qac Qaj Qav Qap QXk Qo9 QC0 Qrn QiV QdL Qe9.
Local Opaque guestAst.
Import Qab QdL QvC.
Import Qeg Qmi QNF QJ6 QyM Qbl QbY Qn3 QbX Qao QaF QXd Qb4 Qah Q5z Qjx QnZ FrameIterationWork QdG Qe2 Qdj Qac QbG QrE Qga.
Import QUh Q4Q QSW QaQ QbQ QaH Qae Qau QPP QrL QZ.
Import alignment.
Import QTo QTu QFj Qga QC0 Q2d Qfv.
Import lemmas.
Import asm.
Import panLang.
Import Qaad Qkr QbB Qam Qbj Qax Qao QcY QaY Qaw QMr Qof QiH.
Local Opaque guestAst Yh evaluate.
Import QgG QaN QPk Qac QZ8 Qt4 QCe Qbm Qa0 Qad Qae Qpm Qbb QdI Qaby Qac0 Qabt Qnm QwG Qabz QbF Qc0.
Definition delegation_outcome(err:option(v 64)):=match err with Some e=>Some(Exception(strlit "EvmErr")e)|None=>None end.
Lemma finished_delegation_bind {F} root(start s t:state 64 F)k sh f args q err:code s=Yh ->@Y9w F f ->reached root start(DecCall k sh f args q)s ->evaluate(DecCall k sh f args q,s)=(delegation_outcome err,t) ->exists vs b ls rt val z last,extra.OPT_MMAP(eval s)args=Some vs/\lookup_code(code s)f vs=Some(b,(ls,rt)) /\
evaluate(b,set_locals ls(dec_clock s))=(Some(panSem.Return val),z) /\reached root start q(set_var k val(set_locals(locals s)z)) /\
evaluate(q,set_var k val(set_locals(locals s)z))=(delegation_outcome err,last) /\Yl t=Yl last.
Proof.
intros C Safe R E;destruct err as[e|].
- destruct(Yd81 _ _ _ _ _ _ _ _ _ _ C Safe R E)as(vs&b&ls&rt&v0&z&last&Args&Look&_&Run&Site&End&Exit).
exists vs,b,ls,rt,v0,z,last;auto 7.
- destruct(YBG _ _ _ _ _ _ _ _ _ R E)as(vs&b&ls&rt&v0&z&last&Args&Look&_&Run&_&Site&End& ->).
exists vs,b,ls,rt,v0,z,last;repeat first[split;[assumption|]|assumption|reflexivity].
Qed.
Definition Yd8T {F}(gate copied:state 64 F)hp stop:=Yo gate hp/\globals copied=globals gate|+(strlit "heap_ptr",ValWord stop) /\YdH gate copied(w2n hp)20.
Theorem Yd8U {F} (gate after:state 64 F)err bs tx msg fence first owns:mapped gate ->YaT gate bs tx msg fence first owns ->evaluate(Yd8H,gate)=(delegation_outcome err,after) ->exists hp stop copied last,reached Yd8H gate Ykt copied/\evaluate(Ykt,copied)=(delegation_outcome err,last) /\
Yl after=Yl last/\Ya copied(strlit "daddr")hp/\(aligned 3 hp/\w2n hp+24<=w2n stop/\Yd8T gate copied hp stop) /\
YaT copied bs tx msg fence first(Yah owns hp stop).
Proof.
intros Mg G Run;pose proof(reached_root Yd8H gate)as Visit;rewrite delegation_alloc_shape in Visit,Run;unfold Yy8 in Visit,Run.
pose proof G as(hp&old&fresh&warm&Ptr&Al&Bound&_).
destruct(finished_delegation_bind _ _ _ _ _ _ _ _ _ err(proj1 Mg)(YhT(strlit "alloc")eq_refl)Visit Run)as(vs&b&ls&rt&val&z&last&Args&Look&Alloc&Site&Body&Exit).
injection Args as<-;unfold lookup_code in Look;rewrite(proj1 Mg),Yew in Look;destruct(_&&_)%bool in Look;[injection Look as<- <- <-|discriminate Look].
lazymatch type of Alloc with evaluate(_,?en)=_=>destruct(YdU en z(n2w 24)val(proj1 Mg)eq_refl Alloc)as(p&H&Room&Limit& -> &Mem&Gl)end.
change(Yo gate p)in H;unfold Yo in H;rewrite Ptr in H;injection H as<-.
specialize(Room Bound);change(w2n hp+24<=w2n(Yab hp(n2w 24)))in Room.
lazymatch type of Body with evaluate(_,?st)=_=>set(before:=st)in*end.
assert(Mb:mapped before)by(exact(YQ _ _ _ _ Alloc Mg)).
assert(CopyTail:exists copied,evaluate(YbeO,before)=(None,copied) /\evaluate(Ykt,copied)=(delegation_outcome err,last)).
{ destruct err as[e|];[exact(Yd8R _ _ _ _ e(proj1 Mb)(Yd8P YbeO eq_refl)Body)|exact(Ya3 _ _ _ _ Body)]. }
destruct CopyTail as(copied&Copy&Tail).
assert(Key:Ya before(strlit "daddr")hp)by(unfold before,Ya;cbn[set_var locals set_locals];rewrite FLOOKUP_UPDATE;reflexivity).
destruct(Yd8O before copied hp Mb Key ltac:(pose proof(w2n_lt(Yab hp(n2w 24)));lia)Copy)as(Names&Globals&Kept).
set(stop:=Yab hp(n2w 24))in*.
assert(BG:globals copied=globals gate|+(strlit "heap_ptr",ValWord stop))by(exact(eq_trans Globals Gl)).
pose proof(evaluate_invariants _ _ _ _ Alloc)as(D1&_&B1&_);pose proof(evaluate_invariants _ _ _ _ Copy)as(D2&_&B2&_).
assert(Obs:Yd8T gate copied hp stop).
{ split;[exact Ptr|split;[exact BG|intros a Away;rewrite(Kept a Away);exact(f_equal(fun m=>m a)Mem)]]. }
exists hp,stop,copied,last;split;[eapply reached_child;[exact Site|apply seq_right_run;exact Copy]|split;[exact Tail|split;[exact Exit|split;[unfold Ya;rewrite Names;exact Key|split;[exact(conj Al(conj Room Obs))|]]]]].
apply(Yd01 gate copied bs tx msg fence first hp stop owns G Ptr).
- unfold Yo;rewrite BG,FLOOKUP_UPDATE;reflexivity.
- unfold stop,Yab;apply aligned_align.
- exact(conj Room Limit).
- rewrite BG,FLOOKUP_UPDATE;reflexivity.
- rewrite BG,FLOOKUP_UPDATE;reflexivity.
- exact(eq_trans D2 D1).
- exact(eq_trans B2 B1).
- intros a Fit;rewrite(Kept a)by(left;exact Fit);exact(f_equal(fun m=>m a)Mem).
Qed.
End Qac1.
Module Qky.
Import Base Classical.
Import words alignment.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import Parameters.
Import QG QT QN QJ QQ QbN Qbr Qaf QU Qai QbE Qmn Qkr QVy QY QaP QgO QjL Qc8 QL5 QgM QdR QV3 Qck.
Open Scope N_scope.
Local Opaque evaluate Yh.
Import finite_map.
Import panLang.
Import Qjw Qgg Qc6 Qdn Qjm Qad QZ Qae QWd Qaa Qda.
Import SourceSemantics.
Import QiT QAl Qvg QmJ QaK QcH QyE Qfw Qac Qaj Qav Qap QXk Qo9 QC0 Qrn QiV QdL Qe9.
Local Opaque guestAst.
Import Qab QdL QvC.
Import Qeg Qmi QNF QJ6 QyM Qbl QbY Qn3 QbX Qao QaF QXd Qb4 Qah Q5z Qjx QnZ FrameIterationWork QdG Qe2 Qdj Qac QbG QrE Qga.
Import QUh Q4Q QSW QaQ QbQ QaH Qae Qau QPP QrL QZ.
Import alignment.
Import QTo QTu QFj Qga QC0 Q2d Qfv.
Import lemmas.
Import asm.
Import panLang.
Import Qaad Qkr QbB Qam Qbj Qax Qao QcY QaY Qaw QMr Qof QiH.
Local Opaque guestAst Yh evaluate.
Import QgG QaN QPk Qac QZ8 Qt4 QCe Qbm Qa0 Qad Qae Qpm Qbb QdI Qabx QaH QcQ Qih Qbe Qak Qah.
Import QeW QWJ QaQ QcC QqE Qly QaB QhO QcY.
Definition warm_mark_args:list(exp 64):=[Ygp 168;Var Local(strlit "addr");Const(n2w 1)].
Definition warm_mark:=Call(Some(None,None))(strlit "htab_set")warm_mark_args.
Import Qc0 QgH QaA Qdy Qa3 QaW Qb3 Qaq QAI Q68 Qap Qac1.
Definition Ydf {F}(s:state 64 F)child msg:=exists tab,FLOOKUP(globals s)(strlit "ev")=Some(ValWord child) /\
Yj s child 168=Word tab/\Yj s msg 152=Word tab.
Lemma YKL {F}(s t:state 64 F)child bs tx msg fence first owns hp stop:YH child ->YaT s bs tx msg fence first owns ->Ydf s child msg ->Yd8T s t hp stop ->Ydf t child msg.
Proof.
intros Fr(h&old&fresh&warm&H&_&Hi&_&_&_&MsgLo&Top&_) (tab&Ev&Slot&Field) (Ptr&Gl&Copy).
unfold Yo in H;rewrite Ptr in H;injection H as<-.
exists tab;split;[rewrite Gl,FLOOKUP_UPDATE;exact Ev|split];unfold Yj;rewrite Copy;try assumption.
- right;rewrite Yq by(pose proof(proj1(proj2 Fr))as Cap;change(w2n child+280<=2965299200)in Cap;change(dimword 64)with 18446744073709551616;lia);pose proof(proj1 Fr);change(w2n hp<=scratchStart)in Hi;lia.
- left;rewrite Yq by(pose proof(w2n_lt hp);lia);lia.
Qed.
End Qky.
Module Qac2.
Import QB1 QaA Qbo Qbc QaK QcH Qaz QaV Qgs Qai QfD QZ Qha Qg3.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ Qaf QaN Qeu Qag QcG Qe6 Qfk Qc1 Qdq QbN Qbr QdJ QU QaS Qdx Qc4 ProtectedGlobal Qbv Qck Qax.
Open Scope N_scope.
Import Parameters.
Import Qa7 Qbi Qf3 QbC QbE QfC Qay Qam QaZ Qah Qak QQ Qaa Qbz QaT Qda Qfy Qf2 Qdg QeG Qbw QaX QG Qa4 Qae Qad Qao QbL.
Import SourceSemantics.
Import Qab Qaj QcU QeB Qbd QbQ Qd4 QaQ QaH Qdn QZ Qbj QG Qc6 QdQ QeK QcC.
Local Opaque guestAst Yh.
Import Qem.
Import lemmas.
Import Qav QY QU Qaw Qak QZ Qdl Qc9 QcE QfB QaT Qbi QeL QbC Qft Qf8 QdS Qgb Qbj Qab Qam QcV Qah Qhb Qgm Qg6 Qge Qhj QfY Qhl Qg0 Qhn Qhg Qg4 Qho Qhf QgD QgL QeV QfW QgW Qan Qhu Qhw QaM Qhk Qhq Qcn QhE QhA QhB Qgi QaB QhG Qhx QcO Qg9 QdK Qay QhJ Qht Qg7 QgX QgY Qbp Qcf Qd9 Qbz Qfj Qau Qag QhM QbW QeC Qhp Qgz QbT QhY Qb2 QhR Qd7 Qhh QhV Qhc QhX QhZ QhP QeR Qfx Qcq QhL Qdw Qdp Qex Qac Qaz QfA Qff Qa9 Qas Qb7 QeS Qev Qf0 QaD QbA QaW Qdc Qdy Qa3 QfV Qh3 Qb3 Qaq.
Import alignment.
Import Qcm Qbs Qf6 Qeb Qbq Qb1 Qgr QcK QiS QgG QbB QLW Qof QiH QpV Qp3 QGu Qbm Qvb QxH Qcy QdQ Q6r Q59 QgN Qym Q6L Qwr QQC QK5 QOD QPv QA4 Qb7 Qdm Qdg Qmi QJ6 Qabp Q70 QxS QbN Qo9 QyE Qbr Qe6 Qa6 Qbo.
Theorem Yd8V input ctxt s0 k sys fin lower bs pl rows n bo arr ret:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start(Yi guestFn_process_unchecked_system_transaction)sys ->YD QG.entry_call start lower ->YC QG.entry_call start lower ->lower<=clock fin ->evaluate(Yi guestFn_process_unchecked_system_transaction,sys)=(Some(panSem.Return ret),fin) ->sourceBase<=w2n bs ->FLOOKUP(globals sys)(strlit "bs")=Some(ValWord bs) ->YFH sys bs pl rows n bo arr ->w2n YG<=w2n bs ->w2n bs+80<=w2n(YE bs) ->exists en mid frame msg te before returned out tx log builder,reached(Yi guestFn_process_unchecked_system_transaction)sys Ycj en/\
evaluate(Ycj,en)=(Some(panSem.Return(ValWord frame)),mid) /\Ya en(strlit "msg")msg/\Yg1 en msg te/\
(Yak bs tx/\w2n YG<=w2n bs) /\Ya1 en bs pl rows n bo arr tx log builder/\(exists fence first,YcW en bs pl rows n bo arr tx log builder msg fence first) /\YfZ en msg bs/\
reached(Yi guestFn_process_unchecked_system_transaction)sys Yfb before/\
Ya before(strlit "out")out/\Yl before=Yl returned/\
exists wrapper entry hp stop,reached(Yi guestFn_process_unchecked_system_transaction)sys Yhl wrapper/\
Yl entry=Yl wrapper/\reached(Yi guestFn_process_unchecked_system_transaction)sys Ybf entry/\
reached Ybf entry Ycj en/\evaluate(Ybf,entry)=(Some(panSem.Return(ValWord out)),returned) /\
Ya1 entry bs pl rows n bo arr tx log builder/\table_heap_frame entry en hp stop.
Proof.
intros D start At U P Cut Run Base Bs Init Floor Lo.
destruct(Yd7u input ctxt s0 k sys fin lower bs pl rows n bo arr ret D At U P Cut Run Base Bs Init Floor Lo)as(wrapper&last&msg&tx&log&builder&Site&Wrap&Exit&Time&Msg&Order&G&fence&first&Warm).
pose proof(YaE _ _ _ _ Site)as Upper;pose proof(evaluate_clock _ _ _ _ Wrap)as End.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YR guestAst _ s0 D)]).
pose proof(Yn _ _ _ _ _ _ At Site)as Root;pose proof(path_mapped _ _ _ _ M Root)as Mw.
destruct(YIt start wrapper msg lower M(Yae _ _ _ D)Root U P ltac:(lia)Msg)as(ptr&Low&Region&Cell).
destruct(Y8T input ctxt s0 k wrapper msg lower D Root U P ltac:(lia)Msg)as(te&_&Gap&Sized&Link&Zero).
assert(Empty:Yg1 wrapper msg te)by(exact(conj Sized(conj Gap(conj Link Zero)))).
pose proof G as(h0&o0&f0&_&_&_&_&_&B0&_).
pose proof(Yd7z input ctxt s0 k wrapper msg lower bs D Root U P ltac:(lia)Msg B0)as Inputs.
pose proof Site as WrapperSite.
rewrite<-(proj1 actual_system_out_bind),(proj2 actual_system_out_bind)in Site,Wrap.
destruct(YKa _ _ _ _ _ _ _ _ _ _ Site Wrap)as(vs&pc&ls&rt&val&returned&post&Args&Look&In&R&Post&Tail&EqF).
cbn[extra.OPT_MMAP eval]in Args;rewrite Msg in Args;injection Args as<-.
pose proof Look as L;unfold lookup_code in Look;rewrite(proj1 Mw),output_wrapper_decl in Look;destruct(_&&_)%bool in Look;[injection Look as<- <- <-|discriminate Look].
destruct(Yfh val(Yo8 _ _ _ _ _ _ _ _ _ _ _ _ _ Wrap ltac:(cbn[extra.OPT_MMAP eval];rewrite Msg;reflexivity)L R))as(out& ->).
lazymatch type of R with evaluate(_,?e)=_=>set(entry:=e)in*end.
assert(G0:Ya1 entry bs pl rows n bo arr tx log builder)by exact G.
destruct(Yd7x entry returned msg ptr te bs pl rows n bo arr tx log builder out Mw eq_refl Region Cell Low Empty G0 R)as(en&mid&frame&E&Body&Name&InitMsg&Good&h&stop&Prefix).
assert(WarmE:YcW en bs pl rows n bo arr tx log builder msg fence first)by(exact(YCg entry en bs pl rows n bo arr tx log builder msg fence first h stop Warm Prefix)).
assert(ArgsEn:YfZ en msg bs)by(exact(Y0H entry en msg bs h stop Inputs Prefix(YOU entry en bs pl rows n bo arr tx log builder msg fence first h stop Warm Prefix))).
rewrite system_tail_shape in Post,Tail.
destruct(YaD panLang.Skip _ _ _ _ eq_refl Tail)as(before&Skip&Rest).
pose proof(reached_child _ _ _ _ _ _ Post(seq_right_run _ _ _ _ Skip))as I.
rewrite evaluate_eqn in Skip;injection Skip as<-.
exists en,mid,frame,msg,te,(set_var(strlit "out")(ValWord out)(set_locals(locals wrapper)returned)),returned,out,tx,log,builder.
split;[exact(Yn _ _ _ _ _ _ In E)|split;[exact Body|split;[exact Name|split;[exact InitMsg|split;[exact Order|]]]]].
split;[exact Good|split;[exists fence,first;exact WarmE|split;[exact ArgsEn|split;[exact I|split;[apply YaS|split;[reflexivity|]]]]]].
exists wrapper,entry,h,stop;split;[exact WrapperSite|split;[reflexivity|]].
exact(conj In(conj E(conj R(conj G0 Prefix)))).
Qed.
End Qac2.
Module Qac3.
Import Base Classical.
Import words alignment.
Import extra.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Parameters SourceSemantics.
Import Ast.
Import QG QT QN QJ Qaf Qab QQ Qaj Qav QbG Qfe Qw3 Q2q QvS Qai QbE Qau QjL QAl QdL Qe9 QV1 QiW QbD QY QbC QcH QCb QU QZ QaK QbB QlW QdG.
Open Scope N_scope.
Local Opaque evaluate Yh guestAst.
Import Qap Qgp Qe2 Qby Qky Qaan QiZ Qcx Qmi.
Theorem Yd8W input ctxt s0 k x ls rt t child lower:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
YD QG.entry_call start(lower+1) ->YC QG.entry_call start(lower+1) ->reached QG.entry_call start root_open x ->QJ.entry_call x(strlit "frame_open")[Var Local(strlit "msg");Const(n2w 0)]Yfv ls rt ->evaluate(Yfv,set_locals ls(dec_clock x))=(Some(panSem.Return(ValWord child)),t) ->lower<=clock t ->forall msg tab,w2n msg+176<=scratchStart ->Ya x(strlit "msg")msg ->Yj x msg 152=Word tab ->
(forall i,i=152 \/i=160 ->w2n(Yaa(memory x)msg i)+32<=scratchStart) ->Ydf t child msg.
Proof.
intros D start U P Site Enter Run Time msg tab Sized Mx Slot Tabs.
assert(C:code start=Yh)by exact(evaluate_decls_functions _ guestAst s0 D).
assert(M:mapped start)by(split;[exact C|exact(YR guestAst _ s0 D)]).
assert(B:base_addr start=n2w sourceBase)by exact(Yae _ _ _ D).
set(en:=set_locals ls(dec_clock x))in*.
assert(Visit:reached QG.entry_call start Yfv en).
{ eapply reached_child;[exact Site|unfold root_open;apply bound_run with(rt:=rt);exact Enter]. }
assert(Me:=path_mapped _ _ _ _ M Visit).
pose proof(YWU en t _ Run)as Strict.
pose proof(Y3I start en(lower+1)M B U P Visit ltac:(lia))as Arena.
assert(Binds:Ya en(strlit "kind")(n2w 0) /\exists msg,Ya x(strlit "msg")msg/\Ya en(strlit "msg")msg).
{ destruct Enter as(vs&Args&Lookup&Tick).
cbn[extra.OPT_MMAP eval]in Args;destruct(FLOOKUP(locals x)(strlit "msg"))as[v|]eqn:V in Args;[injection Args as<-|discriminate Args].
unfold lookup_code in Lookup;rewrite(YP _ _ C _ _ Site),Ybpv in Lookup.
destruct(_&&_)%bool eqn:Sh in Lookup;[injection Lookup as L _|discriminate Lookup].
apply andb_true_iff in Sh as(_&S);apply bool_decide_spec in S;inversion S as[|a a' b b' Shape Rest];subst.
destruct(Yfh v(eq_sym Shape))as[other ->].
unfold en,Ya;cbn[set_locals locals];split;[vm_compute;reflexivity|exists other;split;[exact V|vm_compute;reflexivity]]. }
destruct Binds as(Kind&m&Arg&Msg);unfold Ya in Arg,Mx;rewrite Mx in Arg;injection Arg as<-.
destruct(Arena)as(hp&fp&sp& (Hp&Fp&Sp) &Lo&Hi&Floor&Order&Top&Ah&Af&As_).
pose proof(Yez input ctxt s0 k QG.entry_call Yfv en(strlit "evm_empty")D Visit ltac:(cbn;auto))as Empty.
pose proof(Yez input ctxt s0 k QG.entry_call Yfv en(strlit "cur_cont")D Visit ltac:(cbn;auto))as Cur.
destruct(Yez input ctxt s0 k QG.entry_call Yfv en(strlit "ev")D Visit ltac:(cbn;auto))as(parent&Ev).
assert(Gap:w2n msg+176<=w2n fp)by lia.
assert(Room:w2n msg+176<=dimword 64)by(pose proof(w2n_lt fp);lia).
set(len:=Yaa(memory en)msg 120);pose proof(Ybp en msg 120)as L.
pose proof(YGE en t parent msg fp sp len _ Me Ev Msg Fp Sp Order(or_introl Gap)Room L Run)as Fit.
destruct(Yd5F input ctxt s0 k en t msg(n2w 0) (ValWord child)hp fp sp D Visit Kind Msg(conj Hp(conj Fp Sp)) (conj Lo(conj Hi(conj Floor(conj Order(conj Top(conj Ah(conj Af As_)))))))Sized Room Fit Tabs Run)as(ch& [= <-] &Global& (Addr&_) &_).
destruct(YVm en t parent(n2w 0)msg hp fp sp _ Me Empty(conj Hp(conj Fp Sp))
(conj Lo(conj Hi(conj Floor(conj Order(conj Top(conj Ah(conj Af As_))))))) (or_introl Gap)Room Fit Ev Cur Kind Msg Run)as(_&Keep&_).
exists tab;split;[exact Global|split].
- pose proof(Ybp t child 168)as Word;rewrite Addr in Word;unfold Yaa in Word;change(Yj en msg 152=panSem.Word tab)in Slot;unfold Yj in Slot;rewrite Slot in Word;exact Word.
- unfold Yj;rewrite Keep;[exact Slot|rewrite Yq by lia;lia].
Qed.
End Qac3.
Module Qac4.
Import QaV Qgs Qai QfD QZ Qha Qg3.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ Qaf QaN Qeu Qag QcG Qe6 Qfk Qc1 Qdq QbN Qbr QdJ QU QaS Qdx Qc4 ProtectedGlobal Qbv Qck Qax.
Open Scope N_scope.
Import Parameters.
Import Qa7 Qbi Qf3 QbC QbE QfC Qay Qam QaZ Qah Qak QQ Qaa Qbz QaT Qda Qfy Qf2 Qdg QeG Qbw QaX QG Qa4 Qae Qad Qao QbL.
Import SourceSemantics.
Import Qab Qaj QcU QeB Qbd QbQ Qd4 QaQ QaH Qdn QZ Qbj QG Qc6 QdQ QeK QcC.
Local Opaque guestAst Yh.
Import Qem.
Import lemmas.
Import Qav QY QU Qaw Qak QZ Qdl Qc9 QcE QfB QaT Qbi QeL QbC Qft Qf8 QdS Qgb Qbj Qab Qam QcV Qah Qhb Qgm Qg6 Qge Qhj QfY Qhl Qg0 Qhn Qhg Qg4 Qho Qhf QgD QgL QeV QfW QgW Qan Qhu Qhw QaM Qhk Qhq Qcn QhE QhA QhB Qgi QaB QhG Qhx QcO Qg9 QdK Qay QhJ Qht Qg7 QgX QgY Qbp Qcf Qd9 Qbz Qfj Qau Qag QhM QbW QeC Qhp Qgz QbT QhY Qb2 QhR Qd7 Qhh QhV Qhc QhX QhZ QhP QeR Qfx Qcq QhL Qdw Qdp Qex Qac Qaz QfA Qff Qa9 Qas Qb7 QeS Qev Qf0 QaD QbA QaW Qdc Qdy Qa3 QfV Qh3 Qb3 Qaq.
Import alignment.
Import Qcm Qbs Qf6 Qeb Qbq Qb1 Qgr QcK QwT QbF QaN4 QqE Q3G Qgh QcQ Qas Qa3 Qc0 QgH QaA.
Lemma Yd8X {F}(s:state 64 F)bs tx msg fence first owns:YaT s bs tx msg fence first owns ->forall i,i=152 \/i=160 ->exists tab,Yj s msg i=Word tab/\w2n tab+88<=scratchStart.
Proof.
intros(hp&old&fresh&warm&H&Al&Hi&_&_&_&_&_&_&_&_&_&Warm&Group&_)i I.
assert(Row:exists row,List.In row message_access_rows/\record_offset row=i)by(destruct I as[->| ->];[exists(Build_record_table 152 20 24 4);split;[now left|reflexivity]|exists(Build_record_table 160 52 56 4);split;[right;now left|reflexivity]]).
destruct Row as(row&R& <-);destruct(Ybn _ _ _ _ _ Warm R)as(pre&item&post&Eq& ((Dom&Field) &_)).
assert(Member:List.In item((old++fresh)++warm))by(apply in_or_app;right;rewrite Eq;apply in_elt).
pose proof(Yde s hp item(Yx item)88(proj1(proj1 Group item Member))ltac:(left;auto))as(_&Fit).
exists(Yx item);split;[exact Field|change(w2n hp<=scratchStart)in Hi;lia].
Qed.
End Qac4.
Module Q6W.
Import Qbo Qae QNF.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import asm.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QU Qak QaG QaL QaC QbJ QaY QfN QcX Qgy Qa5 QY.
Open Scope N_scope.
Local Opaque evaluate Yh.
Import Qaw Qay Qa4 Qc5 QmJ QjL Qhm QZB Qtl QaO QZP Qam Qah QcD Qbr QyE Qe8 Qaa QaN QQ QaK QJ Qfv.
Local Opaque Ybf YdG YkN evaluate Yh guestAst.
Import QzF QbD QcJ QbB Qap QcH QCb Qdq QiT Qaf Qe2 QdL Qaa Qaj Qai QbE QaK Qfe QjL Qe9 Qac.
Import Parameters SourceSemantics.
Local Opaque Yh guestAst evaluate.
Import Qmi Qrn QuT QlW QaX Qdg QY Qb1 QgN QK5 Qa2 Qab.
Definition opening_group_key(k:mlstring):=tail_key_check k 4[seq_second;seq_second;declaration_tail;declaration_tail]Ycj&&call_global_check k(preserves_key k 10)Yfv.
Example opening_group_keys:forallb opening_group_key(map strlit["bs";"ts";"heap_ptr"])=true.
Proof. vm_compute;reflexivity. Qed.
Import Qby Qac3 Qky Qac4 QaA Qcx.
Lemma Yd8Y input ctxt s0 k lower s t frame msg te bs pl rows n bo arr tx log builder:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
YD QG.entry_call start(lower+1) ->YC QG.entry_call start(lower+1) ->reached QG.entry_call start Ycj s ->Ya s(strlit "msg")msg ->Yg1 s msg te ->Ya1 s bs pl rows n bo arr tx log builder ->evaluate(Ycj,s)=(Some(panSem.Return(ValWord frame)),t) ->lower<=clock t ->exists after last,reached Ycj s Yay after/\evaluate(Yay,after)=(Some(panSem.Return(ValWord frame)),last) /\
(Ya after(strlit "child")frame/\Ya after(strlit "msg")msg) /\opened_child_layout after frame/\Yl6 after frame/\
Yj after frame 112=panSem.Word msg/\Yg1 after msg te/\Ya1 after bs pl rows n bo arr tx log builder/\exists hp,table_heap_frame s after hp hp/\forall fence first,YcW s bs pl rows n bo arr tx log builder msg fence first ->Ydf after frame msg.
Proof.
intros D start Prior Saved Site Msg Fields G Run Time;rename frame into child.
assert(C:code start=Yh)by exact(evaluate_decls_functions _ guestAst s0 D).
destruct(YgK _ _ _ _ process_open_site _ _ _ _ _(reached_root Ycj s)Run)as(b&z&Path&At&_&E).
destruct(YrC _ _ _ _ _ Path _ _ E)as(post&Same&Data);rewrite Run in Same;injection Same as<-.
destruct(Yyx _ _ _ _ _ _ _ _ _ _ At E)as(vs&pc&ls&sh&v&mid&last&A&L&Reach&Body&TailSite&Exec).
pose proof(Yn _ _ _ _ _ _ Site At)as Root;pose proof(YP _ _ C _ _ Root)as Cb;pose proof(Yaj _ _ _ _ _ _ _ _ _ Cb Ybpv L)as ->.
destruct(Yfh v(Yo8 _ _ _ _ _ _ _ _ _ _ _ _ _ E A L Body))as(rv& ->).
lazymatch type of Exec with evaluate(_,?st)=_=>set(after:=st)in*end.
assert(Ptr:Ya after(strlit "child")rv)by(unfold after,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity).
pose proof(YbQG 12(strlit "child")_(proj2 child_return_checks)after last _ rv Ptr Exec)as Value;injection Value as<-.
assert(Tick:clock b<>0)by(pose proof(Y0n _ _ _ _ _ _ _ _ E);lia).
assert(Enter:QJ.entry_call b(strlit "frame_open")[Var Local(strlit "msg");Const(n2w 0)]Yfv ls sh)by(exists vs;auto).
pose proof(f_equal fst Data:memory t=memory z)as Exit;rewrite(YbRk _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ E A L Body Exec)in Exit.
pose proof(evaluate_clock _ _ _ _ Exec)as Tm.
pose proof(YBh _ _ _ _ TailSite)as Clock;rewrite Run,Exec in Clock;cbn[snd]in Clock;assert(Tl:lower<=clock last)by lia.
destruct(Y1R input ctxt s0 k b ls sh mid child lower D Prior Saved Root Enter Body ltac:(unfold after in Tm;exact(N.le_trans _ _ _ Tl Tm)))as(Packet&Layout).
destruct(Yd3b s b msg Path Msg)as(Bm&Mem).
assert(Fb:Yg1 b msg te)by(unfold Yg1,Yj in*;now rewrite Mem).
destruct(Yd3Z input ctxt s0 k b ls sh mid child lower D Prior Saved Root Enter Body ltac:(unfold after in Tm;exact(N.le_trans _ _ _ Tl Tm))msg te Bm Fb)as(Link&Env&Heap).
assert(M:mapped start)by(split;[exact C|exact(YR guestAst _ s0 D)]).
pose proof(Y41 _ _ _ _ _ Path)as Steps;change(follows_route[seq_second;seq_second;declaration_tail;declaration_tail]Ycj s root_open b)in Steps.
assert(Keys:forall key,List.In key(map strlit["bs";"ts";"heap_ptr"]) ->FLOOKUP(globals after)key=FLOOKUP(globals s)key).
{ intros key I;pose proof opening_group_keys as Checks;rewrite forallb_forall in Checks;specialize(Checks key I);unfold opening_group_key in Checks;apply Bool.andb_true_iff in Checks as[Prefix Open].
change(FLOOKUP(globals mid)key=FLOOKUP(globals s)key);rewrite(YbI key _(Ybx key 10)Yfv Open(set_locals ls(dec_clock b))mid _ Cb Body).
exact(YHU _ _ _ _ _ _ _(YP _ _ C _ _ Site)Prefix Steps). }
assert(Name:Ya after(strlit "msg")msg)by(unfold after,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact Bm).
exists after,last;split;[exact TailSite|split;[exact Exec|split;[exact(conj Ptr Name)|split;[exact Layout|split;[exact Packet|split;[exact Link|split;[exact Env|]]]]]]].
pose proof G as(hp&old&fresh&H&Al&Hi&_).
pose proof(path_mapped _ _ _ _ M Site)as Ms;pose proof(path_mapped _ _ _ _ Ms TailSite)as Ma.
assert(Fr:table_heap_frame s after hp hp).
{ constructor;try assumption;try lia.
- unfold Yo;rewrite Keys;[exact H|cbn;tauto].
- apply Keys;cbn;tauto.
- apply Keys;cbn;tauto.
- now rewrite(proj2 Ma),(proj2 Ms).
- clear -TailSite;induction TailSite;[reflexivity|];rewrite<-IHTailSite;destruct H;try reflexivity;try match goal with E:evaluate(_,_) = (_,_) |- _=>exact(proj1(proj2(proj2(evaluate_invariants _ _ _ _ E))))end.
- intros a Roof;change(memory mid a=memory s a);rewrite Heap;[apply(f_equal(fun mem=>mem a)Mem)|change(w2n hp<=scratchStart)in Hi;lia]. }
split;[exact(Y5w s after bs pl rows n bo arr tx log builder hp hp G Fr)|exists hp;split;[exact Fr|]].
intros fence first Warm;set(owns:=YS bs pl rows n bo arr tx log builder fence first).
pose proof(Yd8X s bs tx msg fence first owns Warm)as Handles.
destruct(Handles 152(or_introl eq_refl))as(tab&Addr&FitTab).
assert(Tabs:forall i,i=152 \/i=160 ->w2n(Yaa(memory b)msg i)+32<=scratchStart).
{ intros i I;destruct(Handles i I)as(q&Slot&Fit);unfold Yaa;rewrite Mem;unfold Yj in Slot;rewrite Slot;change(w2n q+32<=scratchStart);lia. }
assert(Slot:Yj b msg 152=Word tab)by(unfold Yj;rewrite Mem;exact Addr).
exact(Yd8W input ctxt s0 k b ls sh mid child lower D Prior Saved Root Enter Body ltac:(unfold after in Tm;exact(N.le_trans _ _ _ Tl Tm))msg tab(proj1 Fb)Bm Slot Tabs).
Qed.
End Q6W.
Module QvW.
Import Qbc.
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
Import Qvz QBW QbU Qfe QwF.
Open Scope N_scope.
Import Qd5 Qsk Qx3 Qak QY QN QT QU QbZ Qbk Qat QaC.
Import QG3 Qvz FrameIterationWork Qeh Qfe.
Import QcZ Qto QcY Qa5 Qa8 QCo QCp Qba QFH QGK Qju Qyi QJ QiD.
Import Qa2 ProtectedGlobal Qde QGD QGh Qf9.
Import Qf5 Qd2 Qi1 Qjo QbV Qbl QQ QGW QnO QbD QZ QIN QzM QxC QdG Qe5 QaJ Qah Qac QbG Qui QqB.
Local Opaque evaluate.
Import QcP Qq5 QaK Qb4 Qay QdM Qbf Qaf QG.
Import SourceSemantics.
Import Qaj Qam Qag Qcc Qbt QbX Qbu Qao QaU Qct Qw2 Qq5 QbG QcP QD5 QnJ QjM QbC QgP QJm QcZ Qab QNd QWG Qdd QaA5 QgI Q89 QdN QA0 Qbe QcD QaA3 Qbn Qap QaG QaL Qn3 Qdj QbY QhO QQB QaA8 QjO Qax Qbj QaO Qbw QZ Qmy QaA9.
Import asm.
Import panLang.
Import Qga Q1p QVq.
Import Parameters.
Import QoM QBc QrE Qt4 Qaa QJs QJx QQv Qbv QwY Qzv QbG QjC Qaj Qav.
Import SourceSemantics Parameters.
Import QaEr Quf QKd QqG Qjx QaF QRm QdS QaBN.
Import QgG QyM Q9h Qabu Qjz QFj.
Lemma YPE {F} raised(en t:state 64 F)ev msg te rv:code en=Yh ->FLOOKUP(globals en)(strlit "ev")=Some(ValWord ev) ->memaddrs en(ev+n2w 112)%w ->Yj en ev 112=panSem.Word msg ->Yj en msg 8=panSem.Word te ->Yj en te 152=panSem.Word(n2w 0) ->evaluate(YaY,en)=(Ydy raised rv,t) ->exists st fin v,reached YaY en YaI st/\Yl st=Yl en/\
evaluate(YaI,st)=(Ydy raised v,fin) /\Yl t=Yl fin.
Proof.
intros C Ev Dom Msg Env Zero Run;rewrite depth_message_origin,Y6w in Run.
assert(Site:reached YaY en YboW en).
{ rewrite depth_message_origin;eapply reached_child;[apply reached_root|apply seq_right_run;rewrite evaluate_eqn;reflexivity]. }
unfold YboW in Run.
destruct(Yd83 _ _ _ _ _ _ _ _ Run)as(v&u&Read&Tail& ->).
rewrite(YeI en ev 112 msg Ev Dom Msg)in Read;injection Read as<-.
set(ms:=set_var(strlit "msg")(ValWord msg)en)in*.
assert(M:Ya ms(strlit "msg")msg)by(unfold ms;apply YaS).
assert(Here:reached YaY en YboV ms).
{ eapply reached_child;[exact Site|unfold YboW;apply dec_run;[apply(YeI en ev 112 msg Ev Dom Msg)|reflexivity]]. }
rewrite depth_environment_shape in Tail,Here.
destruct(Yd83 _ _ _ _ _ _ _ _ Tail)as(v&z&Rd&R& ->).
pose proof Rd as Raw;unfold Ykh in Rd;cbn[eval]in Rd;rewrite(Ybe ms _ _(n2w 8)M)in Rd;cbn[ValWord mem_load mem_load_f is_wf_shape]in Rd;destruct(classical_dec _)in Rd;[|discriminate Rd].
change(memory ms(msg+n2w 8)%w)with(Yj en msg 8)in Rd;rewrite Env in Rd;injection Rd as<-.
set(ts:=set_var(strlit "te")(ValWord te)ms)in*.
assert(A:reached YaY en(Seq depth_authorizations Yd3h)ts).
{ eapply reached_child;[exact Here|apply dec_run;[exact Raw|reflexivity]]. }
rewrite authorization_shape in A,R.
assert(Z:forall w,eval ts Yd3d=Some(ValWord w) ->w=n2w 0)by(intros w Test;apply(Yd3f ts te w);[unfold ts;apply YaS|exact Zero|exact Test]).
pose proof(Yd85 raised _ _ _ _ _ _ _ _ A Z R)as S.
pose proof(Yd84 raised _ _ _ _ _ _ Z R)as Y.
change(evaluate(Seq Skip(Seq Yd86 Yd87),ts)=(Ydy raised rv,z))in Y;rewrite Y6w in Y.
assert(B:reached YaY en(Seq Yd86 Yd87)ts).
{ eapply reached_child;[exact S|apply seq_right_run;rewrite evaluate_eqn;reflexivity]. }
destruct(Yd89 raised ts z rv C Y)as(entry&fin&val&Visit&Frame&Exec&Exit).
exists entry,fin,val;split;[exact(Yn _ _ _ _ _ _ B Visit)|exact(conj Frame(conj Exec Exit))].
Qed.
End QvW.
Module Q6s.
Import Base Classical.
Import words alignment.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import Parameters.
Import QG QT QN QJ QQ QbN Qbr Qaf QU Qai QbE Qmn Qkr QVy QY QaP QgO QjL Qc8 QL5 QgM QdR QV3 Qck.
Open Scope N_scope.
Local Opaque evaluate Yh.
Import finite_map.
Import panLang.
Import Qjw Qgg Qc6 Qdn Qjm Qad QZ Qae QWd Qaa Qda.
Import SourceSemantics.
Import QiT QAl Qvg QmJ QaK QcH QyE Qfw Qac Qaj Qav Qap QXk Qo9 QC0 Qrn QiV QdL Qe9.
Local Opaque guestAst.
Import Qab QdL QvC.
Import Qeg Qmi QNF QJ6 QyM Qbl QbY Qn3 QbX Qao QaF QXd Qb4 Qah Q5z Qjx QnZ FrameIterationWork QdG Qe2 Qdj Qac QbG QrE Qga.
Import QUh Q4Q QSW QaQ QbQ QaH Qae Qau QPP QrL QZ.
Import alignment.
Import QTo QTu QFj Qga QC0 Q2d Qfv.
Import lemmas.
Import asm.
Import panLang.
Import Qaad Qkr QbB Qam Qbj Qax Qao QcY QaY Qaw QMr Qof QiH.
Local Opaque guestAst Yh evaluate.
Import QgG Qnm Qjz QwG.
Lemma YEN {F} raised root(start s t:state 64 F)bind sh fn key tail callee psh val ret:code s=Yh ->@Y9w F fn ->reached root start(DecCall bind sh fn[Var Local key]tail)s ->FLOOKUP(code s)fn=Some([(strlit "addr",One)],(callee,psh)) ->Ya s key val ->evaluate(DecCall bind sh fn[Var Local key]tail,s)=(Ydy raised ret,t) ->exists en fin v post last,reached root start callee en/\Ya en(strlit "addr")val/\Yl en=Yl s/\evaluate(callee,en)=(Some(panSem.Return v),fin) /\reached root start tail post/\evaluate(tail,post)=(Ydy raised ret,last) /\Yl post=Yl fin/\Yl t=Yl last/\FLOOKUP(locals post)bind=Some v/\forall other,other<>bind ->FLOOKUP(locals post)other=FLOOKUP(locals s)other.
Proof.
intros Cs Safe At Decl K Run;destruct(Yd82 raised _ _ _ _ _ _ _ _ _ _ Cs Safe At Run)as(vs&p&ls&rt&v&z&u&Args&Lookup&Enter&Body&Post&Tail&Final).
cbn[extra.OPT_MMAP eval]in Args;unfold Ya in K;rewrite K in Args;injection Args as<-.
unfold lookup_code in Lookup;rewrite Decl in Lookup;destruct(_&&_)%bool in Lookup;[injection Lookup as<- <- <-|discriminate Lookup].
lazymatch type of Body with evaluate(_,?st)=_=>lazymatch type of Tail with evaluate(_,?post)=_=>exists st,z,v,post,u end end;split;[exact Enter|split;[reflexivity|split;[reflexivity|split;[exact Body|split;[exact Post|split;[exact Tail|split;[reflexivity|split;[exact Final|split;[cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide _);congruence|intros other Diff;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide _);congruence]]]]]]]]].
Qed.
Theorem YEq {F} raised root(start en t:state 64 F)child msg ret:reached root start YaI en ->code en=Yh ->FLOOKUP(globals en)(strlit "ev")=Some(ValWord child) ->Yan en child 112 msg ->Yd3t en msg ->evaluate(YaI,en)=(Ydy raised ret,t) ->exists st last recipient,reached root start YGA st/\Yl st=Yl en/\Ya st(strlit "recipient")recipient/\
Yj en msg 24=panSem.Word recipient/\Ya st(strlit "msg")msg/\Yl t=Yl last/\evaluate(YGA,st)=(Ydy raised ret,last).
Proof.
intros At C Ev(D&Cell)Inputs Run.
rewrite dispatch_reads_message in Run,At;destruct(Yd83 raised _ _ _ _ _ _ _ Run)as(val&last&Read&Tail&Exit1).
pose proof Read as Rmsg.
rewrite(YeI en child 112 msg Ev D Cell)in Read;injection Read as<-.
set(s:=set_var(strlit "msg")(ValWord msg)en)in*.
assert(M:Ya s(strlit "msg")msg)by(unfold s,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity).
assert(Hit:reached root start YbR8 s)by(eapply reached_child;[exact At|apply dec_run;[exact Rmsg|reflexivity]]).
rewrite recipient_prefix in Tail,Hit.
pose proof(Yd85 raised root start s last _ _ _ ret Hit(fun w=>Yd44 s msg w M Inputs)Tail)as Decl.
pose proof(Yd84 raised s last YLm create_arm _ ret(fun w=>Yd44 s msg w M Inputs)Tail)as Past.
destruct(Yd83 raised _ _ _ _ _ _ _ Past)as(v&last2&Read2&Next&Exit2).
destruct(proj1 Inputs)as(ptr&_&Target&Rec).
assert(Value:v=ValWord ptr).
{ unfold Yd47 in Read2;cbn[eval]in Read2;rewrite(Ybe s _ _ _ M)in Read2.
cbn[ValWord mem_load mem_load_f is_wf_shape]in Read2;lazymatch type of Read2 with context[classical_dec ?X]=>destruct(classical_dec X)in Read2 end;[|discriminate Read2].
change(memory s(msg+n2w 32)%w=panSem.Word ptr)in Rec;rewrite Rec in Read2;now injection Read2. }
subst v.
set(u:=set_var(strlit "recipient")(ValWord ptr)s)in*.
assert(Mu:Ya u(strlit "msg")msg)by(unfold u,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact M).
assert(Bind:reached root start(DecCall(strlit "vz")One(strlit "u256_is_zero")[Yd43](Seq(If Yd49 Yd48 Skip)YGA))u)by(eapply reached_child;[exact Decl|apply dec_run;[exact Read2|reflexivity]]).
destruct(Yd82 raised _ _ _ _ _ _ _ _ _ _(C:code u=Yh) (YhT(strlit "u256_is_zero")eq_refl)Bind Next)as(vs&pc&ls&rt&vz&z&last3&Args&Look&_&Call&Post&End&Exit3).
assert(Cu:code u=Yh)by exact C.
pose proof(Yd46 u z msg pc ls rt vs vz Cu Mu Inputs Args ltac:(rewrite<-Cu;exact Look)Call)as ->.
pose proof(Yaj _ _ _ _ _ _ _ _ _ Cu YaJc Look)as ->.
pose proof(YCt(fun x:state 64 F=>x)(fun _=>false)ltac:(intros f H;discriminate H)
(Yi guestFn_u256_is_zero)eq_refl(set_locals ls(dec_clock u))z _ Cu Call)as Fr.
lazymatch type of End with evaluate(_,?post)=_=>exists post,last3,ptr end.
split;[eapply Yd85;[exact Post| |exact End];intros w V;unfold Yd49 in V;cbn[eval set_var set_locals locals]in V;rewrite FLOOKUP_UPDATE in V;now injection V|].
split;[exact Fr|split;[unfold u,Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;reflexivity|split;[exact Target|]]].
split;[unfold Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact Mu|split;[rewrite Exit1;change(Yl last=Yl last3);rewrite Exit2;exact Exit3|]].
eapply Yd84;[|exact End];intros w V;unfold Yd49 in V;cbn[eval set_var set_locals locals]in V;rewrite FLOOKUP_UPDATE in V;now injection V.
Qed.
End Q6s.
Module QQD.
Import Qar Qbs Qaap QaA Qaq QaV Qgs Qai QfD QZ Qha Qg3.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ Qaf QaN Qeu Qag QcG Qe6 Qfk Qc1 Qdq QbN Qbr QdJ QU QaS Qdx Qc4 ProtectedGlobal Qbv Qck Qax.
Open Scope N_scope.
Import Parameters.
Import Qa7 Qbi Qf3 QbC QbE QfC Qay Qam QaZ Qah Qak QQ Qaa Qbz QaT Qda Qfy Qf2 Qdg QeG Qbw QaX QG Qa4 Qae Qad Qao QbL.
Import SourceSemantics.
Import Qab Qaj QcU QeB Qbd QbQ Qd4 QaQ QaH Qdn QZ Qbj QG Qc6 QdQ QeK QcC.
Local Opaque guestAst Yh.
Import Qem.
Import lemmas.
Import Qav QY QU Qaw Qak QZ Qdl Qc9 QcE QfB QaT Qbi QeL QbC Qft Qf8 QdS Qgb Qbj Qab Qam QcV Qah Qhb Qgm Qg6 Qge Qhj QfY Qhl Qg0 Qhn Qhg Qg4 Qho Qhf QgD QgL QeV QfW QgW Qan Qhu Qhw QaM Qhk Qhq Qcn QhE QhA QhB Qgi QaB QhG Qhx QcO Qg9 QdK Qay QhJ Qht Qg7 QgX QgY Qbp Qcf Qd9 Qbz Qfj Qau Qag QhM QbW QeC Qhp Qgz QbT QhY Qb2 QhR Qd7 Qhh QhV Qhc QhX QhZ QhP QeR Qfx Qcq QhL Qdw Qdp Qex Qac Qaz QfA Qff Qa9 Qas Qb7 QeS Qev Qf0 QaD QbA QaW Qdc Qdy Qa3 QfV Qh3 Qb3 Qaq.
Import alignment.
Import Qcm Qbs Qf6 Qeb Qbq Qb1 Qgr QcK QiS Qkn QfX Qao Qco Qcs QdA Qcn Qgc Qgn Qcz Qcy Qj5.
Import alignment.
Import QgN Qc0.
Theorem Yd8Z input ctxt s0 k sys en last lower bs pl rows n bo arr tx log builder msg fence first(owns:word 64->N->Prop)(Cover:forall b l,YS bs pl rows n bo arr tx log builder fence first b l ->owns b l)rv:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start(Yi guestFn_process_unchecked_system_transaction)sys ->reached(Yi guestFn_process_unchecked_system_transaction)sys after_block_read en ->YD QG.entry_call start lower ->YC QG.entry_call start lower ->YaT en bs tx msg fence first owns ->w2n YG<=w2n bs ->evaluate(after_block_read,en)=(Some(panSem.Return rv),last) ->lower<=clock last ->YaT last bs tx msg fence first owns.
Proof.
intros D start Sys Site U P G Floor Run Time;pose proof(Yn _ _ _ _ _ _ Sys Site)as At.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YR guestAst _ s0 D)]).
pose proof(Yae _ _ _ D)as Base;pose proof(YP _ _(proj1 M)_ _ At)as C.
pose proof G as(hp&old&fresh&warm&Hp&Al&Hi&BsFit&TxFit&F0&F1&F2&Bs&Ts&Block&Tx&Warm&Gr&Unique&Bounds).
destruct(Ycx3 input ctxt s0 k sys after_block_read en D Sys Site)as(owner&nib&B&Nib&Nlo);rewrite Bs in B;injection B as<-.
assert(Old:forall x,w2n bs<=w2n x ->w2n x+8<=w2n hp ->memory last x=memory en x).
{ intros x L H;apply(YjW en last x rv C);[|exact Run].
apply(initialized_witness_word input ctxt s0 k en last hp nib x lower rv D At Hp Hi H Nib);try assumption;lia. }
destruct(Yhw after_block_read en last(w2n hp)rv C eq_refl eq_refl eq_refl(ex_intro _ hp(conj Hp(conj(N.le_refl _)Hi)))Run)as(next&H&Span).
assert(Range:Ygg en).
{ exists hp;split;[exact Hp|unfold YtC;change(w2n hp<=scratchStart)in Hi;assert(sourceBase<=w2n YG)by(vm_compute;discriminate);split;[lia|exact(conj Hi Al)]]. }
destruct(Ywf QG.entry_call start 0(proj1 M)Base(Yvw start M Base)(after_block_read,en)At eq_refl _ _ Run Logic.I(N.le_0_l _)Range)as(other&Ptr&_&_&Align).
unfold Yo in H;rewrite H in Ptr;injection Ptr as<-.
destruct(evaluate_invariants _ _ _ _ Run)as(Dom&_&Byte&_).
assert(Gl:Y2z en last).
{ intros g In;pose proof witness_withdrawal_globals as All;rewrite forallb_forall in All;specialize(All g In);apply andb_true_iff in All as(OK&Check);exact(Yar _ _ OK(_,en)C Check _ _ Run). }
assert(BaseBs:88<=w2n bs)by(exact(proj1(Bounds bs 80(Cover _ _(or_introl(or_introl(or_introl(conj eq_refl eq_refl)))))))).
apply(Yd5O en last bs pl rows n bo arr tx log builder msg fence first owns Cover hp next(n2w 88) (w2n bs-88) (n2w 88) (w2n bs+80-88)G Hp H Align Span);try assumption.
- apply Gl;unfold YwN;cbn[List.map List.In];tauto.
- apply Gl;unfold YwN;cbn[List.map List.In];tauto.
- apply Cover;left;left;unfold Ybq;right;right;right;right;right;auto.
- apply N.le_refl.
- change(w2n(n2w 88:word 64))with 88;lia.
- left;change(w2n(n2w 88:word 64))with 88;lia.
- left;change(w2n(n2w 88:word 64))with 88;lia.
- left;change(w2n(n2w 88:word 64))with 88;lia.
- intros a Low End Away;change(w2n(n2w 88:word 64))with 88 in Away;apply Old;lia.
Qed.
End QQD.
Module QZh.
Import QI7 QQD QaA QaV Qgs Qai QfD QZ Qha Qg3.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ Qaf QaN Qeu Qag QcG Qe6 Qfk Qc1 Qdq QbN Qbr QdJ QU QaS Qdx Qc4 ProtectedGlobal Qbv Qck Qax.
Open Scope N_scope.
Import Parameters.
Import Qa7 Qbi Qf3 QbC QbE QfC Qay Qam QaZ Qah Qak QQ Qaa Qbz QaT Qda Qfy Qf2 Qdg QeG Qbw QaX QG Qa4 Qae Qad Qao QbL.
Import SourceSemantics.
Import Qab Qaj QcU QeB Qbd QbQ Qd4 QaQ QaH Qdn QZ Qbj QG Qc6 QdQ QeK QcC.
Local Opaque guestAst Yh.
Import Qem.
Import lemmas.
Import Qav QY QU Qaw Qak QZ Qdl Qc9 QcE QfB QaT Qbi QeL QbC Qft Qf8 QdS Qgb Qbj Qab Qam QcV Qah Qhb Qgm Qg6 Qge Qhj QfY Qhl Qg0 Qhn Qhg Qg4 Qho Qhf QgD QgL QeV QfW QgW Qan Qhu Qhw QaM Qhk Qhq Qcn QhE QhA QhB Qgi QaB QhG Qhx QcO Qg9 QdK Qay QhJ Qht Qg7 QgX QgY Qbp Qcf Qd9 Qbz Qfj Qau Qag QhM QbW QeC Qhp Qgz QbT QhY Qb2 QhR Qd7 Qhh QhV Qhc QhX QhZ QhP QeR Qfx Qcq QhL Qdw Qdp Qex Qac Qaz QfA Qff Qa9 Qas Qb7 QeS Qev Qf0 QaD QbA QaW Qdc Qdy Qa3 QfV Qh3 Qb3 Qaq.
Import alignment.
Import Qcm Qbs Qf6 Qeb Qbq Qb1 Qgr QcK QiS Qkn QfX Qao Qco Qcs QdA Qcn Qgc Qgn Qcz Qcy Qj5.
Import alignment.
Import QgN QFI QsV QiQ Qc0.
Theorem Yd8a input ctxt s0 k sys st last lower bs pl rows n bo arr tx log builder msg fence first(owns:word 64->N->Prop)(Cover:forall b l,YS bs pl rows n bo arr tx log builder fence first b l ->owns b l)target rv:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start(Yi guestFn_process_unchecked_system_transaction)sys ->reached(Yi guestFn_process_unchecked_system_transaction)sys block_lookup_tail st ->YD QG.entry_call start lower ->YC QG.entry_call start lower ->YaT st bs tx msg fence first owns ->w2n YG<=w2n bs ->Ya st(strlit "addr")target ->w2n target+20<=dimword 64 ->
(forall a,Ycz target 20 a ->exists b len,owns b len/\YB b len a) ->evaluate(block_lookup_tail,st)=(Some(panSem.Return rv),last) ->lower<=clock(snd(evaluate(Yi guestFn_process_unchecked_system_transaction,sys))) ->YaT last bs tx msg fence first owns.
Proof.
intros D start Sys Site U P G Floor Addr Fit Query Run Time.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YR guestAst _ s0 D)]).
pose proof(path_mapped _ _ _ _ M(Yn _ _ _ _ _ _ Sys Site))as Ms.
destruct(Ypq _ _ st last target rv Site(proj1 Ms)Addr Run)as[Eq|(en&fin&before&done_&v&AtMark&Entry&Key&Mark&Next&_&AtW&Read&Exit)].
- change(YaT(Yl last)bs tx msg fence first owns);rewrite Eq;exact G.
- assert(MarkG:YaT en bs tx msg fence first owns)by(change(YaT(Yl en)bs tx msg fence first owns);rewrite Entry;exact G).
assert(Me:mapped en)by(change(mapped(Yl en));rewrite Entry;exact Ms).
destruct(Yd5N en fin bs pl rows n bo arr tx log builder msg fence first owns Cover target v Me MarkG Fit Query Key Mark)as(Fin&Kept).
assert(Gw:YaT before bs tx msg fence first owns)by(change(YaT(Yl before)bs tx msg fence first owns);rewrite Next;exact Fin).
pose proof(YaO _ _ _ _ AtW)as End;rewrite Read in End;cbn[snd]in End.
pose proof(Yd8Z input ctxt s0 k sys before done_ lower bs pl rows n bo arr tx log builder msg fence first owns Cover rv D Sys AtW U P Gw Floor Read ltac:(lia))as Gt.
change(YaT(Yl last)bs tx msg fence first owns);rewrite Exit;exact Gt.
Qed.
End QZh.
Module QOW.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import QN QT QJ QG QQ Qeb QbQ QaQ QcC QeW Qae Qad Qac QaH QU Qaq Qfp QZ QY.
Open Scope N_scope.
Local Opaque evaluate Yh.
Import Qdn QfU Qgj Qgh Qg8 Qjf QCg Qdy QdO QcQ Qgg Qc6 QaG QqE Qp5 Qly Qdi QfF.
Import lemmas.
Import Qbm QaB Qfs Qaw Qv2 Qly.
Import panLang.
Import QnK Qfp Qb3 Qag QvB.
Import Parameters.
Import alignment.
Import Qfn QaX QiH Qcy QAe Qdm QaW.
Local Abbreviation code_row:=(Build_record_table 40 52 56 8).
Import QeK Qaq Qgh Qbc Qam Q0O QLV Qbe Qah Qaf Qab QdI Qvb QcH QbB QgG.
Local Abbreviation getcode:=(Yi guestFn_get_code).
Import QMS Qk2 Qbb Q9r QQq QEA QvJ Q5O QgN QgJ Q8C Qb1 Qaz QaA Qa6 Qc0 QI7 Qaq.
Definition message_external_word(msg a:word 64):=YB msg 176 a \/w2n Yz<=w2n a.
Lemma message_external_region {F}(s:state 64 F)bs tx msg fence first owns a:YaT s bs tx msg fence first owns ->owns fence(w2n first-w2n fence) ->message_external_word msg a ->YHy owns a/\w2n tx<=w2n a.
Proof.
intros(hp&old&fresh&warm&H&Al&Hi&Bf&Tf&Mf&Top&First&_)Reg[Cell|High].
- destruct Cell as(L&E);split;[left;exists fence,(w2n first-w2n fence);split;[exact Reg|split;lia]|lia].
- split;[now right|lia].
Qed.
Theorem Yd8b {F}(s t:state 64 F)bs pl rows n bo arr tx log builder msg fence first(owns:word 64->N->Prop)(Cover:forall b l,YS bs pl rows n bo arr tx log builder fence first b l ->owns b l)ret:let buf:=YE bs in mapped s ->YaT s bs tx msg fence first owns ->FLOOKUP(globals s)(strlit "sk_buf")=Some(ValWord buf) ->w2n bs+80<=w2n buf ->w2n buf+64<=w2n tx ->evaluate(getcode,s)=(Some(panSem.Return ret),t) ->YaT t bs tx msg fence first owns/\forall a,message_external_word msg a ->memory t a=memory s a.
Proof.
intros buf M G Buf Lo Floor Run.
pose proof(proj1(evaluate_invariants _ _ _ _ Run))as Dom.
pose proof(proj1(proj2(proj2(evaluate_invariants _ _ _ _ Run))))as Byte.
destruct(YN7 _(YbV 8)_ _ _(proj1 get_code_read_prefix)s t ret(proj1 M)Run)as[Data|(en&last&At&Body&Before&Final)].
- split;[|intros;now rewrite(f_equal fst Data:memory t=memory s)].
exact(Yd5Q s t bs pl rows n bo arr tx log builder msg fence first owns Cover G Data Dom Byte).
- pose proof(path_mapped _ _ _ _ M At)as Me.
assert(De:memaddrs en=memaddrs s)by(rewrite(proj2 Me);exact(eq_sym(proj2 M))).
assert(Be:be en=be s).
{ clear -At;induction At;[reflexivity|];rewrite<-IHAt;destruct H;try reflexivity;try match goal with E:evaluate(_,_) = (_,_) |- _=>exact(proj1(proj2(proj2(evaluate_invariants _ _ _ _ E))))end. }
pose proof(Yd5Q s en bs pl rows n bo arr tx log builder msg fence first owns Cover G Before De Be)as Ge0.
rewrite(proj1 code_insert_suffix)in Body.
destruct(Ybb _ _ _ _ _ _ _ _ Body)as(vs&b&ls&rt&val&z&last' &A&L&Make&Tail&Close).
destruct(Yfh val(Yo8 _ _ _ _ _ _ _ _ _ _ _ _ _ Body A L Make))as[key ->].
assert(Fn:FLOOKUP Yh(strlit "sk_make")=Some([(strlit "addr",One);(strlit "key",One)],(Yi guestFn_sk_make,One)))by(vm_compute;reflexivity).
pose proof(Yaj _ _ _ _ _ _ _ _ _(proj1 Me)Fn L)as ->.
pose proof(f_equal snd Before:globals en=globals s)as Ge.
lazymatch type of Make with evaluate(_,?entry)=_=>assert(Sk:FLOOKUP(globals entry)(strlit "sk_buf")=Some(ValWord buf))by(change(FLOOKUP(globals en)(strlit "sk_buf")=Some(ValWord buf));rewrite Ge;exact Buf);pose proof(YQh entry z buf(ValWord key)(proj1 Me)Sk ltac:(pose proof(w2n_lt tx);lia)Make)as Id;assert(EqualKey:key=buf)by(now injection Id);destruct(Yjw entry z buf(ValWord key)(proj1 Me)Sk ltac:(pose proof(w2n_lt tx);lia)Make)as(Gz&Around);pose proof(Yd5P entry z bs pl rows n bo arr tx log builder msg fence first owns Cover Ge0(conj Lo Floor)Gz(proj1(evaluate_invariants _ _ _ _ Make)) (proj1(proj2(proj2(evaluate_invariants _ _ _ _ Make))))Around)as Gz0 end.
lazymatch type of Tail with evaluate(_,?bound)=_=>set(u:=bound)in*end.
destruct(YaD(YdZ 40 "k")_ _ _ _ eq_refl Tail)as(mid&Write&Last).
assert(Mu:mapped u)by exact(YQ _ _ _ _ Make Me).
assert(Key:Ya u(strlit "k")buf)by(rewrite<-EqualKey;unfold u;apply YaS).
destruct(Yd5R u mid bs pl rows n bo arr tx log builder msg fence first owns Cover Mu Gz0 ltac:(change(w2n buf+64<=dimword 64);pose proof(w2n_lt tx);lia)Key Write)as(Gm&Wm).
pose proof(YQ _ _ _ _ Write Mu)as Mm;pose proof(YQ _ _ _ _ Run M)as Mt.
pose proof(Ydq _(YbV 8)YIy(proj2 code_insert_suffix)_ _ _(proj1 Mm)Last)as LastData.
assert(All:Yy t=Yy mid)by(rewrite Final,Close;exact LastData).
pose proof(f_equal fst All:memory t=memory mid)as Mem;pose proof(f_equal snd All:globals t=globals mid)as Gl.
split.
2:{ intros a Cell;destruct(message_external_region s bs tx msg fence first owns a G(Cover _ _(or_intror(conj eq_refl eq_refl)))Cell)as(Obs&Bound).
rewrite Mem,(Wm a Obs);change(memory z a=memory s a);rewrite(Around a)by(right;lia);exact(f_equal(fun p=>fst p a)Before). }
apply(Yd5Q mid t bs pl rows n bo arr tx log builder msg fence first owns Cover Gm All);[now rewrite(proj2 Mt),(proj2 Mm)|].
pose proof(proj1(proj2(proj2(evaluate_invariants _ _ _ _ Write))))as Bm;pose proof(proj1(proj2(proj2(evaluate_invariants _ _ _ _ Make))))as Bz.
rewrite Byte,Bm;change(be s=be z);rewrite Bz;exact(eq_sym Be).
Qed.
Theorem Yd8c {F}(s t:state 64 F)bs pl rows n bo arr tx log builder msg fence first(owns:word 64->N->Prop)(Cover:forall b l,YS bs pl rows n bo arr tx log builder fence first b l ->owns b l)ret:let buf:=YE bs in mapped s ->YaT s bs tx msg fence first owns ->FLOOKUP(globals s)(strlit "sk_buf")=Some(ValWord buf) ->w2n bs+80<=w2n buf ->w2n buf+64<=w2n tx ->evaluate(getcode,s)=(Some(panSem.Return ret),t) ->YaT t bs tx msg fence first owns.
Proof. intros buf M G K L H R;exact(proj1(Yd8b s t bs pl rows n bo arr tx log builder msg fence first owns Cover ret M G K L H R)). Qed.
End QOW.
Module QML.
Import Qam.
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
Import QgG QaH QoX QcQ QJ QaN QYq QuP Qeb QaB Qof QaW Qac.
Local Abbreviation optional_tail:=(YmT(Yi guestFn_get_account_optional)).
Local Abbreviation pre:=(Yi guestFn_get_pre_state_account_optional).
Lemma Yya {F} root(start s t:state 64 F)target ret:reached root start optional_tail s ->code s=Yh ->Ya s(strlit "addr")target ->evaluate(optional_tail,s)=(Some(panSem.Return ret),t) ->Yl t=Yl s \/exists m z f v,Ya m(strlit "addr")target/\Yl m=Yl s/\evaluate(YdZ 8 "addr",m)=(None,z) /\reached root start(YmT pre)z/\evaluate(YmT pre,z)=(Some(panSem.Return v),f) /\Yl t=Yl f.
Proof.
intros At C K Run.
destruct(YKa _ _ _ _ _ _ _ _ _ _ At Run)as(vs&p&ls&rt&val&mid&last&A&L&_&Get&Post&Tail&Final).
assert(D:FLOOKUP Yh(strlit "htab_get")=Some([(strlit "t",One);(strlit "key",One)],(Yi guestFn_htab_get,Comb[One;One])))by(vm_compute;reflexivity).
pose proof(Yaj _ _ _ _ _ _ _ _ _ C D L)as ->.
lazymatch type of Get with evaluate(_,?st)=_=>pose proof(Yx2 st mid val C Get)as Frame end.
lazymatch type of Tail with evaluate(_,?st)=_=>set(after:=st)in*end.
assert(Addr:Ya after(strlit "addr")target)by(unfold after,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact K).
set(cont:=DecCall(strlit "a")One(strlit "get_pre_state_account_optional")[Var Local(strlit "addr")](panLang.Return(Var Local(strlit "a"))):prog 64).
change(evaluate(Seq(If(Cmp NotEqual(RField 0(Var Local(strlit "w")))(Const(n2w 0)))(panLang.Return(RField 1(Var Local(strlit "w"))))Skip)cont,after)=(Some(panSem.Return ret),last))in Tail.
rewrite evaluate_eqn in Tail;cbn[evaluate_body]in Tail;rewrite fix_clock_evaluate,(evaluate_eqn(If _ _ _))in Tail;cbn[evaluate_body]in Tail.
destruct(eval after(Cmp NotEqual(RField 0(Var Local(strlit "w")))(Const(n2w 0))))as[[[w]| |]|]eqn:Test;try discriminate Tail.
destruct(negb _)eqn:Hit in Tail.
{ rewrite(evaluate_eqn(panLang.Return _))in Tail;cbn[evaluate_body]in Tail;destruct(eval after _)as[x|]in Tail;try discriminate Tail;destruct(_<=? 32)in Tail;try discriminate Tail;injection Tail as _<-;left;rewrite Final;exact Frame. }
right.
change(evaluate(cont,after)=(Some(panSem.Return ret),last))in Tail.
assert(Db:FLOOKUP Yh(strlit "get_pre_state_account_optional")=Some([(strlit "addr",One)],(pre,One)))by(vm_compute;reflexivity).
assert(Ca:code after=Yh)by(change(code mid=Yh);rewrite(evaluate_code_invariant _ _ _ _ Get);exact C).
assert(Cont:reached root start cont after).
{ eapply reached_child;[exact Post|apply seq_right_run;rewrite evaluate_eqn;cbn[evaluate_body];rewrite Test,Hit;rewrite evaluate_eqn;reflexivity]. }
destruct(YcUe root start after last _ _ _ _ _ target _ ret Cont ltac:(rewrite Ca;exact Db)Addr Tail)as(m&f&v&Pre&Key&E&Body&Forward).
rewrite(proj2 installed_account_marks)in Body,Pre.
destruct(YaD(YdZ 8 "addr")_ _ _ _ eq_refl Body)as(z&Mark&Rest).
exists m,z,f,v;split;[exact Key|split;[rewrite E;exact Frame|split;[exact Mark|split;[eapply reached_child;[exact Pre|apply seq_right_run;exact Mark]|split;[exact Rest|now rewrite Final,Forward]]]]].
Qed.
End QML.
Module Qac5.
Import QI7 QQD QaA QaV Qgs Qai QfD QZ Qha Qg3.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ Qaf QaN Qeu Qag QcG Qe6 Qfk Qc1 Qdq QbN Qbr QdJ QU QaS Qdx Qc4 ProtectedGlobal Qbv Qck Qax.
Open Scope N_scope.
Import Parameters.
Import Qa7 Qbi Qf3 QbC QbE QfC Qay Qam QaZ Qah Qak QQ Qaa Qbz QaT Qda Qfy Qf2 Qdg QeG Qbw QaX QG Qa4 Qae Qad Qao QbL.
Import SourceSemantics.
Import Qab Qaj QcU QeB Qbd QbQ Qd4 QaQ QaH Qdn QZ Qbj QG Qc6 QdQ QeK QcC.
Local Opaque guestAst Yh.
Import Qem.
Import lemmas.
Import Qav QY QU Qaw Qak QZ Qdl Qc9 QcE QfB QaT Qbi QeL QbC Qft Qf8 QdS Qgb Qbj Qab Qam QcV Qah Qhb Qgm Qg6 Qge Qhj QfY Qhl Qg0 Qhn Qhg Qg4 Qho Qhf QgD QgL QeV QfW QgW Qan Qhu Qhw QaM Qhk Qhq Qcn QhE QhA QhB Qgi QaB QhG Qhx QcO Qg9 QdK Qay QhJ Qht Qg7 QgX QgY Qbp Qcf Qd9 Qbz Qfj Qau Qag QhM QbW QeC Qhp Qgz QbT QhY Qb2 QhR Qd7 Qhh QhV Qhc QhX QhZ QhP QeR Qfx Qcq QhL Qdw Qdp Qex Qac Qaz QfA Qff Qa9 Qas Qb7 QeS Qev Qf0 QaD QbA QaW Qdc Qdy Qa3 QfV Qh3 Qb3 Qaq.
Import alignment.
Import Qcm Qbs Qf6 Qeb Qbq Qb1 Qgr QcK QiS Qkn QfX Qao Qco Qcs QdA Qcn Qgc Qgn Qcz Qcy Qj5.
Import alignment.
Import QgN QFI QsV QiQ QZh QOW QAI Qa6 QML QxH QBY Qb7 Qym QgJ Qbm Qc0.
Theorem Yd8d input ctxt s0 k sys ex ef target value lower bs pl rows n bo arr tx log builder msg fence first(owns:word 64->N->Prop)(Cover:forall b l,YS bs pl rows n bo arr tx log builder fence first b l ->owns b l):evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start(Yi guestFn_process_unchecked_system_transaction)sys ->reached(Yi guestFn_process_unchecked_system_transaction)sys(Yi guestFn_ext_code_of)ex ->YD QG.entry_call start lower ->YC QG.entry_call start lower ->lower<=clock(snd(evaluate(Yi guestFn_process_unchecked_system_transaction,sys))) ->YaT ex bs tx msg fence first owns ->Yak bs tx ->w2n YG<=w2n bs ->Ya ex(strlit "addr")target ->w2n target+20<=dimword 64 ->
(forall a,Ycz target 20 a ->exists b len,owns b len/\YB b len a) ->evaluate(Yi guestFn_ext_code_of,ex)=(Some(panSem.Return value),ef) ->YaT ef bs tx msg fence first owns.
Proof.
intros D start Sys Site U P Time G Order Floor Key Fit Query Run.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YR guestAst _ s0 D)]).
pose proof(path_mapped _ _ _ _ M(Yn _ _ _ _ _ _ Sys Site))as Me.
destruct(YcvL _ _ ex ef target value(reached_root _ _) (proj1 Me)Key Run)as(mark&after&result&rv&lookup&codefin&cv&Addr&Entry&Mark&After&Tail&Visit&Code&CodeAddr&Exit&_&_&Memory&_).
assert(Gm:YaT mark bs tx msg fence first owns)by(change(YaT(Yl mark)bs tx msg fence first owns);rewrite Entry;exact G).
assert(Mm:mapped mark)by(change(mapped(Yl mark));rewrite Entry;exact Me).
set(row:=Build_record_table 8 20 24 32).
destruct(Yd5L mark after bs pl rows n bo arr tx log builder msg fence first owns Cover row target "addr" Mm Gm(or_introl eq_refl)Addr Fit Query Mark)as(Ga&_).
assert(Ka:Ya after(strlit "addr")target)by(destruct(Yc5 mark after None _ _ Mark)as(pc&l&sh&v&fin&En&Ev&Eq&Names);unfold Ya;rewrite Names;exact Addr).
pose proof(path_mapped _ _ _ _ Me After)as Ma.
assert(Gr:YaT result bs tx msg fence first owns).
{ destruct(Yya _ _ after result target rv After(proj1 Ma)Ka Tail)as[Hit|(m&z&last&v&A&Fm&W&Where&Read&Final)].
- change(YaT(Yl result)bs tx msg fence first owns);rewrite Hit;exact Ga.
- assert(G2:YaT m bs tx msg fence first owns)by(change(YaT(Yl m)bs tx msg fence first owns);rewrite Fm;exact Ga).
assert(M2:mapped m)by(change(mapped(Yl m));rewrite Fm;exact Ma).
destruct(Yd5L m z bs pl rows n bo arr tx log builder msg fence first owns Cover row target "addr" M2 G2(or_introl eq_refl)A Fit Query W)as(G3&_).
assert(K3:Ya z(strlit "addr")target)by(destruct(Yc5 m z None _ _ W)as(pc&l&sh&w&fin&En&Ev&Eq&Names);unfold Ya;rewrite Names;exact A).
pose proof(Yd8a input ctxt s0 k sys z last lower bs pl rows n bo arr tx log builder msg fence first owns Cover target v D Sys(Yn _ _ _ _ _ _ Site Where)U P G3 Floor K3 Fit Query Read Time)as End.
change(YaT(Yl result)bs tx msg fence first owns);rewrite Final;exact End. }
pose proof Gr as(hp&old&fresh&warm&H&Al&Hi&_&_&_&_&_&BG&_).
destruct(Memory hp Me H Hi)as(next&Hn&Span&Ts&Dom&Byte&Old).
pose proof(Yn _ _ _ _ _ _ Site Visit)as Lookup;pose proof(Yn _ _ _ _ _ _ Sys Lookup)as Root.
pose proof(YYq start lookup next M(Yae _ _ _ D)Root Hn)as An.
destruct(YmG input ctxt s0 k sys _ lookup D Sys Lookup)as(owner&BsL&Buf).
pose proof G as(h&o&f&warm0&_&_&_&_&_&_&_&_&B0&_).
assert(B:FLOOKUP(globals lookup)(strlit "bs")=FLOOKUP(globals ex)(strlit "bs"))by(exact(proj2(Yal _ _(proj1 Qc9.block_pointer_after_init) (Yi guestFn_ext_code_of)ex _ lookup(proj1 Me)eq_refl Visit))).
rewrite B,B0 in BsL;injection BsL as<-.
assert(Gl:YaT lookup bs tx msg fence first owns).
{ apply(YHE result lookup bs tx msg fence first owns hp next);try assumption;now rewrite B,B0,BG. }
pose proof(Yd8c lookup codefin bs pl rows n bo arr tx log builder msg fence first owns Cover cv(path_mapped _ _ _ _ M Root)Gl Buf(proj1 Order)(proj2 Order)Code)as End.
change(YaT(Yl ef)bs tx msg fence first owns);rewrite Exit;exact End.
Qed.
End Qac5.
Module Qac6.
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
Import Qvz QBW QbU Qfe QwF.
Open Scope N_scope.
Import Qd5 Qsk Qx3 Qak QY QN QT QU QbZ Qbk Qat QaC.
Import QG3 Qvz FrameIterationWork Qeh Qfe.
Import QcZ Qto QcY Qa5 Qa8 QCo QCp Qba QFH QGK Qju Qyi QJ QiD.
Import Qa2 ProtectedGlobal Qde QGD QGh Qf9.
Import Qf5 Qd2 Qi1 Qjo QbV Qbl QQ QGW QnO QbD QZ QIN QzM QxC QdG Qe5 QaJ Qah Qac QbG Qui QqB.
Local Opaque evaluate.
Import QcP Qq5 QaK Qb4 Qay QdM Qbf Qaf QG.
Import SourceSemantics.
Import Qaj Qam Qag Qcc Qbt QbX Qbu Qao QaU Qct Qw2 Qq5 QbG QcP QD5 QnJ QjM QbC QgP QJm QcZ Qab QNd QWG Qdd QaA5 QgI Q89 QdN QA0 Qbe QcD QaA3 Qbn Qap QaG QaL Qn3 Qdj QbY QhO QQB QaA8 QjO Qax Qbj QaO Qbw QZ Qmy QaA9.
Import asm.
Import panLang.
Import Qga Q1p QVq.
Import Parameters.
Import QoM QBc QrE Qt4 Qaa QJs QJx QQv Qbv QwY Qzv QbG QjC Qaj Qav.
Import SourceSemantics Parameters.
Import QaEr Quf QKd QqG QCM QNJ QNZ QtK QQ7 QaEu QaP QaEv QaEw QaF Qjx Qi0 QaMv Qbl Qabw.
Import asm.
Import QKN QbJ QaB.
Import panLang.
Import QWJ QCe QZ8 QiH.
Definition Yoa:=local_tail Yjm.
Example delegated_result_site:Yjm=DecCall(strlit "dcode")(Comb[One;One])(strlit "ext_code_of")[Var Local(strlit "daddr")]Yoa.
Proof. reflexivity. Qed.
Example delegated_stores_checked:YeN Y1g(fun _=>false)Yoa=true.
Proof. vm_compute;reflexivity. Qed.
End Qac6.
Module Qac7.
Import Base Classical.
Import words alignment.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import Parameters.
Import QG QT QN QJ QQ QbN Qbr Qaf QU Qai QbE Qmn Qkr QVy QY QaP QgO QjL Qc8 QL5 QgM QdR QV3 Qck.
Open Scope N_scope.
Local Opaque evaluate Yh.
Import finite_map.
Import panLang.
Import Qjw Qgg Qc6 Qdn Qjm Qad QZ Qae QWd Qaa Qda.
Import SourceSemantics.
Import QiT QAl Qvg QmJ QaK QcH QyE Qfw Qac Qaj Qav Qap QXk Qo9 QC0 Qrn QiV QdL Qe9.
Local Opaque guestAst.
Import Qab QdL QvC.
Import Qeg Qmi QNF QJ6 QyM Qbl QbY Qn3 QbX Qao QaF QXd Qb4 Qah Q5z Qjx QnZ FrameIterationWork QdG Qe2 Qdj Qac QbG QrE Qga.
Import QUh Q4Q QSW QaQ QbQ QaH Qae Qau QPP QrL QZ.
Import alignment.
Import QTo QTu QFj Qga QC0 Q2d Qfv.
Import lemmas.
Import asm.
Import panLang.
Import Qaad Qkr QbB Qam Qbj Qax Qao QcY QaY Qaw QMr Qof QiH.
Local Opaque guestAst Yh evaluate.
Import QgG QaN QPk Qac QZ8 Qt4 QCe Qbm Qa0 Qad Qae Qpm Qbb QdI Qabx QaH QcQ Qih Qbe Qak Qah.
Import QeW QWJ QaQ QcC QqE Qly QaB QhO QcY.
Definition warm_mark_args:list(exp 64):=[Ygp 168;Var Local(strlit "addr");Const(n2w 1)].
Definition warm_mark:=Call(Some(None,None))(strlit "htab_set")warm_mark_args.
Import Qc0 QgH QaA Qdy Qa3 QaW Qb3 Qaq QAI Q68 Qap.
Lemma returning_delegation_fee {F}(s t:state 64 F)child fee:mapped s ->FLOOKUP(globals s)(strlit "ev")=Some(ValWord child) ->evaluate(Yd8L fee,s)=(None,t) ->locals t=locals s/\globals t=globals s/\forall a,a<>(child+n2w 64)%w ->a<>(child+n2w 184)%w ->memory t a=memory s a.
Proof.
intros M Ev Charge;destruct(Yc5 s t None _ _ Charge)as(pc&l&sh&rv&done_& (vals&_&L&_) &Call&Fr&Names).
assert(Fee:FLOOKUP Yh(strlit "charge_gas")=Some([(strlit "amount",One)],(Yi guestFn_charge_gas,One)))by(vm_compute;reflexivity).
unfold lookup_code in L;rewrite(proj1 M),Fee in L;destruct(_&&_)%bool in L;[injection L as<- _<-|discriminate L].
destruct(YID(set_locals l(dec_clock s))done_ child rv Ev Call)as(G&Word).
split;[exact Names|split;[change(globals(Yl t)=globals s);now rewrite Fr|intros a A B;change(memory(Yl t)a=memory s a);rewrite Fr;exact(Word a A B)]].
Qed.
Lemma Yd8e {F}(s t:state 64 F)child fee bs tx msg fence first owns tab:mapped s ->YH child ->FLOOKUP(globals s)(strlit "ev")=Some(ValWord child) ->Yan s child 168 tab ->Yj s msg 152=Word tab ->YaT s bs tx msg fence first owns ->evaluate(Yd8L fee,s)=(None,t) ->YaT t bs tx msg fence first owns/\locals t=locals s/\globals t=globals s/\Yan t child 168 tab/\Yj t msg 152=Word tab.
Proof.
intros M Fr Ev(D&Cell)Slot G E;destruct(returning_delegation_fee s t child fee M Ev E)as(Names&Gl&W).
pose proof G as(hp&old&fresh&warm&H&Al&Hi&L1&L2&L3&L4&L5&_).
pose proof(evaluate_invariants _ _ _ _ E)as(Dom&_&Byte&_).
assert(Off:forall i,i<=200 ->w2n(child+n2w i)%w=w2n child+i)by(intros i I;rewrite Yq by(pose proof(proj1(proj2 Fr))as Cap;change(w2n child+280<=2965299200)in Cap;change(dimword 64)with 18446744073709551616;lia);reflexivity).
pose proof(proj1 Fr)as Floor;change(w2n hp<=scratchStart)in Hi.
assert(Prefix:forall a,w2n a+8<=w2n hp ->memory t a=memory s a)by(intros a Bound;apply W;intro Eq;apply(f_equal w2n)in Eq;rewrite Off in Eq by lia;lia).
split.
- refine(YHE s t bs tx msg fence first owns hp hp G H _ Al(conj(N.le_refl _)Hi) (f_equal(fun g=>FLOOKUP g(strlit "bs"))Gl) (f_equal(fun g=>FLOOKUP g(strlit "ts"))Gl)Dom Byte Prefix).
unfold Yo;rewrite Gl;exact H.
- split;[exact Names|split;[exact Gl|split]].
+split;[now rewrite Dom|unfold Yj;rewrite W;[exact Cell| |];intro Eq;apply(f_equal w2n)in Eq;rewrite !Off in Eq by lia;lia].
+unfold Yj;rewrite Prefix;[exact Slot|rewrite Yq by(pose proof(w2n_lt hp);lia);lia].
Qed.
End Qac7.
Module Qac8.
Import Base Classical.
Import words.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import Ast.
Import Qas Qh3 Qa3 QU Qae Qad Qiv Qaq Qb3 QfU Qdi QG QQ QN QT QJ Qaf Qab.
Open Scope N_scope.
Local Opaque evaluate Yh.
Lemma Yd8f {F}(s t:state 64 F)hp item key value ret base len:YaB s hp item ->mapped s ->Yo s hp ->w2n hp<=w2n Yz ->Ya s(strlit "t")(Yx item) ->Ya s(strlit "key")key ->Ya s(strlit "value")value ->88<=w2n base ->24<=len ->w2n base+len<=w2n hp ->
(forall b bytes,YZ item b bytes ->YV base len b bytes) ->evaluate(Yi guestFn_htab_set,s)=(Some(panSem.Return ret),t) ->forall a,YB base len a ->memory t a=memory s a.
Proof.
intros(Floor&Width&Stride&Content)M H Limit T K V Lo Size Hi Apart Run.
pose proof(Yhi _ _ _ _ _ _ Content Floor Stride(Yx item)88(or_introl(conj eq_refl eq_refl)))as(_&_&Table).
destruct Content as(Min&_&_&_&_&Shape).
assert(Cap:2<=YcX(table_arrays_at item))by(unfold YcX;nia).
assert(Outside:YnJ base len(Yx item)(array_keys(table_arrays_at item))
(array_nodes(table_arrays_at item))(array_order(table_arrays_at item))
(YcX(table_arrays_at item))(table_stride item)).
{ unfold YnJ;repeat split;apply Apart;unfold YZ,YJ8,YtA;auto 8. }
destruct Shape as[(Layout&Header&Empty)|(pos&next&Route&Range&Twice)].
- refine(Yblg s t(Yx item)_ _ _(n2w 0)
(Yau item)(table_stride item)_(n2w 1)hp key value ret base len
M H Table Limit Cap T K V _ Lo Size Hi Outside Run).
left;split;[exact Empty|split;[exact Header|split;[|split;[|exact Layout]]]];change(w2n(n2w 0:word 64))with 0||change(w2n(n2w 1:word 64))with 1;lia.
- refine(Yblg s t(Yx item)_ _ _ pos(Yau item)(table_stride item)_ next hp key value ret base len
M H Table Limit Cap T K V _ Lo Size Hi Outside Run).
right;split;[exact Width|split;[exact Route|lia]].
Qed.
End Qac8.
Module Qac9.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem.
Import Qac8 Q68 Qc0 QaA Qas QaW Qbq Qa9 Qf6 Qa3 Qiv Qdi QfU QBM Qaq Qae Qad QaH QWJ Qac QU QY QN QJ Qaf QQ QG.
Open Scope N_scope.
Local Opaque evaluate.
Theorem Yd8g {F}(s t:state 64 F)child tab key bs tx msg fence first owns hp base len:mapped s ->Ya s(strlit "daddr")key ->FLOOKUP(globals s)(strlit "ev")=Some(ValWord child) ->Yan s child 168 tab ->Yj s msg 152=Word tab ->YaT s bs tx msg fence first owns ->Yo s hp ->88<=w2n base ->24<=len ->w2n base+len<=w2n tab ->evaluate(delegated_warm,s)=(None,t) ->forall a,YB base len a ->memory t a=memory s a.
Proof.
intros M K Ev Frame Slot G H Low Length Below Run.
destruct(Yd8M s t child tab key M K Ev Frame Run)as(setter&last&rv&Input&Output&_&T&Key&V&SetRun).
destruct G as(h&old&fresh&warm&Ptr&A&Limit&Bs&Tx&Msg&Top&End&Bg&Tg&Block&Tr&Warm&Group&Unique&Bounds).
unfold Yo in Ptr,H;rewrite H in Ptr;injection Ptr as<-.
destruct(Ybn _ _ _ _ _ Warm(or_introl eq_refl))as(pre&item&post&Found&Row).
pose proof Row as((_&Field) &Width&Stride).
change(Yj s msg 152=Word(Yx item))in Field;rewrite Slot in Field;injection Field as Addr.
assert(InItem:List.In item((old++fresh)++warm)).
{ apply in_or_app;right;rewrite Found;apply in_or_app;right;left;reflexivity. }
pose proof(proj1(proj1 Group item InItem))as Ready.
assert(R:YaB setter hp item).
{ change(YaB(Yl setter)hp item);rewrite Input;exact Ready. }
assert(Ms:mapped setter).
{ change(mapped(Yl setter));rewrite Input;exact M. }
assert(P:Yo setter hp).
{ change(Yo(Yl setter)hp);rewrite Input;exact H. }
assert(LowTable:w2n tab+88<=w2n hp/\forall b len,YZ item b len ->w2n tab<=w2n b).
{ pose proof Ready as(B&W&S&Content).
pose proof(Yhi _ _ _ _ _ _ Content B S(Yx item)88(or_introl(conj eq_refl eq_refl)))as(_&_&EndTab).
rewrite Addr;split;[exact EndTab|].
destruct Content as(_&_&_&_&_&Shape).
assert(HasLayout:exists pos,YdI s(Yx item)
(array_keys(table_arrays_at item))(array_nodes(table_arrays_at item))(array_order(table_arrays_at item))pos(Yau item)(table_stride item)(YcX(table_arrays_at item))).
{ destruct Shape as[(Lay&_)|(pos&next& ((Lay&_) &_) &_)];eauto. }
destruct HasLayout as(pos& (B0&N0&O0) &K0&K1&_).
intros b width[(-> & ->)|[(-> & ->)|[(-> & ->)|(-> & ->)]]];lia. }
assert(Away:forall b bytes,YZ item b bytes ->YV base len b bytes).
{ intros b bytes Seg;left;pose proof(proj2 LowTable b bytes Seg);lia. }
intros a Cell;change(memory(Yl t)a=memory(Yl s)a);rewrite Output,<-Input.
exact(Yd8f setter last hp item key(n2w 1)rv base len R Ms P Limit
ltac:(now rewrite<-Addr)Key V Low Length ltac:(pose proof(proj1 LowTable);lia)Away SetRun a Cell).
Qed.
End Qac9.
Module QacA.
Import Base Classical.
Import words alignment.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import Parameters.
Import QG QT QN QJ QQ QbN Qbr Qaf QU Qai QbE Qmn Qkr QVy QY QaP QgO QjL Qc8 QL5 QgM QdR QV3 Qck.
Open Scope N_scope.
Local Opaque evaluate Yh.
Import finite_map.
Import panLang.
Import Qjw Qgg Qc6 Qdn Qjm Qad QZ Qae QWd Qaa Qda.
Import SourceSemantics.
Import QiT QAl Qvg QmJ QaK QcH QyE Qfw Qac Qaj Qav Qap QXk Qo9 QC0 Qrn QiV QdL Qe9.
Local Opaque guestAst.
Import Qab QdL QvC.
Import Qeg Qmi QNF QJ6 QyM Qbl QbY Qn3 QbX Qao QaF QXd Qb4 Qah Q5z Qjx QnZ FrameIterationWork QdG Qe2 Qdj Qac QbG QrE Qga.
Import QUh Q4Q QSW QaQ QbQ QaH Qae Qau QPP QrL QZ.
Import alignment.
Import QTo QTu QFj Qga QC0 Q2d Qfv.
Import lemmas.
Import asm.
Import panLang.
Import Qaad Qkr QbB Qam Qbj Qax Qao QcY QaY Qaw QMr Qof QiH.
Local Opaque guestAst Yh evaluate.
Import QgG QaN QPk Qac QZ8 Qt4 QCe Qbm Qa0 Qad Qae Qpm Qbb QdI Qabx QaH QcQ Qih Qbe Qak Qah.
Import QeW QWJ QaQ QcC QqE Qly QaB QhO QcY.
Definition warm_mark_args:list(exp 64):=[Ygp 168;Var Local(strlit "addr");Const(n2w 1)].
Definition warm_mark:=Call(Some(None,None))(strlit "htab_set")warm_mark_args.
Import Qc0 QgH QaA Qdy Qa3 QaW Qb3 Qaq QAI Q68 Qap Qac7 Qabx QWJ Qac9 QaY.
Theorem Yd8h {F}(copied last:state 64 F)child tab key bs tx msg fence first owns(before after:state 64 F->Prop):mapped copied ->YH child ->Ya copied(strlit "daddr")key ->FLOOKUP(globals copied)(strlit "ev")=Some(ValWord child) ->Yan copied child 168 tab ->Yj copied msg 152=Word tab ->YaT copied bs tx msg fence first owns ->owns bs 80 ->owns tx 72 ->owns fence(w2n first-w2n fence) ->w2n key+20<=dimword 64 ->
(forall a,Ycz key 20 a ->exists b len,owns b len/\YB b len a) ->
(forall s,memory s=memory copied ->globals s=globals copied ->memaddrs s=memaddrs copied ->be s=be copied ->before s) ->
(forall s t fee,mapped s ->FLOOKUP(globals s)(strlit "ev")=Some(ValWord child) ->YaT s bs tx msg fence first owns ->evaluate(Yd8L fee,s)=(None,t) ->before s ->before t) ->
(forall s t,mapped s ->Ya s(strlit "daddr")key ->FLOOKUP(globals s)(strlit "ev")=Some(ValWord child) ->Yan s child 168 tab ->Yj s msg 152=Word tab ->YaT s bs tx msg fence first owns ->evaluate(delegated_warm,s)=(None,t) ->before s ->after t) ->
(forall s,before s ->after s) ->evaluate(Ykt,copied)=(None,last) ->exists warmed fin,reached Ykt copied Yjm warmed/\evaluate(Yjm,warmed)=(None,fin) /\Yl last=Yl fin/\
Ya warmed(strlit "daddr")key/\YaT warmed bs tx msg fence first owns/\
after warmed.
Proof.
intros M Fr K Ev Slot Msg G Bs Tx Reg Fit Query KeepRead KeepFee KeepWarm Done Run;pose proof(reached_root Ykt copied)as At.
rewrite(proj1 cold_access_shape)in At,Run.
destruct(YBG _ _ _ _ _ _ _ _ _ At Run)as(vs&b&ls&rt&val&z&fin&Args&Look&_&Test&_&Site&Tail& ->).
cbn[extra.OPT_MMAP eval]in Args;rewrite K in Args;injection Args as<-.
assert(Fn:FLOOKUP Yh(strlit "is_warm_address")=Some([(strlit "addr",One)],(Yi guestFn_is_warm_address,One)))by(vm_compute;reflexivity).
unfold lookup_code in Look;rewrite(proj1 M),Fn in Look;destruct(_&&_)%bool in Look;[injection Look as<- <- <-|discriminate Look].
lazymatch type of Test with evaluate(_,?c)=_=>pose proof(Yd8J c z _(proj1 M)Test)as Data end.
lazymatch type of Tail with evaluate(_,?st)=_=>set(mid:=st)in*end.
pose proof(path_mapped _ _ _ _ M Site)as Mm.
pose proof(f_equal fst Data:memory mid=memory copied)as Mem;pose proof(f_equal snd Data:globals mid=globals copied)as Gl.
pose proof(evaluate_invariants _ _ _ _ Test)as(Dom&_&Byte&_).
assert(Km:Ya mid(strlit "daddr")key)by(unfold mid,YD7,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact K).
assert(Sm:Yan mid child 168 tab)by(split;[rewrite(Dom:memaddrs mid=memaddrs copied);exact(proj1 Slot)|unfold Yj;rewrite Mem;exact(proj2 Slot)]).
assert(Vm:Yj mid msg 152=Word tab)by(unfold Yj;rewrite Mem;exact Msg).
assert(Em:FLOOKUP(globals mid)(strlit "ev")=Some(ValWord child))by(now rewrite Gl).
pose proof G as(h&o&f&w&Ptr&Al&Hi&_).
assert(Gm:YaT mid bs tx msg fence first owns).
{ refine(YHE copied mid bs tx msg fence first owns h h G Ptr _ Al(conj(N.le_refl _)Hi) (f_equal(fun g=>FLOOKUP g(strlit "bs"))Gl) (f_equal(fun g=>FLOOKUP g(strlit "ts"))Gl)Dom Byte _).
- unfold Yo;now rewrite Gl.
- intros;now rewrite Mem. }
assert(Before:before mid)by(exact(KeepRead mid Mem Gl Dom Byte)).
rewrite(proj2 cold_access_shape)in Site,Tail;destruct(Ya3 _ _ _ _ Tail)as(warmed&Branch&End).
exists warmed,fin;split;[eapply reached_child;[exact Site|apply seq_right_run;exact Branch]|split;[exact End|split;[reflexivity|]]].
rewrite evaluate_eqn in Branch;cbn[evaluate_body]in Branch;destruct(eval mid warm_test)as[[[flag]| |]|]eqn:V;try discriminate Branch.
destruct(negb _)in Branch.
- destruct(Yd8e mid warmed child 100 bs tx msg fence first owns tab Mm Fr Em Sm Vm Gm Branch)as(Gw&Nm&_).
split;[unfold Ya;rewrite Nm;exact Km|split;[exact Gw|]].
exact(Done warmed(KeepFee mid warmed 100 Mm Em Gm Branch Before)).
- destruct(Ya3 _ _ _ _ Branch)as(paid&Fee&Warm).
destruct(Yd8e mid paid child 3000 bs tx msg fence first owns tab Mm Fr Em Sm Vm Gm Fee)as(Gp&Np&GpGl&Sp&Vp).
assert(Kp:Ya paid(strlit "daddr")key)by(unfold Ya;rewrite Np;exact Km).
destruct(Yd8N paid warmed child tab key bs tx msg fence first owns(YQ _ _ _ _ Fee Mm)Kp ltac:(now rewrite GpGl)Sp Vp Gp Bs Tx Reg Fit Query Warm)as(Nw&Gw&_).
split;[unfold Ya;rewrite Nw;exact Kp|split;[exact Gw|]].
assert(Mp:mapped paid)by(exact(YQ _ _ _ _ Fee Mm)).
assert(Ep:FLOOKUP(globals paid)(strlit "ev")=Some(ValWord child))by(now rewrite GpGl).
exact(KeepWarm paid warmed Mp Kp Ep Sp Vp Gp Warm(KeepFee mid paid 3000 Mm Em Gm Fee Before)).
Qed.
Theorem Yd8i {F}(copied last:state 64 F)child tab key bs tx msg fence first owns(observe:word 64->N->Prop):mapped copied ->YH child ->Ya copied(strlit "daddr")key ->FLOOKUP(globals copied)(strlit "ev")=Some(ValWord child) ->Yan copied child 168 tab ->Yj copied msg 152=Word tab ->YaT copied bs tx msg fence first owns ->owns bs 80 ->owns tx 72 ->owns fence(w2n first-w2n fence) ->w2n key+20<=dimword 64 ->
(forall a,Ycz key 20 a ->exists b len,owns b len/\YB b len a) ->
(forall b len,observe b len ->88<=w2n b/\24<=len/\w2n b+len<=w2n tab/\w2n b+len<=scratchStart) ->evaluate(Ykt,copied)=(None,last) ->exists warmed fin,reached Ykt copied Yjm warmed/\evaluate(Yjm,warmed)=(None,fin) /\Yl last=Yl fin/\
Ya warmed(strlit "daddr")key/\YaT warmed bs tx msg fence first owns/\
forall b len a,observe b len ->YB b len a ->memory warmed a=memory copied a.
Proof.
intros M Fr K Ev Slot Msg G Bs Tx Reg Fit Query Ranges Run.
set(P:=fun s:state 64 F=>forall b len a,observe b len ->YB b len a ->memory s a=memory copied a).
assert(FeeKeep:forall(u v:state 64 F)fee,mapped u ->FLOOKUP(globals u)(strlit "ev")=Some(ValWord child) ->evaluate(Yd8L fee,u)=(None,v) ->forall a,w2n a+8<=scratchStart ->memory v a=memory u a).
{ intros u v fee Mu Eu Fee a Low.
destruct(returning_delegation_fee u v child fee Mu Eu Fee)as(_&_&Keep).
pose proof(proj1 Fr)as Below.
pose proof(proj1(proj2 Fr))as Top;change scratchEnd with 2965299200 in Top.
apply Keep;intro Eq;apply(f_equal w2n)in Eq;rewrite Yq in Eq by(change(dimword 64)with 18446744073709551616;lia);lia. }
refine(Yd8h copied last child tab key bs tx msg fence first owns P P
M Fr K Ev Slot Msg G Bs Tx Reg Fit Query _ _ _(fun _ H=>H)Run).
- intros s Mem _ _ _ b len a _ _;now rewrite Mem.
- intros u v n Mu Eu _ Charge Before b len a Seen Cell.
specialize(Ranges b len Seen)as(_&_&_&Limit).
rewrite(FeeKeep u v n Mu Eu Charge a ltac:(destruct Cell;lia));exact(Before b len a Seen Cell).
- intros u v Mu Ku Eu Su Vu Gu Heat Before b len a Seen Cell.
specialize(Ranges b len Seen)as(L&Size&Below&Limit).
pose proof Gu as(hp&os&fs&ws&Ptr&_).
rewrite(Yd8g u v child tab key bs tx msg fence first owns hp b len
Mu Ku Eu Su Vu Gu Ptr L Size Below Heat a Cell);exact(Before b len a Seen Cell).
Qed.
Theorem Yd8j {F}(copied last:state 64 F)child tab key bs tx msg fence first owns:mapped copied ->YH child ->Ya copied(strlit "daddr")key ->FLOOKUP(globals copied)(strlit "ev")=Some(ValWord child) ->Yan copied child 168 tab ->Yj copied msg 152=Word tab ->YaT copied bs tx msg fence first owns ->owns bs 80 ->owns tx 72 ->owns fence(w2n first-w2n fence) ->w2n key+20<=dimword 64 ->
(forall a,Ycz key 20 a ->exists b len,owns b len/\YB b len a) ->evaluate(Ykt,copied)=(None,last) ->exists warmed fin,reached Ykt copied Yjm warmed/\evaluate(Yjm,warmed)=(None,fin) /\Yl last=Yl fin/\
Ya warmed(strlit "daddr")key/\YaT warmed bs tx msg fence first owns.
Proof.
intros M Fr K Ev Slot Msg G Bs Tx Reg Fit Query Run.
destruct(Yd8i copied last child tab key bs tx msg fence first owns(fun _ _=>False)M Fr K Ev Slot Msg G Bs Tx Reg Fit Query ltac:(intros;contradiction)Run)as(warmed&fin&At&End&Frame&Name&Tables&_).
exists warmed,fin;exact(conj At(conj End(conj Frame(conj Name Tables)))).
Qed.
End QacA.
Module QacB.
Import Base Classical.
Import words alignment.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import Parameters.
Import QG QT QN QJ QQ QbN Qbr Qaf QU Qai QbE Qmn Qkr QVy QY QaP QgO QjL Qc8 QL5 QgM QdR QV3 Qck.
Open Scope N_scope.
Local Opaque evaluate Yh.
Import finite_map.
Import panLang.
Import Qjw Qgg Qc6 Qdn Qjm Qad QZ Qae QWd Qaa Qda.
Import SourceSemantics.
Import QiT QAl Qvg QmJ QaK QcH QyE Qfw Qac Qaj Qav Qap QXk Qo9 QC0 Qrn QiV QdL Qe9.
Local Opaque guestAst.
Import Qab QdL QvC.
Import Qeg Qmi QNF QJ6 QyM Qbl QbY Qn3 QbX Qao QaF QXd Qb4 Qah Q5z Qjx QnZ FrameIterationWork QdG Qe2 Qdj Qac QbG QrE Qga.
Import QUh Q4Q QSW QaQ QbQ QaH Qae Qau QPP QrL QZ.
Import alignment.
Import QTo QTu QFj Qga QC0 Q2d Qfv.
Import lemmas.
Import asm.
Import panLang.
Import Qaad Qkr QbB Qam Qbj Qax Qao QcY QaY Qaw QMr Qof QiH.
Local Opaque guestAst Yh evaluate.
Import QgG QaN QPk Qac QZ8 Qt4 QCe Qbm Qa0 Qad Qae Qpm Qbb QdI Qaby Qac0 Qabt Qnm QwG Qabz QbF Qc0 Qac1 Qjz QKN QaB QbJ.
Definition Yd8k {F}(gate after end_arm:state 64 F)(raised:bool)(rv:v 64):Prop:=if raised then end_arm=after else reached Yfl gate YfD end_arm/\evaluate(YfD,end_arm)=(Some(panSem.Return rv),after).
Lemma Yd8l {F}(gate after:state 64 F)raised rv:code gate=Yh ->evaluate(Yfl,gate)=(Ydy raised rv,after) ->
(raised=false/\Yd8k gate after gate false rv) \/exists end_arm,reached Yfl gate Yd8H gate/\evaluate(Yd8H,gate)=(delegation_outcome(if raised then Some rv else None),end_arm) /\Yd8k gate after end_arm raised rv.
Proof.
intros C Run;pose proof(reached_root Yfl gate)as At.
destruct raised.
- destruct(Yd8S _ _ _ _ rv At C Run)as(Site&E);right;exists after;exact(conj Site(conj E eq_refl)).
- rewrite delegation_tail_shape in Run,At.
destruct(YaD(If Yd8I Yd8H panLang.Skip)YfD gate after rv eq_refl Run)as(u&Test&End).
assert(Next:reached Yfl gate YfD u)by(eapply reached_child;[exact At|apply seq_right_run;exact Test]).
destruct(Yqs _ _ _ _ Test)as[(w&Val&Nz&Body)| ->];[right|left;exact(conj eq_refl(conj Next End))].
exists u;split;[|exact(conj Body(conj Next End))];eapply reached_child;[eapply reached_child;[exact At|apply seq_left_run]|].
pose proof(branch_run Yd8I Yd8H Skip gate w Val)as Edge;destruct(bool_decide(w=n2w 0))eqn:Z;[apply bool_decide_spec in Z;contradiction|exact Edge].
Qed.
Theorem YHv {F}(gate after:state 64 F)raised rv bs tx msg fence first owns:mapped gate ->YaT gate bs tx msg fence first owns ->evaluate(Yfl,gate)=(Ydy raised rv,after) ->
(raised=false/\Yd8k gate after gate false rv) \/exists end_arm hp stop copied last,reached Yfl gate Ykt copied/\
evaluate(Ykt,copied)=(delegation_outcome(if raised then Some rv else None),last) /\
Yl end_arm=Yl last/\Ya copied(strlit "daddr")hp/\(aligned 3 hp/\w2n hp+24<=w2n stop/\Yd8T gate copied hp stop) /\
YaT copied bs tx msg fence first(Yah owns hp stop) /\Yd8k gate after end_arm raised rv.
Proof.
intros M G Run;destruct(Yd8l gate after raised rv(proj1 M)Run)as[Skip|(end_arm&At&Arm&Exit)];[now left|right].
destruct(Yd8U gate end_arm(if raised then Some rv else None)bs tx msg fence first owns M G Arm)as(hp&stop&copied&last&Site&Tail&Frames&Key&Fit&Group).
exists end_arm,hp,stop,copied,last;exact(conj(Yn _ _ _ _ _ _ At Site)(conj Tail(conj Frames(conj Key(conj Fit(conj Group Exit)))))).
Qed.
End QacB.
Module QacC.
Import Base Classical.
Import words alignment.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import Parameters.
Import QG QT QN QJ QQ QbN Qbr Qaf QU Qai QbE Qmn Qkr QVy QY QaP QgO QjL Qc8 QL5 QgM QdR QV3 Qck.
Open Scope N_scope.
Local Opaque evaluate Yh.
Import finite_map.
Import panLang.
Import Qjw Qgg Qc6 Qdn Qjm Qad QZ Qae QWd Qaa Qda.
Import SourceSemantics.
Import QiT QAl Qvg QmJ QaK QcH QyE Qfw Qac Qaj Qav Qap QXk Qo9 QC0 Qrn QiV QdL Qe9.
Local Opaque guestAst.
Import Qab QdL QvC.
Import Qeg Qmi QNF QJ6 QyM Qbl QbY Qn3 QbX Qao QaF QXd Qb4 Qah Q5z Qjx QnZ FrameIterationWork QdG Qe2 Qdj Qac QbG QrE Qga.
Import QUh Q4Q QSW QaQ QbQ QaH Qae Qau QPP QrL QZ.
Import alignment.
Import QTo QTu QFj Qga QC0 Q2d Qfv.
Import lemmas.
Import asm.
Import panLang.
Import Qaad Qkr QbB Qam Qbj Qax Qao QcY QaY Qaw QMr Qof QiH.
Local Opaque guestAst Yh evaluate.
Import QgG QaN QPk Qac QZ8 Qt4 QCe Qbm Qa0 Qad Qae Qpm Qbb QdI Qabx QaH QcQ Qih Qbe Qak Qah.
Import QWJ QWG Qa9c QaMe Qkx Qnm QqJ Qabt Qabz QGi.
Lemma Yd8m {F}(s t:state 64 F)f name arg w body tag err:FLOOKUP(code s)f=Some([(name,One)],(body,One)) ->eval s arg=Some(ValWord w) ->evaluate(Y4F f arg,s)=(Some(Exception tag err),t) ->exists last,evaluate(body,unary_entry s name w)=(Some(Exception tag err),last) /\Yy t=Yy last.
Proof.
intros Fn A E;rewrite evaluate_eqn in E;cbn[Y4F evaluate_body extra.OPT_MMAP]in E;rewrite A in E;cbn[option.OPTION_BIND Basics.compose]in E.
unfold lookup_code in E;rewrite Fn in E;destruct(_&&_)%bool in E;[|discriminate].
destruct(clock s=?0)in E;[discriminate|];rewrite fix_clock_evaluate in E.
destruct(evaluate(body,_))as[[r|]last]eqn:B;[destruct r|];try discriminate E.
- destruct(negb _)in E;discriminate E.
- injection E as -> -> <-;exists last;split;reflexivity.
Qed.
Lemma Yd8n {F}(s t:state 64 F)n err:code s=Yh ->evaluate(Yd8L n,s)=(Some(Exception(strlit "EvmErr")err),t) ->Yy t=Yy s.
Proof.
intros C E;assert(Fn:FLOOKUP(code s)(strlit "charge_gas")=Some([(strlit "amount",One)],(Yi guestFn_charge_gas,One)))by(rewrite C;exact(gas_fee_lookup false)).
destruct(Yd8m s t(strlit "charge_gas")(strlit "amount")(Const(n2w n))(n2w n)(Yi guestFn_charge_gas)_ err Fn eq_refl E)as(z&Call& ->).
exact(YbND(unary_entry s(strlit "amount")(n2w n))z _ _ C Call).
Qed.
Lemma Yd8o {F}(copied last:state 64 F)err:code copied=Yh ->evaluate(Ykt,copied)=(Some(Exception(strlit "EvmErr")err),last) ->Yy last=Yy copied.
Proof.
intros C Run;rewrite(proj1 cold_access_shape)in Run.
destruct(Yd81 _ _ _ _ _ _ _ _ _ _ C(YhT(strlit "is_warm_address")eq_refl) (reached_root _ copied)Run)as(vs&b&ls&rt&v&z&fin&Args&Look&_&Test&_&Tail&Exit).
assert(Fn:FLOOKUP Yh(strlit "is_warm_address")=Some([(strlit "addr",One)],(Yi guestFn_is_warm_address,One)))by(vm_compute;reflexivity).
pose proof(Yaj _ _ _ _ _ _ _ _ _ C Fn Look)as ->.
lazymatch type of Test with evaluate(_,?c)=_=>pose proof(Yd8J c z _ C Test)as Data end.
lazymatch type of Tail with evaluate(_,?st)=_=>set(mid:=st)in*end.
assert(Cm:code mid=Yh)by(change(code z=Yh);rewrite(evaluate_code_invariant _ _ _ _ Test);exact C).
rewrite(proj2 cold_access_shape)in Tail.
pose proof(YcMv _ _ mid fin err Cm(Yd8P Yjm eq_refl)Tail)as Branch.
rewrite evaluate_eqn in Branch;cbn[evaluate_body]in Branch;destruct(eval mid warm_test)as[[[w]| |]|]eqn:G;try discriminate Branch.
assert(Same:Yy fin=Yy mid).
{ destruct(negb _)in Branch;[apply(Yd8n mid fin 100 err Cm Branch)|].
apply(Yd8n mid fin 3000 err Cm);apply(YcMv _ _ mid fin err Cm(Yd8P delegated_warm eq_refl)Branch). }
change(Yy(Yl last)=Yy copied);rewrite Exit;change(Yy fin=Yy copied);rewrite Same;exact Data.
Qed.
End QacC.
Module Q5P.
Import Base Classical.
Import words alignment.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import Parameters.
Import QG QT QN QJ QQ QbN Qbr Qaf QU Qai QbE Qmn Qkr QVy QY QaP QgO QjL Qc8 QL5 QgM QdR QV3 Qck.
Open Scope N_scope.
Local Opaque evaluate Yh.
Import finite_map.
Import panLang.
Import Qjw Qgg Qc6 Qdn Qjm Qad QZ Qae QWd Qaa Qda.
Import SourceSemantics.
Import QiT QAl Qvg QmJ QaK QcH QyE Qfw Qac Qaj Qav Qap QXk Qo9 QC0 Qrn QiV QdL Qe9.
Local Opaque guestAst.
Import Qab QdL QvC.
Import Qeg Qmi QNF QJ6 QyM Qbl QbY Qn3 QbX Qao QaF QXd Qb4 Qah Q5z Qjx QnZ FrameIterationWork QdG Qe2 Qdj Qac QbG QrE Qga.
Import QUh Q4Q QSW QaQ QbQ QaH Qae Qau QPP QrL QZ.
Import alignment.
Import QTo QTu QFj Qga QC0 Q2d Qfv.
Import lemmas.
Import asm.
Import panLang.
Import Qaad Qkr QbB Qam Qbj Qax Qao QcY QaY Qaw QMr Qof QiH.
Local Opaque guestAst Yh evaluate.
Import QgG QaN QPk Qac QZ8 Qt4 QCe Qbm Qa0 Qad Qae Qpm Qbb QdI Qaby Qac0 Qabt Qnm QwG Qabz QbF Qc0 Qac1 Qjz QKN QaB QbJ QacB QAI QacC.
Lemma YAY {F}(s:state 64 F)bs tx msg fence first(big small:word 64->N->Prop):
(forall b n,small b n ->big b n) ->YaT s bs tx msg fence first big ->YaT s bs tx msg fence first small.
Proof.
intros Sub(hp&old&fresh&warm&H&Al&Hi&L1&L2&L3&L4&L5&Bs&Ts&B&T&W& (G&Pair) &Unique&Bounds).
exists hp,old,fresh,warm;repeat first[split;[assumption|]|assumption].
split.
- split;[|exact Pair];intros r I;destruct(G r I)as(Ready&Apart);split;[exact Ready|intros b n c k Sg Seg;exact(Apart _ _ _ _(Sub _ _ Sg)Seg)].
- split;[exact Unique|intros b n O;exact(Bounds b n(Sub _ _ O))].
Qed.
Theorem Yd8p {F}(gate after:state 64 F)rv bs tx msg fence first owns:mapped gate ->YaT gate bs tx msg fence first owns ->evaluate(Yfl,gate)=(Some(Exception(strlit "EvmErr")rv),after) ->YaT after bs tx msg fence first owns.
Proof.
intros M G Run.
destruct(YHv gate after true rv bs tx msg fence first owns M G Run)as[(Bad&_)|(end_arm&hp&stop&copied&last&Site&Tail&Exit&Key&Room&Group&Same)];[discriminate|].
change(end_arm=after)in Same;subst end_arm.
pose proof(Yd8o copied last rv(proj1(path_mapped _ _ _ _ M Site))Tail)as Data.
pose proof(f_equal snd Data:globals last=globals copied)as Gl.
pose proof(evaluate_invariants _ _ _ _ Tail)as(Dom&_&Byte&_).
pose proof Group as(h&old&fresh&warm&Ptr&Al&Hi&_).
assert(Fin:YaT last bs tx msg fence first(Yah owns hp stop)).
{ refine(YHE copied last bs tx msg fence first _ h h Group Ptr _ Al(conj(N.le_refl _)Hi) (f_equal(fun g=>FLOOKUP g(strlit "bs"))Gl) (f_equal(fun g=>FLOOKUP g(strlit "ts"))Gl)Dom Byte _).
- unfold Yo;rewrite Gl;exact Ptr.
- intros;now rewrite(f_equal fst Data:memory last=memory copied). }
change(YaT(Yl after)bs tx msg fence first owns);rewrite Exit.
exact(YAY last bs tx msg fence first _ owns(fun b n O=>or_introl O)Fin).
Qed.
End Q5P.
Module QacD.
Import QcK Qbd.
Import alignment.
Import Qbs QbQ Qaz QaV Qgs Qai QfD QZ Qha Qg3.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ Qaf QaN Qeu Qag QcG Qe6 Qfk Qc1 Qdq QbN Qbr QdJ QU QaS Qdx Qc4 ProtectedGlobal Qbv Qck Qax.
Open Scope N_scope.
Import Parameters.
Import Qa7 Qbi Qf3 QbC QbE QfC Qay Qam QaZ Qah Qak QQ Qaa Qbz QaT Qda Qfy Qf2 Qdg QeG Qbw QaX QG Qa4 Qae Qad Qao QbL.
Import SourceSemantics.
Import Qab Qaj QcU QeB Qbd QbQ Qd4 QaQ QaH Qdn QZ Qbj QG Qc6 QdQ QeK QcC.
Local Opaque guestAst Yh.
Import Qem.
Import lemmas.
Import Qav QY QU Qaw Qak QZ Qdl Qc9 QcE QfB QaT Qbi QeL QbC Qft Qf8 QdS Qgb Qbj Qab Qam QcV Qah Qhb Qgm Qg6 Qge Qhj QfY Qhl Qg0 Qhn Qhg Qg4 Qho Qhf QgD QgL QeV QfW QgW Qan Qhu Qhw QaM Qhk Qhq Qcn QhE QhA QhB Qgi QaB QhG Qhx QcO Qg9 QdK Qay QhJ Qht Qg7 QgX QgY Qbp Qcf Qd9 Qbz Qfj Qau Qag QhM QbW QeC Qhp Qgz QbT QhY Qb2 QhR Qd7 Qhh QhV Qhc QhX QhZ QhP QeR Qfx Qcq QhL Qdw Qdp Qex Qac Qaz QfA Qff Qa9 Qas Qb7 QeS Qev Qf0 QaD QbA QaW Qdc Qdy Qa3.
Lemma tx_row_compatible r:List.In r tx_rows ->YOe r.
Proof. cbn[tx_rows List.In];intros H;repeat destruct H as[<-|H];try contradiction;unfold YOe,YkF;cbn[record_key_size record_stride];intuition(vm_compute;congruence). Qed.
Import QGa Qcm Qbq QCB QbF Qa9 Qb1 QaA Qc0 Qaq.
Lemma Yd8q {F}(s t:state 64 F)bs tx msg fence first(owns:word 64->N->Prop)hp stop offsets:
(forall i,List.In i offsets ->i<=168/\i<>152/\i<>160) ->owns fence(w2n first-w2n fence) ->YaT s bs tx msg fence first owns ->Yo s hp ->Yo t stop ->aligned 3 stop ->w2n hp<=w2n stop<=w2n Yz ->FLOOKUP(globals t)(strlit "bs")=FLOOKUP(globals s)(strlit "bs") ->FLOOKUP(globals t)(strlit "ts")=FLOOKUP(globals s)(strlit "ts") ->memaddrs t=memaddrs s ->be t=be s ->(forall a,w2n a+8<=w2n hp ->(forall off,List.In off offsets ->a<>(msg+n2w off)%w) ->memory t a=memory s a) ->YaT t bs tx msg fence first owns.
Proof.
intros Fields Region(h&old&fresh&warm&H&Ah&Hi&BsFit&TxFit&Floor&Top&First&Bs&Ts&Block&Tx&Warm&Gr&Unique&Bounds)Ptr Stop Al Span BG TG Dom Byte Keep.
unfold Yo in H;rewrite Ptr in H;injection H as<-.
assert(Off:forall i,i<=168 ->w2n(msg+n2w i)%w=w2n msg+i)by(intros;rewrite Yq by(pose proof(w2n_lt hp);lia);reflexivity).
assert(Range:forall i,List.In i offsets ->i<=168)by(intros i I;exact(proj1(Fields i I))).
assert(Before:forall a,w2n a+8<=w2n msg ->memory t a=memory s a).
{ intros a L;apply Keep;[lia|intros i J Eq;apply(f_equal w2n)in Eq;rewrite Off in Eq by exact(Range i J);lia]. }
exists stop,old,fresh,warm;split;[exact Stop|split;[exact Al|split;[lia|split;[exact BsFit|split;[exact TxFit|split;[exact Floor|split;[exact Top|split;[lia|]]]]]]]].
split;[rewrite BG;exact Bs|split;[rewrite TG;exact Ts|]].
split.
- apply(transfer_table_bindings s t bs _ _ 80 ltac:(pose proof(w2n_lt hp);lia));[|split;[exact Dom|intros x[L E];apply Before;lia]|exact Block].
intros row I;apply in_app_or in I as[I|[<-|[]]];[exact(YiG _ _ block_rows_checked _ I)|reflexivity].
- split.
+apply(transfer_table_bindings s t tx _ _ 72 ltac:(pose proof(w2n_lt hp);lia));[|split;[exact Dom|intros x[L E];apply Before;lia]|exact Tx].
intros row I;unfold tx_rows in I;cbn[List.In]in I;repeat destruct I as[<-|I];try contradiction;reflexivity|| (vm_compute;discriminate).
+split.
*assert(Move:forall row item,List.In row message_access_rows ->YaR s msg row item ->YaR t msg row item).
{ intros row item[<-|[<-|[]]] ((D&Word) &Len&Str);split;try exact(conj Len Str);split;try(now rewrite Dom);unfold Yj;rewrite Keep;try exact Word.
all:cbn[record_offset];try(rewrite Off by lia;lia);intros i J Eq;apply(f_equal w2n)in Eq;specialize(Fields i J);rewrite !Off in Eq by lia;lia. }
clear -Warm Move;induction Warm as[|row item more tail R Rs IH];[constructor|constructor;[apply Move;[now left|exact R]|apply IH;intros;apply Move;[now right|assumption]]].
*split;[|split;[exact Unique|intros b len O;specialize(Bounds b len O);lia]].
apply(Yxd s t hp stop _ _ Gr(proj1 Span)Dom Byte);intros r b len a I Seg[Low End].
destruct(proj1 Gr r I)as(Ready&Apart);pose proof(Yde s hp r b len Ready Seg)as(_&Bound).
apply Keep;[lia|intros i J Eq;specialize(Apart fence(w2n first-w2n fence)b len Region Seg);unfold YV in Apart;apply(f_equal w2n)in Eq;rewrite Off in Eq by exact(Range i J);pose proof(Range i J);lia].
Qed.
Lemma Yd8r {F}(s t:state 64 F)bs tx msg fence first(owns:word 64->N->Prop)hp stop:owns fence(w2n first-w2n fence) ->YaT s bs tx msg fence first owns ->Yo s hp ->Yo t stop ->aligned 3 stop ->w2n hp<=w2n stop<=w2n Yz ->FLOOKUP(globals t)(strlit "bs")=FLOOKUP(globals s)(strlit "bs") ->FLOOKUP(globals t)(strlit "ts")=FLOOKUP(globals s)(strlit "ts") ->memaddrs t=memaddrs s ->be t=be s ->(forall a,w2n a+8<=w2n hp ->(forall off,List.In off[104;112;120;168] ->a<>(msg+n2w off)%w) ->memory t a=memory s a) ->YaT t bs tx msg fence first owns.
Proof. apply(Yd8q s t bs tx msg fence first owns hp stop[104;112;120;168]);intros i[<-|[<-|[<-|[<-|[]]]]];lia. Qed.
End QacD.
Module QacE.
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
Import Qvz QBW QbU Qfe QwF.
Open Scope N_scope.
Import Qd5 Qsk Qx3 Qak QY QN QT QU QbZ Qbk Qat QaC.
Import QG3 Qvz FrameIterationWork Qeh Qfe.
Import QcZ Qto QcY Qa5 Qa8 QCo QCp Qba QFH QGK Qju Qyi QJ QiD.
Import Qa2 ProtectedGlobal Qde QGD QGh Qf9.
Import Qf5 Qd2 Qi1 Qjo QbV Qbl QQ QGW QnO QbD QZ QIN QzM QxC QdG Qe5 QaJ Qah Qac QbG Qui QqB.
Local Opaque evaluate.
Import QcP Qq5 QaK Qb4 Qay QdM Qbf Qaf QG.
Import SourceSemantics.
Import Qaj Qam Qag Qcc Qbt QbX Qbu Qao QaU Qct Qw2 Qq5 QbG QcP QD5 QnJ QjM QbC QgP QJm QcZ Qab QNd QWG Qdd QaA5 QgI Q89 QdN QA0 Qbe QcD QaA3 Qbn Qap QaG QaL Qn3 Qdj QbY QhO QQB QaA8 QjO Qax Qbj QaO Qbw QZ Qmy QaA9.
Import asm.
Import panLang.
Import Qga Q1p QVq.
Import Parameters.
Import QoM QBc QrE Qt4 Qaa QJs QJx QQv Qbv QwY Qzv QbG QjC Qaj Qav.
Import SourceSemantics Parameters.
Import QaEr Quf QKd QqG QCM QNJ QNZ QtK QQ7 QaEu QaP QaEv QaEw QaF Qjx Qi0 QaMv Qbl Qabw.
Import asm.
Import QKN QbJ QaB.
Import panLang.
Import QWJ QCe QZ8 QiH Qac6 QacD Qae Qc0 Qad Qa2 Qab QK5 Q6W Qap.
Lemma delegated_result_away {F}(en:state 64 F)ev msg addr initial:mapped en ->FLOOKUP(globals en)(strlit "ev")=Some(ValWord ev) ->YdT ev ->Yj en ev 112=panSem.Word msg ->(forall i,List.In i[104;112;120;168] ->addr<>(msg+n2w i)%w) ->(forall i,i<=192 ->addr<>(ev+n2w i)%w) ->Yd0 YaI en(YmB addr initial)Yoa.
Proof.
intros M Ev Cells V Away Below.
refine(Yyp _ _ _(Yw5 addr initial)Y1g _ _ _ _ delegated_stores_checked).
- intros p H s o z Visit Val E Good;unfold Y1g in H;apply Bool.orb_true_iff in H as[Pure|Direct].
+exact(Yw5 _ _ _ _(Ydq _(@Yhb _)p Pure s z o(YP _ _(proj1 M)_ _ Visit)E)Val).
+destruct p;try discriminate Direct;unfold YmB in*;rewrite(Yd8G en s z ev msg addr _ _ o M Ev Cells V Away Below Visit Direct E);exact Val.
- intros p f args Bad;discriminate Bad.
Qed.
Example delegated_tail_keys:forallb(fun k=>call_global_check k(preserves_key k 0)Yoa)(map strlit["bs";"ts";"heap_ptr"])=true.
Proof. vm_compute;reflexivity. Qed.
Theorem Yd8s {F}(en s t:state 64 F)child bs tx msg fence first owns:mapped en ->FLOOKUP(globals en)(strlit "ev")=Some(ValWord child) ->YdT child ->YH child ->Yj en child 112=Word msg ->reached YaI en Yoa s ->owns fence(w2n first-w2n fence) ->YaT s bs tx msg fence first owns ->evaluate(Yoa,s)=(None,t) ->YaT t bs tx msg fence first owns.
Proof.
intros M Ev Cells Fr Link At Reg G Run;pose proof G as(hp&old&fresh&warm&Ptr&Al&Hi&_).
assert(Keys:forall k,List.In k(map strlit["bs";"ts";"heap_ptr"]) ->FLOOKUP(globals t)k=FLOOKUP(globals s)k).
{ intros k In;pose proof delegated_tail_keys as Checks;rewrite forallb_forall in Checks;specialize(Checks k In).
exact(YbI k _(Ybx k 0)Yoa Checks s t _(YP _ _(proj1 M)_ _ At)Run). }
pose proof(evaluate_invariants _ _ _ _ Run)as(Dom&_&Byte&_).
refine(Yd8r s t bs tx msg fence first owns hp hp Reg G Ptr _ Al(conj(N.le_refl _)Hi) (Keys _ ltac:(now left)) (Keys _ ltac:(right;now left))Dom Byte _).
- unfold Yo;rewrite Keys by(cbn;tauto);exact Ptr.
- intros a Fit Away.
assert(Below:forall i,i<=192 ->a<>(child+n2w i)%w).
{ intros i I Eq;apply(f_equal w2n)in Eq;rewrite Yq in Eq by(pose proof(proj1 Cells);lia);pose proof(proj1 Fr);change(w2n hp<=scratchStart)in Hi;lia. }
exact(delegated_result_away en child msg a(memory s a)M Ev Cells Link Away Below s _ t At eq_refl Run Logic.I).
Qed.
End QacE.
Module QacF.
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
Import Qaf FrameIterationWork Qba.
Import QyB Qai QxU QbE Qcw.
Definition Yd8t(p:prog 64):=match p with panLang.Call _ f _|DecCall _ _ f _ _=>bool_decide(f=strlit "compute_jumpdests")|_=>false end.
Example bitmap_no_arena_writer:forallb(YaG Yd8t Yl4)(functions guestAst)=true.
Proof. vm_compute;reflexivity. Qed.
Example bitmap_no_initializer:forallb(YaG Yd8t Yjn)(functions guestAst)=true.
Proof. vm_compute;reflexivity. Qed.
Theorem Yd8u {F}(start s:state 64 F)p args lower:mapped start ->base_addr start=n2w sourceBase ->YD QG.entry_call start lower ->YC QG.entry_call start lower ->YN p(strlit "compute_jumpdests")args ->reached QG.entry_call start p s ->lower<=clock s ->Y8 s.
Proof.
intros M B U P Site At Time;apply(YkO Yd8t start s p lower bitmap_no_arena_writer bitmap_no_initializer);try assumption.
- reflexivity.
- reflexivity.
- vm_compute;reflexivity.
- destruct tag;reflexivity.
- intros;reflexivity.
- destruct p;cbn[YN]in Site;try contradiction;destruct Site as[->_];reflexivity.
Qed.
End QacF.
Module QacG.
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
Import Qvz QBW QbU Qfe QwF.
Open Scope N_scope.
Import Qd5 Qsk Qx3 Qak QY QN QT QU QbZ Qbk Qat QaC.
Import QG3 Qvz FrameIterationWork Qeh Qfe.
Import QcZ Qto QcY Qa5 Qa8 QCo QCp Qba QFH QGK Qju Qyi QJ QiD.
Import Qa2 ProtectedGlobal Qde QGD QGh Qf9.
Import Qf5 Qd2 Qi1 Qjo QbV Qbl QQ QGW QnO QbD QZ QIN QzM QxC QdG Qe5 QaJ Qah Qac QbG Qui QqB.
Local Opaque evaluate.
Import QcP Qq5 QaK Qb4 Qay QdM Qbf Qaf QG.
Import SourceSemantics.
Import Qaj Qam Qag Qcc Qbt QbX Qbu Qao QaU Qct Qw2 Qq5 QbG QcP QD5 QnJ QjM QbC QgP QJm QcZ Qab QNd QWG Qdd QaA5 QgI Q89 QdN QA0 Qbe QcD QaA3 Qbn Qap QaG QaL Qn3 Qdj QbY QhO QQB QaA8 QjO Qax Qbj QaO Qbw QZ Qmy QaA9.
Import asm.
Import panLang.
Import Qga Q1p QVq.
Import Parameters.
Import QoM QBc QrE Qt4 Qaa QJs QJx QQv Qbv QwY Qzv QbG QjC Qaj Qav.
Import SourceSemantics Parameters.
Import QaEr Quf QKd QqG QCM QNJ QNZ QtK QQ7 QaEu QaP QaEv QaEw QaF Qjx Qi0 QaMv Qbl Qabw.
Import asm.
Import QKN QbJ QaB.
Import panLang.
Import QWJ QCe QZ8 QiH Qac6 QacD Qae Qc0 Qad Qa2 Qab QK5 Q6W Qap QacF QaEx QaAa Qkx Qai QQ Qaw Qa5t Qi0 QaV QacE.
Lemma bitmap_keeps_heap_word {F}(start s:state 64 F)lower addr:mapped start ->base_addr start=n2w sourceBase ->YD QG.entry_call start lower ->YC QG.entry_call start lower ->reached QG.entry_call start YfD s ->lower<=clock(snd(evaluate(YfD,s))) ->w2n addr<scratchStart ->forall initial site args,YN site(strlit "compute_jumpdests")args ->YcF YfD s(YmB addr initial)site(strlit "compute_jumpdests")args.
Proof.
intros M B U P Root Time Low initial site args Here u b ls rt r t At Prior Enter Run Flow.
pose proof(Yn _ _ _ _ _ _ Root At)as Site;pose proof(path_mapped _ _ _ _ M Site)as Mu.
pose proof(YaO _ _ _ _ At)as Cut;destruct(evaluate(site,u))as[res final]eqn:E in Cut;cbn[snd]in Cut;pose proof(evaluate_clock _ _ _ _ E)as Clock.
destruct(Yd8u start u site args lower M B U P Here Site ltac:(lia))as(hp&fp&sp& (_&Fp&Sp) &_&_&Floor&Order&_).
destruct r as[[| | | |v|tag x|evt]|];try contradiction.
2:{ change(tag=strlit "EvmErr")in Flow;subst tag;destruct Enter as(vs&_&Look&_);rewrite(proj1 Mu)in Look.
exfalso;exact(Ynd 6 _ bitmap_no_error _ _ _ _ Look(set_locals ls(dec_clock u))t x(proj1 Mu)Run). }
destruct(YbUw u t args b ls rt v Mu Enter Run)as(len& -> &Len&Fit).
destruct(Y2X(set_locals ls(dec_clock u))t len fp sp v(proj1 Mu)Len Fit Fp Sp Order Run)as(bm&_&Lo&_&_&Keep);unfold YmB in*;rewrite Keep;[exact Prior|left;lia].
Qed.
Example dispatch_tail_keys:forallb(fun k=>call_global_check k(preserves_key k 6)YfD)(map strlit["bs";"ts";"heap_ptr"])=true.
Proof. vm_compute;reflexivity. Qed.
Theorem Yd8v {F}(start en s t:state 64 F)lower child bs tx msg fence first owns rv:mapped start ->base_addr start=n2w sourceBase ->YD QG.entry_call start lower ->YC QG.entry_call start lower ->reached QG.entry_call start YaI en ->FLOOKUP(globals en)(strlit "ev")=Some(ValWord child) ->YdT child ->YH child ->Yj en child 112=Word msg ->reached YaI en YfD s ->owns fence(w2n first-w2n fence) ->YaT s bs tx msg fence first owns ->evaluate(YfD,s)=(Some(panSem.Return rv),t) ->lower<=clock t ->YaT t bs tx msg fence first owns.
Proof.
intros M B U P Root Ev Cells Fr Link At Reg G Run Time.
pose proof(path_mapped _ _ _ _ M Root)as Me;pose proof G as(hp&old&fresh&warm&Ptr&Al&Hi&_).
assert(Keys:forall k,List.In k(map strlit["bs";"ts";"heap_ptr"]) ->FLOOKUP(globals t)k=FLOOKUP(globals s)k).
{ intros k In;pose proof dispatch_tail_keys as Checks;rewrite forallb_forall in Checks;specialize(Checks k In).
exact(YbI k _(Ybx k 6)YfD Checks s t _(YP _ _(proj1 Me)_ _ At)Run). }
pose proof(evaluate_invariants _ _ _ _ Run)as(Dom&_&Byte&_).
refine(Yd8r s t bs tx msg fence first owns hp hp Reg G Ptr _ Al(conj(N.le_refl _)Hi) (Keys _ ltac:(now left)) (Keys _ ltac:(right;now left))Dom Byte _).
- unfold Yo;rewrite Keys by(cbn;tauto);exact Ptr.
- intros a Fit Away.
assert(Below:forall i,i<=192 ->a<>(child+n2w i)%w)by(intros i I Eq;apply(f_equal w2n)in Eq;rewrite Yq in Eq by(pose proof(proj1 Cells);lia);pose proof(proj1 Fr);change(w2n hp<=scratchStart)in Hi;lia).
assert(Kept:Yd0 YfD s(YmB a(memory s a))YfD).
{ refine(Yyp _ _ _(Yw5 a(memory s a))Y1g _ _ _ _ dispatch_final_check).
- intros p H u o z Visit Val E Good;unfold Y1g in H;apply Bool.orb_true_iff in H as[Pure|Direct].
+exact(Yw5 _ _ _ _(Ydq _(@Yhb _)p Pure u z o(YP _ _(proj1 Me)_ _(Yn _ _ _ _ _ _ At Visit))E)Val).
+destruct p;try discriminate Direct;unfold YmB in*;rewrite(Yd8G en u z child msg a _ _ o Me Ev Cells Link Away Below(Yn _ _ _ _ _ _ At Visit)Direct E);exact Val.
- intros site f args Name Here;apply bool_decide_spec in Name;subst f;apply(bitmap_keeps_heap_word start s lower a M B U P(Yn _ _ _ _ _ _ Root At));[now rewrite Run|change(w2n hp<=scratchStart)in Hi;lia|exact Here]. }
exact(Kept s _ t(reached_root _ _)eq_refl Run Logic.I).
Qed.
End QacG.
Module QacH.
Import QI7 QQD QaA QaV Qgs Qai QfD QZ Qha Qg3.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ Qaf QaN Qeu Qag QcG Qe6 Qfk Qc1 Qdq QbN Qbr QdJ QU QaS Qdx Qc4 ProtectedGlobal Qbv Qck Qax.
Open Scope N_scope.
Import Parameters.
Import Qa7 Qbi Qf3 QbC QbE QfC Qay Qam QaZ Qah Qak QQ Qaa Qbz QaT Qda Qfy Qf2 Qdg QeG Qbw QaX QG Qa4 Qae Qad Qao QbL.
Import SourceSemantics.
Import Qab Qaj QcU QeB Qbd QbQ Qd4 QaQ QaH Qdn QZ Qbj QG Qc6 QdQ QeK QcC.
Local Opaque guestAst Yh.
Import Qem.
Import lemmas.
Import Qav QY QU Qaw Qak QZ Qdl Qc9 QcE QfB QaT Qbi QeL QbC Qft Qf8 QdS Qgb Qbj Qab Qam QcV Qah Qhb Qgm Qg6 Qge Qhj QfY Qhl Qg0 Qhn Qhg Qg4 Qho Qhf QgD QgL QeV QfW QgW Qan Qhu Qhw QaM Qhk Qhq Qcn QhE QhA QhB Qgi QaB QhG Qhx QcO Qg9 QdK Qay QhJ Qht Qg7 QgX QgY Qbp Qcf Qd9 Qbz Qfj Qau Qag QhM QbW QeC Qhp Qgz QbT QhY Qb2 QhR Qd7 Qhh QhV Qhc QhX QhZ QhP QeR Qfx Qcq QhL Qdw Qdp Qex Qac Qaz QfA Qff Qa9 Qas Qb7 QeS Qev Qf0 QaD QbA QaW Qdc Qdy Qa3 QfV Qh3 Qb3 Qaq.
Import alignment.
Import Qcm Qbs Qf6 Qeb Qbq Qb1 Qgr QcK QiS Qkn QfX Qao Qco Qcs QdA Qcn Qgc Qgn Qcz Qcy Qj5.
Import alignment.
Import QgN QFI QsV QiQ QZh QOW QAI Qa6 QML QxH QBY Qb7 Qym QgJ Qbm Qc0 QbF Qac5 QWJ Qac6 QCe QgH QacA Qac1.
Lemma YrX(key stop:word 64)(owns:word 64->N->Prop):aligned 3 key ->w2n key+24<=w2n stop ->forall a,Ycz key 20 a ->exists b len,Yah owns key stop b len/\YB b len a.
Proof.
intros Al Fit a(j&J& ->);exists key,(w2n stop-w2n key);split;[right;auto|].
unfold YB;rewrite(YnA key 20 j ltac:(pose proof(w2n_lt stop);lia)J).
apply aligned_w2n in Al;change(w2n key mod 8=0)in Al;pose proof(N.div_mod(w2n key)8 ltac:(discriminate));lia.
Qed.
Theorem Yd8w input ctxt s0 k sys warmed fin key stop lower bs pl rows n bo arr tx log builder msg fence first:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start(Yi guestFn_process_unchecked_system_transaction)sys ->reached(Yi guestFn_process_unchecked_system_transaction)sys Yjm warmed ->YD QG.entry_call start lower ->YC QG.entry_call start lower ->lower<=clock(snd(evaluate(Yi guestFn_process_unchecked_system_transaction,sys))) ->let base:=YS bs pl rows n bo arr tx log builder fence first in let owns:=Yah base key stop in
YaT warmed bs tx msg fence first owns ->Yak bs tx ->w2n YG<=w2n bs ->Ya warmed(strlit "daddr")key ->aligned 3 key ->w2n key+24<=w2n stop ->evaluate(Yjm,warmed)=(None,fin) ->exists post last,reached Yjm warmed Yoa post/\evaluate(Yoa,post)=(None,last) /\Yl fin=Yl last/\YaT post bs tx msg fence first owns.
Proof.
intros D start Sys At U P Time base owns G Order Floor K Al Gap Run.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YR guestAst _ s0 D)]).
pose proof(path_mapped _ _ _ _ M(Yn _ _ _ _ _ _ Sys At))as Mw.
pose proof(reached_root Yjm warmed)as Self;rewrite delegated_result_site in Run,Self.
destruct(YBG _ _ _ _ _ _ _ _ _ Self Run)as(vs&b&ls&sh&val&ef&last&Args&Look&Entry&Call&Shape&Resume&Tail& ->).
cbn[extra.OPT_MMAP eval]in Args;rewrite K in Args;injection Args as<-.
assert(Fn:FLOOKUP Yh(strlit "ext_code_of")=Some([(strlit "addr",One)],(Yi guestFn_ext_code_of,Comb[One;One])))by(vm_compute;reflexivity).
unfold lookup_code in Look;rewrite(proj1 Mw),Fn in Look;destruct(_&&_)%bool in Look;[injection Look as<- <- <-|discriminate Look].
lazymatch type of Call with evaluate(_,?ex)=_=>pose proof(Yd8d input ctxt s0 k sys ex ef key val lower bs pl rows n bo arr tx log builder msg fence first owns(fun b n O=>or_introl O)D Sys(Yn _ _ _ _ _ _ At Entry)U P Time G Order Floor eq_refl ltac:(pose proof(w2n_lt stop);lia) (YrX key stop base Al Gap)Call)as End end.
eexists;exists last;split;[exact Resume|split;[exact Tail|split;[reflexivity|exact End]]].
Qed.
End QacH.
Module QacI.
Import QI7 QQD QaA QaV Qgs Qai QfD QZ Qha Qg3.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ Qaf QaN Qeu Qag QcG Qe6 Qfk Qc1 Qdq QbN Qbr QdJ QU QaS Qdx Qc4 ProtectedGlobal Qbv Qck Qax.
Open Scope N_scope.
Import Parameters.
Import Qa7 Qbi Qf3 QbC QbE QfC Qay Qam QaZ Qah Qak QQ Qaa Qbz QaT Qda Qfy Qf2 Qdg QeG Qbw QaX QG Qa4 Qae Qad Qao QbL.
Import SourceSemantics.
Import Qab Qaj QcU QeB Qbd QbQ Qd4 QaQ QaH Qdn QZ Qbj QG Qc6 QdQ QeK QcC.
Local Opaque guestAst Yh.
Import Qem.
Import lemmas.
Import Qav QY QU Qaw Qak QZ Qdl Qc9 QcE QfB QaT Qbi QeL QbC Qft Qf8 QdS Qgb Qbj Qab Qam QcV Qah Qhb Qgm Qg6 Qge Qhj QfY Qhl Qg0 Qhn Qhg Qg4 Qho Qhf QgD QgL QeV QfW QgW Qan Qhu Qhw QaM Qhk Qhq Qcn QhE QhA QhB Qgi QaB QhG Qhx QcO Qg9 QdK Qay QhJ Qht Qg7 QgX QgY Qbp Qcf Qd9 Qbz Qfj Qau Qag QhM QbW QeC Qhp Qgz QbT QhY Qb2 QhR Qd7 Qhh QhV Qhc QhX QhZ QhP QeR Qfx Qcq QhL Qdw Qdp Qex Qac Qaz QfA Qff Qa9 Qas Qb7 QeS Qev Qf0 QaD QbA QaW Qdc Qdy Qa3 QfV Qh3 Qb3 Qaq.
Import alignment.
Import Qcm Qbs Qf6 Qeb Qbq Qb1 Qgr QcK QiS Qkn QfX Qao Qco Qcs QdA Qcn Qgc Qgn Qcz Qcy Qj5.
Import alignment.
Import QgN QFI QsV QiQ QZh QOW QAI Qa6 QML QxH QBY Qb7 Qym QgJ Qbm Qc0 QbF Qac5 QWJ Qac6 QCe QgH Qac1 Qga QFj QZ Qbl Qky QacB Q5P QacE QacG QacA QacH QbY Qap Qjz QZ8 QKN.
Theorem Yd8x input ctxt s0 k sys en gate ended raised rv lower child bs pl rows n bo arr tx log builder msg fence first:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start(Yi guestFn_process_unchecked_system_transaction)sys ->reached(Yi guestFn_process_unchecked_system_transaction)sys YaI en ->reached YaI en Yfl gate ->YD QG.entry_call start lower ->YC QG.entry_call start lower ->lower<=clock(snd(evaluate(Yi guestFn_process_unchecked_system_transaction,sys))) ->FLOOKUP(globals en)(strlit "ev")=Some(ValWord child) ->YdT child ->YH child ->Yj en child 112=Word msg ->YcW gate bs pl rows n bo arr tx log builder msg fence first ->Yak bs tx ->w2n YG<=w2n bs ->
(raised=false ->Ydf gate child msg) ->evaluate(Yfl,gate)=(Ydy raised rv,ended) ->YcW ended bs pl rows n bo arr tx log builder msg fence first.
Proof.
intros D start Sys Entry At U P Time Ev Cells Fr Link G Order Floor Handle Run.
set(base:=YS bs pl rows n bo arr tx log builder fence first).
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YR guestAst _ s0 D)]).
pose proof(Yn _ _ _ _ _ _ Sys Entry)as Root;pose proof(path_mapped _ _ _ _ M Root)as Me;pose proof(path_mapped _ _ _ _ Me At)as Mg.
destruct raised;[exact(Yd8p gate ended rv bs tx msg fence first base Mg G Run)|].
assert(Tm:lower<=clock ended)by(pose proof(YaO _ _ _ _(Yn _ _ _ _ _ _ Entry At))as C;rewrite Run in C;cbn[snd]in C;lia).
assert(Reg:base fence(w2n first-w2n fence))by(right;auto).
assert(Finish:forall u,reached YaI en YfD u ->evaluate(YfD,u)=(Some(panSem.Return rv),ended) ->YaT u bs tx msg fence first base ->YaT ended bs tx msg fence first base).
{ intros u Visit End Gu;exact(Yd8v start en u ended lower child bs tx msg fence first base rv M(Yae _ _ _ D)U P Root Ev Cells Fr Link Visit Reg Gu End Tm). }
destruct(YHv gate ended false rv bs tx msg fence first base Mg G Run)as[(_&Visit&End)|(end_arm&key&stop&copied&last&Where&Rest&Frame&K& (Al&Gap&Obs) &Gc&Exit)].
- apply(Finish gate(Yn _ _ _ _ _ _ At Visit)End G).
- change(reached Yfl gate YfD end_arm/\evaluate(YfD,end_arm)=(Some(panSem.Return rv),ended))in Exit;destruct Exit as(Next&End).
apply(Finish end_arm(Yn _ _ _ _ _ _ At Next)End).
set(owns:=Yah base key stop);pose proof(path_mapped _ _ _ _ Mg Where)as Mc.
destruct(YKL gate copied child bs tx msg fence first base key stop Fr G(Handle eq_refl)Obs)as(tab&Ec&Wc&Field).
assert(Slot:Yan copied child 168 tab)by(split;[exact(Ycg copied child 168 Mc Fr ltac:(lia)eq_refl)|exact Wc]).
destruct(Yd8j copied last child tab key bs tx msg fence first owns Mc Fr K Ec Slot Field Gc ltac:(left;left;left;left;auto)ltac:(left;left;right;auto) (or_introl Reg)ltac:(pose proof(w2n_lt stop);lia) (YrX key stop base Al Gap)Rest)as(warmed&fin&Warm&Tail&Eq&Kw&Gw).
pose proof(Yn _ _ _ _ _ _ At(Yn _ _ _ _ _ _ Where Warm))as Site.
destruct(Yd8w input ctxt s0 k sys warmed fin key stop lower bs pl rows n bo arr tx log builder msg fence first D Sys(Yn _ _ _ _ _ _ Entry Site)U P Time Gw Order Floor Kw Al Gap Tail)as(post&z&Stores&Done&Back&Gz).
pose proof(Yd8s en post z child bs tx msg fence first owns Me Ev Cells Fr Link(Yn _ _ _ _ _ _ Site Stores) (or_introl Reg)Gz Done)as Good.
change(YaT(Yl end_arm)bs tx msg fence first base);rewrite Frame,Eq,Back.
exact(YAY z bs tx msg fence first owns base(fun b l O=>or_introl O)Good).
Qed.
End QacI.
Module QacJ.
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
Import Qvz QBW QbU Qfe QwF.
Open Scope N_scope.
Import Qd5 Qsk Qx3 Qak QY QN QT QU QbZ Qbk Qat QaC.
Import QG3 Qvz FrameIterationWork Qeh Qfe.
Import QcZ Qto QcY Qa5 Qa8 QCo QCp Qba QFH QGK Qju Qyi QJ QiD.
Import Qa2 ProtectedGlobal Qde QGD QGh Qf9.
Import Qf5 Qd2 Qi1 Qjo QbV Qbl QQ QGW QnO QbD QZ QIN QzM QxC QdG Qe5 QaJ Qah Qac QbG Qui QqB.
Local Opaque evaluate.
Import QcP Qq5 QaK Qb4 Qay QdM Qbf Qaf QG.
Import SourceSemantics.
Import Qaj Qam Qag Qcc Qbt QbX Qbu Qao QaU Qct Qw2 Qq5 QbG QcP QD5 QnJ QjM QbC QgP QJm QcZ Qab QNd QWG Qdd QaA5 QgI Q89 QdN QA0 Qbe QcD QaA3 Qbn Qap QaG QaL Qn3 Qdj QbY QhO QQB QaA8 QjO Qax Qbj QaO Qbw QZ Qmy QaA9.
Import asm.
Import panLang.
Import Qga Q1p QVq.
Import Parameters.
Import QoM QBc QrE Qt4 Qaa QJs QJx QQv Qbv QwY Qzv QbG QjC Qaj Qav.
Import SourceSemantics Parameters.
Import QaEr Quf QKd QqG QCM QNJ QNZ QtK QQ7 QaEv Qc6 Qgg QvB QaMq Qa4 Qbf QaMn Qvu QaMu Qi0 QaMo Qcz Qgn Qgc Qcy QaEu QaP.
Theorem Yd8y input ctxt s0 k en st last rv nib addr:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start YaI en ->reached YaI en after_block_read st ->scratchStart<=w2n addr ->Yge en addr ->FLOOKUP(globals st)YaH=Some(ValWord nib) ->w2n nib+64<=w2n addr ->evaluate(after_block_read,st)=(Some(panSem.Return rv),last) ->memory last addr=memory st addr.
Proof.
intros D start Root Sub Floor Order Nib Below Run.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YR guestAst _ s0 D)]).
pose proof(Yae _ _ _ D)as Base.
pose proof(YP _ _(proj1 M)_ _(Yn _ _ _ _ _ _ Root Sub))as C.
apply(YjW st last addr rv C);[|exact Run];split.
- intros site f xs Sem Here;unfold YcwZ in Sem;apply Bool.orb_true_iff in Sem as[H|H];apply bool_decide_spec in H;subst f;intros u b ls rt r t At Prior Enter E Flow;pose proof(Yn _ _ _ _ _ _ Sub At)as Visit.
+refine(YbpO start en u t site xs b ls rt r M Base Root Visit Here Enter E Flow(YiE addr(memory st addr))_ Prior);intros a Eq;change(a=addr)in Eq;subst;exact Floor.
+pose proof(Yn _ _ _ _ _ _ Root Visit)as All;assert(Lane:=YcP1 start u site xs _ ls rt M Base All Here Enter).
destruct(Order _ _ Visit(YbqN _ _ _ Here(or_intror eq_refl)))as[(lo&hi&_&Sp&Bound)(hp&fp&sp&Ptr&Ordered)].
assert(Arenas:YcOO(set_locals ls(dec_clock u))addr).
{ destruct(proj2 Ptr)as(_&S);change(FLOOKUP(globals u)(strlit "scratch_ptr")=Some(ValWord sp))in S.
rewrite S in Sp;injection Sp as<-;exists hp,fp,sp;exact(conj Ptr(conj Ordered(proj2 Bound))). }
assert(Fields:YcON(set_locals ls(dec_clock u))).
{ split;[|exact Lane];intros i e field_state val In Seen Read.
assert(Cs:code u=Yh)by exact(YP _ _(proj1 M)_ _ All).
pose proof Enter as(vs&Args&Look&Tick);pose proof(Yaj _ _ _ _ _ _ _ _ _ Cs decoder_code Look)as Eq;subst b.
exact(YcOY start u field_state site xs _ ls rt i e val(proj1 M)
(YZG input ctxt s0 k D)All Here Enter Seen Read). }
unfold YmB in*;rewrite(YcOQ start u t site xs b ls rt r addr M Base All Here Enter Floor Arenas Fields E Flow);exact Prior.
- intros site u f xs b ls rt At Here Fixed Enter;apply bool_decide_spec in Fixed;subst f.
pose proof(proj2(Yal YaH YqG(proj1 witness_nibble_key)_ _ _ _ C(proj2 witness_nibble_key)At))as G.
apply(Ycx5 st u site xs b ls rt nib addr C At Here Enter);[rewrite G;exact Nib|exact Below].
Qed.
End QacJ.
Module Q4u.
Import Base.
Import words.
Import finite_map.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Parameters.
Import QdD QaKo QfE Qcd Qan Qjg Qmd Qi3 Qqp Qcs Qao Qac Qag Qax Qbj QJ Qaf QG QkK Qam QcU QaZ Qkc QN QT Qj1 QmV QbH Qau QvU Qae Qad QQ QaS Qcz Qii Qay.
Open Scope N_scope.
Local Opaque evaluate Yh.
Local Example cache_init_workspace_checks:forallb(YaG Y0E YGR)(functions guestAst)=true/\
forallb(YaG Y0E writer_family)(functions guestAst)=true.
Proof. vm_compute;split;reflexivity. Qed.
Local Lemma Yd8z {F} a b(s u:state 64 F)p:code s=Yh ->Y0E(Seq a b)=false ->excludes_site Y0E YGR a=true ->Y0E p=true ->reached(Seq a b)s p u ->exists t,evaluate(a,s)=(None,t) /\reached b t p u.
Proof.
intros C Off A Mark Path.
destruct(Ya2 _ _ _ _ Path)as[(<- & <-)|(q&t&Edge&Rest)];[congruence|].
inversion Edge;subst;[pose proof(YaU _ _(proj1 cache_init_workspace_checks)_ _ _ _ C A Rest);congruence|eauto].
Qed.
Theorem Yd90 {F}(start u:state 64 F):mapped start ->base_addr start=n2w sourceBase ->reached QG.entry_call start(Yi guestFn_state_init)u ->exists ws,Yo u ws/\w2n YG<=w2n ws/\
(forall key,FLOOKUP(globals(YcC start))(strlit "mpt_key_scratch")=Some(ValWord key) ->w2n key+16<=w2n ws) /\
(exists nib,FLOOKUP(globals(YcC start))YaH=Some(ValWord nib) /\
FLOOKUP(globals u)YaH=Some(ValWord nib) /\w2n nib+64<=w2n ws/\
(forall digits,Yo(YcC start)digits ->w2n nib+64<=w2n digits)).
Proof.
intros M Base Visit;pose proof state_init_signature as Mark.
destruct(Ya2 _ _ _ _ Visit)as[(Bad&_)|(q&t&Edge&Tail)];[discriminate Bad|].
inversion Edge;subst.
match goal with E:QJ.entry_call _ _ _ _ _ _|- _=>destruct E as(vs&Args&Look&Fuel)end.
cbn[extra.OPT_MMAP]in Args;injection Args as<-.
unfold lookup_code in Look;rewrite(proj1 M),entry_declaration in Look.
destruct(_&&_)%bool in Look;[|discriminate Look];injection Look as PC LS RT;subst.
set(entry:=set_locals FEMPTY(dec_clock start)).
change(reached(Seq Yf3(Seq Ymr(Seq YmX(Seq mpt_ssz_start(Seq YCX YEQ)))))entry(Yi guestFn_state_init)u)in Tail.
assert(M0:mapped entry)by exact M.
destruct(Yd8z Yf3 _ entry u _(proj1 M0)eq_refl eq_refl Mark Tail)as(a&Mem&T1).
pose proof(YQ _ _ _ _ Mem M0)as Ma.
pose proof(Yx1 entry a M0 Base Mem)as Aa.
destruct(Yd8z Ymr _ a u _(proj1 Ma)eq_refl eq_refl Mark T1)as(b&Sha&T2).
pose proof(YQ _ _ _ _ Sha Ma)as Mb.
destruct(Yd8z YmX _ b u _(proj1 Mb)eq_refl eq_refl Mark T2)as(c&Sponge&T3).
pose proof(YQ _ _ _ _ Sponge Mb)as Mc.
assert(SpongeTail:reached YEk c(Yi guestFn_state_init)u)by exact T3.
pose proof(Ybwo entry a b c M Base Mem Sha Sponge)as Floor.
destruct permanent_sponge_checks as(Closed&Early&Marks&Pure).
assert(NoInit:forall p s args,reached YEk c p s ->YN p(strlit "mem_init")args ->False).
{ intros p s args Site Here;pose proof(YaU _ _ Closed _ _ _ _(proj1 Mc)Early Site)as No.
destruct p;cbn[YN]in Here;try contradiction;destruct Here as[->_];discriminate No. }
destruct(Ynf YEk c(w2n YG)(proj1 Mc)NoInit
Y0E(proj2 cache_init_workspace_checks)Marks Pure Floor _ u SpongeTail Mark)as(ws&W&WLo&Wh).
destruct(Yd8z mpt_ssz_start _ c u _(proj1 Mc)eq_refl eq_refl Mark T3)as(d&Ssz&T4).
pose proof(YQ _ _ _ _ Ssz Mc)as Md.
destruct(Yd8z YCX _ d u _(proj1 Md)eq_refl eq_refl Mark T4)as(e&Mpt&T5).
assert(Arenas:forall p(x y:state 64 F),arena_check Yy6 p=true ->mapped x ->Y8 x ->evaluate(p,x)=(None,y) ->Y8 y).
{ intros p x y Safe Map A Run;exact(Yv9 _ YIE p Safe x y None Map A Run Logic.I). }
pose proof(Arenas Ymr a b ltac:(vm_compute;reflexivity)Ma Aa Sha)as Ab.
pose proof(Arenas YmX b c ltac:(vm_compute;reflexivity)Mb Ab Sponge)as Ac.
destruct(Arenas mpt_ssz_start c d ltac:(vm_compute;reflexivity)Mc Ac Ssz)as(hp&fp&sp& (Ptr&_) &_&Hi&_).
destruct(YcHU d e hp(proj1 Md)Ptr Hi Mpt)as(out&_&Stable).
destruct(Stable Y0E(proj2 cache_init_workspace_checks)_ u T5 Mark)as(Val&q&Q&Bound&Max).
change(Yo u q)in Q;unfold Yo in Q,W;rewrite W in Q;injection Q as<-.
assert(Startup:YcC start=e).
{ unfold YcC;cbn[List.fold_left];fold entry;rewrite Mem;cbn[snd];rewrite Sha;cbn[snd];rewrite Sponge;cbn[snd];rewrite Ssz;cbn[snd];rewrite Mpt;reflexivity. }
pose proof(YQ _ _ _ _ Mpt Md)as Me.
assert(Nibble:exists nib,FLOOKUP(globals e)YaH=Some(ValWord nib) /\YaJ(w2n nib+64)(globals e)).
{ destruct(YbE _ _ _ _ _ Mpt Logic.I)as(vs&pc&ls&sh&val&z&Args&Look&Run&_& ->).
assert(Fn:FLOOKUP Yh(strlit "mpt_init")=Some([],(Yi guestFn_mpt_init,One)))by(vm_compute;reflexivity).
pose proof(Yaj _ _ _ _ _ _ _ _ _(proj1 Md)Fn Look)as ->.
exact(YcT3(set_locals ls(dec_clock d))z hp val(proj1 Md)Ptr Hi Run). }
destruct mpt_scratch_checks as(_&_&Excluded&Clean&Checked&NoHeapWrites).
exists ws;split;[exact W|split;[exact WLo|split]].
- intros key Name;rewrite Startup in Name.
destruct mpt_index_checks as(Keep&Safe&_).
pose proof(proj2(Yal _ _ Keep _ _ _ _(proj1 Me)Safe T5))as Same.
rewrite Same,Name in Val;injection Val as<-;exact Bound.
- destruct Nibble as(nib&Binding&NibFloor).
destruct nibble_key_checked as(NibClosed&After&_).
exists nib;split;[now rewrite Startup|split].
{ rewrite(proj2(Yal _ _ NibClosed _ _ _ _(proj1 Me)After T5));exact Binding. }
split.
+assert(NoMemInit:forall p s args,reached YEQ e p s ->YN p(strlit "mem_init")args ->False).
{ intros p s args At Call.
pose proof(YaU _ _ Excluded _ _ _ _(proj1 Me)Clean At)as No.
destruct p;cbn[YN]in Call;try contradiction;destruct Call as[->_];discriminate No. }
destruct(Ynf YEQ e(w2n nib+64)(proj1 Me)NoMemInit
Y0E(proj2 cache_init_workspace_checks)Checked NoHeapWrites NibFloor _ u T5 Mark)as(last&Here&Lo&_).
change(Yo u last)in Here;unfold Yo in Here;rewrite W in Here;injection Here as<-;exact Lo.
+intros digits H.
rewrite Startup in H;unfold Yo in H.
destruct NibFloor as(front&NibHeap&NibSpace&_).
rewrite H in NibHeap;injection NibHeap as<-;exact NibSpace.
Qed.
Theorem Yd91 {F}(start u:state 64 F):mapped start ->base_addr start=n2w sourceBase ->reached QG.entry_call start(Yi guestFn_state_init)u ->exists ws,Yo u ws/\w2n YG<=w2n ws/\
(forall key,FLOOKUP(globals(YcC start))(strlit "mpt_key_scratch")=Some(ValWord key) ->w2n key+16<=w2n ws) /\
(exists nib,FLOOKUP(globals(YcC start))YaH=Some(ValWord nib) /\
FLOOKUP(globals u)YaH=Some(ValWord nib) /\w2n nib+64<=w2n ws).
Proof.
intros M Base Visit;destruct(Yd90 start u M Base Visit)as(ws&Heap&Sponge&Key&nib&Nib&Local&Space&Earlier).
exists ws;split;[exact Heap|split;[exact Sponge|split;[exact Key|]]].
exists nib;exact(conj Nib(conj Local Space)).
Qed.
End Q4u.
Module QlU.
Import Base.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics.
Import Q4u Qcz Qii Qjg QdD Qbi Qa7 QeL QfC QbE QQ QG Qaf QJ QN QT Qaj Qav Qag QfB Qda Qay Qam Qac Qaa Qax QaT QbC QaZ.
Open Scope N_scope.
Local Opaque evaluate.
Local Transparent Yh.
Local Example state_init_keeps_nibble_pointer:keeps_key YaH Ys1(Yi guestFn_state_init)=true.
Proof. vm_compute;reflexivity. Qed.
Theorem Y3n input ctxt s0 k st:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start Yeo st ->FLOOKUP(globals st)YaH=FLOOKUP(globals(YcC start))YaH.
Proof.
intros D start Site.
assert(M:mapped start).
{ split;[change(code s0=Yh);unfold Yh;exact(evaluate_decls_functions _ guestAst s0 D)|change(memaddrs s0=ordinaryDomain);exact(YR guestAst _ s0 D)]. }
destruct(Yko _ _ _ _ _ initialized_tail_parent(proj1 M)Site eq_refl)as(pre&P&Edge).
rewrite initialize_then_tail_shape in Edge;destruct(seq_child_cases _ _ _ _ _ Edge)as[[Bad _]|[_ Returned]].
{ assert(N:Yeo<>discard "state_init" YGK)by(vm_compute;discriminate);exfalso;apply N;exact Bad. }
destruct(YbE _ _ _ _ _ Returned Logic.I)as(vs&body&ls&sh&v&last&Args&Look&Run&_& ->).
assert(C:code pre=Yh)by exact(YP _ _(proj1 M)_ _ P).
assert(Fn:FLOOKUP Yh(strlit "state_init")=Some(
[(strlit "nodedb",One);(strlit "state_root",One);(strlit "codedb",One)],(Yi guestFn_state_init,One)))by(vm_compute;reflexivity).
pose proof(Yaj _ _ _ _ _ _ _ _ _ C Fn Look)as ->.
assert(At:reached QG.entry_call start(Yi guestFn_state_init)(set_locals ls(dec_clock pre))).
{ eapply reached_child;[eapply reached_child;[exact P|rewrite initialize_then_tail_shape;apply seq_left_run]|].
apply called_run with(rt:=sh);exists vs;split;[exact Args|split;[exact Look|]].
exact(YkH _ _ _ _ Returned). }
destruct(Yd91 start _ M(Yae _ _ _ D)At)as(_&_&_&_& (nib&Startup&Binding&_)).
change(FLOOKUP(globals last)YaH=FLOOKUP(globals(YcC start))YaH).
pose proof(Yar _ _(proj1 nibble_key_checked) (Yi guestFn_state_init,set_locals ls(dec_clock pre))C state_init_keeps_nibble_pointer _ _ Run)as Keep.
exact(eq_trans Keep(eq_trans Binding(eq_sym Startup))).
Qed.
Theorem Ykk input ctxt s0 k sys p u:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start(Yi guestFn_process_unchecked_system_transaction)sys ->reached(Yi guestFn_process_unchecked_system_transaction)sys p u ->FLOOKUP(globals u)YaH=FLOOKUP(globals(YcC start))YaH.
Proof.
intros D start Root Later.
assert(C:code start=Yh).
{ change(code s0=Yh);unfold Yh;exact(evaluate_decls_functions _ guestAst s0 D). }
destruct system_entry_after_state_init as(Closed&Safe&Bad).
destruct(Yfo _ _ _ Closed _ _ _ _ C Safe Bad Root)as(q&st&K&Visit&From).
pose proof(Yc4 Yd4 _ _ _ _ C Visit K)as In;rewrite unique_initialized_tail in In;destruct In as[<-|[]].
pose proof(Yn _ _ _ _ _ _ From Later)as Route.
assert(Stable:keeps_key YaH Ys1 Yeo=true)by(vm_compute;reflexivity).
rewrite(proj2(Yal _ _(proj1 nibble_key_checked)_ _ _ _(YP _ _ C _ _ Visit)Stable Route)).
exact(Y3n input ctxt s0 k st D Visit).
Qed.
End QlU.
Module Qu7.
Import Base.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem.
Import QaX1 QdD Qan QcF Qas QbA Qae Qcz.
Open Scope N_scope.
Definition Yoz {F}(start s:state 64 F)ws lo hi:Prop:=w2n YG<=hi/\
(forall key,FLOOKUP(globals(YcC start))(strlit "mpt_key_scratch")=Some(ValWord key) ->w2n key+16<=hi) /\
(forall digits,Yo(YcC start)digits ->w2n digits+640<=hi) /\
(forall nib,FLOOKUP(globals(YcC start))YaH=Some(ValWord nib) ->w2n nib+64<=hi) /\
(forall hash,FLOOKUP(globals(YcC start))(strlit "mpt_hash_scratch")=Some(ValWord hash) ->w2n hash+40<=hi) /\
exists tab arr count,memory s ws=panSem.Word tab/\w2n arr+16*count<=w2n ws/\
Ycpo s ws tab arr hi count lo hi.
Theorem YL9 {F}(start s t:state 64 F)ws lo hi:Yoz start s ws lo hi ->memaddrs t=memaddrs s ->be t=be s ->memory t ws=memory s ws ->
(forall a,hi<=w2n a ->w2n a+8<=w2n ws ->memory t a=memory s a) ->Yoz start t ws lo hi.
Proof.
intros(Sp&Key&Digits&Nibbles&Hash&tab&arr&count&Pointer&Extent&Registry)Dom Byte Saved Words.
split;[exact Sp|split;[exact Key|split;[exact Digits|split;[exact Nibbles|split;[exact Hash|]]]]].
exists tab,arr,count;split;[now rewrite Saved|split;[exact Extent|]].
exact(Ycpq s t ws tab arr hi count lo hi Registry Dom Byte Words).
Qed.
Lemma Y2A {F}(s:state 64 F)hp ws item:YbX s hp ws item ->w2n ws+8<=w2n hp.
Proof.
intros(_&_&_&Earlier&Ready).
assert(Header:YZ item(Yx item)88)by(left;auto).
pose proof(proj2(Yde s hp item _ _ Ready Header));lia.
Qed.
End Qu7.
Module QCP.
Import Base.
Import words.
Import finite_map.
Import panSem panProps.
Import Ast.
Import SourceSemantics.
Import QlU QdD Qcz Qcy Qgc Qgn QaS Qai QaM QG Qaf QJ QN QT Qae Qad Qan Qaa.
Open Scope N_scope.
Local Opaque evaluate.
Local Transparent Yh.
Definition YNU {F}(start:state 64 F) (ceiling a:word 64):=w2n YG<=w2n a/\ w2n a+8<=w2n ceiling/\
exists nib,FLOOKUP(globals(YcC start))YaH=Some(ValWord nib) /\w2n nib+64<=w2n a.
Lemma Yd92 {F}(start:state 64 F)ceiling a:YNU start ceiling a ->88<=w2n a.
Proof.
intros(Sponge&_);assert(88<=w2n YG)by(vm_compute;discriminate);lia.
Qed.
Theorem Yd93 input ctxt s0 k sys en last lower base ceiling a ret:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start(Yi guestFn_process_unchecked_system_transaction)sys ->reached(Yi guestFn_process_unchecked_system_transaction)sys after_block_read en ->YD QG.entry_call start lower ->YC QG.entry_call start lower ->Yo en base ->w2n base<=w2n Yz ->w2n ceiling<=w2n base ->YNU start ceiling a ->evaluate(after_block_read,en)=(Some(panSem.Return ret),last) ->lower<=clock last ->memory last a=memory en a.
Proof.
intros D start Sys Visit Prior Saved H Max Fit(Sponge&Low& (nib&Startup&Room))Run Cut.
assert(C:code start=Yh).
{ change(code s0=Yh);unfold Yh;exact(evaluate_decls_functions _ guestAst s0 D). }
pose proof(Yn _ _ _ _ _ _ Sys Visit)as At.
pose proof(YP _ _ C _ _ At)as Ce.
assert(Ptr:FLOOKUP(globals en)YaH=Some(ValWord nib)).
{ rewrite(Ykk input ctxt s0 k sys after_block_read en D Sys Visit);exact Startup. }
apply(YjW en last a ret Ce);[|exact Run].
exact(initialized_witness_word input ctxt s0 k en last base nib a lower ret
D At H Max ltac:(lia)Ptr Room Sponge Prior Saved Run Cut).
Qed.
Import Qac Qu7.
Definition YV3 {F}(start s t:state 64 F)ceiling:Prop:=memaddrs t=memaddrs s/\be t=be s/\
forall a,YNU start ceiling a ->memory t a=memory s a.
Lemma Yd94 {F}(start s t u:state 64 F)ceiling:YV3 start s t ceiling ->YV3 start t u ceiling ->YV3 start s u ceiling.
Proof.
intros(D1&B1&W1)(D2&B2&W2);split;[now rewrite D2|split;[now rewrite B2|]].
intros a Guard;now rewrite W2,W1 by exact Guard.
Qed.
Lemma Yd95 {F}(start s t:state 64 F)ceiling:Yl t=Yl s ->YV3 start s t ceiling.
Proof.
intros E;split;[exact(f_equal(@memaddrs _ _)E)|split;[exact(f_equal(@be _ _)E)|]].
intros a _;exact(f_equal(fun x=>memory x a)E).
Qed.
Lemma Yd96 {F}(start s t:state 64 F)ceiling:memaddrs t=memaddrs s ->be t=be s ->
(forall a,88<=w2n a ->w2n a+8<=w2n ceiling ->memory t a=memory s a) ->YV3 start s t ceiling.
Proof.
intros Dom Byte Words;split;[exact Dom|split;[exact Byte|]].
intros a Guard;exact(Words a(Yd92 start ceiling a Guard)(proj1(proj2 Guard))).
Qed.
Theorem Yd97 {F}(start s t:state 64 F)ceiling ws lo hi:YV3 start s t ceiling ->Yoz start s ws lo hi ->w2n ws+8<=w2n ceiling ->hi<=w2n ws ->
(exists nib,FLOOKUP(globals(YcC start))YaH=Some(ValWord nib)) ->Yoz start t ws lo hi.
Proof.
intros(Dom&Byte&Words)Layout Space Upper(nib&Binding).
pose proof Layout as(Sponge&_&_&Nibble&_).
pose proof(Nibble nib Binding)as Room.
refine(YL9 start s t ws lo hi Layout Dom Byte _ _).
- apply Words;split;[lia|split;[exact Space|exists nib;split;[exact Binding|lia]]].
- intros a Above Below;apply Words;split;[lia|split;[lia|exists nib;split;[exact Binding|lia]]].
Qed.
End QCP.
Module QTi.
Import Qar QI7 QQD QaA QaV Qgs Qai QfD QZ Qha Qg3.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ Qaf QaN Qeu Qag QcG Qe6 Qfk Qc1 Qdq QbN Qbr QdJ QU QaS Qdx Qc4 ProtectedGlobal Qbv Qck Qax.
Open Scope N_scope.
Import Parameters.
Import Qa7 Qbi Qf3 QbC QbE QfC Qay Qam QaZ Qah Qak QQ Qaa Qbz QaT Qda Qfy Qf2 Qdg QeG Qbw QaX QG Qa4 Qae Qad Qao QbL.
Import SourceSemantics.
Import Qab Qaj QcU QeB Qbd QbQ Qd4 QaQ QaH Qdn QZ Qbj QG Qc6 QdQ QeK QcC.
Local Opaque guestAst Yh.
Import Qem.
Import lemmas.
Import Qav QY QU Qaw Qak QZ Qdl Qc9 QcE QfB QaT Qbi QeL QbC Qft Qf8 QdS Qgb Qbj Qab Qam QcV Qah Qhb Qgm Qg6 Qge Qhj QfY Qhl Qg0 Qhn Qhg Qg4 Qho Qhf QgD QgL QeV QfW QgW Qan Qhu Qhw QaM Qhk Qhq Qcn QhE QhA QhB Qgi QaB QhG Qhx QcO Qg9 QdK Qay QhJ Qht Qg7 QgX QgY Qbp Qcf Qd9 Qbz Qfj Qau Qag QhM QbW QeC Qhp Qgz QbT QhY Qb2 QhR Qd7 Qhh QhV Qhc QhX QhZ QhP QeR Qfx Qcq QhL Qdw Qdp Qex Qac Qaz QfA Qff Qa9 Qas Qb7 QeS Qev Qf0 QaD QbA QaW Qdc Qdy Qa3 QfV Qh3 Qb3 Qaq.
Import alignment.
Import Qcm Qbs Qf6 Qeb Qbq Qb1 Qgr QcK QiS Qkn QfX Qao Qco Qcs QdA Qcn Qgc Qgn Qcz Qcy Qj5.
Import alignment.
Import QgN QFI QsV QiQ Qc0 QOW QI7 Qgc Qgn QacJ Qi0 Qga Qaq.
Definition Ykz {F}(en:state 64 F)(msg a:word 64):=YB msg 176 a \/(scratchStart<=w2n a/\Yge en a).
Lemma YSg {F}(en:state 64 F)msg a:Ykz en msg a ->message_external_word msg a.
Proof. intros[O|(H&_)];[now left|now right]. Qed.
Lemma Yd98 input ctxt s0 k sys dispatch en last lower bs tx msg fence first owns rv a:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start(Yi guestFn_process_unchecked_system_transaction)sys ->reached(Yi guestFn_process_unchecked_system_transaction)sys YaI dispatch ->reached YaI dispatch after_block_read en ->YD QG.entry_call start lower ->YC QG.entry_call start lower ->YaT en bs tx msg fence first owns ->w2n YG<=w2n bs ->Ykz dispatch msg a ->evaluate(after_block_read,en)=(Some(panSem.Return rv),last) ->lower<=clock last ->memory last a=memory en a.
Proof.
intros D start Sys Active Site U P(hp&old&fresh&warm&Hp&Al&Hi&BsFit&TxFit&F0&F1&F2&Bs&_)Floor Obs Run Time.
pose proof(Yn _ _ _ _ _ _ Active Site)as W;pose proof(Yn _ _ _ _ _ _ Sys W)as Root.
destruct(Ycx3 input ctxt s0 k sys after_block_read en D Sys W)as(owner&nib&B&Nib&Nlo);rewrite Bs in B;injection B as<-.
assert(C:code start=Yh)by exact(evaluate_decls_functions _ guestAst s0 D).
destruct Obs as[(L&End)|(High&Order)].
- apply(YjW en last a rv(YP _ _ C _ _ Root));[|exact Run].
apply(initialized_witness_word input ctxt s0 k en last hp nib a lower rv D Root Hp Hi ltac:(lia)Nib);try assumption;lia.
- apply(Yd8y input ctxt s0 k dispatch en last rv nib a D(Yn _ _ _ _ _ _ Sys Active)Site High Order Nib);[change(w2n hp<=scratchStart)in Hi;lia|exact Run].
Qed.
Import QCP Qbs.
Theorem Yd99 input ctxt s0 k sys dispatch st last lower bs pl rows n bo arr tx log builder msg fence first(owns:word 64->N->Prop)(Cover:forall b l,YS bs pl rows n bo arr tx log builder fence first b l ->owns b l)target rv:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start(Yi guestFn_process_unchecked_system_transaction)sys ->reached(Yi guestFn_process_unchecked_system_transaction)sys YaI dispatch ->reached YaI dispatch block_lookup_tail st ->YD QG.entry_call start lower ->YC QG.entry_call start lower ->YaT st bs tx msg fence first owns ->w2n YG<=w2n bs ->Ya st(strlit "addr")target ->w2n target+20<=dimword 64 ->
(forall a,Ycz target 20 a ->exists b len,owns b len/\YB b len a) ->evaluate(block_lookup_tail,st)=(Some(panSem.Return rv),last) ->lower<=clock(snd(evaluate(Yi guestFn_process_unchecked_system_transaction,sys))) ->YaT last bs tx msg fence first owns/\
(forall a,Ykz dispatch msg a ->memory last a=memory st a) /\
(forall a,YNU start bs a ->memory last a=memory st a).
Proof.
intros D start Sys EntryD LocalSite U P G Floor Addr Fit Query Run Time.
pose proof(Yn _ _ _ _ _ _ EntryD LocalSite)as Site.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YR guestAst _ s0 D)]).
pose proof(path_mapped _ _ _ _ M(Yn _ _ _ _ _ _ Sys Site))as Ms.
destruct(Ypq _ _ st last target rv LocalSite(proj1 Ms)Addr Run)as[Eq|(en&fin&before&done_&v&AtMark&Entry&Key&Mark&Next&_&AtW&Read&Exit)].
- split;[|split;intros a _;change(memory(Yl last)a=memory st a);now rewrite Eq].
change(YaT(Yl last)bs tx msg fence first owns);rewrite Eq;exact G.
- assert(MarkG:YaT en bs tx msg fence first owns)by(change(YaT(Yl en)bs tx msg fence first owns);rewrite Entry;exact G).
assert(Me:mapped en)by(change(mapped(Yl en));rewrite Entry;exact Ms).
destruct(Yd5M en fin bs pl rows n bo arr tx log builder msg fence first owns Cover target v Me MarkG Fit Query Key Mark)as(Fin&Kept).
assert(Gw:YaT before bs tx msg fence first owns)by(change(YaT(Yl before)bs tx msg fence first owns);rewrite Next;exact Fin).
pose proof(Yn _ _ _ _ _ _ EntryD AtW)as SysW;pose proof(YaO _ _ _ _ SysW)as End;rewrite Read in End;cbn[snd]in End.
pose proof(Yd8Z input ctxt s0 k sys before done_ lower bs pl rows n bo arr tx log builder msg fence first owns Cover rv D Sys SysW U P Gw Floor Read ltac:(lia))as Gt.
split;[change(YaT(Yl last)bs tx msg fence first owns);rewrite Exit;exact Gt|].
assert(Chain:forall a,YHy owns a ->memory done_ a=memory before a ->memory last a=memory st a).
{ intros a Owned W.
change(memory(Yl last)a=memory st a);rewrite Exit;change(memory done_ a=memory st a);rewrite W.
change(memory(Yl before)a=memory st a);rewrite Next;change(memory fin a=memory st a).
rewrite(Kept a Owned);change(memory(Yl en)a=memory st a);now rewrite Entry. }
split.
+intros a Obs;apply Chain.
*exact(proj1(message_external_region en bs tx msg fence first owns a MarkG(Cover _ _(or_intror(conj eq_refl eq_refl))) (YSg _ _ _ Obs))).
*exact(Yd98 input ctxt s0 k sys dispatch before done_ lower bs tx msg fence first owns rv a
D Sys EntryD AtW U P Gw Floor Obs Read ltac:(lia)).
+intros a Older;apply Chain.
*left;exists(n2w 88),(w2n bs+80-88);split.
-- apply Cover;left;left;unfold Ybq;right;right;right;right;right;auto.
-- unfold YB;change(w2n(n2w 88:word 64))with 88.
pose proof(Yd92 _ _ _ Older);pose proof(proj1(proj2 Older));lia.
*pose proof Gw as(hp&old&fresh&warm&Hp&_&Max&BsFit&TxFit&Fence&Message&Header&_).
exact(Yd93 input ctxt s0 k sys before done_ lower hp bs a rv
D Sys SysW U P Hp Max ltac:(lia)Older Read ltac:(lia)).
Qed.
Theorem Yd9A input ctxt s0 k sys dispatch st last lower bs pl rows n bo arr tx log builder msg fence first(owns:word 64->N->Prop)(Cover:forall b l,YS bs pl rows n bo arr tx log builder fence first b l ->owns b l)target rv:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start(Yi guestFn_process_unchecked_system_transaction)sys ->reached(Yi guestFn_process_unchecked_system_transaction)sys YaI dispatch ->reached YaI dispatch block_lookup_tail st ->YD QG.entry_call start lower ->YC QG.entry_call start lower ->YaT st bs tx msg fence first owns ->w2n YG<=w2n bs ->Ya st(strlit "addr")target ->w2n target+20<=dimword 64 ->
(forall a,Ycz target 20 a ->exists b len,owns b len/\YB b len a) ->evaluate(block_lookup_tail,st)=(Some(panSem.Return rv),last) ->lower<=clock(snd(evaluate(Yi guestFn_process_unchecked_system_transaction,sys))) ->YaT last bs tx msg fence first owns/\forall a,Ykz dispatch msg a ->memory last a=memory st a.
Proof.
intros D start Sys At Visit U P Group Floor Addr Fit Query Run Time.
destruct(Yd99 input ctxt s0 k sys dispatch st last lower bs pl rows n bo arr tx log builder msg fence first owns Cover target rv
D Sys At Visit U P Group Floor Addr Fit Query Run Time)as(Post&Keep&_).
exact(conj Post Keep).
Qed.
End QTi.
Module Q7P.
Import Base Classical.
Import words.
Import finite_map.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QT QU Qac QaN QJ Qaw QN Qaf Qeb QaB Qof QiH Qaa QQ.
Open Scope N_scope.
Local Opaque evaluate Yh.
Import asm.
Import QaRH QeK QgG Qad QAc QaS Qae Qao Qaf.
Local Abbreviation ext:=(Yi guestFn_ext_code_of).
Local Abbreviation opt:=(Yi guestFn_get_account_optional).
Local Abbreviation codebody:=(Yi guestFn_get_code).
Local Abbreviation opttail:=(YmT opt).
Import QaY5 QaY6 QHX.
Local Opaque guestAst Yh YbVj.
Import QaY7.
Definition Yd9B {F} root(start result lookup:state 64 F):=exists get final acc args ls value,reached root start(Yi guestFn_get_account)get/\evaluate(Yi guestFn_get_account,get)=(Some(panSem.Return acc),final) /\
extra.OPT_MMAP(eval get)[Var Local(strlit "addr")]=Some args/\lookup_code Yh(strlit "get_account_optional")args=Some(Yi guestFn_get_account_optional,(ls,One)) /\
evaluate(Yi guestFn_get_account_optional,set_locals ls(dec_clock get))=(Some(panSem.Return value),result) /\Yl lookup=Yl final.
Lemma Yd9C {F} root(start ex ef:state 64 F)target ev:reached root start ext ex ->code ex=Yh ->Ya ex(strlit "addr")target ->evaluate(ext,ex)=(Some(panSem.Return ev),ef) ->exists mark after result val lookup codefin cv,Ya mark(strlit "addr")target/\Yl mark=Yl ex/\
evaluate(YdZ 8 "addr",mark)=(None,after) /\reached root start opttail after/\
evaluate(opttail,after)=(Some(panSem.Return val),result) /\
reached root start codebody lookup/\evaluate(codebody,lookup)=(Some(panSem.Return cv),codefin) /\
Ya lookup(strlit "addr")target/\Yl ef=Yl codefin/\Yd9B root start result lookup/\
(forall low,mapped ex ->YaJ low(globals ex) ->YaJ low(globals lookup)) /\
(forall hp limit bs tab,mapped ex ->Yo result hp ->w2n hp<=w2n Yz ->w2n limit<=w2n hp ->YEU result limit bs tab ->exists next,Yo lookup next/\w2n hp<=w2n next<=w2n Yz/\YEU lookup limit bs tab) /\
(forall hp,mapped ex ->Yo result hp ->w2n hp<=w2n Yz ->exists next,Yo lookup next/\w2n hp<=w2n next<=w2n Yz/\FLOOKUP(globals lookup)(strlit "ts")=FLOOKUP(globals result)(strlit "ts") /\memaddrs lookup=memaddrs result/\be lookup=be result/\(forall a,w2n a+8<=w2n hp ->memory lookup a=memory result a)) /\
forall hp owner tab stop,mapped ex ->Yo ex hp ->w2n hp<=w2n Yz ->w2n owner+48<=w2n hp ->w2n tab+88<=w2n hp ->YsB result owner tab stop ->YsB lookup owner tab stop.
Proof.
intros At C Addr Run.
change(evaluate(DecCall(strlit "a")One(strlit "get_account")[Var Local(strlit "addr")](local_tail ext),ex)=(Some(panSem.Return ev),ef))in Run.
destruct(YKa _ _ _ _ _ _ _ _ _ _ At Run)as(vs&pc&ls&rt&acc&endget&endext&A&L&GetAt&Get&Post&Tail&ExtExit).
cbn[extra.OPT_MMAP eval]in A;rewrite Addr in A;injection A as<-.
assert(Fn:FLOOKUP Yh(strlit "get_account")=Some([(strlit "addr",One)],(Yi guestFn_get_account,One)))by(vm_compute;reflexivity).
pose proof L as FirstLookup;rewrite C in FirstLookup.
unfold lookup_code in L;rewrite C,Fn in L;destruct(_&&_)%bool in L;[injection L as<- <- <-|discriminate L].
lazymatch type of Get with evaluate(_,?st)=_=>set(get:=st)in*end.
assert(B:Ya get(strlit "addr")target)by reflexivity.
change(evaluate(DecCall(strlit "a")One(strlit "get_account_optional")[Var Local(strlit "addr")](local_tail(Yi guestFn_get_account)),get)=(Some(panSem.Return acc),endget))in Get.
destruct(YKa _ _ _ _ _ _ _ _ _ _ GetAt Get)as(args&pc&ls&rt&v&z&last&Args&Lk&OptAt&Body&_).
assert(Original:extra.OPT_MMAP(eval get)[Var Local(strlit "addr")]=Some args)by exact Args.
change(lookup_code(code ex)(strlit "get_account_optional")args=Some(pc,(ls,rt)))in Lk;rewrite C in Lk;pose proof Lk as Lookup.
cbn[extra.OPT_MMAP eval]in Args;rewrite B in Args;injection Args as<-.
assert(Decl:FLOOKUP Yh(strlit "get_account_optional")=Some([(strlit "addr",One)],(opt,One)))by(vm_compute;reflexivity).
unfold lookup_code in Lk;rewrite Decl in Lk;destruct(_&&_)%bool in Lk;[injection Lk as<- <- <-|discriminate Lk].
lazymatch type of Body with evaluate(_,?st)=_=>set(mark:=st)in*end.
change(evaluate(opt,mark)=(Some(panSem.Return v),z))in Body;change(reached root start opt mark)in OptAt.
pose proof Body as OptBody;rewrite(proj1 installed_account_marks)in Body,OptAt.
destruct(YaD(YdZ 8 "addr")_ _ _ _ eq_refl Body)as(after&Mark&OptTail).
lazymatch type of Tail with evaluate(_,?st)=_=>set(caller:=st)in*end.
assert(Ac:Ya caller(strlit "addr")target)by(unfold caller,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact Addr).
destruct(YKa _ _ _ _ _ _ _ _ _ _ Post Tail)as(actual&f&locs&sh&cv&fin&lastc&Ar&Look&CodeAt&Code&TailAt&TailEnd&TailExit).
assert(Cc:code caller=Yh)by(change(code endget=Yh);rewrite(evaluate_code_invariant _ _ _ _ Get);exact C).
assert(Fc:FLOOKUP Yh(strlit "get_code")=Some([(strlit "code_hash",One);(strlit "addr",One)],(codebody,Comb[One;One])))by(vm_compute;reflexivity).
lazymatch type of Ar with extra.OPT_MMAP _ ?es=_=>change(extra.OPT_MMAP(eval caller)es=Some actual)in Ar end.
cbn[extra.OPT_MMAP]in Ar;destruct(eval caller(panLang.Load One(panLang.Op asm.Add[Var Local(strlit "a");panLang.Const(n2w 48)])))as[h|]eqn:Hash in Ar;[|discriminate Ar].
change(eval caller(Var Local(strlit "addr")))with(FLOOKUP(locals caller)(strlit "addr"))in Ar;rewrite Ac in Ar;injection Ar as<-.
unfold lookup_code in Look;rewrite Cc,Fc in Look;destruct(_&&_)%bool in Look;[injection Look as<- <- <-|discriminate Look].
lazymatch type of Code with evaluate(_,?en)=_=>exists mark,after,z,v,en,fin,cv end.
split;[reflexivity|split;[reflexivity|split;[exact Mark|split;[eapply reached_child;[exact OptAt|apply seq_right_run;exact Mark]|split;[exact OptTail|split;[exact CodeAt|split;[exact Code|split;[reflexivity|]]]]]]]].
split.
{ rewrite ExtExit,TailExit,(YjL _ _ _ _ TailEnd);reflexivity. }
split.
{ exists get,endget,acc,[ValWord target];eexists;exists v;split;[exact GetAt|split;[exact Get|split;[exact Original|split;[exact Lookup|split;[exact OptBody|reflexivity]]]]]. }
split.
{ intros low M Floor;exact(YbVk low(strlit "get_account")account_heap_checked _ _ _ _ FirstLookup(dec_clock ex)endget acc M Floor Get). }
split.
{ intros hp limit bs tab M H Hi Bound Layout.
destruct(YcvJ get endget acc M Get)as(ys&lx&vx&zx&Ay&Ly&Gy&Carry).
change(extra.OPT_MMAP(eval get)[Var Local(strlit "addr")]=Some ys)in Ay;rewrite Original in Ay;injection Ay as<-;rewrite Lookup in Ly;injection Ly as<-;change(evaluate(opt,mark)=(Some(panSem.Return vx),zx))in Gy;rewrite OptBody in Gy;injection Gy as<- <-.
exact(Carry hp limit bs tab H Hi Bound Layout). }
split.
{ intros hp M H Hi.
destruct(YcvK get endget acc M Get)as(ys&lx&vx&zx&Ay&Ly&Gy&Carry).
change(extra.OPT_MMAP(eval get)[Var Local(strlit "addr")]=Some ys)in Ay;rewrite Original in Ay;injection Ay as<-;rewrite Lookup in Ly;injection Ly as<-;change(evaluate(opt,mark)=(Some(panSem.Return vx),zx))in Gy;rewrite OptBody in Gy;injection Gy as<- <-.
exact(Carry hp H Hi). }
intros hp owner tab stop M H Fit O T Row.
destruct(Ycac get endget hp acc M H Fit Get)as(ys&lx&vx&zx&Ay&Ly&Gy&Carry).
rewrite Original in Ay;injection Ay as<-;rewrite Lookup in Ly;injection Ly as<-;change(evaluate(opt,mark)=(Some(panSem.Return vx),zx))in Gy;rewrite OptBody in Gy;injection Gy as<- <-.
exact(Carry owner tab stop O T Row).
Qed.
End Q7P.
Module QacK.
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
Import Qvz QBW QbU Qfe QwF.
Open Scope N_scope.
Import Qd5 Qsk Qx3 Qak QY QN QT QU QbZ Qbk Qat QaC.
Import QG3 Qvz FrameIterationWork Qeh Qfe.
Import QcZ Qto QcY Qa5 Qa8 QCo QCp Qba QFH QGK Qju Qyi QJ QiD.
Import Qa2 ProtectedGlobal Qde QGD QGh Qf9.
Import Qf5 Qd2 Qi1 Qjo QbV Qbl QQ QGW QnO QbD QZ QIN QzM QxC QdG Qe5 QaJ Qah Qac QbG Qui QqB.
Local Opaque evaluate.
Import QcP Qq5 QaK Qb4 Qay QdM Qbf Qaf QG.
Import SourceSemantics.
Import Qaj Qam Qag Qcc Qbt QbX Qbu Qao QaU Qct Qw2 Qq5 QbG QcP QD5 QnJ QjM QbC QgP QJm QcZ Qab QNd QWG Qdd QaA5 QgI Q89 QdN QA0 Qbe QcD QaA3 Qbn Qap QaG QaL Qn3 Qdj QbY QhO QQB QaA8 QjO Qax Qbj QaO Qbw QZ Qmy QaA9.
Import asm.
Import panLang.
Import Qga Q1p QVq.
Import Parameters.
Import QoM QBc QrE Qt4 Qaa QJs QJx QQv Qbv QwY Qzv QbG QjC Qaj Qav.
Import SourceSemantics Parameters.
Import QaEr Quf QKd Q9h QqG Qjx QaF QQ7 QaEv QyM QaEw.
Definition Yd9D(p:prog 64):=match p with|If _(Seq(Call _ f _)_)Skip=>bool_decide(f=strlit "set_delegation")|_=>false end.
Example empty_depth_plan:YeN(fun p=>Ylr p||Yd9D p)
(fun f=>bool_decide(f=strlit "prepare_dispatch"))YaY=true.
Proof. vm_compute;reflexivity. Qed.
Lemma Yd9E {F}(en:state 64 F) (P:state 64 F->Prop)p:
(forall s site,reached YaY en site s ->Yd3c site=false) ->Yd9D p=true ->Yd0 YaY en P p.
Proof.
intros Never Checked;unfold Yd9D in Checked;solve_mark_match Checked;apply bool_decide_spec in Checked;subst.
intros s r t At Prior Run Flow;rewrite evaluate_eqn in Run;cbn[evaluate_body]in Run.
match type of Run with context[eval s ?guard]=>destruct(eval s guard)as[[[w]| |]|]eqn:G end;try solve[injection Run as _<-;exact Prior].
destruct(negb(bool_decide(w=n2w 0)))eqn:Choice in Run.
- exfalso;lazymatch type of At with reached _ _(If ?g ?yes ?no)_=>pose proof(branch_run g yes no s w G)as Step end;rewrite Choice in Step;cbn in Step.
pose proof(reached_child _ _ _ _ _ _ At Step)as Arm.
lazymatch type of Arm with reached _ _(Seq ?a ?b) ?u=>pose proof(reached_child _ _ _ _ _ _ Arm(seq_left_run a b u))as Call end.
pose proof(Never _ _ Call)as Bad;discriminate Bad.
- rewrite evaluate_eqn in Run;injection Run as _<-;exact Prior.
Qed.
Theorem Yd9F {F}(en:state 64 F)ev msg te(P:state 64 F->Prop)r t:
(forall s t,Yy t=Yy s ->P s ->P t) ->mapped en ->FLOOKUP(globals en)(strlit "ev")=Some(ValWord ev) ->YH ev ->YdT ev ->Yj en ev 112=panSem.Word msg ->w2n msg+176<=scratchStart ->Yj en msg 8=panSem.Word te ->Yj en te 152=panSem.Word(n2w 0) ->
(forall entry,reached YaY en YaI entry ->FLOOKUP(globals entry)(strlit "ev")=Some(ValWord ev) ->Yj entry ev 112=panSem.Word msg ->P entry ->forall out fin,evaluate(YaI,entry)=(out,fin) ->Yaf out ->P fin) ->evaluate(YaY,en)=(r,t) ->Yaf r ->P en ->P t.
Proof.
intros Same M Ev Fr Cells V Ext Link Zero Data Run Flow Init.
assert(De:memaddrs en(ev+n2w 112)%w)by(rewrite(proj2 M);apply(proj2 Cells);[lia|reflexivity]).
pose proof(fun s site=>Yd3i en s ev msg te site(proj1 M)Ev De V Link Zero)as Never.
assert(Auth:Yboa en(ev+n2w 112)%w depth_authorizations).
{ apply(Ybog en ev msg M Ev Cells V Ext(proj1 Fr)).
intros p s args b ls rt At Here;pose proof(Never _ _ At)as N.
destruct p;cbn[YN]in Here;try contradiction;destruct Here as[->_];discriminate N. }
assert(Keep:Yd0 YaY en P YaY).
{ refine(Yyp _ _ P Same _ _ _ _ _ empty_depth_plan).
- intros p Q;apply orb_true_iff in Q as[Pure|Arm];[|exact(Yd9E en P p Never Arm)].
intros s out z At Prior E _;exact(Same _ _(Ydq _(@Yhb _)p Pure s z out(YP _ _(proj1 M)_ _ At)E)Prior).
- intros site f args Q Here;apply bool_decide_spec in Q;subst f.
intros s b ls rt o z At Prior Enter E Good;pose proof Enter as(vs&Args&L&_).
assert(Fn:FLOOKUP Yh(strlit "prepare_dispatch")=Some([],(YaI,One)))by(vm_compute;reflexivity).
pose proof(Yaj _ _ _ _ _ _ _ _ _(YP _ _(proj1 M)_ _ At)Fn L)as ->.
assert(Root:reached YaY en YaI(set_locals ls(dec_clock s))).
{ eapply reached_child;[exact At|];destruct site;cbn[YN]in Here;try contradiction;destruct Here as[-> ->];first[apply(called_run _ _ _ _ _ _ _ Enter)|apply(bound_run _ _ _ _ _ _ _ _ _ Enter)]. }
pose proof(proj2(Yal _ _(proj1 active_writer_table)_ en _ _(proj1 M)depth_keeps_active At))as G.
exact(Data _ Root(eq_trans G Ev) (Yboe en s ev msg site args(proj1 M)V Auth At Here)(Same s(set_locals ls(dec_clock s))eq_refl Prior)o z E Good). }
apply(Keep _ r _(reached_root _ _)Init Run);destruct r as[[| | | |v|tag ex|event]|];exact Flow||contradiction.
Qed.
End QacK.
Module QPW.
Import Base Classical.
Import words alignment.
Import extra.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Parameters SourceSemantics.
Import Ast.
Import QG QT QN QJ Qaf Qab QQ Qaj Qav QbG Qfe Qw3 Q2q QvS Qai QbE Qau QjL QAl QdL Qe9 QV1 QiW QbD QY QbC QcH QCb QU QZ QaK QbB QlW QdG.
Open Scope N_scope.
Local Opaque evaluate Yh guestAst.
Import Qap Qgp QaYU QaF Qac QaEz Qam Qc5 QgP.
Lemma Yd9G {F}(start s:state 64 F):code start=Yh ->reached QG.entry_call start preparation s ->exists en z msg ret,reached QG.entry_call start Yfv en/\
Ya en(strlit "msg")msg/\Ya en(strlit "kind")(n2w 0) /\Ya s(strlit "msg")msg/\
evaluate(Yfv,en)=(Some(panSem.Return ret),z) /\Yl s=Yl z/\clock s=clock z.
Proof.
intros C R.
destruct preparation_origins as(_&B&D).
destruct checked_child_restore_parents as(_&_&_&_&_&_&_&_&A).
destruct(Yko _ _ _ _ _ A C R eq_refl)as(u&Ready&Step).
unfold QbC.after_open_site in Step;inversion Step;subst.
destruct(Yko _ _ _ _ _ B C Ready eq_refl)as(v&Skip&Next);unfold YP9 in Next;inversion Next;subst.
match goal with E:evaluate(panLang.Skip,_)=(None,_) |- _=>rewrite evaluate_eqn in E;injection E as<- end.
destruct(Yko _ _ _ _ _ D C Skip eq_refl)as(x&Open&Call).
pose proof(YP _ _ C _ _ Open)as Cx;unfold root_open in Call;inversion Call;subst.
- exfalso;match goal with E:QJ.entry_call _ _ _ _ _ _|- _=>destruct E as(vs&_&L&_);assert(Fn:FLOOKUP Yh(strlit "frame_open")=Some([(strlit "msg",One);(strlit "kind",One)],(Yi guestFn_frame_open,One)))by(vm_compute;reflexivity);pose proof(Yaj _ _ _ _ _ _ _ _ _ Cx Fn L)as Bad;discriminate Bad end.
- match goal with E:QJ.entry_call _ _ _ _ _ _|- _=>pose proof E as(vs&Args&L&_)end.
cbn[extra.OPT_MMAP eval loc]in Args;destruct(FLOOKUP(locals x)(strlit "msg"))as[msg|]eqn:Vmsg in Args;[injection Args as<-|discriminate Args].
assert(Fn:FLOOKUP Yh(strlit "frame_open")=Some([(strlit "msg",One);(strlit "kind",One)],(Yi guestFn_frame_open,One)))by(vm_compute;reflexivity).
unfold lookup_code in L;rewrite Cx,Fn in L;destruct(_&&_)%bool eqn:Shape in L;[injection L as EQ1 EQ2 EQ3;try subst|discriminate L].
apply andb_true_iff in Shape as(_&Rel);apply bool_decide_spec in Rel;inversion Rel as[|a v aa vv Sh Rest];subst;destruct(Yfh msg(eq_sym Sh))as[m ->].
match goal with Run:evaluate(_,?en)=(Some(panSem.Return ?rv),?z) |- _=>exists en,z,m,rv end.
split;[eapply reached_child;[exact Open|eapply bound_run;eassumption]|].
split;[vm_compute;reflexivity|split;[vm_compute;reflexivity|split;[unfold Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact Vmsg|auto]]].
Qed.
Import QiZ Qcx Qby.
Theorem Yd9H input ctxt s0 k s child lower:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
YD QG.entry_call start(lower+1) ->YC QG.entry_call start(lower+1) ->reached QG.entry_call start preparation s ->lower<=clock s ->YF s child ->exists en msg,reached QG.entry_call start Yfv en/\Ya en(strlit "msg")msg/\
Yj s child 112=panSem.Word msg/\w2n msg+176<=scratchStart/\
(forall a,w2n a<scratchStart ->memory s a=memory en a).
Proof.
intros D start U P At Time Active.
assert(C:code start=Yh)by exact(evaluate_decls_functions _ guestAst s0 D).
assert(M:mapped start)by(split;[exact C|exact(YR guestAst _ s0 D)]).
assert(B:base_addr start=n2w sourceBase)by exact(Yae _ _ _ D).
destruct(Yd9G start s C At)as(en&z&msg&ret&Open&Msg&Kind&Arg&Run&End&Clock).
destruct(Ycwt start s lower M B U P At Time)as(m&Arg' &Ext);unfold Ya in Arg,Arg';rewrite Arg in Arg';injection Arg' as<-.
pose proof(path_mapped _ _ _ _ M Open)as Me;pose proof(YWU en z _ Run)as Tick.
destruct(Y3I start en(lower+1)M B U P Open ltac:(lia))as(hp&fp&sp& (Hp&Fp&Sp) &Lo&Hi&Floor&Order&Top&Ah&Af&As_).
pose proof(Yez input ctxt s0 k QG.entry_call Yfv en(strlit "cur_cont")D Open ltac:(cbn;auto))as Cur.
destruct(Yez input ctxt s0 k QG.entry_call Yfv en(strlit "ev")D Open ltac:(cbn;auto))as(parent&Ev).
assert(Gap:w2n msg+176<=w2n fp)by lia;assert(Room:w2n msg+176<=dimword 64)by(pose proof(w2n_lt fp);lia).
set(len:=Yaa(memory en)msg 120);pose proof(Ybp en msg 120)as L;destruct(Yj en msg 40)as[g]eqn:G;destruct(Yj en msg 48)as[bank]eqn:Bank.
pose proof(YGE en z parent msg fp sp len _ Me Ev Msg Fp Sp Order(or_introl Gap)Room L Run)as Len.
destruct(YTD en z parent(n2w 0)msg fp sp len g bank _ Me Ev Cur Kind Msg Fp Sp Order(or_introl Gap)Room L Len G Bank Run)as(f&_&_&Ef&_&Field&_).
pose proof(Yez input ctxt s0 k QG.entry_call Yfv en(strlit "evm_empty")D Open ltac:(cbn;auto))as Empty.
destruct(YVm en z parent(n2w 0)msg hp fp sp ret Me Empty(conj Hp(conj Fp Sp))
(conj Lo(conj Hi(conj Floor(conj Order(conj Top(conj Ah(conj Af As_))))))) (or_introl Gap)Room Len Ev Cur Kind Msg Run)as(_&Keep&_).
unfold YF in Active;rewrite(f_equal(@globals _ _)End:globals s=globals z),Ef in Active;injection Active as<-.
exists en,msg;split;[exact Open|split;[exact Msg|]].
rewrite(f_equal(@memory _ _)End:memory s=memory z);split;[unfold Yj;now rewrite(f_equal(@memory _ _)End:memory s=memory z)|auto].
Qed.
Theorem Yd9I input ctxt s0 k s child lower:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
YD QG.entry_call start(lower+1) ->YC QG.entry_call start(lower+1) ->reached QG.entry_call start preparation s ->lower<=clock s ->YF s child ->exists msg,Yj s child 112=panSem.Word msg/\w2n msg+176<=scratchStart.
Proof.
intros D start U P At Time Active.
destruct(Yd9H input ctxt s0 k s child lower D U P At Time Active)as(en&msg&_&_&V&Ext&_).
exists msg;auto.
Qed.
End QPW.
Module QacL.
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
Import QcZ QYC Qk5 QQ QnO QQJ QFf QbY Qgp Qc7 QbD QYE QbH Qaw QaC QaZZ QaA9.
Theorem Yd9J {F} (s t:state 64 F)parent kind msg ret:mapped s ->Y8 s ->w2n msg+176<=scratchStart ->FLOOKUP(globals s) (strlit "ev")=Some(ValWord parent) ->Yqo s ->Ya s(strlit "kind")kind ->Ya s(strlit "msg")msg ->evaluate(Yi guestFn_frame_open,s)=(Some(panSem.Return ret),t) ->exists child rec,ret=ValWord child/\ FLOOKUP(globals t)(strlit "ev")=Some(ValWord child) /\
FLOOKUP(globals t)(strlit "cur_cont")=Some(ValWord rec) /\ w2n rec+104<=w2n child/\ YdT child/\Yj t child 112=panSem.Word msg/\scratchStart<=w2n rec/\(rec+n2w 16)%w<>(msg+n2w 48)%w.
Proof.
intros Map Arenas Range Ev Cont K Msg E.
destruct(YaXc s t parent kind msg ret Ev Cont K Msg E)as(active&rec&prev&Ret&Global&_).
destruct(returned_decl _ _ _ _ _ _ _ E)as(pv&last&Read&Body& ->).
change(FLOOKUP(globals s) (strlit "ev")=Some pv)in Read;rewrite Ev in Read;injection Read as<-.
destruct(Ybb _ _ _ _ _ _ _ _ Body)as(vs&pc&ls&sh&val&u&z&Args&Lookup&New&Tail& ->).
assert(Arg:vs=[ValWord msg]).
{ cbn[extra.OPT_MMAP eval set_var set_locals locals]in Args;rewrite FLOOKUP_UPDATE in Args;cbn in Args;rewrite Msg in Args;injection Args as<-;reflexivity. }
subst vs.
assert(Fn:FLOOKUP Yh(strlit "frame_new")=Some([(strlit "msg",One)],(Yi guestFn_frame_new,One)))by(vm_compute;reflexivity).
unfold lookup_code in Lookup;cbn[set_var set_locals code]in Lookup;rewrite(proj1 Map),Fn in Lookup;destruct(_&&_)%bool in Lookup;[injection Lookup as<- <- <-|discriminate Lookup].
lazymatch type of New with evaluate(_,?st)=_=>set(entry:=st)in New end.
destruct(Yd0l entry u msg val Map eq_refl New)as(child& -> &Arena&Cells&Field).
lazymatch type of Tail with evaluate(_,?st)=_=>set(v:=st)in Tail end.
assert(Ch:Ya v(strlit "child")child)by(unfold v,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity).
pose proof(YYH _ _ checked_open_return v z child ret Ch Tail)as Result.
rewrite Result in Ret;injection Ret as<-.
assert(Cv:code v=Yh)by exact(eq_trans(evaluate_code_invariant _ _ _ _ New) (proj1 Map)).
assert(Av:Y8 v)by exact(YbQp entry u _ Map Arenas New Logic.I).
destruct(YbQq v z child parent kind msg ret Cv Av Arena(YaXa _ _ _ _(Cont:Yqo entry)New))as(ptr&Cur&Floor);try exact Ch;try exact Tail;try solve[unfold v,Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;assumption||reflexivity].
destruct(Yd0m s _ parent kind msg ret Map Ev Cont K Msg E)as(actual&record&Eq&Act&Active&Gap&Geom&Stored).
rewrite Result in Eq;injection Eq as<-;change(FLOOKUP(globals z)(strlit "cur_cont")=Some(ValWord record))in Active;rewrite Cur in Active;injection Active as<-.
exists child,ptr;split;[exact Result|split;[exact Act|split;[exact Cur|split;[exact Gap|split;[exact Geom|split;[exact Stored|]]]]]].
split;[exact Floor|].
intro Eq;apply(f_equal w2n)in Eq;rewrite !Yq in Eq by(unfold scratchStart in Range,Floor;pose proof(proj1 Geom);change(dimword 64)with 18446744073709551616 in*;lia);lia.
Qed.
End QacL.
Module QacM.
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
Import Qvz QBW QbU Qfe QwF.
Open Scope N_scope.
Import Qd5 Qsk Qx3 Qak QY QN QT QU QbZ Qbk Qat QaC.
Import QG3 Qvz FrameIterationWork Qeh Qfe.
Import QcZ Qto QcY Qa5 Qa8 QCo QCp Qba QFH QGK Qju Qyi QJ QiD.
Import Qa2 ProtectedGlobal Qde QGD QGh Qf9.
Import Qf5 Qd2 Qi1 Qjo QbV Qbl QQ QGW QnO QbD QZ QIN QzM QxC QdG Qe5 QaJ Qah Qac QbG Qui QqB.
Local Opaque evaluate.
Import QcP Qq5 QaK Qb4 Qay QdM Qbf Qaf QG.
Import SourceSemantics.
Import Qaj Qam Qag Qcc Qbt QbX Qbu Qao QaU Qct Qw2 Qq5 QbG QcP QD5 QnJ QjM QbC QgP QJm QcZ Qab QNd QWG Qdd QaA5 QgI Q89 QdN QA0 Qbe QcD QaA3 Qbn Qap QaG QaL Qn3 Qdj QbY QhO QQB QaA8 QjO Qax Qbj QaO Qbw QZ Qmy QaA9.
Import asm.
Import panLang.
Import Qga Q1p QVq.
Import Parameters.
Import QoM QBc QrE Qt4 Qaa QJs QJx QQv Qbv QwY Qzv QbG QjC Qaj Qav.
Import SourceSemantics Parameters.
Import QaEu.
Import QaF Qjx Qi0 QaMv Qabw QUh QiV.
Import Qvz QBW QbU Qfe QwF Qto QcY Qa5 Qa8 QCo QCp Qba QFH QGK Qju Qyi QJ QiD.
Import Qa2 ProtectedGlobal Qde QGD QGh Qf9.
Import Qf5 Qd2 Qi1 Qjo QbV Qbl QQ QGW QnO QbD Qui QqB Qaj Qam Qct Qw2 Qq5 QbG QcP QD5 QnJ QjM QbC QgP QJm QcZ Qab QNd QhO QQB QaA8 QjO Qax Qbj QaO Qbw QZ Qmy QaA9 Qga Q1p QVq QoM QBc QrE Qt4 QJs QJx QaEr Quf QKd QqG QCM QNJ QNZ QtK QXw QaEw QaEx QaEy QaEv QQ7 QaF3 Qno QVN QaF6 Qau QaAa Qkx QwG QqJ Qai QbE Qe2 Qa5t Qc7 QdA QcD QacK QbY QaP QyM QNF QaM Qb4 QaB Qe8 QaN QCb QSV QAl QPW QaYU QacL Qg2 Qcf QgE Qaa.
Theorem Yd9K input ctxt s0 k lower s:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
YD QG.entry_call start(lower+1) ->YC QG.entry_call start(lower+1) ->reached QG.entry_call start preparation s ->lower<=clock s ->exists rec,FLOOKUP(globals s)(strlit "cur_cont")=Some(ValWord rec) /\scratchStart<=w2n rec.
Proof.
intros D start U P Site Time.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YR guestAst _ s0 D)]).
pose proof(Yae _ _ _ D)as B.
destruct(Yd9G start s(proj1 M)Site)as(op&z&msg&ret&Open&Arg&K&Msg&Run&End&Clock).
destruct(Ycwt start s lower M B U P Site Time)as(m&W&Ext);unfold Ya in W,Msg;rewrite Msg in W;injection W as<-.
pose proof(YWU op z ret Run)as Tick;pose proof(Y3I start op(lower+1)M B U P Open ltac:(lia))as Arena.
pose proof(Yez input ctxt s0 k QG.entry_call Yfv op(strlit "cur_cont")D Open ltac:(cbn;auto))as Cur.
destruct(Yez input ctxt s0 k QG.entry_call Yfv op(strlit "ev")D Open ltac:(cbn;auto))as(parent&Ev).
destruct(Yd9J op z parent(n2w 0)msg ret(path_mapped _ _ _ _ M Open)Arena Ext Ev Cur K Arg Run)as(ch&rec&_&_&R&_&_&_&Low&_).
exists rec;rewrite(f_equal(@globals _ _)End:globals s=globals z);auto.
Qed.
End QacM.
Module QacN.
Import Base.
Import panLang.
Import panSem panProps.
Import Qbj Qds QJ Qbu Qah.
Open Scope N_scope.
Theorem Yd9L {F}(root:prog 64)(start:state 64 F)
(P:state 64 F->Prop)g b:
(forall s t,Yy t=Yy s ->P s ->P t) ->ordinary_with_bytes b=true ->Yd0 root start P b ->forall s q t,reached root start(While g b)s ->P s ->reached(While g b)s q t ->exists head,reached root start(While g b)head/\P head/\
((q=While g b/\t=head) \/
(reached root start b(dec_clock head) /\P(dec_clock head) /\reached b(dec_clock head)q t)).
Proof.
intros Same Ordinary Body s;remember(clock s)as fuel;revert s Heqfuel.
induction fuel as[fuel IH]using(well_founded_induction N.lt_wf_0).
intros s ->q t Head Live At.
destruct(Ya2 _ _ _ _ At)as[(<- & <-)|(body&u&Edge&Within)].
- exists s;repeat first[assumption|reflexivity|left|split].
- inversion Edge;subst.
+exists s;split;[exact Head|split;[exact Live|right]].
exact(conj(reached_child _ _ _ _ _ _ Head Edge)
(conj(Same s(dec_clock s)eq_refl Live)Within)).
+assert(StepBody:reached root start b(dec_clock s)).
{ eapply reached_child;[exact Head|eapply while_body_run;eassumption]. }
assert(Initial:P(dec_clock s))by exact(Same s(dec_clock s)eq_refl Live).
assert(Iteration:evaluate(b,dec_clock s)=(None,u)).
{ match goal with Run:evaluate(b,dec_clock s)=(?result,u),Next:?result=None \/?result=Some Continue|-_=>pose proof(YfT b Ordinary _ _ _ Run)as Outcome;destruct Next as[-> | ->];[exact Run|contradiction]end. }
assert(Decrease:clock u<clock s).
{ pose proof(evaluate_clock _ _ _ _ Iteration)as Le;change(clock u<=clock s-1)in Le;lia. }
exact(IH(clock u)Decrease u eq_refl q t(reached_child _ _ _ _ _ _ Head Edge)
(Body _ _ _ StepBody Initial Iteration Logic.I)Within).
Qed.
End QacN.
Module QacO.
Import Base Classical.
Import words.
Import string.
Import finite_map.
Import mlstring.
Import panLang.
Import panSem.
Import Ast.
Import QN QJ Qaf QaO Qax Qbj Qbw Qds Qbu QacN QdN Qah Qao Qa4.
Section Prefix.
Variables(mark:prog 64->bool)(allow:funname->bool)(leaf:prog 64->bool)(callee:funname->bool).
Fixpoint reached_prefix_check(p:prog 64):bool:=if excludes_site mark allow p then true else match p with|Dec _ _ _ b=>reached_prefix_check b|Seq a b=>reached_prefix_check a&&reached_prefix_check b&&(excludes_site mark allow b||YeN leaf callee a)
|If _ a b=>reached_prefix_check a&&reached_prefix_check b|While _ b=>reached_prefix_check b&&ordinary_with_bytes b&&YeN leaf callee b|DecCall _ _ f _ b=>allow f&&(excludes_site mark allow b||callee f) &&reached_prefix_check b|Call(Some(_,None))f _=>allow f|_=>false end.
Context {F:Type}(root:prog 64)(start:state 64 F)(P:state 64 F->Prop).
Hypothesis same:forall s t,Yy t=Yy s ->P s ->P t.
Hypothesis leaves:forall p,leaf p=true ->Yd0 root start P p.
Hypothesis calls:forall p f args,callee f=true ->YN p f args ->YcF root start P p f args.
Hypothesis closed:forallb(YaG mark allow)(functions guestAst)=true.
Theorem reached_prefix_sound p:reached_prefix_check p=true ->forall s q t,code s=Yh ->reached root start p s ->P s ->reached p s q t ->mark q=true ->P t.
Proof.
induction p;intros Check st site fin C Root Init At Mark;cbn[reached_prefix_check]in Check;match type of Check with context[if ?test then _ else _]=>destruct test eqn:Safe end;try solve[pose proof(YaU mark allow closed _ _ _ _ C Safe At);congruence];try discriminate Check;destruct(Ya2 _ _ _ _ At)as[(_& ->)|(x&u&Edge&Tail)];try exact Init;pose proof(Yfi _ _ _ _ C Edge)as Cu;pose proof(reached_child _ _ _ _ _ _ Root Edge)as Next;repeat rewrite andb_true_iff in Check.
- inversion Edge;subst;eapply IHp;[exact Check|exact Cu|exact Next|exact(same st(set_var m val st)eq_refl Init)|exact Tail|exact Mark].
- destruct Check as((L&R) &Prefix);inversion Edge;subst.
+eapply IHp1;eassumption.
+eapply IHp2;[exact R|exact Cu|exact Next| |exact Tail|exact Mark].
apply orb_true_iff in Prefix as[Bad|Good];[pose proof(YaU mark allow closed _ _ _ _ Cu Bad Tail);congruence|].
eapply(Yyp root start P same leaf callee leaves calls _ Good);[eapply reached_child;[exact Root|apply seq_left_run]|exact Init|eassumption|exact Logic.I].
- destruct Check as(L&R);inversion Edge;subst;match type of Tail with reached(if ?g then _ else _)_ _ _=>destruct g end;[eapply IHp1|eapply IHp2];eassumption.
- destruct Check as((Prefix&Ordinary) &Body).
destruct(Yd9L root start P e p same Ordinary(Yyp root start P same leaf callee leaves calls _ Body)st site fin Root Init At)as(head&AtHead&Live& [(_& ->)|(BodyAt&BodyLive&InBody)]).
+exact Live.
+assert(StartCode:code start=Yh)by(rewrite<-(Ylt _ _ _ _ Root);exact C).
exact(IHp Prefix _ _ _(YP _ _ StartCode _ _ BodyAt)BodyAt BodyLive InBody Mark).
- destruct o as[[dst[handler|]]|];try discriminate Check;inversion Edge;subst.
match goal with E:QJ.entry_call _ _ _ _ _ _|- _=>pose proof(Yer mark allow closed _ _ _ _ _ _ C E Check)as Off end.
pose proof(YaU mark allow closed _ _ _ _ Cu Off Tail);congruence.
- destruct Check as((Allowed&Effect) &Rest);inversion Edge;subst.
+match goal with E:QJ.entry_call _ _ _ _ _ _|- _=>pose proof(Yer mark allow closed _ _ _ _ _ _ C E Allowed)as Off end.
pose proof(YaU mark allow closed _ _ _ _ Cu Off Tail);congruence.
+apply orb_true_iff in Effect as[Excluded|Paid].
{ pose proof(YaU mark allow closed _ _ _ _ Cu Excluded Tail);congruence. }
eapply IHp;[exact Rest|exact Cu|exact Next| |exact Tail|exact Mark].
lazymatch goal with E:QJ.entry_call _ _ _ _ _ _,B:evaluate(_,_)=(Some(panSem.Return _),?z) |- _=>lazymatch goal with|-P ?endp=>apply(same z endp eq_refl)end;eapply(calls(DecCall m(shape_of val)m0 l x)m0 l Paid(conj eq_refl eq_refl));[exact Root|exact Init|exact E|exact B|exact Logic.I]end.
Qed.
End Prefix.
End QacO.
Module QacP.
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
Import Qvz QBW QbU Qfe QwF.
Open Scope N_scope.
Import Qd5 Qsk Qx3 Qak QY QN QT QU QbZ Qbk Qat QaC.
Import QG3 Qvz FrameIterationWork Qeh Qfe.
Import QcZ Qto QcY Qa5 Qa8 QCo QCp Qba QFH QGK Qju Qyi QJ QiD.
Import Qa2 ProtectedGlobal Qde QGD QGh Qf9.
Import Qf5 Qd2 Qi1 Qjo QbV Qbl QQ QGW QnO QbD QZ QIN QzM QxC QdG Qe5 QaJ Qah Qac QbG Qui QqB.
Local Opaque evaluate.
Import QcP Qq5 QaK Qb4 Qay QdM Qbf Qaf QG.
Import SourceSemantics.
Import Qaj Qam Qag Qcc Qbt QbX Qbu Qao QaU Qct Qw2 Qq5 QbG QcP QD5 QnJ QjM QbC QgP QJm QcZ Qab QNd QWG Qdd QaA5 QgI Q89 QdN QA0 Qbe QcD QaA3 Qbn Qap QaG QaL Qn3 Qdj QbY QhO QQB QaA8 QjO Qax Qbj QaO Qbw QZ Qmy QaA9.
Import asm.
Import panLang.
Import Qga Q1p QVq.
Import Parameters.
Import QoM QBc QrE Qt4 Qaa QJs QJx QQv Qbv QwY Qzv QbG QjC Qaj Qav.
Import SourceSemantics Parameters.
Import QaEr Quf QKd QqG QCM QNJ QNZ QtK QQ7 QaEu QaP QaEv QacO QaEw Qbr Qad Qae.
Definition Yd9M:=List.map strlit["get_pre_state_account";"is_account_alive";"ext_code_of"].
End QacP.
Module QacQ.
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
Import Qvz QBW QbU Qfe QwF.
Open Scope N_scope.
Import Qd5 Qsk Qx3 Qak QY QN QT QU QbZ Qbk Qat QaC.
Import QG3 Qvz FrameIterationWork Qeh Qfe.
Import QcZ Qto QcY Qa5 Qa8 QCo QCp Qba QFH QGK Qju Qyi QJ QiD.
Import Qa2 ProtectedGlobal Qde QGD QGh Qf9.
Import Qf5 Qd2 Qi1 Qjo QbV Qbl QQ QGW QnO QbD QZ QIN QzM QxC QdG Qe5 QaJ Qah Qac QbG Qui QqB.
Local Opaque evaluate.
Import QcP Qq5 QaK Qb4 Qay QdM Qbf Qaf QG.
Import SourceSemantics.
Import Qaj Qam Qag Qcc Qbt QbX Qbu Qao QaU Qct Qw2 Qq5 QbG QcP QD5 QnJ QjM QbC QgP QJm QcZ Qab QNd QWG Qdd QaA5 QgI Q89 QdN QA0 Qbe QcD QaA3 Qbn Qap QaG QaL Qn3 Qdj QbY QhO QQB QaA8 QjO Qax Qbj QaO Qbw QZ Qmy QaA9.
Import asm.
Import panLang.
Import Qga Q1p QVq.
Import Parameters.
Import QoM QBc QrE Qt4 Qaa QJs QJx QQv Qbv QwY Qzv QbG QjC Qaj Qav.
Import SourceSemantics Parameters.
Import QaEu.
Import QaF Qjx Qi0 QaMv Qabw QUh.
Import Qvz QBW QbU Qfe QwF Qto QcY Qa5 Qa8 QCo QCp Qba QFH QGK Qju Qyi QJ QiD.
Import Qa2 ProtectedGlobal Qde QGD QGh Qf9.
Import Qf5 Qd2 Qi1 Qjo QbV Qbl QQ QGW QnO QbD Qui QqB Qaj Qam Qct Qw2 Qq5 QbG QcP QD5 QnJ QjM QbC QgP QJm QcZ Qab QNd QhO QQB QaA8 Qax Qbj QaO Qbw QZ Qmy QaA9 Qga Q1p QVq QoM QBc QrE Qt4 QJs QJx QaEr Quf QKd QqG QCM QNJ QtK QXw QaEw QaEx QaEy QaEv QQ7 QaF3 Qno QVN QaF6 Qau QaAa Qkx QwG QqJ Qai QbE Qe2 Qa5t Qc7 QdA QcD QacK QbY QaP QyM QNF QaM Qb4 QaB Qe8 QaN QCb QSV QAl QPW QaYU QacL Qg2 Qcf QgE Qaa QacM QaYR Qc6 Qgg QvB Qdm QiV Qan Qbr Qad Qae QwY QNZ Qcz Qrh QacP QjO.
Definition Yd9N(p:prog 64):=match p with|Call _ f xs|DecCall _ _ f xs _=>bool_decide(f=strlit "htab_set")&&YcNa warm_addresses xs|_=>false end.
Definition Yd9O:=Eval vm_compute in grow_preparation 16 Yd9M.
Definition Yd9P(f:funname):=existsb(fun g=>bool_decide(f=g))Yd9O.
Definition Yd9Q f:=Yd9P f&&match FLOOKUP Yh f with|Some(_,(p,_))=>YeN Ylr(call_frame_check YcwY YcwX 16 15)p|None=>false end.
Example prior_query_writers:forallb Yd9Q Yd9M=true/\
forallb(YaG Yd9N Yd9P)(functions guestAst)=true.
Proof. vm_compute;split;reflexivity. Qed.
End QacQ.
Module QacR.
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
Import Qvz QBW QbU Qfe QwF.
Open Scope N_scope.
Import Qd5 Qsk Qx3 Qak QY QN QT QU QbZ Qbk Qat QaC.
Import QG3 Qvz FrameIterationWork Qeh Qfe.
Import QcZ Qto QcY Qa5 Qa8 QCo QCp Qba QFH QGK Qju Qyi QJ QiD.
Import Qa2 ProtectedGlobal Qde QGD QGh Qf9.
Import Qf5 Qd2 Qi1 Qjo QbV Qbl QQ QGW QnO QbD QZ QIN QzM QxC QdG Qe5 QaJ Qah Qac QbG Qui QqB.
Local Opaque evaluate.
Import QcP Qq5 QaK Qb4 Qay QdM Qbf Qaf QG.
Import SourceSemantics.
Import Qaj Qam Qag Qcc Qbt QbX Qbu Qao QaU Qct Qw2 Qq5 QbG QcP QD5 QnJ QjM QbC QgP QJm QcZ Qab QNd QWG Qdd QaA5 QgI Q89 QdN QA0 Qbe QcD QaA3 Qbn Qap QaG QaL Qn3 Qdj QbY QhO QQB QaA8 QjO Qax Qbj QaO Qbw QZ Qmy QaA9.
Import asm.
Import panLang.
Import Qga Q1p QVq.
Import Parameters.
Import QoM QBc QrE Qt4 Qaa QJs QJx QQv Qbv QwY Qzv QbG QjC Qaj Qav.
Import SourceSemantics Parameters.
Import QaEu.
Import QaF Qjx Qi0 QaMv Qabw QUh.
Import Qvz QBW QbU Qfe QwF Qto QcY Qa5 Qa8 QCo QCp Qba QFH QGK Qju Qyi QJ QiD.
Import Qa2 ProtectedGlobal Qde QGD QGh Qf9.
Import Qf5 Qd2 Qi1 Qjo QbV Qbl QQ QGW QnO QbD Qui QqB Qaj Qam Qct Qw2 Qq5 QbG QcP QD5 QnJ QjM QbC QgP QJm QcZ Qab QNd QhO QQB QaA8 Qax Qbj QaO Qbw QZ Qmy QaA9 Qga Q1p QVq QoM QBc QrE Qt4 QJs QJx QaEr Quf QKd QqG QCM QNJ QtK QXw QaEw QaEx QaEy QaEv QQ7 QaF3 Qno QVN QaF6 Qau QaAa Qkx QwG QqJ Qai QbE Qe2 Qa5t Qc7 QdA QcD QacK QbY QaP QyM QNF QaM Qb4 QaB Qe8 QaN QCb QSV QAl QPW QaYU QacL Qg2 Qcf QgE Qaa QacM QaYR Qc6 Qgg QvB Qdm QiV Qan Qbr Qad Qae QwY QNZ Qcz Qrh QacP QjO QacQ.
Section Prewarm.
Context {F:Type}(en:state 64 F)(a:word 64)(initial:word_lab 64).
Hypothesis C:code en=Yh.
Hypothesis Spatial:forall site st leaf ys b l sh,reached YaI en site st ->YN site leaf ys ->YcwX leaf=true ->QJ.entry_call st leaf ys b l sh ->Ye0 b(set_locals l(dec_clock st))a.
Hypothesis Semantic:forall site name ys,YcwY name=true ->YN site name ys ->Yd9N site=false ->YcF YaI en(YmB a initial)site name ys.
End Prewarm.
End QacR.
Module QacS.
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
Import Qvz QBW QbU Qfe QwF.
Open Scope N_scope.
Import Qd5 Qsk Qx3 Qak QY QN QT QU QbZ Qbk Qat QaC.
Import QG3 Qvz FrameIterationWork Qeh Qfe.
Import QcZ Qto QcY Qa5 Qa8 QCo QCp Qba QFH QGK Qju Qyi QJ QiD.
Import Qa2 ProtectedGlobal Qde QGD QGh Qf9.
Import Qf5 Qd2 Qi1 Qjo QbV Qbl QQ QGW QnO QbD QZ QIN QzM QxC QdG Qe5 QaJ Qah Qac QbG Qui QqB.
Local Opaque evaluate.
Import QcP Qq5 QaK Qb4 Qay QdM Qbf Qaf QG.
Import SourceSemantics.
Import Qaj Qam Qag Qcc Qbt QbX Qbu Qao QaU Qct Qw2 Qq5 QbG QcP QD5 QnJ QjM QbC QgP QJm QcZ Qab QNd QWG Qdd QaA5 QgI Q89 QdN QA0 Qbe QcD QaA3 Qbn Qap QaG QaL Qn3 Qdj QbY QhO QQB QaA8 QjO Qax Qbj QaO Qbw QZ Qmy QaA9.
Import asm.
Import panLang.
Import Qga Q1p QVq.
Import Parameters.
Import QoM QBc QrE Qt4 Qaa QJs QJx QQv Qbv QwY Qzv QbG QjC Qaj Qav.
Import SourceSemantics Parameters.
Import QaEr Quf QKd QqG QCM QNJ QNZ QtK QQ7 QaEu QaP QaEv QacO QaEw Qbr Qad Qae QacP QZ.
Lemma Yd9R {F}(s:state 64 F)f args b ls rt ev addr:code s=Yh ->FLOOKUP(globals s)(strlit "ev")=Some(ValWord ev) ->YdT ev ->(forall i,List.In i[64;72;184;192] ->addr<>(ev+n2w i)%w) ->Yo4 f=true ->QJ.entry_call s f args b ls rt ->Ye0 b(set_locals ls(dec_clock s))addr.
Proof.
intros C Ev Cells Below Fee Enter;assert(Member:fee_member f=true)by(unfold fee_member;rewrite Fee;reflexivity).
pose proof(Yer YbRN fee_member fee_store_table s f args b ls rt C Enter Member)as Region.
assert(NoChange:keeps_key(strlit "ev")Ymw b=true).
{ apply(YAn _ _(proj1 active_writer_table)_ _ _ _ _ _ C Enter).
unfold Yo4 in Fee;apply Bool.orb_true_iff in Fee as[F1|F2];[apply bool_decide_spec in F1;subst f|apply bool_decide_spec in F2;subst f];vm_compute;reflexivity. }
set(en:=set_locals ls(dec_clock s))in*;split.
- intros a e q dst v At D V;pose proof(YaU _ _ fee_store_table _ en _ q C Region At)as Check.
change(negb(YbRM a e)=false)in Check;apply Bool.negb_false_iff in Check.
destruct(YbRO a e Check)as(i&I& -> &Sc);destruct(Yae7 _ _ _ Sc V)as(w& ->).
pose proof(proj2(Yal _ _(proj1 active_writer_table)_ en _ _ C NoChange At))as G.
rewrite(YdC q _ ev i(eq_trans G Ev))in D;injection D as<-;split;[|exact Logic.I].
exact(Below i I).
- intros a e q dst At;pose proof(YaU _ _ fee_store_table _ en _ q C Region At)as Bad;discriminate Bad.
Qed.
End QacS.
Module QacT.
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
Import Qvz QBW QbU Qfe QwF.
Open Scope N_scope.
Import Qd5 Qsk Qx3 Qak QY QN QT QU QbZ Qbk Qat QaC.
Import QG3 Qvz FrameIterationWork Qeh Qfe.
Import QcZ Qto QcY Qa5 Qa8 QCo QCp Qba QFH QGK Qju Qyi QJ QiD.
Import Qa2 ProtectedGlobal Qde QGD QGh Qf9.
Import Qf5 Qd2 Qi1 Qjo QbV Qbl QQ QGW QnO QbD QZ QIN QzM QxC QdG Qe5 QaJ Qah Qac QbG Qui QqB.
Local Opaque evaluate.
Import QcP Qq5 QaK Qb4 Qay QdM Qbf Qaf QG.
Import SourceSemantics.
Import Qaj Qam Qag Qcc Qbt QbX Qbu Qao QaU Qct Qw2 Qq5 QbG QcP QD5 QnJ QjM QbC QgP QJm QcZ Qab QNd QWG Qdd QaA5 QgI Q89 QdN QA0 Qbe QcD QaA3 Qbn Qap QaG QaL Qn3 Qdj QbY QhO QQB QaA8 QjO Qax Qbj QaO Qbw QZ Qmy QaA9.
Import asm.
Import panLang.
Import Qga Q1p QVq.
Import Parameters.
Import QoM QBc QrE Qt4 Qaa QJs QJx QQv Qbv QwY Qzv QbG QjC Qaj Qav.
Import SourceSemantics Parameters.
Import QaEr Quf QKd QqG QCM QNJ QNZ QtK QQ7 QaEu QaP QaEv Qc6 Qgg QvB QaMq Qa4 Qbf QaMn Qvu QaMu Qi0 QaMo QaYR QacR QacQ QacP QacS QeD Qqq Qbm QgG QaY.
Theorem Yd9S input ctxt s0 k s t addr:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start Ygj s ->scratchStart<=w2n addr ->evaluate(Ygj,s)=(None,t) ->memory t addr=memory s addr.
Proof.
intros D start Root Floor Run.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YR guestAst _ s0 D)]).
pose proof(YP _ _(proj1 M)_ _ Root)as C.
destruct(Yc5 s t(Some(strlit "a"))_ _ Run)as(p&l&sh&v&z&Enter&Body&Exit&_).
pose proof Enter as(args&Args&Look&Tick).
assert(Fn:FLOOKUP Yh(strlit "acct_empty")=Some([],(Yi guestFn_acct_empty,One)))by(vm_compute;reflexivity).
pose proof(Yaj _ _ _ _ _ _ _ _ _ C Fn Look)as ->.
set(en:=set_locals l(dec_clock s))in*.
assert(At:reached QG.entry_call start(Yi guestFn_acct_empty)en)by(eapply reached_child;[exact Root|eapply called_run;exact Enter]).
destruct(YKa _ _ _ _ _ _ _ _ _ _ At Body)as(vs&b&ls&rt&val&mid&last&A&L&Re&Make&_&Tail&Close).
lazymatch type of A with extra.OPT_MMAP _ ?xs=_=>assert(Site:YN(Yi guestFn_acct_empty)(strlit "acct_new")xs)by(split;reflexivity)end.
lazymatch type of Site with YN _ _ ?xs=>assert(Entry:QJ.entry_call en(strlit "acct_new")xs b ls rt)end.
{ exists vs;split;[exact A|split;[exact L|eapply Yao3;exact Body]]. }
assert(G:YhR start(strlit "empty_trie_root"))by(change(YhR s0(strlit "empty_trie_root"));eapply(Y1A _ guestAst _ s0 false);[discriminate|exact D|vm_compute;reflexivity]).
pose proof(Ybo9 start en _ _ b ls rt addr M(Yae _ _ _ D)G At Site Entry Floor)as Foot.
assert(Ce:code en=Yh)by exact C.
pose proof(Yg3 _(set_locals ls(dec_clock en))addr Ce Foot(_,_) (reached_root _ _) (Qbt.checked_callee _ _ _ _ _ _ Ce Entry)_ _ Make)as Keep.
change(memory(Yl t)addr=memory s addr);rewrite Exit,Close,(YjL _ _ _ _ Tail);exact Keep.
Qed.
End QacT.
Module QOQ.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT Qaw Qad Qae QQ QU Qbc QBA Qtq Qfu Qam.
Open Scope N_scope.
Local Opaque Yh guestAst evaluate.
Import QxK QAc Qc5 QbJ QaB QaS Qag Qqq QHX Q28 Q1U Qfj Qdk QvJ.
Import SourceSemantics Parameters.
Import Qaf QG Qav QJ QQ Qac QacT QgG Qbu.
Theorem Yd9T input ctxt s0 k s t ret:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start(Yi guestFn_get_account)s ->evaluate(Yi guestFn_get_account,s)=(Some(panSem.Return ret),t) ->exists args ls result z,extra.OPT_MMAP(eval s)[loc "addr"]=Some args/\lookup_code Yh(strlit "get_account_optional")args=Some(Yi guestFn_get_account_optional,(ls,One)) /\
evaluate(Yi guestFn_get_account_optional,set_locals ls(dec_clock s))=(Some(panSem.Return result),z) /\
forall a,scratchStart<=w2n a ->memory t a=memory z a.
Proof.
intros D start Site Run.
assert(C:code start=Yh)by exact(evaluate_decls_functions _ guestAst s0 D).
pose proof(YP _ _ C _ _ Site)as Cs;rewrite Yv1 in Site,Run.
destruct(YKa _ _ _ _ _ _ _ _ _ _ Site Run)as(args&pc&ls&rt&val&z&last&A&L&_&Get&Post&Tail&Final).
assert(Fn:FLOOKUP Yh(strlit "get_account_optional")=Some([(strlit "addr",One)],(Yi guestFn_get_account_optional,One)))by(vm_compute;reflexivity).
rewrite Cs in L;pose proof L as LL;unfold lookup_code in LL;rewrite Fn in LL;destruct(_&&_)%bool in LL;[injection LL as<- _<-|discriminate LL].
exists args,ls,val,z;split;[exact A|split;[exact L|split;[exact Get|]]];intros a High.
lazymatch type of Tail with evaluate(_,?st)=_=>set(b:=st)in*end.
destruct(YaD(If Yqz Ygj panLang.Skip)_ _ _ _ eq_refl Tail)as(u&Test&End).
change(memory(Yl t)a=memory z a);rewrite Final,(YjL _ _ _ _ End).
destruct(Yqs _ _ _ _ Test)as[(flag&V&Nonzero&Call)| ->];[|reflexivity].
assert(Guard:reached QG.entry_call start(If Yqz Ygj panLang.Skip)b)by(eapply reached_child;[exact Post|apply seq_left_run]).
assert(Active:reached QG.entry_call start Ygj b).
{ eapply reached_child;[exact Guard|];pose proof(branch_run Yqz Ygj panLang.Skip b flag V)as Choice.
destruct(bool_decide(flag=n2w 0))eqn:Z;[apply bool_decide_spec in Z;contradiction|exact Choice]. }
exact(Yd9S input ctxt s0 k b u a D Active High Call).
Qed.
End QOQ.
Module Q6x.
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
Import Qpk Qmx Qfz Qa2 Qp8 Qpo Qjy QnL QoC Qp9 Qo2 QaN Ql4 QoK Qau Qrm Qpl Qrp QrP QrQ QrZ QqC Qoi Qax Qbj Qan Qkc Qcd Qj1 QmV QG QcU Qaj Qav QbL Qld Qll Qi3 Qao QaM Qcs Qco QfX QfR QsC Qbr.
Import QN QJ QbX Qaf Qbt ProtectedGlobal.
Import string.
Open Scope N_scope.
Import Qag Qcs.
Import Parameters.
Import Qco Qqp QaM Qow QqO Qao QbL Qld Qll Qax Qaa Qae Qad Qv6 QMQ QiU Qfl Qy8 Qrj.
Import alignment.
Import Qqs Qan Qkc QcU Qcd Qvi Qga QwQ QbC QaT Qaw.
Import panLang.
Import QjC QaCw Qsc Qbd QgP QbB QaEp QaEt QBc.
Import SourceSemantics.
Import Qam QY QcG Qbv QaK QaYR QUh QeL Qa7 Qcz Qii Quf Qab QQv QwY Qdm Qai.
Import Qcy Qgc QeK QaYW QaYX QaYV QAe Qag.
Local Opaque guestAst Yh.
Import Qj5 QHX Q28 Q1U Qgn Qcn Qa7 Qc9 QvJ QaZF QQq Qgh Q8V QLV QEA Qac QaV Q7P QOQ Qi0.
Lemma Yd9U input ctxt s0 k root rootst result lookup addr:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start root rootst ->Yd9B root rootst result lookup ->scratchStart<=w2n addr ->memory lookup addr=memory result addr.
Proof.
intros D start Root(get&final&acc&args&ls&value&Visit&Get&Args&Lookup&Body&Frame)Floor.
destruct(Yd9T input ctxt s0 k get final acc D(Yn _ _ _ _ _ _ Root Visit)Get)as(ys&ls' &v&z&A&L&E&High).
change(extra.OPT_MMAP(eval get)[Var Local(strlit "addr")]=Some ys)in A;rewrite Args in A;injection A as<-.
rewrite Lookup in L;injection L as<-;rewrite Body in E;injection E as<- <-.
change(memory(Yl lookup)addr=memory result addr);rewrite Frame;exact(High addr Floor).
Qed.
End Q6x.
Module QacU.
Import Qar QcK Qbd.
Import alignment.
Import QbQ Qaz Qbs QaV Qgs Qai QfD QZ Qha Qg3.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ Qaf QaN Qeu Qag QcG Qe6 Qfk Qc1 Qdq QbN Qbr QdJ QU QaS Qdx Qc4 ProtectedGlobal Qbv Qck Qax.
Open Scope N_scope.
Import Parameters.
Import Qa7 Qbi Qf3 QbC QbE QfC Qay Qam QaZ Qah Qak QQ Qaa Qbz QaT Qda Qfy Qf2 Qdg QeG Qbw QaX QG Qa4 Qae Qad Qao QbL.
Import SourceSemantics.
Import Qab Qaj QcU QeB Qbd QbQ Qd4 QaQ QaH Qdn QZ Qbj QG Qc6 QdQ QeK QcC.
Local Opaque guestAst Yh.
Import Qem.
Import lemmas.
Import Qav QY QU Qaw Qak QZ Qdl Qc9 QcE QfB QaT Qbi QeL QbC Qft Qf8 QdS Qgb Qbj Qab Qam QcV Qah Qhb Qgm Qg6 Qge Qhj QfY Qhl Qg0 Qhn Qhg Qg4 Qho Qhf QgD QgL QeV QfW QgW Qan Qhu Qhw QaM Qhk Qhq Qcn QhE QhA QhB Qgi QaB QhG Qhx QcO Qg9 QdK Qay QhJ Qht Qg7 QgX QgY Qbp Qcf Qd9 Qbz Qfj Qau Qag QhM QbW QeC Qhp Qgz QbT QhY Qb2 QhR Qd7 Qhh QhV Qhc QhX QhZ QhP QeR Qfx Qcq QhL Qdw Qdp Qex Qac Qaz QfA Qff Qa9 Qas Qb7 QeS Qev Qf0 QaD QbA QaW Qdc Qdy Qa3.
Lemma tx_row_compatible r:List.In r tx_rows ->YOe r.
Proof. cbn[tx_rows List.In];intros H;repeat destruct H as[<-|H];try contradiction;unfold YOe,YkF;cbn[record_key_size record_stride];intuition(vm_compute;congruence). Qed.
Import QGa Qcm Qbq QCB QbF Qa9 Qb1.
Definition message_access_rows:=[Build_record_table 152 20 24 4;Build_record_table 160 52 56 4].
Import QaA Qc0.
Lemma Yoe {F}(s:state 64 F)bs pl rows n bo arr tx log builder msg fence first owns:
(forall b len,YS bs pl rows n bo arr tx log builder fence first b len ->owns b len) ->YaT s bs tx msg fence first owns ->Ya1 s bs pl rows n bo arr tx log builder.
Proof.
intros Cover(hp&old&fresh&warm&Hp&Al&Hi&BG&TG&MG&Top&End&Bs&Ts&Block&Tx&Warm&Group&Names&Bounds).
exists hp,old,fresh;split;[exact Hp|split;[exact Al|split;[exact Hi|split;[exact BG|split;[lia|split;[exact Bs|split;[exact Ts|split;[exact Block|split;[exact Tx|]]]]]]]]].
assert(RowIncluded:forall b len,Ydo(Ybq bs pl rows n log bo arr builder tx)tx b len ->owns b len)by(intros b l O;apply Cover;now left).
split.
- rewrite map_app in Names;revert Names;generalize(map Yx warm);generalize(map Yx(old++fresh));intros xs ys;induction xs as[|a xs IH];intros Clean;[constructor|inversion Clean as[|? ? No Tail];subst;constructor;[intro I;apply No;apply in_or_app;now left|exact(IH Tail)]].
- split;[|intros b len O;exact(Bounds _ _(RowIncluded _ _ O))].
destruct(YczJ s hp owns((old++fresh)++warm) (old++fresh)ltac:(intros;apply in_or_app;now left)Group)as(Has&Separated).
split;[|exact Separated];intros r R;destruct(Has r R)as(Ready&Apart);split;[exact Ready|];intros b len c k O Seg;exact(Apart _ _ _ _(RowIncluded _ _ O)Seg).
Qed.
End QacU.
Module QZC.
Import Qar QI7 QQD QaA QaV Qgs Qai QfD QZ Qha Qg3.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ Qaf QaN Qeu Qag QcG Qe6 Qfk Qc1 Qdq QbN Qbr QdJ QU QaS Qdx Qc4 ProtectedGlobal Qbv Qck Qax.
Open Scope N_scope.
Import Parameters.
Import Qa7 Qbi Qf3 QbC QbE QfC Qay Qam QaZ Qah Qak QQ Qaa Qbz QaT Qda Qfy Qf2 Qdg QeG Qbw QaX QG Qa4 Qae Qad Qao QbL.
Import SourceSemantics.
Import Qab Qaj QcU QeB Qbd QbQ Qd4 QaQ QaH Qdn QZ Qbj QG Qc6 QdQ QeK QcC.
Local Opaque guestAst Yh.
Import Qem.
Import lemmas.
Import Qav QY QU Qaw Qak QZ Qdl Qc9 QcE QfB QaT Qbi QeL QbC Qft Qf8 QdS Qgb Qbj Qab Qam QcV Qah Qhb Qgm Qg6 Qge Qhj QfY Qhl Qg0 Qhn Qhg Qg4 Qho Qhf QgD QgL QeV QfW QgW Qan Qhu Qhw QaM Qhk Qhq Qcn QhE QhA QhB Qgi QaB QhG Qhx QcO Qg9 QdK Qay QhJ Qht Qg7 QgX QgY Qbp Qcf Qd9 Qbz Qfj Qau Qag QhM QbW QeC Qhp Qgz QbT QhY Qb2 QhR Qd7 Qhh QhV Qhc QhX QhZ QhP QeR Qfx Qcq QhL Qdw Qdp Qex Qac Qaz QfA Qff Qa9 Qas Qb7 QeS Qev Qf0 QaD QbA QaW Qdc Qdy Qa3 QfV Qh3 Qb3 Qaq.
Import alignment.
Import Qcm Qbs Qf6 Qeb Qbq Qb1 Qgr QcK QiS Qkn QfX Qao Qco Qcs QdA Qcn Qgc Qgn Qcz Qcy Qj5.
Import alignment.
Import QgN QFI QsV QiQ QZh QOW QAI Qa6 QML QxH QBY Qb7 Qym QgJ Qbm Qc0 QTi QI7 Q7P Q6x Qga QCP Qbs QA4 QacU.
Theorem Yd9V input ctxt s0 k sys dispatch ex ef target value lower bs pl rows n bo arr tx log builder msg fence first(owns:word 64->N->Prop)(Cover:forall b l,YS bs pl rows n bo arr tx log builder fence first b l ->owns b l):evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start(Yi guestFn_process_unchecked_system_transaction)sys ->reached(Yi guestFn_process_unchecked_system_transaction)sys YaI dispatch ->reached YaI dispatch(Yi guestFn_ext_code_of)ex ->YD QG.entry_call start lower ->YC QG.entry_call start lower ->lower<=clock(snd(evaluate(Yi guestFn_process_unchecked_system_transaction,sys))) ->YaT ex bs tx msg fence first owns ->Yak bs tx ->w2n YG<=w2n bs ->Ya ex(strlit "addr")target ->w2n target+20<=dimword 64 ->
(forall a,Ycz target 20 a ->exists b len,owns b len/\YB b len a) ->evaluate(Yi guestFn_ext_code_of,ex)=(Some(panSem.Return value),ef) ->YaT ef bs tx msg fence first owns/\
(forall a,Ykz dispatch msg a ->memory ef a=memory ex a) /\
(forall a,YNU start bs a ->memory ef a=memory ex a).
Proof.
intros D start Sys Active LocalSite U P Time G Order Floor Key Fit Query Run.
pose proof(Yn _ _ _ _ _ _ Active LocalSite)as Site.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YR guestAst _ s0 D)]).
pose proof(path_mapped _ _ _ _ M(Yn _ _ _ _ _ _ Sys Site))as Me.
destruct(Yd9C _ _ ex ef target value(reached_root _ _) (proj1 Me)Key Run)as(mark&after&result&rv&lookup&codefin&cv&Addr&Entry&Mark&After&Tail&Visit&Code&CodeAddr&Exit&Matched&_&_&Memory&_).
assert(Gm:YaT mark bs tx msg fence first owns)by(change(YaT(Yl mark)bs tx msg fence first owns);rewrite Entry;exact G).
assert(Mm:mapped mark)by(change(mapped(Yl mark));rewrite Entry;exact Me).
set(row:=Build_record_table 8 20 24 32).
destruct(Yd5K mark after bs pl rows n bo arr tx log builder msg fence first owns Cover row target "addr" Mm Gm(or_introl eq_refl)Addr Fit Query Mark)as(Ga&Wa).
assert(Ka:Ya after(strlit "addr")target)by(destruct(Yc5 mark after None _ _ Mark)as(pc&l&sh&v&fin&En&Ev&Eq&Names);unfold Ya;rewrite Names;exact Addr).
pose proof(path_mapped _ _ _ _ Me After)as Ma.
set(protected:=fun a=>Ykz dispatch msg a \/YNU start bs a).
assert(Obs:forall a,protected a ->YHy owns a).
{ intros a[Dispatch|Older].
- exact(proj1(message_external_region ex bs tx msg fence first owns a G(Cover _ _(or_intror(conj eq_refl eq_refl))) (YSg _ _ _ Dispatch))).
- left;exists(n2w 88),(w2n bs+80-88);split.
+apply Cover;left;left;unfold Ybq;right;right;right;right;right;auto.
+unfold YB;change(w2n(n2w 88:word 64))with 88.
pose proof(Yd92 _ _ _ Older);pose proof(proj1(proj2 Older));lia. }
assert(Rpair:YaT result bs tx msg fence first owns/\forall a,protected a ->memory result a=memory after a).
{ destruct(Yya _ _ after result target rv After(proj1 Ma)Ka Tail)as[Hit|(m&z&last&v&A&Fm&W&Where&Read&Final)].
- split;[|intros a _;change(memory(Yl result)a=memory after a);now rewrite Hit].
change(YaT(Yl result)bs tx msg fence first owns);rewrite Hit;exact Ga.
- assert(G2:YaT m bs tx msg fence first owns)by(change(YaT(Yl m)bs tx msg fence first owns);rewrite Fm;exact Ga).
assert(M2:mapped m)by(change(mapped(Yl m));rewrite Fm;exact Ma).
destruct(Yd5K m z bs pl rows n bo arr tx log builder msg fence first owns Cover row target "addr" M2 G2(or_introl eq_refl)A Fit Query W)as(G3&Wz).
assert(K3:Ya z(strlit "addr")target)by(destruct(Yc5 m z None _ _ W)as(pc&l&sh&w&fin&En&Ev&Eq&Names);unfold Ya;rewrite Names;exact A).
destruct(Yd99 input ctxt s0 k sys dispatch z last lower bs pl rows n bo arr tx log builder msg fence first owns Cover target v D Sys Active(Yn _ _ _ _ _ _ LocalSite Where)U P G3 Floor K3 Fit Query Read Time)as(End&Wb&Earlier).
split;[change(YaT(Yl result)bs tx msg fence first owns);rewrite Final;exact End|].
intros a O;change(memory(Yl result)a=memory after a);rewrite Final;change(memory last a=memory after a).
assert(Preserved:memory last a=memory z a)by(destruct O as[Legacy|Old];[exact(Wb a Legacy)|exact(Earlier a Old)]).
rewrite Preserved,(Wz a(Obs a O)).
change(memory(Yl m)a=memory after a);now rewrite Fm. }
destruct Rpair as(Gr&Wr).
pose proof Gr as(hp&old&fresh&warm&H&Al&Hi&BsFit&TxFit&MsgBase&MsgTop&FirstBound&BG&_).
destruct(Memory hp Me H Hi)as(next&Hn&Span&Ts&Dom&Byte&Old).
pose proof(Yn _ _ _ _ _ _ Site Visit)as Lookup;pose proof(Yn _ _ _ _ _ _ Sys Lookup)as Root.
pose proof(YYq start lookup next M(Yae _ _ _ D)Root Hn)as An.
destruct(YmG input ctxt s0 k sys _ lookup D Sys Lookup)as(owner&BsL&Buf).
pose proof G as(h&o&f&warm0&_&_&_&_&_&_&_&_&B0&_).
assert(B:FLOOKUP(globals lookup)(strlit "bs")=FLOOKUP(globals ex)(strlit "bs"))by(exact(proj2(Yal _ _(proj1 Qc9.block_pointer_after_init) (Yi guestFn_ext_code_of)ex _ lookup(proj1 Me)eq_refl Visit))).
rewrite B,B0 in BsL;injection BsL as<-.
assert(Gl:YaT lookup bs tx msg fence first owns).
{ apply(YHE result lookup bs tx msg fence first owns hp next);try assumption;now rewrite B,B0,BG. }
destruct(Yd8b lookup codefin bs pl rows n bo arr tx log builder msg fence first owns Cover cv(path_mapped _ _ _ _ M Root)Gl Buf(proj1 Order)(proj2 Order)Code)as(End&Wc).
pose proof(proj2(Yd7s lookup codefin bs pl rows n bo arr tx log builder cv(path_mapped _ _ _ _ M Root) (Yoe lookup bs pl rows n bo arr tx log builder msg fence first owns Cover Gl)Buf(proj1 Order)(proj2 Order)Code))as CodeOlder.
split;[change(YaT(Yl ef)bs tx msg fence first owns);rewrite Exit;exact End|].
assert(Chain:forall a,protected a ->memory codefin a=memory lookup a ->memory lookup a=memory result a ->memory ef a=memory ex a).
{ intros a KeptWord CodeKeep Keep;change(memory(Yl ef)a=memory ex a);rewrite Exit;change(memory codefin a=memory ex a).
rewrite CodeKeep,Keep,(Wr a KeptWord),(Wa a(Obs a KeptWord));change(memory(Yl mark)a=memory ex a);now rewrite Entry. }
split.
- intros a O;apply Chain;[now left|exact(Wc a(YSg _ _ _ O))|].
destruct O as[(_&Limit)|(High&_)];[apply Old;lia|].
exact(Yd9U input ctxt s0 k(Yi guestFn_ext_code_of)ex result lookup a
D(Yn _ _ _ _ _ _ Sys Site)Matched High).
- intros a Earlier;apply Chain;[now right| |].
+exact(CodeOlder a(Yd92 _ _ _ Earlier) (proj1(proj2 Earlier))).
+apply Old;pose proof(proj1(proj2 Earlier));lia.
Qed.
Theorem Yd9W input ctxt s0 k sys dispatch ex ef target value lower bs pl rows n bo arr tx log builder msg fence first(owns:word 64->N->Prop)(Cover:forall b l,YS bs pl rows n bo arr tx log builder fence first b l ->owns b l):evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start(Yi guestFn_process_unchecked_system_transaction)sys ->reached(Yi guestFn_process_unchecked_system_transaction)sys YaI dispatch ->reached YaI dispatch(Yi guestFn_ext_code_of)ex ->YD QG.entry_call start lower ->YC QG.entry_call start lower ->lower<=clock(snd(evaluate(Yi guestFn_process_unchecked_system_transaction,sys))) ->YaT ex bs tx msg fence first owns ->Yak bs tx ->w2n YG<=w2n bs ->Ya ex(strlit "addr")target ->w2n target+20<=dimword 64 ->
(forall a,Ycz target 20 a ->exists b len,owns b len/\YB b len a) ->evaluate(Yi guestFn_ext_code_of,ex)=(Some(panSem.Return value),ef) ->YaT ef bs tx msg fence first owns/\forall a,Ykz dispatch msg a ->memory ef a=memory ex a.
Proof.
intros D start Sys At Site U P Time Group Order Floor Key Fit Query Run.
destruct(Yd9V input ctxt s0 k sys dispatch ex ef target value lower bs pl rows n bo arr tx log builder msg fence first owns Cover
D Sys At Site U P Time Group Order Floor Key Fit Query Run)as(Final&Keep&_).
exact(conj Final Keep).
Qed.
End QZC.
Module QacV.
Import QI7 QQD QaA QaV Qgs Qai QfD QZ Qha Qg3.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ Qaf QaN Qeu Qag QcG Qe6 Qfk Qc1 Qdq QbN Qbr QdJ QU QaS Qdx Qc4 ProtectedGlobal Qbv Qck Qax.
Open Scope N_scope.
Import Parameters.
Import Qa7 Qbi Qf3 QbC QbE QfC Qay Qam QaZ Qah Qak QQ Qaa Qbz QaT Qda Qfy Qf2 Qdg QeG Qbw QaX QG Qa4 Qae Qad Qao QbL.
Import SourceSemantics.
Import Qab Qaj QcU QeB Qbd QbQ Qd4 QaQ QaH Qdn QZ Qbj QG Qc6 QdQ QeK QcC.
Local Opaque guestAst Yh.
Import Qem.
Import lemmas.
Import Qav QY QU Qaw Qak QZ Qdl Qc9 QcE QfB QaT Qbi QeL QbC Qft Qf8 QdS Qgb Qbj Qab Qam QcV Qah Qhb Qgm Qg6 Qge Qhj QfY Qhl Qg0 Qhn Qhg Qg4 Qho Qhf QgD QgL QeV QfW QgW Qan Qhu Qhw QaM Qhk Qhq Qcn QhE QhA QhB Qgi QaB QhG Qhx QcO Qg9 QdK Qay QhJ Qht Qg7 QgX QgY Qbp Qcf Qd9 Qbz Qfj Qau Qag QhM QbW QeC Qhp Qgz QbT QhY Qb2 QhR Qd7 Qhh QhV Qhc QhX QhZ QhP QeR Qfx Qcq QhL Qdw Qdp Qex Qac Qaz QfA Qff Qa9 Qas Qb7 QeS Qev Qf0 QaD QbA QaW Qdc Qdy Qa3 QfV Qh3 Qb3 Qaq.
Import alignment.
Import Qcm Qbs Qf6 Qeb Qbq Qb1 Qgr QcK QiS Qkn QfX Qao Qco Qcs QdA Qcn Qgc Qgn Qcz Qcy Qj5.
Import alignment.
Import QgN QFI QsV QiQ QZh QOW QAI Qa6 QML QxH QBY Qb7 Qym QgJ Qbm Qc0 QbF Qac5 QWJ Qac6 QCe QgH Qac1 Qga QFj QZ Qbl Qky QacB Q5P QacE QacG QacA QacH QbY Qap Qjz QZ8 QacI QZC QTi Q6s QMr QB1 QKN Q9b Qcc QBc Qabw Qnm Qi0.
Theorem Yd9X input ctxt s0 k sys en ended raised rv lower child bs pl rows n bo arr tx log builder msg fence first:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start(Yi guestFn_process_unchecked_system_transaction)sys ->reached(Yi guestFn_process_unchecked_system_transaction)sys YaI en ->YD QG.entry_call start lower ->YC QG.entry_call start lower ->lower<=clock(snd(evaluate(Yi guestFn_process_unchecked_system_transaction,sys))) ->YdT child ->YH child ->Yan en child 112 msg ->Ydf en child msg ->YfZ en msg bs ->YcW en bs pl rows n bo arr tx log builder msg fence first ->Yak bs tx ->w2n YG<=w2n bs ->Yge en(child+n2w 168)%w ->evaluate(YaI,en)=(Ydy raised rv,ended) ->YcW ended bs pl rows n bo arr tx log builder msg fence first.
Proof.
intros D start Sys Entry U P Time Cells Fr Link(tab&Ev&ChildSlot&MsgSlot)Inputs G Order Floor Ord Run.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YR guestAst _ s0 D)]).
pose proof(path_mapped _ _ _ _ M(Yn _ _ _ _ _ _ Sys Entry))as Me.
destruct(YEq raised _ _ en ended child msg rv(reached_root _ _) (proj1 Me)Ev Link(YEL en msg bs Inputs)Run)as(site&last&target&Visit&Eq&Key&Target&Name&Final&Eval).
pose proof Inputs as(ptr&Low&High&Field&_);rewrite Field in Target;injection Target as<-.
pose proof(path_mapped _ _ _ _ Me Visit)as Ms.
assert(Fn:FLOOKUP(code site)(strlit "ext_code_of")=Some([(strlit "addr",One)],(Yi guestFn_ext_code_of,Comb[One;One])))by(rewrite(proj1 Ms);vm_compute;reflexivity).
change(evaluate(DecCall(strlit "rcode")(Comb[One;One])(strlit "ext_code_of")[Var Local(strlit "recipient")](local_tail YGA),site)=(Ydy raised rv,last))in Eval.
destruct(YEN raised YaI en site last _ _ _ _ _ _ _ ptr rv(proj1 Ms) (YhT(strlit "ext_code_of")eq_refl)Visit Fn Key Eval)as(ex&ef&val&post&end_post&AtEx&Arg&Frame&Call&Post&Tail&FramePost&Exit&Slot&Names).
assert(Gx:YcW ex bs pl rows n bo arr tx log builder msg fence first)by(change(YcW(Yl ex)bs pl rows n bo arr tx log builder msg fence first);rewrite Frame,Eq;exact G).
pose proof G as(hp&old&fresh&warm&_&_&_&Bf&Tf&Mf&Top&Hfirst&_).
set(base:=YS bs pl rows n bo arr tx log builder fence first).
assert(Fit:w2n bs+80<=dimword 64)by(pose proof(w2n_lt tx);lia).
assert(Q:forall a,Ycz ptr 20 a ->exists b len,base b len/\YB b len a).
{ intros a Owned;destruct(Yxw bs pl rows n log bo arr builder tx ptr 20 ltac:(unfold sourceBase in Low;lia)ltac:(lia)Fit a Owned)as(b&len&Cover&Cell);exists b,len;exact(conj(or_introl Cover)Cell). }
destruct(Yd9W input ctxt s0 k sys en ex ef ptr val lower bs pl rows n bo arr tx log builder msg fence first base(fun _ _ O=>O)D Sys Entry AtEx U P Time Gx Order Floor Arg ltac:(lia)Q Call)as(Ge&Word).
assert(Mp:Ya post(strlit "msg")msg)by(unfold Ya;rewrite Names;[exact Name|discriminate]).
assert(Guard:exists gate z,reached YaI en Yfl gate/\Yl gate=Yl post/\evaluate(Yfl,gate)=(Ydy raised rv,z) /\Yl end_post=Yl z).
{ assert(Both:exists gate z,reached YaI en Yfl gate/\Ya gate(strlit "msg")msg/\Yl gate=Yl post/\evaluate(Yfl,gate)=(Ydy raised rv,z) /\Yl end_post=Yl z).
{ destruct raised;[exact(Yd8E _ _ _ _ msg rv(YP _ _(proj1 Me)_ _ Post)Post Mp Tail)|exact(YJQ _ _ _ _ msg rv(YP _ _(proj1 Me)_ _ Post)Post Mp Tail)]. }
destruct Both as(gate&z&A&_&B&R&Z);exists gate,z;exact(conj A(conj B(conj R Z))). }
destruct Guard as(gate&z&Site&Gp&R&Z).
assert(Gg:YcW gate bs pl rows n bo arr tx log builder msg fence first)by(change(YcW(Yl gate)bs pl rows n bo arr tx log builder msg fence first);rewrite Gp,FramePost;exact Ge).
assert(Obs:forall a,Ykz en msg a ->memory gate a=memory en a).
{ intros a Where;change(memory(Yl gate)a=memory en a);rewrite Gp,FramePost;change(memory ef a=memory en a);rewrite(Word a Where);change(memory(Yl ex)a=memory en a);now rewrite Frame,Eq. }
assert(Handle:Ydf gate child msg).
{ exists tab;split;[rewrite(proj2(Yal _ _(proj1 active_writer_table)_ en _ _(proj1 Me)dispatch_keeps_ev Site));exact Ev|split];unfold Yj;rewrite Obs;try assumption.
- right;split;[rewrite Yq by(pose proof(proj1 Cells);lia);pose proof(proj1 Fr);lia|exact Ord].
- left;unfold YB;rewrite Yq by(pose proof(w2n_lt hp);lia);lia. }
pose proof(Yd8x input ctxt s0 k sys en gate z raised rv lower child bs pl rows n bo arr tx log builder msg fence first D Sys Entry Site U P Time Ev Cells Fr(proj2 Link)Gg Order Floor(fun _=>Handle)R)as End.
change(YcW(Yl ended)bs pl rows n bo arr tx log builder msg fence first);now rewrite Final,Exit,Z.
Qed.
End QacV.
Module Qkl.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Parameters.
Import QT QN QaA9 QbH.
Open Scope N_scope.
Example open_preserves_arenas_check:arena_check(Yqn YbQn(strlit "frame_new"))(Yi guestFn_frame_open)=true.
Proof. vm_compute;reflexivity. Qed.
Theorem YG7 {F}:@YaD2 F(Yi guestFn_frame_open).
Proof. apply(Yv9 _(YaD8 _ _ YbQo)_ open_preserves_arenas_check). Qed.
End Qkl.
Module Qyp.
Import Base Classical.
Import words alignment.
Import extra.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Parameters SourceSemantics.
Import Ast.
Import QG QT QN QJ Qaf Qab QQ Qaj Qav QbG Qfe Qw3 Q2q QvS Qai QbE Qau QjL QAl QdL Qe9 QV1 QiW QbD QY QbC QcH QCb QU QZ QaK QbB QlW QdG.
Open Scope N_scope.
Local Opaque evaluate Yh guestAst.
Import Qap Qgp QaYU QaF Qac QaEz Qam Qc5 QgP QPW Qaa Qkl QaF6 QVN Qc7 QaF3 Qno Qi0 Qga Qjx Qe2 Qah Qdj.
Theorem Yug {F}(start x en entry:state 64 F)lower child a:mapped start ->base_addr start=n2w sourceBase ->YD QG.entry_call start(lower+1) ->YC QG.entry_call start(lower+1) ->reached QG.entry_call start preparation x ->lower<=clock x ->opened_child_layout x child ->reached preparation x YaY en ->Yy en=Yy x ->reached YaY en YaI entry ->w2n child<=w2n a ->Yge entry a.
Proof.
intros M B U P Rx T(Fr&Ev&rec&Cur&Gap)Re Eq Visit Above;pose proof(proj1 M)as C.
destruct(Yd9G start x C Rx)as(op&z&msg&ret&Open&_&_&_&Run&End&Clock).
pose proof(YWU op z ret Run)as Tick.
pose proof(Y3I start op(lower+1)M B U P Open ltac:(lia))as Arena.
destruct(YG7 op z _(path_mapped _ _ _ _ M Open)Arena Run Logic.I)as(hp&fp&sp&Ptr&Ordered).
assert(G:globals en=globals x)by exact(f_equal snd Eq).
assert(A:Y8 en).
{ exists hp,fp,sp;split;[unfold YaK;rewrite G,(f_equal(@globals _ _)End:globals x=globals z);exact Ptr|exact Ordered]. }
pose proof(Yn _ _ _ _ _ _ Rx Re)as Depth;pose proof(YP _ _ C _ _ Depth)as Ce.
destruct(YE9 start en C Depth)as(_&other&R&Init);rewrite G,Cur in R;injection R as<-.
intros q u Seen Observer;pose proof(Yn _ _ _ _ _ _ Visit Seen)as Path.
split;[|exact(YbqM start en u q M B Depth A Path Observer)].
destruct(YbqG en u(w2n rec)q Ce Init Path Observer)as(lo&hi&Lo&Hi&Bound).
exists lo,hi;split;[exact Lo|split;[exact Hi|lia]].
Qed.
End Qyp.
Module QD9.
Import Qaa QaE Qat.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Qac QJ QaN QcH Q6E QN QT Qdj QaK QQ Qrn Qe2 QdL Qah QG Qaf Qam.
Open Scope N_scope.
Local Opaque evaluate Yh.
Import Qabu Qjz Qdj Qe9 Qabv Qaaq QBZ QXv.
Definition YBS {F}(raised:bool)(s finish t:state 64 F)(ret:v 64):Prop:=if raised then exists h last,reached Yay s Yj6 h/\Yl h=Yl finish/\evaluate(Yj6,h)=(Some(panSem.Return ret),last) /\Yl t=Yl last/\
FLOOKUP(locals h)(strlit "msg")=FLOOKUP(locals s)(strlit "msg") /\(FLOOKUP(globals finish)(strlit "journal_n")=FLOOKUP(globals s)(strlit "journal_n") ->YAf h)else Yd8B false s finish t ret.
Lemma Yd9Y {F}(s t:state 64 F)ret:code s=Yh ->evaluate(Yay,s)=(Some(panSem.Return ret),t) ->YBS false s s t ret \/exists raised depth finish val,reached Yay s preparation s/\reached preparation s YaY depth/\Yy depth=Yy s/\
evaluate(YaY,depth)=(Ydy raised val,finish) /\YBS raised s finish t ret/\
(raised=true ->evaluate(preparation,s)=(Some(panSem.Return ret),t)).
Proof.
intros C Run.
assert(Site:reached Yay s(Seq preparation prepared)s).
{ eapply reached_child;[apply reached_root|apply seq_right_run;rewrite evaluate_eqn;reflexivity]. }
pose proof(reached_child _ _ _ _ _ _ Site(seq_left_run _ _ _))as Prep.
change(evaluate(Seq Skip(Seq preparation prepared),s)=(Some(panSem.Return ret),t))in Run.
rewrite Y6w,evaluate_eqn in Run;cbn[evaluate_body]in Run;rewrite fix_clock_evaluate in Run.
destruct(evaluate(preparation,s))as[[r|]mid]eqn:E;[destruct r;try discriminate Run|].
- injection Run as -> ->;destruct(Yd5W s t ret C E)as(caller&last&At&Frame&Snap&Msg&Catch&Mem).
destruct(Yd5X caller last ret(YP _ _ C _ _ At)Catch)as(d&fail&exn&h&Entry&In&Throw&H&J&MsgH&Handler&Back).
right;exists true,d,fail,exn;split;[exact Prep|split;[exact(Yn _ _ _ _ _ _ At In)|]].
assert(Fr:Yl d=Yl s)by congruence;split;[change(Yy(Yl d)=Yy s);rewrite Fr;reflexivity|].
split;[exact Throw|split;[|intros _;reflexivity]].
exists h,last;split;[exact(Yn _ _ _ _ _ _ Prep(Yn _ _ _ _ _ _ At Handler))|split;[exact H|split;[exact Back|split;[exact Mem|split;[congruence|]]]]].
intros Kept;unfold YAf in*;rewrite J,Snap,(f_equal(@globals _ _)H:globals h=globals fail),Kept,(f_equal(@globals _ _)Frame:globals caller=globals s);reflexivity.
- pose proof(reached_child _ _ _ _ _ _ Site(seq_right_run _ _ _ _ E))as Post.
destruct(YaL YI preparation s)as(work&W).
destruct(YBp s mid work C E W)as[(Data&_)|(d&finish&v&j&_&Entry&Call&_&Data&_&_&At)].
+left;exists mid;auto.
+right;exists false,d,finish,v;split;[exact Prep|split;[exact At|split;[exact Entry|split;[exact Call|]]]].
split;[exists mid;exact(conj Post(conj Data Run))|intros Impossible;discriminate Impossible].
Qed.
Lemma Yd9Z {F}(s t:state 64 F)ret:code s=Yh ->evaluate(Yay,s)=(Some(panSem.Return ret),t) ->YBS false s s t ret \/exists raised depth finish val,reached Yay s preparation s/\reached preparation s YaY depth/\Yy depth=Yy s/\
evaluate(YaY,depth)=(Ydy raised val,finish) /\YBS raised s finish t ret.
Proof.
intros C Run;destruct(Yd9Y s t ret C Run)as[Skip|(raised&depth&finish&val&Prep&Path&Frame&Call&Exit&Outcome)].
- now left.
- right;exists raised,depth,finish,val;exact(conj Prep(conj Path(conj Frame(conj Call Exit)))).
Qed.
End QD9.
Module QtA.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Parameters.
Import QacK Qdj Qah QY Qga QbY Qbl Qap QQ Qa2 Qg2 QN QJ Qaf QG QaU.
Open Scope N_scope.
Definition journal_key:=strlit "journal_n".
Example dispatch_journal_check:call_global_check journal_key(enabled(YFr journal_key))YaI=true.
Proof. vm_compute;reflexivity. Qed.
Local Opaque evaluate Yh.
Theorem Yd9a {F}(en t:state 64 F)ev msg te r:mapped en ->FLOOKUP(globals en)(strlit "ev")=Some(ValWord ev) ->YH ev ->YdT ev ->Yj en ev 112=panSem.Word msg ->w2n msg+176<=scratchStart ->Yj en msg 8=panSem.Word te ->Yj en te 152=panSem.Word(n2w 0) ->evaluate(YaY,en)=(r,t) ->Yaf r ->FLOOKUP(globals t)journal_key=FLOOKUP(globals en)journal_key.
Proof.
intros M Ev Fr Cells V Ext L Zero Run Flow.
set(P:=fun s:state 64 F=>FLOOKUP(globals s)journal_key=FLOOKUP(globals en)journal_key).
apply(Yd9F en ev msg te P r t);[|exact M|exact Ev|exact Fr|exact Cells|exact V|exact Ext|exact L|exact Zero| |exact Run|exact Flow|reflexivity].
- intros x y Eq Px;unfold P in*;now rewrite(f_equal snd Eq:globals y=globals x).
- intros entry Visit Active Value Prior o z E Good;unfold P in*.
rewrite(YbI _ _(@YmU F _)_ dispatch_journal_check entry z _(YP _ _(proj1 M)_ _ Visit)E);exact Prior.
Qed.
End QtA.
Module QacW.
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
Import Qvz QBW QbU Qfe QwF.
Open Scope N_scope.
Import Qd5 Qsk Qx3 Qak QY QN QT QU QbZ Qbk Qat QaC.
Import QG3 Qvz FrameIterationWork Qeh Qfe.
Import QcZ Qto QcY Qa5 Qa8 QCo QCp Qba QFH QGK Qju Qyi QJ QiD.
Import Qa2 ProtectedGlobal Qde QGD QGh Qf9.
Import Qf5 Qd2 Qi1 Qjo QbV Qbl QQ QGW QnO QbD QZ QIN QzM QxC QdG Qe5 QaJ Qah Qac QbG Qui QqB.
Local Opaque evaluate.
Import QcP Qq5 QaK Qb4 Qay QdM Qbf Qaf QG.
Import SourceSemantics.
Import Qaj Qam Qag Qcc Qbt QbX Qbu Qao QaU Qct Qw2 Qq5 QbG QcP QD5 QnJ QjM QbC QgP QJm QcZ Qab QNd QWG Qdd QaA5 QgI Q89 QdN QA0 Qbe QcD QaA3 Qbn Qap QaG QaL Qn3 Qdj QbY QhO QQB QaA8 QjO Qax Qbj QaO Qbw QZ Qmy QaA9.
Import asm.
Import panLang.
Import Qga Q1p QVq.
Import Parameters.
Import QoM QBc QrE Qt4 Qaa QJs QJx QQv Qbv QwY Qzv QbG QjC Qaj Qav.
Import SourceSemantics Parameters.
Import QaEr Quf QKd QqG QCM QNJ QNZ QtK QQ7 QaEu QaP QaEv QaEw QaF Qjx Qi0 QaMv Qbl Qabw.
Import asm.
Import QKN QbJ QaB.
Import panLang.
Import QWJ QCe QZ8 QiH Qac6 QacD Qae Qc0 Qad Qa2 Qab QK5 Q6W Qap QacF QaEx QaAa Qkx Qai QQ Qaw Qa5t Qi0 QaV QacE QacG Qga QVq QBc QaG Qabw.
Theorem Yd9b {F}(en s:state 64 F)ev msg addr a e dst value:code en=Yh ->FLOOKUP(globals en)(strlit "ev")=Some(ValWord ev) ->memaddrs en(ev+n2w 112)%w ->Yj en ev 112=panSem.Word msg ->
(forall i,List.In i[104;112;120;168] ->a=increment(strlit "msg")(n2w i) ->addr<>(msg+n2w i)%w) ->reached YaI en(Store a e)s ->YWr(Store a e)=true ->eval s a=Some(ValWord dst) ->eval s e=Some value ->misses_words addr dst(flatten value).
Proof.
intros C Ev D Cell Away At Mark Dest Value.
pose proof(YbRA en s ev msg(Store a e)C Ev D Cell At Mark)as M.
destruct(YKz YWr Yob dispatch_writer_exclusion YaI
FEMPTY dispatch_message_shapes en s a e C ltac:(intros k sh Bad;discriminate Bad)At Mark value Value)as(w& ->).
destruct(YbRB a e Mark)as(i&In& ->).
rewrite(Ybe s _ msg _ M)in Dest;injection Dest as<-;split;[|exact Logic.I].
exact(Away i In eq_refl).
Qed.
Lemma Yd9c {F}(en s t:state 64 F)ev msg addr a e r:mapped en ->FLOOKUP(globals en)(strlit "ev")=Some(ValWord ev) ->YdT ev ->Yj en ev 112=panSem.Word msg ->(forall i,List.In i[104;112;120;168] ->a=increment(strlit "msg")(n2w i) ->addr<>(msg+n2w i)%w) ->(forall i,i<=192 ->addr<>(ev+n2w i)%w) ->reached YaI en(Store a e)s ->YbRL a e=true ->evaluate(Store a e,s)=(r,t) ->memory t addr=memory s addr.
Proof.
intros M Ev Cells V Away Below At Q E;pose proof(proj1 M)as C.
assert(Sep:forall dst v,eval s a=Some(ValWord dst) ->eval s e=Some v ->misses_words addr dst(flatten v)).
{ intros dst v Dest Val;unfold YbRL in Q;apply Bool.orb_true_iff in Q as[Message|Frame].
+apply(Yd9b en s ev msg addr a e dst v C Ev);try assumption.
rewrite(proj2 M);apply(proj2 Cells);try lia;reflexivity.
+destruct(YKz Y27 Yob dispatch_frame_nested YaI FEMPTY dispatch_frame_shapes
en s a e C ltac:(intros k sh Bad;discriminate Bad)At Frame v Val)as(w& ->).
destruct(YbRH a e Frame)as(i&Inside& ->).
pose proof(proj2(Yal _ _(proj1 active_writer_table)_ en _ _ C dispatch_keeps_ev At))as G.
change(eval s(Yfs(strlit "ev")i)=Some(ValWord dst))in Dest;rewrite(YdC s _ ev i(eq_trans G Ev))in Dest;injection Dest as<-;split;[|exact Logic.I].
assert(B:i<=80)by(destruct Inside as[<-|[<-|[<-|[]]]];lia).
apply Below;lia. }
rewrite evaluate_eqn in E;cbn[evaluate_body]in E.
destruct(eval s a)as[[[dst]| | ]|]eqn:A in E;try solve[injection E as<- <-;reflexivity].
destruct(eval s e)as[v|]eqn:Val in E;[|injection E as<- <-;reflexivity].
destruct(mem_stores _ _ _ _)as[m|]eqn:Put in E;injection E as<- <-;[|reflexivity].
exact(YCn _ _ _ _ _ _(Sep dst v A Val)Put).
Qed.
Definition Yd9d(a:exp 64):=match a with Op Add[Var Local m;Const i]=>bool_decide(m=strlit "msg") &&(bool_decide(i=n2w 112)||bool_decide(i=n2w 120))|_=>false end.
Definition Yd9e(p:prog 64):=Ylr p||match p with Store a e=>YbRL a e&&(Y27 p||Yd9d a)|_=>false end.
Example final_store_check:YeN Yd9e(fun f=>bool_decide(f=strlit "compute_jumpdests"))YfD=true.
Proof. vm_compute;reflexivity. Qed.
Theorem YSe {F}(start en s t:state 64 F)lower child msg rv a:mapped start ->base_addr start=n2w sourceBase ->YD QG.entry_call start lower ->YC QG.entry_call start lower ->reached QG.entry_call start YaI en ->FLOOKUP(globals en)(strlit "ev")=Some(ValWord child) ->YdT child ->YH child ->Yj en child 112=Word msg ->reached YaI en YfD s ->w2n a<scratchStart ->a<>(msg+n2w 112)%w ->a<>(msg+n2w 120)%w ->evaluate(YfD,s)=(Some(panSem.Return rv),t) ->lower<=clock t ->memory t a=memory s a.
Proof.
intros M B U P Root Ev Cells Fr Link At Low First Second Run Time.
pose proof(path_mapped _ _ _ _ M Root)as Me.
assert(Below:forall i,i<=192 ->a<>(child+n2w i)%w)by(intros i I Eq;subst a;rewrite Yq in Low by(pose proof(proj1 Cells);lia);pose proof(proj1 Fr);lia).
assert(Kept:Yd0 YfD s(YmB a(memory s a))YfD).
{ refine(Yyp _ _ _(Yw5 a(memory s a))Yd9e _ _ _ _ final_store_check).
- intros p H u o z Visit Val E Good;unfold Yd9e in H;apply Bool.orb_true_iff in H as[Pure|Direct].
+exact(Yw5 _ _ _ _(Ydq _(@Yhb _)p Pure u z o(YP _ _(proj1 Me)_ _(Yn _ _ _ _ _ _ At Visit))E)Val).
+destruct p;try discriminate Direct;apply Bool.andb_true_iff in Direct as[Q Offset].
match type of Q with YbRL ?dst ?val=true=>assert(Away:forall i,List.In i[104;112;120;168] ->dst=increment(strlit "msg")(n2w i) ->a<>(msg+n2w i)%w)end.
{ intros i Member ->;destruct Member as[<-|[<-|[<-|[<-|[]]]]];first[assumption|discriminate Offset]. }
unfold YmB in*;rewrite(Yd9c en u z child msg a _ _ o Me Ev Cells Link Away Below(Yn _ _ _ _ _ _ At Visit)Q E);exact Val.
- intros site f args Name Here;apply bool_decide_spec in Name;subst f;apply(bitmap_keeps_heap_word start s lower a M B U P(Yn _ _ _ _ _ _ Root At));[now rewrite Run|exact Low|exact Here]. }
exact(Kept s _ t(reached_root _ _)eq_refl Run Logic.I).
Qed.
End QacW.
Module QacX.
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
Import Qvz QBW QbU Qfe QwF.
Open Scope N_scope.
Import Qd5 Qsk Qx3 Qak QY QN QT QU QbZ Qbk Qat QaC.
Import QG3 Qvz FrameIterationWork Qeh Qfe.
Import QcZ Qto QcY Qa5 Qa8 QCo QCp Qba QFH QGK Qju Qyi QJ QiD.
Import Qa2 ProtectedGlobal Qde QGD QGh Qf9.
Import Qf5 Qd2 Qi1 Qjo QbV Qbl QQ QGW QnO QbD QZ QIN QzM QxC QdG Qe5 QaJ Qah Qac QbG Qui QqB.
Local Opaque evaluate.
Import QcP Qq5 QaK Qb4 Qay QdM Qbf Qaf QG.
Import SourceSemantics.
Import Qaj Qam Qag Qcc Qbt QbX Qbu Qao QaU Qct Qw2 Qq5 QbG QcP QD5 QnJ QjM QbC QgP QJm QcZ Qab QNd QWG Qdd QaA5 QgI Q89 QdN QA0 Qbe QcD QaA3 Qbn Qap QaG QaL Qn3 Qdj QbY QhO QQB QaA8 QjO Qax Qbj QaO Qbw QZ Qmy QaA9.
Import asm.
Import panLang.
Import Qga Q1p QVq.
Import Parameters.
Import QoM QBc QrE Qt4 Qaa QJs QJx QQv Qbv QwY Qzv QbG QjC Qaj Qav.
Import SourceSemantics Parameters.
Import QaEr Quf QKd QqG QCM QNJ QNZ QtK QQ7 QaEu QaP QaEv QaEw QaF Qjx Qi0 QaMv Qbl Qabw.
Import asm.
Import QKN QbJ QaB.
Import panLang.
Import QWJ QCe QZ8 QiH Qac6 QacD Qae Qc0 Qad Qa2 Qab QK5 Q6W Qap QacF QaEx QaAa Qkx Qai QQ Qaw Qa5t Qi0 QaV QacE QacG QVq QBc Qabw QUS Qga QaG QacW.
Definition Yd9f:prog 64:=Store(increment(strlit "msg")(n2w 168))(Const(n2w 1)).
Definition Yd9g:prog 64:=Store(increment(strlit "msg")(n2w 104))(Var Local(strlit "daddr")).
Example delegated_result_store_shape:Yoa=Seq(Assign Local(strlit "code")(RField 0(Var Local(strlit "dcode"))))
(Seq(Assign Local(strlit "code_n")(RField 1(Var Local(strlit "dcode"))))(Seq Yd9f Yd9g)).
Proof. reflexivity. Qed.
Theorem Yd9h {F}(en s t:state 64 F)child msg:mapped en ->FLOOKUP(globals en)(strlit "ev")=Some(ValWord child) ->YdT child ->Yj en child 112=Word msg ->reached YaI en Yoa s ->evaluate(Yoa,s)=(None,t) ->Yj t msg 168=Word(n2w 1).
Proof.
intros M Ev Cells Link At Run;rewrite delegated_result_store_shape in At,Run.
destruct(YLq _ _ _ _ Run)as(u&A&B);destruct(YLq _ _ _ _ B)as(v&X&Y);destruct(YLq _ _ _ _ Y)as(z&Flag&Target).
pose proof(reached_child _ _ _ _ _ _ At(seq_right_run _ _ _ _ A))as Next.
pose proof(reached_child _ _ _ _ _ _ Next(seq_right_run _ _ _ _ X))as Both.
pose proof(reached_child _ _ _ _ _ _ Both(seq_left_run _ _ _))as One.
pose proof(reached_child _ _ _ _ _ _ Both(seq_right_run _ _ _ _ Flag))as Two.
assert(Dom:memaddrs en(child+n2w 112)%w)by(rewrite(proj2 M);apply(proj2 Cells);try lia;reflexivity).
pose proof(YbRA en v child msg Yd9f(proj1 M)Ev Dom Link One eq_refl)as Mv.
pose proof(YbRA en z child msg Yd9g(proj1 M)Ev Dom Link Two eq_refl)as Mz.
destruct(YbK v z(increment(strlit "msg")(n2w 168))(Const(n2w 1))_(n2w 1) (Ybe v _ msg _ Mv)eq_refl Flag)as(_&Written&_).
set(e:=(Var Local(strlit "daddr"):exp 64)).
assert(Value:exists w,eval z e=Some(ValWord w)).
{ destruct(eval z e)as[val|]eqn:V.
- destruct(YKz YWr Yob dispatch_writer_exclusion YaI FEMPTY dispatch_message_shapes en z _ _(proj1 M)ltac:(intros k sh Bad;discriminate Bad)Two eq_refl val V)as(w& ->);eauto.
- exfalso;unfold Yd9g in Target;rewrite evaluate_eqn in Target;cbn[evaluate_body]in Target;rewrite(Ybe z _ msg _ Mz)in Target;change(eval z e=None)in V;unfold e in V;rewrite V in Target;discriminate. }
destruct Value as(w&V).
destruct(YbK z t(increment(strlit "msg")(n2w 104))e _ w(Ybe z _ msg _ Mz)V Target)as(_&_&Keep).
unfold Yj;rewrite Keep;[exact Written|intro Eq;apply WORD_EQ_ADD_LCANCEL in Eq;discriminate Eq].
Qed.
End QacX.
