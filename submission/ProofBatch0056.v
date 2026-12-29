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

Module QabP.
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
Import Qad QgT QZ Qae QaG QaK QaZ Qay Qak QaD QN QT Qgv Qn8 Qa6 Qbf Qa0 Qap QiZ Qbc Ql6 Qgs Qnv QdM Qlw QiG Qm4 QuW Qej Qec QaH Qw4 QoT QyD Qdj QO0 QKT Quy QdI QcN Qoe Qac QR4 QRt QSd QvH QSe Qys QLq.
Import Parameters.
Import Qgf QeT Qsp QPj QgP QRX QxG Qfi QSI QsT QSf Qa5.
Import alignment.
Import Qas QTf QaI QlP Qfi QTb QgD QaA Qbb QcN QQc QIX QKe QkV QTq QTi QTc QsT QSV QyE QB7 Qkk QHQ Qjx QZc QY7 QLe Q1F QuW Qab2 QJn QWa Qab3 Qab4 Qab5 QTE Qab6 Qab7 Qaq QaDw QabO.
Theorem Yd6m {F}(s t:state 64 F)r count frontier live nl rest n p d ret:
let a:=table_arrays_at r in let tab:=Yx r in let ks:=array_keys a in let ns:=array_nodes a in let ord:=array_order a in
let size:=Yau r in let stride:=table_stride r in let cap:=YcZ a in let ni:=YQ3 frontier rest in let next:=YRi frontier rest in
sourceBase<=w2n tab ->aligned 3 ns ->YdE s tab ks ns ord count size stride cap ->
Ydf s tab(YrG rest)frontier cap stride ->Yu9 s tab ns frontier(fun j=>live j \/j=nl)rest ->
w2n frontier<=cap ->w2n next<=cap+1 ->live n ->w2n ni<=cap ->w2n nl<=cap ->w2n n<=cap ->w2n p<=cap ->
mapped s ->Ya s(strlit "t")tab ->Ya s(strlit "d")d ->Ya s(strlit "nl")nl ->Ya s(strlit "n")n ->Ya s(strlit "p")p ->
evaluate(Yoq,s)=(Some(panSem.Return ret),t) ->
forall base bytes cell,YnB base bytes tab ks ns ord cap stride ->YB base bytes cell ->memory t cell=memory s cell.
Proof.
intros a tab ks ns ord size stride cap ni next Low Al Layout Head Pool Max Max' Ln BI BL BN BP M T Bit L N P Run;pose proof(proj1 M)as Code.
change Yoq with(DecCall(strlit "ni")One(strlit "htab_new_internal")[Var Local(strlit "t");Var Local(strlit "d")]Yut)in Run.
destruct(Ya8 _ _ _ _ _ _ _ _ Run)as(vs&pc&ls&sh&id&z&fin&Args&Look&Call&Tail& ->).
cbn[extra.OPT_MMAP eval]in Args;rewrite T,Bit in Args;injection Args as<-.
assert(Fn:FLOOKUP Yi(strlit "htab_new_internal")=Some([(strlit "t",One);(strlit "bit",One)],(Yh guestFn_htab_new_internal,One)))by(vm_compute;reflexivity).
unfold lookup_code in Look;rewrite Code,Fn in Look;destruct(_&&_)%bool in Look;[injection Look as<- <- <-|discriminate Look].
lazymatch type of Call with evaluate(_,?st)=_=>set(entry:=st)in*end.
destruct(Yd6H entry z r count frontier live nl rest d id Low Al Layout Head(Yd5b s entry _ _ _ _ _ eq_refl eq_refl Pool)Max M eq_refl eq_refl Call)as(-> &Lay&H&New).
lazymatch type of Tail with evaluate(_,?st)=_=>set(pre:=st)in*end.
assert(PoolPre:Yu9 pre tab ns next(Yj5 live ni nl)(tl rest))by(exact(Yd5b z pre _ _ _ _ _ eq_refl eq_refl New)).
assert(Tp:Ya pre(strlit "t")tab)by(apply Yat;[discriminate|exact T]).
assert(Ip:Ya pre(strlit "ni")ni)by(apply YaS).
assert(Lp:Ya pre(strlit "nl")nl)by(apply Yat;[discriminate|exact L]).
assert(Np:Ya pre(strlit "n")n)by(apply Yat;[discriminate|exact N]).
assert(Pp:Ya pre(strlit "p")p)by(apply Yat;[discriminate|exact P]).
intros base bytes cell Apart Own.
transitivity(memory pre cell).
- pose proof Lay as(R&_&_&_&_&_&_&_&Ns&_).
assert(Read:eval pre(Yez 40)=Some(ValWord ns))by(exact(Ydg pre tab 40 ns Tp(proj1 Ns)(proj2 Ns))).
destruct Apart as(HT&_&NS&_);destruct Own as(Lo&Hi);unfold YU in HT,NS.
assert(Root:cell<>(tab+n2w 56)%w).
{ intro Eq;apply(f_equal w2n)in Eq;change(YlW tab ns ord cap)in R;destruct R as(HR&_);rewrite Yq in Eq by(pose proof(w2n_lt ns);lia);lia. }
assert(Area:QBI.YvA cell ns((cap+1)*32))by(unfold QBI.YvA;lia).
exact(Ybjg pre fin tab ns ord cap ni nl n p ret cell R Root Area BI BL BN BP Tp Read Ip Lp Np Pp Tail).
- change(memory z cell=memory entry cell);destruct rest as[|j tail].
+exact(Yd6k entry z r count frontier d _ Layout Head Max M eq_refl eq_refl Call base bytes cell Apart Own).
+exact(Yd6l entry z r count frontier j tail(fun j=>live j \/j=nl)d _ Low Al Layout Head(Yd5b s entry _ _ _ _ _ eq_refl eq_refl Pool)Max M eq_refl eq_refl Call base bytes cell Apart Own).
Qed.
End QabP.

Module QabQ.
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
Import Qad QgT QZ Qae QaG QaK QaZ Qay Qak QaD QN QT Qgv Qn8 Qa6 Qbf Qa0 Qap QiZ Qbc Ql6 Qgs Qnv QdM Qlw QiG Qm4 QuW Qej Qec QaH Qw4 QoT QyD Qdj QO0 QKT Quy QdI QcN Qoe Qac QR4 QRt QSd QvH QSe Qys QLq.
Import Parameters.
Import Qgf QeT Qsp QPj QgP QRX QxG Qfi QSI QsT QSf Qa5.
Import alignment.
Import Qas QTf QaI QlP Qfi QTb QgD QaA Qbb QcN QQc QIX QKe QkV QTq QTi QTc QsT QSV QyE QB7 Qkk QHQ Qjx QZc QY7 QLe Q1F QuW Qab2 QJn QWa QTE Qab8 Qab9 Qab3 Qaq QabN QabP.
Theorem Yd6n {F}(s t:state 64 F)r pos frontier live tag i rest root n p d value ret:
let a:=table_arrays_at r in let ns:=array_nodes a in let tab:=Yx r in let size:=Yau r in let ord:=array_order a in
let cap:=YcZ a in let ni:=YQ3 frontier rest in
sourceBase<=w2n tab ->aligned 3 ns ->0<w2n pos ->Yrb s r pos frontier live tag(i::rest)root ->
live n ->insertion_parent live tag(Yk7 s ns)root d p n ->w2n d<w2n(tag n) ->
mapped s ->Ya s(strlit "t")tab ->Ya s(strlit "d")d ->FLOOKUP(locals s)(strlit "value")=Some(Val value) ->
Ya s(strlit "n")n ->Ya s(strlit "p")p ->evaluate(Yjy,s)=(Some(panSem.Return ret),t) ->
forall base bytes cell,YnB base bytes tab(array_keys a)ns ord cap(table_stride r) ->YB base bytes cell ->memory t cell=memory s cell.
Proof.
intros a ns tab size ord cap ni Low Al Pos Row Sub Path Cut M T D V N P Run.
destruct(Yd6C s t r pos frontier live tag i rest root n p d value ret Low Al Pos Row Sub Path Cut M T D V N P Run)as(Journal&Balance&NewMax).
destruct Row as(Lay&Head&Pool&Bal&Nx&Bound&Linked&_).
pose proof Pool as(_&_&All&_);inversion All as[|? ? [Ix _]Others];subst.
change(0<w2n frontier<=cap)in Nx.
assert(Room:w2n pos<cap)by(unfold Ytz in Bal;assert(E:(w2n pos=?0)=false)by(apply N.eqb_neq;lia);rewrite E in Bal;lia).
assert(BI:w2n ni<=cap)by(destruct rest as[|j tail];[exact(proj2 Nx)|inversion Others as[|? ? [J _]_];subst;unfold ni,YQ3;lia]).
assert(BN:w2n n<=cap)by(pose proof(Bound _ Sub);lia).
assert(BP:w2n p<=cap)by(destruct Path as[(-> &_)|(Alive&_)];[apply N.le_0_l|pose proof(Bound _ Alive);lia]).
change Yjy with(DecCall(strlit "nl")One(strlit "htab_new_leaf")[Var Local(strlit "t");Var Local(strlit "key");Var Local(strlit "value")]Yoq)in Run.
destruct(Ya8 _ _ _ _ _ _ _ _ Run)as(vs&pc&ls&sh&id&z&fin&Args&Look&Call&Tail& ->).
cbn[extra.OPT_MMAP eval]in Args;rewrite T,V in Args;destruct(FLOOKUP(locals s)(strlit "key"));[injection Args as<-|discriminate Args].
assert(Fn:FLOOKUP Yi(strlit "htab_new_leaf")=Some([(strlit "t",One);(strlit "key",One);(strlit "value",One)],(Yh guestFn_htab_new_leaf,One)))by(vm_compute;reflexivity).
unfold lookup_code in Look;rewrite(proj1 M),Fn in Look;destruct(_&&_)%bool in Look;[injection Look as<- <- <-|discriminate Look].
lazymatch type of Call with evaluate(_,?st)=_=>set(entry:=st)in*end.
destruct(Yd6J entry z r pos frontier i rest live value id Low Al Lay Head(Yd5b s entry _ _ _ _ _ eq_refl eq_refl Pool)(proj2 Nx)Room M eq_refl eq_refl Call)as(-> &G&Lz&Hz&Pz).
lazymatch type of Tail with evaluate(_,?st)=_=>set(pre:=st)in*end.
assert(PoolPre:Yu9 pre tab ns frontier(fun j=>live j \/j=i)rest)by(exact(Yd5b z pre _ _ _ _ _ eq_refl eq_refl Pz)).
assert(Mp:mapped pre)by(exact(YQ _ entry _ _ Call M)).
assert(Tp:Ya pre(strlit "t")tab)by(apply Yat;[discriminate|exact T]).
assert(Dp:Ya pre(strlit "d")d)by(apply Yat;[discriminate|exact D]).
assert(Ip:Ya pre(strlit "nl")i)by(apply YaS).
assert(Np:Ya pre(strlit "n")n)by(apply Yat;[discriminate|exact N]).
assert(Pp:Ya pre(strlit "p")p)by(apply Yat;[discriminate|exact P]).
change(w2n(YRi frontier rest)<=cap)in NewMax.
assert(Fit:w2n(YRi frontier rest)<=cap+1)by lia.
assert(IL:w2n i<=cap)by lia.
intros base bytes cell Apart Own;transitivity(memory pre cell).
- exact(Yd6m pre fin r(pos+n2w 1)%w frontier live i rest n p d ret Low Al Lz Hz PoolPre(proj2 Nx)Fit Sub BI IL BN BP Mp Tp Dp Ip Np Pp Tail base bytes cell Apart Own).
- change(memory z cell=memory entry cell).
assert(Nz:i<>n2w 0)by(intro E;rewrite E in Ix;change(0<0<w2n frontier)in Ix;lia).
exact(Yd6j entry z tab i frontier size(table_stride r)(array_keys a)ns ord pos cap value _ M eq_refl eq_refl Head Nz IL Room Lay Call base bytes cell Apart Own).
Qed.
End QabQ.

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
Import QT QU QN Qaw Qat QaE QwI Qnv QeX QQ QbS Qmk QgM QY Qak QfB.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import Qad QgT QZ Qae QaG QaK QaZ Qay Qak QaD QN QT Qgv Qn8 Qa6 Qbf Qa0 Qap QdI QiZ Qbc Ql6 Qgs Qnv QdM Qlw QiG Qm4 QuW Qej Qec QaH Qw4 QoT QyD Qeg.

Import Q0E QxG Q2V QIX Q2F Qjx QgP Qjc Q3Z QKe Q3P Q5A QyE Q5B Q7o Q23 Q7O Qxy Qsp Qdj Q9N Q6N QLe Q1F Ql1 QZc QY7.
Import alignment.
Import Parameters.
Import Q5N.

Import QaBo Q5C Qlp Q8z Qwd Qac QA6 QN0 QYL Q4g QaCd QaCM QJn QaBs Qlj Q2O.
Import alignment.
Import Parameters.
Import QHQ QabK Qab3 QCJ Qas Qa5 QabQ Qaq.
Theorem Yd6o {F}(s t:state 64 F)r pos frontier live tag i rest root d value key side leaf ret:
let a:=table_arrays_at r in let ns:=array_nodes a in let tab:=Yx r in let size:=Yau r in let ord:=array_order a in
let cap:=YcZ a in let ni:=YQ3 frontier rest in let bits:=(n2w size*n2w 8)%w in let stored:=fun j=>slot_address(array_keys a)j(table_stride r)in
sourceBase<=w2n tab ->aligned 3 ns ->0<w2n pos ->Yrb s r pos frontier live tag(i::rest)root ->
YzG tab ord cap key size ->w2n key+size<=dimword 64 ->mapped s ->Ya s(strlit "t")tab ->Ya s(strlit "d")d ->
FLOOKUP(locals s)(strlit "value")=Some(Val value) ->Ya s(strlit "key")key ->w2n d<w2n bits ->tag leaf=bits ->
YcT s key d=Some side ->YcT s(stored leaf)d=Some(negb side) ->(forall q,w2n q<w2n d ->YcT s key q=YcT s(stored leaf)q) ->
lookup_path(YtN s ns key tag)(fun j=>j=n2w 0 \/tag j=bits)root leaf ->
evaluate(YEM Yjy,s)=(Some(panSem.Return ret),t) ->
forall base bytes cell,YnB base bytes tab(array_keys a)ns ord cap(table_stride r) ->YB base bytes cell ->memory t cell=memory s cell.
Proof.
intros a ns tab size ord cap ni bits stored Low Al Pos Row Above SR M T D V Key Cut Leaf Query Opp Earlier Path Run.
pose proof Row as(Lay&Head&Pool&Bal&Nx&Before& (Index&_) &Parts&Prefix).
change(YJ6 s ns live tag stored(n2w(size*8)))in Parts;change(YOP s ns live tag stored(n2w(size*8)))in Prefix;rewrite<-word_mul_n2w in Parts,Prefix;fold bits in Parts,Prefix.
pose proof Index as((Lo&NR&OR) &_&_&_& [ND NV] &_& [RD RV] & (Tree&Top&_) &_).
assert(NZ:forall j,live j ->j<>n2w 0)by(intros j L Eq;specialize(Before j L);rewrite Eq in Before;change(0<0<w2n frontier)in Before;lia).
destruct(YbaL s t Yjy ns root bits live tag d key stored leaf ret NZ Tree Top D Cut Key Leaf Parts ltac:(rewrite Query,Opp;destruct side;discriminate)Path
(Ydg s tab 40 ns T ND NV)(Ydg s tab 56 root T RD RV)Run)as(u&fin& (n&p&I&L&P&Par&Strict&Located) &Fr&Loc&Tail&Final).
assert(Tu:Ya u(strlit "t")tab)by(unfold Ya;rewrite(Loc(strlit "t")eq_refl ltac:(discriminate)ltac:(discriminate)ltac:(discriminate));exact T).
assert(Du:Ya u(strlit "d")d)by(unfold Ya;rewrite(Loc(strlit "d")eq_refl ltac:(discriminate)ltac:(discriminate)ltac:(discriminate));exact D).
assert(Vu:FLOOKUP(locals u)(strlit "value")=Some(Val value))by(rewrite(Loc(strlit "value")eq_refl ltac:(discriminate)ltac:(discriminate)ltac:(discriminate));exact V).
assert(Ku:Ya u(strlit "key")key)by(unfold Ya;rewrite(Loc(strlit "key")eq_refl ltac:(discriminate)ltac:(discriminate)ltac:(discriminate));exact Key).
assert(Facts:YCb s ns bits live tag stored n leaf d side).
{ split;[exact Located|split;[exact Leaf|split;[exact Parts|split;[exact Prefix|]]]].
intros x X Desc;rewrite(Prefix n x leaf L X Leaf Desc Located d Strict);exact Opp. }
assert(Ru:Yrb u r pos frontier live tag(i::rest)root).
{ apply(YJi s u);[exact(f_equal(@memory 64 F)Fr)|exact(f_equal(@memaddrs 64 F)Fr)|exact(f_equal(@be 64 F)Fr)|exact Row]. }
assert(Fu:YCb u ns bits live tag stored n leaf d side)by(change(YCb(Yl u)ns bits live tag stored n leaf d side);rewrite Fr;exact Facts).
assert(Ju:insertion_parent live tag(Yk7 u ns)root d p n)by(change(insertion_parent live tag(Yk7(Yl u)ns)root d p n);rewrite Fr;exact Par).
assert(Qu:YcT u key d=Some side)by(change(YcT(Yl u)key d=Some side);rewrite Fr;exact Query).
assert(Eu:forall q,w2n q<w2n d ->YcT u key q=YcT u(stored leaf)q)by(change(forall q,w2n q<w2n d ->YcT(Yl u)key q=YcT(Yl u)(stored leaf)q);rewrite Fr;exact Earlier).
assert(Mu:mapped u)by(change(mapped(Yl u));rewrite Fr;exact M).
intros base bytes cell Apart Own.
rewrite<-(f_equal(@memory 64 F)Final:memory fin=memory t).
transitivity(memory u cell);[exact(Yd6n u fin r pos frontier live tag i rest root n p d value ret Low Al Pos Ru L Ju Strict Mu Tu Du Vu I P Tail base bytes cell Apart Own)|].
now rewrite(f_equal(@memory 64 F)Fr:memory u=memory s).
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
Import QT QU QN Qaw Qat QaE QwI Qnv QeX QQ QbS Qmk QgM QY Qak QfB.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import Qad QgT QZ Qae QaG QaK QaZ Qay Qak QaD QN QT Qgv Qn8 Qa6 Qbf Qa0 Qap QdI QiZ Qbc Ql6 Qgs Qnv QdM Qlw QiG Qm4 QuW Qej Qec QaH Qw4 QoT QyD Qeg.

Import Q0E QxG Q2V QIX Q2F Qjx QgP Qjc Q3Z QKe Q3P Q5A QyE Q5B Q7o Q23 Q7O Qxy Qsp Qdj Q9N Q6N QLe Q1F Ql1 QZc QY7.
Import alignment.
Import Parameters.
Import Q5N.

Import QaBo Q5C Qlp Q8z Qwd QA6 QN0 QYL Q4g QJn Qlj QaC8 QaCF QIH QLY Qac QaCK QaCe Q2O Qdz Qab3 QHQ QabM QCJ Qas Qa5 QabR Qkk Qaq.
Theorem Yd6p {F}(s t:state 64 F)r pos frontier live tag i rest root value key leaf ret:
let a:=table_arrays_at r in let nodes:=array_nodes a in let tab:=Yx r in let size:=Yau r in let order:=array_order a in
let cap:=YcZ a in let stored:=fun j=>slot_address(array_keys a)j(table_stride r)in let bits:=(n2w size*n2w 8)%w in
sourceBase<=w2n tab ->aligned 3 nodes ->0<w2n pos ->Yrb s r pos frontier live tag(i::rest)root ->
YzG tab order cap key size ->w2n key+size<=dimword 64 ->
mapped s ->Ya s(strlit "t")tab ->FLOOKUP(locals s)(strlit "value")=Some(Val value) ->Ya s(strlit "key")key ->
Ya s(strlit "klen")(n2w size) ->Yky size ->Ya s(strlit "leaf")leaf ->live leaf ->tag leaf=bits ->
eval s Yoe=Some(ValWord(stored leaf)) ->lookup_path(YtN s nodes key tag)(fun j=>j=n2w 0 \/tag j=bits)root leaf ->
evaluate(Yq1,s)=(Some(panSem.Return ret),t) ->forall base bytes cell,YnB base bytes tab(array_keys a)nodes order cap(table_stride r) ->YB base bytes cell ->memory t cell=memory s cell.
Proof.
intros a nodes tab size order cap stored bits Low Al Pos Row Above SR M T V Key Len Width Leaf Live Tag A Path Run.
destruct(YbbG s t(stored leaf)key size ret M Key A Len Width Run)as[(f&w&fin&Ne&Up&Frame)|(f&g&d&fin&side&Small&Side&Opp&Earlier&New&Frame)].
- lazymatch type of Up with evaluate(_,?st)=_=>set(pre:=st)in Up end.
assert(Ru:Yrb pre r pos frontier live tag(i::rest)root)by(exact(YJi s pre _ _ _ _ _ _ _ eq_refl eq_refl eq_refl Row)).
assert(Tu:Ya pre(strlit "t")tab)by(unfold pre,Ya;cbn[set_clock set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact T).
assert(Iu:Ya pre(strlit "leaf")leaf)by(unfold pre,Ya;cbn[set_clock set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact Leaf).
assert(Vu:eval pre(Var Local(strlit "value"))=Some(Val value))by(unfold pre;cbn[eval set_clock set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact V).
pose proof(proj2(Yd6e pre fin r pos frontier live tag(i::rest)root leaf value ret Ru Live ltac:(rewrite<-word_mul_n2w;exact Tag)Tu Iu Vu Up))as Writes.
intros base bytes cell(HT&KS&NS&OS)Own.
rewrite(f_equal(@memory 64 F)Frame:memory t=memory fin);apply Writes.
intros(b&len&Seg&At);unfold YB in At,Own;unfold YU in HT,KS,NS,OS.
destruct Seg as[(-> & ->)|[(-> & ->)|[(-> & ->)|(-> & ->)]]];unfold tab,nodes,order,cap,a in*;lia.
- lazymatch type of New with evaluate(_,?st)=_=>set(pre:=st)in New end.
assert(Ru:Yrb pre r pos frontier live tag(i::rest)root)by(exact(YJi s pre _ _ _ _ _ _ _ eq_refl eq_refl eq_refl Row)).
assert(Cut:w2n d<w2n bits)by(unfold bits;rewrite word_mul_n2w,w2n_n2w,N.mod_small;[exact Small|destruct Width as[[->|[->|[->| ->]]]| ->];reflexivity]).
assert(Tu:Ya pre(strlit "t")tab)by(unfold pre,Ya;cbn[set_clock set_var set_locals locals];rewrite !FLOOKUP_UPDATE;exact T).
assert(Ku:Ya pre(strlit "key")key)by(unfold pre,Ya;cbn[set_clock set_var set_locals locals];rewrite !FLOOKUP_UPDATE;exact Key).
assert(Vu:FLOOKUP(locals pre)(strlit "value")=Some(Val value))by(unfold pre;cbn[set_clock set_var set_locals locals];rewrite !FLOOKUP_UPDATE;exact V).
assert(Du:Ya pre(strlit "d")d)by apply YaS.
intros base bytes cell Apart Own;rewrite(f_equal(@memory 64 F)Frame:memory t=memory fin).
exact(Yd6o pre fin r pos frontier live tag i rest root d value key side leaf ret Low Al Pos Ru Above SR M Tu Du Vu Ku Cut Tag Side Opp Earlier Path New base bytes cell Apart Own).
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
Import QT QU QN Qaw Qat QaE QwI Qnv QeX QQ QbS Qmk QgM QY Qak QfB.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import Qad QgT QZ Qae QaG QaK QaZ Qay Qak QaD QN QT Qgv Qn8 Qa6 Qbf Qa0 Qap QdI QiZ Qbc Ql6 Qgs Qnv QdM Qlw QiG Qm4 QuW Qej Qec QaH Qw4 QoT QyD Qeg.

Import Q0E QxG Q2V QIX Q2F Qjx QgP Qjc Q3Z QKe Q3P Q5A QyE Q5B Q7o Q23 Q7O Qxy Qsp Qdj Q9N Q6N QLe Q1F Ql1 QZc QY7.
Import alignment.
Import Parameters.
Import Q5N.

Import QaBo Q5C Qlp Q8z Qwd QA6 QN0 QYL Q4g QJn Qlj QaC8 QaCF QIH QLY Qac QaCK QaCL QQM Qoe Quy Qec Q4J QaCf Q2O Qdz QHQ Qab3 QCJ Qas Qa5 QabS Qaq.
Theorem Yd6q {F}(s t:state 64 F)r pos frontier live tag i rest root value key ret:
let a:=table_arrays_at r in let nodes:=array_nodes a in let tab:=Yx r in let size:=Yau r in let order:=array_order a in
let cap:=YcZ a in let keys:=array_keys a in let stride:=table_stride r in let stored:=fun j=>slot_address keys j stride in
sourceBase<=w2n tab ->aligned 3 nodes ->0<w2n pos ->Yrb s r pos frontier live tag(i::rest)root ->
YzG tab order cap key size ->w2n key+size<=dimword 64 ->mapped s ->Ya s(strlit "t")tab ->
FLOOKUP(locals s)(strlit "value")=Some(Val value) ->Ya s(strlit "key")key ->
Yky size ->evaluate(Yh guestFn_htab_set,s)=(Some(panSem.Return ret),t) ->
forall base bytes cell,YnB base bytes tab keys nodes order cap stride ->YB base bytes cell ->memory t cell=memory s cell.
Proof.
intros a nodes tab size order cap keys stride stored Low Al Pos Row Above SR M T V K Width Run.
pose proof Row as(Lay&Head&Pool&Bal&Nx&Before& (Index&_) &Parts&Prefix).
pose proof Index as(R&_&Len&_&Ns&_&Root& (Tree&Top&_) &_).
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
assert(NZ:leaf<>n2w 0)by(intro Eq;pose proof(Before leaf Valid)as B;rewrite Eq in B;change(0<0<w2n frontier)in B;lia).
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
intros base bytes cell Apart Own;change(memory last cell=memory s cell);rewrite<-(f_equal(@memory 64 F)F0:memory st0=memory s).
refine(Yd6p st0 last r pos frontier live tag i rest root value key leaf ret _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ base bytes cell Apart Own).
- exact Low.
- exact Al.
- exact Pos.
- apply(YJi s st0);[exact(f_equal(@memory 64 F)F0)|exact(f_equal(@memaddrs 64 F)F0)|exact(f_equal(@be 64 F)F0)|exact Row].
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
- change(lookup_path(YtN(Yl st0)nodes key tag)(fun j=>j=n2w 0 \/tag j=(n2w size*n2w 8)%w)root leaf);rewrite F0;exact Path.
- exact End.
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
Import QT QU QN Qaw Qat QaE QwI Qnv QeX QQ QbS Qmk QgM QY Qak.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import Qad QgT QZ Qae QaG QaK QaZ Qay Qak QaD QN QT Qgv Qn8 Qa6 Qbf Qa0 Qap QiZ Qbc Ql6 Qgs Qnv QdM Qlw QiG Qm4 QuW Qej Qec QaH Qw4 QoT QyD Qdj QO0 QKT Quy QdI QcN Qoe Qac Qsp Qxy QaCj Qlt QkV Qaq QaDm QBI.
Lemma Yd6r {F} (s t:state 64 F)tab idx size stride keys nodes order pos cap value ret:
mapped s ->Ya s(strlit "t")tab ->FLOOKUP(locals s)(strlit "value")=Some(Val value) ->
Ydf s tab(n2w 0)idx cap stride ->w2n idx<=cap ->w2n pos<cap ->
YdE s tab keys nodes order pos size stride cap ->
evaluate(YrC,s)=(Some(panSem.Return ret),t) ->forall base bytes cell,YnB base bytes tab keys nodes order cap stride ->YB base bytes cell ->memory t cell=memory s cell.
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
intros base bytes cell(HT&KS&NS&OS) (Lo&Hi).
unfold YU in HT,KS,NS,OS;pose proof Layout as((HR&NR&OR) &KL&KR&Pos&Width&_).
assert(Header:forall off,off<88 ->cell<>(tab+n2w off)%w).
{ intros off Small Eq;apply(f_equal w2n)in Eq;rewrite Yq in Eq by(pose proof(w2n_lt nodes);lia);lia. }
change(memory post cell=memory s cell);rewrite Else by(apply Header;lia).
apply(YbjM entry z tab idx size stride keys nodes order pos cap value _ M eq_refl eq_refl Head Ix Bound Layout Call cell).
- destruct KS as[K|K];[left;lia|right];pose proof(N.mul_le_mono_r _ _ stride Ix);rewrite N.mul_add_distr_r,N.mul_1_l in K;lia.
- apply(Ybje tab nodes order cap idx cell(proj1 Layout)Ix);unfold YvA;lia.
- intro Eq;apply(f_equal w2n)in Eq;rewrite(YMy order pos cap OR Pos)in Eq;lia.
- apply Header;lia.
- apply Header;lia.
Qed.
Theorem Yd6s {F} (s t:state 64 F)tab idx size stride keys nodes order pos cap value ret:
mapped s ->Ya s(strlit "t")tab ->FLOOKUP(locals s)(strlit "value")=Some(Val value) ->
Yd6 s tab ->Ydf s tab(n2w 0)idx cap stride ->w2n idx<=cap ->w2n pos<cap ->
YdE s tab keys nodes order pos size stride cap ->
evaluate(Yh guestFn_htab_set,s)=(Some(panSem.Return ret),t) ->forall base bytes cell,YnB base bytes tab keys nodes order cap stride ->YB base bytes cell ->memory t cell=memory s cell.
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
intros base bytes cell Apart Within;change(memory fin cell=memory s cell);rewrite<-Mem.
exact(Yd6r st0 fin tab idx size stride keys nodes order pos cap value ret(YQ _ entry _ _ Call M)T0 V0 Head0 Ix Bound Layout0 R base bytes cell Apart Within).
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
Import QT QU QN Qaw Qat QaE QwI Qnv QeX QQ QbS Qmk QgM QY Qak.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import Qad QgT QZ Qae QaG QaK QaZ Qay Qak QaD QN QT Qgv Qn8 Qa6 Qbf Qa0 Qap QiZ Qbc Ql6 Qgs Qnv QdM Qlw QiG Qm4 QuW Qej Qec QaH Qw4 QoT QyD Qdj QO0 QKT Quy QdI QcN Qoe Qac QR4 QRt QSd QvH QSe Qys QLq.
Import Parameters.
Import Qgf QeT Qsp QPj QgP QRX QxG Qfi QSI QsT QSf Qa5.
Import alignment.
Import Qas QTf QaI QlP Qfi QJn QTb QgD QaA Qbb QcN QQc QIX QKe QkV QTq QTi QTc QsT QSV QyE QB7 Qkk QHQ Qjx QVG QVH QCJ QTE QabD QBI Qaq.
Theorem Yd6t {F}(s t:state 64 F)r next i rest value ret:
let a:=table_arrays_at r in let tab:=Yx r in let ks:=array_keys a in let ns:=array_nodes a in let ord:=array_order a in
let size:=Yau r in let stride:=table_stride r in let cap:=YcZ a in
sourceBase<=w2n tab ->aligned 3 ns ->YdE s tab ks ns ord(n2w 0)size stride cap ->
Ydf s tab i next cap stride ->Yu9 s tab ns next(fun _=>False)(i::rest) ->Ytz(n2w 0)next(i::rest) ->
w2n next<=cap ->mapped s ->Ya s(strlit "t")tab ->FLOOKUP(locals s)(strlit "value")=Some(Val value) ->
evaluate(YrC,s)=(Some(panSem.Return ret),t) ->
forall base bytes cell,YnB base bytes tab ks ns ord cap stride ->YB base bytes cell ->memory t cell=memory s cell.
Proof.
intros a tab ks ns ord size stride cap Low Align Layout Head Pool Bal Max M T V Run.
pose proof Pool as(_&_&All&_);inversion All as[|? ? [Inside _]TailFree];subst.
destruct(Ya8 _ _ _ _ _ _ _ _ Run)as(vs&b&ls&rt&val&z&u&A&L&Call&Tail& ->).

cbn[extra.OPT_MMAP eval]in A;rewrite T,V in A;destruct(FLOOKUP(locals s)(strlit "key"));[injection A as<-|discriminate].
assert(Fn:FLOOKUP Yi(strlit "htab_new_leaf")=Some([(strlit "t",One);(strlit "key",One);(strlit "value",One)],(Yh guestFn_htab_new_leaf,One)))by(vm_compute;reflexivity).
unfold lookup_code in L.
rewrite(proj1 M),Fn in L.
destruct(_&&_)%bool in L;[|discriminate L].
injection L as B LS RT;subst b ls rt.
lazymatch type of Call with evaluate(_,?st)=_=>set(entry:=st)in*end.
assert(PoolEn:Yu9 entry tab ns next(fun _=>False)(i::rest))by(exact(Yd5b s entry _ _ _ _ _ eq_refl eq_refl Pool)).
destruct(Yd5l entry z r next i rest value val Low Align Layout Head PoolEn Bal Max M eq_refl eq_refl Call)
as(Id&G&Lay&H&New&B&Tag&Cell&Back&Parent).
subst val;lazymatch type of Tail with evaluate(_,?st)=_=>set(pre:=st)in*end.
assert(Tp:Ya pre(strlit "t")tab)by(apply Yat;[discriminate|exact T]).
destruct(YcO _ _ _ _ _ _ Tail)as(post&Put&End).
destruct(YbH pre post _(Var Local(strlit "nl"))_ _(Ybd pre _ _(n2w 56)Tp) (YaS _ _ _)Put)as(_&_&Else).
rewrite evaluate_eqn in End;cbn[evaluate_body eval]in End;destruct(_<=?_)in End;[injection End as<- <-|discriminate].
intros base bytes cell(HT&KS&NS&OS) (Lo&Hi).
unfold YU in HT,KS,NS,OS;pose proof Layout as((HR&NR&OR) &KL&KR&Pos&Width&_).
assert(Header:forall off,off<88 ->cell<>(tab+n2w off)%w).
{ intros off Small Eq;apply(f_equal w2n)in Eq;rewrite Yq in Eq by(pose proof(w2n_lt ns);lia);lia. }
change(memory post cell=memory s cell);rewrite Else by(apply Header;lia).
assert(Nz:i<>n2w 0)by(intro E;rewrite E in Inside;change(0<0<w2n next)in Inside;lia).
apply(Yd6N entry z tab i next size stride ks ns ord(n2w 0)cap value _ M eq_refl eq_refl Head Nz ltac:(lia)ltac:(change(0<cap);lia)Layout Call cell).
- destruct KS as[K|K];[left;lia|right];assert(Bd:w2n i*stride<=cap*stride)by(apply N.mul_le_mono_r;lia).
rewrite N.mul_add_distr_r,N.mul_1_l in K;lia.
- apply(Ybje tab ns ord cap i cell(proj1 Layout)ltac:(lia));unfold YvA;lia.
- intro Eq;apply(f_equal w2n)in Eq;rewrite(YMy ord(n2w 0)cap OR(N.le_0_l _))in Eq;change(w2n(n2w 0:word 64))with 0 in Eq;lia.
- apply Header;lia.
- apply Header;lia.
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
Import QT QU QN Qaw Qat QaE QwI Qnv QeX QQ QbS Qmk QgM QY Qak.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import Qad QgT QZ Qae QaG QaK QaZ Qay Qak QaD QN QT Qgv Qn8 Qa6 Qbf Qa0 Qap QiZ Qbc Ql6 Qgs Qnv QdM Qlw QiG Qm4 QuW Qej Qec QaH Qw4 QoT QyD Qdj QO0 QKT Quy QdI QcN Qoe Qac QR4 QRt QSd QvH QSe Qys QLq.
Import Parameters.
Import Qgf QeT Qsp QPj QgP QRX QxG Qfi QSI QsT QSf Qa5.
Import alignment.
Import Qas QTf QaI QlP Qfi QJn QTb QgD QaA Qbb QQc QIX QKe QkV QTq QTi QTc QsT QSV QyE QB7 Qkk QHQ Qjx QVG QVH QCJ QTE QV2 QcN QeT QabV Qaq.
Theorem Yd6u {F}(s t:state 64 F)r next i rest value ret:
let a:=table_arrays_at r in let tab:=Yx r in let ks:=array_keys a in let ns:=array_nodes a in let ord:=array_order a in
let size:=Yau r in let stride:=table_stride r in let cap:=YcZ a in
sourceBase<=w2n tab ->aligned 3 ns ->YdE s tab ks ns ord(n2w 0)size stride cap ->
Ydf s tab i next cap stride ->Yu9 s tab ns next(fun _=>False)(i::rest) ->Ytz(n2w 0)next(i::rest) ->
w2n next<=cap ->mapped s ->Ya s(strlit "t")tab ->FLOOKUP(locals s)(strlit "value")=Some(Val value) ->
Yd6 s tab ->evaluate(Yh guestFn_htab_set,s)=(Some(panSem.Return ret),t) ->
forall base bytes cell,YnB base bytes tab ks ns ord cap stride ->YB base bytes cell ->memory t cell=memory s cell.
Proof.
intros a tab ks ns ord size stride cap Low Align Layout Head Pool Bal Max M T V Empty Run.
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
destruct(evaluate(YrC,st0))as[[res|]finish]eqn:R;[injection Branch as -> ->|exact(False_ind _(YaaK st0 finish R))].
assert(Head0:Ydf st0 tab i next cap stride)by(unfold Ydf,Yj;change(memaddrs st0)with(memaddrs z);change(memory st0)with(memory z);rewrite Dom,Mem;exact Head).
assert(Layout0:YdE st0 tab ks ns ord(n2w 0)size stride cap)by(change(YdE z tab ks ns ord(n2w 0)size stride cap);unfold YdE,Yan,Yj;rewrite Dom,Mem;exact Layout).
assert(Pool0:Yu9 st0 tab ns next(fun _=>False)(i::rest))by(exact(Yd5b s st0 _ _ _ _ _ Mem Dom Pool)).
intros base bytes cell Away In;change(memory fin cell=memory s cell);rewrite<-Mem.
exact(Yd6t st0 fin r next i rest value ret Low Align Layout0 Head0 Pool0 Bal Max(YQ _ entry _ _ Call M)T0 V0 R base bytes cell Away In).
Qed.
End QabW.

Module QRZ.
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
Import Qad QgT QZ Qae QaG QaK QaZ Qay Qak QaD QN QT Qgv Qn8 Qa6 Qbf Qa0 Qap QiZ Qbc Ql6 Qgs Qnv QdM Qlw QiG Qm4 QuW Qej Qec QaH Qw4 QoT QyD Qdj QO0 QKT Quy QdI QcN Qoe Qac QR4 QRt QSd QvH QSe Qys QLq.
Import Parameters.
Import Qgf QeT Qsp QPj QgP QRX QxG Qfi QSI QsT QSf Qa5.
Import alignment.
Import Qas QTf QaI QlP Qfi QJn QTb QgD QaA Qbb QQc QIX QKe QkV QTq QTi QTc QsT QSV QyE QB7 Qkk QHQ Qjx QVG QVH QCJ QTE QV2 QcN QeT QWm QWb Qcp QoX QabU QabW Qaq.
Theorem Yd6v {F}(s t:state 64 F)hp r value ret:
Ybe s hp r ->Yd6 s(Yx r) ->mapped s ->Ya s(strlit "t")(Yx r) ->
FLOOKUP(locals s)(strlit "value")=Some(Val value) ->evaluate(Yh guestFn_htab_set,s)=(Some(panSem.Return ret),t) ->
forall base bytes cell,let a:=table_arrays_at r in YnB base bytes(Yx r)(array_keys a)(array_nodes a)(array_order a)(YcZ a)(table_stride r) ->YB base bytes cell ->memory t cell=memory s cell.
Proof.
intros(Base&Width&Wide&Min&Ak&An&Ao&End&pos&next&live&slots&Lay&Head&Pool&Bal&Nx&Bound&Shape)Empty M T V Run.
assert(Zero:pos=n2w 0).
{ destruct Shape as[(Z&_)|(_&root&tag&Index&_)];[exact Z|].
destruct Index as(_&_&_&_&_&_& (_&Root) & (_&Top&_) &_);unfold Yd6 in Empty;rewrite Empty in Root;injection Root as Eq;pose proof(Bound _ Top)as B;rewrite<-Eq in B;change(0<0<w2n next)in B;lia. }
subst pos.
intros base bytes cell a Apart Within;destruct slots as[|i rest].
- assert(E:next=n2w 1)by(unfold Ytz in Bal;change(w2n next=1)in Bal;rewrite<-(n2w_w2n next),Bal;reflexivity);subst next.
exact(Yd6s s t(Yx r)(n2w 1)(Yau r)(table_stride r)(array_keys a)(array_nodes a)(array_order a)(n2w 0)(YcZ a)value ret M T V Empty Head(proj2 Nx)ltac:(change(0<YcZ a);unfold a;lia)Lay Run base bytes cell Apart Within).
- assert(Pool':Yu9 s(Yx r)(array_nodes(table_arrays_at r))next(fun _=>False)(i::rest)).
{ destruct Pool as(H&U&A&Links);split;[exact H|split;[exact U|split;[|exact Links]]].
eapply Forall_impl;[|exact A];intros j[B _];split;[exact B|tauto]. }
exact(Yd6u s t r next i rest value ret Base An Lay Head Pool' Bal(proj2 Nx)M T V Empty Run base bytes cell Apart Within).
Qed.
End QRZ.

Module QUT.
Import QaV Qgo Qai QfD QZ Qg5 QgX.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ Qaf QaN Qeq Qah QcG Qe0 Qfh QcU Qdu QbO Qbv QdN QU QaS Qdx QcY ProtectedGlobal Qby Qco Qax.
Open Scope N_scope.

Import Parameters.
Import Qa9 Qbk Qf2 QbE QbH QfC Qay Qam Qa1 Qag Qak QQ Qaa QbC QaT Qdb Qfs Qf1 Qdi QeB Qbx QaY QG Qa7 Qad Qae Qao QbN.
Import SourceSemantics.
Import Qab Qaj QcT Qey Qbd QbQ Qd2 QaQ QaH Qdp QZ Qbl QG Qc6 QdS QeK QcC.
Local Opaque guestAst Yi.
Import Qek.
Import lemmas.
Import Qau QY QU Qaw Qak QZ Qdm Qc8 QcE Qfz QaT Qbk QeL QbE Qfq Qf6 QdR Qf9 Qbl Qab Qam QcS Qag Qg8 Qgi Qg2 Qgc Qhe QfX Qhg QgW Qhi Qhb QgY Qhj Qha Qgz QgJ QeU QfS QgQ Qan Qhp Qhr QaM Qhf Qhn Qcq QhC Qhx Qhy Qge QaB QhD Qht QcQ Qg4 QdJ Qay QhG Qho Qg3 QgR QgU Qbr Qch Qea QbC Qfg Qav Qah QhJ Qb0 QeD Qhk Qgt QbV QhW Qb5 QhO Qd6 Qhc QhS Qg9 QhU QhX QhM QeQ Qfr Qcr QhK Qdw Qdq Qev Qac Qaz Qfx Qfe Qbb Qas Qca QeR Qes Qf3 QaC QbA QaW Qdc Qdz Qa5 QfL QhZ Qb2 Qaq.
Import alignment.
Import Qkk QaI Qbj QlS Qfi QaO.
Theorem Yd6w {F}(s t:state 64 F)hp owns prefix r suffix:
let members:=prefix++r::suffix in
YcY s hp owns members ->List.NoDup(map Yx members) ->
memaddrs t=memaddrs s ->be t=be s ->(forall b n a,YnB b n(Yx r)(array_keys(table_arrays_at r))(array_nodes(table_arrays_at r))(array_order(table_arrays_at r))(YcZ(table_arrays_at r))(table_stride r) ->YB b n a ->memory t a=memory s a) ->
YYd t hp(Yx r)(Yau r)(table_stride r)(table_arrays_at r) ->
YcY t hp owns members/\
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
apply(Yly s t hp hp _ _ _(table_lanes q)_ Rep(N.le_refl _)Width eq_refl Dom Byte).
intros b n a Seg Cell;apply(Writes b n a);[exact(proj1(Yfg _ _)(Pairs r q R Q Diff)b n Seg)|exact Cell].
- intros b n a O Cell;apply(Writes b n a);[exact(proj1(Yfg _ _)(proj2(Items r R))b n O)|exact Cell].
Qed.
End QUT.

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
Import QT QU QN Qaw Qat QaE QwI Qnv QeX QQ QbS Qmk QgM QY Qak QfB.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import Qad QgT QZ Qae QaG QaK QaZ Qay Qak QaD QN QT Qgv Qn8 Qa6 Qbf Qa0 Qap QdI QiZ Qbc Ql6 Qgs Qnv QdM Qlw QiG Qm4 QuW Qej Qec QaH Qw4 QoT QyD Qeg.

Import Q0E QxG Q2V QIX Q2F Qjx QgP Qjc Q3Z QKe Q3P Q5A QyE Q5B Q7o Q23 Q7O Qxy Qsp Qdj Q9N Q6N QLe Q1F Ql1 QZc QY7.
Import alignment.
Import Parameters.
Import Q5N.

Import QaBo Q5C Qlp Q8z Qwd Qac QA6 QN0 QYL Q4g QaCd QaCM QJn QaBs Qlj Q2O.
Import alignment.
Import Parameters.
Import QHQ QabK Qab3 QCJ Qas Qa5 QabQ Qaq.
Theorem Yd6x {F}(s t:state 64 F)r pos frontier live tag i rest root d value key side leaf ret:
let a:=table_arrays_at r in let ns:=array_nodes a in let tab:=Yx r in let size:=Yau r in let ord:=array_order a in
let cap:=YcZ a in let ni:=YQ3 frontier rest in let bits:=(n2w size*n2w 8)%w in let stored:=fun j=>slot_address(array_keys a)j(table_stride r)in
sourceBase<=w2n tab ->aligned 3 ns ->0<w2n pos ->Yrb s r pos frontier live tag(i::rest)root ->
mapped s ->Ya s(strlit "t")tab ->Ya s(strlit "d")d ->
FLOOKUP(locals s)(strlit "value")=Some(Val value) ->Ya s(strlit "key")key ->w2n d<w2n bits ->tag leaf=bits ->
YcT s key d=Some side ->YcT s(stored leaf)d=Some(negb side) ->(forall q,w2n q<w2n d ->YcT s key q=YcT s(stored leaf)q) ->
lookup_path(YtN s ns key tag)(fun j=>j=n2w 0 \/tag j=bits)root leaf ->
evaluate(YEM Yjy,s)=(Some(panSem.Return ret),t) ->
forall base bytes cell,YnB base bytes tab(array_keys a)ns ord cap(table_stride r) ->YB base bytes cell ->memory t cell=memory s cell.
Proof.
intros a ns tab size ord cap ni bits stored Low Al Pos Row M T D V Key Cut Leaf Query Opp Earlier Path Run.
pose proof Row as(Lay&Head&Pool&Bal&Nx&Before& (Index&_) &Parts&Prefix).
change(YJ6 s ns live tag stored(n2w(size*8)))in Parts;change(YOP s ns live tag stored(n2w(size*8)))in Prefix;rewrite<-word_mul_n2w in Parts,Prefix;fold bits in Parts,Prefix.
pose proof Index as((Lo&NR&OR) &_&_&_& [ND NV] &_& [RD RV] & (Tree&Top&_) &_).
assert(NZ:forall j,live j ->j<>n2w 0)by(intros j L Eq;specialize(Before j L);rewrite Eq in Before;change(0<0<w2n frontier)in Before;lia).
destruct(YbaL s t Yjy ns root bits live tag d key stored leaf ret NZ Tree Top D Cut Key Leaf Parts ltac:(rewrite Query,Opp;destruct side;discriminate)Path
(Ydg s tab 40 ns T ND NV)(Ydg s tab 56 root T RD RV)Run)as(u&fin& (n&p&I&L&P&Par&Strict&Located) &Fr&Loc&Tail&Final).
assert(Tu:Ya u(strlit "t")tab)by(unfold Ya;rewrite(Loc(strlit "t")eq_refl ltac:(discriminate)ltac:(discriminate)ltac:(discriminate));exact T).
assert(Du:Ya u(strlit "d")d)by(unfold Ya;rewrite(Loc(strlit "d")eq_refl ltac:(discriminate)ltac:(discriminate)ltac:(discriminate));exact D).
assert(Vu:FLOOKUP(locals u)(strlit "value")=Some(Val value))by(rewrite(Loc(strlit "value")eq_refl ltac:(discriminate)ltac:(discriminate)ltac:(discriminate));exact V).
assert(Ru:Yrb u r pos frontier live tag(i::rest)root).
{ apply(YJi s u);[exact(f_equal(@memory 64 F)Fr)|exact(f_equal(@memaddrs 64 F)Fr)|exact(f_equal(@be 64 F)Fr)|exact Row]. }
assert(Ju:insertion_parent live tag(Yk7 u ns)root d p n)by(change(insertion_parent live tag(Yk7(Yl u)ns)root d p n);rewrite Fr;exact Par).
assert(Mu:mapped u)by(change(mapped(Yl u));rewrite Fr;exact M).
intros base bytes cell Apart Own.
rewrite<-(f_equal(@memory 64 F)Final:memory fin=memory t).
transitivity(memory u cell);[exact(Yd6n u fin r pos frontier live tag i rest root n p d value ret Low Al Pos Ru L Ju Strict Mu Tu Du Vu I P Tail base bytes cell Apart Own)|].
now rewrite(f_equal(@memory 64 F)Fr:memory u=memory s).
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
Import QT QU QN Qaw Qat QaE QwI Qnv QeX QQ QbS Qmk QgM QY Qak QfB.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import Qad QgT QZ Qae QaG QaK QaZ Qay Qak QaD QN QT Qgv Qn8 Qa6 Qbf Qa0 Qap QdI QiZ Qbc Ql6 Qgs Qnv QdM Qlw QiG Qm4 QuW Qej Qec QaH Qw4 QoT QyD Qeg.

Import Q0E QxG Q2V QIX Q2F Qjx QgP Qjc Q3Z QKe Q3P Q5A QyE Q5B Q7o Q23 Q7O Qxy Qsp Qdj Q9N Q6N QLe Q1F Ql1 QZc QY7.
Import alignment.
Import Parameters.
Import Q5N.

Import QaBo Q5C Qlp Q8z Qwd QA6 QN0 QYL Q4g QJn Qlj QaC8 QaCF QIH QLY Qac QaCK QaCe Q2O Qdz Qab3 QHQ QabM QCJ Qas Qa5 QabX Qkk Qaq.
Theorem Yd6y {F}(s t:state 64 F)r pos frontier live tag i rest root value key leaf ret:
let a:=table_arrays_at r in let nodes:=array_nodes a in let tab:=Yx r in let size:=Yau r in let order:=array_order a in
let cap:=YcZ a in let stored:=fun j=>slot_address(array_keys a)j(table_stride r)in let bits:=(n2w size*n2w 8)%w in
sourceBase<=w2n tab ->aligned 3 nodes ->0<w2n pos ->Yrb s r pos frontier live tag(i::rest)root ->
mapped s ->Ya s(strlit "t")tab ->FLOOKUP(locals s)(strlit "value")=Some(Val value) ->Ya s(strlit "key")key ->
Ya s(strlit "klen")(n2w size) ->Yky size ->Ya s(strlit "leaf")leaf ->live leaf ->tag leaf=bits ->
eval s Yoe=Some(ValWord(stored leaf)) ->lookup_path(YtN s nodes key tag)(fun j=>j=n2w 0 \/tag j=bits)root leaf ->
evaluate(Yq1,s)=(Some(panSem.Return ret),t) ->forall base bytes cell,YnB base bytes tab(array_keys a)nodes order cap(table_stride r) ->YB base bytes cell ->memory t cell=memory s cell.
Proof.
intros a nodes tab size order cap stored bits Low Al Pos Row M T V Key Len Width Leaf Live Tag A Path Run.
destruct(YbbG s t(stored leaf)key size ret M Key A Len Width Run)as[(f&w&fin&Ne&Up&Frame)|(f&g&d&fin&side&Small&Side&Opp&Earlier&New&Frame)].
- lazymatch type of Up with evaluate(_,?st)=_=>set(pre:=st)in Up end.
assert(Ru:Yrb pre r pos frontier live tag(i::rest)root)by(exact(YJi s pre _ _ _ _ _ _ _ eq_refl eq_refl eq_refl Row)).
assert(Tu:Ya pre(strlit "t")tab)by(unfold pre,Ya;cbn[set_clock set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact T).
assert(Iu:Ya pre(strlit "leaf")leaf)by(unfold pre,Ya;cbn[set_clock set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact Leaf).
assert(Vu:eval pre(Var Local(strlit "value"))=Some(Val value))by(unfold pre;cbn[eval set_clock set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact V).
pose proof(proj2(Yd6e pre fin r pos frontier live tag(i::rest)root leaf value ret Ru Live ltac:(rewrite<-word_mul_n2w;exact Tag)Tu Iu Vu Up))as Writes.
intros base bytes cell(HT&KS&NS&OS)Own.
rewrite(f_equal(@memory 64 F)Frame:memory t=memory fin);apply Writes.
intros(b&len&Seg&At);unfold YB in At,Own;unfold YU in HT,KS,NS,OS.
destruct Seg as[(-> & ->)|[(-> & ->)|[(-> & ->)|(-> & ->)]]];unfold tab,nodes,order,cap,a in*;lia.
- lazymatch type of New with evaluate(_,?st)=_=>set(pre:=st)in New end.
assert(Ru:Yrb pre r pos frontier live tag(i::rest)root)by(exact(YJi s pre _ _ _ _ _ _ _ eq_refl eq_refl eq_refl Row)).
assert(Cut:w2n d<w2n bits)by(unfold bits;rewrite word_mul_n2w,w2n_n2w,N.mod_small;[exact Small|destruct Width as[[->|[->|[->| ->]]]| ->];reflexivity]).
assert(Tu:Ya pre(strlit "t")tab)by(unfold pre,Ya;cbn[set_clock set_var set_locals locals];rewrite !FLOOKUP_UPDATE;exact T).
assert(Ku:Ya pre(strlit "key")key)by(unfold pre,Ya;cbn[set_clock set_var set_locals locals];rewrite !FLOOKUP_UPDATE;exact Key).
assert(Vu:FLOOKUP(locals pre)(strlit "value")=Some(Val value))by(unfold pre;cbn[set_clock set_var set_locals locals];rewrite !FLOOKUP_UPDATE;exact V).
assert(Du:Ya pre(strlit "d")d)by apply YaS.
intros base bytes cell Apart Own;rewrite(f_equal(@memory 64 F)Frame:memory t=memory fin).
exact(Yd6x pre fin r pos frontier live tag i rest root d value key side leaf ret Low Al Pos Ru M Tu Du Vu Ku Cut Tag Side Opp Earlier Path New base bytes cell Apart Own).
Qed.
End QabY.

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
Import QT QU QN Qaw Qat QaE QwI Qnv QeX QQ QbS Qmk QgM QY Qak QfB.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import Qad QgT QZ Qae QaG QaK QaZ Qay Qak QaD QN QT Qgv Qn8 Qa6 Qbf Qa0 Qap QdI QiZ Qbc Ql6 Qgs Qnv QdM Qlw QiG Qm4 QuW Qej Qec QaH Qw4 QoT QyD Qeg.

Import Q0E QxG Q2V QIX Q2F Qjx QgP Qjc Q3Z QKe Q3P Q5A QyE Q5B Q7o Q23 Q7O Qxy Qsp Qdj Q9N Q6N QLe Q1F Ql1 QZc QY7.
Import alignment.
Import Parameters.
Import Q5N.

Import QaBo Q5C Qlp Q8z Qwd QA6 QN0 QYL Q4g QJn Qlj QaC8 QaCF QIH QLY Qac QaCK QaCL QQM Qoe Quy Qec Q4J QaCf Q2O Qdz QHQ Qab3 QCJ Qas Qa5 QabY Qaq.
Theorem Yd6z {F}(s t:state 64 F)r pos frontier live tag i rest root value key ret:
let a:=table_arrays_at r in let nodes:=array_nodes a in let tab:=Yx r in let size:=Yau r in let order:=array_order a in
let cap:=YcZ a in let keys:=array_keys a in let stride:=table_stride r in let stored:=fun j=>slot_address keys j stride in
sourceBase<=w2n tab ->aligned 3 nodes ->0<w2n pos ->Yrb s r pos frontier live tag(i::rest)root ->
mapped s ->Ya s(strlit "t")tab ->
FLOOKUP(locals s)(strlit "value")=Some(Val value) ->Ya s(strlit "key")key ->
Yky size ->evaluate(Yh guestFn_htab_set,s)=(Some(panSem.Return ret),t) ->
forall base bytes cell,YnB base bytes tab keys nodes order cap stride ->YB base bytes cell ->memory t cell=memory s cell.
Proof.
intros a nodes tab size order cap keys stride stored Low Al Pos Row M T V K Width Run.
pose proof Row as(Lay&Head&Pool&Bal&Nx&Before& (Index&_) &Parts&Prefix).
pose proof Index as(R&_&Len&_&Ns&_&Root& (Tree&Top&_) &_).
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
assert(NZ:leaf<>n2w 0)by(intro Eq;pose proof(Before leaf Valid)as B;rewrite Eq in B;change(0<0<w2n frontier)in B;lia).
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
intros base bytes cell Apart Own;change(memory last cell=memory s cell);rewrite<-(f_equal(@memory 64 F)F0:memory st0=memory s).
refine(Yd6y st0 last r pos frontier live tag i rest root value key leaf ret _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ base bytes cell Apart Own).
- exact Low.
- exact Al.
- exact Pos.
- apply(YJi s st0);[exact(f_equal(@memory 64 F)F0)|exact(f_equal(@memaddrs 64 F)F0)|exact(f_equal(@be 64 F)F0)|exact Row].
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
Import QT QU QN Qaw Qat QaE QwI Qnv QeX QQ QbS Qmk QgM QY Qak.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import Qad QgT QZ Qae QaG QaK QaZ Qay Qak QaD QN QT Qgv Qn8 Qa6 Qbf Qa0 Qap QiZ Qbc Ql6 Qgs Qnv QdM Qlw QiG Qm4 QuW Qej Qec QaH Qw4 QoT QyD Qdj QO0 QKT Quy QdI QcN Qoe Qac QR4 QRt QSd QvH QSe Qys QLq.
Import Parameters.
Import Qgf QeT Qsp QPj QgP QRX QxG Qfi QSI QsT QSf Qa5.
Import alignment.
Import Qas QTf QaI QlP Qfi QTb QgD QaA Qbb QcN QQc QIX QKe QkV QTq QTi QTc QsT QSV QyE QB7 Qkk QHQ Qjx QZc QY7 QLe Q1F QuW Qab2 QJn QWa QTE Qab8 Qab9 Qab3 Qaq QabN QabP.
Definition Yd70 {F}(s:state 64 F)r pos next live tag slots root:=
let a:=table_arrays_at r in let tab:=Yx r in let ks:=array_keys a in let ns:=array_nodes a in let ord:=array_order a in
let size:=Yau r in let stride:=table_stride r in let cap:=YcZ a in
YdE s tab ks ns ord pos size stride cap/\Ydf s tab(YrG slots)next cap stride/\
Yu9 s tab ns next live slots/\Ytz pos next slots/\0<w2n next<=cap/\(forall i,live i ->0<w2n i<w2n next) /\
YuM s tab ns ord root size pos cap live tag(fun i=>Qlj.slot_address ks i stride).
Theorem Yd71 {F}(s t:state 64 F)r pos frontier live tag i rest root n p d value ret:
let a:=table_arrays_at r in let ns:=array_nodes a in let tab:=Yx r in let size:=Yau r in let ord:=array_order a in
let cap:=YcZ a in let ni:=YQ3 frontier rest in
sourceBase<=w2n tab ->aligned 3 ns ->0<w2n pos ->Yd70 s r pos frontier live tag(i::rest)root ->
live n ->insertion_parent live tag(Yk7 s ns)root d p n ->w2n d<w2n(tag n) ->
mapped s ->Ya s(strlit "t")tab ->Ya s(strlit "d")d ->FLOOKUP(locals s)(strlit "value")=Some(Val value) ->
Ya s(strlit "n")n ->Ya s(strlit "p")p ->evaluate(Yjy,s)=(Some(panSem.Return ret),t) ->
forall base bytes cell,YnB base bytes tab(array_keys a)ns ord cap(table_stride r) ->YB base bytes cell ->memory t cell=memory s cell.
Proof.
intros a ns tab size ord cap ni Low Al Pos Row Sub Path Cut M T D V N P Run.
destruct Row as(Lay&Head&Pool&Bal&Nx&Bound&Routed).
pose proof Pool as(_&_&All&_);inversion All as[|? ? [Ix _]Others];subst.
change(0<w2n frontier<=cap)in Nx.
assert(Room:w2n pos<cap)by(unfold Ytz in Bal;assert(E:(w2n pos=?0)=false)by(apply N.eqb_neq;lia);rewrite E in Bal;lia).
assert(BI:w2n ni<=cap)by(destruct rest as[|j tail];[exact(proj2 Nx)|inversion Others as[|? ? [J _]_];subst;unfold ni,YQ3;lia]).
assert(BN:w2n n<=cap)by(pose proof(Bound _ Sub);lia).
assert(BP:w2n p<=cap)by(destruct Path as[(-> &_)|(Alive&_)];[apply N.le_0_l|pose proof(Bound _ Alive);lia]).
change Yjy with(DecCall(strlit "nl")One(strlit "htab_new_leaf")[Var Local(strlit "t");Var Local(strlit "key");Var Local(strlit "value")]Yoq)in Run.
destruct(Ya8 _ _ _ _ _ _ _ _ Run)as(vs&pc&ls&sh&id&z&fin&Args&Look&Call&Tail& ->).
cbn[extra.OPT_MMAP eval]in Args;rewrite T,V in Args;destruct(FLOOKUP(locals s)(strlit "key"));[injection Args as<-|discriminate Args].
assert(Fn:FLOOKUP Yi(strlit "htab_new_leaf")=Some([(strlit "t",One);(strlit "key",One);(strlit "value",One)],(Yh guestFn_htab_new_leaf,One)))by(vm_compute;reflexivity).
unfold lookup_code in Look;rewrite(proj1 M),Fn in Look;destruct(_&&_)%bool in Look;[injection Look as<- <- <-|discriminate Look].
lazymatch type of Call with evaluate(_,?st)=_=>set(entry:=st)in*end.
destruct(Yd6J entry z r pos frontier i rest live value id Low Al Lay Head(Yd5b s entry _ _ _ _ _ eq_refl eq_refl Pool)(proj2 Nx)Room M eq_refl eq_refl Call)as(-> &G&Lz&Hz&Pz).
lazymatch type of Tail with evaluate(_,?st)=_=>set(pre:=st)in*end.
assert(PoolPre:Yu9 pre tab ns frontier(fun j=>live j \/j=i)rest)by(exact(Yd5b z pre _ _ _ _ _ eq_refl eq_refl Pz)).
assert(Mp:mapped pre)by(exact(YQ _ entry _ _ Call M)).
assert(Tp:Ya pre(strlit "t")tab)by(apply Yat;[discriminate|exact T]).
assert(Dp:Ya pre(strlit "d")d)by(apply Yat;[discriminate|exact D]).
assert(Ip:Ya pre(strlit "nl")i)by(apply YaS).
assert(Np:Ya pre(strlit "n")n)by(apply Yat;[discriminate|exact N]).
assert(Pp:Ya pre(strlit "p")p)by(apply Yat;[discriminate|exact P]).
assert(Fit:w2n(YRi frontier rest)<=cap+1).
{ destruct rest;cbn[YRi];[rewrite Yq;[lia|pose proof Lay as((_&_&OR) &_);change(w2n Yz)with 2952790016 in OR;change(dimword 64)with 18446744073709551616;change(w2n ord+(cap+1)*8<=2952790016)in OR;lia]|lia]. }
assert(IL:w2n i<=cap)by lia.
intros base bytes cell Apart Own;transitivity(memory pre cell).
- exact(Yd6m pre fin r(pos+n2w 1)%w frontier live i rest n p d ret Low Al Lz Hz PoolPre(proj2 Nx)Fit Sub BI IL BN BP Mp Tp Dp Ip Np Pp Tail base bytes cell Apart Own).
- change(memory z cell=memory entry cell).
assert(Nz:i<>n2w 0)by(intro E;rewrite E in Ix;change(0<0<w2n frontier)in Ix;lia).
exact(Yd6j entry z tab i frontier size(table_stride r)(array_keys a)ns ord pos cap value _ M eq_refl eq_refl Head Nz IL Room Lay Call base bytes cell Apart Own).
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
Import QT QU QN Qaw Qat QaE QwI Qnv QeX QQ QbS Qmk QgM QY Qak QfB.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import Qad QgT QZ Qae QaG QaK QaZ Qay Qak QaD QN QT Qgv Qn8 Qa6 Qbf Qa0 Qap QdI QiZ Qbc Ql6 Qgs Qnv QdM Qlw QiG Qm4 QuW Qej Qec QaH Qw4 QoT QyD Qeg.

Import Q0E QxG Q2V QIX Q2F Qjx QgP Qjc Q3Z QKe Q3P Q5A QyE Q5B Q7o Q23 Q7O Qxy Qsp Qdj Q9N Q6N QLe Q1F Ql1 QZc QY7.
Import alignment.
Import Parameters.
Import Q5N.

Import QaBo Q5C Qlp Q8z Qwd Qac QA6 QN0 QYL Q4g QaCd QaCM QJn QaBs Qlj Q2O.
Import alignment.
Import Parameters.
Import QHQ QabK Qab3 QCJ Qas Qa5 QabQ Qaq QTE Qaba.
Lemma Yd72 {F}(s t:state 64 F)r pos next live tag slots root:
memory t=memory s ->memaddrs t=memaddrs s ->be t=be s ->
Yd70 s r pos next live tag slots root ->Yd70 t r pos next live tag slots root.
Proof.
intros M D B(Layout&Head&Pool&Balance&Nx&Bound&Tree).
pose proof(Yd5b s t _ _ _ _ _ M D Pool)as Freed.
destruct s,t;cbn[panSem.memory panSem.memaddrs panSem.be]in M,D,B;subst.
split;[exact Layout|split;[exact Head|split;[exact Freed|split;[exact Balance|split;[exact Nx|split;[exact Bound|exact Tree]]]]]].
Qed.
Theorem Yd73 {F}(s t:state 64 F)r pos frontier live tag i rest root d value key side leaf ret:
let a:=table_arrays_at r in let ns:=array_nodes a in let tab:=Yx r in let size:=Yau r in let ord:=array_order a in
let cap:=YcZ a in let ni:=YQ3 frontier rest in let bits:=(n2w size*n2w 8)%w in let stored:=fun j=>slot_address(array_keys a)j(table_stride r)in
sourceBase<=w2n tab ->aligned 3 ns ->0<w2n pos ->Yd70 s r pos frontier live tag(i::rest)root ->
mapped s ->Ya s(strlit "t")tab ->Ya s(strlit "d")d ->
FLOOKUP(locals s)(strlit "value")=Some(Val value) ->Ya s(strlit "key")key ->w2n d<w2n bits ->tag leaf=bits ->
YcT s key d=Some side ->YcT s(stored leaf)d=Some(negb side) ->(forall q,w2n q<w2n d ->YcT s key q=YcT s(stored leaf)q) ->
lookup_path(YtN s ns key tag)(fun j=>j=n2w 0 \/tag j=bits)root leaf ->
evaluate(YEM Yjy,s)=(Some(panSem.Return ret),t) ->
forall base bytes cell,YnB base bytes tab(array_keys a)ns ord cap(table_stride r) ->YB base bytes cell ->memory t cell=memory s cell.
Proof.
intros a ns tab size ord cap ni bits stored Low Al Pos Row M T D V Key Cut Leaf Query Opp Earlier Path Run.
pose proof Row as(Lay&Head&Pool&Bal&Nx&Before&Index&Parts&Prefix).
change(YJ6 s ns live tag stored(n2w(size*8)))in Parts;change(YOP s ns live tag stored(n2w(size*8)))in Prefix;rewrite<-word_mul_n2w in Parts,Prefix;fold bits in Parts,Prefix.
pose proof Index as((Lo&NR&OR) &_&_&_& [ND NV] &_& [RD RV] & (Tree&Top&_) &_).
assert(NZ:forall j,live j ->j<>n2w 0)by(intros j L Eq;specialize(Before j L);rewrite Eq in Before;change(0<0<w2n frontier)in Before;lia).
destruct(YbaL s t Yjy ns root bits live tag d key stored leaf ret NZ Tree Top D Cut Key Leaf Parts ltac:(rewrite Query,Opp;destruct side;discriminate)Path
(Ydg s tab 40 ns T ND NV)(Ydg s tab 56 root T RD RV)Run)as(u&fin& (n&p&I&L&P&Par&Strict&Located) &Fr&Loc&Tail&Final).
assert(Tu:Ya u(strlit "t")tab)by(unfold Ya;rewrite(Loc(strlit "t")eq_refl ltac:(discriminate)ltac:(discriminate)ltac:(discriminate));exact T).
assert(Du:Ya u(strlit "d")d)by(unfold Ya;rewrite(Loc(strlit "d")eq_refl ltac:(discriminate)ltac:(discriminate)ltac:(discriminate));exact D).
assert(Vu:FLOOKUP(locals u)(strlit "value")=Some(Val value))by(rewrite(Loc(strlit "value")eq_refl ltac:(discriminate)ltac:(discriminate)ltac:(discriminate));exact V).
assert(Ru:Yd70 u r pos frontier live tag(i::rest)root).
{ apply(Yd72 s u);[exact(f_equal(@memory 64 F)Fr)|exact(f_equal(@memaddrs 64 F)Fr)|exact(f_equal(@be 64 F)Fr)|exact Row]. }
assert(Ju:insertion_parent live tag(Yk7 u ns)root d p n)by(change(insertion_parent live tag(Yk7(Yl u)ns)root d p n);rewrite Fr;exact Par).
assert(Mu:mapped u)by(change(mapped(Yl u));rewrite Fr;exact M).
intros base bytes cell Apart Own.
rewrite<-(f_equal(@memory 64 F)Final:memory fin=memory t).
transitivity(memory u cell);[exact(Yd71 u fin r pos frontier live tag i rest root n p d value ret Low Al Pos Ru L Ju Strict Mu Tu Du Vu I P Tail base bytes cell Apart Own)|].
now rewrite(f_equal(@memory 64 F)Fr:memory u=memory s).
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
Import QT QU QN Qaw Qat QaE QwI Qnv QeX QQ QbS Qmk QgM QY Qak QfB.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import Qad QgT QZ Qae QaG QaK QaZ Qay Qak QaD QN QT Qgv Qn8 Qa6 Qbf Qa0 Qap QdI QiZ Qbc Ql6 Qgs Qnv QdM Qlw QiG Qm4 QuW Qej Qec QaH Qw4 QoT QyD Qeg.

Import Q0E QxG Q2V QIX Q2F Qjx QgP Qjc Q3Z QKe Q3P Q5A QyE Q5B Q7o Q23 Q7O Qxy Qsp Qdj Q9N Q6N QLe Q1F Ql1 QZc QY7.
Import alignment.
Import Parameters.
Import Q5N.

Import QaBo Q5C Qlp Q8z Qwd QA6 QN0 QYL Q4g QJn Qlj QaC8 QaCF QIH QLY Qac QaCK QaCe Q2O Qdz Qab3 QHQ QabM QCJ Qas Qa5 QabX Qkk Qaq Qaba Qabb QaC3 QBI.
Theorem Yd74 {F}(s t:state 64 F)r pos frontier live tag i rest root value key leaf ret:
let a:=table_arrays_at r in let nodes:=array_nodes a in let tab:=Yx r in let size:=Yau r in let order:=array_order a in
let cap:=YcZ a in let stored:=fun j=>slot_address(array_keys a)j(table_stride r)in let bits:=(n2w size*n2w 8)%w in
sourceBase<=w2n tab ->aligned 3 nodes ->0<w2n pos ->Yd70 s r pos frontier live tag(i::rest)root ->
mapped s ->Ya s(strlit "t")tab ->FLOOKUP(locals s)(strlit "value")=Some(Val value) ->Ya s(strlit "key")key ->
Ya s(strlit "klen")(n2w size) ->Yky size ->Ya s(strlit "leaf")leaf ->live leaf ->tag leaf=bits ->
eval s Yoe=Some(ValWord(stored leaf)) ->lookup_path(YtN s nodes key tag)(fun j=>j=n2w 0 \/tag j=bits)root leaf ->
evaluate(Yq1,s)=(Some(panSem.Return ret),t) ->forall base bytes cell,YnB base bytes tab(array_keys a)nodes order cap(table_stride r) ->YB base bytes cell ->memory t cell=memory s cell.
Proof.
intros a nodes tab size order cap stored bits Low Al Pos Row M T V Key Len Width Leaf Live Tag A Path Run.
destruct(YbbG s t(stored leaf)key size ret M Key A Len Width Run)as[(f&w&fin&Ne&Up&Frame)|(f&g&d&fin&side&Small&Side&Opp&Earlier&New&Frame)].
- lazymatch type of Up with evaluate(_,?st)=_=>set(pre:=st)in Up end.
assert(Ru:Yd70 pre r pos frontier live tag(i::rest)root)by(exact(Yd72 s pre _ _ _ _ _ _ _ eq_refl eq_refl eq_refl Row)).
assert(Tu:Ya pre(strlit "t")tab)by(unfold pre,Ya;cbn[set_clock set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact T).
assert(Iu:Ya pre(strlit "leaf")leaf)by(unfold pre,Ya;cbn[set_clock set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact Leaf).
assert(Vu:eval pre(Var Local(strlit "value"))=Some(Val value))by(unfold pre;cbn[eval set_clock set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact V).
destruct Ru as(Lay&Head&Pool&Bal&Nx&Bound&Tree).
pose proof Lay as(Ranges&_&_&_&_&_&_&_&Ns&_).
destruct(Ybaq _ _ _ _ _ _(Ydg pre tab 40 nodes Tu(proj1 Ns)(proj2 Ns))Iu Vu Up)as(Dom&Writes).
intros base bytes cell(_&_&NS&_) (Lo&Hi).
rewrite(f_equal(@memory 64 F)Frame:memory t=memory fin);apply Writes.
intros Eq;apply(Ybje tab nodes order cap leaf cell Ranges ltac:(change(0<w2n frontier<=cap)in Nx;pose proof(Bound _ Live);lia)ltac:(unfold YvA,YU in*;lia)).
exists 8;split;[cbn;auto|exact Eq].
- lazymatch type of New with evaluate(_,?st)=_=>set(pre:=st)in New end.
assert(Ru:Yd70 pre r pos frontier live tag(i::rest)root)by(exact(Yd72 s pre _ _ _ _ _ _ _ eq_refl eq_refl eq_refl Row)).
assert(Cut:w2n d<w2n bits)by(unfold bits;rewrite word_mul_n2w,w2n_n2w,N.mod_small;[exact Small|destruct Width as[[->|[->|[->| ->]]]| ->];reflexivity]).
assert(Tu:Ya pre(strlit "t")tab)by(unfold pre,Ya;cbn[set_clock set_var set_locals locals];rewrite !FLOOKUP_UPDATE;exact T).
assert(Ku:Ya pre(strlit "key")key)by(unfold pre,Ya;cbn[set_clock set_var set_locals locals];rewrite !FLOOKUP_UPDATE;exact Key).
assert(Vu:FLOOKUP(locals pre)(strlit "value")=Some(Val value))by(unfold pre;cbn[set_clock set_var set_locals locals];rewrite !FLOOKUP_UPDATE;exact V).
assert(Du:Ya pre(strlit "d")d)by apply YaS.
intros base bytes cell Apart Own;rewrite(f_equal(@memory 64 F)Frame:memory t=memory fin).
exact(Yd73 pre fin r pos frontier live tag i rest root d value key side leaf ret Low Al Pos Ru M Tu Du Vu Ku Cut Tag Side Opp Earlier Path New base bytes cell Apart Own).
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
Import QT QU QN Qaw Qat QaE QwI Qnv QeX QQ QbS Qmk QgM QY Qak QfB.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import Qad QgT QZ Qae QaG QaK QaZ Qay Qak QaD QN QT Qgv Qn8 Qa6 Qbf Qa0 Qap QdI QiZ Qbc Ql6 Qgs Qnv QdM Qlw QiG Qm4 QuW Qej Qec QaH Qw4 QoT QyD Qeg.

Import Q0E QxG Q2V QIX Q2F Qjx QgP Qjc Q3Z QKe Q3P Q5A QyE Q5B Q7o Q23 Q7O Qxy Qsp Qdj Q9N Q6N QLe Q1F Ql1 QZc QY7.
Import alignment.
Import Parameters.
Import Q5N.

Import QaBo Q5C Qlp Q8z Qwd QA6 QN0 QYL Q4g QJn Qlj QaC8 QaCF QIH QLY Qac QaCK QaCL QQM Qoe Quy Qec Q4J QaCf Q2O Qdz QHQ Qab3 QCJ Qas Qa5 QabY Qaq Qaba Qabb Qabc.
Theorem Yd75 {F}(s t:state 64 F)r pos frontier live tag i rest root value key ret:
let a:=table_arrays_at r in let nodes:=array_nodes a in let tab:=Yx r in let size:=Yau r in let order:=array_order a in
let cap:=YcZ a in let keys:=array_keys a in let stride:=table_stride r in let stored:=fun j=>slot_address keys j stride in
sourceBase<=w2n tab ->aligned 3 nodes ->0<w2n pos ->Yd70 s r pos frontier live tag(i::rest)root ->
mapped s ->Ya s(strlit "t")tab ->
FLOOKUP(locals s)(strlit "value")=Some(Val value) ->Ya s(strlit "key")key ->
Yky size ->evaluate(Yh guestFn_htab_set,s)=(Some(panSem.Return ret),t) ->
forall base bytes cell,YnB base bytes tab keys nodes order cap stride ->YB base bytes cell ->memory t cell=memory s cell.
Proof.
intros a nodes tab size order cap keys stride stored Low Al Pos Row M T V K Width Run.
pose proof Row as(Lay&Head&Pool&Bal&Nx&Before&Index&Parts&Prefix).
pose proof Index as(R&_&Len&_&Ns&_&Root& (Tree&Top&_) &_).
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
assert(NZ:leaf<>n2w 0)by(intro Eq;pose proof(Before leaf Valid)as B;rewrite Eq in B;change(0<0<w2n frontier)in B;lia).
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
intros base bytes cell Apart Own;change(memory last cell=memory s cell);rewrite<-(f_equal(@memory 64 F)F0:memory st0=memory s).
refine(Yd74 st0 last r pos frontier live tag i rest root value key leaf ret _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ base bytes cell Apart Own).
- exact Low.
- exact Al.
- exact Pos.
- apply(Yd72 s st0);[exact(f_equal(@memory 64 F)F0)|exact(f_equal(@memaddrs 64 F)F0)|exact(f_equal(@be 64 F)F0)|exact Row].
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
Qed.
End Qabd.

Module QzR.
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
Import Qad QgT QZ Qae QaG QaK QaZ Qay Qak QaD QN QT Qgv Qn8 Qa6 Qbf Qa0 Qap QiZ Qbc Ql6 Qgs Qnv QdM Qlw QiG Qm4 QuW Qej Qec QaH Qw4 QoT QyD Qdj QO0 QKT Quy QdI QcN Qoe Qac QR4 QRt QSd QvH QSe Qys QLq.
Import Parameters.
Import Qgf QeT Qsp QPj QgP QRX QxG Qfi QSI QsT QSf Qa5.
Import alignment.
Import Qas QTf QaI QlP Qfi QJn QTb QgD QaA Qbb QQc QIX QKe QkV QTq QTi QTc QsT QSV QyE QB7 Qkk QHQ Qjx QVG QVH QCJ QTE QV2 QcN QeT QWm QWb Qcp QoX QDq QfB QpK QW9 QV3 QW0 QfL Qb2 Ql2 QabT QRZ Qaq QfK QXI Q3h Qbj QUT QabZ Qabd Qaba.
Theorem YK2 {F}(s t:state 64 F)hp r key value ret:
let a:=table_arrays_at r in let tab:=Yx r in let size:=Yau r in let cap:=YcZ a in
Ybe s hp r ->Yo s hp ->w2n hp<=w2n Yz ->
mapped s ->Ya s(strlit "t")tab ->Ya s(strlit "key")key ->
Ya s(strlit "value")value ->evaluate(Yh guestFn_htab_set,s)=(Some(panSem.Return ret),t) ->
forall cell,w2n Yz<=w2n cell ->memory t cell=memory s cell.
Proof.
intros a tab size cap Ready Heap Limit M T K V Run cell High.
assert(Apart:YnB cell 8 tab(array_keys a)(array_nodes a)(array_order a)cap(Qas.table_stride r)).
{ apply(proj1(Yfg(fun b n=>b=cell/\n=8)r));[|exact(conj eq_refl eq_refl)].
intros b n c w[-> ->]Seg;right;destruct Ready as(Base&Width&Wide&Contents);pose proof(YcA s hp _ _ _ _ Contents Base Wide c w Seg)as(_&_&End);lia. }
assert(Own:YB cell 8 cell)by(unfold YB;lia).
pose proof Ready as(Low&Width&Wide&Min&Ak&An&Ao&End&pos&frontier&live&slots&Lay&Head&Pool&Bal&Nx&Bound&Shape).
destruct Shape as[(_&Empty&_)|(Pos&root&tag&Routed)].
- exact(Yd6v s t hp r _ ret Ready Empty M T V Run cell 8 cell Apart Own).
- change(0<w2n frontier<=cap)in Nx;destruct slots as[|i rest].
+assert(Room:w2n pos<cap)by(unfold Ytz in Bal;assert(E:(w2n pos=?0)=false)by(apply N.eqb_neq;lia);rewrite E in Bal;cbn[length]in Bal;lia).
pose proof Lay as((HR&NR&OR) &KL&KN&_);change(w2n(array_order a)+(cap+1)*8<=w2n hp)in End.
refine(YcPN s t tab hp(array_keys a)(array_nodes a)(array_order a)pos size(Qas.table_stride r)cap frontier(Word value)key ret _(proj1 Nx)ltac:(lia)ltac:(lia)_ Heap _ Limit M T V K Width Run cell High).
*split;[exact(conj Lay Head)|exists root,live,tag;auto].
*change(1<=array_half a)in Min;unfold cap,YcZ;lia.
*change(w2n tab+88<=w2n hp);change(w2n tab+88<=w2n(array_nodes a))in HR;change(w2n(array_nodes a)+(cap+1)*32<=w2n(array_order a))in NR;lia.
+refine(Yd75 s t r pos frontier live tag i rest root(Word value)key ret Low An Pos _ M T V K Width Run cell 8 cell Apart Own).
exact(conj Lay(conj Head(conj Pool(conj Bal(conj Nx(conj Bound Routed)))))).
Qed.
End QzR.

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
Import QT QU QN Qaw Qat QaE QwI Qnv QeX QQ QbS Qmk QgM QY Qak.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import Qad QgT QZ Qae QaG QaK QaZ Qay Qak QaD QN QT Qgv Qn8 Qa6 Qbf Qa0 Qap QiZ Qbc Ql6 Qgs Qnv QdM Qlw QiG Qm4 QuW Qej Qec QaH Qw4 QoT QyD Qdj QO0 QKT Quy QdI QcN Qoe Qac QR4 QRt QSd QvH QSe Qys QLq.
Import Parameters.
Import Qgf QeT Qsp QPj QgP QRX QxG Qfi QSI QsT QSf Qa5.
Import alignment.
Import Qas QTf QaI QlP Qfi QJn QTb QgD QaA Qbb QQc QIX QKe QkV QTq QTi QTc QsT QSV QyE QB7 Qkk QHQ Qjx QVG QVH QCJ QTE QV2 QcN QeT QWm QWb Qcp QoX QDq QfB QpK QW9 QV3 QW0 QfL Qb2 Ql2 Qbj QabT QRZ Qaq QfK QXI.
Theorem Yd76 {F}(s t:state 64 F)hp r key value ret:
let a:=table_arrays_at r in let tab:=Yx r in let size:=Yau r in let cap:=YcZ a in
YaP s hp r ->Yo s hp ->w2n hp<=w2n Yz ->
w2n key+size+7<=w2n tab ->mapped s ->Ya s(strlit "t")tab ->Ya s(strlit "key")key ->
Ya s(strlit "value")value ->evaluate(Yh guestFn_htab_set,s)=(Some(panSem.Return ret),t) ->
forall base bytes cell,88<=w2n base ->24<=bytes ->w2n base+bytes<=w2n hp ->
YnB base bytes tab(array_keys a)(array_nodes a)(array_order a)cap(Qas.table_stride r) ->
YB base bytes cell ->memory t cell=memory s cell.
Proof.
intros a tab size cap(Ready&Shape)Heap Limit Older M T K V Run base bytes cell Base Len Top Apart Own.
destruct Shape as[Empty|(pos&frontier&live&tag&slots&root&Pos&Row)].
- exact(Yd6v s t hp r _ ret Ready Empty M T V Run base bytes cell Apart Own).
- destruct Ready as(Low&Width&Wide&Min&Ak&An&Ao&End&Rep).
destruct slots as[|i rest].
+destruct(Yd66 s r pos frontier live tag root Row)as(Fresh&rt&l&g& (Routed&Journal) &Bound).
destruct Row as(Lay&Head&Pool&Bal&Nx&_);change(0<w2n frontier<=cap)in Nx.
assert(Room:w2n pos<cap)by(unfold Ytz in Bal;assert(E:(w2n pos=?0)=false)by(apply N.eqb_neq;lia);rewrite E in Bal;cbn[length]in Bal;lia).
pose proof Lay as((HR&NR&OR) &KL&KN&_);change(w2n(array_order a)+(cap+1)*8<=w2n hp)in End.
refine(Yble s t tab(array_keys a)(array_nodes a)(array_order a)pos size(Qas.table_stride r)cap frontier hp key value ret base bytes M Heap _ Limit _ T K V _ Base Len Top Apart Run cell Own).
*change(w2n tab+88<=w2n hp);change(w2n tab+88<=w2n(array_nodes a))in HR;change(w2n(array_nodes a)+(cap+1)*32<=w2n(array_order a))in NR;lia.
*change(1<=array_half a)in Min;unfold cap,YcZ;lia.
*right;split;[exact Width|split;[split;[exact Fresh|exists rt,l,g;auto]|lia|| (repeat split;lia)]].
+exact(Yd6q s t r pos frontier live tag i rest root(Word value)key ret Low An Pos Row(or_intror Older)ltac:(pose proof(w2n_lt tab);lia)M T V K Width Run base bytes cell Apart Own).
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
Import QT QU QN Qaw Qat QaE QwI Qnv QeX QQ QbS Qmk QgM QY Qak.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import Qad QgT QZ Qae QaG QaK QaZ Qay Qak QaD QN QT Qgv Qn8 Qa6 Qbf Qa0 Qap QiZ Qbc Ql6 Qgs Qnv QdM Qlw QiG Qm4 QuW Qej Qec QaH Qw4 QoT QyD Qdj QO0 QKT Quy QdI QcN Qoe Qac QR4 QRt QSd QvH QSe Qys QLq.
Import Parameters.
Import Qgf QeT Qsp QPj QgP QRX QxG Qfi QSI QsT QSf Qa5.
Import alignment.
Import Qas QTf QaI QlP Qfi QJn QTb QgD QaA Qbb QQc QIX QKe QkV QTq QTi QTc QsT QSV QyE QB7 Qkk QHQ Qjx QVG QVH QCJ QTE QV2 QcN QeT QWm QWb Qcp QoX QDq QfB QpK QW9 QV3 QW0 QfL Qb2 Ql2 Qbj.
Theorem Yd77 {F}(s t:state 64 F)hp r key value ret:
let a:=table_arrays_at r in let tab:=Yx r in let size:=Yau r in
YaP s hp r ->Yo s hp ->aligned 3 hp ->w2n hp<=w2n Yz ->
w2n key+size+7<=w2n tab ->mapped s ->Ya s(strlit "t")tab ->Ya s(strlit "key")key ->
FLOOKUP(locals s)(strlit "value")=Some(Val value) ->evaluate(Yh guestFn_htab_set,s)=(Some(panSem.Return ret),t) ->
YaP t hp r \/exists nodes order stop,Yo t stop/\aligned 3 stop/\YaP t stop(relocated_row r hp nodes order).
Proof.
intros a tab size(Ready&Shape)Heap Al Lim Older M T K V Run.
destruct Shape as[Empty|(pos&frontier&live&tag&slots&root&Pos&Row)].
{ left;exact(proj2(Yd65 s t hp r value ret Ready Empty M T V Run)). }
set(cap:=YcZ a).
destruct(classical_dec(slots=[] /\w2n frontier=cap))as[(-> &Full)|Spare].
- assert(Q:YoP tab hp(array_keys a)(array_nodes a)(array_order a)cap(Qas.table_stride r)key size).
{ pose proof(proj1 Row)as Lay;pose proof Lay as((_&NR&_) &KL&_).
destruct Ready as(_&_&_&_&_&_&_&End&_).
change(w2n tab+88<=w2n(array_keys a))in KL;change(w2n(array_nodes a)+(cap+1)*32<=w2n(array_order a))in NR.
pose proof(proj1(proj1 Lay))as Lo;change(w2n tab+88<=w2n(array_nodes a))in Lo.
change(w2n(array_order a)+(cap+1)*8<=w2n hp)in End.
split;[apply Ybkx;lia|split;[lia|apply(Ybkz s tab(array_keys a)(array_nodes a)(array_order a)pos size(Qas.table_stride r)cap key Lay);[apply Ybkx;lia|lia]]]. }
exact(Yd68 s t hp r pos frontier live tag root key value ret Ready Pos Row Full Heap Al Lim Q M T K V Run).
- left;pose proof Row as(Lay&Head&Pool&Bal&Nx&Rest);change(0<w2n frontier<=cap)in Nx.
assert(Room:Yd6b frontier slots cap).
{ intro E;subst slots;assert(Ne:w2n frontier<>cap)by tauto.
unfold Ytz in Bal;assert(Z:(w2n pos=?0)=false)by(apply N.eqb_neq;lia);rewrite Z in Bal;change(w2n frontier=2*w2n pos+0)in Bal.
unfold cap,YcZ in*;lia. }
destruct Ready as(Base&Width&Step&Min&Ak&An&Ao&End&Rep).
assert(Fit:w2n key+size<=dimword 64)by(pose proof(w2n_lt tab);lia).
destruct(Yd6i s t r pos frontier live tag slots root value key ret Base An Pos Row Room(or_intror Older)Fit M T V K Width Run)as[Old|(p&d&New)].
+split;[exact(conj Base(conj Width(conj Step(Yd5s t r hp _ _ _ _ _ _ Min Ak An Ao End Pos Old))))|right;do 6 eexists;exact(conj Pos Old)].
+pose proof Lay as((_&_&Limit) &_&_&Bound&_);change(w2n Yz)with 2952790016 in Limit.
assert(P:0<w2n(pos+n2w 1)%w)by(rewrite Yq;[lia|change(dimword 64)with 18446744073709551616;lia]).
split;[exact(conj Base(conj Width(conj Step(Yd5s t r hp _ _ _ _ _ _ Min Ak An Ao End P New))))|right;do 6 eexists;exact(conj P New)].
Qed.
End Qabf.

Module Qabg.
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

Import Qmu Qmv.
Local Abbreviation union_body:= (Yh guestFn_htab_union_into).
Local Abbreviation setter:= (Yh guestFn_htab_set).
Import Ql0 Qfj Qaq Qgb QdA Qec QaH Qb2 Qm9 Qej QkV QgP Qjx Ql1 QmX Qlp QjO Qlj Qjc QY QJn Qio Qfi Qa5 QsT QaZs QaZe QHQ QaI QoX Qcp QCJ Qas QlS QWa QaJo.
Theorem Yd78 {F}(s t:state 64 F)r pos next live tag slots root:
let a:=table_arrays_at r in let tab:=Yx r in let size:=Yau r in let stride:=table_stride r in let lanes:=table_lanes r in
let ks:=array_keys a in let ns:=array_nodes a in let ord:=array_order a in let cap:=YcZ a in
aligned 3 ks ->Yky size ->memaddrs t=memaddrs s ->be t=be s ->
(forall b len cell,YZ r b len ->YB b len cell ->memory t cell=memory s cell) ->
Yrb s r pos next live tag slots root ->Yrb t r pos next live tag slots root.
Proof.
intros a tab size stride lanes ks ns ord cap Al Width Dom Endian Same(Layout&Head&Pool&Balance&Nx&Bound& (Idx&Parents&Entries) &Part&Prefix).
change(YdE s tab ks ns ord pos size stride cap)in Layout;change(0<w2n next<=cap)in Nx.
assert(Step:stride=8*lanes)by reflexivity.
change(forall b n cell,YtE tab ks ns ord cap stride b n ->YB b n cell ->memory t cell=memory s cell)in Same.
pose proof Layout as((Floor&NR&OR) &KF&KN&Pc&Small&Len&Str&Ks&Ns&Count&Ord).
assert(Slot:forall off v,off<=80 ->Yan s tab off v ->Yan t tab off v).
{ intros off v O[D V];split;[rewrite Dom;exact D|unfold Yj;rewrite(Same tab 88 _(or_introl(conj eq_refl eq_refl)));[exact V|]].
unfold YB;rewrite Yq by(pose proof(w2n_lt ns);lia);lia. }
assert(AnyNode:forall i off,0<w2n i<w2n next ->off<32 ->memory t(YbO ns i(n2w off))=memory s(YbO ns i(n2w off))).
{ intros i off Valid O;apply(Same ns((cap+1)*32));[right;right;left;auto|].
assert(Of:w2n(n2w off:word 64)=off)by(rewrite w2n_n2w,N.mod_small;[reflexivity|change(off<18446744073709551616);lia]).
unfold YB;rewrite(Yq7 ns i(n2w off)cap ltac:(pose proof(w2n_lt ord);lia)ltac:(lia)ltac:(lia)),Of;lia. }
assert(Node:forall i off,live i ->off<32 ->memory t(YbO ns i(n2w off))=memory s(YbO ns i(n2w off)))by(intros;eapply AnyNode;auto).
assert(Routed:YuM t tab ns ord root size pos cap live tag(fun i=>Qlj.slot_address ks i stride)).
{ pose proof Idx as(_&_&_&_&_&_&Root&Tree&Rows).
split.
+split;[exact(proj1 Layout)|split;[exact Pc|]].
repeat first[split;[apply Slot;[lia|assumption]|]|split;[apply(YZX s t ns ns root _ cap live tag Tree);
intros i off Alive O;split;[apply Node;assumption|rewrite Dom;auto]|]].
intros j In;destruct(Rows j In)as(i&Read&Alive);exists i;split;[|exact Alive].
rewrite(Same ord((cap+1)*8));[exact Read|right;right;right;auto|].
unfold YB;rewrite(YMy ord j cap OR ltac:(lia));lia.
+set(bits:=n2w(size*8):word 64)in*.
assert(Tree0:YqV s ns bits live tag)by(unfold bits;rewrite<-word_mul_n2w;exact(proj1 Tree)).
apply(Ybau s t ns ns bits live tag Tree0(fun i=>Qlj.slot_address ks i stride)(fun i=>Qlj.slot_address ks i stride));[| |exact Part|exact Prefix].
*intros i side Alive _;unfold Ykd;destruct side;rewrite Node by(assumption||lia);reflexivity.
*intros i q Alive Tag Cut;pose proof(Bound i Alive)as Valid.
assert(Fit:w2n ks+(cap+1)*stride<dimword 64)by(pose proof(w2n_lt ns);lia).
destruct(Yblk ks i size stride lanes cap Al Step Small ltac:(lia)Fit)as(_&Cells).
assert(A:Qlj.slot_address ks i stride=(ks+i*n2w stride)%w).
{ unfold Qlj.slot_address,byte_offset;rewrite<-(n2w_w2n i)at 2;rewrite word_mul_n2w;reflexivity. }
assert(J:w2n q/8<size).
{ unfold bits in Cut;rewrite w2n_n2w in Cut;apply N.Div0.div_lt_upper_bound;pose proof(N.mod_le(size*8)(dimword 64)ltac:(discriminate));lia. }
unfold YcT,Yhn,mem_load_byte;rewrite Dom,Endian,A.
rewrite(Same ks((cap+1)*stride));[reflexivity|right;left;auto|apply Cells;exists(w2n q/8);auto]. }
split.
- change(YdE t tab ks ns ord pos size stride cap);pose proof(proj1 Layout)as Range;unfold YdE;repeat first[assumption|solve[eapply Slot;[lia|assumption]]|split;[apply Slot;[lia|assumption]|]|split;[assumption|]].
- split;[|].
+intros off v Cases;apply Slot;[destruct Cases as[[= -> ->]|[[= -> ->]|[[= -> ->]|[= -> ->]]]];lia|apply Head;exact Cases].
+split.
*destruct Pool as(H&U&All&Links);split;[apply Slot;[lia|exact H]|split;[exact U|split;[exact All|]]].
apply(YcTT s t ns slots Links);intros i I;apply AnyNode;[rewrite Forall_forall in All;exact(proj1(All i I))|lia].
*split;[exact Balance|split;[exact Nx|split;[exact Bound|]]].
split;[|exact(proj2 Routed)];split;[exact(proj1 Routed)|split].
-- pose proof Idx as(_&_&_&_&_&_&_& (Tree&Top&_) &_).
exact(Yd21 s(memory t)ns ns root(n2w size*n2w 8)%w live tag Parents Tree Top Node).
-- intros j J;destruct(Entries j J)as(i&E&I&Tag&Back);exists i;split.
++change(memory t(Yfl ord j)=Word i);rewrite(Same ord((cap+1)*8));[exact E|right;right;right;auto|].
unfold YB;rewrite(YMy ord j cap OR ltac:(lia));lia.
++split;[exact I|split;[exact Tag|change(YfS(memory t)ns i 16=j);unfold YfS;rewrite Node by(exact I||lia);exact Back]].
Qed.
End Qabg.

Module QeP.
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

Import Qmu Qmv.
Local Abbreviation union_body:= (Yh guestFn_htab_union_into).
Local Abbreviation setter:= (Yh guestFn_htab_set).
Import Ql0 Qfj Qaq Qgb QdA Qec QaH Qb2 Qm9 Qej QkV QgP Qjx Ql1 QmX Qlp QjO Qlj Qjc QY QJn Qio Qfi Qa5 QsT QaZs QaZe QHQ QaI QoX Qcp QCJ Qas QlS QWa QaJo QaO Qabg QB1 Qkk Qbj.
Lemma Yep {F}(s t:state 64 F)hp r:
YaP s hp r ->memaddrs t=memaddrs s ->be t=be s ->
(forall b len cell,YZ r b len ->YB b len cell ->memory t cell=memory s cell) ->
YaP t hp r.
Proof.
intros((Base&Width&Wide&Rep) &Shape)Dom Byte Same;pose proof Rep as(Min&Al&An&Ao&End&pos&next&live&slots&Layout&_).
split.
- split;[exact Base|split;[exact Width|split;[exact Wide|exact(Yly s t hp hp _ _ _(table_lanes r)_ Rep(N.le_refl _)Width eq_refl Dom Byte Same)]]].
- destruct Shape as[Empty|(p&q&vl&tag&free&root&Pos&Linked)].
+left;unfold Yd6,Yj in*.
rewrite(Same(Yx r)88 _(or_introl(conj eq_refl eq_refl)));[exact Empty|].
destruct Layout as((Floor&NR&OR) &_);unfold YB;rewrite Yq by(pose proof(w2n_lt(array_nodes(table_arrays_at r)));lia);lia.
+right;exists p,q,vl,tag,free,root;split;[exact Pos|exact(Yd78 s t r p q vl tag free root Al Width Dom Byte Same Linked)].
Qed.
Lemma Yd79 {F}(s t:state 64 F)hp changed other:
YaP s hp other ->Yav(YZ other)changed ->
memaddrs t=memaddrs s ->be t=be s ->YvJ(YDH changed)(memory s)(memory t) ->
YaP t hp other.
Proof.
intros Row Sep D B W;apply(Yep s t hp other Row D B).
intros b len addr Seg Cell;apply W;apply(Yd4u changed b len addr);[intros c k e n[-> ->]S;exact(Sep b len e n Seg S)|exact Cell].
Qed.
End QeP.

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
Import QT QU QN Qaw Qat QaE QwI Qnv QeX QQ QbS Qmk QgM QY Qak.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import Qad QgT QZ Qae QaG QaK QaZ Qay Qak QaD QN QT Qgv Qn8 Qa6 Qbf Qa0 Qap QiZ Qbc Ql6 Qgs Qnv QdM Qlw QiG Qm4 QuW Qej Qec QaH Qw4 QoT QyD Qdj QO0 QKT Quy QdI QcN Qoe Qac QR4 QRt QSd QvH QSe Qys QLq.
Import Parameters.
Import Qgf QeT Qsp QPj QgP QRX QxG Qfi QSI QsT QSf Qa5.
Import alignment.
Import Qas QTf QaI QlP Qfi QJn QTb QgD QaA Qbb QQc QIX QKe QkV QTq QTi QTc QsT QSV QyE QB7 Qkk QHQ Qjx QVG QVH QCJ QTE QV2 QcN QeT QWm QWb Qcp QoX QDq QfB QW9 QV3 QW0 QfL Qb2 Ql2 QabT QRZ Qaq QfK QXI Qabe Qabf QpK QeP Qbj QUT.
Lemma Yd7A {F}(s t:state 64 F)hp stop row peer ns ord:
Ybe s hp peer ->Ybe t stop(relocated_row row hp ns ord) ->
Yav(YZ peer)row ->Yav(YZ peer)(relocated_row row hp ns ord).
Proof.
intros(Base&Width&Wide&Rep)(_&_&_&Min&Ak&An&Ao&End&pos&next&live&slots&Layout&_)Old.
pose proof Layout as((H&NR&OR) &KL&KN&_).
intros b len c n Seg Target;pose proof(YcA s hp _ _ _ _ Rep Base Wide b len Seg)as(_&_&Below).
destruct Target as[(-> & ->)|[(-> & ->)|[(-> & ->)|(-> & ->)]]].
- apply(Old b len(Yx row)88 Seg);left;auto.
- left;exact Below.
- left;cbn[relocated_row table_arrays_at array_keys array_nodes]in KN|-*;lia.
- left;cbn[relocated_row table_arrays_at array_keys array_nodes array_order]in KN,NR|-*;lia.
Qed.
Theorem Yd7B {F}(s t:state 64 F)hp r peer key value ret:
YaP s hp r ->YaP s hp peer ->Yav(YZ peer)r ->
Yo s hp ->aligned 3 hp ->w2n hp<=w2n Yz ->w2n key+Yau r+7<=w2n(Yx r) ->
mapped s ->Ya s(strlit "t")(Yx r) ->Ya s(strlit "key")key ->Ya s(strlit "value")value ->
evaluate(Yh guestFn_htab_set,s)=(Some(panSem.Return ret),t) ->
YaP t hp peer/\(YaP t hp r \/exists ns ord stop,Yo t stop/\aligned 3 stop/\
YaP t stop(relocated_row r hp ns ord) /\Yav(YZ peer)(relocated_row r hp ns ord)).
Proof.
intros Row Peer Apart Ptr Al Limit Older M T K V Run.
pose proof(Yd76 s t hp r key value ret Row Ptr Limit Older M T K V Run)as W.
pose proof Peer as((Base&Width&Wide&Contents) &_).
split.
- apply(Yep s t hp peer Peer(proj1(evaluate_invariants _ _ _ _ Run))(proj1(proj2(proj2(evaluate_invariants _ _ _ _ Run))))).
intros b len c Seg Own;destruct(YcA s hp _ _ _ _ Contents Base Wide b len Seg)as(Low&Len&Top).
exact(W b len c Low Len Top(proj1(Yfg _ _)Apart b len Seg)Own).
- destruct(Yd77 s t hp r key(Word value)ret Row Ptr Al Limit Older M T K V Run)as[Same|(ns&ord&stop&Hp&Align&New)].
+left;exact Same.
+right;exists ns,ord,stop;exact(conj Hp(conj Align(conj New(Yd7A s t hp stop r peer ns ord(proj1 Peer)(proj1 New)Apart)))).
Qed.
End Qabh.

Module QZe.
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
Import Qad QgT QZ Qae QaG QaK QaZ Qay Qak QaD QN QT Qgv Qn8 Qa6 Qbf Qa0 Qap QiZ Qbc Ql6 Qgs Qnv QdM Qlw QiG Qm4 QuW Qej Qec QaH Qw4 QoT QyD Qdj QO0 QKT Quy QdI QcN Qoe Qac QR4 QRt QSd QvH QSe Qys QLq.
Import Parameters.
Import Qgf QeT Qsp QPj QgP QRX QxG Qfi QSI QsT QSf Qa5.
Import alignment.
Import Qas QTf QaI QlP Qfi QJn QTb QgD QaA Qbb QQc QIX QKe QkV QTq QTi QTc QsT QSV QyE QB7 Qkk QHQ Qjx QVG QVH QCJ QTE QV2 QcN QeT QWm QWb Qcp QoX QDq QfB QW9 QV3 QW0 QfL Qb2 Ql2 QabT QRZ Qaq QfK QXI Qabe Qabf QpK QeP Qbj QUT QB1.
Lemma Yd7C {F}(t:state 64 F)r hp ns ord stop base bytes:
Ybe t stop(relocated_row r hp ns ord) ->w2n base+bytes<=w2n hp ->
YU base bytes(Yx r)88 ->
Yav(fun b n=>b=base/\n=bytes)(relocated_row r hp ns ord).
Proof.
intros(_&_&_&Min&Ak&An&Ao&End&pos&next&live&slots&Layout&_)Below Header.
pose proof Layout as((H&NR&OR) &KL&KN&_).
intros b len c n[-> ->]Target;destruct Target as[(-> & ->)|[(-> & ->)|[(-> & ->)|(-> & ->)]]].
- exact Header.
- left;exact Below.
- left;cbn[relocated_row table_arrays_at array_keys array_nodes]in KN|-*;lia.
- left;cbn[relocated_row table_arrays_at array_keys array_nodes array_order]in KN,NR|-*;lia.
Qed.
Lemma Yd7D r child:
w2n child+280<=dimword 64 ->Yav(fun b n=>b=child/\n=280)r ->
~YDH r(child+n2w 176)%w/\ ~YDH r(child+n2w 272)%w.
Proof.
intros Room Apart;split;apply(Yd4u r child 280);try exact Apart;unfold YB;rewrite Yq by lia;lia.
Qed.
End QZe.

Module QjI.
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
Import Qad QgT QZ Qae QaG QaK QaZ Qay Qak QaD QN QT Qgv Qn8 Qa6 Qbf Qa0 Qap QiZ Qbc Ql6 Qgs Qnv QdM Qlw QiG Qm4 QuW Qej Qec QaH Qw4 QoT QyD Qdj QO0 QKT Quy QdI QcN Qoe Qac QR4 QRt QSd QvH QSe Qys QLq.
Import Parameters.
Import Qgf QeT Qsp QPj QgP QRX QxG Qfi QSI QsT QSf Qa5.
Import alignment.
Import Qas QTf QaI QlP Qfi QJn QTb QgD QaA Qbb QQc QIX QKe QkV QTq QTi QTc QsT QSV QyE QB7 Qkk QHQ Qjx QVG QVH QCJ QTE QV2 QcN QeT QWm QWb Qcp QoX QDq QfB QW9 QV3 QW0 QfL Qb2 Ql2 QabT QRZ Qaq QfK QXI Qabe Qabf QpK QeP Qbj QUT QB1 Qabh QZe Qbz.
Lemma Yqr {F}(s:state 64 F)hp stop r:
w2n hp<=w2n stop ->YaP s hp r ->YaP s stop r.
Proof.
intros H((Base&W&S&Min&Ak&An&Ao&End&Rest) &Link).
exact(conj(conj Base(conj W(conj S(conj Min(conj Ak(conj An(conj Ao(conj(N.le_trans _ _ _ End H)Rest))))))))Link).
Qed.
End QjI.

Module QZL.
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
Import Qow QAN Qrq QtT Qaa QI3 QI9 QQj Qby QwF Qy9 QbI Qjp Qaj Qau.
Import SourceSemantics Parameters.
Import QaEr Qt1 QJJ Qqv QCk QNs QNJ Qtm QQv QaEu QaO QaEv Qc6 Qgj Qve QaMo Qa7 Qbi QaMl Qva QaMs QiW QaMm QaMt QaN2 QzR QaI QjI Qad Qcp Qas Qae.
Definition Yd7E {F}(s:state 64 F)tab:=exists hp r,Yo s hp/\w2n hp<=w2n Yz/\Yx r=tab/\Ybe s hp r.
Lemma Yd7F {F}(s t:state 64 F)field holder tab key addr r:
mapped s ->YDA s field holder tab key ->Yd7E s tab ->w2n Yz<=w2n addr ->
evaluate(Yh guestFn_htab_set,s)=(r,t) ->Yaf r ->memory t addr=memory s addr.
Proof.
intros M Fields(hp&row&Ptr&Limit& <- &Row)High Run Flow.
destruct(YcNe s t r(proj1 M)Run Flow)as(rv& ->).
unfold YDA in Fields;destruct(YTW field)as[[g off]name];destruct Fields as(_&_&_&T&K&V).
exact(YK2 s t hp row key(n2w 1)rv Row Ptr Limit M T K V Run addr High).
Qed.
Definition Yd7G {F}(en:state 64 F)addr:=
forall site s xs b ls rt,reached YaI en site s ->YN site(strlit "htab_set")xs ->
QJ.entry_call s(strlit "htab_set")xs b ls rt ->
forall field h tab key,YDA(set_locals ls(dec_clock s))field h tab key ->
(YcPO(set_locals ls(dec_clock s))tab \/Yd7E(set_locals ls(dec_clock s))tab) \/YeW b(set_locals ls(dec_clock s))addr.
Theorem Yd7H input ctxt s0 k en addr initial:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start YaI en ->scratchStart<=w2n addr ->Ygb en addr ->Yd7G en addr ->
YcOV en addr initial.
Proof.
intros D start Root Floor Order Htab.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YR guestAst _ s0 D)]).
assert(Base:base_addr start=n2w sourceBase)by exact(Yae _ _ _ D).
refine(YcOz input ctxt s0 k en addr initial D Root Floor _ _).
- intros site xs Here u b ls rt r t Visit Prior Enter E Flow.
assert(Cu:code u=Yi)by(rewrite(Yll _ _ _ _ Visit),(Yll _ _ _ _ Root);exact(proj1 M)).
destruct(YcNa en u site xs(YP _ _(proj1 M)_ _ Root)Visit Here)as(field& ->).
destruct(Yz6 u field b ls rt Cu Enter)as(-> &h&tab&key&Fields&_).
destruct(Htab _ _ _ _ _ _ Visit Here Enter field h tab key Fields)as[Layout|Writes].
+assert(Mu:mapped(set_locals ls(dec_clock u)))by(split;[exact Cu|change(memaddrs u=ordinaryDomain);rewrite(YbD _ _ _ _ Visit),(YbD _ _ _ _ Root);exact(proj2 M)]).
destruct Layout as[Fresh|Linked];unfold Ymt in*;[rewrite(YcPP _ t field h tab key addr r Mu Fields Fresh Floor E Flow)|rewrite(Yd7F _ t field h tab key addr r Mu Fields Linked Floor E Flow)];exact Prior.
+unfold Ymt in*;rewrite(YgR _(set_locals ls(dec_clock u))addr Cu Writes(_,_) (reached_root _ _) (Qbu.checked_callee _ _ _ _ _ _ Cu Enter)r t E);exact Prior.
- intros site xs Here u b ls rt r t Visit Prior Enter E Flow.
pose proof(Yn _ _ _ _ _ _ Root Visit)as All;assert(Lane:=YcOw start u site xs _ ls rt M Base All Here Enter).
destruct(Order _ _ Visit(YbqK _ _ _ Here(or_intror eq_refl)))as[(lo&hi&_&Sp&Bound)(hp&fp&sp&Ptr&Ordered)].
assert(Arenas:YcOJ(set_locals ls(dec_clock u))addr).
{ destruct(proj2 Ptr)as(_&S);change(FLOOKUP(globals u)(strlit "scratch_ptr")=Some(ValWord sp))in S.
rewrite S in Sp;injection Sp as<-;exists hp,fp,sp;exact(conj Ptr(conj Ordered(proj2 Bound))). }
assert(Fields:YcOI(set_locals ls(dec_clock u))).
{ split;[|exact Lane];intros i e st val In Seen Read.
assert(Cs:code u=Yi)by exact(YP _ _(proj1 M)_ _ All).
pose proof Enter as(vs&Args&Look&Tick);pose proof(Yai _ _ _ _ _ _ _ _ _ Cs decoder_code Look)as Eq;subst b.
exact(YcOT start u st site xs _ ls rt i e val(proj1 M)
(YZg input ctxt s0 k D)All Here Enter Seen Read). }
unfold Ymt in*;rewrite(YcOL start u t site xs b ls rt r addr M Base All Here Enter Floor Arenas Fields E Flow);exact Prior.
Qed.
End QZL.

Module Qabi.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QdU QaD QT QN QU Qak Qdt Qap Qac QaZ Qaw QfG QgM QaP.
Open Scope N_scope.
Local Opaque Yi evaluate.
Import Qoe Qeg QY QaG QcK.
Import asm.
Import QPF Qt6 QaK QjK QP3 Qhm Qej Qbf QRI QHD QQ QbW Qa4 Qat QaE QfU QsB QJ QQB QaAs Qad QaH Qn8 QxG QaAt Qec QaAu Qae QaAx QaAy Qjc QaAz QkV QaB0 QaAr QaB1 QaB2 QgP QaB3 QPj Qa30 QaAm QaJO QaJP.






Lemma Yd7I {F} (s u t:state 64 F)tab current r:
code s=Yi ->Ya s(strlit "t")tab ->Yan s tab 24 current ->
YbXL s tab current ->Yao YMS s=true ->
evaluate(truncate_body,dec_clock s)=(None,u) ->evaluate(YSx,s)=(r,t) ->r<>Some TimeOut ->
Ya u(strlit "t")tab/\Yan u tab 24(current-n2w 1)%w.
Proof.
intros Code T Count Layout On Body Loop Good.
destruct(YaXy s u t r Code On Body Loop Good)as(args&ls&sh&entry&fin&_&Fr&_&Delete&Out&Arg).
pose proof(f_equal(@memory 64 F)Fr:memory entry=memory s)as Mem.
pose proof(f_equal(@memaddrs 64 F)Fr:memaddrs entry=memaddrs s)as Dom.
assert(CodeE:code entry=Yi)by(rewrite(f_equal(@code 64 F)Fr:code entry=code s);exact Code).
assert(CountE:Yan entry tab 24 current)by(unfold Yan,Yj;rewrite Dom,Mem;exact Count).
pose proof(YbXN entry fin tab current CodeE(Arg tab T)CountE(YbXM s entry _ _ Mem Dom Layout)Delete)as New.
split;[unfold Ya;rewrite(proj1(YaXx(dec_clock s)u Code Body));exact T|].
unfold Yan,Yj;rewrite(f_equal(@memory 64 F)Out:memory u=memory fin),(f_equal(@memaddrs 64 F)Out:memaddrs u=memaddrs fin);exact New.
Qed.
End Qabi.

Module Qabj.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QdU QaD QT QN QU Qak Qdt Qap Qac QaZ Qaw QfG QgM QaP.
Open Scope N_scope.
Local Opaque Yi evaluate.
Import Qoe Qeg QY QaG QcK.
Import asm.
Import QPF Qt6 QaK QjK QP3 Qhm Qej Qbf QRI QHD QQ QbW Qa4 Qat QaE QfU QsB QJ QQB QaAs Qad QaH Qn8 QxG QaAt Qec QaAu Qae QaAx QaAy Qjc QaAz QkV QaB0 QaAr QaB1 QaB2 QaB3 QaAm QaJO QaJP Qabi Qa2z Qcp QoX Qfi QaI Qas Qjx QaJr Qbz Qdj Qa5 QJn QPj QgP Qa30.
Lemma Yd7J {F}(s:state 64 F)hp r:Ybe s hp r ->
Yan s(Yx r)24(Yaa(memory s)(Yx r)24).
Proof.
intros(_&_&_&_&_&_&_&_&pos&next&live&slots&Layout&_).
destruct Layout as(_&_&_&_&_&_&_&_&_& (D&Cell) &_);unfold Yaa,Yj in*;rewrite Cell;exact(conj D Cell).
Qed.
Lemma Yd7K {F}(s:state 64 F)hp r current:
Ybe s hp r ->Yj s(Yx r)24=Word current ->0<w2n current ->
YbXL s(Yx r)current/\YaaE s(Yx r)(Yau r).
Proof.
intros(_&_&_&_&_&_&_&_&pos&next&live&slots&Layout&_&_&_&_&_&Shape)Cell Positive.
destruct Layout as(_&_&_&_&_&Len&_&_&Ns& (_&Count) &_);rewrite Cell in Count;injection Count as Eq;subst pos.
destruct Shape as[(Zero&_)|(Pos&root&tag&Index&_)].
{ rewrite Zero in Positive;change(0<0)in Positive;lia. }
split;[exact(YbXP _ _ _ _ _ _ _ _ _ _ Positive Index)|].
destruct Index as(_&_&_&_&_&_&Root& (Tree&Top&_) &_).
do 2 eexists;exists live,tag;split;[intros off w[E|[E|E]];injection E as -> ->;first[exact Len|exact Ns|exact Root]|auto].
Qed.
Theorem Yd7L {F}(start finish:state 64 F)hp row saved n price r k:
YaP start hp row ->Yaa8 start(Yx row)saved n ->Yau row+32<dimword 64 ->
YaZy(YNw(n2w 1)(Yau row*8))(Yau row)=Some price ->
evaluate(YSx,start)=(r,finish) ->r<>Some TimeOut ->source_work YI YSx start=Some k ->
k<=7+(7+(27+price))*n.
Proof.
intros Live Header Fit Calc Run Good Work;set(tab:=Yx row)in*.
pose proof Header as(M0&T0&N0&_).
eapply(Ynt YI YMS truncate_body
(fun s j=>truncate_reached start s/\ evaluate(YSx,s)=(r,finish) /\ Yaa8 s tab saved j) (27+price));
[|exact(conj(truncate_first start) (conj Run Header))|exact Run|exact Good|exact Work].
intros s j v res u(Reach&Loop&Mapped&T&N&D&current&Cell& ->)Guard NZ Clock Body Ok.
pose proof(Yaa5 _ _ _ _ _ T N D Cell Guard NZ)as Above.
destruct(Yd64 start s hp row saved M0 T0 N0 Live Reach)as(_&_&_&Ready&Shape).
destruct(Yd7K s hp row current Ready Cell ltac:(lia))as(Layout&Ordered).
split;[intros h W;exact(YaaF(dec_clock s)tab(Yau row)price Mapped T Fit Ordered Calc res u h Body Ok W)|].
destruct res as[res|];[destruct res;try lia;exfalso;eapply Yaa6;exact Body|].
assert(On:Yao YMS s=true).
{ unfold Yao;rewrite Guard;cbn[ValWord];destruct(bool_decide(v=n2w 0))eqn:Z;[apply bool_decide_spec in Z;contradiction|].
destruct(clock s=?0)eqn:C;[apply N.eqb_eq in C;lia|reflexivity]. }
destruct(Yd7I s u finish tab current r(proj1 Mapped)T(conj D Cell)Layout On Body Loop Good)as(Tu&Du&New).
set(next:=(current-n2w 1)%w)in*.
assert(Rank:w2n next+1=w2n current)by(unfold next;rewrite word_sub_w2n by(apply WORD_LS;change(1<=w2n current);lia);change(w2n current-1+1=w2n current);lia).
destruct(YaXx(dec_clock s)u(proj1 Mapped)Body)as(Loc&_).
exists(w2n next-w2n saved);split;[lia|split;[eapply truncate_next;eassumption|]].
split.
{ change(evaluate(While YMS truncate_body,s)=(r,finish))in Loop;rewrite evaluate_eqn in Loop;cbn[evaluate_body]in Loop;rewrite Guard in Loop;cbn[ValWord]in Loop.
destruct(bool_decide(v=n2w 0))eqn:Z;[apply bool_decide_spec in Z;contradiction|];destruct(clock s=?0)eqn:X;[apply N.eqb_eq in X;lia|].
cbn[negb]in Loop;rewrite fix_clock_evaluate,Body in Loop;exact Loop. }
split;[exact(YQ truncate_body(dec_clock s)u None Body Mapped)|split;[unfold Ya;rewrite Loc;exact T|split;[unfold Ya;rewrite Loc;exact N|]]].
split;[rewrite(proj1(evaluate_invariants _ _ _ _ Body));exact D|exists next;split;[exact New|reflexivity]].
Qed.
Theorem Yd7M {F}(s:state 64 F)hp row saved price:
mapped s ->Ya s(strlit "t")(Yx row) ->Ya s(strlit "n")saved ->YaP s hp row ->
Yau row+32<dimword 64 ->YaZy(YNw(n2w 1)(Yau row*8))(Yau row)=Some price ->
Qc9.YbL s(Yh guestFn_htab_truncate)
(15+(7+(27+price))*(w2n(Yaa(memory s)(Yx row)24)-w2n saved)).
Proof.
intros M T N Live Fit Calc.
set(excess:=w2n(Yaa(memory s)(Yx row)24)-w2n saved).
replace(15+(7+(27+price))*excess)with(5+(1+((7+(7+(27+price))*excess)+2)))by lia.
apply Yaa9;intros v Read t u k Run Good Work.
set(en:=set_var(strlit "stride")v s)in*.
apply(Yd7L en u hp row saved excess price t k);try assumption.
- apply(Yh3 s en hp row);[unfold en,Yl,set_var;destruct s;reflexivity|exact Live].
- destruct(Yd7J s hp row(proj1 Live))as(D&Cell).
split;[exact M|split;[apply Yat;[discriminate|exact T]|split;[apply Yat;[discriminate|exact N]|split;[exact D|eexists;split;[exact Cell|reflexivity]]]]].
Qed.
Definition Yd7N size excess:=
option_map(fun price=>15+(7+(27+price))*excess)(YaZy(YNw(n2w 1)(size*8))size).
Theorem Yd7O {F}(s:state 64 F)hp row saved bound:
mapped s ->Ya s(strlit "t")(Yx row) ->Ya s(strlit "n")saved ->YaP s hp row ->
Yau row+32<dimword 64 ->
Yd7N(Yau row)(w2n(Yaa(memory s)(Yx row)24)-w2n saved)=Some bound ->
Qc9.YbL s(Yh guestFn_htab_truncate)bound.
Proof.
intros M T N Live Fit Quote;unfold Yd7N in Quote;destruct(YaZy _ _)as[price|]eqn:Q;[injection Quote as<-|discriminate].
exact(Yd7M s hp row saved price M T N Live Fit Q).
Qed.
End Qabj.

Module Qabk.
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
Import QU QQ QgM QbW QaaM QaJq QaaN Qoe Qbz Qak Qjc QaJl QaO QWa QaaO QaZU QX4 QaZT QaJp QaJo Qjx QaZb QaZ QaK Qaw QT QN QsB Qa4 Qay Qbf QaMu QpO QY.
Open Scope N_scope.
Local Opaque evaluate.

Import Qac Qcp Qkk QaI Qas QoX QlP QaO Qabj.
Lemma Yd7P {F}(s t:state 64 F)hp row:
mapped s ->Ya s(strlit "t")(Yx row) ->YaP s hp row ->evaluate(truncate_body,s)=(None,t) ->
YvJ(YDH row)(memory s)(memory t).
Proof.
intros M T Row Run;destruct(YaXx s t(proj1 M)Run)as(_&ret& (args&ls&sh&en&last&Lookup&At&Vars&Del&End&Tab) &_).
destruct(Yh3 s en hp row At Row)as(Ready&_).
assert(Code:code en=Yi)by(rewrite(f_equal(@code 64 F)At:code en=code s);exact(proj1 M)).
intros addr Out;rewrite(f_equal(@memory 64 F)End:memory t=memory last),(YvG en last row hp ret Ready Code(Tab _ T)Del addr Out),(f_equal(@memory 64 F)At:memory en=memory s);reflexivity.
Qed.
Theorem Yd7Q {F}(s t:state 64 F)hp row:
mapped s ->Ya s(strlit "t")(Yx row) ->YaP s hp row ->evaluate(YSx,s)=(None,t) ->
YaP t hp row/\YvJ(YDH row)(memory s)(memory t).
Proof.
remember(clock s)as fuel;revert s Heqfuel;induction fuel as[fuel IH]using(well_founded_induction N.lt_wf_0).
intros s ->Map T Row Run.
change(evaluate(While YMS truncate_body,s)=(None,t))in Run;rewrite evaluate_eqn in Run;cbn[evaluate_body]in Run.
destruct(eval s YMS)as[[[v]| | ]|]eqn:G;try discriminate Run.
destruct(negb(bool_decide(v=n2w 0)))eqn:Take in Run;[|injection Run as<-;split;[exact Row|intros a _;reflexivity]].
destruct(clock s=?0)eqn:C in Run;[discriminate Run|];rewrite fix_clock_evaluate in Run.
destruct(evaluate(truncate_body,dec_clock s))as[[exit|]u]eqn:Body in Run.
{ destruct exit;try discriminate Run;exfalso;first[exact(Yd2w _ _ Body)|exact(Yaa6 _ _ Body)]. }
assert(Dec:YaP(dec_clock s)hp row)by(apply(Yh3 s _ hp row);[unfold Yl,dec_clock;destruct s;reflexivity|exact Row]).
destruct(Yd63(dec_clock s)u hp row Map T Dec Body)as(Loc&Next).
pose proof(Yd7P(dec_clock s)u hp row Map T Dec Body)as First.
pose proof(evaluate_clock _ _ _ _ Body)as Clock;change(clock u<=clock s-1)in Clock;apply N.eqb_neq in C.
destruct(IH(clock u)ltac:(lia)u eq_refl(YQ _ _ _ _ Body Map)ltac:(unfold Ya;rewrite Loc;exact T)Next Run)as(Final&More).
split;[exact Final|intros addr Out;rewrite(More addr Out);exact(First addr Out)].
Qed.
Theorem Yd7R {F}(s t:state 64 F)hp row ret:
mapped s ->Ya s(strlit "t")(Yx row) ->YaP s hp row ->
evaluate(Yh guestFn_htab_truncate,s)=(Some(panSem.Return ret),t) ->
YaP t hp row/\YvJ(YDH row)(memory s)(memory t).
Proof.
intros M T Row Run.
destruct(returned_decl _ _ _ _ _ _ _ Run)as(v&fin&_&Tail& ->).
set(entry:=set_var(strlit "stride")v s)in*.
destruct(Ydq YSx(panLang.Return(panLang.Const(n2w 0)))entry fin ret
(fun a b w=>Yd31 YMS truncate_body a b w eq_refl)Tail)as(u&Loop&End).
rewrite evaluate_eqn in End;cbn[evaluate_body eval]in End;destruct(_<=?_)in End;[injection End as _<-|discriminate End].
assert(RowEn:YaP entry hp row)by(apply(Yh3 s entry hp row);[unfold entry,Yl,set_var;destruct s;reflexivity|exact Row]).
destruct(Yd7Q entry u hp row M(Yat s(strlit "stride")v(strlit "t")_ ltac:(discriminate)T)RowEn Loop)as(L&W).
split;[apply(Yh3 u _ hp row);[unfold Yl,empty_locals;destruct u;reflexivity|exact L]|exact W].
Qed.
End Qabk.

Module Qabl.
Import Base Classical.
Import words.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import Ast.
Import QG QN QT QU QQ QJ Qab QaMu Qa1 QgM Q5c QaaP QaaQ QaaR QX4 Qbz QaO.
Open Scope N_scope.
Local Opaque evaluate Yi.

Import QY Qad Qak Qc7 QpO QCq QmG QeX QcK Qap Qat QaE Qa0 QaJt QaJr QsB QaAm QQB Qaaz Qcp QeP Qabk Qabj Qkk Qas Qbj Qfi Qa2z Qn8 Qac.
Theorem Yd7S {F}(s t:state 64 F)child ti ni hp row price k:
mapped s ->Ya s(strlit "child")child ->Yx row=Yaa(memory s)child ti ->
YaP s hp row ->Yau row+32<dimword 64 ->
YaZy(YNw(n2w 1)(Yau row*8))(Yau row)=Some price ->
evaluate(YVo ti ni,s)=(None,t) ->source_work YI(YVo ti ni)s=Some k ->
locals t=locals s/\YaP t hp row/\YvJ(YDH row)(memory s)(memory t) /\
k<=24+(7+(27+price))*Yd60(memory s)child ti ni.
Proof.
intros Map Child Addr Live Fit Calc Run Work.
set(tab:=Yaa(memory s)child ti)in*;set(saved:=Yaa(memory s)child ni).
destruct(YCu _ _ _ _ _ Run Work)as(vs&b&ls&sh&rv&z&j&Args&L&Call&J& -> & ->).
change(extra.OPT_MMAP(eval s)[YkV ti;YkV ni]=Some vs)in Args;cbn[extra.OPT_MMAP]in Args.
destruct(eval s(YkV ti))as[x|]eqn:A;try discriminate Args.
destruct(eval s(YkV ni))as[y|]eqn:B;try discriminate Args;injection Args as<-.
destruct(YcP9 s child ti x Child A)as(_& ->);destruct(YcP9 s child ni y Child B)as(_& ->).
unfold lookup_code in L;rewrite(proj1 Map),truncate_decl in L;destruct(_&&_)%bool in L;[injection L as<- <- <-|discriminate L].
lazymatch type of Call with evaluate(_,?st)=_=>set(en:=st)in*end.

assert(Row:YaP en hp row)by(apply(YhG s en hp row);[reflexivity|reflexivity|reflexivity|exact Live]).
assert(Tab:Ya en(strlit "t")(Yx row))by(rewrite Addr;reflexivity).
pose proof(Yd7M en hp row saved price Map Tab eq_refl Row Fit Calc(Some(panSem.Return rv))z j Call ltac:(discriminate)J)as Bound.
destruct(Yd7R en z hp row rv Map Tab Row Call)as(Kept&Frame).
split;[reflexivity|split;[apply(YhG z _ hp row);[reflexivity|reflexivity|reflexivity|exact Kept]|split;[exact Frame|]]].
unfold Yd60;fold tab saved;change(9+j<=24+(7+(27+price))*(w2n(Yaa(memory s)tab 24)-w2n saved)).
change(j<=15+(7+(27+price))*(w2n(Yaa(memory s)(Yx row)24)-w2n saved))in Bound;rewrite Addr in Bound;lia.
Qed.
End Qabl.

Module QAR.
Import Base Classical.
Import words.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QG QN QT QU QQ QJ Qab QaMu Qa1 QgM Q5c QaaP QaaQ QaaR QX4 Qbz QaO.
Open Scope N_scope.
Local Opaque evaluate Yi.

Import QY Qad Qak Qc7 QpO QmG QeX QcK Qap Qat QaE Qa0 QaJt QaJr QsB QaAm QQB Qaaz Qcp QeP Qabk Qabj Qkk Qas Qbj Qfi Qa2z Qn8 Qac Qabl QB1 QaI Qaq Qa5 QZ Qdj Qdc QCq Qab0 QaMv QaJY.
Definition Yd7T {F}(start:state 64 F):=forall s child,
reached QG.entry_call start(Yh guestFn_rollback_child_access)s ->
Ya s(strlit "child")child ->
exists hp account storage,~YDH account(child+n2w 176)%w/\
Yx account=Yaa(memory s)child 168/\Yx storage=Yaa(memory s)child 176/\
Yau account=20/\Yau storage=52/\YaP s hp account/\YaP s hp storage/\
Yav(YZ storage)account.
Theorem Yd7U {F}(start:state 64 F):
mapped start ->Yd7T start ->YcPB start.
Proof.
intros Map Rows caller child ti ni entry Prefix Ch Reach Mem m tab saved T N Paid Live.
assert(J:exists bytes,@Yd36 F tab bytes m).
{ unfold tab,m;destruct Prefix as[(-> & -> &Here)|(-> & -> &s&Here&A)].
- destruct(Rows caller child Here Ch)as(hp&account&storage&Outside&Ac&St&A20&S52&AR&SR&Away).
rewrite<-Ac;eexists;apply Yd62;exact(proj2 AR).
- assert(C:Ya s(strlit "child")child)by(unfold Ya in*;rewrite(YhE _ _ _ _ A)in Ch;exact Ch).
destruct(Rows s child Here C)as(hp&account&storage&Outside&Ac&St&A20&S52&AR&SR&Away).
pose proof(path_mapped _ _ _ _ Map Here)as M.
destruct(YaN YI(YVo 168 264)s)as(j&J).
destruct(Yd7S s caller child 168 264 hp account 8234 j M C Ac AR ltac:(rewrite A20;reflexivity)ltac:(rewrite A20;vm_compute;reflexivity)A J)as(Loc&AM&Write&AC).
pose proof(Yd79 s caller hp account storage SR Away(proj1(evaluate_invariants _ _ _ _ A))(proj1(proj2(proj2(evaluate_invariants _ _ _ _ A))))Write)as SM.
assert(Slot:Yaa(memory caller)child 176=Yaa(memory s)child 176).
{ unfold Yaa;f_equal;exact(Write _ Outside). }
rewrite Slot,<-St;eexists;apply Yd62;exact(proj2 SM). }
destruct J as(bytes&Journal).
destruct(Yd61 tab bytes saved m Journal)as(fuel&n&Calc&Cap&Delta).
left;eexists _,_,n;split;[exact Calc|rewrite reflected_heap_node_limit in Cap;change(N.of_nat n<=18446744073709551616);lia].
Qed.
End QAR.

Module QdB.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QT QN QU QbU Qa3 Qbu Qbm QdQ Qi3 QaO Qap QZ QY QaF Qjq Qep QaL QaJ QaX QJ Qac.
Open Scope N_scope.
Import Parameters.
Import QkF QaA QcW Qbp QQ Qah ProtectedGlobal QbX Qad Qae Qaa.
Definition YlS:=List.map strlit["heap_ptr";"bs";"ts"].


Example table_helper_keys:forallb(fun k=>forallb(entry_ok k(Ydr Y7C))(functions guestAst))YlS=true.
Proof. vm_compute;reflexivity. Qed.


Local Opaque dispatcher evaluate Yi.
End QdB.

Module QLA.
Import Qar QaV Qgo Qai QfD QZ Qg5 QgX.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ Qaf QaN Qeq Qah QcG Qe0 Qfh QcU Qdu QbO Qbv QdN QU QaS Qdx QcY ProtectedGlobal Qby Qco Qax.
Open Scope N_scope.

Import Parameters.
Import Qa9 Qbk Qf2 QbE QbH QfC Qay Qam Qa1 Qag Qak QQ Qaa QbC QaT Qdb Qfs Qf1 Qdi QeB Qbx QaY QG Qa7 Qad Qae Qao QbN.
Import SourceSemantics.
Import Qab Qaj QcT Qey Qbd QbQ Qd2 QaQ QaH Qdp QZ Qbl QG Qc6 QdS QeK QcC.
Local Opaque guestAst Yi.
Import Qek.
Import lemmas.
Import Qau QY QU Qaw Qak QZ Qdm Qc8 QcE Qfz QaT Qbk QeL QbE Qfq Qf6 QdR Qf9 Qbl Qab Qam QcS Qag Qg8 Qgi Qg2 Qgc Qhe QfX Qhg QgW Qhi Qhb QgY Qhj Qha Qgz QgJ QeU QfS QgQ Qan Qhp Qhr QaM Qhf Qhn Qcq QhC Qhx Qhy Qge QaB QhD Qht QcQ Qg4 QdJ Qay QhG Qho Qg3 QgR QgU Qbr Qch Qea QbC Qfg Qav Qah QhJ Qb0 QeD Qhk Qgt QbV QhW Qb5 QhO Qd6 Qhc QhS Qg9 QhU QhX QhM QeQ Qfr Qcr QhK Qdw Qdq Qev Qac Qaz Qfx Qfe Qbb Qas Qca QeR Qes Qf3 QaC QbA QaW Qdc Qdz Qa5 QfL QhZ Qb2 Qaq.
Import alignment.
Import Qcl Qbs QfZ Qeb Qbt Qb1 Qgm QcF QiM.
Lemma Yd7V {F}(s t:state 64 F)bs pl rows n bo arr tx log builder addr:
mapped s ->YaZ s bs pl rows n bo arr tx log builder ->
96<=w2n addr ->w2n addr+20<=w2n bs ->Ya s(strlit "addr")addr ->evaluate(YdX 8 "addr",s)=(None,t) ->
YaZ t bs pl rows n bo arr tx log builder/\
forall b len a,Ydi(Ybq bs pl rows n log bo arr builder tx)tx b len ->YB b len a ->memory t a=memory s a.
Proof.
intros M G Low High Addr Run;pose proof G as(hp&old&fresh&H&Al&End&BsFit&TxFit&Bs&Ts&Block&Tx&Unique&Gr&Bounds).
set(row:=Build_record_table 8 20 24 32).
assert(Member:List.In row tx_rows)by(left;reflexivity).
destruct(Ybl s tx tx_rows fresh row Tx Member)as(pre&item&post&_& (Slot&_)).
destruct(Yk9 s t 8 "addr" tx(Yx item)addr(proj1 M)Ts Slot Addr Run)
as(en&fin&rv&T&K&V&Entry&Body&Exit).
assert(Ge:YaZ en bs pl rows n bo arr tx log builder)
by(change(YaZ(Yl en)bs pl rows n bo arr tx log builder);rewrite Entry;exact G).
assert(Se:Yj en tx(record_offset row)=Word(Yx item))
by(change(Yj(Yl en)tx(record_offset row)=Word(Yx item));rewrite Entry;exact(proj2 Slot)).
assert(Me:mapped en)by(change(mapped(Yl en));rewrite Entry;exact M).
assert(Fit:w2n bs+80<=dimword 64)by(pose proof(w2n_lt tx);lia).
destruct(Yd0N en fin bs pl rows n bo arr tx log builder row(Yx item)addr(n2w 1)rv Ge Member Se Me T K V
ltac:(change(w2n addr+20<=dimword 64);lia) (Yxr bs pl rows n log bo arr builder tx addr 20 Low High Fit)Body)as(Done&Words).
split;[change(YaZ(Yl t)bs pl rows n bo arr tx log builder);rewrite Exit;exact Done|].
intros b len a O C;change(memory(Yl t)a=memory(Yl s)a);rewrite Exit,<-Entry;exact(Words b len a O C).
Qed.
End QLA.

Module Qv2.
Import Qar QjY Qcl Qaz QaV Qgo Qai QfD QZ Qg5 QgX.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ Qaf QaN Qeq Qah QcG Qe0 Qfh QcU Qdu QbO Qbv QdN QU QaS Qdx QcY ProtectedGlobal Qby Qco Qax.
Open Scope N_scope.

Import Parameters.
Import Qa9 Qbk Qf2 QbE QbH QfC Qay Qam Qa1 Qag Qak QQ Qaa QbC QaT Qdb Qfs Qf1 Qdi QeB Qbx QaY QG Qa7 Qad Qae Qao QbN.
Import SourceSemantics.
Import Qab Qaj QcT Qey Qbd QbQ Qd2 QaQ QaH Qdp QZ Qbl QG Qc6 QdS QeK QcC.
Local Opaque guestAst Yi.
Import Qek.
Import lemmas.
Import Qau QY QU Qaw Qak QZ Qdm Qc8 QcE Qfz QaT Qbk QeL QbE Qfq Qf6 QdR Qf9 Qbl Qab Qam QcS Qag Qg8 Qgi Qg2 Qgc Qhe QfX Qhg QgW Qhi Qhb QgY Qhj Qha Qgz QgJ QeU QfS QgQ Qan Qhp Qhr QaM Qhf Qhn Qcq QhC Qhx Qhy Qge QaB QhD Qht QcQ Qg4 QdJ Qay QhG Qho Qg3 QgR QgU Qbr Qch Qea QbC Qfg Qav Qah QhJ Qb0 QeD Qhk Qgt QbV QhW Qb5 QhO Qd6 Qhc QhS Qg9 QhU QhX QhM QeQ Qfr Qcr QhK Qdw Qdq Qev Qac Qaz Qfx Qfe Qbb Qas Qca QeR Qes Qf3 QaC QbA QaW Qdc Qdz Qa5 QfL QhZ Qb2 Qaq.
Import alignment.
Import Qcl Qbs QfZ Qeb Qbt Qb1 Qgm QcF QiM QgB QbD QLA Qn4 QiB QpH QpM QF0 Qbo.
Lemma returning_ext_target {F}(s t:state 64 F)ret:
code s=Yi ->evaluate(Y4d,s)=(Some(panSem.Return ret),t) ->
exists target,Ya s(strlit "target")target.
Proof.
intros C Run;change(evaluate(DecCall(strlit "code")(Comb[One;One])(strlit "ext_code_of")[Var Local(strlit "target")](local_tail Y4d),s)=(Some(panSem.Return ret),t))in Run.
destruct(Ya8 _ _ _ _ _ _ _ _ Run)as(vs&pc&ls&rt&v&z&u&Args&Look&_).
cbn[extra.OPT_MMAP eval]in Args;destruct(FLOOKUP(locals s)(strlit "target"))as[arg|]eqn:Arg;[injection Args as<-|discriminate Args].
assert(Fn:FLOOKUP Yi(strlit "ext_code_of")=Some([(strlit "addr",One)],(Yh guestFn_ext_code_of,Comb[One;One])))by(vm_compute;reflexivity).
unfold lookup_code in Look;rewrite C,Fn in Look;destruct(_&&_)%bool eqn:Check;[|discriminate Look].
apply andb_true_iff in Check as(_&Sh);apply bool_decide_spec in Sh;inversion Sh as[|a a' l l' Shape Nil];subst.
destruct(Ye9 arg(eq_sym Shape))as[target ->];exists target;exact Arg.
Qed.
Import QBs.
Definition Yd7W {F}(sys codefin fin:state 64 F)(ret:v 64):Prop:=
exists ready last,reached(Yh guestFn_process_unchecked_system_transaction)sys Yla ready/\Yl ready=Yl codefin/\evaluate(Yla,ready)=(Some(panSem.Return ret),last) /\Yl fin=Yl last/\clock fin=clock last.
Definition Yd7X {F}(sys result fin:state 64 F)(target:word 64)(ret:v 64):Prop:=
exists lookup codefin cv,reached(Yh guestFn_process_unchecked_system_transaction)sys(Yh guestFn_get_code)lookup/\
evaluate(Yh guestFn_get_code,lookup)=(Some(panSem.Return cv),codefin) /\Ya lookup(strlit "addr")target/\Yd7W sys codefin fin ret/\
forall hp,Yo result hp ->w2n hp<=w2n Yz ->exists next,Yo lookup next/\w2n hp<=w2n next<=w2n Yz/\FLOOKUP(globals lookup)(strlit "ts")=FLOOKUP(globals result)(strlit "ts") /\memaddrs lookup=memaddrs result/\be lookup=be result/\(forall a,w2n a+8<=w2n hp ->memory lookup a=memory result a).
Theorem Yd7Y input ctxt s0 k sys fin lower bs pl rows n bo arr ret:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start(Yh guestFn_process_unchecked_system_transaction)sys ->
YD QG.entry_call start lower ->YC QG.entry_call start lower ->lower<=clock sys ->
evaluate(Yh guestFn_process_unchecked_system_transaction,sys)=(Some(panSem.Return ret),fin) ->
sourceBase<=w2n bs ->FLOOKUP(globals sys)(strlit "bs")=Some(ValWord bs) ->YFt sys bs pl rows n bo arr ->
exists mid mark after target tx log builder,evaluate(Qc1.fresh_tx_call,sys)=(None,mid) /\
Ya sys(strlit "target")target/\Yl mark=Yl mid/\Ya mark(strlit "addr")target/\
evaluate(YdX 8 "addr",mark)=(None,after) /\YaZ after bs pl rows n bo arr tx log builder/\
(forall b len a,Ydi(Ybq bs pl rows n log bo arr builder tx)tx b len ->YB b len a ->memory after a=memory mid a) /\
w2n(YE bs)+64<=w2n tx/\96<=w2n target/\w2n target+24<=w2n bs/\reached(Yh guestFn_process_unchecked_system_transaction)sys(YmO(Yh guestFn_get_account_optional))after/\exists result value,evaluate(YmO(Yh guestFn_get_account_optional),after)=(Some(panSem.Return value),result) /\Yd7X sys result fin target ret.
Proof.
intros D start At U P Cut Run Base Bs Init;assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YR guestAst _ s0 D)]).
pose proof(path_mapped _ _ _ _ M At)as Ms;pose proof(Yae _ _ _ D)as Bs0.
change(evaluate(Seq Qc1.fresh_tx_call Y4d,sys)=(Some(panSem.Return ret),fin))in Run.
destruct(YaD Qc1.fresh_tx_call _ _ _ _ eq_refl Run)as(mid&Fresh&Tail).
assert(R:reached QG.entry_call start Qc1.fresh_tx_call sys)by(eapply reached_child;[exact At|apply seq_left_run]).
destruct(YczS start sys mid lower bs pl rows n bo arr M Bs0 R U P Cut Fresh Base Bs Init)as(tx&log&builder&Ready).
assert(EndKey:w2n(YE bs)+64<=w2n tx).
{ pose proof Init as(h&lo&b&buf&olds&Ptr&_&_&_&_&_&_&_&_&Bounds).
pose proof Ready as(stop&old&new&_&_&_&_&_&_&Ts&_).
destruct(YtI start sys mid lower M Bs0 R U P Cut Fresh)as(v&H&T&_).
unfold Yo in H;rewrite Ptr in H;injection H as<-;rewrite Ts in T;injection T as<-.
apply(proj2(proj2(Bounds(YE bs)64 ltac:(right;right;right;left;left;left;split;reflexivity)))).
}
pose proof(YQ _ _ _ _ Fresh Ms)as Mm.
destruct(returning_ext_target mid fin ret(proj1 Mm)Tail)as(target&Key).
assert(KeyS:Ya sys(strlit "target")target).
{ destruct(Yc1 sys mid None _ _ Fresh)as(sub&lk&rk&vk&fk&En&Body&Fr&Names).
unfold Ya in Key|-*;rewrite Names in Key;exact Key. }
destruct(YcRP start sys target(proj1 M)At KeyS)as(g&Member&Actual).
destruct(YcRS start sys g M Bs0 At Member)as(ptr&G&Lo&_);rewrite Actual in G;injection G as<-.
destruct(Y7h input ctxt s0 k sys target D At KeyS)as(owner&B&Hi);rewrite Bs in B;injection B as<-.
assert(Fn:FLOOKUP(code mid)(strlit "ext_code_of")=Some([(strlit "addr",One)],(Yh guestFn_ext_code_of,Comb[One;One])))by(rewrite(proj1 Mm);vm_compute;reflexivity).
change(evaluate(DecCall(strlit "code")(Comb[One;One])(strlit "ext_code_of")[Var Local(strlit "target")](local_tail Y4d),mid)=(Some(panSem.Return ret),fin))in Tail.
assert(Mid:reached(Yh guestFn_process_unchecked_system_transaction)sys Y4d mid)
by(eapply reached_child;[apply reached_root|exact(seq_right_run _ _ _ _ Fresh)]).
destruct(YJS _ _ _ _ _ _ _ _ _ _ Mid Tail)as(vs&pc&ls&rt&ev&ef&last&Args&Look&SiteEx&Call&Post&Running&Exit).
cbn[extra.OPT_MMAP eval]in Args;rewrite Key in Args;injection Args as<-.
unfold lookup_code in Look;rewrite Fn in Look;destruct(_&&_)%bool in Look;[injection Look as<- <- <-|discriminate Look].
destruct(YcvF _ _ _ _ target ev SiteEx(proj1 Mm)eq_refl Call)as(mark&after&result&value&lookup&codefin&cv&Addr&Frame&Mark&AfterAt&After&Site&Code&CodeKey&Ef&Credit&Slice&Memory&Carry).
assert(Done:Yd7W sys codefin fin ret).
{ lazymatch type of Running with evaluate(_,?ready)=_=>exists ready,last end;split;[exact Post|split;[exact Ef|split;[exact Running|split;[exact Exit|]]]].
destruct(Ya8 _ _ _ _ _ _ _ _ Tail)as(vs1&b1&ls1&rt1&val1&end1&last1&A1&L1&E1&T1&Close).
cbn[extra.OPT_MMAP eval]in A1;rewrite Key in A1;injection A1 as<-.
unfold lookup_code in L1;rewrite Fn in L1;destruct(_&&_)%bool in L1;[injection L1 as<- <- <-|discriminate L1].
rewrite Call in E1;injection E1 as<- <-;change(evaluate(Yla,set_var(strlit "code")ev(set_locals(locals mid)ef))=(Some(panSem.Return ret),last1))in T1;change(evaluate(Yla,set_var(strlit "code")ev(set_locals(locals mid)ef))=(Some(panSem.Return ret),last))in Running;rewrite Running in T1;injection T1 as<-;now rewrite Close.
}
assert(Cont:Yd7X sys result fin target ret)by(exists lookup,codefin,cv;split;[exact Site|split;[exact Code|split;[exact CodeKey|split;[exact Done|intros hp;exact(Memory hp Mm)]]]]).
assert(Gm:YaZ mark bs pl rows n bo arr tx log builder)by(change(YaZ(Yl mark)bs pl rows n bo arr tx log builder);rewrite Frame;exact Ready).
assert(Map:mapped mark)by(change(mapped(Yl mark));rewrite Frame;exact Mm).
destruct(Yd7V mark after bs pl rows n bo arr tx log builder target Map Gm ltac:(unfold sourceBase in Lo;lia)ltac:(lia)Addr Mark)as(Result&Kept).
exists mid,mark,after,target,tx,log,builder;split;[exact Fresh|split;[exact KeyS|split;[exact Frame|split;[exact Addr|split;[exact Mark|split;[exact Result|]]]]]].
split;[|split;[exact EndKey|split;[unfold sourceBase in Lo;lia|split;[exact Hi|split;[exact AfterAt|exists result,value;auto]]]]].
intros b len a O Cell;rewrite(Kept b len a O Cell);change(memory(Yl mark)a=memory mid a);rewrite Frame;reflexivity.
Qed.
End Qv2.

Module Q5V.
Import Qaz QaV Qgo Qai QfD QZ Qg5 QgX.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ Qaf QaN Qeq Qah QcG Qe0 Qfh QcU Qdu QbO Qbv QdN QU QaS Qdx QcY ProtectedGlobal Qby Qco Qax.
Open Scope N_scope.

Import Parameters.
Import Qa9 Qbk Qf2 QbE QbH QfC Qay Qam Qa1 Qag Qak QQ Qaa QbC QaT Qdb Qfs Qf1 Qdi QeB Qbx QaY QG Qa7 Qad Qae Qao QbN.
Import SourceSemantics.
Import Qab Qaj QcT Qey Qbd QbQ Qd2 QaQ QaH Qdp QZ Qbl QG Qc6 QdS QeK QcC.
Local Opaque guestAst.
Local Transparent Yi.
Import Qek.
Import lemmas.
Import Qau QY QU Qaw Qak QZ Qdm Qc8 QcE Qfz QaT Qbk QeL QbE Qfq Qf6 QdR Qf9 Qbl Qab Qam QcS Qag Qg8 Qgi Qg2 Qgc Qhe QfX Qhg QgW Qhi Qhb QgY Qhj Qha Qgz QgJ QeU QfS QgQ Qan Qhp Qhr QaM Qhf Qhn Qcq QhC Qhx Qhy Qge QaB QhD Qht QcQ Qg4 QdJ Qay QhG Qho Qg3 QgR QgU Qbr Qch Qea QbC Qfg Qav Qah QhJ Qb0 QeD Qhk Qgt QbV QhW Qb5 QhO Qd6 Qhc QhS Qg9 QhU QhX QhM QeQ Qfr Qcr QhK Qdw Qdq Qev Qac Qaz Qfx Qfe Qbb Qas Qca QeR Qes Qf3 QaC QbA QaW Qdc Qdz Qa5 QfL QhZ Qb2 Qaq.
Import alignment.
Import Qcl Qbs QfZ Qeb Qbt Qb1 Qgm QcF QiM QgB QbD QLA Qn4 QiB QpH QpM QF0 Qbo Qv2 Qu0 Qxj Qcw QdS Q4U QjY.
Theorem Yd7Z input ctxt s0 k sys fin lower bs pl rows n bo arr ret:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start(Yh guestFn_process_unchecked_system_transaction)sys ->
YD QG.entry_call start lower ->YC QG.entry_call start lower ->lower<=clock fin ->
evaluate(Yh guestFn_process_unchecked_system_transaction,sys)=(Some(panSem.Return ret),fin) ->
sourceBase<=w2n bs ->FLOOKUP(globals sys)(strlit "bs")=Some(ValWord bs) ->YFt sys bs pl rows n bo arr ->
exists st last rv target tx log builder,reached(Yh guestFn_process_unchecked_system_transaction)sys block_lookup_tail st/\
evaluate(block_lookup_tail,st)=(Some(panSem.Return rv),last) /\lower<=clock last/\
Ya st(strlit "addr")target/\w2n(YE bs)+64<=w2n tx/\96<=w2n target/\w2n target+24<=w2n bs/\YaZ st bs pl rows n bo arr tx log builder/\
(exists owner,Yo sys owner/\ (112<=w2n owner ->block_prefix_frame sys st owner)) /\
exists result,Yl result=Yl last/\Yd7X sys result fin target ret.
Proof.
intros D start At U P Cut Run Base Bs Init;assert(M:mapped start).
{ split;[change(code s0=Yi);unfold Yi;exact(evaluate_decls_functions _ guestAst s0 D)|exact(YR guestAst _ s0 D)]. }
destruct(Yd7Y input ctxt s0 k sys fin lower bs pl rows n bo arr ret D At U P ltac:(pose proof(evaluate_clock _ _ _ _ Run);lia)Run Base Bs Init)
as(mid&mark&after&target&tx&log&builder&Fresh&Target&Frame&Addr&Mark&Group&_&KeyEnd&Low&High&AfterAt&result&value&Tail&Cont).
destruct(ProofBatch0049.Qu0.YcaM start sys mid mark after target M(Yae _ _ _ D)At Fresh Frame Addr Mark)
as(owner&hp&src&frontier&Ma&OwnerLo&Span&Span' &Hi&Ts&H&Src&Live&Later).
set(wr:=Build_record_table 16 20 24 32).
destruct(Later wr ltac:(unfold wr;cbn[tx_rows List.tl List.In];tauto)ltac:(reflexivity|| (vm_compute;discriminate)))
as(tab&stop& (Field&Fit&ks&ns&ord&half&Lay&Head&Empty&_) &_).
assert(AddrA:Ya after(strlit "addr")target).
{ destruct(Yc1 mark after None _ _ Mark)as(pc&l&sh&v&m&Ent&Ev&Eq&Names);unfold Ya;rewrite Names;exact Addr. }
destruct(Ycvs _ _ after result owner tab target value AfterAt(proj1 Ma)Ts Field Empty AddrA Tail)
as(second&st&last&rv&SecondAddr&Entry&Second&St&Read&Final).
assert(Ms:mapped second)by(change(mapped(Yl second));rewrite Entry;exact Ma).
assert(Gs:YaZ second bs pl rows n bo arr tx log builder)
by(change(YaZ(Yl second)bs pl rows n bo arr tx log builder);rewrite Entry;exact Group).
destruct(Yd7V second st bs pl rows n bo arr tx log builder target Ms Gs Low ltac:(lia)SecondAddr Second)as(Post&Keep).
assert(AddrS:Ya st(strlit "addr")target).
{ destruct(Yc1 second st None _ _ Second)as(pc&l&sh&v&m&Ent&Ev&Eq&Names);unfold Ya;rewrite Names;exact SecondAddr. }
pose proof(YaO _ _ _ _ St)as End;rewrite Run,Read in End;cbn[snd]in End.
assert(Enough:lower<=clock last)by lia.

assert(SecondOwner:FLOOKUP(globals second)(strlit "ts")=Some(ValWord owner)).
{ change(FLOOKUP(globals(Yl second))(strlit "ts")=Some(ValWord owner));now rewrite Entry. }
assert(SecondHeap:Yo second hp).
{ change(Yo(Yl second)hp);now rewrite Entry. }
pose proof(Ycw3 start sys mid mark after second st target lower owner hp M
(Yae _ _ _ D)At Fresh Frame Addr Mark Entry SecondAddr Second SecondOwner SecondHeap
U P ltac:(pose proof(evaluate_clock _ _ _ _ Run);lia))as Old.
exists st,last,rv,target,tx,log,builder;split;[exact St|split;[exact Read|split;[exact Enough|]]].
split;[exact AddrS|split;[exact KeyEnd|split;[exact Low|split;[exact High|split;[exact Post|]]]]].
split;[exists owner;exact Old|exists result;exact(conj Final Cont)].
Qed.

Theorem Yd7a input ctxt s0 k sys fin lower bs pl rows n bo arr ret:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start(Yh guestFn_process_unchecked_system_transaction)sys ->
YD QG.entry_call start lower ->YC QG.entry_call start lower ->lower<=clock fin ->
evaluate(Yh guestFn_process_unchecked_system_transaction,sys)=(Some(panSem.Return ret),fin) ->
sourceBase<=w2n bs ->FLOOKUP(globals sys)(strlit "bs")=Some(ValWord bs) ->YFt sys bs pl rows n bo arr ->
exists st last rv target tx log builder,reached(Yh guestFn_process_unchecked_system_transaction)sys block_lookup_tail st/\
evaluate(block_lookup_tail,st)=(Some(panSem.Return rv),last) /\lower<=clock last/\
Ya st(strlit "addr")target/\w2n(YE bs)+64<=w2n tx/\96<=w2n target/\w2n target+24<=w2n bs/\YaZ st bs pl rows n bo arr tx log builder/\exists result,Yl result=Yl last/\Yd7X sys result fin target ret.
Proof.
intros D start At U P Cut Run Base Bs Init.
destruct(Yd7Z input ctxt s0 k sys fin lower bs pl rows n bo arr ret
D At U P Cut Run Base Bs Init)as(st&last&rv&target&tx&log&builder&
Site&Read&Enough&Addr&Order&Lo&Hi&Post&_&Continuation).
exists st,last,rv,target,tx,log,builder;exact(conj Site(conj Read(conj Enough
(conj Addr(conj Order(conj Lo(conj Hi(conj Post Continuation)))))))).
Qed.
End Q5V.

Module QnR.
Import QaV Qgo Qai QfD QZ Qg5 QgX.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ Qaf QaN Qeq Qah QcG Qe0 Qfh QcU Qdu QbO Qbv QdN QU QaS Qdx QcY ProtectedGlobal Qby Qco Qax.
Open Scope N_scope.

Import Parameters.
Import Qa9 Qbk Qf2 QbE QbH QfC Qay Qam Qa1 Qag Qak QQ Qaa QbC QaT Qdb Qfs Qf1 Qdi QeB Qbx QaY QG Qa7 Qad Qae Qao QbN.
Import SourceSemantics.
Import Qab Qaj QcT Qey Qbd QbQ Qd2 QaQ QaH Qdp QZ Qbl QG Qc6 QdS QeK QcC.
Local Opaque guestAst Yi.
Import Qek.
Import lemmas.
Import Qau QY QU Qaw Qak QZ Qdm Qc8 QcE Qfz QaT Qbk QeL QbE Qfq Qf6 QdR Qf9 Qbl Qab Qam QcS Qag Qg8 Qgi Qg2 Qgc Qhe QfX Qhg QgW Qhi Qhb QgY Qhj Qha Qgz QgJ QeU QfS QgQ Qan Qhp Qhr QaM Qhf Qhn Qcq QhC Qhx Qhy Qge QaB QhD Qht QcQ Qg4 QdJ Qay QhG Qho Qg3 QgR QgU Qbr Qch Qea QbC Qfg Qav Qah QhJ Qb0 QeD Qhk Qgt QbV QhW Qb5 QhO Qd6 Qhc QhS Qg9 QhU QhX QhM QeQ Qfr Qcr QhK Qdw Qdq Qev Qac Qaz Qfx Qfe Qbb Qas Qca QeR Qes Qf3 QaC QbA QaW Qdc Qdz Qa5 QfL QhZ Qb2 Qaq.
Import alignment.
Import Qcl Qbs QfZ Qeb Qbt Qb1 Qgm QcF QiM Qkc QfQ Qao Qcs Qcv Qdy Qcq Qf7 Qgg QcB Qcw Qj0.
Import alignment.
Import QgK.
Theorem Yd7b input ctxt s0 k en last lower bs pl rows n bo arr tx log builder nib rv:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start after_block_read en ->FLOOKUP(globals en)YaH=Some(ValWord nib) ->w2n nib+64<=w2n bs ->
YD QG.entry_call start lower ->YC QG.entry_call start lower ->
YaZ en bs pl rows n bo arr tx log builder ->w2n YG<=w2n bs ->
evaluate(after_block_read,en)=(Some(panSem.Return rv),last) ->lower<=clock last ->
YaZ last bs pl rows n bo arr tx log builder.
Proof.
intros D start At Nib Nlo U P G Floor Run Time.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YR guestAst _ s0 D)]).
pose proof(Yae _ _ _ D)as Base;pose proof(YP _ _(proj1 M)_ _ At)as C.
pose proof G as(hp&old&fresh&Hp&Al&Hi&BsFit&TxFit&Bs&Ts&Block&Tx&Unique&Gr&Bounds).

assert(Old:forall x,w2n bs<=w2n x ->w2n x+8<=w2n hp ->memory last x=memory en x).
{ intros x L H;apply(YjQ en last x rv C);[|exact Run].
apply(initialized_witness_word input ctxt s0 k en last hp nib x lower rv D At Hp Hi H Nib);try assumption;lia. }
destruct(Yho after_block_read en last(w2n hp)rv C eq_refl eq_refl eq_refl(ex_intro _ hp(conj Hp(conj(N.le_refl _)Hi)))Run)as(next&H&Span).
assert(Range:Ygd en).
{ exists hp;split;[exact Hp|unfold Ytn;change(w2n hp<=scratchStart)in Hi;assert(sourceBase<=w2n YG)by(vm_compute;discriminate);split;[lia|exact(conj Hi Al)]]. }
destruct(Yv5 QG.entry_call start 0(proj1 M)Base(Yvo start M Base)(after_block_read,en)At eq_refl _ _ Run Logic.I(N.le_0_l _)Range)as(other&Ptr&_&_&Align).
unfold Yo in H;rewrite H in Ptr;injection Ptr as<-.
destruct(evaluate_invariants _ _ _ _ Run)as(Dom&_&Byte&_).
assert(Gl:Y19 en last).
{ intros g In;pose proof witness_withdrawal_globals as All;rewrite forallb_forall in All;specialize(All g In);apply andb_true_iff in All as(OK&Check);exact(Yap _ _ OK(_,en)C Check _ _ Run). }
apply(Yd4p en last bs pl rows n bo arr tx log builder hp next G Hp H Align Span);try assumption;apply Gl;unfold YwA;cbn[List.map List.In];tauto.
Qed.
End QnR.

Module QFb.
Import QaV Qgo Qai QfD QZ Qg5 QgX.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ Qaf QaN Qeq Qah QcG Qe0 Qfh QcU Qdu QbO Qbv QdN QU QaS Qdx QcY ProtectedGlobal Qby Qco Qax.
Open Scope N_scope.

Import Parameters.
Import Qa9 Qbk Qf2 QbE QbH QfC Qay Qam Qa1 Qag Qak QQ Qaa QbC QaT Qdb Qfs Qf1 Qdi QeB Qbx QaY QG Qa7 Qad Qae Qao QbN.
Import SourceSemantics.
Import Qab Qaj QcT Qey Qbd QbQ Qd2 QaQ QaH Qdp QZ Qbl QG Qc6 QdS QeK QcC.
Local Opaque guestAst Yi.
Import Qek.
Import lemmas.
Import Qau QY QU Qaw Qak QZ Qdm Qc8 QcE Qfz QaT Qbk QeL QbE Qfq Qf6 QdR Qf9 Qbl Qab Qam QcS Qag Qg8 Qgi Qg2 Qgc Qhe QfX Qhg QgW Qhi Qhb QgY Qhj Qha Qgz QgJ QeU QfS QgQ Qan Qhp Qhr QaM Qhf Qhn Qcq QhC Qhx Qhy Qge QaB QhD Qht QcQ Qg4 QdJ Qay QhG Qho Qg3 QgR QgU Qbr Qch Qea QbC Qfg Qav Qah QhJ Qb0 QeD Qhk Qgt QbV QhW Qb5 QhO Qd6 Qhc QhS Qg9 QhU QhX QhM QeQ Qfr Qcr QhK Qdw Qdq Qev Qac Qaz Qfx Qfe Qbb Qas Qca QeR Qes Qf3 QaC QbA QaW Qdc Qdz Qa5 QfL QhZ Qb2 Qaq.
Import alignment.
Import Qcl Qbs QfZ Qeb Qbt Qb1 Qgm QcF QiM Qkc QfQ Qao Qcs Qcv Qdy Qcq Qf7 Qgg QcB Qcw Qj0.
Import alignment.
Import QgK QnR.
Theorem Yd7c input ctxt s0 k sys en last lower bs pl rows n bo arr tx log builder rv:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start(Yh guestFn_process_unchecked_system_transaction)sys ->
reached(Yh guestFn_process_unchecked_system_transaction)sys after_block_read en ->
YD QG.entry_call start lower ->YC QG.entry_call start lower ->
YaZ en bs pl rows n bo arr tx log builder ->w2n YG<=w2n bs ->
evaluate(after_block_read,en)=(Some(panSem.Return rv),last) ->lower<=clock last ->
YaZ last bs pl rows n bo arr tx log builder.
Proof.
intros D start Sys Site U P G Floor Run Time.
pose proof G as(hp&old&fresh&_&_&_&_&_&Bs&_).
destruct(Ycwx input ctxt s0 k sys after_block_read en D Sys Site)as(owner&nib&B&Nib&Nlo).
rewrite Bs in B;injection B as<-.
exact(Yd7b input ctxt s0 k en last lower bs pl rows n bo arr tx log builder nib rv
D(Yn _ _ _ _ _ _ Sys Site)Nib Nlo U P G Floor Run Time).
Qed.
End QFb.

Module Q5O.
Import QaV Qgo Qai QfD QZ Qg5 QgX.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ Qaf QaN Qeq Qah QcG Qe0 Qfh QcU Qdu QbO Qbv QdN QU QaS Qdx QcY ProtectedGlobal Qby Qco Qax.
Open Scope N_scope.

Import Parameters.
Import Qa9 Qbk Qf2 QbE QbH QfC Qay Qam Qa1 Qag Qak QQ Qaa QbC QaT Qdb Qfs Qf1 Qdi QeB Qbx QaY QG Qa7 Qad Qae Qao QbN.
Import SourceSemantics.
Import Qab Qaj QcT Qey Qbd QbQ Qd2 QaQ QaH Qdp QZ Qbl QG Qc6 QdS QeK QcC.
Local Opaque guestAst Yi.
Import Qek.
Import lemmas.
Import Qau QY QU Qaw Qak QZ Qdm Qc8 QcE Qfz QaT Qbk QeL QbE Qfq Qf6 QdR Qf9 Qbl Qab Qam QcS Qag Qg8 Qgi Qg2 Qgc Qhe QfX Qhg QgW Qhi Qhb QgY Qhj Qha Qgz QgJ QeU QfS QgQ Qan Qhp Qhr QaM Qhf Qhn Qcq QhC Qhx Qhy Qge QaB QhD Qht QcQ Qg4 QdJ Qay QhG Qho Qg3 QgR QgU Qbr Qch Qea QbC Qfg Qav Qah QhJ Qb0 QeD Qhk Qgt QbV QhW Qb5 QhO Qd6 Qhc QhS Qg9 QhU QhX QhM QeQ Qfr Qcr QhK Qdw Qdq Qev Qac Qaz Qfx Qfe Qbb Qas Qca QeR Qes Qf3 QaC QbA QaW Qdc Qdz Qa5 QfL QhZ Qb2 Qaq.
Import alignment.
Import Qcl Qbs QfZ Qeb Qbt Qb1 Qgm QcF QiM Qkc QfQ Qao Qcs Qcv Qdy Qcq Qf7 Qgg QcB Qcw Qj0.
Import alignment.
Import QgK QFb Qsm QiL.
Theorem Yd7d input ctxt s0 k sys st last lower bs pl rows n bo arr tx log builder target rv:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start(Yh guestFn_process_unchecked_system_transaction)sys ->
reached(Yh guestFn_process_unchecked_system_transaction)sys block_lookup_tail st ->
YD QG.entry_call start lower ->YC QG.entry_call start lower ->
YaZ st bs pl rows n bo arr tx log builder ->w2n YG<=w2n bs ->
Ya st(strlit "addr")target ->96<=w2n target ->w2n target+20<=w2n bs ->
evaluate(block_lookup_tail,st)=(Some(panSem.Return rv),last) ->lower<=clock(snd(evaluate(Yh guestFn_process_unchecked_system_transaction,sys))) ->
YaZ last bs pl rows n bo arr tx log builder.
Proof.
intros D start Sys Site U P G Floor Addr Low High Run Time.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YR guestAst _ s0 D)]).
pose proof(path_mapped _ _ _ _ M(Yn _ _ _ _ _ _ Sys Site))as Ms.
destruct(Yph _ _ st last target rv Site(proj1 Ms)Addr Run)as[Eq|(en&fin&before&done_&v&AtMark&Entry&Key&Mark&Next&_&AtW&Read&Exit)].
- change(YaZ(Yl last)bs pl rows n bo arr tx log builder);rewrite Eq;exact G.
- assert(MarkG:YaZ en bs pl rows n bo arr tx log builder)by(change(YaZ(Yl en)bs pl rows n bo arr tx log builder);rewrite Entry;exact G).
assert(Me:mapped en)by(change(mapped(Yl en));rewrite Entry;exact Ms).
destruct(Yd5B en fin bs pl rows n bo arr tx log builder target v Me MarkG Low High Key Mark)as(Fin&Kept).
assert(Gw:YaZ before bs pl rows n bo arr tx log builder)by(change(YaZ(Yl before)bs pl rows n bo arr tx log builder);rewrite Next;exact Fin).
pose proof(YaO _ _ _ _ AtW)as End;rewrite Read in End;cbn[snd]in End.
pose proof(Yd7c input ctxt s0 k sys before done_ lower bs pl rows n bo arr tx log builder rv D Sys AtW U P Gw Floor Read ltac:(lia))as Gt.
change(YaZ(Yl last)bs pl rows n bo arr tx log builder);rewrite Exit;exact Gt.
Qed.
End Q5O.

Module Qx1.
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
Definition Yd7e(p:prog 64):=match p with DecCall _ _ f[Var Local h;Var Global g;_]_=>
bool_decide(f=strlit "memeq")&&bool_decide(h=strlit "code_hash")&&bool_decide(g=strlit "empty_code_hash")|_=>false end.
Example code_lookup_observer:forallb(YaG Yd7e writer_family)(functions guestAst)=true/\
forallb(YaG Yd7e Yje)(functions guestAst)=true.
Proof. vm_compute;split;reflexivity. Qed.
Theorem YXY {F}(start s:state 64 F)hp:
mapped start ->base_addr start=n2w sourceBase ->reached QG.entry_call start(Yh guestFn_get_code)s ->
Yo s hp ->aligned 3 hp.
Proof.
intros M Base At H;destruct(YBN Yd7e(proj1 code_lookup_observer)(proj2 code_lookup_observer)
eq_refl eq_refl eq_refl start s(Yh guestFn_get_code)M Base eq_refl At)as(p&Ptr&_&_&Al).
unfold Yo in H;rewrite H in Ptr;injection Ptr as<-;exact Al.
Qed.
End Qx1.

Module Q6t.
Import Qaz QaV Qgo Qai QfD QZ Qg5 QgX.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ Qaf QaN Qeq Qah QcG Qe0 Qfh QcU Qdu QbO Qbv QdN QU QaS Qdx QcY ProtectedGlobal Qby Qco Qax.
Open Scope N_scope.

Import Parameters.
Import Qa9 Qbk Qf2 QbE QbH QfC Qay Qam Qa1 Qag Qak QQ Qaa QbC QaT Qdb Qfs Qf1 Qdi QeB Qbx QaY QG Qa7 Qad Qae Qao QbN.
Import SourceSemantics.
Import Qab Qaj QcT Qey Qbd QbQ Qd2 QaQ QaH Qdp QZ Qbl QG Qc6 QdS QeK QcC.
Local Opaque guestAst Yi.
Import Qek.
Import lemmas.
Import Qau QY QU Qaw Qak QZ Qdm Qc8 QcE Qfz QaT Qbk QeL QbE Qfq Qf6 QdR Qf9 Qbl Qab Qam QcS Qag Qg8 Qgi Qg2 Qgc Qhe QfX Qhg QgW Qhi Qhb QgY Qhj Qha Qgz QgJ QeU QfS QgQ Qan Qhp Qhr QaM Qhf Qhn Qcq QhC Qhx Qhy Qge QaB QhD Qht QcQ Qg4 QdJ Qay QhG Qho Qg3 QgR QgU Qbr Qch Qea QbC Qfg Qav Qah QhJ Qb0 QeD Qhk Qgt QbV QhW Qb5 QhO Qd6 Qhc QhS Qg9 QhU QhX QhM QeQ Qfr Qcr QhK Qdw Qdq Qev Qac Qaz Qfx Qfe Qbb Qas Qca QeR Qes Qf3 QaC QbA QaW Qdc Qdz Qa5 QfL QhZ Qb2 Qaq.
Import alignment.
Import Qcl Qbs QfZ Qeb Qbt Qb1 Qgm QcF QiM QgB QbD QLA Qn4 QiB QpH QpM QF0 Qbo Qv2 Qu0 Qxj Qcw QdS Q5V Q5O QgK Qx1.
Theorem Yd7f input ctxt s0 k sys fin lower bs pl rows n bo arr ret:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start(Yh guestFn_process_unchecked_system_transaction)sys ->
YD QG.entry_call start lower ->YC QG.entry_call start lower ->lower<=clock fin ->
evaluate(Yh guestFn_process_unchecked_system_transaction,sys)=(Some(panSem.Return ret),fin) ->
sourceBase<=w2n bs ->FLOOKUP(globals sys)(strlit "bs")=Some(ValWord bs) ->YFt sys bs pl rows n bo arr ->
w2n YG<=w2n bs ->
exists lookup codefin cv target tx log builder,reached(Yh guestFn_process_unchecked_system_transaction)sys(Yh guestFn_get_code)lookup/\
evaluate(Yh guestFn_get_code,lookup)=(Some(panSem.Return cv),codefin) /\Ya lookup(strlit "addr")target/\
w2n(YE bs)+64<=w2n tx/\96<=w2n target/\w2n target+24<=w2n bs/\YaZ lookup bs pl rows n bo arr tx log builder/\Yd7W sys codefin fin ret.
Proof.
intros D start At U P Cut Run Base Bs Init Floor.
destruct(Yd7a input ctxt s0 k sys fin lower bs pl rows n bo arr ret D At U P Cut Run Base Bs Init)
as(st&last&rv&target&tx&log&builder&Site&Read&Enough&Addr&KeyEnd&Low&High&G&result&Final&lookup&codefin&cv&CodeAt&Code&Key&Done&Memory).
assert(End:lower<=clock(snd(evaluate(Yh guestFn_process_unchecked_system_transaction,sys))))by(rewrite Run;exact Cut).
pose proof(Yd7d input ctxt s0 k sys st last lower bs pl rows n bo arr tx log builder target rv D At Site U P G Floor Addr Low ltac:(lia)Read End)as After.
assert(Gr:YaZ result bs pl rows n bo arr tx log builder)
by(change(YaZ(Yl result)bs pl rows n bo arr tx log builder);rewrite Final;exact After).
pose proof Gr as(hp&old&fresh&Ptr&Al&Hi&Fit&TFit&B&_).
destruct(Memory hp Ptr Hi)as(next&Hn&Span&Ts&Dom&Byte&Keep).
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YR guestAst _ s0 D)]).
assert(Aln:aligned 3 next)by(exact(YXY start lookup next M(Yae _ _ _ D) (Yn _ _ _ _ _ _ At CodeAt)Hn)).
assert(Bn:FLOOKUP(globals lookup)(strlit "bs")=FLOOKUP(globals result)(strlit "bs")).
{ rewrite B,<-Bs;exact(proj2(Yak _ _(proj1 Qc8.block_pointer_after_init) (Yh guestFn_process_unchecked_system_transaction)sys _ lookup(proj1(path_mapped _ _ _ _ M At))eq_refl CodeAt)). }
exists lookup,codefin,cv,target,tx,log,builder;split;[exact CodeAt|split;[exact Code|split;[exact Key|split;[exact KeyEnd|split;[exact Low|split;[exact High|]]]]]].
split;[|exact Done].
apply(Yd4p result lookup bs pl rows n bo arr tx log builder hp next);try assumption.
intros a _ Bound;exact(Keep a Bound).
Qed.
End Q6t.

Module QQd.
Import QaV Qgo Qai QfD QZ Qg5 QgX.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ Qaf QaN Qeq Qah QcG Qe0 Qfh QcU Qdu QbO Qbv QdN QU QaS Qdx QcY ProtectedGlobal Qby Qco Qax.
Open Scope N_scope.

Import Parameters.
Import Qa9 Qbk Qf2 QbE QbH QfC Qay Qam Qa1 Qag Qak QQ Qaa QbC QaT Qdb Qfs Qf1 Qdi QeB Qbx QaY QG Qa7 Qad Qae Qao QbN.
Import SourceSemantics.
Import Qab Qaj QcT Qey Qbd QbQ Qd2 QaQ QaH Qdp QZ Qbl QG Qc6 QdS QeK QcC.
Local Opaque guestAst Yi.
Import Qek.
Import lemmas.
Import Qau QY QU Qaw Qak QZ Qdm Qc8 QcE Qfz QaT Qbk QeL QbE Qfq Qf6 QdR Qf9 Qbl Qab Qam QcS Qag Qg8 Qgi Qg2 Qgc Qhe QfX Qhg QgW Qhi Qhb QgY Qhj Qha Qgz QgJ QeU QfS QgQ Qan Qhp Qhr QaM Qhf Qhn Qcq QhC Qhx Qhy Qge QaB QhD Qht QcQ Qg4 QdJ Qay QhG Qho Qg3 QgR QgU Qbr Qch Qea QbC Qfg Qav Qah QhJ Qb0 QeD Qhk Qgt QbV QhW Qb5 QhO Qd6 Qhc QhS Qg9 QhU QhX QhM QeQ Qfr Qcr QhK Qdw Qdq Qev Qac Qaz Qfx Qfe Qbb Qas Qca QeR Qes Qf3 QaC QbA QaW Qdc Qdz Qa5 QfL QhZ Qb2 Qaq.
Import alignment.
Import Qcl Qbs QfZ Qeb Qbt Qb1 Qgm QcF QiM QgB QbD QLA Qn4 QpH QpM QF0 Qbo QcK Q0c QaB QiB Qdn.
Fixpoint returning_tail_at(ds:list lexical_edge)(p:prog 64):option(prog 64):=match ds with
|[]=>Some p
|d::more=>match d,p with
|seq_second,Seq a q=>if falls_through a then returning_tail_at more q else None
|binding_tail,DecCall _ _ _ _ q=>returning_tail_at more q
|_,_=>None end end.
Lemma Yd7g {F} ds p goal(s t:state 64 F)ret:
returning_tail_at ds p=Some goal ->evaluate(p,s)=(Some(panSem.Return ret),t) ->
exists en last,follows_route ds p s goal en/\evaluate(goal,en)=(Some(panSem.Return ret),last) /\Yl t=Yl last/\clock t=clock last.
Proof.
revert p s t;induction ds as[|d ds IH];intros p s t Path Run.
- injection Path as<-;exists s,t;repeat split;auto.
- destruct d,p;cbn[returning_tail_at]in Path;try discriminate Path.
+lazymatch type of Path with context[falls_through ?q]=>destruct(falls_through q)eqn:Fall;[|discriminate Path]end.
destruct(YaD _ _ _ _ _ Fall Run)as(mid&Pre&Tail).
destruct(IH _ _ _ Path Tail)as(en&last&Route&E&Frame&Time).
exists en,last;split;[do 2 eexists;split;[reflexivity|split;[apply seq_right_run;exact Pre|exact Route]]|auto].
+destruct(YcHt _ _ _ _ _ _ _ _ Run)as(mid&done_&Edge&Tail& ->).
destruct(IH _ _ _ Path Tail)as(en&last&Route&E&Frame&Time).
exists en,last;split;[do 2 eexists;split;[reflexivity|exact(conj Edge Route)]|exact(conj E(conj Frame Time))].
Qed.
Example returning_system_constructor_path:returning_tail_at YF9 Yla=Some Yhe.
Proof. reflexivity. Qed.
End QQd.

Module QKQ.
Import QaV Qgo Qai QfD QZ Qg5 QgX.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ Qaf QaN Qeq Qah QcG Qe0 Qfh QcU Qdu QbO Qbv QdN QU QaS Qdx QcY ProtectedGlobal Qby Qco Qax.
Open Scope N_scope.

Import Parameters.
Import Qa9 Qbk Qf2 QbE QbH QfC Qay Qam Qa1 Qag Qak QQ Qaa QbC QaT Qdb Qfs Qf1 Qdi QeB Qbx QaY QG Qa7 Qad Qae Qao QbN.
Import SourceSemantics.
Import Qab Qaj QcT Qey Qbd QbQ Qd2 QaQ QaH Qdp QZ Qbl QG Qc6 QdS QeK QcC.
Local Opaque guestAst Yi.
Import Qek.
Import lemmas.
Import Qau QY QU Qaw Qak QZ Qdm Qc8 QcE Qfz QaT Qbk QeL QbE Qfq Qf6 QdR Qf9 Qbl Qab Qam QcS Qag Qg8 Qgi Qg2 Qgc Qhe QfX Qhg QgW Qhi Qhb QgY Qhj Qha Qgz QgJ QeU QfS QgQ Qan Qhp Qhr QaM Qhf Qhn Qcq QhC Qhx Qhy Qge QaB QhD Qht QcQ Qg4 QdJ Qay QhG Qho Qg3 QgR QgU Qbr Qch Qea QbC Qfg Qav Qah QhJ Qb0 QeD Qhk Qgt QbV QhW Qb5 QhO Qd6 Qhc QhS Qg9 QhU QhX QhM QeQ Qfr Qcr QhK Qdw Qdq Qev Qac Qaz Qfx Qfe Qbb Qas Qca QeR Qes Qf3 QaC QbA QaW Qdc Qdz Qa5 QfL QhZ Qb2 Qaq.
Import alignment.
Import Qcl Qbs QfZ Qeb Qbt Qb1 Qgm QcF QiM QgB QbD QLA Qn4 QpH QpM QF0 Qbo QcK Q0c QaB QiB Qdn Qa3.
Fixpoint tail_key_check key depth(ds:list lexical_edge)(p:prog 64):bool:=match ds with
|[]=>true|d::rest=>match d,p with
|seq_second,Seq a q=>call_global_check key(preserves_key key depth)a&&tail_key_check key depth rest q
|declaration_tail,Dec _ _ _ q=>true&&tail_key_check key depth rest q
|binding_tail,DecCall _ _ f _ q=>preserves_key key depth f&&tail_key_check key depth rest q
|_,_=>false end end.
Lemma YHs {F} key depth ds p(s:state 64 F)goal t:
code s=Yi ->tail_key_check key depth ds p=true ->follows_route ds p s goal t ->
FLOOKUP(globals t)key=FLOOKUP(globals s)key.
Proof.
revert p s;induction ds as[|d ds IH];intros p s C Check Route;[destruct Route as[_<-];reflexivity|].
destruct Route as(b&u&Below&Edge&Tail).
destruct d,p;cbn[tail_key_check]in Check;try discriminate Check;injection Below as<-;
apply Bool.andb_true_iff in Check as[First More];rewrite(IH _ u(Yfb _ _ _ _ C Edge)More Tail).
- inversion Edge;subst;try reflexivity.
eapply(YbG key _(Ybx key depth));eassumption.
- inversion Edge;reflexivity.
- inversion Edge;subst;try reflexivity.
lazymatch goal with En:QJ.entry_call s ?f _ ?body ?ls ?rt,R:evaluate(?body,_)=(Some(panSem.Return _),?z) |- _=>
destruct En as(vs&_&Look&_);rewrite C in Look;
exact(Ybx key depth f First vs body ls rt Look(set_locals ls(dec_clock s))z _ C R)end.
Qed.
Example system_constructor_keys:tail_key_check(strlit "bs")6 YF9 Yla=true/\
tail_key_check(strlit "ts")6 YF9 Yla=true.
Proof. vm_compute;split;reflexivity. Qed.
End QKQ.

Module Qabm.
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
Import QG QN QT QJ QQ Qab Qae Qad QcF QbQ Qd2 QaQ QaW QaKQ Qc1 QPJ QaN5 Qay QaH Qbo Qn4 Qeb Qac QU Qaw Qdp Qdb QaB.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QdS Qgb Qdz Qaf Qaa QcN QcC QaRC QiB Qdn QaRD Qu0 QaRE Qcw Qfk QaY QzI Qah Qve QeK Qi2 QLu.

Import QaNU Q9F Qbx Qdi Qam.

Import QaRW QT1 QaRX QNK QaS QlA QaRb Qoz QaZ QaRc QrW Qa9 QaRG Qw5 QHj Q2Q.
Local Abbreviation sysbody:=(Yh guestFn_process_unchecked_system_transaction).
Local Definition ctor(env:bool):=if env then Yh guestFn_te_new else Yh guestFn_msg_new.
Lemma Yd7h {F} env(s t:state 64 F)hp ret:
code s=Yi ->Yo s hp ->w2n hp<=w2n Yz ->
evaluate(ctor env,s)=(Some(panSem.Return ret),t) ->
forall a,w2n a+8<=w2n hp ->memory t a=memory s a.
Proof.
intros C Hp Hi Run.
destruct env.
- destruct(new_environment_heap_prefix s t ret C Run)as(base&Hb&_&Keep).
unfold Yo in Hb,Hp;rewrite Hp in Hb;injection Hb as<-;apply Keep;change(w2n hp+200<=18446744073709551616);change(w2n hp<=2952790016)in Hi;lia.
- destruct(Ybvn s t ret C Run)as(base&Hb&_&Keep).
unfold Yo in Hb,Hp;rewrite Hp in Hb;injection Hb as<-;apply Keep;change(w2n hp+176<=18446744073709551616);change(w2n hp<=2952790016)in Hi;lia.
Qed.
Lemma Yd7i {F}(sys ready wrapper:state 64 F)hp:
mapped ready ->Yo ready hp ->w2n hp<=w2n Yz ->
reached sysbody sys YbSK ready ->follows_route YbSL YbSK ready Yhe wrapper ->
exists warm,reached sysbody sys YcbN warm/\
follows_route Ycbm YcbN warm Yhe wrapper/\
(exists msg,Ya warm(strlit "m")msg/\w2n hp<=w2n msg/\w2n msg<=w2n Yz/\YaJ(w2n msg)(globals warm)) /\
forall a,w2n a+8<=w2n hp ->memory warm a=memory ready a.
Proof.
intros M Hp Hi At Path.
change(follows_route(binding_tail::QT1.system_field_steps)YbSK ready Yhe wrapper)in Path.
destruct Path as(q&en& [= <-] &Edge&Rest);pose proof(reached_child _ _ _ _ _ _ At Edge)as Entry.
destruct(Yl4 _ _ _ _ _ _ _ _ ready en system_constructor_route(proj1 M)Edge)as(pc&ls&rt&ret&z& (vs&Args&Look&_) &Run& ->).
assert(Fn:FLOOKUP Yi(strlit "msg_new")=Some([],(Yh guestFn_msg_new,One)))by(vm_compute;reflexivity).
pose proof(Yai _ _ _ _ _ _ _ _ _(proj1 M)Fn Look)as ->.
lazymatch type of Run with evaluate(_,?s)=_=>pose proof(Ycbl s z hp ret(proj1 M)Hp Hi Run)as FitMsg;destruct(Ycbj s z ret(proj1 M)Run)as(base&Old& -> &EndHp&_)end.
change(Yo ready base)in Old;unfold Yo in Old;rewrite Hp in Old;injection Old as<-.
lazymatch type of Rest with follows_route _ _ ?st _ _=>set(en:=st)in*end.
assert(K:Ya en(strlit "m")hp)by(unfold en,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity).
assert(Me:mapped en)by(exact(YQ _ _ _ _ Run M)).
destruct(YcbM _ _ _ _ _ system_message_store_check en wrapper hp Ycbm Yhe Me K ltac:(change(w2n hp+176<=18446744073709551616);change(w2n hp<=2952790016)in Hi;lia)Rest)
as(warm&Site&Tail&Loc&Glob&_&Keep).
exists warm;split;[exact(Yn _ _ _ _ _ _ Entry Site)|split;[exact Tail|split]].
{ exists hp;split;[unfold Ya;rewrite Loc;exact K|split;[lia|split;[exact Hi|]]].
rewrite Glob;change(YaJ(w2n hp)(globals z)).
exists(Yab hp(n2w 176));split;[exact EndHp|change(w2n hp+176<=w2n(Yab hp(n2w 176))<=w2n Yz)in FitMsg;lia]. }
intros a Fit;rewrite Keep by lia;exact(Yd7h false(set_locals ls(dec_clock ready))z hp _(proj1 M)Hp Hi Run a Fit).
Qed.

Lemma Yd7j {F}(sys ready wrapper:state 64 F)hp:
mapped ready ->Yo ready hp ->w2n hp<=w2n Yz ->
reached sysbody sys Yla ready ->follows_route YF9 Yla ready Yhe wrapper ->
exists warm,reached sysbody sys YcbN warm/\
follows_route Ycbm YcbN warm Yhe wrapper/\
(exists msg,Ya warm(strlit "m")msg/\w2n hp<=w2n msg/\w2n msg<=w2n Yz/\YaJ(w2n msg)(globals warm)) /\
forall a,w2n a+8<=w2n hp ->memory warm a=memory ready a.
Proof.
intros M Hp Hi At Path;change(follows_route(binding_tail::YcbO)YcRh ready Yhe wrapper)in Path.
destruct Path as(q&env& [= <-] &Edge&Rest);pose proof(reached_child _ _ _ _ _ _ At Edge)as Entry.
destruct(Yl4 _ _ _ _ _ _ _ _ ready env environment_route_to_output(proj1 M)Edge)as(pc&ls&rt&ret&z& (vs&Args&Look&_) &Run& ->).
assert(Fn:FLOOKUP Yi(strlit "te_new")=Some([],(Yh guestFn_te_new,One)))by(vm_compute;reflexivity).
pose proof(Yai _ _ _ _ _ _ _ _ _(proj1 M)Fn Look)as ->.
lazymatch type of Run with evaluate(_,?s)=_=>destruct(YbxA s z ret(proj1 M)Run)as(base&Old& -> &Next&_);
pose proof(YcRk s z hp _(proj1 M)Hp Hi Run)as Bounds end.
change(Yo ready base)in Old;unfold Yo in Old;rewrite Hp in Old;injection Old as<-.
lazymatch type of Rest with follows_route _ _ ?st _ _=>set(en:=st)in*end.
assert(K:Ya en(strlit "te")hp)by(unfold en,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity).
assert(Me:mapped en)by(exact(YQ _ _ _ _ Run M)).
destruct(YcbM _ _ _ _ _ system_environment_store_check en wrapper hp YbSL Yhe Me K ltac:(change(w2n hp+200<=18446744073709551616);change(w2n hp<=2952790016)in Hi;lia)Rest)
as(msg&Site&Tail&_&Globals&_&Keep).
assert(Heap:Yo msg(Yab hp(n2w 200)))by(unfold Yo;rewrite Globals;exact Next).
destruct(Yd7i sys msg wrapper _(path_mapped _ _ _ _ Me Site)Heap(proj2 Bounds) (Yn _ _ _ _ _ _ Entry Site)Tail)
as(warm&WarmAt&Final& (m&Msg&Gap&HiMsg&Credit) &FinalKeep).
exists warm;split;[exact WarmAt|split;[exact Final|split]].
{ exists m;split;[exact Msg|split;[lia|auto]]. }
intros a Fit;rewrite FinalKeep by lia;rewrite Keep by lia;exact(Yd7h true(set_locals ls(dec_clock ready))z hp _(proj1 M)Hp Hi Run a Fit).
Qed.
End Qabm.

Module QOf.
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
Import QG QN QT QJ QQ Qab Qae Qad QcF QbQ Qd2 QaQ QaW QaKQ Qc1 QPJ QaN5 Qay QaH Qbo Qn4 Qeb Qac QU Qaw Qdp Qdb QaB.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QdS Qgb Qdz Qaf Qaa QcN QcC QaRC QiB Qdn QaRD Qu0 QaRE Qcw Qfk QaY QzI Qve QeK Qi2 QLu.

Import QaRG QaNU Q9F Qbx Qdi Qam.

Import QaRW QT1 QaRX QNK Qw5.

Import QgS QzF QaS QaHH Qow Qah QaRF QaG QaRZ QSU QaP QbE QjD QlA QaRc QaK QaYB QrW QHj Q2Q Qabm.
Section MemoryWarm.
Context {F:Type}(msg limit:word 64)(orig:state 64 F).
Hypothesis Fits:w2n msg+176<=dimword 64.
Hypothesis Cut:w2n limit<=w2n msg.
Definition warm_inputs(s:state 64 F):=mapped s/\Ya s(strlit "m")msg/\YaJ(w2n msg)(globals s) /\(forall a,w2n a+8<=w2n limit ->memory s a=memory orig a).
Definition warm_route_frame ds p:=forall(s last:state 64 F),warm_inputs s ->follows_route ds p s Yhe last ->warm_inputs last.
Lemma warm_frame_store ds p addr e off:Yyi(strlit "m")addr=Some off ->off<176 ->p<>Store addr e ->
warm_route_frame ds p ->warm_route_frame(seq_second::ds)(Seq(Store addr e)p).
Proof.
intros A O Ne More s last(M&Msg&Hp&R)(q&u& [= <-] &Edge&Tail);inversion Edge;subst;[congruence|].
lazymatch goal with E:evaluate(Store _ _,s)=(None,u) |- _=>
pose proof(Ybj _ _ _ _ E)as(L&G);destruct(evaluate_invariants _ _ _ _ E)as(D&_&Byte&_);
apply(More u last);[|exact Tail];split;[exact(YQ _ _ _ _ E M)|split;[unfold Ya;rewrite L;exact Msg|split;[rewrite G;exact Hp|]]];
intros a Below;rewrite<-(R a Below);exact(proj1(record_store _ _ _ _ _ A O F s u None msg a M Msg Fits ltac:(lia)E))end.
Qed.
Lemma warm_frame_binding ds bind sh args tail:bind<>strlit "m" ->
unique_route(binding_tail::ds)YLS(DecCall bind sh(strlit "htab_new")args tail)Yhe ->
warm_route_frame ds tail ->warm_route_frame(binding_tail::ds)(DecCall bind sh(strlit "htab_new")args tail).
Proof.
intros Ne Unique More s last(M&Msg&Hp&R)(q&u& [= <-] &Edge&Tail).
destruct(Yl4 _ _ _ _ _ _ _ _ s u Unique(proj1 M)Edge)as(pc&ls&rt&ret&z& (vs&Args&Look&_) &Run& ->).
assert(Fn:FLOOKUP Yi(strlit "htab_new")=Some([(strlit "key_len",One);(strlit "cap",One)],(Yh guestFn_htab_new,One)))by(vm_compute;reflexivity).
pose proof(Yai _ _ _ _ _ _ _ _ _(proj1 M)Fn Look)as ->.
apply(More(set_var bind ret(set_locals(locals s)z))last);[|exact Tail];split;[exact(YQ _ _ _ _ Run M)|split].
- unfold Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide _);[congruence|exact Msg].
- rewrite(proj1 M)in Look;split.
+eapply(Y14(set_locals ls(dec_clock s))z(Yh guestFn_htab_new) (Some(panSem.Return ret))_ ltac:(vm_compute;reflexivity)M Hp Run);eauto.
+destruct Hp as(hp&P&Floor&Hi);destruct(evaluate_invariants _ _ _ _ Run)as(D&_&Byte&_).
intros a Below;rewrite<-(R a Below);exact(YbjH(set_locals ls(dec_clock s))z hp _ a M P Hi ltac:(lia)Run).
Qed.
Lemma warm_to_wrapper:warm_route_frame Ycbm YcbN.
Proof.
change(warm_route_frame[binding_tail;seq_second;binding_tail;seq_second;seq_second]
(DecCall(strlit "aa")One(strlit "htab_new")(YGv 20 4)
(Seq(Store(increment(strlit "m")(n2w 152))(Var Local(strlit "aa")))
(DecCall(strlit "ak")One(strlit "htab_new")(YGv 52 4)
(Seq(Store(increment(strlit "m")(n2w 160))(Var Local(strlit "ak")))(Seq Skip Yhe)))))).
repeat first[apply warm_frame_binding;[discriminate|vm_compute;repeat split;reflexivity|]|eapply warm_frame_store;[reflexivity|vm_compute;reflexivity|discriminate|]].
intros s last Row(q&u& [= <-] &Edge&_& <-);inversion Edge;subst;try discriminate.
match goal with E:evaluate(Skip,_)=(None,_) |- _=>rewrite evaluate_eqn in E;injection E as<-;exact Row end.
Qed.
End MemoryWarm.

Theorem Y0T {F}(sys ready wrapper:state 64 F)hp:
mapped sys ->mapped ready ->Yo ready hp ->w2n hp<=w2n Yz ->
reached(Yh guestFn_process_unchecked_system_transaction)sys Yla ready ->
follows_route YF9 Yla ready Yhe wrapper ->
exists msg,Ya wrapper(strlit "m")msg/\w2n hp<=w2n msg/\YaJ(w2n msg)(globals wrapper) /\(forall a,w2n a+8<=w2n hp ->memory wrapper a=memory ready a).
Proof.
intros Msys M Hp Hi At Path.
destruct(Yd7j sys ready wrapper hp M Hp Hi At Path)as(warm&Warm&Tail& (msg&Msg&Low&Limit&Credit) &Keep).
assert(W:warm_inputs msg hp ready warm)by(exact(conj(path_mapped _ _ _ _ Msys Warm)(conj Msg(conj Credit Keep)))).
destruct(warm_to_wrapper msg hp ready ltac:(change(w2n msg+176<=18446744073709551616);change(w2n msg<=2952790016)in Limit;lia)ltac:(lia)warm wrapper W Tail)as(_&Name&Floor&End).
exists msg;auto.
Qed.
End QOf.

Module QPd.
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
Import Qdi Qdn.
Example system_wrapper_heap_observer:forallb(YaG YLS writer_family)(functions guestAst)=true/\
forallb(YaG YLS Yje)(functions guestAst)=true.
Proof. vm_compute;split;reflexivity. Qed.
Theorem Yd7k {F}(start s:state 64 F)hp:
mapped start ->base_addr start=n2w sourceBase ->reached QG.entry_call start Yhe s ->Yo s hp ->aligned 3 hp.
Proof.
intros M Base At H;destruct(YBN YLS(proj1 system_wrapper_heap_observer)(proj2 system_wrapper_heap_observer)
eq_refl eq_refl eq_refl start s Yhe M Base eq_refl At)as(p&Ptr&_&_&Al).
unfold Yo in H;rewrite H in Ptr;injection Ptr as<-;exact Al.
Qed.
End QPd.

Module QDZ.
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
Import QmI QiS QdU QaK Qad QaAF Qm2 QaZ QaG Qdt Qae.
Local Opaque evaluate Yi.
Import QLu QeK Qek Qgb Qio QfK Qdp Qgf QaH QcC Qw5 QaQ Qlt Qdj Qah QZ Qdz Qlb QU.
Theorem new_environment_heap_prefix {F}(s t:state 64 F)ret:code s=Yi ->
evaluate(Yh guestFn_te_new,s)=(Some(panSem.Return ret),t) ->
exists m,Yo s m/\ret=ValWord m/\
(w2n m+200<=dimword 64 ->forall cell,w2n cell+8<=w2n m ->memory t cell=memory s cell).
Proof.
intros C E;destruct(Ya8 _ _ _ _ _ _ _ _ E)as(vs&pc&ls&rt&val&u&last&A&L&B&Body& ->).
injection A as<-;unfold lookup_code in L;rewrite C,Yew in L;destruct(_&&_)%bool in L;[injection L as BP LS RT;subst pc ls rt|discriminate].
lazymatch type of B with evaluate(_,?st)=_=>destruct(YdT st u(n2w 200)val C eq_refl B)as(m&Hp&Space&Lim& -> &Mem&G)end.
lazymatch type of Body with evaluate(_,?st)=_=>set(entry:=st)in Body end.
assert(M:Ya entry(strlit "te")m)by(unfold entry,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity).
destruct(Yql _ _ _ _ _ _ Body)as(args&p&ls2&rt2&val&z&A&L2&Clear&End).
cbn[extra.OPT_MMAP eval]in A;rewrite M in A;injection A as<-.
pose proof(YtR _ _ _ _ End)as V;change(FLOOKUP(locals entry)(strlit "te")=Some ret)in V;rewrite M in V;injection V as<-.
apply YK1 in End;subst last;exists m;split;[exact Hp|split;[reflexivity|]].
assert(Ce:code entry=Yi)by exact(eq_trans(evaluate_code_invariant _ _ _ _ B)C).
unfold lookup_code in L2;rewrite Ce,YWj in L2;destruct(_&&_)%bool in L2;[injection L2 as BP LS RT;subst p ls2 rt2|discriminate L2].
intros Room cell Low;lazymatch type of Clear with evaluate(_,?st)=_=>pose proof(YbRz st z m 200 _ eq_refl eq_refl ltac:(reflexivity)Room Clear)as Keep end.
change(memory z cell=memory s cell);rewrite Keep by(left;exact Low);change(memory u cell=memory s cell);rewrite Mem;reflexivity.
Qed.

Import QaRF.
Local Definition ctor(env:bool):=(if env then Yh guestFn_te_new else Yh guestFn_msg_new).
End QDZ.

Module Q5k.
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

Import Q0E QxG Q2V QIX Q2F Qjx QgP Qjc Q3Z QKe Q3P Q5A QyE Q5B Q6N QLe Q1F Ql1 QZc QY7.
Import alignment.
Import Qlp QaCM QmX Qlj QaC6 Q4J QaBC Q2O QaCQ Q5N QJn QaBs Q5C QfK QBa Q2V QkV Qbc QjO QaEf Qc0.
Lemma YPP {F} (s t:state 64 F)buf ret:
code s=Yi ->FLOOKUP(globals s)(strlit "sk_buf")=Some(ValWord buf) ->w2n buf+52<=dimword 64 ->
evaluate(Yh guestFn_sk_make,s)=(Some(panSem.Return ret),t) ->
ret=ValWord buf.
Proof.
intros C Buf Fit E.
pose proof(globals_check_sound _ YAF(Yh guestFn_sk_make)eq_refl s t _ C E)as G.
change(evaluate(Seq Yabf(Seq Yabg Yabh),s)=(Some(panSem.Return ret),t))in E.
destruct(Ydq _ _ _ _ _(Ymh Yabf eq_refl)E)as(u&One&Tail).
destruct(Ydq _ _ _ _ _(Ymh Yabg eq_refl)Tail)as(v&Two&End).
assert(Cu:code u=Yi)by exact(eq_trans(evaluate_code_invariant _ _ _ _ One)C).
assert(Gu:globals u=globals s)by exact(globals_check_sound _ YAF Yabf eq_refl _ _ _ C One).
assert(Gv:globals v=globals u)by exact(globals_check_sound _ YAF Yabg eq_refl _ _ _ Cu Two).
unfold Yabh in End;rewrite evaluate_eqn in End;cbn[evaluate_body eval]in End;rewrite Gv,Gu,Buf in End;destruct(_<=?_)in End;[injection End as<- _;reflexivity|discriminate End].
Qed.
End Q5k.

Module Q8e.
Import Qar QaV Qgo Qai QfD QZ Qg5 QgX.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ Qaf QaN Qeq Qah QcG Qe0 Qfh QcU Qdu QbO Qbv QdN QU QaS Qdx QcY ProtectedGlobal Qby Qco Qax.
Open Scope N_scope.

Import Parameters.
Import Qa9 Qbk Qf2 QbE QbH QfC Qay Qam Qa1 Qag Qak QQ Qaa QbC QaT Qdb Qfs Qf1 Qdi QeB Qbx QaY QG Qa7 Qad Qae Qao QbN.
Import SourceSemantics.
Import Qab Qaj QcT Qey Qbd QbQ Qd2 QaQ QaH Qdp QZ Qbl QG Qc6 QdS QeK QcC.
Local Opaque guestAst Yi.
Import Qek.
Import lemmas.
Import Qau QY QU Qaw Qak QZ Qdm Qc8 QcE Qfz QaT Qbk QeL QbE Qfq Qf6 QdR Qf9 Qbl Qab Qam QcS Qag Qg8 Qgi Qg2 Qgc Qhe QfX Qhg QgW Qhi Qhb QgY Qhj Qha Qgz QgJ QeU QfS QgQ Qan Qhp Qhr QaM Qhf Qhn Qcq QhC Qhx Qhy Qge QaB QhD Qht QcQ Qg4 QdJ Qay QhG Qho Qg3 QgR QgU Qbr Qch Qea QbC Qfg Qav Qah QhJ Qb0 QeD Qhk Qgt QbV QhW Qb5 QhO Qd6 Qhc QhS Qg9 QhU QhX QhM QeQ Qfr Qcr QhK Qdw Qdq Qev Qac Qaz Qfx Qfe Qbb Qas Qca QeR Qes Qf3 QaC QbA QaW Qdc Qdz Qa5 QfL QhZ Qb2 Qaq.
Import alignment.
Import Qcl Qbs QfZ Qeb Qbt Qb1 Qgm QcF QiM QgG Qaz.
Import alignment.
Lemma Yd7l {F}(s t:state 64 F)bs pl rows n bo arr tx log builder:
mapped s ->YaZ s bs pl rows n bo arr tx log builder ->
let addr:=YE bs in w2n addr+64<=dimword 64 ->Ya s(strlit "k")addr ->evaluate(YdX 40 "k",s)=(None,t) ->
YaZ t bs pl rows n bo arr tx log builder/\
forall b len a,Ydi(Ybq bs pl rows n log bo arr builder tx)tx b len ->YB b len a ->memory t a=memory s a.
Proof.
intros M G addr FitKey Addr Run;pose proof G as(hp&old&fresh&H&Al&End&BsFit&TxFit&Bs&Ts&Block&Tx&Unique&Gr&Bounds).
set(row:=Build_record_table 40 52 56 8).
assert(Member:List.In row tx_rows)by(unfold row,tx_rows;cbn[List.In];tauto).
destruct(Ybl s tx tx_rows fresh row Tx Member)as(pre&item&post&_& (Slot&_)).
destruct(Yk9 s t 40 "k" tx(Yx item)addr(proj1 M)Ts Slot Addr Run)
as(en&fin&rv&T&K&V&Entry&Body&Exit).
assert(Ge:YaZ en bs pl rows n bo arr tx log builder)
by(change(YaZ(Yl en)bs pl rows n bo arr tx log builder);rewrite Entry;exact G).
assert(Se:Yj en tx(record_offset row)=Word(Yx item))
by(change(Yj(Yl en)tx(record_offset row)=Word(Yx item));rewrite Entry;exact(proj2 Slot)).
assert(Me:mapped en)by(change(mapped(Yl en));rewrite Entry;exact M).
assert(Fit:w2n bs+80<=dimword 64)by(pose proof(w2n_lt tx);lia).
assert(Covered:forall a,Ycy addr(record_key_size row)a ->exists b len,Ydi(Ybq bs pl rows n log bo arr builder tx)tx b len/\YB b len a).
{ intros cell(j&J& ->);change(j<52)in J;exists addr,64;split;[apply active_key_region|].
unfold YB;rewrite(Yns addr 52 j ltac:(lia)J).
assert(A:aligned 3 addr)by(apply aligned_align);apply aligned_w2n in A;change(w2n addr mod 8=0)in A.
pose proof(N.div_mod(w2n addr)8 ltac:(discriminate));lia. }
destruct(Yd0N en fin bs pl rows n bo arr tx log builder row(Yx item)addr(n2w 1)rv Ge Member Se Me T K V
ltac:(change(w2n addr+52<=dimword 64);lia)Covered Body)as(Done&Words).
split;[change(YaZ(Yl t)bs pl rows n bo arr tx log builder);rewrite Exit;exact Done|].
intros b len a O C;change(memory(Yl t)a=memory(Yl s)a);rewrite Exit,<-Entry;exact(Words b len a O C).
Qed.
End Q8e.

Module QAI.
Import Qar.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import QN QT QJ QG QQ Qeb QbQ QaQ QcC QeT Qad Qae Qac QaH QU Qaq Qfj QZ QY.
Open Scope N_scope.
Local Opaque evaluate Yi.

Import Qdp QfK Qgf Qgb Qg0 Qi9 QBI Qdz QdM QcN Qgj Qc6 QaG Qqr QpF Qlt Qdj QfB.
Import lemmas.
Import Qbo QaB Qfl Qaw QvH Qlt.
Import panLang.
Import Qno Qfj Qb2 Qah Qve.
Import Parameters.
Import alignment.
Import Qfk QaY QiB Qcw QzI Qdn QaW.
Local Abbreviation code_row:=(Build_record_table 40 52 56 8).
Import QeK Qaq Qgb Qbf Qam Q0d QLu Qbg Qag Qaf Qab QdI Qu0 QcI QbD QgB.
Local Abbreviation getcode:=(Yh guestFn_get_code).
Import QMt QkZ Qbc Q85 QP4 QDZ Qvp Q5k QgK QgG Q8e Qb1 Qaz.
Lemma active_same_data {F}(s t:state 64 F)bs pl rows n bo arr tx log builder:
YaZ s bs pl rows n bo arr tx log builder ->
Yy t=Yy s ->memaddrs t=memaddrs s ->be t=be s ->
YaZ t bs pl rows n bo arr tx log builder.
Proof.
intros G Data Dom Byte;pose proof G as(hp&old&fresh&Ptr&Al&Hi&_).
pose proof(f_equal snd Data:globals t=globals s)as Gl.
apply(Yd4p s t bs pl rows n bo arr tx log builder hp hp);try assumption;try lia;try now rewrite Gl.
- unfold Yo;rewrite Gl;exact Ptr.
- intros;now rewrite(f_equal fst Data:memory t=memory s).
Qed.
Import Qek Qaq Qbs.
Theorem Yd7m {F}(s t:state 64 F)bs pl rows n bo arr tx log builder ret:
let buf:=YE bs in mapped s ->YaZ s bs pl rows n bo arr tx log builder ->
FLOOKUP(globals s)(strlit "sk_buf")=Some(ValWord buf) ->w2n bs+80<=w2n buf ->w2n buf+64<=w2n tx ->
evaluate(getcode,s)=(Some(panSem.Return ret),t) ->YaZ t bs pl rows n bo arr tx log builder/\ Qek.older_words s t bs.
Proof.
intros buf M G Buf Lo Floor Run.
pose proof(proj1(evaluate_invariants _ _ _ _ Run))as Dom.
pose proof(proj1(proj2(proj2(evaluate_invariants _ _ _ _ Run))))as Byte.
destruct(YNO _(YbQ 8)_ _ _(proj1 get_code_read_prefix)s t ret(proj1 M)Run)
as[Data|(en&last&At&Body&Before&Final)].
- split;[exact(active_same_data s t bs pl rows n bo arr tx log builder G Data Dom Byte)|].
intros addr _ _;now rewrite(f_equal fst Data:memory t=memory s).
- pose proof(path_mapped _ _ _ _ M At)as Me.
assert(De:memaddrs en=memaddrs s)by(rewrite(proj2 Me);exact(eq_sym(proj2 M))).
assert(Be:be en=be s).
{ clear -At;induction At;[reflexivity|];rewrite<-IHAt;destruct H;try reflexivity;try match goal with E:evaluate(_,_) = (_,_) |- _=>exact(proj1(proj2(proj2(evaluate_invariants _ _ _ _ E))))end. }
pose proof(active_same_data s en bs pl rows n bo arr tx log builder G Before De Be)as Ge0.
rewrite(proj1 code_insert_suffix)in Body.
destruct(Ya8 _ _ _ _ _ _ _ _ Body)as(vs&b&ls&rt&val&z&last' &A&L&Make&Tail&Close).
destruct(Ye9 val(Yo1 _ _ _ _ _ _ _ _ _ _ _ _ _ Body A L Make))as[key ->].
assert(Fn:FLOOKUP Yi(strlit "sk_make")=Some([(strlit "addr",One);(strlit "key",One)],(Yh guestFn_sk_make,One)))by(vm_compute;reflexivity).
pose proof(Yai _ _ _ _ _ _ _ _ _(proj1 Me)Fn L)as ->.
pose proof(f_equal snd Before:globals en=globals s)as Ge.
lazymatch type of Make with evaluate(_,?entry)=_=>
assert(Sk:FLOOKUP(globals entry)(strlit "sk_buf")=Some(ValWord buf))by(change(FLOOKUP(globals en)(strlit "sk_buf")=Some(ValWord buf));rewrite Ge;exact Buf);
pose proof(YPP entry z buf(ValWord key)(proj1 Me)Sk ltac:(pose proof(w2n_lt tx);lia)Make)as Id;assert(EqualKey:key=buf)by(now injection Id);
destruct(Yjp entry z buf(ValWord key)(proj1 Me)Sk ltac:(pose proof(w2n_lt tx);lia)Make)as(Gz&Around);
pose proof(Y4r entry z bs pl rows n bo arr tx log builder Ge0 Lo Floor Gz(proj1(evaluate_invariants _ _ _ _ Make)) (proj1(proj2(proj2(evaluate_invariants _ _ _ _ Make))))Around)as Gz0 end.
lazymatch type of Tail with evaluate(_,?bound)=_=>set(u:=bound)in*end.
destruct(YaD(YdX 40 "k")_ _ _ _ eq_refl Tail)as(mid&Write&Last).
assert(Mu:mapped u)by exact(YQ _ _ _ _ Make Me).
assert(Key:Ya u(strlit "k")buf)by(rewrite<-EqualKey;unfold u;apply YaS).
destruct(Yd7l u mid bs pl rows n bo arr tx log builder Mu Gz0 ltac:(change(w2n buf+64<=dimword 64);pose proof(w2n_lt tx);lia)Key Write)as(Gm&KeepMark).
pose proof(YQ _ _ _ _ Write Mu)as Mm;pose proof(YQ _ _ _ _ Run M)as Mt.
pose proof(Ydk _(YbQ 8)YId(proj2 code_insert_suffix)_ _ _(proj1 Mm)Last)as LastData.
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

Theorem Yd7n {F}(s t:state 64 F)bs pl rows n bo arr tx log builder ret:
let buf:=YE bs in mapped s ->YaZ s bs pl rows n bo arr tx log builder ->
FLOOKUP(globals s)(strlit "sk_buf")=Some(ValWord buf) ->w2n bs+80<=w2n buf ->w2n buf+64<=w2n tx ->
evaluate(getcode,s)=(Some(panSem.Return ret),t) ->YaZ t bs pl rows n bo arr tx log builder.
Proof.
intros buf M G Buf Lo Floor Run.
exact(proj1(Yd7m s t bs pl rows n bo arr tx log builder ret M G Buf Lo Floor Run)).
Qed.
End QAI.

Module Qabn.
Import QaA QCb Qbp Qaz QaV Qgo Qai QfD QZ Qg5 QgX.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ Qaf QaN Qeq Qah QcG Qe0 Qfh QcU Qdu QbO Qbv QdN QU QaS Qdx QcY ProtectedGlobal Qby Qco Qax.
Open Scope N_scope.

Import Parameters.
Import Qa9 Qbk Qf2 QbE QbH QfC Qay Qam Qa1 Qag Qak QQ Qaa QbC QaT Qdb Qfs Qf1 Qdi QeB Qbx QaY QG Qa7 Qad Qae Qao QbN.
Import SourceSemantics.
Import Qab Qaj QcT Qey Qbd QbQ Qd2 QaQ QaH Qdp QZ Qbl QG Qc6 QdS QeK QcC.
Local Opaque guestAst Yi.
Import Qek.
Import lemmas.
Import Qau QY QU Qaw Qak QZ Qdm Qc8 QcE Qfz QaT Qbk QeL QbE Qfq Qf6 QdR Qf9 Qbl Qab Qam QcS Qag Qg8 Qgi Qg2 Qgc Qhe QfX Qhg QgW Qhi Qhb QgY Qhj Qha Qgz QgJ QeU QfS QgQ Qan Qhp Qhr QaM Qhf Qhn Qcq QhC Qhx Qhy Qge QaB QhD Qht QcQ Qg4 QdJ Qay QhG Qho Qg3 QgR QgU Qbr Qch Qea QbC Qfg Qav Qah QhJ Qb0 QeD Qhk Qgt QbV QhW Qb5 QhO Qd6 Qhc QhS Qg9 QhU QhX QhM QeQ Qfr Qcr QhK Qdw Qdq Qev Qac Qaz Qfx Qfe Qbb Qas Qca QeR Qes Qf3 QaC QbA QaW Qdc Qdz Qa5 QfL QhZ Qb2 Qaq.
Import alignment.
Import Qcl Qbs QfZ Qeb Qbt Qb1 Qgm QcF QiM QgB QbD QLA Qn4 QiB QpH QpM QF0 Qbo Qu0 Qxj Qcw QdS Q5V Q5O QgK Qx1 Q6t Qv2 QQd QKQ QOf QPd QAI Qca Qdn Qdi Qa8.
Theorem Yd7o input ctxt s0 k sys fin lower bs pl rows n bo arr ret:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start(Yh guestFn_process_unchecked_system_transaction)sys ->
YD QG.entry_call start lower ->YC QG.entry_call start lower ->lower<=clock fin ->
evaluate(Yh guestFn_process_unchecked_system_transaction,sys)=(Some(panSem.Return ret),fin) ->
sourceBase<=w2n bs ->FLOOKUP(globals sys)(strlit "bs")=Some(ValWord bs) ->YFt sys bs pl rows n bo arr ->
w2n YG<=w2n bs ->
w2n bs+80<=w2n(YE bs) ->
exists wrapper last msg tx log builder,reached(Yh guestFn_process_unchecked_system_transaction)sys Yhe wrapper/\
evaluate(Yhe,wrapper)=(Some(panSem.Return ret),last) /\Yl fin=Yl last/\clock fin=clock last/\
Ya wrapper(strlit "m")msg/\(Yaj bs tx/\w2n YG<=w2n bs) /\YaZ wrapper bs pl rows n bo arr tx log builder/\exists fence first,YcV wrapper bs pl rows n bo arr tx log builder msg fence first.
Proof.
intros D start At U P Cut Run Base Bs Init Floor Lo.
destruct(Yd7f input ctxt s0 k sys fin lower bs pl rows n bo arr ret D At U P Cut Run Base Bs Init Floor)
as(lookup&codefin&cv&target&tx&log&builder&CodeAt&Code&Key&End&Low&High&Group&ready&extlast&Ready&Frame&Ext&Exit&Time).
destruct(Ymz input ctxt s0 k sys _ lookup D At CodeAt)as(owner&B&Buf).
pose proof Group as(h&old&fresh&_&_&_&_&_&BG&_);rewrite BG in B;injection B as<-.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YR guestAst _ s0 D)]).
pose proof(path_mapped _ _ _ _ M At)as Ms;pose proof(path_mapped _ _ _ _ Ms Ready)as Mr.
pose proof(Yd7n lookup codefin bs pl rows n bo arr tx log builder cv(path_mapped _ _ _ _ Ms CodeAt)Group Buf Lo End Code)as Fin.
assert(Gr:YaZ ready bs pl rows n bo arr tx log builder)by(change(YaZ(Yl ready)bs pl rows n bo arr tx log builder);rewrite Frame;exact Fin).
destruct(Yd7g YF9 Yla Yhe ready extlast ret returning_system_constructor_path Ext)
as(wrapper&last&Route&Wrap&Frames&Times).
pose proof(YdO _ _ _ _ _ Route)as From.
pose proof(Yn _ _ _ _ _ _ Ready From)as W;pose proof(path_mapped _ _ _ _ Ms W)as Mw.
pose proof Gr as(hp&o&f&Ptr&Al&Hi&_).
destruct(Y0T sys ready wrapper hp Ms Mr Ptr Hi Ready Route)
as(msg&Name&LowMsg& (next&Hn&Span) &Keep).
pose proof(Yd7k start wrapper next M(Yae _ _ _ D) (Yn _ _ _ _ _ _ At W)Hn)as Aln.
pose proof(YaO _ _ _ _ W)as T;rewrite Run,Wrap in T;cbn[snd]in T.
pose proof(evaluate_clock _ _ _ _ Wrap)as Tw.
destruct(YczO input ctxt s0 k wrapper msg lower D(Yn _ _ _ _ _ _ At W)U P ltac:(lia)Name)
as(first&ak&stop&P1&P2&BaseF&BeforeF&GapF&Cold&Storage).
pose proof(proj1 Storage)as Hs;unfold Yo in Hs;rewrite Hn in Hs;injection Hs as<-.
assert(Fr:table_heap_frame ready wrapper hp next).
{ constructor;try assumption;try lia.
- exact(YHs _ _ _ _ _ _ _(proj1 Mr)(proj1 system_constructor_keys)Route).
- exact(YHs _ _ _ _ _ _ _(proj1 Mr)(proj2 system_constructor_keys)Route).
- now rewrite(proj2 Mw),(proj2 Mr).
- clear -From;induction From;[reflexivity|];rewrite<-IHFrom;destruct H;try reflexivity;try match goal with E:evaluate(_,_) = (_,_) |- _=>exact(proj1(proj2(proj2(evaluate_invariants _ _ _ _ E))))end.
}

exists wrapper,last,msg,tx,log,builder;split;[exact W|split;[exact Wrap|split;[now rewrite Exit|split;[lia|split;[exact Name|]]]]].
split;[exact(conj(conj Lo End)Floor)|].
split;[exact(Y49 ready wrapper bs pl rows n bo arr tx log builder hp next Gr Fr)|].
exists hp,first;destruct Fr as[_ _ _ _ Bsg Tsg Dom Byte _].
exact(YczT ready wrapper bs pl rows n bo arr tx log builder msg hp first ak next Gr Ptr LowMsg Dom Byte Keep Bsg Tsg P1 P2 BaseF BeforeF GapF Cold Storage).
Qed.
End Qabn.

Module Q5W.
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
Import QmI Qi1 Qdi Qhu Qe6.
Local Opaque YdI evaluate guestAst Yi.
Import QuJ.
Lemma Yd7p {F}(s t:state 64 F)q msg:
code s=Yi ->Ypq s msg ->follows_route YoZ Yhm s q t ->
forall a,w2n a+8<=w2n msg+176 ->memory t a=memory s a.
Proof.
intros C(hp&fp&sp&P&O&End)H cell Below;rewrite YbS6 in H.
destruct H as(p&a& [= <-] &Skip&b&v& [= <-] &Alloc&c&z& [= <-] &Clear&f&last& [= <-] &Decl&Q&T);subst q t.
inversion Skip;subst;match goal with E:evaluate(panLang.Skip,_)=(None,_) |- _=>rewrite evaluate_eqn in E;injection E as<- end.
unfold YbS5 in Alloc;inversion Alloc;subst.
- match goal with E:QJ.entry_call _ _ _ _ _ _|- _=>destruct E as(vs&Args&L&_);injection Args as<-;
unfold lookup_code in L;rewrite C,Yew in L;destruct(_&&_)%bool in L;discriminate L end.
- match goal with Enter:QJ.entry_call _ _ _ _ _ _,Body:evaluate(_,_)=(Some(panSem.Return _),_) |- _=>
destruct Enter as(vs&A&L&_);injection A as<-;rewrite C in L;
destruct(YAw _ _ _ _(dec_clock s)_ hp fp sp _ C P O L Body)as(-> &Room&New&Order&Mem)end.
change(w2n hp+96<=w2n(Yab hp(n2w 96)))in Room.
unfold YbS4 in Clear;inversion Clear;subst.
assert(Cu:code u=Yi)by exact(eq_trans(evaluate_code_invariant _ _ _ _ H7)C).
lazymatch goal with E:evaluate(YbS2,?st)=(None,?u) |- _=>
assert(AtOut:eval st(loc "out")=Some(ValWord hp))by(unfold loc;cbn[eval set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity);
pose proof(YPd st u(loc "out")(Const(n2w 96))hp 96
Cu AtOut eq_refl ltac:(vm_compute;reflexivity)
ltac:(pose proof(w2n_lt(Yab hp(n2w 96)));lia)E)as(Loc&Glob&Clean)end.
unfold YbS3 in Decl;inversion Decl;subst;cbn[set_var set_locals memory];rewrite Clean.
+cbn[set_var set_locals memory];rewrite Mem;reflexivity.
+left;lia.
Qed.
End Q5W.

Module Qabo.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import asm.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QU Qak QaG QaK QaD QbL QaZ QfU QcX Qgs Qa6 QY.
Open Scope N_scope.
Local Opaque evaluate Yi.

Import Qaw Qay Qa7 Qc5 QmW QjW Qhu QZy QsP QaP QZK Qam Qag QcD Qbv Qzo Qe6 Qaa QaN QQ QaL QJ Qfu.
Local Opaque Ybf YdI YkP evaluate Yi guestAst.
Import Qzr QbF QcK QD9 Qa0 Qo9.
Local Opaque create_branch YCq YsT evaluate Yi.
Import QPA QaF1 QaF0 Qae QaF2 QaO QgV QG QMm QbI Qaj QgS QfW.
Import SourceSemantics Parameters.
Import alignment.
Import QcI Qac Qaf Qad Qsh Qau QaO.
Import ffi.
Import Qfk QaY Qdn Qi2 QuJ Qi1 QmI Qdi Qky QZ QEg Q5W.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import asm.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QU Qak QaG QaK QaD QbL QaZ QfU QcX Qgs Qa6 QY.
Open Scope N_scope.
Local Opaque evaluate Yi.

Import Qaw Qay Qa7 Qc5 QmW QjW Qhu QZy QsP QaP QZK Qam Qag QcD Qbv Qzo Qe6 Qaa QaN QQ QaL QJ Qfu.
Local Opaque Ybf YdI YkP evaluate Yi guestAst.
Import QT.
Local Lemma Yd7q {F} (s t:state 64 F)rv msg:
Ya s(strlit "msg")msg ->
code s=Yi ->eval s YK3=Some(ValWord(n2w 0)) ->
evaluate(YdI,s)=(Some(panSem.Return rv),t) ->
exists entry mid out frame,Ya s(strlit "out")out/\reached YdI s Ych entry/\
evaluate(Ych,entry)=(Some(panSem.Return(ValWord frame)),mid) /\
Yl entry=Yl s/\Ya entry(strlit "msg")msg.
Proof.
intros Msg C Guard E;rewrite(proj2 YqO)in E.
set(sel:=If YK3 create_branch YJt).
assert(Route:evaluate(sel,s)=evaluate(YJt,s))by(unfold sel;rewrite(evaluate_eqn(If _ _ _));cbn[evaluate_body];rewrite Guard;reflexivity).
rewrite evaluate_eqn in E;cbn[evaluate_body]in E;rewrite fix_clock_evaluate in E;fold sel in E;rewrite Route in E.
destruct(evaluate(YJt,s))as[[r|]u]eqn:Call.
{ injection E as -> ->;exfalso;exact(QcK.Yio YJt eq_refl _ _ _ Call). }
destruct(Yq6 _ _ _ _ _ Call)as(vs&p&ls&rt&ret&mid&Args&Look&Exec& ->).
assert(D:FLOOKUP Yi(strlit "process_message")=Some([(strlit "msg",One)],(Ych,One)))by(vm_compute;reflexivity).
pose proof(Yai _ _ _ _ _ _ _ _ _ C D Look)as ->.
assert(Clock:clock s<>0)by(intro Z;unfold YJt in Call;rewrite evaluate_eqn in Call;cbn[evaluate_body]in Call;rewrite Args,Look,Z in Call;discriminate Call).
set(entry:=set_locals ls(dec_clock s))in*;set(post:=set_var(strlit "frame")ret(set_locals(locals s)mid))in*.
destruct(YbCs post t rv E)as(out&frame&Out&Frame).
assert(Ret:ret=ValWord frame)by(unfold post,Ya in Frame;cbn[set_var set_locals locals]in Frame;rewrite FLOOKUP_UPDATE in Frame;injection Frame as Eq;exact Eq).
subst ret.
assert(Reach:reached YdI s Ych entry).
{ rewrite(proj2 YqO);eapply reached_child;[eapply reached_child;[eapply reached_child;[apply reached_root|apply seq_left_run]|exact(branch_run _ _ _ _ _ Guard)]|].
eapply(called_run _ _ _ _ Ych ls rt);exists vs;auto. }
exists entry,mid,out,frame;split;[exact Out|split;[exact Reach|split;[exact Exec|]]].
split;[reflexivity|].
cbn[extra.OPT_MMAP eval]in Args;rewrite Msg in Args;injection Args as<-.
unfold lookup_code in Look;rewrite C,D in Look;destruct(_&&_)%bool in Look;[injection Look as Ls _;unfold entry;rewrite<-Ls;reflexivity|discriminate Look].
Qed.
Import Qav Qab QrA QSU QaQ QbQ QaRY QaH Qdp.


Import Q0t QbO Qpy Qpx QbH Qai QaM Qau QJ7 QNE Qmb.
End Qabo.

Module Q7P.
Import Qbp Qmb.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import asm.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QU Qak QaG QaK QaD QbL QaZ QfU QcX Qgs Qa6 QY.
Open Scope N_scope.
Local Opaque evaluate Yi.

Import Qaw Qay Qa7 Qc5 QmW QjW Qhu QZy QsP QaP QZK Qam Qag QcD Qbv Qzo Qe6 Qaa QaN QQ QaL QJ Qfu.
Local Opaque Ybf YdI YkP evaluate Yi guestAst.
Import Qzr QbF QcK QD9 Qa0 Qo9.
Local Opaque create_branch YCq YsT evaluate Yi.
Import QPA QaF1 QaF0 Qae QaF2 QaO QgV QG QMm QbI Qaj QgS QfW.
Import SourceSemantics Parameters.
Import alignment.
Import QcI Qac Qaf Qad Qsh Qau QaO.
Import ffi.
Import Qfk QaY Qdn Qi2 QuJ Qi1 QmI Qdi Qky QZ QEg Q5W.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import asm.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QU Qak QaG QaK QaD QbL QaZ QfU QcX Qgs Qa6 QY.
Open Scope N_scope.
Local Opaque evaluate Yi.

Import Qaw Qay Qa7 Qc5 QmW QjW Qhu QZy QsP QaP QZK Qam Qag QcD Qbv Qzo Qe6 Qaa QaN QQ QaL QJ Qfu.
Local Opaque Ybf YdI YkP evaluate Yi guestAst.
Import QT QgK Qb1 QKQ.
Example wrapper_allocation_keys:tail_key_check(strlit "bs")5 YoZ Yhm=true/\tail_key_check(strlit "ts")5 YoZ Yhm=true.
Proof. vm_compute;split;reflexivity. Qed.
Import Qabo QrA Qab Qav.
Lemma Yd7r {F}(s t:state 64 F)msg ptr te bs pl rows n bo arr tx log builder out:
mapped s ->Ya s(strlit "msg")msg ->Ypq s msg ->Yj s msg 24=panSem.Word ptr ->sourceBase<=w2n ptr ->
YgX s msg te ->YaZ s bs pl rows n bo arr tx log builder ->evaluate(Ybf,s)=(Some(panSem.Return(ValWord out)),t) ->
exists en mid frame,reached Ybf s Ych en/\evaluate(Ych,en)=(Some(panSem.Return(ValWord frame)),mid) /\
Ya en(strlit "msg")msg/\YgX en msg te/\YaZ en bs pl rows n bo arr tx log builder/\exists hp stop,table_heap_frame s en hp stop.
Proof.
intros M Msg Region Cell Bound Empty G Run;pose proof(proj1 M)as C.
destruct(YgF _ _ _ _(proj1 YqO)_ _ _ _ _(reached_root Ybf s)Run)as(route&last&Path&Visit&_&R).
pose proof(Y4E _ _ _ _ _ Path)as Steps;change(follows_route YoZ Yhm s YdI route)in Steps.
destruct(YQK s route YdI msg ptr C Msg Region Cell Steps)as(_&Arg&Read&base&Out&Fit).
destruct(Qabo.Yd7q route last _ msg Arg(YP _ _ C _ _ Visit) (Yd0T route last msg ptr _ Arg Read Bound R)R)
as(en&mid&base' &frame&Out' &Sub&Call&Frame&In).
pose proof(Yn _ _ _ _ _ _ Visit Sub)as RR.
destruct Region as(hp&fp&sp&P&O&End).
pose proof G as(h&old&fresh&H&Al&Hi&_);pose proof(proj1 P)as Hp;unfold Yo in H;rewrite Hp in H;injection H as<-.
destruct(YLG s route YdI hp fp sp C P O Steps)as(Ptrs&Order&Span&Keep).
set(stop:=Yab hp(n2w 96))in*.
pose proof(path_mapped _ _ _ _ M Visit)as Mr.
assert(Gr:table_heap_frame s route hp stop).
{ constructor;[exact(proj1 P)|exact(proj1 Ptrs)|..].
- destruct Order as(_&_&_&_&_&Aln&_);exact Aln.
- change(w2n hp<=w2n stop<=scratchStart);destruct Order as(_&HiStop&_);lia.
- exact(YHs _ _ _ _ _ _ _ C(proj1 wrapper_allocation_keys)Steps).
- exact(YHs _ _ _ _ _ _ _ C(proj2 wrapper_allocation_keys)Steps).
- now rewrite(proj2 Mr),(proj2 M).
- clear -Visit;induction Visit;[reflexivity|];rewrite<-IHVisit;destruct H;try reflexivity;try match goal with E:evaluate(_,_) = (_,_) |- _=>exact(proj1(proj2(proj2(evaluate_invariants _ _ _ _ E))))end.
- exact Keep. }
exists en,mid,frame;split;[exact RR|split;[exact Call|split;[exact In|]]].
split.
- destruct Empty as(Sz&Gap&Link&Zero);split;[exact Sz|split;[exact Gap|]].
assert(W:forall a,w2n a+8<=w2n hp ->memory en a=memory s a)by(intros a B;change(memory(Yl en)a=memory s a);rewrite Frame;exact(Keep a B)).
split;unfold Yj in*;rewrite W;first[assumption|rewrite Yq by(pose proof(w2n_lt hp);lia);lia].
- assert(Ge:table_heap_frame s en hp stop)by(exact(Yd4r s route en hp stop Frame Gr)).
split;[exact(Y49 s en bs pl rows n bo arr tx log builder hp stop G Ge)|exists hp,stop;exact Ge].
Qed.
End Q7P.

Module Qxz.
Import Base Classical.
Import string.
Import words.
Import finite_map.
Import mlstring.
Import panLang.
Import panSem panProps.
Import QN QU QJ Qaf QG QbE QmA QbH QDm QaD0 QYB Qky QY QDC QaNa QbO Qe0 Qbv QaP Qam.
Import Parameters.
Import QN QQ QU QJ Qaf Qao Qcs QcY Qdx Ql3 Qax Qq2 Qft Qeq Qfh Qe0 Qbv QdN Qdu QzJ QDm QEd QDC QmA QbH Qai QG QY Qab QaDk QbO QaD0 Qky QaP QaNa QaNc QaNb.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import Qac Qdn QY8 QbD QZ.
Import extra.
Example actual_system_out_bind:YbfG=Yhe/\YbfG=DecCall(strlit "out")One(strlit "process_message_call")[Var Local(strlit "m")]YbfF.
Proof. split;reflexivity. Qed.
End Qxz.

Module Qabp.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ Qaf QaN Qeq Qah QcG Qe0 Qfh QcU Qdu QbO Qbv QdN QU QaS Qdx QcY ProtectedGlobal Qby Qco Qax.
Open Scope N_scope.

Import Parameters.
Import Qa9 Qbk Qf2 QbE QbH QfC Qay Qam Qa1 Qag Qak QQ Qaa QbC QaT Qdb Qfs Qf1 Qdi QeB Qbx QaY QG Qa7 Qad Qae Qao QbN.
Import SourceSemantics.
Import Qab Qaj QcT Qey Qbd QbQ Qd2 QaQ QaH Qdp QZ Qbl QG Qc6 QdS QeK QcC.
Local Opaque guestAst Yi.
Import Qek.
Import lemmas.
Import Qau QY QU Qaw Qak QZ Qan Qc8 QcE Qx8 Qjp QdJ Qdm QaT QeL QbE QaB Qxt QwX QpM QqF Qq2 Qfs Qbk Qnd.
Local Opaque functions keeps_key Qah.entry_ok YDY forallb.
Import QQl QcB Qjb Qh8 Qaz QF0 QxE QrW QcE QaNS Qbx QiB Qdi Qdn Qi2 Qnd Qai.
Theorem Yd7s input ctxt s0 k call msg lower:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start Yhe call ->Ya call(strlit "m")msg ->lower<=clock call ->
YD QG.entry_call start lower ->YC QG.entry_call start lower ->
exists target bs,Yj call msg 24=panSem.Word target/\FLOOKUP(globals call)(strlit "bs")=Some(ValWord bs) /\w2n target+24<=w2n bs.
Proof.
intros D start Site Msg Cut U P.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YR guestAst _ s0 D)]).
destruct(YcQy start call(proj1 M)Site)as(sys&mid&ex&ef&target&ev&mark&after&Root&Route&_&_&_&Target&_).
destruct(Y7h input ctxt s0 k sys target D Root Target)as(bs&B&Old).
destruct(YcRW start call msg lower M(Yae _ _ _ D)Site U P Cut Msg)as(p&Name&_&_&Cell&_).
assert(T:Ya call(strlit "target")target)by(unfold Ya;rewrite(Yl6 _ _ _ _(strlit "target")_ _ system_prefix_to_out ltac:(vm_compute;reflexivity) (YP _ _(proj1 M)_ _ Root)Route);exact Target).
unfold Ya in Name,T;rewrite T in Name;injection Name as<-.
exists target,bs;split;[exact Cell|split;[|exact Old]].
rewrite(proj2(Yak _ _(proj1 Qnd.block_pointer_after_init)_ _ _ _(YP _ _(proj1 M)_ _ Root) (eq_refl:keeps_key(strlit "bs")Ydj(Yh guestFn_process_unchecked_system_transaction)=true) (YdO _ _ _ _ _ Route)));exact B.
Qed.
End Qabp.

Module QBA.
Import QaA Qbp Qbf QaL QcI Qaz QaV Qgo Qai QfD QZ Qg5 QgX.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ Qaf QaN Qeq Qah QcG Qe0 Qfh QcU Qdu QbO Qbv QdN QU QaS Qdx QcY ProtectedGlobal Qby Qco Qax.
Open Scope N_scope.

Import Parameters.
Import Qa9 Qbk Qf2 QbE QbH QfC Qay Qam Qa1 Qag Qak QQ Qaa QbC QaT Qdb Qfs Qf1 Qdi QeB Qbx QaY QG Qa7 Qad Qae Qao QbN.
Import SourceSemantics.
Import Qab Qaj QcT Qey Qbd QbQ Qd2 QaQ QaH Qdp QZ Qbl QG Qc6 QdS QeK QcC.
Local Opaque guestAst Yi.
Import Qek.
Import lemmas.
Import Qau QY QU Qaw Qak QZ Qdm Qc8 QcE Qfz QaT Qbk QeL QbE Qfq Qf6 QdR Qf9 Qbl Qab Qam QcS Qag Qg8 Qgi Qg2 Qgc Qhe QfX Qhg QgW Qhi Qhb QgY Qhj Qha Qgz QgJ QeU QfS QgQ Qan Qhp Qhr QaM Qhf Qhn Qcq QhC Qhx Qhy Qge QaB QhD Qht QcQ Qg4 QdJ Qay QhG Qho Qg3 QgR QgU Qbr Qch Qea QbC Qfg Qav Qah QhJ Qb0 QeD Qhk Qgt QbV QhW Qb5 QhO Qd6 Qhc QhS Qg9 QhU QhX QhM QeQ Qfr Qcr QhK Qdw Qdq Qev Qac Qaz Qfx Qfe Qbb Qas Qca QeR Qes Qf3 QaC QbA QaW Qdc Qdz Qa5 QfL QhZ Qb2 Qaq.
Import alignment.
Import Qcl Qbs QfZ Qeb Qbt Qb1 Qgm QcF QiM QgB QbD QLA Qn4 QiB QpH QpM QF0 Qbo Qu0 Qxj Qcw QdS Q5V Q5O QgK Qx1 Q6t Qv2 QQd QKQ QOf QPd QAI Qca Qdn Qdi Qmb QJ7 Qabn Q7P Qxz QbO Qpx Qzo Qbv Qe0 Qabp QaNS QTh QTk QT1 Q41.
Definition YfV {F}(s:state 64 F)(msg bs:word 64):=
exists ptr,sourceBase<=w2n ptr/\w2n ptr+24<=w2n bs/\Yj s msg 24=Word ptr/\Yj s msg 32=Word ptr/\
Yj s msg 104=Word ptr/\Yj s msg 136=Word(n2w 0) /\forall j,7<=j<=10 ->Yj s msg(8*j)=Word(n2w 0).
Lemma YEu {F}(s:state 64 F)msg bs:YfV s msg bs ->Yd3n s msg.
Proof. intros(ptr&L&_&V&R&_&_&Z);split;[exists ptr;auto|exact Z]. Qed.
Lemma Y0h {F}(s t:state 64 F)msg bs hp stop:
YfV s msg bs ->table_heap_frame s t hp stop ->w2n msg+176<=w2n hp ->YfV t msg bs.
Proof.
intros(ptr&L&End&V&R&Code&Flag&Z)[_ _ _ _ _ _ _ _ Keep]Fit.
exists ptr;split;[exact L|split;[exact End|]];unfold Yj in*.
assert(K:forall off,off+8<=176 ->memory t(msg+n2w off)%w=memory s(msg+n2w off)%w).
{ intros off Small;apply Keep;rewrite Yq by(pose proof(w2n_lt hp);lia);lia. }
split;[rewrite K by lia;exact V|split;[rewrite K by lia;exact R|split;[rewrite K by lia;exact Code|split;[rewrite K by lia;exact Flag|intros j J;rewrite K by lia;exact(Z j J)]]]].
Qed.
Lemma YOx {F}(s t:state 64 F)bs pl rows n bo arr tx log builder msg fence first hp stop:
YcV s bs pl rows n bo arr tx log builder msg fence first ->table_heap_frame s t hp stop ->w2n msg+176<=w2n hp.
Proof.
intros(h&old&fresh&warm&H&_&_&_&_&_&Top&Limit&_) [P _ _ _ _ _ _ _ _].
unfold Yo in H;rewrite P in H;injection H as<-;lia.
Qed.
Theorem Yd7t input ctxt s0 k wrapper msg lower bs:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start Yhe wrapper ->YD QG.entry_call start lower ->
YC QG.entry_call start lower ->lower<=clock wrapper ->Ya wrapper(strlit "m")msg ->
FLOOKUP(globals wrapper)(strlit "bs")=Some(ValWord bs) ->YfV wrapper msg bs.
Proof.
intros D start At U P Time Msg Bs;assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YR guestAst _ s0 D)]).
destruct(YcRW start wrapper msg lower M(Yae _ _ _ D)At U P Time Msg)as(ptr&Target&L&_&V&Rec).
destruct(Yd7s input ctxt s0 k wrapper msg lower D At Msg Time U P)as(v&base&Q&B&End).
rewrite V in Q;injection Q as<-;rewrite Bs in B;injection B as<-.
exists ptr;split;[exact L|split;[exact End|split;[exact V|split;[exact Rec|split;[exact(YcbL start wrapper msg ptr lower M(Yae _ _ _ D)At U P Time Msg Target)|split;[exact(YcSJ input ctxt s0 k wrapper msg lower D At U P Time Msg)|]]]]]].
intros j J;exact(Yd3m input ctxt s0 k wrapper msg lower j J D At U P Time Msg).
Qed.
End QBA.

Module Qabq.
Import QaV Qgo Qai QfD QZ Qg5 QgX.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ Qaf QaN Qeq Qah QcG Qe0 Qfh QcU Qdu QbO Qbv QdN QU QaS Qdx QcY ProtectedGlobal Qby Qco Qax.
Open Scope N_scope.

Import Parameters.
Import Qa9 Qbk Qf2 QbE QbH QfC Qay Qam Qa1 Qag Qak QQ Qaa QbC QaT Qdb Qfs Qf1 Qdi QeB Qbx QaY QG Qa7 Qad Qae Qao QbN.
Import SourceSemantics.
Import Qab Qaj QcT Qey Qbd QbQ Qd2 QaQ QaH Qdp QZ Qbl QG Qc6 QdS QeK QcC.
Local Opaque guestAst Yi.
Import Qek.
Import lemmas.
Import Qau QY QU Qaw Qak QZ Qdm Qc8 QcE Qfz QaT Qbk QeL QbE Qfq Qf6 QdR Qf9 Qbl Qab Qam QcS Qag Qg8 Qgi Qg2 Qgc Qhe QfX Qhg QgW Qhi Qhb QgY Qhj Qha Qgz QgJ QeU QfS QgQ Qan Qhp Qhr QaM Qhf Qhn Qcq QhC Qhx Qhy Qge QaB QhD Qht QcQ Qg4 QdJ Qay QhG Qho Qg3 QgR QgU Qbr Qch Qea QbC Qfg Qav Qah QhJ Qb0 QeD Qhk Qgt QbV QhW Qb5 QhO Qd6 Qhc QhS Qg9 QhU QhX QhM QeQ Qfr Qcr QhK Qdw Qdq Qev Qac Qaz Qfx Qfe Qbb Qas Qca QeR Qes Qf3 QaC Qbs.
Theorem Yd7u input ctxt s0 k sys lower:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start(Yh guestFn_process_unchecked_system_transaction)sys ->
lower<=clock sys ->YD QG.entry_call start lower ->YC QG.entry_call start lower ->
exists b first bo arr pl rows n bs,reached QG.entry_call start YaV b/\
reached YaV b(Yh guestFn_process_unchecked_system_transaction)first/\
Yl first=Yl b/\(first=sys \/Y2l YkN b YoU first sys) /\
YFj first bo arr(n2w 0) /\withdrawal_inputs b pl rows n bs/\w2n bs+80<=w2n(YE bs) /\YFt first bs pl rows n bo arr.
Proof.
intros D start Sys Cut U P.
destruct(YczA input ctxt s0 k sys lower D Sys Cut U P)as(b&first&hdr&bo&arr&pl&rows&n&bs&Visit&At&Frame&Which&J&W&KeyEnd&Low&Group&Builder).
pose proof(Ymz input ctxt s0 k first _ first D(Yn _ _ _ _ _ _ Visit At)(reached_root _ _))as Key.
exists b,first,bo,arr,pl,rows,n,bs;exact(conj Visit(conj At(conj Frame(conj Which(conj J(conj W(conj(proj1(proj2 Group))(YczJ b first hdr bs pl rows n bo arr Frame W Group KeyEnd Low Key J Builder)))))))).
Qed.
End Qabq.

Module Qabr.
Import Base Classical.
Import words.
Import finite_map.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import QJ QaN QaD Qaw Qac QU.
Open Scope N_scope.
Local Opaque evaluate.
Import QN QT QqE Qwe.
Lemma Yd7v {F} root(start s t:state 64 F)key sh f args q ret:
code s=Yi ->@Y83 F f ->reached root start(DecCall key sh f args q)s ->evaluate(DecCall key sh f args q,s)=(Some(Exception(strlit "EvmErr")ret),t) ->
exists vs b ls rt v mid last,extra.OPT_MMAP(eval s)args=Some vs/\lookup_code(code s)f vs=Some(b,(ls,rt)) /\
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
End Qabr.

Module Qjs.
Import Base Classical.
Import words.
Import finite_map.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import QJ QaN QaD Qaw Qac QU.
Open Scope N_scope.
Local Opaque evaluate.
Import QN QT QqE Qwe Qabr QgB QaZ Qaf.
Definition Ydt(raised:bool)(v:panSem.v 64):option(result 64):=Some(if raised then Exception(strlit "EvmErr")v else panSem.Return v).
Lemma Yd7w {F} raised root(start s t:state 64 F)key sh f args q ret:
code s=Yi ->@Y83 F f ->reached root start(DecCall key sh f args q)s ->evaluate(DecCall key sh f args q,s)=(Ydt raised ret,t) ->
exists vs b ls rt v mid last,extra.OPT_MMAP(eval s)args=Some vs/\lookup_code(code s)f vs=Some(b,(ls,rt)) /\
reached root start b(set_locals ls(dec_clock s)) /\evaluate(b,set_locals ls(dec_clock s))=(Some(panSem.Return v),mid) /\
reached root start q(set_var key v(set_locals(locals s)mid)) /\
evaluate(q,set_var key v(set_locals(locals s)mid))=(Ydt raised ret,last) /\Yl t=Yl last.
Proof. intros C Safe;destruct raised;[apply Yd7v;assumption|apply YJS]. Qed.
Lemma Yd7x {F} raised name sh e p(s t:state 64 F)value:
evaluate(Dec name sh e p,s)=(Ydt raised value,t) ->
exists v u,eval s e=Some v/\ evaluate(p,set_var name v s)=(Ydt raised value,u) /\
t=set_locals(res_var(locals u) (name,FLOOKUP(locals s)name))u.
Proof.
destruct raised;[|apply returned_decl]. cbn[Ydt];rewrite evaluate_eqn;cbn[evaluate_body]. destruct(eval s e)as[v|];[|discriminate];
destruct(bool_decide _);[|discriminate]. destruct(evaluate(p,_))as[r u]eqn:B;
intros[= -> <-];exists v,u;auto.
Qed.
Lemma Yd7y {F} raised(s t:state 64 F)g arm q ret:
(forall w,eval s g=Some(ValWord w) ->w=n2w 0) ->
evaluate(Seq(If g arm Skip)q,s)=(Ydt raised ret,t) ->evaluate(q,s)=(Ydt raised ret,t).
Proof.
all:destruct raised;cbn[Ydt];intros Zero Run;rewrite evaluate_eqn in Run;cbn[evaluate_body]in Run;rewrite fix_clock_evaluate,(evaluate_eqn(If _ _ _))in Run;cbn[evaluate_body]in Run.
all:destruct(eval s g)as[[[w]| |]|]eqn:V;try discriminate Run;specialize(Zero w eq_refl);subst w.
all:change(negb(bool_decide((n2w 0:word 64)=n2w 0)))with false in Run;rewrite(evaluate_eqn Skip)in Run;exact Run.
Qed.
Lemma Yd7z {F} raised root(start s t:state 64 F)g arm q ret:
reached root start(Seq(If g arm Skip)q)s ->(forall w,eval s g=Some(ValWord w) ->w=n2w 0) ->
evaluate(Seq(If g arm Skip)q,s)=(Ydt raised ret,t) ->reached root start q s.
Proof.
all:destruct raised;cbn[Ydt];intros At Zero Run;apply(reached_child _ _ _ _ _ _ At);apply seq_right_run.
all:rewrite evaluate_eqn in Run;cbn[evaluate_body]in Run;rewrite fix_clock_evaluate,(evaluate_eqn(If _ _ _))in Run;cbn[evaluate_body]in Run.
all:rewrite evaluate_eqn;cbn[evaluate_body];destruct(eval s g)as[[[w]| |]|]eqn:V;try discriminate Run.
all:specialize(Zero w eq_refl);subst;reflexivity.
Qed.
End Qjs.

Module Qabs.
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
Import Qow QAN Qrq QtT Qaa QI3 QI9 QQj Qby QwF Qy9 QbI Qjp Qaj Qau.
Import SourceSemantics Parameters.
Import QaEr Qt1 QJJ Qqv Qjq QaF QQ7 QdR QaBO.

Import Qjs QgB QyC Q8M.
Definition Yd80:prog 64:=Call(Some(None,None))(strlit "prepare_dispatch")[].
Definition Yd81:prog 64:=Seq Skip(panLang.Return(Const(n2w 0))).
Lemma Y6c {F}(s:state 64 F)q:evaluate(Seq Skip q,s)=evaluate(q,s).
Proof. rewrite evaluate_eqn;cbn[evaluate_body];rewrite fix_clock_evaluate,(evaluate_eqn Skip);reflexivity. Qed.
Lemma Yd82 {F}(s:state 64 F):evaluate(Yd81,s)=(Some(panSem.Return(ValWord(n2w 0))),empty_locals s).
Proof. unfold Yd81;rewrite Y6c,evaluate_eqn;reflexivity. Qed.
Lemma Yd83 {F} raised(s t:state 64 F)rv:
code s=Yi ->evaluate(Seq Yd80 Yd81,s)=(Ydt raised rv,t) ->
exists en fin v,reached(Seq Yd80 Yd81)s YaI en/\Yl en=Yl s/\
evaluate(YaI,en)=(Ydt raised v,fin) /\Yl t=Yl fin.
Proof.
intros C Run;rewrite evaluate_eqn in Run;cbn[evaluate_body]in Run;rewrite fix_clock_evaluate in Run.
assert(Fn:FLOOKUP Yi(strlit "prepare_dispatch")=Some([],(YaI,One)))by(vm_compute;reflexivity).
unfold Yd80 in Run;rewrite(evaluate_eqn(Call _ _ _))in Run;cbn[evaluate_body extra.OPT_MMAP]in Run.
assert(L:lookup_code(code s)(strlit "prepare_dispatch")([]:list(panSem.v 64))=Some(YaI,(FEMPTY,One))).
{ unfold lookup_code;rewrite C,Fn;cbn[list.LENGTH list.ZIP List.map fst snd].
assert(Distinct:list.LIST_REL(fun(arg:varname*shape)(v:panSem.v 64)=>snd arg=shape_of v)[][])by constructor.
now rewrite((proj2(bool_decide_spec _))Distinct). }
rewrite L in Run.
destruct(clock s=?0)eqn:Tick;[destruct raised;discriminate Run|];apply N.eqb_neq in Tick;rewrite fix_clock_evaluate in Run.
set(en:=set_locals FEMPTY(dec_clock s)).
assert(At:reached(Seq Yd80 Yd81)s YaI en).
{ eapply reached_child;[eapply reached_child;[apply reached_root|apply seq_left_run]|];unfold Yd80;apply called_run with(rt:=One);exists[];split;[reflexivity|split;[exact L|exact Tick]]. }
lazymatch type of Run with context[evaluate(YaI,?st)]=>change st with en in Run end.
destruct(evaluate(YaI,en))as[[r|]fin]eqn:R;[destruct r|];try(destruct raised;discriminate Run).
all:try match type of Run with context[negb ?test]=>destruct(negb test)eqn:Check;[destruct raised;discriminate Run|]end.
all:try rewrite Yd82 in Run.
all:destruct raised;cbn[Ydt]in Run;try discriminate Run;injection Run as Eq End;subst;do 3 eexists;split;[exact At|split;[reflexivity|split;[exact R|reflexivity]]].
Qed.
End Qabs.

Module Qabt.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Qac QJ QaN QcI Q57 QN QT Qdk QaL QQ Qr6 Qe3 QdQ Qag QG Qaf Qam.
Open Scope N_scope.
Local Opaque evaluate Yi.


Lemma Yd84 {F}(s t:state 64 F)ret:
code s=Yi ->evaluate(YI9,s)=(Some(panSem.Return ret),t) ->
exists en failed exn handler,Yl en=Yl s/\ reached YI9 s YaY en/\
evaluate(YaY,en)=(Some(Exception(strlit "EvmErr")exn),failed) /\
Yl handler=Yl failed/\ reached YI9 s Yj0 handler/\
evaluate(Yj0,handler)=(Some(panSem.Return ret),t).
Proof.
intros C Run;unfold YI9 in Run;rewrite evaluate_eqn in Run;cbn[evaluate_body extra.OPT_MMAP]in Run.
destruct(lookup_code _ _ _)as[[b[ls rt]]|]eqn:L;[|discriminate Run].
assert(Fn:FLOOKUP Yi(strlit "depth0_prepare")=Some([],(YaY,One)))by(vm_compute;reflexivity).
pose proof(Yai _ _ _ _ _ _ _ _ _ C Fn L)as ->.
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

Import Qi3 QaO QbX Qbu Qg7 Qa3 QY Qaa.
End Qabt.

Module QWn.
Import Qaa QaE Qat.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Qac QJ QaN QcI Q57 QN QT Qdk QaL QQ Qr6 Qe3 QdQ Qag QG Qaf Qam.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import Qabs Qjs Qdk Qfc Qabt.
Definition Yd85 {F} (raised:bool) (s finish t:state 64 F)(ret:panSem.v 64):Prop:=
if raised then exists h last,reached Yax s Yj0 h/\Yl h=Yl finish/\evaluate(Yj0,h)=(Some(panSem.Return ret),last) /\memory t=memory last
else exists post,reached Yax s prepared post/\Yy post=Yy finish/\evaluate(prepared,post)=(Some(panSem.Return ret),t).
End QWn.

Module Qnk.
Import Base Classical.
Import words.
Import string.
Import finite_map.
Import mlstring.
Import panLang.
Import Ast.
Import QN Qax Qdk.
Open Scope N_scope.

Import panSem.
Import QZz QqE Qwe QJ.
Definition Yd86:=map strlit[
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
Definition YoJ(f:funname):=existsb(fun n=>bool_decide(f=n))Yd86.
Definition Y5Q(p:prog 64):=match p with Raise tag _=>bool_decide(tag=strlit "EvmErr")|_=>false end.
Example dispatch_nonfee_closed:forallb(YaG Y5Q YoJ)(functions guestAst)=true.
Proof. vm_compute;reflexivity. Qed.
Local Opaque Yi guestAst evaluate.
Lemma YhN {F} f:YoJ f=true ->@Y83 F f.
Proof.
intros Name args p ls rt L s t err C E.
unfold lookup_code in L;destruct(FLOOKUP Yi f)as[[ps[b sh]]|]eqn:Decl;[|discriminate L].
destruct(_&&_)%bool in L;[injection L as<- _<-|discriminate L].
pose proof(Yayx Y5Q YoJ dispatch_nonfee_closed f ps b sh Decl Name)as Check.
destruct(YcCr(strlit "EvmErr")err(b,s)t E)as(label&e&u&At& -> &_).
pose proof(YaT Y5Q YoJ dispatch_nonfee_closed b s(Raise(strlit "EvmErr")e)u C Check At)as Abs;discriminate Abs.
Qed.
End Qnk.

Module Q8W.
Import Base Classical.
Import words alignment.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import Parameters.
Import QG QT QN QJ QQ QbO Qbv Qaf QU Qai QbH QmA Qky QYB QY QaO QgV QjW Qde QNo QgS QdT QY8 Qco.
Open Scope N_scope.
Local Opaque evaluate Yi.

Import finite_map.
Import panLang.
Import Qjw Qgj Qc6 Qdp Qjn Qae QZ Qad QZl Qaa Qdb.
Import SourceSemantics.
Import Qi2 QA4 QvJ QmW QaL QcI Qzo QfF Qac Qaj Qau Qap Q0t Qpx QEg Qr6 Qi1 QdQ Qfc.
Local Opaque guestAst.
Import Qab QdQ Qvn Qeh Qmb QNE QJ7 QyC Qbn QbZ QnP QbX Qao QaF Q0e Qb7 Qag Q5p Qjq QnO QaX QdG Qe3 Qdk Qac QbI Qrq Qf8 QT1 Q41 QSU QaQ QbQ QaH Qad Qav QPJ QrA QZ.
Import alignment.
Import QTh QTk QE7 Qf8 QEg Q15 Qfu.
Import lemmas.
Import asm.
Import panLang.
Import Qaab Qky QbD Qam Qbl Qax Qao Qc0 QaZ Qaw QL8 Qn4 QiB.
Local Opaque guestAst Yi evaluate.
Import QgB QaN QO8 Qac QKg Qabr Qnk.
Lemma Yd87 {F} root(start s t:state 64 F)key sh e q err:
reached root start(Dec key sh e q)s ->evaluate(Dec key sh e q,s)=(Some(Exception(strlit "EvmErr")err),t) ->
exists v u,reached root start q(set_var key v s) /\ evaluate(q,set_var key v s)=(Some(Exception(strlit "EvmErr")err),u) /\Yl t=Yl u.
Proof.
intros At E;rewrite evaluate_eqn in E;cbn[evaluate_body]in E;destruct(eval s e)as[v|]eqn:V;[|discriminate].
destruct(bool_decide _)eqn:S;[apply bool_decide_spec in S|discriminate].
destruct(evaluate(q,_))as[r u]eqn:R;injection E as -> <-;exists v,u;split;[eapply reached_child;[exact At|apply dec_run;assumption]|split;[exact R|reflexivity]].
Qed.
Theorem Yd88 {F} root(start s t:state 64 F)msg ret:
code s=Yi ->reached root start Yd46 s ->Ya s(strlit "msg")msg ->
evaluate(Yd46,s)=(Some(Exception(strlit "EvmErr")ret),t) ->
exists u z,reached root start Yfh u/\Ya u(strlit "msg")msg/\Yl u=Yl s/\evaluate(Yfh,u)=(Some(Exception(strlit "EvmErr")ret),z) /\Yl t=Yl z.
Proof.
intros C At Msg Run;rewrite code_resume_shape in At,Run.
destruct(Yd87 _ _ _ _ _ _ _ _ _ At Run)as(v&l&A&Body&Exit).
destruct(Yd87 _ _ _ _ _ _ _ _ _ A Body)as(n&l' &A' &Next&Exit').
destruct(Yd7v _ _ _ _ _ _ _ _ _ _(C:code(set_var(strlit "code_n")n(set_var(strlit "code")v s))=Yi) (YhN(strlit "get_delegated_code_address")eq_refl)A' Next)as(vs&pc&ls&rt&val&z&last&Args&Look&_&Test&Post&Tail&Final).
assert(Fn:FLOOKUP Yi(strlit "get_delegated_code_address")=Some([(strlit "code",One);(strlit "n",One)],(Yh guestFn_get_delegated_code_address,One)))by(vm_compute;reflexivity).
change(lookup_code(code s)(strlit "get_delegated_code_address")vs=Some(pc,(ls,rt)))in Look;pose proof(Yai _ _ _ _ _ _ _ _ _ C Fn Look)as ->.
lazymatch type of Tail with evaluate(_,?post)=_=>exists post,last end;split;[exact Post|split].
- unfold Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;exact Msg.
- split;[lazymatch type of Test with evaluate(_,?callee)=_=>exact(Yd49 callee _ _ C Test)end|split;[exact Tail|now rewrite Exit,Exit',Final]].
Qed.
End Q8W.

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
Import Qow QAN Qrq QtT Qaa QI3 QI9 QQj Qby QwF Qy9 QbI Qjp Qaj Qau.
Import SourceSemantics Parameters.
Import QaEr Qt1 QJJ Qqv QCk QNs QNJ Qtm QQv QaEu QaO QaEv QaEw QaF Qjq QiW QaMt Qbn.
Theorem Yd89 {F}(en s:state 64 F)ev msg addr a e dst value:
code en=Yi ->FLOOKUP(globals en)(strlit "ev")=Some(ValWord ev) ->
memaddrs en(ev+n2w 112)%w ->Yj en ev 112=panSem.Word msg ->
(forall i,List.In i[104;112;120;168] ->addr<>(msg+n2w i)%w) ->
reached YaI en(Store a e)s ->YVT(Store a e)=true ->
eval s a=Some(ValWord dst) ->eval s e=Some value ->misses_words addr dst(flatten value).
Proof.
intros C Ev D Cell Away At Mark Dest Value.
pose proof(YbR9 en s ev msg(Store a e)C Ev D Cell At Mark)as M.
destruct(YKg YVT Yn3 dispatch_writer_exclusion YaI
FEMPTY dispatch_message_shapes en s a e C ltac:(intros k sh Bad;discriminate Bad)At Mark value Value)as(w& ->).
destruct(YbRA a e Mark)as(i&In& ->).
rewrite(Ybd s _ msg _ M)in Dest;injection Dest as<-;split;[|exact Logic.I].
exact(Away i In).
Qed.
Lemma Yd8A {F}(en s t:state 64 F)ev msg addr a e r:
mapped en ->FLOOKUP(globals en)(strlit "ev")=Some(ValWord ev) ->YdS ev ->
Yj en ev 112=panSem.Word msg ->(forall i,List.In i[104;112;120;168] ->addr<>(msg+n2w i)%w) ->(forall i,i<=192 ->addr<>(ev+n2w i)%w) ->
reached YaI en(Store a e)s ->YbRK a e=true ->evaluate(Store a e,s)=(r,t) ->
memory t addr=memory s addr.
Proof.
intros M Ev Cells V Away Below At Q E;pose proof(proj1 M)as C.
assert(Sep:forall dst v,eval s a=Some(ValWord dst) ->eval s e=Some v ->misses_words addr dst(flatten v)).
{ intros dst v Dest Val;unfold YbRK in Q;apply Bool.orb_true_iff in Q as[Message|Frame].
+apply(Yd89 en s ev msg addr a e dst v C Ev);try assumption.
rewrite(proj2 M);apply(proj2 Cells);try lia;reflexivity.
+destruct(YKg Y2L Yn3 dispatch_frame_nested YaI FEMPTY dispatch_frame_shapes
en s a e C ltac:(intros k sh Bad;discriminate Bad)At Frame v Val)as(w& ->).
destruct(YbRG a e Frame)as(i&Inside& ->).
pose proof(proj2(Yak _ _(proj1 active_writer_table)_ en _ _ C dispatch_keeps_ev At))as G.
change(eval s(Yfn(strlit "ev")i)=Some(ValWord dst))in Dest;
rewrite(Ydx s _ ev i(eq_trans G Ev))in Dest;injection Dest as<-;split;[|exact Logic.I].
assert(B:i<=80)by(destruct Inside as[<-|[<-|[<-|[]]]];lia).
apply Below;lia. }
rewrite evaluate_eqn in E;cbn[evaluate_body]in E.
destruct(eval s a)as[[[dst]| | ]|]eqn:A in E;try solve[injection E as<- <-;reflexivity].
destruct(eval s e)as[v|]eqn:Val in E;[|injection E as<- <-;reflexivity].
destruct(mem_stores _ _ _ _)as[m|]eqn:Put in E;injection E as<- <-;[|reflexivity].
exact(YB3 _ _ _ _ _ _(Sep dst v A Val)Put).
Qed.
End Qabu.

Module QZX.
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
Import Qow QAN Qrq QtT Qaa QI3 QI9 QQj Qby QwF Qy9 QbI Qjp Qaj Qau.
Import SourceSemantics Parameters.
Import QaEr Qt1 QJJ Qqv QCk QNs QNJ Qtm QQv QaEu QaO QaEv QaEw QaF Qjq QiW QaMt Qbn Qabu.

Import asm.
Import QKg QbL QaB.
Import panLang.
Definition Yd8B:=match Yfh with Seq(If _ p _)_=>p|_=>panLang.Skip end.
Definition Yfz:=match Yfh with Seq _ p=>p|_=>panLang.Skip end.
Definition Yd8C:exp 64:=Cmp asm.NotEqual(Var Local(strlit "da"))(Const(n2w 0)).
Example delegation_tail_shape:Yfh=Seq(If Yd8C Yd8B panLang.Skip)Yfz.
Proof. reflexivity. Qed.
Definition Y0P(p:prog 64):=Ylh p||match p with Store a e=>YbRK a e|_=>false end.
Example dispatch_final_check:YeR Y0P(fun f=>bool_decide(f=strlit "compute_jumpdests"))Yfz=true.
Proof. vm_compute;reflexivity. Qed.
End QZX.

Module Qabv.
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
Import QaE1 QlO QdT Qih Qao Qck QFJ QU QOI QaY QbE QG.
Import asm.
Import Qvy QaE2 Q3f QaE3 Qac QWv QgM Qag QF2 QaE1 Qeu QFJ Qoe QdT Qqu QgP Q8z QaES Qn8 QaCL Qaw QaH Qej Qdj QZ QgV QaER Qa0L.
Import lemmas.
Import QcN Qc0 QhR Qbg.
Local Abbreviation has_body:= (Yh guestFn_htab_has).
Local Abbreviation find_body:= (Yh guestFn_htab_find_leaf).
Local Opaque evaluate Yi.






Lemma Yd8D {F}:@Y3z F(Yh guestFn_is_warm_address).
Proof. apply(Ydk _(YbQ 3));vm_compute;reflexivity. Qed.
End Qabv.

Module QVW.
Import Base Classical.
Import words alignment.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import Parameters.
Import QG QT QN QJ QQ QbO Qbv Qaf QU Qai QbH QmA Qky QYB QY QaO QgV QjW Qde QNo QgS QdT QY8 Qco.
Open Scope N_scope.
Local Opaque evaluate Yi.

Import finite_map.
Import panLang.
Import Qjw Qgj Qc6 Qdp Qjn Qae QZ Qad QZl Qaa Qdb.
Import SourceSemantics.
Import Qi2 QA4 QvJ QmW QaL QcI Qzo QfF Qac Qaj Qau Qap Q0t Qpx QEg Qr6 Qi1 QdQ Qfc.
Local Opaque guestAst.
Import Qab QdQ Qvn Qeh Qmb QNE QJ7 QyC Qbn QbZ QnP QbX Qao QaF Q0e Qb7 Qag Q5p Qjq QnO QaX QdG Qe3 Qdk Qac QbI Qrq Qf8 QT1 Q41 QSU QaQ QbQ QaH Qad Qav QPJ QrA QZ.
Import alignment.
Import QTh QTk QE7 Qf8 QEg Q15 Qfu.
Import lemmas.
Import asm.
Import panLang.
Import Qaab Qky QbD Qam Qbl Qax Qao Qc0 QaZ Qaw QL8 Qn4 QiB.
Local Opaque guestAst Yi evaluate.
Import QgB QaN QO8 Qac QZX QtT QBJ Qbo Qa0 Qae Qad Qo0 Qbc QdI Qabv QaH QcN Qii Qbg Qak Qag.

Definition Yd8E:=local_tail Ykm.
Definition Yjd:=match Yd8E with Seq _ p=>p|_=>Skip end.
Definition Yd8F(n:N):prog 64:=Call(Some(None,None))(strlit "charge_gas")[Const(n2w n)].
Definition delegated_warm:=Call(Some(None,None))(strlit "warm_address")[Var Local(strlit "daddr")]:prog 64.
Definition warm_test:exp 64:=Cmp asm.NotEqual(Var Local(strlit "warm"))(Const(n2w 0)).
Example cold_access_shape:Ykm=DecCall(strlit "warm")One(strlit "is_warm_address")[Var Local(strlit "daddr")]Yd8E/\
Yd8E=Seq(If warm_test(Yd8F 100)(Seq(Yd8F 3000)delegated_warm))Yjd.
Proof. split;reflexivity. Qed.
End QVW.

Module Q63.
Import Base Classical.
Import words alignment.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import Parameters.
Import QG QT QN QJ QQ QbO Qbv Qaf QU Qai QbH QmA Qky QYB QY QaO QgV QjW Qde QNo QgS QdT QY8 Qco.
Open Scope N_scope.
Local Opaque evaluate Yi.

Import finite_map.
Import panLang.
Import Qjw Qgj Qc6 Qdp Qjn Qae QZ Qad QZl Qaa Qdb.
Import SourceSemantics.
Import Qi2 QA4 QvJ QmW QaL QcI Qzo QfF Qac Qaj Qau Qap Q0t Qpx QEg Qr6 Qi1 QdQ Qfc.
Local Opaque guestAst.
Import Qab QdQ Qvn Qeh Qmb QNE QJ7 QyC Qbn QbZ QnP QbX Qao QaF Q0e Qb7 Qag Q5p Qjq QnO QaX QdG Qe3 Qdk Qac QbI Qrq Qf8 QT1 Q41 QSU QaQ QbQ QaH Qad Qav QPJ QrA QZ.
Import alignment.
Import QTh QTk QE7 Qf8 QEg Q15 Qfu.
Import lemmas.
Import asm.
Import panLang.
Import Qaab Qky QbD Qam Qbl Qax Qao Qc0 QaZ Qaw QL8 Qn4 QiB.
Local Opaque guestAst Yi evaluate.
Import QgB QaN QO8 Qac QZX QtT QBJ Qbo Qa0 Qae Qad Qo0 Qbc QdI Qabv QaH QcN Qii Qbg Qak Qag.

Import QeT QVW QaQ QcC Qqr Qlt QaB QhR Qc0.
Definition warm_mark_args:list(exp 64):=[Ygk 168;Var Local(strlit "addr");Const(n2w 1)].
Definition warm_mark:=Call(Some(None,None))(strlit "htab_set")warm_mark_args.


Import QcW QgD QaA Qdz Qa5 QaW Qb2 Qaq.
Lemma Yd8G {F}(s t:state 64 F)child tab key:
mapped s ->Ya s(strlit "daddr")key ->FLOOKUP(globals s)(strlit "ev")=Some(ValWord child) ->
Yan s child 168 tab ->evaluate(delegated_warm,s)=(None,t) ->
exists setter_entry fin rv,
Yl setter_entry=Yl s/\Yl t=Yl fin/\locals t=locals s/\
Ya setter_entry(strlit "t")tab/\Ya setter_entry(strlit "key")key/\
Ya setter_entry(strlit "value")(n2w 1) /\
evaluate(Yh guestFn_htab_set,setter_entry)=(Some(panSem.Return rv),fin).
Proof.
intros M K Ev(D&Slot)Run.
destruct(Yc1 s t None _ _ Run)as(b&ls&sh&ret&z& (vs&Args&Look&_) &Call&Outer&Names).
cbn[extra.OPT_MMAP eval]in Args;rewrite K in Args;injection Args as<-.
assert(Fn:FLOOKUP Yi(strlit "warm_address")=Some([(strlit "addr",One)],(Yh guestFn_warm_address,One)))by(vm_compute;reflexivity).
unfold lookup_code in Look;rewrite(proj1 M),Fn in Look;destruct(_&&_)%bool in Look;[injection Look as<- <- <-|discriminate Look].
lazymatch type of Call with evaluate(_,?st)=_=>set(entry:=st)in*end.
change(evaluate(Seq warm_mark(panLang.Return(Const(n2w 0))),entry)=(Some(panSem.Return ret),z))in Call;destruct(YaD warm_mark _ entry z ret eq_refl Call)as(mid&Write&End).
assert(EndFrame:Yl z=Yl mid).
{ rewrite evaluate_eqn in End;cbn[evaluate_body eval]in End;destruct(_<=?_)in End;injection End as _<-;reflexivity. }
destruct(Yc1 entry mid None _ _ Write)as(pc&l&rt&rv&fin& (vals&Read&L&_) &SetCall&Inner&_).
change(extra.OPT_MMAP(eval entry)[Ygk 168;Var Local(strlit "addr");Const(n2w 1)]=Some vals)in Read.
cbn[extra.OPT_MMAP]in Read;rewrite(YeI entry child 168 tab Ev D Slot)in Read.
change(eval entry(Var Local(strlit "addr")))with(Some(ValWord key))in Read;injection Read as<-.
assert(Fs:FLOOKUP Yi(strlit "htab_set")=Some([(strlit "t",One);(strlit "key",One);(strlit "value",One)],(Yh guestFn_htab_set,One)))by(vm_compute;reflexivity).
unfold lookup_code in L;change(code entry)with(code s)in L;rewrite(proj1 M),Fs in L;destruct(_&&_)%bool in L;[injection L as<- <- <-|discriminate L].
lazymatch type of SetCall with evaluate(_,?st)=_=>set(setter_entry:=st)in*end.
exists setter_entry,fin,rv.
split;[reflexivity|split;[now rewrite Outer,EndFrame,Inner|split;[exact Names|]]].
exact(conj eq_refl(conj eq_refl(conj eq_refl SetCall))).
Qed.

Theorem Yd8H {F}(s t:state 64 F)child tab key bs tx msg fence first owns:
mapped s ->Ya s(strlit "daddr")key ->FLOOKUP(globals s)(strlit "ev")=Some(ValWord child) ->
Yan s child 168 tab ->Yj s msg 152=Word tab ->YaU s bs tx msg fence first owns ->
owns bs 80 ->owns tx 72 ->owns fence(w2n first-w2n fence) ->w2n key+20<=dimword 64 ->
(forall a,Ycy key 20 a ->exists b len,owns b len/\YB b len a) ->
evaluate(delegated_warm,s)=(None,t) ->locals t=locals s/\YaU t bs tx msg fence first owns/\
forall b len a,owns b len ->YB b len a ->memory t a=memory s a.
Proof.
intros M K Ev Slot MsgSlot G Bs Tx Fam Fit Q Run.
destruct(Yd8G s t child tab key M K Ev Slot Run)
as(setter_entry&fin&rv&Input&Output&Names&Table&Key&Value&SetCall).
assert(Gs:YaU setter_entry bs tx msg fence first owns).
{ change(YaU(Yl setter_entry)bs tx msg fence first owns);rewrite Input;exact G. }
assert(Ms:mapped setter_entry).
{ change(mapped(Yl setter_entry));rewrite Input;exact M. }
assert(SlotS:Yj setter_entry msg 152=Word tab).
{ change(Yj(Yl setter_entry)msg 152=Word tab);rewrite Input;exact MsgSlot. }
set(row:=Build_record_table 152 20 24 4).
destruct(Yd4w setter_entry fin bs tx msg fence first owns warm_fields row tab key(n2w 1)rv
Bs Tx Fam Gs(or_introl eq_refl)SlotS Ms Table Key Value Fit Q SetCall)as(Group&Keep).
split;[exact Names|split].
- change(YaU(Yl t)bs tx msg fence first owns);rewrite Output;exact Group.
- intros b len a O C;change(memory(Yl t)a=memory(Yl s)a).
rewrite Output,<-Input;exact(Keep b len a O C).
Qed.
End Q63.

Module Qabw.
Import Base Classical.
Import words alignment.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import Parameters.
Import QG QT QN QJ QQ QbO Qbv Qaf QU Qai QbH QmA Qky QYB QY QaO QgV QjW Qde QNo QgS QdT QY8 Qco.
Open Scope N_scope.
Local Opaque evaluate Yi.

Import finite_map.
Import panLang.
Import Qjw Qgj Qc6 Qdp Qjn Qae QZ Qad QZl Qaa Qdb.
Import SourceSemantics.
Import Qi2 QA4 QvJ QmW QaL QcI Qzo QfF Qac Qaj Qau Qap Q0t Qpx QEg Qr6 Qi1 QdQ Qfc.
Local Opaque guestAst.
Import Qab QdQ Qvn Qeh Qmb QNE QJ7 QyC Qbn QbZ QnP QbX Qao QaF Q0e Qb7 Qag Q5p Qjq QnO QaX QdG Qe3 Qdk Qac QbI Qrq Qf8 QT1 Q41 QSU QaQ QbQ QaH Qad Qav QPJ QrA QZ.
Import alignment.
Import QTh QTk QE7 Qf8 QEg Q15 Qfu.
Import lemmas.
Import asm.
Import panLang.
Import Qaab Qky QbD Qam Qbl Qax Qao Qc0 QaZ Qaw QL8 Qn4 QiB.
Local Opaque guestAst Yi evaluate.
Import QgB QaN QO8 Qac QZX QtT QBJ Qbo Qa0 Qae Qad Qo0 Qbc QdI.
Example delegation_alloc_shape:Yd8B=Yy3. Proof. reflexivity. Qed.

Lemma Yd8I {F}(s t:state 64 F)dst:
mapped s ->Ya s(strlit "daddr")dst ->w2n dst+20<=dimword 64 ->evaluate(YbeM,s)=(None,t) ->
locals t=locals s/\globals t=globals s/\YdH s t(w2n dst)20.
Proof.
intros M Key Room Run;destruct(Yc1 s t None _ _ Run)as(b&ls&rt&ret&z& (vs&Args&Look&_) &Body&Frame&Loc).
cbn[YbeL extra.OPT_MMAP eval]in Args;rewrite Key in Args;destruct(FLOOKUP(locals s)(strlit "da"))as[v|]in Args;[injection Args as<-|discriminate Args].
unfold lookup_code in Look;rewrite(proj1 M),(proj2 scan_code_lookup)in Look;destruct(_&&_)%bool in Look;[injection Look as<- <- <-|discriminate Look].
lazymatch type of Body with evaluate(_,?en)=_=>pose proof(YW9 en z dst 20 ret eq_refl eq_refl ltac:(reflexivity)Room Body)as Cells;pose proof(YNx en z _(proj1 M)Body)as Globals end.
split;[exact Loc|split;[change(globals(Yl t)=globals s);rewrite Frame;exact Globals|]].
intros a Away;change(memory(Yl t)a=memory s a);rewrite Frame;exact(Cells a Away).
Qed.
End Qabw.

Module Qabx.
Import Base Classical.
Import words alignment.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import Parameters.
Import QG QT QN QJ QQ QbO Qbv Qaf QU Qai QbH QmA Qky QYB QY QaO QgV QjW Qde QNo QgS QdT QY8 Qco.
Open Scope N_scope.
Local Opaque evaluate Yi.

Import finite_map.
Import panLang.
Import Qjw Qgj Qc6 Qdp Qjn Qae QZ Qad QZl Qaa Qdb.
Import SourceSemantics.
Import Qi2 QA4 QvJ QmW QaL QcI Qzo QfF Qac Qaj Qau Qap Q0t Qpx QEg Qr6 Qi1 QdQ Qfc.
Local Opaque guestAst.
Import Qab QdQ Qvn Qeh Qmb QNE QJ7 QyC Qbn QbZ QnP QbX Qao QaF Q0e Qb7 Qag Q5p Qjq QnO QaX QdG Qe3 Qdk Qac QbI Qrq Qf8 QT1 Q41 QSU QaQ QbQ QaH Qad Qav QPJ QrA QZ.
Import alignment.
Import QTh QTk QE7 Qf8 QEg Q15 Qfu.
Import lemmas.
Import asm.
Import panLang.
Import Qaab Qky QbD Qam Qbl Qax Qao Qc0 QaZ Qaw QL8 Qn4 QiB.
Local Opaque guestAst Yi evaluate.
Import QgB QaN QO8 Qac QZX QtT QBJ Qbo Qa0 Qae Qad Qo0 Qbc QdI Qabv QaH QcN Qii Qbg Qak Qag.

Import QVW QVz Qa9e QaMc Qkw Qnk QqE Qabr.
Lemma Yd8J {F} p:evm_error_free YoJ p=true ->@YDu F p.
Proof. exact(YAd YoJ(@YhN F)p). Qed.
Import QFZ.
Lemma Yd8K {F}(s t:state 64 F)f name arg w body tag err:
FLOOKUP(code s)f=Some([(name,One)],(body,One)) ->eval s arg=Some(ValWord w) ->
evaluate(Y4i f arg,s)=(Some(Exception tag err),t) ->
exists last,evaluate(body,unary_entry s name w)=(Some(Exception tag err),last) /\memory t=memory last.
Proof.
intros Fn A E;rewrite evaluate_eqn in E;cbn[Y4i evaluate_body extra.OPT_MMAP]in E;rewrite A in E;cbn[option.OPTION_BIND Basics.compose]in E.
unfold lookup_code in E;rewrite Fn in E;destruct(_&&_)%bool in E;[|discriminate].
destruct(clock s=?0)in E;[discriminate|];rewrite fix_clock_evaluate in E.
destruct(evaluate(body,_))as[[r|]last]eqn:B;[destruct r|];try discriminate E.
- destruct(negb _)in E;discriminate E.
- injection E as -> -> <-;exists last;split;reflexivity.
Qed.
End Qabx.

Module Qaby.
Import Base Classical.
Import words alignment.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import Parameters.
Import QG QT QN QJ QQ QbO Qbv Qaf QU Qai QbH QmA Qky QYB QY QaO QgV QjW Qde QNo QgS QdT QY8 Qco.
Open Scope N_scope.
Local Opaque evaluate Yi.

Import finite_map.
Import panLang.
Import Qjw Qgj Qc6 Qdp Qjn Qae QZ Qad QZl Qaa Qdb.
Import SourceSemantics.
Import Qi2 QA4 QvJ QmW QaL QcI Qzo QfF Qac Qaj Qau Qap Q0t Qpx QEg Qr6 Qi1 QdQ Qfc.
Local Opaque guestAst.
Import Qab QdQ Qvn Qeh Qmb QNE QJ7 QyC Qbn QbZ QnP QbX Qao QaF Q0e Qb7 Qag Q5p Qjq QnO QaX QdG Qe3 Qdk Qac QbI Qrq Qf8 QT1 Q41 QSU QaQ QbQ QaH Qad Qav QPJ QrA QZ.
Import alignment.
Import QTh QTk QE7 Qf8 QEg Q15 Qfu.
Import lemmas.
Import asm.
Import panLang.
Import Qaab Qky QbD Qam Qbl Qax Qao Qc0 QaZ Qaw QL8 Qn4 QiB.
Local Opaque guestAst Yi evaluate.
Import QgB QaN QO8 Qac QZX QtT QBJ Qbo Qa0 Qae Qad Qo0 Qbc QdI.


Import QKg Qabw Qabx Qabr Qnk QqE QaMc.
Lemma Yd8L {F} p q(s t:state 64 F)err:
code s=Yi ->@YDu F p ->evaluate(Seq p q,s)=(Some(Exception(strlit "EvmErr")err),t) ->
exists mid,evaluate(p,s)=(None,mid) /\evaluate(q,mid)=(Some(Exception(strlit "EvmErr")err),t).
Proof.
intros C Safe E;rewrite evaluate_eqn in E;cbn[evaluate_body]in E;rewrite fix_clock_evaluate in E.
destruct(evaluate(p,s))as[[r|]mid]eqn:Run;[injection E as -> <-;exfalso;exact(Safe _ _ _ C Run)|exists mid;auto].
Qed.


Lemma Yd8M {F} root(start s t:state 64 F)err:
reached root start Yfh s ->code s=Yi ->
evaluate(Yfh,s)=(Some(Exception(strlit "EvmErr")err),t) ->
reached root start Yd8B s/\ evaluate(Yd8B,s)=(Some(Exception(strlit "EvmErr")err),t).
Proof.
intros Site C Run;rewrite delegation_tail_shape in Site,Run.
pose proof(YcMr _ _ s t err C(Yd8J Yfz eq_refl)Run)as Branch.
rewrite evaluate_eqn in Branch;cbn[evaluate_body]in Branch;destruct(eval s Yd8C)as[[[w]| |]|]eqn:G;try discriminate Branch.
pose proof(branch_run Yd8C Yd8B panLang.Skip s w G)as B.
destruct(negb _)eqn:Which in Branch,B;[split;[eapply reached_child;[eapply reached_child;[exact Site|apply seq_left_run]|exact B]|exact Branch]|rewrite evaluate_eqn in Branch;discriminate].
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
Import QG QT QN QJ QQ QbO Qbv Qaf QU Qai QbH QmA Qky QYB QY QaO QgV QjW Qde QNo QgS QdT QY8 Qco.
Open Scope N_scope.
Local Opaque evaluate Yi.

Import finite_map.
Import panLang.
Import Qjw Qgj Qc6 Qdp Qjn Qae QZ Qad QZl Qaa Qdb.
Import SourceSemantics.
Import Qi2 QA4 QvJ QmW QaL QcI Qzo QfF Qac Qaj Qau Qap Q0t Qpx QEg Qr6 Qi1 QdQ Qfc.
Local Opaque guestAst.
Import Qab QdQ Qvn Qeh Qmb QNE QJ7 QyC Qbn QbZ QnP QbX Qao QaF Q0e Qb7 Qag Q5p Qjq QnO QaX QdG Qe3 Qdk Qac QbI Qrq Qf8 QT1 Q41 QSU QaQ QbQ QaH Qad Qav QPJ QrA QZ.
Import alignment.
Import QTh QTk QE7 Qf8 QEg Q15 Qfu.
Import lemmas.
Import asm.
Import panLang.
Import Qaab Qky QbD Qam Qbl Qax Qao Qc0 QaZ Qaw QL8 Qn4 QiB.
Local Opaque guestAst Yi evaluate.
Import QgB QaN QO8 Qac QZX QtT QBJ Qbo Qa0 Qae Qad Qo0 Qbc QdI Qabw Qaby Qabr Qnk Qwe Qabx QbG QcW.
Definition delegation_outcome(err:option(v 64)):=match err with Some e=>Some(Exception(strlit "EvmErr")e)|None=>None end.
Lemma finished_delegation_bind {F} root(start s t:state 64 F)k sh f args q err:
code s=Yi ->@Y83 F f ->reached root start(DecCall k sh f args q)s ->
evaluate(DecCall k sh f args q,s)=(delegation_outcome err,t) ->
exists vs b ls rt val z last,extra.OPT_MMAP(eval s)args=Some vs/\lookup_code(code s)f vs=Some(b,(ls,rt)) /\
evaluate(b,set_locals ls(dec_clock s))=(Some(panSem.Return val),z) /\reached root start q(set_var k val(set_locals(locals s)z)) /\
evaluate(q,set_var k val(set_locals(locals s)z))=(delegation_outcome err,last) /\Yl t=Yl last.
Proof.
intros C Safe R E;destruct err as[e|].
- destruct(Yd7v _ _ _ _ _ _ _ _ _ _ C Safe R E)as(vs&b&ls&rt&v0&z&last&Args&Look&_&Run&Site&End&Exit).
exists vs,b,ls,rt,v0,z,last;auto 7.
- destruct(YBu _ _ _ _ _ _ _ _ _ R E)as(vs&b&ls&rt&v0&z&last&Args&Look&_&Run&_&Site&End& ->).
exists vs,b,ls,rt,v0,z,last;repeat first[split;[assumption|]|assumption|reflexivity].
Qed.
Definition Yd8N {F}(gate copied:state 64 F)hp stop:=
Yo gate hp/\globals copied=globals gate|+(strlit "heap_ptr",ValWord stop) /\YdH gate copied(w2n hp)20.
Theorem Yd8O {F} (gate after:state 64 F)err bs tx msg fence first owns:
mapped gate ->YaU gate bs tx msg fence first owns ->evaluate(Yd8B,gate)=(delegation_outcome err,after) ->
exists hp stop copied last,reached Yd8B gate Ykm copied/\evaluate(Ykm,copied)=(delegation_outcome err,last) /\
Yl after=Yl last/\Ya copied(strlit "daddr")hp/\(aligned 3 hp/\w2n hp+24<=w2n stop/\Yd8N gate copied hp stop) /\
YaU copied bs tx msg fence first(Yah owns hp stop).
Proof.
intros Mg G Run;pose proof(reached_root Yd8B gate)as Visit;rewrite delegation_alloc_shape in Visit,Run;unfold Yy3 in Visit,Run.
pose proof G as(hp&old&fresh&warm&Ptr&Al&Bound&_).
destruct(finished_delegation_bind _ _ _ _ _ _ _ _ _ err(proj1 Mg)(YhN(strlit "alloc")eq_refl)Visit Run)
as(vs&b&ls&rt&val&z&last&Args&Look&Alloc&Site&Body&Exit).
injection Args as<-;unfold lookup_code in Look;rewrite(proj1 Mg),Yew in Look;destruct(_&&_)%bool in Look;[injection Look as<- <- <-|discriminate Look].
lazymatch type of Alloc with evaluate(_,?en)=_=>destruct(YdT en z(n2w 24)val(proj1 Mg)eq_refl Alloc)as(p&H&Room&Limit& -> &Mem&Gl)end.
change(Yo gate p)in H;unfold Yo in H;rewrite Ptr in H;injection H as<-.
specialize(Room Bound);change(w2n hp+24<=w2n(Yab hp(n2w 24)))in Room.
lazymatch type of Body with evaluate(_,?st)=_=>set(before:=st)in*end.
assert(Mb:mapped before)by(exact(YQ _ _ _ _ Alloc Mg)).
assert(CopyTail:exists copied,evaluate(YbeM,before)=(None,copied) /\evaluate(Ykm,copied)=(delegation_outcome err,last)).
{ destruct err as[e|];[exact(Yd8L _ _ _ _ e(proj1 Mb)(Yd8J YbeM eq_refl)Body)|exact(Ya4 _ _ _ _ Body)]. }
destruct CopyTail as(copied&Copy&Tail).
assert(Key:Ya before(strlit "daddr")hp)by(unfold before,Ya;cbn[set_var locals set_locals];rewrite FLOOKUP_UPDATE;reflexivity).
destruct(Yd8I before copied hp Mb Key ltac:(pose proof(w2n_lt(Yab hp(n2w 24)));lia)Copy)as(Names&Globals&Kept).
set(stop:=Yab hp(n2w 24))in*.
assert(BG:globals copied=globals gate|+(strlit "heap_ptr",ValWord stop))by(exact(eq_trans Globals Gl)).
pose proof(evaluate_invariants _ _ _ _ Alloc)as(D1&_&B1&_);pose proof(evaluate_invariants _ _ _ _ Copy)as(D2&_&B2&_).
assert(Obs:Yd8N gate copied hp stop).
{ split;[exact Ptr|split;[exact BG|intros a Away;rewrite(Kept a Away);exact(f_equal(fun m=>m a)Mem)]]. }
exists hp,stop,copied,last;split;[eapply reached_child;[exact Site|apply seq_right_run;exact Copy]|split;[exact Tail|split;[exact Exit|split;[unfold Ya;rewrite Names;exact Key|split;[exact(conj Al(conj Room Obs))|]]]]].
apply(Yczv gate copied bs tx msg fence first hp stop owns G Ptr).
- unfold Yo;rewrite BG,FLOOKUP_UPDATE;reflexivity.
- unfold stop,Yab;apply aligned_align.
- exact(conj Room Limit).
- rewrite BG,FLOOKUP_UPDATE;reflexivity.
- rewrite BG,FLOOKUP_UPDATE;reflexivity.
- exact(eq_trans D2 D1).
- exact(eq_trans B2 B1).
- intros a Fit;rewrite(Kept a)by(left;exact Fit);exact(f_equal(fun m=>m a)Mem).
Qed.
End Qabz.

Module Qks.
Import Base Classical.
Import words alignment.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import Parameters.
Import QG QT QN QJ QQ QbO Qbv Qaf QU Qai QbH QmA Qky QYB QY QaO QgV QjW Qde QNo QgS QdT QY8 Qco.
Open Scope N_scope.
Local Opaque evaluate Yi.

Import finite_map.
Import panLang.
Import Qjw Qgj Qc6 Qdp Qjn Qae QZ Qad QZl Qaa Qdb.
Import SourceSemantics.
Import Qi2 QA4 QvJ QmW QaL QcI Qzo QfF Qac Qaj Qau Qap Q0t Qpx QEg Qr6 Qi1 QdQ Qfc.
Local Opaque guestAst.
Import Qab QdQ Qvn Qeh Qmb QNE QJ7 QyC Qbn QbZ QnP QbX Qao QaF Q0e Qb7 Qag Q5p Qjq QnO QaX QdG Qe3 Qdk Qac QbI Qrq Qf8 QT1 Q41 QSU QaQ QbQ QaH Qad Qav QPJ QrA QZ.
Import alignment.
Import QTh QTk QE7 Qf8 QEg Q15 Qfu.
Import lemmas.
Import asm.
Import panLang.
Import Qaab Qky QbD Qam Qbl Qax Qao Qc0 QaZ Qaw QL8 Qn4 QiB.
Local Opaque guestAst Yi evaluate.
Import QgB QaN QO8 Qac QZX QtT QBJ Qbo Qa0 Qae Qad Qo0 Qbc QdI Qabv QaH QcN Qii Qbg Qak Qag.

Import QeT QVW QaQ QcC Qqr Qlt QaB QhR Qc0.
Definition warm_mark_args:list(exp 64):=[Ygk 168;Var Local(strlit "addr");Const(n2w 1)].
Definition warm_mark:=Call(Some(None,None))(strlit "htab_set")warm_mark_args.


Import QcW QgD QaA Qdz Qa5 QaW Qb2 Qaq QAn Q63 Qap Qabz.
Definition Ydc {F}(s:state 64 F)child msg:=exists tab,FLOOKUP(globals s)(strlit "ev")=Some(ValWord child) /\
Yj s child 168=Word tab/\Yj s msg 152=Word tab.
Lemma YKv {F}(s t:state 64 F)child bs tx msg fence first owns hp stop:
YH child ->YaU s bs tx msg fence first owns ->Ydc s child msg ->
Yd8N s t hp stop ->Ydc t child msg.
Proof.
intros Fr(h&old&fresh&warm&H&_&Hi&_&_&_&MsgLo&Top&_) (tab&Ev&Slot&Field) (Ptr&Gl&Copy).
unfold Yo in H;rewrite Ptr in H;injection H as<-.
exists tab;split;[rewrite Gl,FLOOKUP_UPDATE;exact Ev|split];unfold Yj;rewrite Copy;try assumption.
- right;rewrite Yq by(pose proof(proj1(proj2 Fr))as Cap;change(w2n child+280<=2965299200)in Cap;change(dimword 64)with 18446744073709551616;lia);pose proof(proj1 Fr);change(w2n hp<=scratchStart)in Hi;lia.
- left;rewrite Yq by(pose proof(w2n_lt hp);lia);lia.
Qed.
End Qks.

Module Qac0.
Import QBA QaA Qbp Qbf QaL QcI Qaz QaV Qgo Qai QfD QZ Qg5 QgX.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ Qaf QaN Qeq Qah QcG Qe0 Qfh QcU Qdu QbO Qbv QdN QU QaS Qdx QcY ProtectedGlobal Qby Qco Qax.
Open Scope N_scope.

Import Parameters.
Import Qa9 Qbk Qf2 QbE QbH QfC Qay Qam Qa1 Qag Qak QQ Qaa QbC QaT Qdb Qfs Qf1 Qdi QeB Qbx QaY QG Qa7 Qad Qae Qao QbN.
Import SourceSemantics.
Import Qab Qaj QcT Qey Qbd QbQ Qd2 QaQ QaH Qdp QZ Qbl QG Qc6 QdS QeK QcC.
Local Opaque guestAst Yi.
Import Qek.
Import lemmas.
Import Qau QY QU Qaw Qak QZ Qdm Qc8 QcE Qfz QaT Qbk QeL QbE Qfq Qf6 QdR Qf9 Qbl Qab Qam QcS Qag Qg8 Qgi Qg2 Qgc Qhe QfX Qhg QgW Qhi Qhb QgY Qhj Qha Qgz QgJ QeU QfS QgQ Qan Qhp Qhr QaM Qhf Qhn Qcq QhC Qhx Qhy Qge QaB QhD Qht QcQ Qg4 QdJ Qay QhG Qho Qg3 QgR QgU Qbr Qch Qea QbC Qfg Qav Qah QhJ Qb0 QeD Qhk Qgt QbV QhW Qb5 QhO Qd6 Qhc QhS Qg9 QhU QhX QhM QeQ Qfr Qcr QhK Qdw Qdq Qev Qac Qaz Qfx Qfe Qbb Qas Qca QeR Qes Qf3 QaC QbA QaW Qdc Qdz Qa5 QfL QhZ Qb2 Qaq.
Import alignment.
Import Qcl Qbs QfZ Qeb Qbt Qb1 Qgm QcF QiM QgB QbD QLA Qn4 QiB QpH QpM QF0 Qbo Qu0 Qxj Qcw QdS Q5V Q5O QgK Qx1 Q6t Qv2 QQd QKQ QOf QPd QAI Qca Qdn Qdi Qmb QJ7 Qabn Q7P Qxz QbO Qpx Qzo Qbv Qe0 Qa8 Qbp.
Theorem Yd8P input ctxt s0 k sys fin lower bs pl rows n bo arr ret:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start(Yh guestFn_process_unchecked_system_transaction)sys ->
YD QG.entry_call start lower ->YC QG.entry_call start lower ->lower<=clock fin ->
evaluate(Yh guestFn_process_unchecked_system_transaction,sys)=(Some(panSem.Return ret),fin) ->
sourceBase<=w2n bs ->FLOOKUP(globals sys)(strlit "bs")=Some(ValWord bs) ->YFt sys bs pl rows n bo arr ->
w2n YG<=w2n bs ->
w2n bs+80<=w2n(YE bs) ->
exists en mid frame msg te before returned out tx log builder,
reached(Yh guestFn_process_unchecked_system_transaction)sys Ych en/\
evaluate(Ych,en)=(Some(panSem.Return(ValWord frame)),mid) /\Ya en(strlit "msg")msg/\YgX en msg te/\
(Yaj bs tx/\w2n YG<=w2n bs) /\YaZ en bs pl rows n bo arr tx log builder/\(exists fence first,YcV en bs pl rows n bo arr tx log builder msg fence first) /\YfV en msg bs/\
reached(Yh guestFn_process_unchecked_system_transaction)sys Yfc before/\
Ya before(strlit "out")out/\Yl before=Yl returned/\
exists wrapper entry hp stop,reached(Yh guestFn_process_unchecked_system_transaction)sys Yhe wrapper/\
Yl entry=Yl wrapper/\reached(Yh guestFn_process_unchecked_system_transaction)sys Ybf entry/\
reached Ybf entry Ych en/\evaluate(Ybf,entry)=(Some(panSem.Return(ValWord out)),returned) /\
YaZ entry bs pl rows n bo arr tx log builder/\table_heap_frame entry en hp stop.
Proof.
intros D start At U P Cut Run Base Bs Init Floor Lo.
destruct(Yd7o input ctxt s0 k sys fin lower bs pl rows n bo arr ret D At U P Cut Run Base Bs Init Floor Lo)
as(wrapper&last&msg&tx&log&builder&Site&Wrap&Exit&Time&Msg&Order&G&fence&first&Warm).
pose proof(YaE _ _ _ _ Site)as Upper;pose proof(evaluate_clock _ _ _ _ Wrap)as End.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YR guestAst _ s0 D)]).
pose proof(Yn _ _ _ _ _ _ At Site)as Root;pose proof(path_mapped _ _ _ _ M Root)as Mw.
destruct(YH7 start wrapper msg lower M(Yae _ _ _ D)Root U P ltac:(lia)Msg)as(ptr&Low&Region&Cell).
destruct(Y8s input ctxt s0 k wrapper msg lower D Root U P ltac:(lia)Msg)as(te&_&Gap&Sized&Link&Zero).
assert(Empty:YgX wrapper msg te)by(exact(conj Sized(conj Gap(conj Link Zero)))).
pose proof G as(h0&o0&f0&_&_&_&_&_&B0&_).
pose proof(Yd7t input ctxt s0 k wrapper msg lower bs D Root U P ltac:(lia)Msg B0)as Inputs.
pose proof Site as WrapperSite.
rewrite<-(proj1 actual_system_out_bind),(proj2 actual_system_out_bind)in Site,Wrap.
destruct(YJS _ _ _ _ _ _ _ _ _ _ Site Wrap)
as(vs&pc&ls&rt&val&returned&post&Args&Look&In&R&Post&Tail&EqF).
cbn[extra.OPT_MMAP eval]in Args;rewrite Msg in Args;injection Args as<-.
pose proof Look as L;unfold lookup_code in Look;rewrite(proj1 Mw),output_wrapper_decl in Look;destruct(_&&_)%bool in Look;[injection Look as<- <- <-|discriminate Look].
destruct(Ye9 val(Yo1 _ _ _ _ _ _ _ _ _ _ _ _ _ Wrap ltac:(cbn[extra.OPT_MMAP eval];rewrite Msg;reflexivity)L R))as(out& ->).
lazymatch type of R with evaluate(_,?e)=_=>set(entry:=e)in*end.
assert(G0:YaZ entry bs pl rows n bo arr tx log builder)by exact G.
destruct(Yd7r entry returned msg ptr te bs pl rows n bo arr tx log builder out Mw eq_refl Region Cell Low Empty G0 R)as(en&mid&frame&E&Body&Name&InitMsg&Good&h&stop&Prefix).
assert(WarmE:YcV en bs pl rows n bo arr tx log builder msg fence first)by(exact(YBY entry en bs pl rows n bo arr tx log builder msg fence first h stop Warm Prefix)).
assert(ArgsEn:YfV en msg bs)by(exact(Y0h entry en msg bs h stop Inputs Prefix(YOx entry en bs pl rows n bo arr tx log builder msg fence first h stop Warm Prefix))).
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
End Qac0.

Module Qac1.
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
Import QG QT QN QJ Qaf Qab QQ Qaj Qau QbI Qfa QwM Q1W QvI Qai QbH Qav QjW QA4 QdQ Qfc QVi QiT QbF QY QbE QcI QCW QU QZ QaL QbD QlR QdG.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import Qap Qgp Qe3 Qbz Qks Qaal QiU QcA Qmb.
Theorem Yd8Q input ctxt s0 k x ls rt t child lower:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
YD QG.entry_call start(lower+1) ->YC QG.entry_call start(lower+1) ->
reached QG.entry_call start root_open x ->
QJ.entry_call x(strlit "frame_open")[Var Local(strlit "msg");Const(n2w 0)]Yfs ls rt ->
evaluate(Yfs,set_locals ls(dec_clock x))=(Some(panSem.Return(ValWord child)),t) ->
lower<=clock t ->forall msg tab,w2n msg+176<=scratchStart ->Ya x(strlit "msg")msg ->Yj x msg 152=Word tab ->
(forall i,i=152 \/i=160 ->w2n(Yaa(memory x)msg i)+32<=scratchStart) ->
Ydc t child msg.
Proof.
intros D start U P Site Enter Run Time msg tab Sized Mx Slot Tabs.
assert(C:code start=Yi)by exact(evaluate_decls_functions _ guestAst s0 D).
assert(M:mapped start)by(split;[exact C|exact(YR guestAst _ s0 D)]).
assert(B:base_addr start=n2w sourceBase)by exact(Yae _ _ _ D).
set(en:=set_locals ls(dec_clock x))in*.
assert(Visit:reached QG.entry_call start Yfs en).
{ eapply reached_child;[exact Site|unfold root_open;apply bound_run with(rt:=rt);exact Enter]. }
assert(Me:=path_mapped _ _ _ _ M Visit).
pose proof(YWn en t _ Run)as Strict.
pose proof(Y3l start en(lower+1)M B U P Visit ltac:(lia))as Arena.
assert(Binds:Ya en(strlit "kind")(n2w 0) /\exists msg,Ya x(strlit "msg")msg/\Ya en(strlit "msg")msg).
{ destruct Enter as(vs&Args&Lookup&Tick).
cbn[extra.OPT_MMAP eval]in Args;destruct(FLOOKUP(locals x)(strlit "msg"))as[v|]eqn:V in Args;[injection Args as<-|discriminate Args].
unfold lookup_code in Lookup;rewrite(YP _ _ C _ _ Site),Y9X in Lookup.
destruct(_&&_)%bool eqn:Sh in Lookup;[injection Lookup as L _|discriminate Lookup].
apply andb_true_iff in Sh as(_&S);apply bool_decide_spec in S;inversion S as[|a a' b b' Shape Rest];subst.
destruct(Ye9 v(eq_sym Shape))as[other ->].
unfold en,Ya;cbn[set_locals locals];split;[vm_compute;reflexivity|exists other;split;[exact V|vm_compute;reflexivity]]. }
destruct Binds as(Kind&m&Arg&Msg);unfold Ya in Arg,Mx;rewrite Mx in Arg;injection Arg as<-.
destruct(Arena)as(hp&fp&sp& (Hp&Fp&Sp) &Lo&Hi&Floor&Order&Top&Ah&Af&As_).
pose proof(YeE input ctxt s0 k QG.entry_call Yfs en(strlit "evm_empty")D Visit ltac:(cbn;auto))as Empty.
pose proof(YeE input ctxt s0 k QG.entry_call Yfs en(strlit "cur_cont")D Visit ltac:(cbn;auto))as Cur.
destruct(YeE input ctxt s0 k QG.entry_call Yfs en(strlit "ev")D Visit ltac:(cbn;auto))as(parent&Ev).
assert(Gap:w2n msg+176<=w2n fp)by lia.
assert(Room:w2n msg+176<=dimword 64)by(pose proof(w2n_lt fp);lia).
set(len:=Yaa(memory en)msg 120);pose proof(Ybp en msg 120)as L.
pose proof(YGi en t parent msg fp sp len _ Me Ev Msg Fp Sp Order(or_introl Gap)Room L Run)as Fit.
destruct(Yd5A input ctxt s0 k en t msg(n2w 0) (ValWord child)hp fp sp D Visit Kind Msg(conj Hp(conj Fp Sp)) (conj Lo(conj Hi(conj Floor(conj Order(conj Top(conj Ah(conj Af As_)))))))Sized Room Fit Tabs Run)as(ch& [= <-] &Global& (Addr&_) &_).
destruct(YUN en t parent(n2w 0)msg hp fp sp _ Me Empty(conj Hp(conj Fp Sp))
(conj Lo(conj Hi(conj Floor(conj Order(conj Top(conj Ah(conj Af As_))))))) (or_introl Gap)Room Fit Ev Cur Kind Msg Run)as(_&Keep&_).
exists tab;split;[exact Global|split].
- pose proof(Ybp t child 168)as Word;rewrite Addr in Word;unfold Yaa in Word;change(Yj en msg 152=panSem.Word tab)in Slot;unfold Yj in Slot;rewrite Slot in Word;exact Word.
- unfold Yj;rewrite Keep;[exact Slot|rewrite Yq by lia;lia].
Qed.
End Qac1.

Module Qac2.
Import QaV Qgo Qai QfD QZ Qg5 QgX.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ Qaf QaN Qeq Qah QcG Qe0 Qfh QcU Qdu QbO Qbv QdN QU QaS Qdx QcY ProtectedGlobal Qby Qco Qax.
Open Scope N_scope.

Import Parameters.
Import Qa9 Qbk Qf2 QbE QbH QfC Qay Qam Qa1 Qag Qak QQ Qaa QbC QaT Qdb Qfs Qf1 Qdi QeB Qbx QaY QG Qa7 Qad Qae Qao QbN.
Import SourceSemantics.
Import Qab Qaj QcT Qey Qbd QbQ Qd2 QaQ QaH Qdp QZ Qbl QG Qc6 QdS QeK QcC.
Local Opaque guestAst Yi.
Import Qek.
Import lemmas.
Import Qau QY QU Qaw Qak QZ Qdm Qc8 QcE Qfz QaT Qbk QeL QbE Qfq Qf6 QdR Qf9 Qbl Qab Qam QcS Qag Qg8 Qgi Qg2 Qgc Qhe QfX Qhg QgW Qhi Qhb QgY Qhj Qha Qgz QgJ QeU QfS QgQ Qan Qhp Qhr QaM Qhf Qhn Qcq QhC Qhx Qhy Qge QaB QhD Qht QcQ Qg4 QdJ Qay QhG Qho Qg3 QgR QgU Qbr Qch Qea QbC Qfg Qav Qah QhJ Qb0 QeD Qhk Qgt QbV QhW Qb5 QhO Qd6 Qhc QhS Qg9 QhU QhX QhM QeQ Qfr Qcr QhK Qdw Qdq Qev Qac Qaz Qfx Qfe Qbb Qas Qca QeR Qes Qf3 QaC QbA QaW Qdc Qdz Qa5 QfL QhZ Qb2 Qaq.
Import alignment.
Import Qcl Qbs QfZ Qeb Qbt Qb1 Qgm QcF Qwm QbG QaN2 Qqr Q3h Qgb QcN Qas Qa5 QcW QgD QaA.
Lemma Yd8R {F}(s:state 64 F)bs tx msg fence first owns:
YaU s bs tx msg fence first owns ->forall i,i=152 \/i=160 ->
exists tab,Yj s msg i=Word tab/\w2n tab+88<=scratchStart.
Proof.
intros(hp&old&fresh&warm&H&Al&Hi&_&_&_&_&_&_&_&_&_&Warm&Group&_)i I.
assert(Row:exists row,List.In row message_access_rows/\record_offset row=i)by(destruct I as[->| ->];[exists(Build_record_table 152 20 24 4);split;[now left|reflexivity]|exists(Build_record_table 160 52 56 4);split;[right;now left|reflexivity]]).
destruct Row as(row&R& <-);destruct(Ybl _ _ _ _ _ Warm R)as(pre&item&post&Eq& ((Dom&Field) &_)).
assert(Member:List.In item((old++fresh)++warm))by(apply in_or_app;right;rewrite Eq;apply in_elt).
pose proof(Yda s hp item(Yx item)88(proj1(proj1 Group item Member))ltac:(left;auto))as(_&Fit).
exists(Yx item);split;[exact Field|change(w2n hp<=scratchStart)in Hi;lia].
Qed.
End Qac2.

Module Q6U.
Import Qbp Qad QNE.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import asm.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QU Qak QaG QaK QaD QbL QaZ QfU QcX Qgs Qa6 QY.
Open Scope N_scope.
Local Opaque evaluate Yi.

Import Qaw Qay Qa7 Qc5 QmW QjW Qhu QZy QsP QaP QZK Qam Qag QcD Qbv Qzo Qe6 Qaa QaN QQ QaL QJ Qfu.
Local Opaque Ybf YdI YkP evaluate Yi guestAst.
Import Qzr QbF QcK QbD Qap QcI QCW Qdu Qi2 Qaf Qe3 QdQ Qaa Qaj Qai QbH QaL Qfa QjW Qfc Qac.
Import Parameters SourceSemantics.
Local Opaque Yi guestAst evaluate.
Import Qmb Qr6 QuJ QlR QaY Qdi QY Qb1 QgK QKQ Qa3 Qab.
Definition opening_group_key(k:mlstring):=
tail_key_check k 4[seq_second;seq_second;declaration_tail;declaration_tail]Ych&&
call_global_check k(preserves_key k 10)Yfs.
Example opening_group_keys:forallb opening_group_key(map strlit["bs";"ts";"heap_ptr"])=true.
Proof. vm_compute;reflexivity. Qed.
Import Qbz Qac1 Qks Qac2 QaA QcA.
Lemma Yd8S input ctxt s0 k lower s t frame msg te bs pl rows n bo arr tx log builder:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
YD QG.entry_call start(lower+1) ->YC QG.entry_call start(lower+1) ->
reached QG.entry_call start Ych s ->Ya s(strlit "msg")msg ->YgX s msg te ->
YaZ s bs pl rows n bo arr tx log builder ->
evaluate(Ych,s)=(Some(panSem.Return(ValWord frame)),t) ->lower<=clock t ->
exists after last,reached Ych s Yax after/\evaluate(Yax,after)=(Some(panSem.Return(ValWord frame)),last) /\
(Ya after(strlit "child")frame/\Ya after(strlit "msg")msg) /\opened_child_layout after frame/\YlX after frame/\
Yj after frame 112=panSem.Word msg/\YgX after msg te/\YaZ after bs pl rows n bo arr tx log builder/\exists hp,table_heap_frame s after hp hp/\forall fence first,YcV s bs pl rows n bo arr tx log builder msg fence first ->Ydc after frame msg.
Proof.
intros D start Prior Saved Site Msg Fields G Run Time;rename frame into child.
assert(C:code start=Yi)by exact(evaluate_decls_functions _ guestAst s0 D).
destruct(YgF _ _ _ _ process_open_site _ _ _ _ _(reached_root Ych s)Run)as(b&z&Path&At&_&E).
destruct(Yrs _ _ _ _ _ Path _ _ E)as(post&Same&Data);rewrite Run in Same;injection Same as<-.
destruct(Yyr _ _ _ _ _ _ _ _ _ _ At E)as(vs&pc&ls&sh&v&mid&last&A&L&Reach&Body&TailSite&Exec).
pose proof(Yn _ _ _ _ _ _ Site At)as Root;pose proof(YP _ _ C _ _ Root)as Cb;pose proof(Yai _ _ _ _ _ _ _ _ _ Cb Y9X L)as ->.
destruct(Ye9 v(Yo1 _ _ _ _ _ _ _ _ _ _ _ _ _ E A L Body))as(rv& ->).
lazymatch type of Exec with evaluate(_,?st)=_=>set(after:=st)in*end.
assert(Ptr:Ya after(strlit "child")rv)by(unfold after,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity).
pose proof(YbQF 12(strlit "child")_(proj2 child_return_checks)after last _ rv Ptr Exec)as Value;injection Value as<-.
assert(Tick:clock b<>0)by(pose proof(YZU _ _ _ _ _ _ _ _ E);lia).
assert(Enter:QJ.entry_call b(strlit "frame_open")[Var Local(strlit "msg");Const(n2w 0)]Yfs ls sh)by(exists vs;auto).
pose proof(f_equal fst Data:memory t=memory z)as Exit;rewrite(YbRj _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ E A L Body Exec)in Exit.
pose proof(evaluate_clock _ _ _ _ Exec)as Tm.
pose proof(YA5 _ _ _ _ TailSite)as Clock;rewrite Run,Exec in Clock;cbn[snd]in Clock;assert(Tl:lower<=clock last)by lia.
destruct(Y1p input ctxt s0 k b ls sh mid child lower D Prior Saved Root Enter Body ltac:(unfold after in Tm;exact(N.le_trans _ _ _ Tl Tm)))as(Packet&Layout).
destruct(Yd3V s b msg Path Msg)as(Bm&Mem).
assert(Fb:YgX b msg te)by(unfold YgX,Yj in*;now rewrite Mem).
destruct(Yd3T input ctxt s0 k b ls sh mid child lower D Prior Saved Root Enter Body ltac:(unfold after in Tm;exact(N.le_trans _ _ _ Tl Tm))msg te Bm Fb)as(Link&Env&Heap).
assert(M:mapped start)by(split;[exact C|exact(YR guestAst _ s0 D)]).
pose proof(Y4E _ _ _ _ _ Path)as Steps;change(follows_route[seq_second;seq_second;declaration_tail;declaration_tail]Ych s root_open b)in Steps.
assert(Keys:forall key,List.In key(map strlit["bs";"ts";"heap_ptr"]) ->FLOOKUP(globals after)key=FLOOKUP(globals s)key).
{ intros key I;pose proof opening_group_keys as Checks;rewrite forallb_forall in Checks;specialize(Checks key I);unfold opening_group_key in Checks;apply Bool.andb_true_iff in Checks as[Prefix Open].
change(FLOOKUP(globals mid)key=FLOOKUP(globals s)key);rewrite(YbG key _(Ybx key 10)Yfs Open(set_locals ls(dec_clock b))mid _ Cb Body).
exact(YHs _ _ _ _ _ _ _(YP _ _ C _ _ Site)Prefix Steps). }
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
split;[exact(Y49 s after bs pl rows n bo arr tx log builder hp hp G Fr)|exists hp;split;[exact Fr|]].
intros fence first Warm;set(owns:=YS bs pl rows n bo arr tx log builder fence first).
pose proof(Yd8R s bs tx msg fence first owns Warm)as Handles.
destruct(Handles 152(or_introl eq_refl))as(tab&Addr&FitTab).
assert(Tabs:forall i,i=152 \/i=160 ->w2n(Yaa(memory b)msg i)+32<=scratchStart).
{ intros i I;destruct(Handles i I)as(q&Slot&Fit);unfold Yaa;rewrite Mem;unfold Yj in Slot;rewrite Slot;change(w2n q+32<=scratchStart);lia. }
assert(Slot:Yj b msg 152=Word tab)by(unfold Yj;rewrite Mem;exact Addr).
exact(Yd8Q input ctxt s0 k b ls sh mid child lower D Prior Saved Root Enter Body ltac:(unfold after in Tm;exact(N.le_trans _ _ _ Tl Tm))msg tab(proj1 Fb)Bm Slot Tabs).
Qed.
End Q6U.

Module QvT.
Import Qbf.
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
Import Qow QAN Qrq QtT Qaa QI3 QI9 QQj Qby QwF Qy9 QbI Qjp Qaj Qau.
Import SourceSemantics Parameters.
Import QaEr Qt1 QJJ Qqv Qjq QaF QQ7 QdR QaBO.

Import QgB QyC Q8M Qabs Qjs QE7.
Lemma YPf {F} raised(en t:state 64 F)ev msg te rv:
code en=Yi ->FLOOKUP(globals en)(strlit "ev")=Some(ValWord ev) ->memaddrs en(ev+n2w 112)%w ->Yj en ev 112=panSem.Word msg ->
Yj en msg 8=panSem.Word te ->Yj en te 152=panSem.Word(n2w 0) ->evaluate(YaY,en)=(Ydt raised rv,t) ->
exists st fin v,reached YaY en YaI st/\Yl st=Yl en/\
evaluate(YaI,st)=(Ydt raised v,fin) /\Yl t=Yl fin.
Proof.
intros C Ev Dom Msg Env Zero Run;rewrite depth_message_origin,Y6c in Run.
assert(Site:reached YaY en YboU en).
{ rewrite depth_message_origin;eapply reached_child;[apply reached_root|apply seq_right_run;rewrite evaluate_eqn;reflexivity]. }
unfold YboU in Run.
destruct(Yd7x _ _ _ _ _ _ _ _ Run)as(v&u&Read&Tail& ->).
rewrite(YeI en ev 112 msg Ev Dom Msg)in Read;injection Read as<-.
set(ms:=set_var(strlit "msg")(ValWord msg)en)in*.
assert(M:Ya ms(strlit "msg")msg)by(unfold ms;apply YaS).
assert(Here:reached YaY en YboT ms).
{ eapply reached_child;[exact Site|unfold YboU;apply dec_run;[apply(YeI en ev 112 msg Ev Dom Msg)|reflexivity]]. }
rewrite depth_environment_shape in Tail,Here.
destruct(Yd7x _ _ _ _ _ _ _ _ Tail)as(v&z&Rd&R& ->).
pose proof Rd as Raw;unfold Ykn in Rd;cbn[eval]in Rd;rewrite(Ybd ms _ _(n2w 8)M)in Rd;cbn[ValWord mem_load mem_load_f is_wf_shape]in Rd;destruct(classical_dec _)in Rd;[|discriminate Rd].
change(memory ms(msg+n2w 8)%w)with(Yj en msg 8)in Rd;rewrite Env in Rd;injection Rd as<-.
set(ts:=set_var(strlit "te")(ValWord te)ms)in*.
assert(A:reached YaY en(Seq depth_authorizations Yd3b)ts).
{ eapply reached_child;[exact Here|apply dec_run;[exact Raw|reflexivity]]. }
rewrite authorization_shape in A,R.
assert(Z:forall w,eval ts Yd3X=Some(ValWord w) ->w=n2w 0)by(intros w Test;apply(Yd3Z ts te w);[unfold ts;apply YaS|exact Zero|exact Test]).
pose proof(Yd7z raised _ _ _ _ _ _ _ _ A Z R)as S.
pose proof(Yd7y raised _ _ _ _ _ _ Z R)as Y.
change(evaluate(Seq Skip(Seq Yd80 Yd81),ts)=(Ydt raised rv,z))in Y;rewrite Y6c in Y.
assert(B:reached YaY en(Seq Yd80 Yd81)ts).
{ eapply reached_child;[exact S|apply seq_right_run;rewrite evaluate_eqn;reflexivity]. }
destruct(Yd83 raised ts z rv C Y)as(entry&fin&val&Visit&Frame&Exec&Exit).
exists entry,fin,val;split;[exact(Yn _ _ _ _ _ _ B Visit)|exact(conj Frame(conj Exec Exit))].
Qed.
End QvT.

Module Q5X.
Import Base Classical.
Import words alignment.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import Parameters.
Import QG QT QN QJ QQ QbO Qbv Qaf QU Qai QbH QmA Qky QYB QY QaO QgV QjW Qde QNo QgS QdT QY8 Qco.
Open Scope N_scope.
Local Opaque evaluate Yi.

Import finite_map.
Import panLang.
Import Qjw Qgj Qc6 Qdp Qjn Qae QZ Qad QZl Qaa Qdb.
Import SourceSemantics.
Import Qi2 QA4 QvJ QmW QaL QcI Qzo QfF Qac Qaj Qau Qap Q0t Qpx QEg Qr6 Qi1 QdQ Qfc.
Local Opaque guestAst.
Import Qab QdQ Qvn Qeh Qmb QNE QJ7 QyC Qbn QbZ QnP QbX Qao QaF Q0e Qb7 Qag Q5p Qjq QnO QaX QdG Qe3 Qdk Qac QbI Qrq Qf8 QT1 Q41 QSU QaQ QbQ QaH Qad Qav QPJ QrA QZ.
Import alignment.
Import QTh QTk QE7 Qf8 QEg Q15 Qfu.
Import lemmas.
Import asm.
Import panLang.
Import Qaab Qky QbD Qam Qbl Qax Qao Qc0 QaZ Qaw QL8 Qn4 QiB.
Local Opaque guestAst Yi evaluate.
Import QgB Qnk Qjs Qwe.
Lemma YEw {F} raised root(start s t:state 64 F)bind sh fn key tail callee psh val ret:
code s=Yi ->@Y83 F fn ->reached root start(DecCall bind sh fn[Var Local key]tail)s ->
FLOOKUP(code s)fn=Some([(strlit "addr",One)],(callee,psh)) ->Ya s key val ->
evaluate(DecCall bind sh fn[Var Local key]tail,s)=(Ydt raised ret,t) ->
exists en fin v post last,reached root start callee en/\Ya en(strlit "addr")val/\Yl en=Yl s/\evaluate(callee,en)=(Some(panSem.Return v),fin) /\reached root start tail post/\evaluate(tail,post)=(Ydt raised ret,last) /\Yl post=Yl fin/\Yl t=Yl last/\FLOOKUP(locals post)bind=Some v/\forall other,other<>bind ->FLOOKUP(locals post)other=FLOOKUP(locals s)other.
Proof.
intros Cs Safe At Decl K Run;destruct(Yd7w raised _ _ _ _ _ _ _ _ _ _ Cs Safe At Run)as(vs&p&ls&rt&v&z&u&Args&Lookup&Enter&Body&Post&Tail&Final).
cbn[extra.OPT_MMAP eval]in Args;unfold Ya in K;rewrite K in Args;injection Args as<-.
unfold lookup_code in Lookup;rewrite Decl in Lookup;destruct(_&&_)%bool in Lookup;[injection Lookup as<- <- <-|discriminate Lookup].
lazymatch type of Body with evaluate(_,?st)=_=>lazymatch type of Tail with evaluate(_,?post)=_=>exists st,z,v,post,u end end;split;[exact Enter|split;[reflexivity|split;[reflexivity|split;[exact Body|split;[exact Post|split;[exact Tail|split;[reflexivity|split;[exact Final|split;[cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide _);congruence|intros other Diff;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide _);congruence]]]]]]]]].
Qed.
Theorem YD7 {F} raised root(start en t:state 64 F)child msg ret:
reached root start YaI en ->
code en=Yi ->FLOOKUP(globals en)(strlit "ev")=Some(ValWord child) ->Yan en child 112 msg ->
Yd3n en msg ->evaluate(YaI,en)=(Ydt raised ret,t) ->
exists st last recipient,reached root start YGe st/\Yl st=Yl en/\Ya st(strlit "recipient")recipient/\
Yj en msg 24=panSem.Word recipient/\Ya st(strlit "msg")msg/\Yl t=Yl last/\evaluate(YGe,st)=(Ydt raised ret,last).
Proof.
intros At C Ev(D&Cell)Inputs Run.
rewrite dispatch_reads_message in Run,At;destruct(Yd7x raised _ _ _ _ _ _ _ Run)as(val&last&Read&Tail&Exit1).
pose proof Read as Rmsg.
rewrite(YeI en child 112 msg Ev D Cell)in Read;injection Read as<-.
set(s:=set_var(strlit "msg")(ValWord msg)en)in*.
assert(M:Ya s(strlit "msg")msg)by(unfold s,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity).
assert(Hit:reached root start YbR7 s)by(eapply reached_child;[exact At|apply dec_run;[exact Rmsg|reflexivity]]).
rewrite recipient_prefix in Tail,Hit.
pose proof(Yd7z raised root start s last _ _ _ ret Hit(fun w=>Yd3y s msg w M Inputs)Tail)as Decl.
pose proof(Yd7y raised s last YK3 Yd42 _ ret(fun w=>Yd3y s msg w M Inputs)Tail)as Past.
destruct(Yd7x raised _ _ _ _ _ _ _ Past)as(v&last2&Read2&Next&Exit2).
destruct(proj1 Inputs)as(ptr&_&Target&Rec).
assert(Value:v=ValWord ptr).
{ unfold Yd41 in Read2;cbn[eval]in Read2;rewrite(Ybd s _ _ _ M)in Read2.
cbn[ValWord mem_load mem_load_f is_wf_shape]in Read2;lazymatch type of Read2 with context[classical_dec ?X]=>destruct(classical_dec X)in Read2 end;[|discriminate Read2].
change(memory s(msg+n2w 32)%w=panSem.Word ptr)in Rec;rewrite Rec in Read2;now injection Read2. }
subst v.
set(u:=set_var(strlit "recipient")(ValWord ptr)s)in*.
assert(Mu:Ya u(strlit "msg")msg)by(unfold u,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact M).
assert(Bind:reached root start(DecCall(strlit "vz")One(strlit "u256_is_zero")[Yd3x](Seq(If Yd44 Yd43 Skip)YGe))u)by(eapply reached_child;[exact Decl|apply dec_run;[exact Read2|reflexivity]]).
destruct(Yd7w raised _ _ _ _ _ _ _ _ _ _(C:code u=Yi) (YhN(strlit "u256_is_zero")eq_refl)Bind Next)as(vs&pc&ls&rt&vz&z&last3&Args&Look&_&Call&Post&End&Exit3).
assert(Cu:code u=Yi)by exact C.
pose proof(Yd40 u z msg pc ls rt vs vz Cu Mu Inputs Args ltac:(rewrite<-Cu;exact Look)Call)as ->.
pose proof(Yai _ _ _ _ _ _ _ _ _ Cu YaJd Look)as ->.
pose proof(YB9(fun x:state 64 F=>x)(fun _=>false)ltac:(intros f H;discriminate H)
(Yh guestFn_u256_is_zero)eq_refl(set_locals ls(dec_clock u))z _ Cu Call)as Fr.
lazymatch type of End with evaluate(_,?post)=_=>exists post,last3,ptr end.
split;[eapply Yd7z;[exact Post| |exact End];intros w V;unfold Yd44 in V;cbn[eval set_var set_locals locals]in V;rewrite FLOOKUP_UPDATE in V;now injection V|].
split;[exact Fr|split;[unfold u,Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;reflexivity|split;[exact Target|]]].
split;[unfold Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact Mu|split;[rewrite Exit1;change(Yl last=Yl last3);rewrite Exit2;exact Exit3|]].
eapply Yd7y;[|exact End];intros w V;unfold Yd44 in V;cbn[eval set_var set_locals locals]in V;rewrite FLOOKUP_UPDATE in V;now injection V.
Qed.
End Q5X.

Module QPZ.
Import Qar Qbs Qaan QaA Qaq QaV Qgo Qai QfD QZ Qg5 QgX.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ Qaf QaN Qeq Qah QcG Qe0 Qfh QcU Qdu QbO Qbv QdN QU QaS Qdx QcY ProtectedGlobal Qby Qco Qax.
Open Scope N_scope.

Import Parameters.
Import Qa9 Qbk Qf2 QbE QbH QfC Qay Qam Qa1 Qag Qak QQ Qaa QbC QaT Qdb Qfs Qf1 Qdi QeB Qbx QaY QG Qa7 Qad Qae Qao QbN.
Import SourceSemantics.
Import Qab Qaj QcT Qey Qbd QbQ Qd2 QaQ QaH Qdp QZ Qbl QG Qc6 QdS QeK QcC.
Local Opaque guestAst Yi.
Import Qek.
Import lemmas.
Import Qau QY QU Qaw Qak QZ Qdm Qc8 QcE Qfz QaT Qbk QeL QbE Qfq Qf6 QdR Qf9 Qbl Qab Qam QcS Qag Qg8 Qgi Qg2 Qgc Qhe QfX Qhg QgW Qhi Qhb QgY Qhj Qha Qgz QgJ QeU QfS QgQ Qan Qhp Qhr QaM Qhf Qhn Qcq QhC Qhx Qhy Qge QaB QhD Qht QcQ Qg4 QdJ Qay QhG Qho Qg3 QgR QgU Qbr Qch Qea QbC Qfg Qav Qah QhJ Qb0 QeD Qhk Qgt QbV QhW Qb5 QhO Qd6 Qhc QhS Qg9 QhU QhX QhM QeQ Qfr Qcr QhK Qdw Qdq Qev Qac Qaz Qfx Qfe Qbb Qas Qca QeR Qes Qf3 QaC QbA QaW Qdc Qdz Qa5 QfL QhZ Qb2 Qaq.
Import alignment.
Import Qcl Qbs QfZ Qeb Qbt Qb1 Qgm QcF QiM Qkc QfQ Qao Qcs Qcv Qdy Qcq Qf7 Qgg QcB Qcw Qj0.
Import alignment.
Import QgK QcW.
Theorem Yd8T input ctxt s0 k sys en last lower bs pl rows n bo arr tx log builder msg fence first(owns:word 64->N->Prop)(Cover:forall b l,YS bs pl rows n bo arr tx log builder fence first b l ->owns b l)rv:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start(Yh guestFn_process_unchecked_system_transaction)sys ->
reached(Yh guestFn_process_unchecked_system_transaction)sys after_block_read en ->
YD QG.entry_call start lower ->YC QG.entry_call start lower ->
YaU en bs tx msg fence first owns ->w2n YG<=w2n bs ->
evaluate(after_block_read,en)=(Some(panSem.Return rv),last) ->lower<=clock last ->
YaU last bs tx msg fence first owns.
Proof.
intros D start Sys Site U P G Floor Run Time;pose proof(Yn _ _ _ _ _ _ Sys Site)as At.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YR guestAst _ s0 D)]).
pose proof(Yae _ _ _ D)as Base;pose proof(YP _ _(proj1 M)_ _ At)as C.
pose proof G as(hp&old&fresh&warm&Hp&Al&Hi&BsFit&TxFit&F0&F1&F2&Bs&Ts&Block&Tx&Warm&Gr&Unique&Bounds).
destruct(Ycwx input ctxt s0 k sys after_block_read en D Sys Site)as(owner&nib&B&Nib&Nlo);rewrite Bs in B;injection B as<-.
assert(Old:forall x,w2n bs<=w2n x ->w2n x+8<=w2n hp ->memory last x=memory en x).
{ intros x L H;apply(YjQ en last x rv C);[|exact Run].
apply(initialized_witness_word input ctxt s0 k en last hp nib x lower rv D At Hp Hi H Nib);try assumption;lia. }
destruct(Yho after_block_read en last(w2n hp)rv C eq_refl eq_refl eq_refl(ex_intro _ hp(conj Hp(conj(N.le_refl _)Hi)))Run)as(next&H&Span).
assert(Range:Ygd en).
{ exists hp;split;[exact Hp|unfold Ytn;change(w2n hp<=scratchStart)in Hi;assert(sourceBase<=w2n YG)by(vm_compute;discriminate);split;[lia|exact(conj Hi Al)]]. }
destruct(Yv5 QG.entry_call start 0(proj1 M)Base(Yvo start M Base)(after_block_read,en)At eq_refl _ _ Run Logic.I(N.le_0_l _)Range)as(other&Ptr&_&_&Align).
unfold Yo in H;rewrite H in Ptr;injection Ptr as<-.
destruct(evaluate_invariants _ _ _ _ Run)as(Dom&_&Byte&_).
assert(Gl:Y19 en last).
{ intros g In;pose proof witness_withdrawal_globals as All;rewrite forallb_forall in All;specialize(All g In);apply andb_true_iff in All as(OK&Check);exact(Yap _ _ OK(_,en)C Check _ _ Run). }
assert(BaseBs:88<=w2n bs)by(exact(proj1(Bounds bs 80(Cover _ _(or_introl(or_introl(or_introl(conj eq_refl eq_refl)))))))).
apply(Yd5I en last bs pl rows n bo arr tx log builder msg fence first owns Cover hp next(n2w 88) (w2n bs-88) (n2w 88) (w2n bs+80-88)G Hp H Align Span);try assumption.
- apply Gl;unfold YwA;cbn[List.map List.In];tauto.
- apply Gl;unfold YwA;cbn[List.map List.In];tauto.
- apply Cover;left;left;unfold Ybq;right;right;right;right;right;auto.
- apply N.le_refl.
- change(w2n(n2w 88:word 64))with 88;lia.
- left;change(w2n(n2w 88:word 64))with 88;lia.
- left;change(w2n(n2w 88:word 64))with 88;lia.
- left;change(w2n(n2w 88:word 64))with 88;lia.
- intros a Low End Away;change(w2n(n2w 88:word 64))with 88 in Away;apply Old;lia.
Qed.
End QPZ.

Module QYc.
Import QIl QPZ QaA QaV Qgo Qai QfD QZ Qg5 QgX.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ Qaf QaN Qeq Qah QcG Qe0 Qfh QcU Qdu QbO Qbv QdN QU QaS Qdx QcY ProtectedGlobal Qby Qco Qax.
Open Scope N_scope.

Import Parameters.
Import Qa9 Qbk Qf2 QbE QbH QfC Qay Qam Qa1 Qag Qak QQ Qaa QbC QaT Qdb Qfs Qf1 Qdi QeB Qbx QaY QG Qa7 Qad Qae Qao QbN.
Import SourceSemantics.
Import Qab Qaj QcT Qey Qbd QbQ Qd2 QaQ QaH Qdp QZ Qbl QG Qc6 QdS QeK QcC.
Local Opaque guestAst Yi.
Import Qek.
Import lemmas.
Import Qau QY QU Qaw Qak QZ Qdm Qc8 QcE Qfz QaT Qbk QeL QbE Qfq Qf6 QdR Qf9 Qbl Qab Qam QcS Qag Qg8 Qgi Qg2 Qgc Qhe QfX Qhg QgW Qhi Qhb QgY Qhj Qha Qgz QgJ QeU QfS QgQ Qan Qhp Qhr QaM Qhf Qhn Qcq QhC Qhx Qhy Qge QaB QhD Qht QcQ Qg4 QdJ Qay QhG Qho Qg3 QgR QgU Qbr Qch Qea QbC Qfg Qav Qah QhJ Qb0 QeD Qhk Qgt QbV QhW Qb5 QhO Qd6 Qhc QhS Qg9 QhU QhX QhM QeQ Qfr Qcr QhK Qdw Qdq Qev Qac Qaz Qfx Qfe Qbb Qas Qca QeR Qes Qf3 QaC QbA QaW Qdc Qdz Qa5 QfL QhZ Qb2 Qaq.
Import alignment.
Import Qcl Qbs QfZ Qeb Qbt Qb1 Qgm QcF QiM Qkc QfQ Qao Qcs Qcv Qdy Qcq Qf7 Qgg QcB Qcw Qj0.
Import alignment.
Import QgK QFb Qsm QiL QcW.
Theorem Yd8U input ctxt s0 k sys st last lower bs pl rows n bo arr tx log builder msg fence first(owns:word 64->N->Prop)(Cover:forall b l,YS bs pl rows n bo arr tx log builder fence first b l ->owns b l)target rv:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start(Yh guestFn_process_unchecked_system_transaction)sys ->
reached(Yh guestFn_process_unchecked_system_transaction)sys block_lookup_tail st ->
YD QG.entry_call start lower ->YC QG.entry_call start lower ->
YaU st bs tx msg fence first owns ->w2n YG<=w2n bs ->
Ya st(strlit "addr")target ->w2n target+20<=dimword 64 ->
(forall a,Ycy target 20 a ->exists b len,owns b len/\YB b len a) ->
evaluate(block_lookup_tail,st)=(Some(panSem.Return rv),last) ->lower<=clock(snd(evaluate(Yh guestFn_process_unchecked_system_transaction,sys))) ->
YaU last bs tx msg fence first owns.
Proof.
intros D start Sys Site U P G Floor Addr Fit Query Run Time.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YR guestAst _ s0 D)]).
pose proof(path_mapped _ _ _ _ M(Yn _ _ _ _ _ _ Sys Site))as Ms.
destruct(Yph _ _ st last target rv Site(proj1 Ms)Addr Run)as[Eq|(en&fin&before&done_&v&AtMark&Entry&Key&Mark&Next&_&AtW&Read&Exit)].
- change(YaU(Yl last)bs tx msg fence first owns);rewrite Eq;exact G.
- assert(MarkG:YaU en bs tx msg fence first owns)by(change(YaU(Yl en)bs tx msg fence first owns);rewrite Entry;exact G).
assert(Me:mapped en)by(change(mapped(Yl en));rewrite Entry;exact Ms).
destruct(Yd5H en fin bs pl rows n bo arr tx log builder msg fence first owns Cover target v Me MarkG Fit Query Key Mark)as(Fin&Kept).
assert(Gw:YaU before bs tx msg fence first owns)by(change(YaU(Yl before)bs tx msg fence first owns);rewrite Next;exact Fin).
pose proof(YaO _ _ _ _ AtW)as End;rewrite Read in End;cbn[snd]in End.
pose proof(Yd8T input ctxt s0 k sys before done_ lower bs pl rows n bo arr tx log builder msg fence first owns Cover rv D Sys AtW U P Gw Floor Read ltac:(lia))as Gt.
change(YaU(Yl last)bs tx msg fence first owns);rewrite Exit;exact Gt.
Qed.
End QYc.

Module QOg.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import QN QT QJ QG QQ Qeb QbQ QaQ QcC QeT Qad Qae Qac QaH QU Qaq Qfj QZ QY.
Open Scope N_scope.
Local Opaque evaluate Yi.

Import Qdp QfK Qgf Qgb Qg0 Qi9 QBI Qdz QdM QcN Qgj Qc6 QaG Qqr QpF Qlt Qdj QfB.
Import lemmas.
Import Qbo QaB Qfl Qaw QvH Qlt.
Import panLang.
Import Qno Qfj Qb2 Qah Qve.
Import Parameters.
Import alignment.
Import Qfk QaY QiB Qcw QzI Qdn QaW.
Local Abbreviation code_row:=(Build_record_table 40 52 56 8).
Import QeK Qaq Qgb Qbf Qam Q0d QLu Qbg Qag Qaf Qab QdI Qu0 QcI QbD QgB.
Local Abbreviation getcode:=(Yh guestFn_get_code).
Import QMt QkZ Qbc Q85 QP4 QDZ Qvp Q5k QgK QgG Q8e Qb1 Qaz QaA Qa8 QcW QIl Qaq.
Definition message_external_word(msg a:word 64):=YB msg 176 a \/w2n Yz<=w2n a.
Lemma message_external_region {F}(s:state 64 F)bs tx msg fence first owns a:
YaU s bs tx msg fence first owns ->owns fence(w2n first-w2n fence) ->message_external_word msg a ->YHb owns a/\w2n tx<=w2n a.
Proof.
intros(hp&old&fresh&warm&H&Al&Hi&Bf&Tf&Mf&Top&First&_)Reg[Cell|High].
- destruct Cell as(L&E);split;[left;exists fence,(w2n first-w2n fence);split;[exact Reg|split;lia]|lia].
- split;[now right|lia].
Qed.
Theorem Yd8V {F}(s t:state 64 F)bs pl rows n bo arr tx log builder msg fence first(owns:word 64->N->Prop)(Cover:forall b l,YS bs pl rows n bo arr tx log builder fence first b l ->owns b l)ret:
let buf:=YE bs in mapped s ->YaU s bs tx msg fence first owns ->
FLOOKUP(globals s)(strlit "sk_buf")=Some(ValWord buf) ->w2n bs+80<=w2n buf ->w2n buf+64<=w2n tx ->
evaluate(getcode,s)=(Some(panSem.Return ret),t) ->YaU t bs tx msg fence first owns/\forall a,message_external_word msg a ->memory t a=memory s a.
Proof.
intros buf M G Buf Lo Floor Run.
pose proof(proj1(evaluate_invariants _ _ _ _ Run))as Dom.
pose proof(proj1(proj2(proj2(evaluate_invariants _ _ _ _ Run))))as Byte.
destruct(YNO _(YbQ 8)_ _ _(proj1 get_code_read_prefix)s t ret(proj1 M)Run)
as[Data|(en&last&At&Body&Before&Final)].
- split;[|intros;now rewrite(f_equal fst Data:memory t=memory s)].
exact(Yd5K s t bs pl rows n bo arr tx log builder msg fence first owns Cover G Data Dom Byte).
- pose proof(path_mapped _ _ _ _ M At)as Me.
assert(De:memaddrs en=memaddrs s)by(rewrite(proj2 Me);exact(eq_sym(proj2 M))).
assert(Be:be en=be s).
{ clear -At;induction At;[reflexivity|];rewrite<-IHAt;destruct H;try reflexivity;try match goal with E:evaluate(_,_) = (_,_) |- _=>exact(proj1(proj2(proj2(evaluate_invariants _ _ _ _ E))))end. }
pose proof(Yd5K s en bs pl rows n bo arr tx log builder msg fence first owns Cover G Before De Be)as Ge0.
rewrite(proj1 code_insert_suffix)in Body.
destruct(Ya8 _ _ _ _ _ _ _ _ Body)as(vs&b&ls&rt&val&z&last' &A&L&Make&Tail&Close).
destruct(Ye9 val(Yo1 _ _ _ _ _ _ _ _ _ _ _ _ _ Body A L Make))as[key ->].
assert(Fn:FLOOKUP Yi(strlit "sk_make")=Some([(strlit "addr",One);(strlit "key",One)],(Yh guestFn_sk_make,One)))by(vm_compute;reflexivity).
pose proof(Yai _ _ _ _ _ _ _ _ _(proj1 Me)Fn L)as ->.
pose proof(f_equal snd Before:globals en=globals s)as Ge.
lazymatch type of Make with evaluate(_,?entry)=_=>
assert(Sk:FLOOKUP(globals entry)(strlit "sk_buf")=Some(ValWord buf))by(change(FLOOKUP(globals en)(strlit "sk_buf")=Some(ValWord buf));rewrite Ge;exact Buf);
pose proof(YPP entry z buf(ValWord key)(proj1 Me)Sk ltac:(pose proof(w2n_lt tx);lia)Make)as Id;assert(EqualKey:key=buf)by(now injection Id);
destruct(Yjp entry z buf(ValWord key)(proj1 Me)Sk ltac:(pose proof(w2n_lt tx);lia)Make)as(Gz&Around);
pose proof(Yd5J entry z bs pl rows n bo arr tx log builder msg fence first owns Cover Ge0(conj Lo Floor)Gz(proj1(evaluate_invariants _ _ _ _ Make)) (proj1(proj2(proj2(evaluate_invariants _ _ _ _ Make))))Around)as Gz0 end.
lazymatch type of Tail with evaluate(_,?bound)=_=>set(u:=bound)in*end.
destruct(YaD(YdX 40 "k")_ _ _ _ eq_refl Tail)as(mid&Write&Last).
assert(Mu:mapped u)by exact(YQ _ _ _ _ Make Me).
assert(Key:Ya u(strlit "k")buf)by(rewrite<-EqualKey;unfold u;apply YaS).
destruct(Yd5L u mid bs pl rows n bo arr tx log builder msg fence first owns Cover Mu Gz0 ltac:(change(w2n buf+64<=dimword 64);pose proof(w2n_lt tx);lia)Key Write)as(Gm&Wm).
pose proof(YQ _ _ _ _ Write Mu)as Mm;pose proof(YQ _ _ _ _ Run M)as Mt.
pose proof(Ydk _(YbQ 8)YId(proj2 code_insert_suffix)_ _ _(proj1 Mm)Last)as LastData.
assert(All:Yy t=Yy mid)by(rewrite Final,Close;exact LastData).
pose proof(f_equal fst All:memory t=memory mid)as Mem;pose proof(f_equal snd All:globals t=globals mid)as Gl.
split.
2:{ intros a Cell;destruct(message_external_region s bs tx msg fence first owns a G(Cover _ _(or_intror(conj eq_refl eq_refl)))Cell)as(Obs&Bound).
rewrite Mem,(Wm a Obs);change(memory z a=memory s a);rewrite(Around a)by(right;lia);exact(f_equal(fun p=>fst p a)Before). }
apply(Yd5K mid t bs pl rows n bo arr tx log builder msg fence first owns Cover Gm All);[now rewrite(proj2 Mt),(proj2 Mm)|].
pose proof(proj1(proj2(proj2(evaluate_invariants _ _ _ _ Write))))as Bm;pose proof(proj1(proj2(proj2(evaluate_invariants _ _ _ _ Make))))as Bz.
rewrite Byte,Bm;change(be s=be z);rewrite Bz;exact(eq_sym Be).
Qed.
Theorem Yd8W {F}(s t:state 64 F)bs pl rows n bo arr tx log builder msg fence first(owns:word 64->N->Prop)(Cover:forall b l,YS bs pl rows n bo arr tx log builder fence first b l ->owns b l)ret:
let buf:=YE bs in mapped s ->YaU s bs tx msg fence first owns ->
FLOOKUP(globals s)(strlit "sk_buf")=Some(ValWord buf) ->w2n bs+80<=w2n buf ->w2n buf+64<=w2n tx ->
evaluate(getcode,s)=(Some(panSem.Return ret),t) ->YaU t bs tx msg fence first owns.
Proof. intros buf M G K L H R;exact(proj1(Yd8V s t bs pl rows n bo arr tx log builder msg fence first owns Cover ret M G K L H R)). Qed.
End QOg.

Module QMe.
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
Import QN QT QU QaD Qaw QQ Qag QcD QaP QaO Qae QbJ QaG QZ QgT Qfl QdT Qdd Qbf QaK Qad.

Open Scope N_scope.
Local Opaque evaluate Yi.

Import QgB QaH QoK QcN QJ QaN QXl Quz Qeb QaB Qn4 QaW Qac.
Local Abbreviation optional_tail:=(YmO(Yh guestFn_get_account_optional)).
Local Abbreviation pre:=(Yh guestFn_get_pre_state_account_optional).
Lemma Yx3 {F} root(start s t:state 64 F)target ret:
reached root start optional_tail s ->code s=Yi ->Ya s(strlit "addr")target ->
evaluate(optional_tail,s)=(Some(panSem.Return ret),t) ->
Yl t=Yl s \/exists m z f v,Ya m(strlit "addr")target/\Yl m=Yl s/\evaluate(YdX 8 "addr",m)=(None,z) /\reached root start(YmO pre)z/\evaluate(YmO pre,z)=(Some(panSem.Return v),f) /\Yl t=Yl f.
Proof.
intros At C K Run.
destruct(YJS _ _ _ _ _ _ _ _ _ _ At Run)as(vs&p&ls&rt&val&mid&last&A&L&_&Get&Post&Tail&Final).
assert(D:FLOOKUP Yi(strlit "htab_get")=Some([(strlit "t",One);(strlit "key",One)],(Yh guestFn_htab_get,Comb[One;One])))by(vm_compute;reflexivity).
pose proof(Yai _ _ _ _ _ _ _ _ _ C D L)as ->.
lazymatch type of Get with evaluate(_,?st)=_=>pose proof(Yyj st mid val C Get)as Frame end.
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
assert(Db:FLOOKUP Yi(strlit "get_pre_state_account_optional")=Some([(strlit "addr",One)],(pre,One)))by(vm_compute;reflexivity).
assert(Ca:code after=Yi)by(change(code mid=Yi);rewrite(evaluate_code_invariant _ _ _ _ Get);exact C).
assert(Cont:reached root start cont after).
{ eapply reached_child;[exact Post|apply seq_right_run;rewrite evaluate_eqn;cbn[evaluate_body];rewrite Test,Hit;rewrite evaluate_eqn;reflexivity]. }
destruct(YcUZ root start after last _ _ _ _ _ target _ ret Cont ltac:(rewrite Ca;exact Db)Addr Tail)as(m&f&v&Pre&Key&E&Body&Forward).
rewrite(proj2 installed_account_marks)in Body,Pre.
destruct(YaD(YdX 8 "addr")_ _ _ _ eq_refl Body)as(z&Mark&Rest).
exists m,z,f,v;split;[exact Key|split;[rewrite E;exact Frame|split;[exact Mark|split;[eapply reached_child;[exact Pre|apply seq_right_run;exact Mark]|split;[exact Rest|now rewrite Final,Forward]]]]].
Qed.
End QMe.

Module Qac3.
Import QIl QPZ QaA QaV Qgo Qai QfD QZ Qg5 QgX.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ Qaf QaN Qeq Qah QcG Qe0 Qfh QcU Qdu QbO Qbv QdN QU QaS Qdx QcY ProtectedGlobal Qby Qco Qax.
Open Scope N_scope.

Import Parameters.
Import Qa9 Qbk Qf2 QbE QbH QfC Qay Qam Qa1 Qag Qak QQ Qaa QbC QaT Qdb Qfs Qf1 Qdi QeB Qbx QaY QG Qa7 Qad Qae Qao QbN.
Import SourceSemantics.
Import Qab Qaj QcT Qey Qbd QbQ Qd2 QaQ QaH Qdp QZ Qbl QG Qc6 QdS QeK QcC.
Local Opaque guestAst Yi.
Import Qek.
Import lemmas.
Import Qau QY QU Qaw Qak QZ Qdm Qc8 QcE Qfz QaT Qbk QeL QbE Qfq Qf6 QdR Qf9 Qbl Qab Qam QcS Qag Qg8 Qgi Qg2 Qgc Qhe QfX Qhg QgW Qhi Qhb QgY Qhj Qha Qgz QgJ QeU QfS QgQ Qan Qhp Qhr QaM Qhf Qhn Qcq QhC Qhx Qhy Qge QaB QhD Qht QcQ Qg4 QdJ Qay QhG Qho Qg3 QgR QgU Qbr Qch Qea QbC Qfg Qav Qah QhJ Qb0 QeD Qhk Qgt QbV QhW Qb5 QhO Qd6 Qhc QhS Qg9 QhU QhX QhM QeQ Qfr Qcr QhK Qdw Qdq Qev Qac Qaz Qfx Qfe Qbb Qas Qca QeR Qes Qf3 QaC QbA QaW Qdc Qdz Qa5 QfL QhZ Qb2 Qaq.
Import alignment.
Import Qcl Qbs QfZ Qeb Qbt Qb1 Qgm QcF QiM Qkc QfQ Qao Qcs Qcv Qdy Qcq Qf7 Qgg QcB Qcw Qj0.
Import alignment.
Import QgK QFb Qsm QiL QYc QOg QAn Qa8 QMe Qxj QBs Qca Qx1 QgG Qbo QcW.
Theorem Yd8X input ctxt s0 k sys ex ef target value lower bs pl rows n bo arr tx log builder msg fence first(owns:word 64->N->Prop)(Cover:forall b l,YS bs pl rows n bo arr tx log builder fence first b l ->owns b l):
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start(Yh guestFn_process_unchecked_system_transaction)sys ->
reached(Yh guestFn_process_unchecked_system_transaction)sys(Yh guestFn_ext_code_of)ex ->
YD QG.entry_call start lower ->YC QG.entry_call start lower ->
lower<=clock(snd(evaluate(Yh guestFn_process_unchecked_system_transaction,sys))) ->
YaU ex bs tx msg fence first owns ->Yaj bs tx ->w2n YG<=w2n bs ->
Ya ex(strlit "addr")target ->w2n target+20<=dimword 64 ->
(forall a,Ycy target 20 a ->exists b len,owns b len/\YB b len a) ->
evaluate(Yh guestFn_ext_code_of,ex)=(Some(panSem.Return value),ef) ->
YaU ef bs tx msg fence first owns.
Proof.
intros D start Sys Site U P Time G Order Floor Key Fit Query Run.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YR guestAst _ s0 D)]).
pose proof(path_mapped _ _ _ _ M(Yn _ _ _ _ _ _ Sys Site))as Me.
destruct(YcvF _ _ ex ef target value(reached_root _ _) (proj1 Me)Key Run)
as(mark&after&result&rv&lookup&codefin&cv&Addr&Entry&Mark&After&Tail&Visit&Code&CodeAddr&Exit&_&_&Memory&_).
assert(Gm:YaU mark bs tx msg fence first owns)by(change(YaU(Yl mark)bs tx msg fence first owns);rewrite Entry;exact G).
assert(Mm:mapped mark)by(change(mapped(Yl mark));rewrite Entry;exact Me).
set(row:=Build_record_table 8 20 24 32).
destruct(Yd5F mark after bs pl rows n bo arr tx log builder msg fence first owns Cover row target "addr" Mm Gm(or_introl eq_refl)Addr Fit Query Mark)as(Ga&_).
assert(Ka:Ya after(strlit "addr")target)by(destruct(Yc1 mark after None _ _ Mark)as(pc&l&sh&v&fin&En&Ev&Eq&Names);unfold Ya;rewrite Names;exact Addr).
pose proof(path_mapped _ _ _ _ Me After)as Ma.
assert(Gr:YaU result bs tx msg fence first owns).
{ destruct(Yx3 _ _ after result target rv After(proj1 Ma)Ka Tail)as[Hit|(m&z&last&v&A&Fm&W&Where&Read&Final)].
- change(YaU(Yl result)bs tx msg fence first owns);rewrite Hit;exact Ga.
- assert(G2:YaU m bs tx msg fence first owns)by(change(YaU(Yl m)bs tx msg fence first owns);rewrite Fm;exact Ga).
assert(M2:mapped m)by(change(mapped(Yl m));rewrite Fm;exact Ma).
destruct(Yd5F m z bs pl rows n bo arr tx log builder msg fence first owns Cover row target "addr" M2 G2(or_introl eq_refl)A Fit Query W)as(G3&_).
assert(K3:Ya z(strlit "addr")target)by(destruct(Yc1 m z None _ _ W)as(pc&l&sh&w&fin&En&Ev&Eq&Names);unfold Ya;rewrite Names;exact A).
pose proof(Yd8U input ctxt s0 k sys z last lower bs pl rows n bo arr tx log builder msg fence first owns Cover target v D Sys(Yn _ _ _ _ _ _ Site Where)U P G3 Floor K3 Fit Query Read Time)as End.
change(YaU(Yl result)bs tx msg fence first owns);rewrite Final;exact End. }
pose proof Gr as(hp&old&fresh&warm&H&Al&Hi&_&_&_&_&_&BG&_).
destruct(Memory hp Me H Hi)as(next&Hn&Span&Ts&Dom&Byte&Old).
pose proof(Yn _ _ _ _ _ _ Site Visit)as Lookup;pose proof(Yn _ _ _ _ _ _ Sys Lookup)as Root.
pose proof(YXY start lookup next M(Yae _ _ _ D)Root Hn)as An.
destruct(Ymz input ctxt s0 k sys _ lookup D Sys Lookup)as(owner&BsL&Buf).
pose proof G as(h&o&f&warm0&_&_&_&_&_&_&_&_&B0&_).
assert(B:FLOOKUP(globals lookup)(strlit "bs")=FLOOKUP(globals ex)(strlit "bs"))by(exact(proj2(Yak _ _(proj1 Qc8.block_pointer_after_init) (Yh guestFn_ext_code_of)ex _ lookup(proj1 Me)eq_refl Visit))).
rewrite B,B0 in BsL;injection BsL as<-.
assert(Gl:YaU lookup bs tx msg fence first owns).
{ apply(YHg result lookup bs tx msg fence first owns hp next);try assumption;now rewrite B,B0,BG. }
pose proof(Yd8W lookup codefin bs pl rows n bo arr tx log builder msg fence first owns Cover cv(path_mapped _ _ _ _ M Root)Gl Buf(proj1 Order)(proj2 Order)Code)as End.
change(YaU(Yl ef)bs tx msg fence first owns);rewrite Exit;exact End.
Qed.
End Qac3.

Module Qac4.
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
Import Qow QAN Qrq QtT Qaa QI3 QI9 QQj Qby QwF Qy9 QbI Qjp Qaj Qau.
Import SourceSemantics Parameters.
Import QaEr Qt1 QJJ Qqv QCk QNs QNJ Qtm QQv QaEu QaO QaEv QaEw QaF Qjq QiW QaMt Qbn Qabu.

Import asm.
Import QKg QbL QaB.
Import panLang.
Import QVW QBJ QZX QiB.
Definition Yn2:=local_tail Yjd.
Example delegated_result_site:Yjd=DecCall(strlit "dcode")(Comb[One;One])(strlit "ext_code_of")[Var Local(strlit "daddr")]Yn2.
Proof. reflexivity. Qed.
Example delegated_stores_checked:YeR Y0P(fun _=>false)Yn2=true.
Proof. vm_compute;reflexivity. Qed.
End Qac4.

Module Qac5.
Import Base Classical.
Import words alignment.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import Parameters.
Import QG QT QN QJ QQ QbO Qbv Qaf QU Qai QbH QmA Qky QYB QY QaO QgV QjW Qde QNo QgS QdT QY8 Qco.
Open Scope N_scope.
Local Opaque evaluate Yi.

Import finite_map.
Import panLang.
Import Qjw Qgj Qc6 Qdp Qjn Qae QZ Qad QZl Qaa Qdb.
Import SourceSemantics.
Import Qi2 QA4 QvJ QmW QaL QcI Qzo QfF Qac Qaj Qau Qap Q0t Qpx QEg Qr6 Qi1 QdQ Qfc.
Local Opaque guestAst.
Import Qab QdQ Qvn Qeh Qmb QNE QJ7 QyC Qbn QbZ QnP QbX Qao QaF Q0e Qb7 Qag Q5p Qjq QnO QaX QdG Qe3 Qdk Qac QbI Qrq Qf8 QT1 Q41 QSU QaQ QbQ QaH Qad Qav QPJ QrA QZ.
Import alignment.
Import QTh QTk QE7 Qf8 QEg Q15 Qfu.
Import lemmas.
Import asm.
Import panLang.
Import Qaab Qky QbD Qam Qbl Qax Qao Qc0 QaZ Qaw QL8 Qn4 QiB.
Local Opaque guestAst Yi evaluate.
Import QgB QaN QO8 Qac QZX QtT QBJ Qbo Qa0 Qae Qad Qo0 Qbc QdI Qabv QaH QcN Qii Qbg Qak Qag.

Import QeT QVW QaQ QcC Qqr Qlt QaB QhR Qc0.
Definition warm_mark_args:list(exp 64):=[Ygk 168;Var Local(strlit "addr");Const(n2w 1)].
Definition warm_mark:=Call(Some(None,None))(strlit "htab_set")warm_mark_args.


Import QcW QgD QaA Qdz Qa5 QaW Qb2 Qaq QAn Q63 Qap.
Lemma returning_delegation_fee {F}(s t:state 64 F)child fee:
mapped s ->FLOOKUP(globals s)(strlit "ev")=Some(ValWord child) ->evaluate(Yd8F fee,s)=(None,t) ->
locals t=locals s/\globals t=globals s/\forall a,a<>(child+n2w 64)%w ->a<>(child+n2w 184)%w ->memory t a=memory s a.
Proof.
intros M Ev Charge;destruct(Yc1 s t None _ _ Charge)as(pc&l&sh&rv&done_& (vals&_&L&_) &Call&Fr&Names).
assert(Fee:FLOOKUP Yi(strlit "charge_gas")=Some([(strlit "amount",One)],(Yh guestFn_charge_gas,One)))by(vm_compute;reflexivity).
unfold lookup_code in L;rewrite(proj1 M),Fee in L;destruct(_&&_)%bool in L;[injection L as<- _<-|discriminate L].
destruct(YJV(set_locals l(dec_clock s))done_ child rv Ev Call)as(G&Word).
split;[exact Names|split;[change(globals(Yl t)=globals s);now rewrite Fr|intros a A B;change(memory(Yl t)a=memory s a);rewrite Fr;exact(Word a A B)]].
Qed.
Lemma Yd8Y {F}(s t:state 64 F)child fee bs tx msg fence first owns tab:
mapped s ->YH child ->FLOOKUP(globals s)(strlit "ev")=Some(ValWord child) ->
Yan s child 168 tab ->Yj s msg 152=Word tab ->YaU s bs tx msg fence first owns ->
evaluate(Yd8F fee,s)=(None,t) ->
YaU t bs tx msg fence first owns/\locals t=locals s/\globals t=globals s/\Yan t child 168 tab/\Yj t msg 152=Word tab.
Proof.
intros M Fr Ev(D&Cell)Slot G E;destruct(returning_delegation_fee s t child fee M Ev E)as(Names&Gl&W).
pose proof G as(hp&old&fresh&warm&H&Al&Hi&L1&L2&L3&L4&L5&_).
pose proof(evaluate_invariants _ _ _ _ E)as(Dom&_&Byte&_).
assert(Off:forall i,i<=200 ->w2n(child+n2w i)%w=w2n child+i)by(intros i I;rewrite Yq by(pose proof(proj1(proj2 Fr))as Cap;change(w2n child+280<=2965299200)in Cap;change(dimword 64)with 18446744073709551616;lia);reflexivity).
pose proof(proj1 Fr)as Floor;change(w2n hp<=scratchStart)in Hi.
assert(Prefix:forall a,w2n a+8<=w2n hp ->memory t a=memory s a)by(intros a Bound;apply W;intro Eq;apply(f_equal w2n)in Eq;rewrite Off in Eq by lia;lia).
split.
- refine(YHg s t bs tx msg fence first owns hp hp G H _ Al(conj(N.le_refl _)Hi) (f_equal(fun g=>FLOOKUP g(strlit "bs"))Gl) (f_equal(fun g=>FLOOKUP g(strlit "ts"))Gl)Dom Byte Prefix).
unfold Yo;rewrite Gl;exact H.
- split;[exact Names|split;[exact Gl|split]].
+split;[now rewrite Dom|unfold Yj;rewrite W;[exact Cell| |];intro Eq;apply(f_equal w2n)in Eq;rewrite !Off in Eq by lia;lia].
+unfold Yj;rewrite Prefix;[exact Slot|rewrite Yq by(pose proof(w2n_lt hp);lia);lia].
Qed.
End Qac5.

Module Qac6.
Import Base Classical.
Import words.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import Ast.
Import Qas QhZ Qa5 QU Qad Qae Qio Qaq Qb2 QfK Qdj QG QQ QN QT QJ Qaf Qab.
Open Scope N_scope.
Local Opaque evaluate Yi.

Lemma Yd8Z {F}(s t:state 64 F)hp item key value ret base len:
YaB s hp item ->mapped s ->Yo s hp ->w2n hp<=w2n Yz ->
Ya s(strlit "t")(Yx item) ->Ya s(strlit "key")key ->Ya s(strlit "value")value ->
88<=w2n base ->24<=len ->w2n base+len<=w2n hp ->
(forall b bytes,YZ item b bytes ->YU base len b bytes) ->
evaluate(Yh guestFn_htab_set,s)=(Some(panSem.Return ret),t) ->
forall a,YB base len a ->memory t a=memory s a.
Proof.
intros(Floor&Width&Stride&Content)M H Limit T K V Lo Size Hi Apart Run.
pose proof(Yha _ _ _ _ _ _ Content Floor Stride
(Yx item)88(or_introl(conj eq_refl eq_refl)))as(_&_&Table).
destruct Content as(Min&_&_&_&_&Shape).
assert(Cap:2<=YcZ(table_arrays_at item))by(unfold YcZ;nia).
assert(Outside:YnB base len(Yx item)(array_keys(table_arrays_at item))
(array_nodes(table_arrays_at item))(array_order(table_arrays_at item))
(YcZ(table_arrays_at item))(table_stride item)).
{ unfold YnB;repeat split;apply Apart;unfold YZ,YJQ,YtE;auto 8. }
destruct Shape as[(Layout&Header&Empty)|(pos&next&Route&Range&Twice)].
- refine(Yble s t(Yx item)_ _ _(n2w 0)
(Yau item)(table_stride item)_(n2w 1)hp key value ret base len
M H Table Limit Cap T K V _ Lo Size Hi Outside Run).
left;split;[exact Empty|split;[exact Header|split;[|split;[|exact Layout]]]];change(w2n(n2w 0:word 64))with 0||change(w2n(n2w 1:word 64))with 1;lia.
- refine(Yble s t(Yx item)_ _ _ pos
(Yau item)(table_stride item)_ next hp key value ret base len
M H Table Limit Cap T K V _ Lo Size Hi Outside Run).
right;split;[exact Width|split;[exact Route|lia]].
Qed.
End Qac6.

Module Qac7.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem.
Import Qac6 Q63 QcW QaA Qas QaW Qbt Qbb QfZ Qa5 Qio Qdj QfK QBa Qaq Qad Qae QaH QVW Qac QU QY QN QJ Qaf QQ QG.
Open Scope N_scope.
Local Opaque evaluate.

Theorem Yd8a {F}(s t:state 64 F)child tab key bs tx msg fence first owns hp base len:
mapped s ->Ya s(strlit "daddr")key ->FLOOKUP(globals s)(strlit "ev")=Some(ValWord child) ->
Yan s child 168 tab ->Yj s msg 152=Word tab ->
YaU s bs tx msg fence first owns ->Yo s hp ->
88<=w2n base ->24<=len ->w2n base+len<=w2n tab ->
evaluate(delegated_warm,s)=(None,t) ->
forall a,YB base len a ->memory t a=memory s a.
Proof.
intros M K Ev Frame Slot G H Low Length Below Run.
destruct(Yd8G s t child tab key M K Ev Frame Run)
as(setter&last&rv&Input&Output&_&T&Key&V&SetRun).
destruct G as(h&old&fresh&warm&Ptr&A&Limit&Bs&Tx&Msg&Top&End
&Bg&Tg&Block&Tr&Warm&Group&Unique&Bounds).
unfold Yo in Ptr,H;rewrite H in Ptr;injection Ptr as<-.
destruct(Ybl _ _ _ _ _ Warm(or_introl eq_refl))as(pre&item&post&Found&Row).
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
pose proof(Yha _ _ _ _ _ _ Content B S(Yx item)88
(or_introl(conj eq_refl eq_refl)))as(_&_&EndTab).
rewrite Addr;split;[exact EndTab|].
destruct Content as(_&_&_&_&_&Shape).
assert(HasLayout:exists pos,YdE s(Yx item)
(array_keys(table_arrays_at item))(array_nodes(table_arrays_at item))(array_order(table_arrays_at item))
pos(Yau item)(table_stride item)(YcZ(table_arrays_at item))).
{ destruct Shape as[(Lay&_)|(pos&next& ((Lay&_) &_) &_)];eauto. }
destruct HasLayout as(pos& (B0&N0&O0) &K0&K1&_).
intros b width[(-> & ->)|[(-> & ->)|[(-> & ->)|(-> & ->)]]];lia. }
assert(Away:forall b bytes,YZ item b bytes ->YU base len b bytes).
{ intros b bytes Seg;left;pose proof(proj2 LowTable b bytes Seg);lia. }
intros a Cell;change(memory(Yl t)a=memory(Yl s)a);rewrite Output,<-Input.
exact(Yd8Z setter last hp item key(n2w 1)rv base len R Ms P Limit
ltac:(now rewrite<-Addr)Key V Low Length ltac:(pose proof(proj1 LowTable);lia)Away SetRun a Cell).
Qed.
End Qac7.

Module Qac8.
Import Base Classical.
Import words alignment.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import Parameters.
Import QG QT QN QJ QQ QbO Qbv Qaf QU Qai QbH QmA Qky QYB QY QaO QgV QjW Qde QNo QgS QdT QY8 Qco.
Open Scope N_scope.
Local Opaque evaluate Yi.

Import finite_map.
Import panLang.
Import Qjw Qgj Qc6 Qdp Qjn Qae QZ Qad QZl Qaa Qdb.
Import SourceSemantics.
Import Qi2 QA4 QvJ QmW QaL QcI Qzo QfF Qac Qaj Qau Qap Q0t Qpx QEg Qr6 Qi1 QdQ Qfc.
Local Opaque guestAst.
Import Qab QdQ Qvn Qeh Qmb QNE QJ7 QyC Qbn QbZ QnP QbX Qao QaF Q0e Qb7 Qag Q5p Qjq QnO QaX QdG Qe3 Qdk Qac QbI Qrq Qf8 QT1 Q41 QSU QaQ QbQ QaH Qad Qav QPJ QrA QZ.
Import alignment.
Import QTh QTk QE7 Qf8 QEg Q15 Qfu.
Import lemmas.
Import asm.
Import panLang.
Import Qaab Qky QbD Qam Qbl Qax Qao Qc0 QaZ Qaw QL8 Qn4 QiB.
Local Opaque guestAst Yi evaluate.
Import QgB QaN QO8 Qac QZX QtT QBJ Qbo Qa0 Qae Qad Qo0 Qbc QdI Qabv QaH QcN Qii Qbg Qak Qag.

Import QeT QVW QaQ QcC Qqr Qlt QaB QhR Qc0.
Definition warm_mark_args:list(exp 64):=[Ygk 168;Var Local(strlit "addr");Const(n2w 1)].
Definition warm_mark:=Call(Some(None,None))(strlit "htab_set")warm_mark_args.


Import QcW QgD QaA Qdz Qa5 QaW Qb2 Qaq QAn Q63 Qap Qac5 Qabv QVW Qac7 QaZ.
Theorem Yd8b {F}(copied last:state 64 F)child tab key bs tx msg fence first owns(before after:state 64 F->Prop):
mapped copied ->YH child ->Ya copied(strlit "daddr")key ->FLOOKUP(globals copied)(strlit "ev")=Some(ValWord child) ->
Yan copied child 168 tab ->Yj copied msg 152=Word tab ->YaU copied bs tx msg fence first owns ->
owns bs 80 ->owns tx 72 ->owns fence(w2n first-w2n fence) ->w2n key+20<=dimword 64 ->
(forall a,Ycy key 20 a ->exists b len,owns b len/\YB b len a) ->
(forall s,memory s=memory copied ->globals s=globals copied ->memaddrs s=memaddrs copied ->be s=be copied ->before s) ->
(forall s t fee,mapped s ->FLOOKUP(globals s)(strlit "ev")=Some(ValWord child) ->
YaU s bs tx msg fence first owns ->evaluate(Yd8F fee,s)=(None,t) ->before s ->before t) ->
(forall s t,mapped s ->Ya s(strlit "daddr")key ->FLOOKUP(globals s)(strlit "ev")=Some(ValWord child) ->
Yan s child 168 tab ->Yj s msg 152=Word tab ->
YaU s bs tx msg fence first owns ->evaluate(delegated_warm,s)=(None,t) ->before s ->after t) ->
(forall s,before s ->after s) ->
evaluate(Ykm,copied)=(None,last) ->
exists warmed fin,reached Ykm copied Yjd warmed/\evaluate(Yjd,warmed)=(None,fin) /\Yl last=Yl fin/\
Ya warmed(strlit "daddr")key/\YaU warmed bs tx msg fence first owns/\
after warmed.
Proof.
intros M Fr K Ev Slot Msg G Bs Tx Reg Fit Query KeepRead KeepFee KeepWarm Done Run;pose proof(reached_root Ykm copied)as At.
rewrite(proj1 cold_access_shape)in At,Run.
destruct(YBu _ _ _ _ _ _ _ _ _ At Run)as(vs&b&ls&rt&val&z&fin&Args&Look&_&Test&_&Site&Tail& ->).
cbn[extra.OPT_MMAP eval]in Args;rewrite K in Args;injection Args as<-.
assert(Fn:FLOOKUP Yi(strlit "is_warm_address")=Some([(strlit "addr",One)],(Yh guestFn_is_warm_address,One)))by(vm_compute;reflexivity).
unfold lookup_code in Look;rewrite(proj1 M),Fn in Look;destruct(_&&_)%bool in Look;[injection Look as<- <- <-|discriminate Look].
lazymatch type of Test with evaluate(_,?c)=_=>pose proof(Yd8D c z _(proj1 M)Test)as Data end.
lazymatch type of Tail with evaluate(_,?st)=_=>set(mid:=st)in*end.
pose proof(path_mapped _ _ _ _ M Site)as Mm.
pose proof(f_equal fst Data:memory mid=memory copied)as Mem;pose proof(f_equal snd Data:globals mid=globals copied)as Gl.
pose proof(evaluate_invariants _ _ _ _ Test)as(Dom&_&Byte&_).
assert(Km:Ya mid(strlit "daddr")key)by(unfold mid,YDN,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact K).
assert(Sm:Yan mid child 168 tab)by(split;[rewrite(Dom:memaddrs mid=memaddrs copied);exact(proj1 Slot)|unfold Yj;rewrite Mem;exact(proj2 Slot)]).
assert(Vm:Yj mid msg 152=Word tab)by(unfold Yj;rewrite Mem;exact Msg).
assert(Em:FLOOKUP(globals mid)(strlit "ev")=Some(ValWord child))by(now rewrite Gl).
pose proof G as(h&o&f&w&Ptr&Al&Hi&_).
assert(Gm:YaU mid bs tx msg fence first owns).
{ refine(YHg copied mid bs tx msg fence first owns h h G Ptr _ Al(conj(N.le_refl _)Hi) (f_equal(fun g=>FLOOKUP g(strlit "bs"))Gl) (f_equal(fun g=>FLOOKUP g(strlit "ts"))Gl)Dom Byte _).
- unfold Yo;now rewrite Gl.
- intros;now rewrite Mem. }
assert(Before:before mid)by(exact(KeepRead mid Mem Gl Dom Byte)).
rewrite(proj2 cold_access_shape)in Site,Tail;destruct(Ya4 _ _ _ _ Tail)as(warmed&Branch&End).
exists warmed,fin;split;[eapply reached_child;[exact Site|apply seq_right_run;exact Branch]|split;[exact End|split;[reflexivity|]]].
rewrite evaluate_eqn in Branch;cbn[evaluate_body]in Branch;destruct(eval mid warm_test)as[[[flag]| |]|]eqn:V;try discriminate Branch.
destruct(negb _)in Branch.
- destruct(Yd8Y mid warmed child 100 bs tx msg fence first owns tab Mm Fr Em Sm Vm Gm Branch)as(Gw&Nm&_).
split;[unfold Ya;rewrite Nm;exact Km|split;[exact Gw|]].
exact(Done warmed(KeepFee mid warmed 100 Mm Em Gm Branch Before)).
- destruct(Ya4 _ _ _ _ Branch)as(paid&Fee&Warm).
destruct(Yd8Y mid paid child 3000 bs tx msg fence first owns tab Mm Fr Em Sm Vm Gm Fee)as(Gp&Np&GpGl&Sp&Vp).
assert(Kp:Ya paid(strlit "daddr")key)by(unfold Ya;rewrite Np;exact Km).
destruct(Yd8H paid warmed child tab key bs tx msg fence first owns(YQ _ _ _ _ Fee Mm)Kp ltac:(now rewrite GpGl)Sp Vp Gp Bs Tx Reg Fit Query Warm)as(Nw&Gw&_).
split;[unfold Ya;rewrite Nw;exact Kp|split;[exact Gw|]].
assert(Mp:mapped paid)by(exact(YQ _ _ _ _ Fee Mm)).
assert(Ep:FLOOKUP(globals paid)(strlit "ev")=Some(ValWord child))by(now rewrite GpGl).
exact(KeepWarm paid warmed Mp Kp Ep Sp Vp Gp Warm(KeepFee mid paid 3000 Mm Em Gm Fee Before)).
Qed.

Theorem Yd8c {F}(copied last:state 64 F)child tab key bs tx msg fence first owns(observe:word 64->N->Prop):
mapped copied ->YH child ->Ya copied(strlit "daddr")key ->FLOOKUP(globals copied)(strlit "ev")=Some(ValWord child) ->
Yan copied child 168 tab ->Yj copied msg 152=Word tab ->YaU copied bs tx msg fence first owns ->
owns bs 80 ->owns tx 72 ->owns fence(w2n first-w2n fence) ->w2n key+20<=dimword 64 ->
(forall a,Ycy key 20 a ->exists b len,owns b len/\YB b len a) ->
(forall b len,observe b len ->88<=w2n b/\24<=len/\w2n b+len<=w2n tab/\w2n b+len<=scratchStart) ->
evaluate(Ykm,copied)=(None,last) ->
exists warmed fin,reached Ykm copied Yjd warmed/\evaluate(Yjd,warmed)=(None,fin) /\Yl last=Yl fin/\
Ya warmed(strlit "daddr")key/\YaU warmed bs tx msg fence first owns/\
forall b len a,observe b len ->YB b len a ->memory warmed a=memory copied a.
Proof.
intros M Fr K Ev Slot Msg G Bs Tx Reg Fit Query Ranges Run.
set(P:=fun s:state 64 F=>forall b len a,observe b len ->YB b len a ->memory s a=memory copied a).
assert(FeeKeep:forall(u v:state 64 F)fee,mapped u ->FLOOKUP(globals u)(strlit "ev")=Some(ValWord child) ->
evaluate(Yd8F fee,u)=(None,v) ->forall a,w2n a+8<=scratchStart ->memory v a=memory u a).
{ intros u v fee Mu Eu Fee a Low.
destruct(returning_delegation_fee u v child fee Mu Eu Fee)as(_&_&Keep).
pose proof(proj1 Fr)as Below.
pose proof(proj1(proj2 Fr))as Top;change scratchEnd with 2965299200 in Top.
apply Keep;intro Eq;apply(f_equal w2n)in Eq;rewrite Yq in Eq by
(change(dimword 64)with 18446744073709551616;lia);lia. }
refine(Yd8b copied last child tab key bs tx msg fence first owns P P
M Fr K Ev Slot Msg G Bs Tx Reg Fit Query _ _ _(fun _ H=>H)Run).
- intros s Mem _ _ _ b len a _ _;now rewrite Mem.
- intros u v n Mu Eu _ Charge Before b len a Seen Cell.
specialize(Ranges b len Seen)as(_&_&_&Limit).
rewrite(FeeKeep u v n Mu Eu Charge a ltac:(destruct Cell;lia));exact(Before b len a Seen Cell).
- intros u v Mu Ku Eu Su Vu Gu Heat Before b len a Seen Cell.
specialize(Ranges b len Seen)as(L&Size&Below&Limit).
pose proof Gu as(hp&os&fs&ws&Ptr&_).
rewrite(Yd8a u v child tab key bs tx msg fence first owns hp b len
Mu Ku Eu Su Vu Gu Ptr L Size Below Heat a Cell);exact(Before b len a Seen Cell).
Qed.

Theorem Yd8d {F}(copied last:state 64 F)child tab key bs tx msg fence first owns:
mapped copied ->YH child ->Ya copied(strlit "daddr")key ->FLOOKUP(globals copied)(strlit "ev")=Some(ValWord child) ->
Yan copied child 168 tab ->Yj copied msg 152=Word tab ->YaU copied bs tx msg fence first owns ->
owns bs 80 ->owns tx 72 ->owns fence(w2n first-w2n fence) ->w2n key+20<=dimword 64 ->
(forall a,Ycy key 20 a ->exists b len,owns b len/\YB b len a) ->
evaluate(Ykm,copied)=(None,last) ->
exists warmed fin,reached Ykm copied Yjd warmed/\evaluate(Yjd,warmed)=(None,fin) /\Yl last=Yl fin/\
Ya warmed(strlit "daddr")key/\YaU warmed bs tx msg fence first owns.
Proof.
intros M Fr K Ev Slot Msg G Bs Tx Reg Fit Query Run.
destruct(Yd8c copied last child tab key bs tx msg fence first owns
(fun _ _=>False)M Fr K Ev Slot Msg G Bs Tx Reg Fit Query ltac:(intros;contradiction)Run)
as(warmed&fin&At&End&Frame&Name&Tables&_).
exists warmed,fin;exact(conj At(conj End(conj Frame(conj Name Tables)))).
Qed.
End Qac8.

Module Qac9.
Import Base Classical.
Import words alignment.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import Parameters.
Import QG QT QN QJ QQ QbO Qbv Qaf QU Qai QbH QmA Qky QYB QY QaO QgV QjW Qde QNo QgS QdT QY8 Qco.
Open Scope N_scope.
Local Opaque evaluate Yi.

Import finite_map.
Import panLang.
Import Qjw Qgj Qc6 Qdp Qjn Qae QZ Qad QZl Qaa Qdb.
Import SourceSemantics.
Import Qi2 QA4 QvJ QmW QaL QcI Qzo QfF Qac Qaj Qau Qap Q0t Qpx QEg Qr6 Qi1 QdQ Qfc.
Local Opaque guestAst.
Import Qab QdQ Qvn Qeh Qmb QNE QJ7 QyC Qbn QbZ QnP QbX Qao QaF Q0e Qb7 Qag Q5p Qjq QnO QaX QdG Qe3 Qdk Qac QbI Qrq Qf8 QT1 Q41 QSU QaQ QbQ QaH Qad Qav QPJ QrA QZ.
Import alignment.
Import QTh QTk QE7 Qf8 QEg Q15 Qfu.
Import lemmas.
Import asm.
Import panLang.
Import Qaab Qky QbD Qam Qbl Qax Qao Qc0 QaZ Qaw QL8 Qn4 QiB.
Local Opaque guestAst Yi evaluate.
Import QgB QaN QO8 Qac QZX QtT QBJ Qbo Qa0 Qae Qad Qo0 Qbc QdI Qabw Qaby Qabr Qnk Qwe Qabx QbG QcW Qabz Qjs QKg QaB QbL.
Definition Yd8e {F}(gate after end_arm:state 64 F)(raised:bool)(rv:v 64):Prop:=
if raised then end_arm=after else reached Yfh gate Yfz end_arm/\evaluate(Yfz,end_arm)=(Some(panSem.Return rv),after).
Lemma Yd8f {F}(gate after:state 64 F)raised rv:
code gate=Yi ->evaluate(Yfh,gate)=(Ydt raised rv,after) ->
(raised=false/\Yd8e gate after gate false rv) \/
exists end_arm,reached Yfh gate Yd8B gate/\evaluate(Yd8B,gate)=(delegation_outcome(if raised then Some rv else None),end_arm) /\Yd8e gate after end_arm raised rv.
Proof.
intros C Run;pose proof(reached_root Yfh gate)as At.
destruct raised.
- destruct(Yd8M _ _ _ _ rv At C Run)as(Site&E);right;exists after;exact(conj Site(conj E eq_refl)).
- rewrite delegation_tail_shape in Run,At.
destruct(YaD(If Yd8C Yd8B panLang.Skip)Yfz gate after rv eq_refl Run)as(u&Test&End).
assert(Next:reached Yfh gate Yfz u)by(eapply reached_child;[exact At|apply seq_right_run;exact Test]).
destruct(Yqd _ _ _ _ Test)as[(w&Val&Nz&Body)| ->];[right|left;exact(conj eq_refl(conj Next End))].
exists u;split;[|exact(conj Body(conj Next End))];eapply reached_child;[eapply reached_child;[exact At|apply seq_left_run]|].
pose proof(branch_run Yd8C Yd8B Skip gate w Val)as Edge;destruct(bool_decide(w=n2w 0))eqn:Z;[apply bool_decide_spec in Z;contradiction|exact Edge].
Qed.
Theorem YG8 {F}(gate after:state 64 F)raised rv bs tx msg fence first owns:
mapped gate ->YaU gate bs tx msg fence first owns ->evaluate(Yfh,gate)=(Ydt raised rv,after) ->
(raised=false/\Yd8e gate after gate false rv) \/
exists end_arm hp stop copied last,reached Yfh gate Ykm copied/\
evaluate(Ykm,copied)=(delegation_outcome(if raised then Some rv else None),last) /\
Yl end_arm=Yl last/\Ya copied(strlit "daddr")hp/\(aligned 3 hp/\w2n hp+24<=w2n stop/\Yd8N gate copied hp stop) /\
YaU copied bs tx msg fence first(Yah owns hp stop) /\Yd8e gate after end_arm raised rv.
Proof.
intros M G Run;destruct(Yd8f gate after raised rv(proj1 M)Run)as[Skip|(end_arm&At&Arm&Exit)];[now left|right].
destruct(Yd8O gate end_arm(if raised then Some rv else None)bs tx msg fence first owns M G Arm)
as(hp&stop&copied&last&Site&Tail&Frames&Key&Fit&Group).
exists end_arm,hp,stop,copied,last;exact(conj(Yn _ _ _ _ _ _ At Site)(conj Tail(conj Frames(conj Key(conj Fit(conj Group Exit)))))).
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
Import QG QT QN QJ QQ QbO Qbv Qaf QU Qai QbH QmA Qky QYB QY QaO QgV QjW Qde QNo QgS QdT QY8 Qco.
Open Scope N_scope.
Local Opaque evaluate Yi.

Import finite_map.
Import panLang.
Import Qjw Qgj Qc6 Qdp Qjn Qae QZ Qad QZl Qaa Qdb.
Import SourceSemantics.
Import Qi2 QA4 QvJ QmW QaL QcI Qzo QfF Qac Qaj Qau Qap Q0t Qpx QEg Qr6 Qi1 QdQ Qfc.
Local Opaque guestAst.
Import Qab QdQ Qvn Qeh Qmb QNE QJ7 QyC Qbn QbZ QnP QbX Qao QaF Q0e Qb7 Qag Q5p Qjq QnO QaX QdG Qe3 Qdk Qac QbI Qrq Qf8 QT1 Q41 QSU QaQ QbQ QaH Qad Qav QPJ QrA QZ.
Import alignment.
Import QTh QTk QE7 Qf8 QEg Q15 Qfu.
Import lemmas.
Import asm.
Import panLang.
Import Qaab Qky QbD Qam Qbl Qax Qao Qc0 QaZ Qaw QL8 Qn4 QiB.
Local Opaque guestAst Yi evaluate.
Import QgB QaN QO8 Qac QZX QtT QBJ Qbo Qa0 Qae Qad Qo0 Qbc QdI Qabv QaH QcN Qii Qbg Qak Qag.

Import QVW QVz Qa9e QaMc Qkw Qnk QqE Qabr Qabx QFZ.
Lemma Yd8g {F}(s t:state 64 F)f name arg w body tag err:
FLOOKUP(code s)f=Some([(name,One)],(body,One)) ->eval s arg=Some(ValWord w) ->
evaluate(Y4i f arg,s)=(Some(Exception tag err),t) ->
exists last,evaluate(body,unary_entry s name w)=(Some(Exception tag err),last) /\Yy t=Yy last.
Proof.
intros Fn A E;rewrite evaluate_eqn in E;cbn[Y4i evaluate_body extra.OPT_MMAP]in E;rewrite A in E;cbn[option.OPTION_BIND Basics.compose]in E.
unfold lookup_code in E;rewrite Fn in E;destruct(_&&_)%bool in E;[|discriminate].
destruct(clock s=?0)in E;[discriminate|];rewrite fix_clock_evaluate in E.
destruct(evaluate(body,_))as[[r|]last]eqn:B;[destruct r|];try discriminate E.
- destruct(negb _)in E;discriminate E.
- injection E as -> -> <-;exists last;split;reflexivity.
Qed.
Lemma Yd8h {F}(s t:state 64 F)n err:code s=Yi ->
evaluate(Yd8F n,s)=(Some(Exception(strlit "EvmErr")err),t) ->Yy t=Yy s.
Proof.
intros C E;assert(Fn:FLOOKUP(code s)(strlit "charge_gas")=Some([(strlit "amount",One)],(Yh guestFn_charge_gas,One)))by(rewrite C;exact(gas_fee_lookup false)).
destruct(Yd8g s t(strlit "charge_gas")(strlit "amount")(Const(n2w n))(n2w n)(Yh guestFn_charge_gas)_ err Fn eq_refl E)as(z&Call& ->).
exact(YbNC(unary_entry s(strlit "amount")(n2w n))z _ _ C Call).
Qed.
Lemma Yd8i {F}(copied last:state 64 F)err:
code copied=Yi ->evaluate(Ykm,copied)=(Some(Exception(strlit "EvmErr")err),last) ->
Yy last=Yy copied.
Proof.
intros C Run;rewrite(proj1 cold_access_shape)in Run.
destruct(Yd7v _ _ _ _ _ _ _ _ _ _ C(YhN(strlit "is_warm_address")eq_refl) (reached_root _ copied)Run)as(vs&b&ls&rt&v&z&fin&Args&Look&_&Test&_&Tail&Exit).
assert(Fn:FLOOKUP Yi(strlit "is_warm_address")=Some([(strlit "addr",One)],(Yh guestFn_is_warm_address,One)))by(vm_compute;reflexivity).
pose proof(Yai _ _ _ _ _ _ _ _ _ C Fn Look)as ->.
lazymatch type of Test with evaluate(_,?c)=_=>pose proof(Yd8D c z _ C Test)as Data end.
lazymatch type of Tail with evaluate(_,?st)=_=>set(mid:=st)in*end.
assert(Cm:code mid=Yi)by(change(code z=Yi);rewrite(evaluate_code_invariant _ _ _ _ Test);exact C).
rewrite(proj2 cold_access_shape)in Tail.
pose proof(YcMr _ _ mid fin err Cm(Yd8J Yjd eq_refl)Tail)as Branch.
rewrite evaluate_eqn in Branch;cbn[evaluate_body]in Branch;destruct(eval mid warm_test)as[[[w]| |]|]eqn:G;try discriminate Branch.
assert(Same:Yy fin=Yy mid).
{ destruct(negb _)in Branch;[apply(Yd8h mid fin 100 err Cm Branch)|].
apply(Yd8h mid fin 3000 err Cm);apply(YcMr _ _ mid fin err Cm(Yd8J delegated_warm eq_refl)Branch). }
change(Yy(Yl last)=Yy copied);rewrite Exit;change(Yy fin=Yy copied);rewrite Same;exact Data.
Qed.
End QacA.

Module Q5q.
Import Base Classical.
Import words alignment.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import Parameters.
Import QG QT QN QJ QQ QbO Qbv Qaf QU Qai QbH QmA Qky QYB QY QaO QgV QjW Qde QNo QgS QdT QY8 Qco.
Open Scope N_scope.
Local Opaque evaluate Yi.

Import finite_map.
Import panLang.
Import Qjw Qgj Qc6 Qdp Qjn Qae QZ Qad QZl Qaa Qdb.
Import SourceSemantics.
Import Qi2 QA4 QvJ QmW QaL QcI Qzo QfF Qac Qaj Qau Qap Q0t Qpx QEg Qr6 Qi1 QdQ Qfc.
Local Opaque guestAst.
Import Qab QdQ Qvn Qeh Qmb QNE QJ7 QyC Qbn QbZ QnP QbX Qao QaF Q0e Qb7 Qag Q5p Qjq QnO QaX QdG Qe3 Qdk Qac QbI Qrq Qf8 QT1 Q41 QSU QaQ QbQ QaH Qad Qav QPJ QrA QZ.
Import alignment.
Import QTh QTk QE7 Qf8 QEg Q15 Qfu.
Import lemmas.
Import asm.
Import panLang.
Import Qaab Qky QbD Qam Qbl Qax Qao Qc0 QaZ Qaw QL8 Qn4 QiB.
Local Opaque guestAst Yi evaluate.
Import QgB QaN QO8 Qac QZX QtT QBJ Qbo Qa0 Qae Qad Qo0 Qbc QdI Qabw Qaby Qabr Qnk Qwe Qabx QbG QcW Qabz Qjs QKg QaB QbL Qac9 QAn QacA.
Lemma YAL {F}(s:state 64 F)bs tx msg fence first(big small:word 64->N->Prop):
(forall b n,small b n ->big b n) ->YaU s bs tx msg fence first big ->YaU s bs tx msg fence first small.
Proof.
intros Sub(hp&old&fresh&warm&H&Al&Hi&L1&L2&L3&L4&L5&Bs&Ts&B&T&W& (G&Pair) &Unique&Bounds).
exists hp,old,fresh,warm;repeat first[split;[assumption|]|assumption].
split.
- split;[|exact Pair];intros r I;destruct(G r I)as(Ready&Apart);split;[exact Ready|intros b n c k Sg Seg;exact(Apart _ _ _ _(Sub _ _ Sg)Seg)].
- split;[exact Unique|intros b n O;exact(Bounds b n(Sub _ _ O))].
Qed.
Theorem Yd8j {F}(gate after:state 64 F)rv bs tx msg fence first owns:
mapped gate ->YaU gate bs tx msg fence first owns ->evaluate(Yfh,gate)=(Some(Exception(strlit "EvmErr")rv),after) ->
YaU after bs tx msg fence first owns.
Proof.
intros M G Run.
destruct(YG8 gate after true rv bs tx msg fence first owns M G Run)
as[(Bad&_)|(end_arm&hp&stop&copied&last&Site&Tail&Exit&Key&Room&Group&Same)];[discriminate|].
change(end_arm=after)in Same;subst end_arm.
pose proof(Yd8i copied last rv(proj1(path_mapped _ _ _ _ M Site))Tail)as Data.
pose proof(f_equal snd Data:globals last=globals copied)as Gl.
pose proof(evaluate_invariants _ _ _ _ Tail)as(Dom&_&Byte&_).
pose proof Group as(h&old&fresh&warm&Ptr&Al&Hi&_).
assert(Fin:YaU last bs tx msg fence first(Yah owns hp stop)).
{ refine(YHg copied last bs tx msg fence first _ h h Group Ptr _ Al(conj(N.le_refl _)Hi) (f_equal(fun g=>FLOOKUP g(strlit "bs"))Gl) (f_equal(fun g=>FLOOKUP g(strlit "ts"))Gl)Dom Byte _).
- unfold Yo;rewrite Gl;exact Ptr.
- intros;now rewrite(f_equal fst Data:memory last=memory copied). }
change(YaU(Yl after)bs tx msg fence first owns);rewrite Exit.
exact(YAL last bs tx msg fence first _ owns(fun b n O=>or_introl O)Fin).
Qed.
End Q5q.

Module QacB.
Import QcF Qbd.
Import alignment.
Import Qbs QbQ Qaz QaV Qgo Qai QfD QZ Qg5 QgX.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ Qaf QaN Qeq Qah QcG Qe0 Qfh QcU Qdu QbO Qbv QdN QU QaS Qdx QcY ProtectedGlobal Qby Qco Qax.
Open Scope N_scope.

Import Parameters.
Import Qa9 Qbk Qf2 QbE QbH QfC Qay Qam Qa1 Qag Qak QQ Qaa QbC QaT Qdb Qfs Qf1 Qdi QeB Qbx QaY QG Qa7 Qad Qae Qao QbN.
Import SourceSemantics.
Import Qab Qaj QcT Qey Qbd QbQ Qd2 QaQ QaH Qdp QZ Qbl QG Qc6 QdS QeK QcC.
Local Opaque guestAst Yi.
Import Qek.
Import lemmas.
Import Qau QY QU Qaw Qak QZ Qdm Qc8 QcE Qfz QaT Qbk QeL QbE Qfq Qf6 QdR Qf9 Qbl Qab Qam QcS Qag Qg8 Qgi Qg2 Qgc Qhe QfX Qhg QgW Qhi Qhb QgY Qhj Qha Qgz QgJ QeU QfS QgQ Qan Qhp Qhr QaM Qhf Qhn Qcq QhC Qhx Qhy Qge QaB QhD Qht QcQ Qg4 QdJ Qay QhG Qho Qg3 QgR QgU Qbr Qch Qea QbC Qfg Qav Qah QhJ Qb0 QeD Qhk Qgt QbV QhW Qb5 QhO Qd6 Qhc QhS Qg9 QhU QhX QhM QeQ Qfr Qcr QhK Qdw Qdq Qev Qac Qaz Qfx Qfe Qbb Qas Qca QeR Qes Qf3 QaC QbA QaW Qdc Qdz Qa5.
Lemma tx_row_compatible r:List.In r tx_rows ->YNT r.
Proof. cbn[tx_rows List.In];intros H;repeat destruct H as[<-|H];try contradiction;unfold YNT,Yky;cbn[record_key_size record_stride];intuition(vm_compute;congruence). Qed.
Import QFL Qcl Qbt QCb QbG Qbb Qb1 QaA QcW Qaq.
Lemma Yd8k {F}(s t:state 64 F)bs tx msg fence first(owns:word 64->N->Prop)hp stop offsets:
(forall i,List.In i offsets ->i<=168/\i<>152/\i<>160) ->
owns fence(w2n first-w2n fence) ->YaU s bs tx msg fence first owns ->Yo s hp ->Yo t stop ->
aligned 3 stop ->w2n hp<=w2n stop<=w2n Yz ->
FLOOKUP(globals t)(strlit "bs")=FLOOKUP(globals s)(strlit "bs") ->FLOOKUP(globals t)(strlit "ts")=FLOOKUP(globals s)(strlit "ts") ->
memaddrs t=memaddrs s ->be t=be s ->(forall a,w2n a+8<=w2n hp ->(forall off,List.In off offsets ->a<>(msg+n2w off)%w) ->memory t a=memory s a) ->
YaU t bs tx msg fence first owns.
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
intros row I;apply in_app_or in I as[I|[<-|[]]];[exact(Yiz _ _ block_rows_checked _ I)|reflexivity].
- split.
+apply(transfer_table_bindings s t tx _ _ 72 ltac:(pose proof(w2n_lt hp);lia));[|split;[exact Dom|intros x[L E];apply Before;lia]|exact Tx].
intros row I;unfold tx_rows in I;cbn[List.In]in I;repeat destruct I as[<-|I];try contradiction;reflexivity|| (vm_compute;discriminate).
+split.
*assert(Move:forall row item,List.In row message_access_rows ->YaR s msg row item ->YaR t msg row item).
{ intros row item[<-|[<-|[]]] ((D&Word) &Len&Str);split;try exact(conj Len Str);split;try(now rewrite Dom);unfold Yj;rewrite Keep;try exact Word.
all:cbn[record_offset];try(rewrite Off by lia;lia);intros i J Eq;apply(f_equal w2n)in Eq;specialize(Fields i J);rewrite !Off in Eq by lia;lia. }
clear -Warm Move;induction Warm as[|row item more tail R Rs IH];[constructor|constructor;[apply Move;[now left|exact R]|apply IH;intros;apply Move;[now right|assumption]]].
*split;[|split;[exact Unique|intros b len O;specialize(Bounds b len O);lia]].
apply(Yw6 s t hp stop _ _ Gr(proj1 Span)Dom Byte);intros r b len a I Seg[Low End].
destruct(proj1 Gr r I)as(Ready&Apart);pose proof(Yda s hp r b len Ready Seg)as(_&Bound).
apply Keep;[lia|intros i J Eq;specialize(Apart fence(w2n first-w2n fence)b len Region Seg);unfold YU in Apart;apply(f_equal w2n)in Eq;rewrite Off in Eq by exact(Range i J);pose proof(Range i J);lia].
Qed.
Lemma Yd8l {F}(s t:state 64 F)bs tx msg fence first(owns:word 64->N->Prop)hp stop:
owns fence(w2n first-w2n fence) ->YaU s bs tx msg fence first owns ->Yo s hp ->Yo t stop ->
aligned 3 stop ->w2n hp<=w2n stop<=w2n Yz ->
FLOOKUP(globals t)(strlit "bs")=FLOOKUP(globals s)(strlit "bs") ->FLOOKUP(globals t)(strlit "ts")=FLOOKUP(globals s)(strlit "ts") ->
memaddrs t=memaddrs s ->be t=be s ->(forall a,w2n a+8<=w2n hp ->(forall off,List.In off[104;112;120;168] ->a<>(msg+n2w off)%w) ->memory t a=memory s a) ->
YaU t bs tx msg fence first owns.
Proof. apply(Yd8k s t bs tx msg fence first owns hp stop[104;112;120;168]);intros i[<-|[<-|[<-|[<-|[]]]]];lia. Qed.
End QacB.

Module QacC.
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
Import Qow QAN Qrq QtT Qaa QI3 QI9 QQj Qby QwF Qy9 QbI Qjp Qaj Qau.
Import SourceSemantics Parameters.
Import QaEr Qt1 QJJ Qqv QCk QNs QNJ Qtm QQv QaEu QaO QaEv QaEw QaF Qjq QiW QaMt Qbn Qabu.

Import asm.
Import QKg QbL QaB.
Import panLang.
Import QVW QBJ QZX QiB Qac4 QacB Qad QcW Qae Qa3 Qab QKQ Q6U Qap.
Lemma delegated_result_away {F}(en:state 64 F)ev msg addr initial:
mapped en ->FLOOKUP(globals en)(strlit "ev")=Some(ValWord ev) ->YdS ev ->
Yj en ev 112=panSem.Word msg ->(forall i,List.In i[104;112;120;168] ->addr<>(msg+n2w i)%w) ->(forall i,i<=192 ->addr<>(ev+n2w i)%w) ->
YdW YaI en(Ymt addr initial)Yn2.
Proof.
intros M Ev Cells V Away Below.
refine(Yyl _ _ _(YwX addr initial)Y0P _ _ _ _ delegated_stores_checked).
- intros p H s o z Visit Val E Good;unfold Y0P in H;apply Bool.orb_true_iff in H as[Pure|Direct].
+exact(YwX _ _ _ _(Ydk _(@Yg5 _)p Pure s z o(YP _ _(proj1 M)_ _ Visit)E)Val).
+destruct p;try discriminate Direct;unfold Ymt in*;rewrite(Yd8A en s z ev msg addr _ _ o M Ev Cells V Away Below Visit Direct E);exact Val.
- intros p f args Bad;discriminate Bad.
Qed.
Example delegated_tail_keys:forallb(fun k=>call_global_check k(preserves_key k 0)Yn2)(map strlit["bs";"ts";"heap_ptr"])=true.
Proof. vm_compute;reflexivity. Qed.
Theorem Yd8m {F}(en s t:state 64 F)child bs tx msg fence first owns:
mapped en ->FLOOKUP(globals en)(strlit "ev")=Some(ValWord child) ->YdS child ->YH child ->
Yj en child 112=Word msg ->reached YaI en Yn2 s ->
owns fence(w2n first-w2n fence) ->YaU s bs tx msg fence first owns ->
evaluate(Yn2,s)=(None,t) ->YaU t bs tx msg fence first owns.
Proof.
intros M Ev Cells Fr Link At Reg G Run;pose proof G as(hp&old&fresh&warm&Ptr&Al&Hi&_).
assert(Keys:forall k,List.In k(map strlit["bs";"ts";"heap_ptr"]) ->FLOOKUP(globals t)k=FLOOKUP(globals s)k).
{ intros k In;pose proof delegated_tail_keys as Checks;rewrite forallb_forall in Checks;specialize(Checks k In).
exact(YbG k _(Ybx k 0)Yn2 Checks s t _(YP _ _(proj1 M)_ _ At)Run). }
pose proof(evaluate_invariants _ _ _ _ Run)as(Dom&_&Byte&_).
refine(Yd8l s t bs tx msg fence first owns hp hp Reg G Ptr _ Al(conj(N.le_refl _)Hi) (Keys _ ltac:(now left)) (Keys _ ltac:(right;now left))Dom Byte _).
- unfold Yo;rewrite Keys by(cbn;tauto);exact Ptr.
- intros a Fit Away.
assert(Below:forall i,i<=192 ->a<>(child+n2w i)%w).
{ intros i I Eq;apply(f_equal w2n)in Eq;rewrite Yq in Eq by(pose proof(proj1 Cells);lia);pose proof(proj1 Fr);change(w2n hp<=scratchStart)in Hi;lia. }
exact(delegated_result_away en child msg a(memory s a)M Ev Cells Link Away Below s _ t At eq_refl Run Logic.I).
Qed.
End QacC.

Module QacD.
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
Import Qp5 Qpi Qjr QnG Qot QpZ Qo1 QaN QlX QoD Qav Qrl Qo7 Qrd QrD QrE QrO Qqz Qoc Qax Qbl Qan Qj2 Qcb QjX QmN QG QcT Qaj Qau QbN Qla Qlm QiY Qao Qcv Qcs Qaa QfQ QrR Qkh Qiq QpJ QyX Qph QjW QbJ Qr4 Qah QrV Qw0 QxT QkS QaM QfM Qaf QaX Qbe Qyu Qai QxD QbH Qcz.
Definition Yd8n(p:prog 64):=match p with panLang.Call _ f _|DecCall _ _ f _ _=>bool_decide(f=strlit "compute_jumpdests")|_=>false end.
Example bitmap_no_arena_writer:forallb(YaG Yd8n YlV)(functions guestAst)=true.
Proof. vm_compute;reflexivity. Qed.
Example bitmap_no_initializer:forallb(YaG Yd8n Yje)(functions guestAst)=true.
Proof. vm_compute;reflexivity. Qed.
Theorem Yd8o {F}(start s:state 64 F)p args lower:
mapped start ->base_addr start=n2w sourceBase ->YD QG.entry_call start lower ->
YC QG.entry_call start lower ->YN p(strlit "compute_jumpdests")args ->
reached QG.entry_call start p s ->lower<=clock s ->Y8 s.
Proof.
intros M B U P Site At Time;apply(YkR Yd8n start s p lower bitmap_no_arena_writer bitmap_no_initializer);try assumption.
- reflexivity.
- reflexivity.
- vm_compute;reflexivity.
- destruct tag;reflexivity.
- intros;reflexivity.
- destruct p;cbn[YN]in Site;try contradiction;destruct Site as[->_];reflexivity.
Qed.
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
Import Qow QAN Qrq QtT Qaa QI3 QI9 QQj Qby QwF Qy9 QbI Qjp Qaj Qau.
Import SourceSemantics Parameters.
Import QaEr Qt1 QJJ Qqv QCk QNs QNJ Qtm QQv QaEu QaO QaEv QaEw QaF Qjq QiW QaMt Qbn Qabu.

Import asm.
Import QKg QbL QaB.
Import panLang.
Import QVW QBJ QZX QiB Qac4 QacB Qad QcW Qae Qa3 Qab QKQ Q6U Qap QacD QaEx QaAc Qkw Qai QQ Qaw Qa5u QiW QaV QacC.
Lemma bitmap_keeps_heap_word {F}(start s:state 64 F)lower addr:
mapped start ->base_addr start=n2w sourceBase ->YD QG.entry_call start lower ->YC QG.entry_call start lower ->
reached QG.entry_call start Yfz s ->lower<=clock(snd(evaluate(Yfz,s))) ->
w2n addr<scratchStart ->forall initial site args,YN site(strlit "compute_jumpdests")args ->
YcE Yfz s(Ymt addr initial)site(strlit "compute_jumpdests")args.
Proof.
intros M B U P Root Time Low initial site args Here u b ls rt r t At Prior Enter Run Flow.
pose proof(Yn _ _ _ _ _ _ Root At)as Site;pose proof(path_mapped _ _ _ _ M Site)as Mu.
pose proof(YaO _ _ _ _ At)as Cut;destruct(evaluate(site,u))as[res final]eqn:E in Cut;cbn[snd]in Cut;pose proof(evaluate_clock _ _ _ _ E)as Clock.
destruct(Yd8o start u site args lower M B U P Here Site ltac:(lia))as(hp&fp&sp& (_&Fp&Sp) &_&_&Floor&Order&_).
destruct r as[[| | | |v|tag x|evt]|];try contradiction.
2:{ change(tag=strlit "EvmErr")in Flow;subst tag;destruct Enter as(vs&_&Look&_);rewrite(proj1 Mu)in Look.
exfalso;exact(Ym7 6 _ bitmap_no_error _ _ _ _ Look(set_locals ls(dec_clock u))t x(proj1 Mu)Run). }
destruct(YbUv u t args b ls rt v Mu Enter Run)as(len& -> &Len&Fit).
destruct(Y2z(set_locals ls(dec_clock u))t len fp sp v(proj1 Mu)Len Fit Fp Sp Order Run)
as(bm&_&Lo&_&_&Keep);unfold Ymt in*;rewrite Keep;[exact Prior|left;lia].
Qed.
Example dispatch_tail_keys:forallb(fun k=>call_global_check k(preserves_key k 6)Yfz)(map strlit["bs";"ts";"heap_ptr"])=true.
Proof. vm_compute;reflexivity. Qed.
Theorem Yd8p {F}(start en s t:state 64 F)lower child bs tx msg fence first owns rv:
mapped start ->base_addr start=n2w sourceBase ->YD QG.entry_call start lower ->YC QG.entry_call start lower ->
reached QG.entry_call start YaI en ->FLOOKUP(globals en)(strlit "ev")=Some(ValWord child) ->YdS child ->YH child ->
Yj en child 112=Word msg ->reached YaI en Yfz s ->
owns fence(w2n first-w2n fence) ->YaU s bs tx msg fence first owns ->
evaluate(Yfz,s)=(Some(panSem.Return rv),t) ->lower<=clock t ->YaU t bs tx msg fence first owns.
Proof.
intros M B U P Root Ev Cells Fr Link At Reg G Run Time.
pose proof(path_mapped _ _ _ _ M Root)as Me;pose proof G as(hp&old&fresh&warm&Ptr&Al&Hi&_).
assert(Keys:forall k,List.In k(map strlit["bs";"ts";"heap_ptr"]) ->FLOOKUP(globals t)k=FLOOKUP(globals s)k).
{ intros k In;pose proof dispatch_tail_keys as Checks;rewrite forallb_forall in Checks;specialize(Checks k In).
exact(YbG k _(Ybx k 6)Yfz Checks s t _(YP _ _(proj1 Me)_ _ At)Run). }
pose proof(evaluate_invariants _ _ _ _ Run)as(Dom&_&Byte&_).
refine(Yd8l s t bs tx msg fence first owns hp hp Reg G Ptr _ Al(conj(N.le_refl _)Hi) (Keys _ ltac:(now left)) (Keys _ ltac:(right;now left))Dom Byte _).
- unfold Yo;rewrite Keys by(cbn;tauto);exact Ptr.
- intros a Fit Away.
assert(Below:forall i,i<=192 ->a<>(child+n2w i)%w)by(intros i I Eq;apply(f_equal w2n)in Eq;rewrite Yq in Eq by(pose proof(proj1 Cells);lia);pose proof(proj1 Fr);change(w2n hp<=scratchStart)in Hi;lia).
assert(Kept:YdW Yfz s(Ymt a(memory s a))Yfz).
{ refine(Yyl _ _ _(YwX a(memory s a))Y0P _ _ _ _ dispatch_final_check).
- intros p H u o z Visit Val E Good;unfold Y0P in H;apply Bool.orb_true_iff in H as[Pure|Direct].
+exact(YwX _ _ _ _(Ydk _(@Yg5 _)p Pure u z o(YP _ _(proj1 Me)_ _(Yn _ _ _ _ _ _ At Visit))E)Val).
+destruct p;try discriminate Direct;unfold Ymt in*;rewrite(Yd8A en u z child msg a _ _ o Me Ev Cells Link Away Below(Yn _ _ _ _ _ _ At Visit)Direct E);exact Val.
- intros site f args Name Here;apply bool_decide_spec in Name;subst f;apply(bitmap_keeps_heap_word start s lower a M B U P(Yn _ _ _ _ _ _ Root At));[now rewrite Run|change(w2n hp<=scratchStart)in Hi;lia|exact Here]. }
exact(Kept s _ t(reached_root _ _)eq_refl Run Logic.I).
Qed.
End QacE.

Module QacF.
Import QIl QPZ QaA QaV Qgo Qai QfD QZ Qg5 QgX.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ Qaf QaN Qeq Qah QcG Qe0 Qfh QcU Qdu QbO Qbv QdN QU QaS Qdx QcY ProtectedGlobal Qby Qco Qax.
Open Scope N_scope.

Import Parameters.
Import Qa9 Qbk Qf2 QbE QbH QfC Qay Qam Qa1 Qag Qak QQ Qaa QbC QaT Qdb Qfs Qf1 Qdi QeB Qbx QaY QG Qa7 Qad Qae Qao QbN.
Import SourceSemantics.
Import Qab Qaj QcT Qey Qbd QbQ Qd2 QaQ QaH Qdp QZ Qbl QG Qc6 QdS QeK QcC.
Local Opaque guestAst Yi.
Import Qek.
Import lemmas.
Import Qau QY QU Qaw Qak QZ Qdm Qc8 QcE Qfz QaT Qbk QeL QbE Qfq Qf6 QdR Qf9 Qbl Qab Qam QcS Qag Qg8 Qgi Qg2 Qgc Qhe QfX Qhg QgW Qhi Qhb QgY Qhj Qha Qgz QgJ QeU QfS QgQ Qan Qhp Qhr QaM Qhf Qhn Qcq QhC Qhx Qhy Qge QaB QhD Qht QcQ Qg4 QdJ Qay QhG Qho Qg3 QgR QgU Qbr Qch Qea QbC Qfg Qav Qah QhJ Qb0 QeD Qhk Qgt QbV QhW Qb5 QhO Qd6 Qhc QhS Qg9 QhU QhX QhM QeQ Qfr Qcr QhK Qdw Qdq Qev Qac Qaz Qfx Qfe Qbb Qas Qca QeR Qes Qf3 QaC QbA QaW Qdc Qdz Qa5 QfL QhZ Qb2 Qaq.
Import alignment.
Import Qcl Qbs QfZ Qeb Qbt Qb1 Qgm QcF QiM Qkc QfQ Qao Qcs Qcv Qdy Qcq Qf7 Qgg QcB Qcw Qj0.
Import alignment.
Import QgK QFb Qsm QiL QYc QOg QAn Qa8 QMe Qxj QBs Qca Qx1 QgG Qbo QcW QbG Qac3 QVW Qac4 QBJ QgD Qac8 Qabz.
Lemma YrN(key stop:word 64)(owns:word 64->N->Prop):
aligned 3 key ->w2n key+24<=w2n stop ->
forall a,Ycy key 20 a ->exists b len,Yah owns key stop b len/\YB b len a.
Proof.
intros Al Fit a(j&J& ->);exists key,(w2n stop-w2n key);split;[right;auto|].
unfold YB;rewrite(Yns key 20 j ltac:(pose proof(w2n_lt stop);lia)J).
apply aligned_w2n in Al;change(w2n key mod 8=0)in Al;pose proof(N.div_mod(w2n key)8 ltac:(discriminate));lia.
Qed.
Theorem Yd8q input ctxt s0 k sys warmed fin key stop lower bs pl rows n bo arr tx log builder msg fence first:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start(Yh guestFn_process_unchecked_system_transaction)sys ->
reached(Yh guestFn_process_unchecked_system_transaction)sys Yjd warmed ->
YD QG.entry_call start lower ->YC QG.entry_call start lower ->
lower<=clock(snd(evaluate(Yh guestFn_process_unchecked_system_transaction,sys))) ->
let base:=YS bs pl rows n bo arr tx log builder fence first in let owns:=Yah base key stop in
YaU warmed bs tx msg fence first owns ->Yaj bs tx ->w2n YG<=w2n bs ->
Ya warmed(strlit "daddr")key ->aligned 3 key ->w2n key+24<=w2n stop ->evaluate(Yjd,warmed)=(None,fin) ->
exists post last,reached Yjd warmed Yn2 post/\evaluate(Yn2,post)=(None,last) /\Yl fin=Yl last/\YaU post bs tx msg fence first owns.
Proof.
intros D start Sys At U P Time base owns G Order Floor K Al Gap Run.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YR guestAst _ s0 D)]).
pose proof(path_mapped _ _ _ _ M(Yn _ _ _ _ _ _ Sys At))as Mw.
pose proof(reached_root Yjd warmed)as Self;rewrite delegated_result_site in Run,Self.
destruct(YBu _ _ _ _ _ _ _ _ _ Self Run)as(vs&b&ls&sh&val&ef&last&Args&Look&Entry&Call&Shape&Resume&Tail& ->).
cbn[extra.OPT_MMAP eval]in Args;rewrite K in Args;injection Args as<-.
assert(Fn:FLOOKUP Yi(strlit "ext_code_of")=Some([(strlit "addr",One)],(Yh guestFn_ext_code_of,Comb[One;One])))by(vm_compute;reflexivity).
unfold lookup_code in Look;rewrite(proj1 Mw),Fn in Look;destruct(_&&_)%bool in Look;[injection Look as<- <- <-|discriminate Look].
lazymatch type of Call with evaluate(_,?ex)=_=>pose proof(Yd8X input ctxt s0 k sys ex ef key val lower bs pl rows n bo arr tx log builder msg fence first owns(fun b n O=>or_introl O)D Sys(Yn _ _ _ _ _ _ At Entry)U P Time G Order Floor eq_refl ltac:(pose proof(w2n_lt stop);lia) (YrN key stop base Al Gap)Call)as End end.
eexists;exists last;split;[exact Resume|split;[exact Tail|split;[reflexivity|exact End]]].
Qed.
End QacF.

Module QacG.
Import QIl QPZ QaA QaV Qgo Qai QfD QZ Qg5 QgX.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ Qaf QaN Qeq Qah QcG Qe0 Qfh QcU Qdu QbO Qbv QdN QU QaS Qdx QcY ProtectedGlobal Qby Qco Qax.
Open Scope N_scope.

Import Parameters.
Import Qa9 Qbk Qf2 QbE QbH QfC Qay Qam Qa1 Qag Qak QQ Qaa QbC QaT Qdb Qfs Qf1 Qdi QeB Qbx QaY QG Qa7 Qad Qae Qao QbN.
Import SourceSemantics.
Import Qab Qaj QcT Qey Qbd QbQ Qd2 QaQ QaH Qdp QZ Qbl QG Qc6 QdS QeK QcC.
Local Opaque guestAst Yi.
Import Qek.
Import lemmas.
Import Qau QY QU Qaw Qak QZ Qdm Qc8 QcE Qfz QaT Qbk QeL QbE Qfq Qf6 QdR Qf9 Qbl Qab Qam QcS Qag Qg8 Qgi Qg2 Qgc Qhe QfX Qhg QgW Qhi Qhb QgY Qhj Qha Qgz QgJ QeU QfS QgQ Qan Qhp Qhr QaM Qhf Qhn Qcq QhC Qhx Qhy Qge QaB QhD Qht QcQ Qg4 QdJ Qay QhG Qho Qg3 QgR QgU Qbr Qch Qea QbC Qfg Qav Qah QhJ Qb0 QeD Qhk Qgt QbV QhW Qb5 QhO Qd6 Qhc QhS Qg9 QhU QhX QhM QeQ Qfr Qcr QhK Qdw Qdq Qev Qac Qaz Qfx Qfe Qbb Qas Qca QeR Qes Qf3 QaC QbA QaW Qdc Qdz Qa5 QfL QhZ Qb2 Qaq.
Import alignment.
Import Qcl Qbs QfZ Qeb Qbt Qb1 Qgm QcF QiM Qkc QfQ Qao Qcs Qcv Qdy Qcq Qf7 Qgg QcB Qcw Qj0.
Import alignment.
Import QgK QFb Qsm QiL QYc QOg QAn Qa8 QMe Qxj QBs Qca Qx1 QgG Qbo QcW QbG Qac3 QVW Qac4 QBJ QgD Qabz Qf8 QE7 QZ Qbn Qks Qac9 Q5q QacC QacE Qac8 QacF QbZ Qap Qjs QZX QKg.
Theorem Yd8r input ctxt s0 k sys en gate ended raised rv lower child bs pl rows n bo arr tx log builder msg fence first:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start(Yh guestFn_process_unchecked_system_transaction)sys ->
reached(Yh guestFn_process_unchecked_system_transaction)sys YaI en ->
reached YaI en Yfh gate ->
YD QG.entry_call start lower ->YC QG.entry_call start lower ->
lower<=clock(snd(evaluate(Yh guestFn_process_unchecked_system_transaction,sys))) ->
FLOOKUP(globals en)(strlit "ev")=Some(ValWord child) ->YdS child ->YH child ->Yj en child 112=Word msg ->
YcV gate bs pl rows n bo arr tx log builder msg fence first ->Yaj bs tx ->w2n YG<=w2n bs ->
(raised=false ->Ydc gate child msg) ->evaluate(Yfh,gate)=(Ydt raised rv,ended) ->
YcV ended bs pl rows n bo arr tx log builder msg fence first.
Proof.
intros D start Sys Entry At U P Time Ev Cells Fr Link G Order Floor Handle Run.
set(base:=YS bs pl rows n bo arr tx log builder fence first).
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YR guestAst _ s0 D)]).
pose proof(Yn _ _ _ _ _ _ Sys Entry)as Root;pose proof(path_mapped _ _ _ _ M Root)as Me;pose proof(path_mapped _ _ _ _ Me At)as Mg.
destruct raised;[exact(Yd8j gate ended rv bs tx msg fence first base Mg G Run)|].
assert(Tm:lower<=clock ended)by(pose proof(YaO _ _ _ _(Yn _ _ _ _ _ _ Entry At))as C;rewrite Run in C;cbn[snd]in C;lia).
assert(Reg:base fence(w2n first-w2n fence))by(right;auto).
assert(Finish:forall u,reached YaI en Yfz u ->evaluate(Yfz,u)=(Some(panSem.Return rv),ended) ->YaU u bs tx msg fence first base ->YaU ended bs tx msg fence first base).
{ intros u Visit End Gu;exact(Yd8p start en u ended lower child bs tx msg fence first base rv M(Yae _ _ _ D)U P Root Ev Cells Fr Link Visit Reg Gu End Tm). }
destruct(YG8 gate ended false rv bs tx msg fence first base Mg G Run)
as[(_&Visit&End)|(end_arm&key&stop&copied&last&Where&Rest&Frame&K& (Al&Gap&Obs) &Gc&Exit)].
- apply(Finish gate(Yn _ _ _ _ _ _ At Visit)End G).
- change(reached Yfh gate Yfz end_arm/\evaluate(Yfz,end_arm)=(Some(panSem.Return rv),ended))in Exit;destruct Exit as(Next&End).
apply(Finish end_arm(Yn _ _ _ _ _ _ At Next)End).
set(owns:=Yah base key stop);pose proof(path_mapped _ _ _ _ Mg Where)as Mc.
destruct(YKv gate copied child bs tx msg fence first base key stop Fr G(Handle eq_refl)Obs)as(tab&Ec&Wc&Field).
assert(Slot:Yan copied child 168 tab)by(split;[exact(Ycf copied child 168 Mc Fr ltac:(lia)eq_refl)|exact Wc]).
destruct(Yd8d copied last child tab key bs tx msg fence first owns Mc Fr K Ec Slot Field Gc ltac:(left;left;left;left;auto)ltac:(left;left;right;auto) (or_introl Reg)ltac:(pose proof(w2n_lt stop);lia) (YrN key stop base Al Gap)Rest)
as(warmed&fin&Warm&Tail&Eq&Kw&Gw).
pose proof(Yn _ _ _ _ _ _ At(Yn _ _ _ _ _ _ Where Warm))as Site.
destruct(Yd8q input ctxt s0 k sys warmed fin key stop lower bs pl rows n bo arr tx log builder msg fence first D Sys(Yn _ _ _ _ _ _ Entry Site)U P Time Gw Order Floor Kw Al Gap Tail)
as(post&z&Stores&Done&Back&Gz).
pose proof(Yd8m en post z child bs tx msg fence first owns Me Ev Cells Fr Link(Yn _ _ _ _ _ _ Site Stores) (or_introl Reg)Gz Done)as Good.
change(YaU(Yl end_arm)bs tx msg fence first base);rewrite Frame,Eq,Back.
exact(YAL z bs tx msg fence first owns base(fun b l O=>or_introl O)Good).
Qed.
End QacG.

Module QacH.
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
Import Qow QAN Qrq QtT Qaa QI3 QI9 QQj Qby QwF Qy9 QbI Qjp Qaj Qau.
Import SourceSemantics Parameters.
Import QaEr Qt1 QJJ Qqv QCk QNs QNJ Qtm QQv QaEv Qc6 Qgj Qve QaMo Qa7 Qbi QaMl Qva QaMs QiW QaMm QcB Qgg Qf7 Qcw QaEu QaO.
Theorem Yd8s input ctxt s0 k en st last rv nib addr:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start YaI en ->reached YaI en after_block_read st ->
scratchStart<=w2n addr ->Ygb en addr ->FLOOKUP(globals st)YaH=Some(ValWord nib) ->w2n nib+64<=w2n addr ->
evaluate(after_block_read,st)=(Some(panSem.Return rv),last) ->memory last addr=memory st addr.
Proof.
intros D start Root Sub Floor Order Nib Below Run.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YR guestAst _ s0 D)]).
pose proof(Yae _ _ _ D)as Base.
pose proof(YP _ _(proj1 M)_ _(Yn _ _ _ _ _ _ Root Sub))as C.
apply(YjQ st last addr rv C);[|exact Run];split.
- intros site f xs Sem Here;unfold YcwT in Sem;apply Bool.orb_true_iff in Sem as[H|H];apply bool_decide_spec in H;subst f;intros u b ls rt r t At Prior Enter E Flow;pose proof(Yn _ _ _ _ _ _ Sub At)as Visit.
+refine(YbpM start en u t site xs b ls rt r M Base Root Visit Here Enter E Flow(YiB addr(memory st addr))_ Prior);intros a Eq;change(a=addr)in Eq;subst;exact Floor.
+pose proof(Yn _ _ _ _ _ _ Root Visit)as All;assert(Lane:=YcOw start u site xs _ ls rt M Base All Here Enter).
destruct(Order _ _ Visit(YbqK _ _ _ Here(or_intror eq_refl)))as[(lo&hi&_&Sp&Bound)(hp&fp&sp&Ptr&Ordered)].
assert(Arenas:YcOJ(set_locals ls(dec_clock u))addr).
{ destruct(proj2 Ptr)as(_&S);change(FLOOKUP(globals u)(strlit "scratch_ptr")=Some(ValWord sp))in S.
rewrite S in Sp;injection Sp as<-;exists hp,fp,sp;exact(conj Ptr(conj Ordered(proj2 Bound))). }
assert(Fields:YcOI(set_locals ls(dec_clock u))).
{ split;[|exact Lane];intros i e field_state val In Seen Read.
assert(Cs:code u=Yi)by exact(YP _ _(proj1 M)_ _ All).
pose proof Enter as(vs&Args&Look&Tick);pose proof(Yai _ _ _ _ _ _ _ _ _ Cs decoder_code Look)as Eq;subst b.
exact(YcOT start u field_state site xs _ ls rt i e val(proj1 M)
(YZg input ctxt s0 k D)All Here Enter Seen Read). }
unfold Ymt in*;rewrite(YcOL start u t site xs b ls rt r addr M Base All Here Enter Floor Arenas Fields E Flow);exact Prior.
- intros site u f xs b ls rt At Here Fixed Enter;apply bool_decide_spec in Fixed;subst f.
pose proof(proj2(Yak YaH Yqs(proj1 witness_nibble_key)_ _ _ _ C(proj2 witness_nibble_key)At))as G.
apply(Ycwz st u site xs b ls rt nib addr C At Here Enter);[rewrite G;exact Nib|exact Below].
Qed.
End QacH.

Module Q3Q.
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
Import QdE QaKm QfO Qcb Qan Qjb Ql3 QiY Qqh Qcv Qao Qac Qah Qax Qbl QJ Qaf QG Qk2 Qam QcT Qa1 Qj2 QN QT QjX QmN QbK Qav Qvt Qad Qae QQ QaS QcB Qh8 Qay.
Open Scope N_scope.
Local Opaque evaluate Yi.

Local Example cache_init_workspace_checks:
forallb(YaG Y0f YGt)(functions guestAst)=true/\
forallb(YaG Y0f writer_family)(functions guestAst)=true.
Proof. vm_compute;split;reflexivity. Qed.

Local Lemma Yd8t {F} a b(s u:state 64 F)p:
code s=Yi ->Y0f(Seq a b)=false ->
excludes_site Y0f YGt a=true ->Y0f p=true ->
reached(Seq a b)s p u ->exists t,evaluate(a,s)=(None,t) /\reached b t p u.
Proof.
intros C Off A Mark Path.
destruct(Ya2 _ _ _ _ Path)as[(<- & <-)|(q&t&Edge&Rest)];[congruence|].
inversion Edge;subst;[pose proof(YaT _ _(proj1 cache_init_workspace_checks)_ _ _ _ C A Rest);congruence|eauto].
Qed.

Theorem Yd8u {F}(start u:state 64 F):
mapped start ->base_addr start=n2w sourceBase ->
reached QG.entry_call start(Yh guestFn_state_init)u ->
exists ws,Yo u ws/\w2n YG<=w2n ws/\
(forall key,FLOOKUP(globals(YcC start))(strlit "mpt_key_scratch")=Some(ValWord key) ->
w2n key+16<=w2n ws) /\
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
change(reached(Seq YfX(Seq Yml(Seq YmS(Seq mpt_ssz_start(Seq YCF YEz)))))
entry(Yh guestFn_state_init)u)in Tail.
assert(M0:mapped entry)by exact M.
destruct(Yd8t YfX _ entry u _(proj1 M0)eq_refl eq_refl Mark Tail)as(a&Mem&T1).
pose proof(YQ _ _ _ _ Mem M0)as Ma.
pose proof(YxV entry a M0 Base Mem)as Aa.
destruct(Yd8t Yml _ a u _(proj1 Ma)eq_refl eq_refl Mark T1)as(b&Sha&T2).
pose proof(YQ _ _ _ _ Sha Ma)as Mb.
destruct(Yd8t YmS _ b u _(proj1 Mb)eq_refl eq_refl Mark T2)as(c&Sponge&T3).
pose proof(YQ _ _ _ _ Sponge Mb)as Mc.
assert(SpongeTail:reached YD0 c(Yh guestFn_state_init)u)by exact T3.
pose proof(Ybwl entry a b c M Base Mem Sha Sponge)as Floor.
destruct permanent_sponge_checks as(Closed&Early&Marks&Pure).
assert(NoInit:forall p s args,reached YD0 c p s ->YN p(strlit "mem_init")args ->False).
{ intros p s args Site Here;pose proof(YaT _ _ Closed _ _ _ _(proj1 Mc)Early Site)as No.
destruct p;cbn[YN]in Here;try contradiction;destruct Here as[->_];discriminate No. }
destruct(Ym9 YD0 c(w2n YG)(proj1 Mc)NoInit
Y0f(proj2 cache_init_workspace_checks)Marks Pure Floor _ u SpongeTail Mark)as(ws&W&WLo&Wh).
destruct(Yd8t mpt_ssz_start _ c u _(proj1 Mc)eq_refl eq_refl Mark T3)as(d&Ssz&T4).
pose proof(YQ _ _ _ _ Ssz Mc)as Md.
destruct(Yd8t YCF _ d u _(proj1 Md)eq_refl eq_refl Mark T4)as(e&Mpt&T5).
assert(Arenas:forall p(x y:state 64 F),arena_check Yy0 p=true ->
mapped x ->Y8 x ->evaluate(p,x)=(None,y) ->Y8 y).
{ intros p x y Safe Map A Run;exact(YvZ _ YIj p Safe x y None Map A Run Logic.I). }
pose proof(Arenas Yml a b ltac:(vm_compute;reflexivity)Ma Aa Sha)as Ab.
pose proof(Arenas YmS b c ltac:(vm_compute;reflexivity)Mb Ab Sponge)as Ac.
destruct(Arenas mpt_ssz_start c d ltac:(vm_compute;reflexivity)Mc Ac Ssz)as(hp&fp&sp& (Ptr&_) &_&Hi&_).
destruct(YcHR d e hp(proj1 Md)Ptr Hi Mpt)as(out&_&Stable).
destruct(Stable Y0f(proj2 cache_init_workspace_checks)_ u T5 Mark)as(Val&q&Q&Bound&Max).
change(Yo u q)in Q;unfold Yo in Q,W;rewrite W in Q;injection Q as<-.
assert(Startup:YcC start=e).
{ unfold YcC;cbn[List.fold_left];fold entry;rewrite Mem;cbn[snd];rewrite Sha;cbn[snd];
rewrite Sponge;cbn[snd];rewrite Ssz;cbn[snd];rewrite Mpt;reflexivity. }
pose proof(YQ _ _ _ _ Mpt Md)as Me.
assert(Nibble:exists nib,FLOOKUP(globals e)YaH=Some(ValWord nib) /\YaJ(w2n nib+64)(globals e)).
{ destruct(YbC _ _ _ _ _ Mpt Logic.I)as(vs&pc&ls&sh&val&z&Args&Look&Run&_& ->).
assert(Fn:FLOOKUP Yi(strlit "mpt_init")=Some([],(Yh guestFn_mpt_init,One)))
by(vm_compute;reflexivity).
pose proof(Yai _ _ _ _ _ _ _ _ _(proj1 Md)Fn Look)as ->.
exact(YcSy(set_locals ls(dec_clock d))z hp val(proj1 Md)Ptr Hi Run). }
destruct mpt_scratch_checks as(_&_&Excluded&Clean&Checked&NoHeapWrites).
exists ws;split;[exact W|split;[exact WLo|split]].
- intros key Name;rewrite Startup in Name.
destruct mpt_index_checks as(Keep&Safe&_).
pose proof(proj2(Yak _ _ Keep _ _ _ _(proj1 Me)Safe T5))as Same.
rewrite Same,Name in Val;injection Val as<-;exact Bound.
- destruct Nibble as(nib&Binding&NibFloor).
destruct nibble_key_checked as(NibClosed&After&_).
exists nib;split;[now rewrite Startup|split].
{ rewrite(proj2(Yak _ _ NibClosed _ _ _ _(proj1 Me)After T5));exact Binding. }
split.
+assert(NoMemInit:forall p s args,reached YEz e p s ->YN p(strlit "mem_init")args ->False).
{ intros p s args At Call.
pose proof(YaT _ _ Excluded _ _ _ _(proj1 Me)Clean At)as No.
destruct p;cbn[YN]in Call;try contradiction;destruct Call as[->_];discriminate No. }
destruct(Ym9 YEz e(w2n nib+64)(proj1 Me)NoMemInit
Y0f(proj2 cache_init_workspace_checks)Checked NoHeapWrites NibFloor _ u T5 Mark)
as(last&Here&Lo&_).
change(Yo u last)in Here;unfold Yo in Here;rewrite W in Here;injection Here as<-;exact Lo.
+intros digits H.
rewrite Startup in H;unfold Yo in H.
destruct NibFloor as(front&NibHeap&NibSpace&_).
rewrite H in NibHeap;injection NibHeap as<-;exact NibSpace.
Qed.

Theorem Yd8v {F}(start u:state 64 F):
mapped start ->base_addr start=n2w sourceBase ->
reached QG.entry_call start(Yh guestFn_state_init)u ->
exists ws,Yo u ws/\w2n YG<=w2n ws/\
(forall key,FLOOKUP(globals(YcC start))(strlit "mpt_key_scratch")=Some(ValWord key) ->
w2n key+16<=w2n ws) /\
(exists nib,FLOOKUP(globals(YcC start))YaH=Some(ValWord nib) /\
FLOOKUP(globals u)YaH=Some(ValWord nib) /\w2n nib+64<=w2n ws).
Proof.
intros M Base Visit;destruct(Yd8u start u M Base Visit)
as(ws&Heap&Sponge&Key&nib&Nib&Local&Space&Earlier).
exists ws;split;[exact Heap|split;[exact Sponge|split;[exact Key|]]].
exists nib;exact(conj Nib(conj Local Space)).
Qed.
End Q3Q.

Module QlK.
Import Base.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics.
Import Q3Q QcB Qh8 Qjb QdE Qbk Qa9 QeL QfC QbH QQ QG Qaf QJ QN QT Qaj Qau Qah Qfz Qdb Qay Qam Qac Qaa Qax QaT QbE Qa1.
Open Scope N_scope.
Local Opaque evaluate.
Local Transparent Yi.

Local Example state_init_keeps_nibble_pointer:
keeps_key YaH YsP(Yh guestFn_state_init)=true.
Proof. vm_compute;reflexivity. Qed.

Theorem Y20 input ctxt s0 k st:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start Yem st ->
FLOOKUP(globals st)YaH=FLOOKUP(globals(YcC start))YaH.
Proof.
intros D start Site.
assert(M:mapped start).
{ split;[change(code s0=Yi);unfold Yi;exact(evaluate_decls_functions _ guestAst s0 D)|
change(memaddrs s0=ordinaryDomain);exact(YR guestAst _ s0 D)]. }
destruct(Yki _ _ _ _ _ initialized_tail_parent(proj1 M)Site eq_refl)as(pre&P&Edge).
rewrite initialize_then_tail_shape in Edge;destruct(seq_child_cases _ _ _ _ _ Edge)as[[Bad _]|[_ Returned]].
{ assert(N:Yem<>discard "state_init" YGo)by(vm_compute;discriminate);exfalso;apply N;exact Bad. }
destruct(YbC _ _ _ _ _ Returned Logic.I)as(vs&body&ls&sh&v&last&Args&Look&Run&_& ->).
assert(C:code pre=Yi)by exact(YP _ _(proj1 M)_ _ P).
assert(Fn:FLOOKUP Yi(strlit "state_init")=Some(
[(strlit "nodedb",One);(strlit "state_root",One);(strlit "codedb",One)],(Yh guestFn_state_init,One)))
by(vm_compute;reflexivity).
pose proof(Yai _ _ _ _ _ _ _ _ _ C Fn Look)as ->.
assert(At:reached QG.entry_call start(Yh guestFn_state_init)(set_locals ls(dec_clock pre))).
{ eapply reached_child;[eapply reached_child;[exact P|rewrite initialize_then_tail_shape;apply seq_left_run]|].
apply called_run with(rt:=sh);exists vs;split;[exact Args|split;[exact Look|]].
exact(YkC _ _ _ _ Returned). }
destruct(Yd8v start _ M(Yae _ _ _ D)At)
as(_&_&_&_& (nib&Startup&Binding&_)).
change(FLOOKUP(globals last)YaH=FLOOKUP(globals(YcC start))YaH).
pose proof(Yap _ _(proj1 nibble_key_checked) (Yh guestFn_state_init,set_locals ls(dec_clock pre))
C state_init_keeps_nibble_pointer _ _ Run)as Keep.
exact(eq_trans Keep(eq_trans Binding(eq_sym Startup))).
Qed.

Theorem Ykc input ctxt s0 k sys p u:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start(Yh guestFn_process_unchecked_system_transaction)sys ->
reached(Yh guestFn_process_unchecked_system_transaction)sys p u ->
FLOOKUP(globals u)YaH=FLOOKUP(globals(YcC start))YaH.
Proof.
intros D start Root Later.
assert(C:code start=Yi).
{ change(code s0=Yi);unfold Yi;exact(evaluate_decls_functions _ guestAst s0 D). }
destruct system_entry_after_state_init as(Closed&Safe&Bad).
destruct(Yfm _ _ _ Closed _ _ _ _ C Safe Bad Root)as(q&st&K&Visit&From).
pose proof(Yc5 Yd3 _ _ _ _ C Visit K)as In;rewrite unique_initialized_tail in In;destruct In as[<-|[]].
pose proof(Yn _ _ _ _ _ _ From Later)as Route.
assert(Stable:keeps_key YaH YsP Yem=true)by(vm_compute;reflexivity).
rewrite(proj2(Yak _ _(proj1 nibble_key_checked)_ _ _ _
(YP _ _ C _ _ Visit)Stable Route)).
exact(Y20 input ctxt s0 k st D Visit).
Qed.
End QlK.

Module QuS.
Import Base.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem.
Import QaWz QdE Qan QcL Qas QbA Qad QcB.

Open Scope N_scope.

Definition You {F}(start s:state 64 F)ws lo hi:Prop:=
w2n YG<=hi/\
(forall key,FLOOKUP(globals(YcC start))(strlit "mpt_key_scratch")=Some(ValWord key) ->
w2n key+16<=hi) /\
(forall digits,Yo(YcC start)digits ->w2n digits+640<=hi) /\
(forall nib,FLOOKUP(globals(YcC start))YaH=Some(ValWord nib) ->w2n nib+64<=hi) /\
(forall hash,FLOOKUP(globals(YcC start))(strlit "mpt_hash_scratch")=Some(ValWord hash) ->w2n hash+40<=hi) /\
exists tab arr count,memory s ws=panSem.Word tab/\w2n arr+16*count<=w2n ws/\
Ycpj s ws tab arr hi count lo hi.

Theorem YLK {F}(start s t:state 64 F)ws lo hi:
You start s ws lo hi ->
memaddrs t=memaddrs s ->be t=be s ->memory t ws=memory s ws ->
(forall a,hi<=w2n a ->w2n a+8<=w2n ws ->memory t a=memory s a) ->
You start t ws lo hi.
Proof.
intros(Sp&Key&Digits&Nibbles&Hash&tab&arr&count&Pointer&Extent&Registry)Dom Byte Saved Words.
split;[exact Sp|split;[exact Key|split;[exact Digits|split;[exact Nibbles|split;[exact Hash|]]]]].
exists tab,arr,count;split;[now rewrite Saved|split;[exact Extent|]].
exact(Ycpl s t ws tab arr hi count lo hi Registry Dom Byte Words).
Qed.

Lemma Y2a {F}(s:state 64 F)hp ws item:
YbU s hp ws item ->w2n ws+8<=w2n hp.
Proof.
intros(_&_&_&Earlier&Ready).
assert(Header:YZ item(Yx item)88)by(left;auto).
pose proof(proj2(Yda s hp item _ _ Ready Header));lia.
Qed.
End QuS.

Module QCr.
Import Base.
Import words.
Import finite_map.
Import panSem panProps.
Import Ast.
Import SourceSemantics.
Import QlK QdE QcB Qcw Qf7 Qgg QaS Qai QaM QG Qaf QJ QN QT Qad Qae Qan Qaa.
Open Scope N_scope.
Local Opaque evaluate.
Local Transparent Yi.

Definition YNC {F}(start:state 64 F) (ceiling a:word 64):=
w2n YG<=w2n a/\ w2n a+8<=w2n ceiling/\
exists nib,FLOOKUP(globals(YcC start))YaH=Some(ValWord nib) /\w2n nib+64<=w2n a.

Lemma Yd8w {F}(start:state 64 F)ceiling a:
YNC start ceiling a ->88<=w2n a.
Proof.
intros(Sponge&_);assert(88<=w2n YG)by(vm_compute;discriminate);lia.
Qed.

Theorem Yd8x input ctxt s0 k sys en last lower base ceiling a ret:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start(Yh guestFn_process_unchecked_system_transaction)sys ->
reached(Yh guestFn_process_unchecked_system_transaction)sys after_block_read en ->
YD QG.entry_call start lower ->
YC QG.entry_call start lower ->
Yo en base ->w2n base<=w2n Yz ->w2n ceiling<=w2n base ->
YNC start ceiling a ->
evaluate(after_block_read,en)=(Some(panSem.Return ret),last) ->lower<=clock last ->
memory last a=memory en a.
Proof.
intros D start Sys Visit Prior Saved H Max Fit(Sponge&Low& (nib&Startup&Room))Run Cut.
assert(C:code start=Yi).
{ change(code s0=Yi);unfold Yi;exact(evaluate_decls_functions _ guestAst s0 D). }
pose proof(Yn _ _ _ _ _ _ Sys Visit)as At.
pose proof(YP _ _ C _ _ At)as Ce.
assert(Ptr:FLOOKUP(globals en)YaH=Some(ValWord nib)).
{ rewrite(Ykc input ctxt s0 k sys after_block_read en D Sys Visit);exact Startup. }
apply(YjQ en last a ret Ce);[|exact Run].
exact(initialized_witness_word input ctxt s0 k en last base nib a lower ret
D At H Max ltac:(lia)Ptr Room Sponge Prior Saved Run Cut).
Qed.

Import Qac QuS.

Definition YVu {F}(start s t:state 64 F)ceiling:Prop:=
memaddrs t=memaddrs s/\be t=be s/\
forall a,YNC start ceiling a ->memory t a=memory s a.

Lemma Yd8y {F}(start s t u:state 64 F)ceiling:
YVu start s t ceiling ->YVu start t u ceiling ->
YVu start s u ceiling.
Proof.
intros(D1&B1&W1)(D2&B2&W2);split;[now rewrite D2|split;[now rewrite B2|]].
intros a Guard;now rewrite W2,W1 by exact Guard.
Qed.

Lemma Yd8z {F}(start s t:state 64 F)ceiling:
Yl t=Yl s ->YVu start s t ceiling.
Proof.
intros E;split;[exact(f_equal(@memaddrs _ _)E)|split;[exact(f_equal(@be _ _)E)|]].
intros a _;exact(f_equal(fun x=>memory x a)E).
Qed.

Lemma Yd90 {F}(start s t:state 64 F)ceiling:
memaddrs t=memaddrs s ->be t=be s ->
(forall a,88<=w2n a ->w2n a+8<=w2n ceiling ->memory t a=memory s a) ->
YVu start s t ceiling.
Proof.
intros Dom Byte Words;split;[exact Dom|split;[exact Byte|]].
intros a Guard;exact(Words a(Yd8w start ceiling a Guard)(proj1(proj2 Guard))).
Qed.

Theorem Yd91 {F}(start s t:state 64 F)ceiling ws lo hi:
YVu start s t ceiling ->You start s ws lo hi ->
w2n ws+8<=w2n ceiling ->hi<=w2n ws ->
(exists nib,FLOOKUP(globals(YcC start))YaH=Some(ValWord nib)) ->
You start t ws lo hi.
Proof.
intros(Dom&Byte&Words)Layout Space Upper(nib&Binding).
pose proof Layout as(Sponge&_&_&Nibble&_).
pose proof(Nibble nib Binding)as Room.
refine(YLK start s t ws lo hi Layout Dom Byte _ _).
- apply Words;split;[lia|split;[exact Space|exists nib;split;[exact Binding|lia]]].
- intros a Above Below;apply Words;split;[lia|split;[lia|exists nib;split;[exact Binding|lia]]].
Qed.
End QCr.

Module QSJ.
Import Qar QIl QPZ QaA QaV Qgo Qai QfD QZ Qg5 QgX.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ Qaf QaN Qeq Qah QcG Qe0 Qfh QcU Qdu QbO Qbv QdN QU QaS Qdx QcY ProtectedGlobal Qby Qco Qax.
Open Scope N_scope.

Import Parameters.
Import Qa9 Qbk Qf2 QbE QbH QfC Qay Qam Qa1 Qag Qak QQ Qaa QbC QaT Qdb Qfs Qf1 Qdi QeB Qbx QaY QG Qa7 Qad Qae Qao QbN.
Import SourceSemantics.
Import Qab Qaj QcT Qey Qbd QbQ Qd2 QaQ QaH Qdp QZ Qbl QG Qc6 QdS QeK QcC.
Local Opaque guestAst Yi.
Import Qek.
Import lemmas.
Import Qau QY QU Qaw Qak QZ Qdm Qc8 QcE Qfz QaT Qbk QeL QbE Qfq Qf6 QdR Qf9 Qbl Qab Qam QcS Qag Qg8 Qgi Qg2 Qgc Qhe QfX Qhg QgW Qhi Qhb QgY Qhj Qha Qgz QgJ QeU QfS QgQ Qan Qhp Qhr QaM Qhf Qhn Qcq QhC Qhx Qhy Qge QaB QhD Qht QcQ Qg4 QdJ Qay QhG Qho Qg3 QgR QgU Qbr Qch Qea QbC Qfg Qav Qah QhJ Qb0 QeD Qhk Qgt QbV QhW Qb5 QhO Qd6 Qhc QhS Qg9 QhU QhX QhM QeQ Qfr Qcr QhK Qdw Qdq Qev Qac Qaz Qfx Qfe Qbb Qas Qca QeR Qes Qf3 QaC QbA QaW Qdc Qdz Qa5 QfL QhZ Qb2 Qaq.
Import alignment.
Import Qcl Qbs QfZ Qeb Qbt Qb1 Qgm QcF QiM Qkc QfQ Qao Qcs Qcv Qdy Qcq Qf7 Qgg QcB Qcw Qj0.
Import alignment.
Import QgK QFb Qsm QiL QcW QOg QIl Qf7 Qgg QacH QiW Qf8 Qaq.
Definition Ykt {F}(en:state 64 F)(msg a:word 64):=YB msg 176 a \/(scratchStart<=w2n a/\Ygb en a).
Lemma YRJ {F}(en:state 64 F)msg a:Ykt en msg a ->message_external_word msg a.
Proof. intros[O|(H&_)];[now left|now right]. Qed.
Lemma Yd92 input ctxt s0 k sys dispatch en last lower bs tx msg fence first owns rv a:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start(Yh guestFn_process_unchecked_system_transaction)sys ->
reached(Yh guestFn_process_unchecked_system_transaction)sys YaI dispatch ->reached YaI dispatch after_block_read en ->
YD QG.entry_call start lower ->YC QG.entry_call start lower ->
YaU en bs tx msg fence first owns ->w2n YG<=w2n bs ->Ykt dispatch msg a ->
evaluate(after_block_read,en)=(Some(panSem.Return rv),last) ->lower<=clock last ->memory last a=memory en a.
Proof.
intros D start Sys Active Site U P(hp&old&fresh&warm&Hp&Al&Hi&BsFit&TxFit&F0&F1&F2&Bs&_)Floor Obs Run Time.
pose proof(Yn _ _ _ _ _ _ Active Site)as W;pose proof(Yn _ _ _ _ _ _ Sys W)as Root.
destruct(Ycwx input ctxt s0 k sys after_block_read en D Sys W)as(owner&nib&B&Nib&Nlo);rewrite Bs in B;injection B as<-.
assert(C:code start=Yi)by exact(evaluate_decls_functions _ guestAst s0 D).
destruct Obs as[(L&End)|(High&Order)].
- apply(YjQ en last a rv(YP _ _ C _ _ Root));[|exact Run].
apply(initialized_witness_word input ctxt s0 k en last hp nib a lower rv D Root Hp Hi ltac:(lia)Nib);try assumption;lia.
- apply(Yd8s input ctxt s0 k dispatch en last rv nib a D(Yn _ _ _ _ _ _ Sys Active)Site High Order Nib);[change(w2n hp<=scratchStart)in Hi;lia|exact Run].
Qed.
Import QCr Qbs.
Theorem Yd93 input ctxt s0 k sys dispatch st last lower bs pl rows n bo arr tx log builder msg fence first(owns:word 64->N->Prop)(Cover:forall b l,YS bs pl rows n bo arr tx log builder fence first b l ->owns b l)target rv:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start(Yh guestFn_process_unchecked_system_transaction)sys ->
reached(Yh guestFn_process_unchecked_system_transaction)sys YaI dispatch ->reached YaI dispatch block_lookup_tail st ->
YD QG.entry_call start lower ->YC QG.entry_call start lower ->
YaU st bs tx msg fence first owns ->w2n YG<=w2n bs ->
Ya st(strlit "addr")target ->w2n target+20<=dimword 64 ->
(forall a,Ycy target 20 a ->exists b len,owns b len/\YB b len a) ->
evaluate(block_lookup_tail,st)=(Some(panSem.Return rv),last) ->lower<=clock(snd(evaluate(Yh guestFn_process_unchecked_system_transaction,sys))) ->
YaU last bs tx msg fence first owns/\
(forall a,Ykt dispatch msg a ->memory last a=memory st a) /\
(forall a,YNC start bs a ->memory last a=memory st a).
Proof.
intros D start Sys EntryD LocalSite U P G Floor Addr Fit Query Run Time.
pose proof(Yn _ _ _ _ _ _ EntryD LocalSite)as Site.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YR guestAst _ s0 D)]).
pose proof(path_mapped _ _ _ _ M(Yn _ _ _ _ _ _ Sys Site))as Ms.
destruct(Yph _ _ st last target rv LocalSite(proj1 Ms)Addr Run)as[Eq|(en&fin&before&done_&v&AtMark&Entry&Key&Mark&Next&_&AtW&Read&Exit)].
- split;[|split;intros a _;change(memory(Yl last)a=memory st a);now rewrite Eq].
change(YaU(Yl last)bs tx msg fence first owns);rewrite Eq;exact G.
- assert(MarkG:YaU en bs tx msg fence first owns)by(change(YaU(Yl en)bs tx msg fence first owns);rewrite Entry;exact G).
assert(Me:mapped en)by(change(mapped(Yl en));rewrite Entry;exact Ms).
destruct(Yd5G en fin bs pl rows n bo arr tx log builder msg fence first owns Cover target v Me MarkG Fit Query Key Mark)as(Fin&Kept).
assert(Gw:YaU before bs tx msg fence first owns)by(change(YaU(Yl before)bs tx msg fence first owns);rewrite Next;exact Fin).
pose proof(Yn _ _ _ _ _ _ EntryD AtW)as SysW;pose proof(YaO _ _ _ _ SysW)as End;rewrite Read in End;cbn[snd]in End.
pose proof(Yd8T input ctxt s0 k sys before done_ lower bs pl rows n bo arr tx log builder msg fence first owns Cover rv D Sys SysW U P Gw Floor Read ltac:(lia))as Gt.
split;[change(YaU(Yl last)bs tx msg fence first owns);rewrite Exit;exact Gt|].
assert(Chain:forall a,YHb owns a ->memory done_ a=memory before a ->memory last a=memory st a).
{ intros a Owned W.
change(memory(Yl last)a=memory st a);rewrite Exit;change(memory done_ a=memory st a);rewrite W.
change(memory(Yl before)a=memory st a);rewrite Next;change(memory fin a=memory st a).
rewrite(Kept a Owned);change(memory(Yl en)a=memory st a);now rewrite Entry. }
split.
+intros a Obs;apply Chain.
*exact(proj1(message_external_region en bs tx msg fence first owns a MarkG
(Cover _ _(or_intror(conj eq_refl eq_refl))) (YRJ _ _ _ Obs))).
*exact(Yd92 input ctxt s0 k sys dispatch before done_ lower bs tx msg fence first owns rv a
D Sys EntryD AtW U P Gw Floor Obs Read ltac:(lia)).
+intros a Older;apply Chain.
*left;exists(n2w 88),(w2n bs+80-88);split.
-- apply Cover;left;left;unfold Ybq;right;right;right;right;right;auto.
-- unfold YB;change(w2n(n2w 88:word 64))with 88.
pose proof(Yd8w _ _ _ Older);pose proof(proj1(proj2 Older));lia.
*pose proof Gw as(hp&old&fresh&warm&Hp&_&Max&BsFit&TxFit&Fence&Message&Header&_).
exact(Yd8x input ctxt s0 k sys before done_ lower hp bs a rv
D Sys SysW U P Hp Max ltac:(lia)Older Read ltac:(lia)).
Qed.
Theorem Yd94 input ctxt s0 k sys dispatch st last lower bs pl rows n bo arr tx log builder msg fence first(owns:word 64->N->Prop)(Cover:forall b l,YS bs pl rows n bo arr tx log builder fence first b l ->owns b l)target rv:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start(Yh guestFn_process_unchecked_system_transaction)sys ->
reached(Yh guestFn_process_unchecked_system_transaction)sys YaI dispatch ->reached YaI dispatch block_lookup_tail st ->
YD QG.entry_call start lower ->YC QG.entry_call start lower ->
YaU st bs tx msg fence first owns ->w2n YG<=w2n bs ->
Ya st(strlit "addr")target ->w2n target+20<=dimword 64 ->
(forall a,Ycy target 20 a ->exists b len,owns b len/\YB b len a) ->
evaluate(block_lookup_tail,st)=(Some(panSem.Return rv),last) ->lower<=clock(snd(evaluate(Yh guestFn_process_unchecked_system_transaction,sys))) ->
YaU last bs tx msg fence first owns/\forall a,Ykt dispatch msg a ->memory last a=memory st a.
Proof.
intros D start Sys At Visit U P Group Floor Addr Fit Query Run Time.
destruct(Yd93 input ctxt s0 k sys dispatch st last lower bs pl rows n bo arr tx log builder msg fence first owns Cover target rv
D Sys At Visit U P Group Floor Addr Fit Query Run Time)as(Post&Keep&_).
exact(conj Post Keep).
Qed.
End QSJ.

Module Q7m.
Import Base Classical.
Import words.
Import finite_map.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QT QU Qac QaN QJ Qaw QN Qaf Qeb QaB Qn4 QiB Qaa QQ.
Open Scope N_scope.
Local Opaque evaluate Yi.

Import asm.
Import QaRF QeK QgB Qae QzF QaS Qad Qao Qaf.
Local Abbreviation ext:=(Yh guestFn_ext_code_of).
Local Abbreviation opt:=(Yh guestFn_get_account_optional).
Local Abbreviation codebody:=(Yh guestFn_get_code).
Local Abbreviation opttail:=(YmO opt).
Import QaY3 QaY4 QHj.
Local Opaque guestAst Yi YbVi.
Import QaY5.
Definition Yd95 {F} root(start result lookup:state 64 F):=exists get final acc args ls value,
reached root start(Yh guestFn_get_account)get/\evaluate(Yh guestFn_get_account,get)=(Some(panSem.Return acc),final) /\
extra.OPT_MMAP(eval get)[Var Local(strlit "addr")]=Some args/\lookup_code Yi(strlit "get_account_optional")args=Some(Yh guestFn_get_account_optional,(ls,One)) /\
evaluate(Yh guestFn_get_account_optional,set_locals ls(dec_clock get))=(Some(panSem.Return value),result) /\Yl lookup=Yl final.
Lemma Yd96 {F} root(start ex ef:state 64 F)target ev:
reached root start ext ex ->code ex=Yi ->Ya ex(strlit "addr")target ->
evaluate(ext,ex)=(Some(panSem.Return ev),ef) ->
exists mark after result val lookup codefin cv,Ya mark(strlit "addr")target/\Yl mark=Yl ex/\
evaluate(YdX 8 "addr",mark)=(None,after) /\reached root start opttail after/\
evaluate(opttail,after)=(Some(panSem.Return val),result) /\
reached root start codebody lookup/\evaluate(codebody,lookup)=(Some(panSem.Return cv),codefin) /\
Ya lookup(strlit "addr")target/\Yl ef=Yl codefin/\Yd95 root start result lookup/\
(forall low,mapped ex ->YaJ low(globals ex) ->YaJ low(globals lookup)) /\
(forall hp limit bs tab,mapped ex ->Yo result hp ->w2n hp<=w2n Yz ->w2n limit<=w2n hp ->YED result limit bs tab ->
exists next,Yo lookup next/\w2n hp<=w2n next<=w2n Yz/\YED lookup limit bs tab) /\
(forall hp,mapped ex ->Yo result hp ->w2n hp<=w2n Yz ->exists next,Yo lookup next/\w2n hp<=w2n next<=w2n Yz/\FLOOKUP(globals lookup)(strlit "ts")=FLOOKUP(globals result)(strlit "ts") /\memaddrs lookup=memaddrs result/\be lookup=be result/\(forall a,w2n a+8<=w2n hp ->memory lookup a=memory result a)) /\
forall hp owner tab stop,mapped ex ->Yo ex hp ->w2n hp<=w2n Yz ->w2n owner+48<=w2n hp ->w2n tab+88<=w2n hp ->
Ysn result owner tab stop ->Ysn lookup owner tab stop.
Proof.
intros At C Addr Run.
change(evaluate(DecCall(strlit "a")One(strlit "get_account")[Var Local(strlit "addr")](local_tail ext),ex)=(Some(panSem.Return ev),ef))in Run.
destruct(YJS _ _ _ _ _ _ _ _ _ _ At Run)as(vs&pc&ls&rt&acc&endget&endext&A&L&GetAt&Get&Post&Tail&ExtExit).
cbn[extra.OPT_MMAP eval]in A;rewrite Addr in A;injection A as<-.
assert(Fn:FLOOKUP Yi(strlit "get_account")=Some([(strlit "addr",One)],(Yh guestFn_get_account,One)))by(vm_compute;reflexivity).
pose proof L as FirstLookup;rewrite C in FirstLookup.
unfold lookup_code in L;rewrite C,Fn in L;destruct(_&&_)%bool in L;[injection L as<- <- <-|discriminate L].
lazymatch type of Get with evaluate(_,?st)=_=>set(get:=st)in*end.
assert(B:Ya get(strlit "addr")target)by reflexivity.
change(evaluate(DecCall(strlit "a")One(strlit "get_account_optional")[Var Local(strlit "addr")](local_tail(Yh guestFn_get_account)),get)=(Some(panSem.Return acc),endget))in Get.
destruct(YJS _ _ _ _ _ _ _ _ _ _ GetAt Get)as(args&pc&ls&rt&v&z&last&Args&Lk&OptAt&Body&_).
assert(Original:extra.OPT_MMAP(eval get)[Var Local(strlit "addr")]=Some args)by exact Args.
change(lookup_code(code ex)(strlit "get_account_optional")args=Some(pc,(ls,rt)))in Lk;rewrite C in Lk;pose proof Lk as Lookup.
cbn[extra.OPT_MMAP eval]in Args;rewrite B in Args;injection Args as<-.
assert(Decl:FLOOKUP Yi(strlit "get_account_optional")=Some([(strlit "addr",One)],(opt,One)))by(vm_compute;reflexivity).
unfold lookup_code in Lk;rewrite Decl in Lk;destruct(_&&_)%bool in Lk;[injection Lk as<- <- <-|discriminate Lk].
lazymatch type of Body with evaluate(_,?st)=_=>set(mark:=st)in*end.
change(evaluate(opt,mark)=(Some(panSem.Return v),z))in Body;change(reached root start opt mark)in OptAt.
pose proof Body as OptBody;rewrite(proj1 installed_account_marks)in Body,OptAt.
destruct(YaD(YdX 8 "addr")_ _ _ _ eq_refl Body)as(after&Mark&OptTail).
lazymatch type of Tail with evaluate(_,?st)=_=>set(caller:=st)in*end.
assert(Ac:Ya caller(strlit "addr")target)by(unfold caller,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact Addr).
destruct(YJS _ _ _ _ _ _ _ _ _ _ Post Tail)as(actual&f&locs&sh&cv&fin&lastc&Ar&Look&CodeAt&Code&TailAt&TailEnd&TailExit).
assert(Cc:code caller=Yi)by(change(code endget=Yi);rewrite(evaluate_code_invariant _ _ _ _ Get);exact C).
assert(Fc:FLOOKUP Yi(strlit "get_code")=Some([(strlit "code_hash",One);(strlit "addr",One)],(codebody,Comb[One;One])))by(vm_compute;reflexivity).
lazymatch type of Ar with extra.OPT_MMAP _ ?es=_=>change(extra.OPT_MMAP(eval caller)es=Some actual)in Ar end.
cbn[extra.OPT_MMAP]in Ar;destruct(eval caller(panLang.Load One(panLang.Op asm.Add[Var Local(strlit "a");panLang.Const(n2w 48)])))as[h|]eqn:Hash in Ar;[|discriminate Ar].
change(eval caller(Var Local(strlit "addr")))with(FLOOKUP(locals caller)(strlit "addr"))in Ar;rewrite Ac in Ar;injection Ar as<-.
unfold lookup_code in Look;rewrite Cc,Fc in Look;destruct(_&&_)%bool in Look;[injection Look as<- <- <-|discriminate Look].
lazymatch type of Code with evaluate(_,?en)=_=>exists mark,after,z,v,en,fin,cv end.
split;[reflexivity|split;[reflexivity|split;[exact Mark|split;[eapply reached_child;[exact OptAt|apply seq_right_run;exact Mark]|split;[exact OptTail|split;[exact CodeAt|split;[exact Code|split;[reflexivity|]]]]]]]].
split.
{ rewrite ExtExit,TailExit,(YjD _ _ _ _ TailEnd);reflexivity. }
split.
{ exists get,endget,acc,[ValWord target];eexists;exists v;split;[exact GetAt|split;[exact Get|split;[exact Original|split;[exact Lookup|split;[exact OptBody|reflexivity]]]]]. }
split.
{ intros low M Floor;exact(YbVj low(strlit "get_account")account_heap_checked _ _ _ _ FirstLookup(dec_clock ex)endget acc M Floor Get). }
split.
{ intros hp limit bs tab M H Hi Bound Layout.
destruct(YcvD get endget acc M Get)as(ys&lx&vx&zx&Ay&Ly&Gy&Carry).
change(extra.OPT_MMAP(eval get)[Var Local(strlit "addr")]=Some ys)in Ay;rewrite Original in Ay;injection Ay as<-;rewrite Lookup in Ly;injection Ly as<-;change(evaluate(opt,mark)=(Some(panSem.Return vx),zx))in Gy;rewrite OptBody in Gy;injection Gy as<- <-.
exact(Carry hp limit bs tab H Hi Bound Layout). }
split.
{ intros hp M H Hi.
destruct(YcvE get endget acc M Get)as(ys&lx&vx&zx&Ay&Ly&Gy&Carry).
change(extra.OPT_MMAP(eval get)[Var Local(strlit "addr")]=Some ys)in Ay;rewrite Original in Ay;injection Ay as<-;rewrite Lookup in Ly;injection Ly as<-;change(evaluate(opt,mark)=(Some(panSem.Return vx),zx))in Gy;rewrite OptBody in Gy;injection Gy as<- <-.
exact(Carry hp H Hi). }
intros hp owner tab stop M H Fit O T Row.
destruct(YcaX get endget hp acc M H Fit Get)as(ys&lx&vx&zx&Ay&Ly&Gy&Carry).
rewrite Original in Ay;injection Ay as<-;rewrite Lookup in Ly;injection Ly as<-;change(evaluate(opt,mark)=(Some(panSem.Return vx),zx))in Gy;rewrite OptBody in Gy;injection Gy as<- <-.
exact(Carry owner tab stop O T Row).
Qed.
End Q7m.

Module QacI.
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
Import Qow QAN Qrq QtT Qaa QI3 QI9 QQj Qby QwF Qy9 QbI Qjp Qaj Qau.
Import SourceSemantics Parameters.
Import QaEr Qt1 QJJ Q8M Qqv Qjq QaF QQv QaEv QyC QaEw.
Definition Yd97(p:prog 64):=match p with
|If _(Seq(Call _ f _)_)Skip=>bool_decide(f=strlit "set_delegation")|_=>false end.
Example empty_depth_plan:YeR(fun p=>Ylh p||Yd97 p)
(fun f=>bool_decide(f=strlit "prepare_dispatch"))YaY=true.
Proof. vm_compute;reflexivity. Qed.
Lemma Yd98 {F}(en:state 64 F) (P:state 64 F->Prop)p:
(forall s site,reached YaY en site s ->Yd3W site=false) ->
Yd97 p=true ->YdW YaY en P p.
Proof.
intros Never Checked;unfold Yd97 in Checked;solve_mark_match Checked;apply bool_decide_spec in Checked;subst.
intros s r t At Prior Run Flow;rewrite evaluate_eqn in Run;cbn[evaluate_body]in Run.
match type of Run with context[eval s ?guard]=>destruct(eval s guard)as[[[w]| |]|]eqn:G end;try solve[injection Run as _<-;exact Prior].
destruct(negb(bool_decide(w=n2w 0)))eqn:Choice in Run.
- exfalso;lazymatch type of At with reached _ _(If ?g ?yes ?no)_=>pose proof(branch_run g yes no s w G)as Step end;rewrite Choice in Step;cbn in Step.
pose proof(reached_child _ _ _ _ _ _ At Step)as Arm.
lazymatch type of Arm with reached _ _(Seq ?a ?b) ?u=>pose proof(reached_child _ _ _ _ _ _ Arm(seq_left_run a b u))as Call end.
pose proof(Never _ _ Call)as Bad;discriminate Bad.
- rewrite evaluate_eqn in Run;injection Run as _<-;exact Prior.
Qed.
Theorem Yd99 {F}(en:state 64 F)ev msg te(P:state 64 F->Prop)r t:
(forall s t,Yy t=Yy s ->P s ->P t) ->
mapped en ->FLOOKUP(globals en)(strlit "ev")=Some(ValWord ev) ->YH ev ->YdS ev ->
Yj en ev 112=panSem.Word msg ->w2n msg+176<=scratchStart ->Yj en msg 8=panSem.Word te ->
Yj en te 152=panSem.Word(n2w 0) ->
(forall entry,reached YaY en YaI entry ->FLOOKUP(globals entry)(strlit "ev")=Some(ValWord ev) ->
Yj entry ev 112=panSem.Word msg ->P entry ->forall out fin,evaluate(YaI,entry)=(out,fin) ->
Yaf out ->P fin) ->
evaluate(YaY,en)=(r,t) ->Yaf r ->P en ->P t.
Proof.
intros Same M Ev Fr Cells V Ext Link Zero Data Run Flow Init.
assert(De:memaddrs en(ev+n2w 112)%w)by(rewrite(proj2 M);apply(proj2 Cells);[lia|reflexivity]).
pose proof(fun s site=>Yd3c en s ev msg te site(proj1 M)Ev De V Link Zero)as Never.
assert(Auth:YboY en(ev+n2w 112)%w depth_authorizations).
{ apply(Yboe en ev msg M Ev Cells V Ext(proj1 Fr)).
intros p s args b ls rt At Here;pose proof(Never _ _ At)as N.
destruct p;cbn[YN]in Here;try contradiction;destruct Here as[->_];discriminate N. }
assert(Keep:YdW YaY en P YaY).
{ refine(Yyl _ _ P Same _ _ _ _ _ empty_depth_plan).
- intros p Q;apply orb_true_iff in Q as[Pure|Arm];[|exact(Yd98 en P p Never Arm)].
intros s out z At Prior E _;exact(Same _ _(Ydk _(@Yg5 _)p Pure s z out(YP _ _(proj1 M)_ _ At)E)Prior).
- intros site f args Q Here;apply bool_decide_spec in Q;subst f.
intros s b ls rt o z At Prior Enter E Good;pose proof Enter as(vs&Args&L&_).
assert(Fn:FLOOKUP Yi(strlit "prepare_dispatch")=Some([],(YaI,One)))by(vm_compute;reflexivity).
pose proof(Yai _ _ _ _ _ _ _ _ _(YP _ _(proj1 M)_ _ At)Fn L)as ->.
assert(Root:reached YaY en YaI(set_locals ls(dec_clock s))).
{ eapply reached_child;[exact At|];destruct site;cbn[YN]in Here;try contradiction;destruct Here as[-> ->];
first[apply(called_run _ _ _ _ _ _ _ Enter)|apply(bound_run _ _ _ _ _ _ _ _ _ Enter)]. }
pose proof(proj2(Yak _ _(proj1 active_writer_table)_ en _ _(proj1 M)depth_keeps_active At))as G.
exact(Data _ Root(eq_trans G Ev) (Yboc en s ev msg site args(proj1 M)V Auth At Here)(Same s(set_locals ls(dec_clock s))eq_refl Prior)o z E Good). }
apply(Keep _ r _(reached_root _ _)Init Run);destruct r as[[| | | |v|tag ex|event]|];exact Flow||contradiction.
Qed.
End QacI.

Module QPK.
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
Import QG QT QN QJ Qaf Qab QQ Qaj Qau QbI Qfa QwM Q1W QvI Qai QbH Qav QjW QA4 QdQ Qfc QVi QiT QbF QY QbE QcI QCW QU QZ QaL QbD QlR QdG.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import Qap Qgp QaYS QaF Qac QaEz Qam Qc5 QgN.
Lemma Yd9A {F}(start s:state 64 F):code start=Yi ->
reached QG.entry_call start preparation s ->
exists en z msg ret,reached QG.entry_call start Yfs en/\
Ya en(strlit "msg")msg/\Ya en(strlit "kind")(n2w 0) /\Ya s(strlit "msg")msg/\
evaluate(Yfs,en)=(Some(panSem.Return ret),z) /\Yl s=Yl z/\clock s=clock z.
Proof.
intros C R.
destruct preparation_origins as(_&B&D).
destruct checked_child_restore_parents as(_&_&_&_&_&_&_&_&A).
destruct(Yki _ _ _ _ _ A C R eq_refl)as(u&Ready&Step).
unfold QbE.after_open_site in Step;inversion Step;subst.
destruct(Yki _ _ _ _ _ B C Ready eq_refl)as(v&Skip&Next);unfold YPG in Next;inversion Next;subst.
match goal with E:evaluate(panLang.Skip,_)=(None,_) |- _=>rewrite evaluate_eqn in E;injection E as<- end.
destruct(Yki _ _ _ _ _ D C Skip eq_refl)as(x&Open&Call).
pose proof(YP _ _ C _ _ Open)as Cx;unfold root_open in Call;inversion Call;subst.
- exfalso;match goal with E:QJ.entry_call _ _ _ _ _ _|- _=>destruct E as(vs&_&L&_);
assert(Fn:FLOOKUP Yi(strlit "frame_open")=Some([(strlit "msg",One);(strlit "kind",One)],(Yh guestFn_frame_open,One)))by(vm_compute;reflexivity);
pose proof(Yai _ _ _ _ _ _ _ _ _ Cx Fn L)as Bad;discriminate Bad end.
- match goal with E:QJ.entry_call _ _ _ _ _ _|- _=>pose proof E as(vs&Args&L&_)end.
cbn[extra.OPT_MMAP eval loc]in Args;destruct(FLOOKUP(locals x)(strlit "msg"))as[msg|]eqn:Vmsg in Args;[injection Args as<-|discriminate Args].
assert(Fn:FLOOKUP Yi(strlit "frame_open")=Some([(strlit "msg",One);(strlit "kind",One)],(Yh guestFn_frame_open,One)))by(vm_compute;reflexivity).
unfold lookup_code in L;rewrite Cx,Fn in L;destruct(_&&_)%bool eqn:Shape in L;[injection L as EQ1 EQ2 EQ3;try subst|discriminate L].
apply andb_true_iff in Shape as(_&Rel);apply bool_decide_spec in Rel;inversion Rel as[|a v aa vv Sh Rest];subst;destruct(Ye9 msg(eq_sym Sh))as[m ->].
match goal with Run:evaluate(_,?en)=(Some(panSem.Return ?rv),?z) |- _=>exists en,z,m,rv end.
split;[eapply reached_child;[exact Open|eapply bound_run;eassumption]|].
split;[vm_compute;reflexivity|split;[vm_compute;reflexivity|split;[unfold Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact Vmsg|auto]]].
Qed.
Import QiU QcA Qbz.
Theorem Yd9B input ctxt s0 k s child lower:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
YD QG.entry_call start(lower+1) ->YC QG.entry_call start(lower+1) ->
reached QG.entry_call start preparation s ->lower<=clock s ->YF s child ->
exists en msg,reached QG.entry_call start Yfs en/\Ya en(strlit "msg")msg/\
Yj s child 112=panSem.Word msg/\w2n msg+176<=scratchStart/\
(forall a,w2n a<scratchStart ->memory s a=memory en a).
Proof.
intros D start U P At Time Active.
assert(C:code start=Yi)by exact(evaluate_decls_functions _ guestAst s0 D).
assert(M:mapped start)by(split;[exact C|exact(YR guestAst _ s0 D)]).
assert(B:base_addr start=n2w sourceBase)by exact(Yae _ _ _ D).
destruct(Yd9A start s C At)as(en&z&msg&ret&Open&Msg&Kind&Arg&Run&End&Clock).
destruct(Ycwn start s lower M B U P At Time)as(m&Arg' &Ext);unfold Ya in Arg,Arg';rewrite Arg in Arg';injection Arg' as<-.
pose proof(path_mapped _ _ _ _ M Open)as Me;pose proof(YWn en z _ Run)as Tick.
destruct(Y3l start en(lower+1)M B U P Open ltac:(lia))as(hp&fp&sp& (Hp&Fp&Sp) &Lo&Hi&Floor&Order&Top&Ah&Af&As_).
pose proof(YeE input ctxt s0 k QG.entry_call Yfs en(strlit "cur_cont")D Open ltac:(cbn;auto))as Cur.
destruct(YeE input ctxt s0 k QG.entry_call Yfs en(strlit "ev")D Open ltac:(cbn;auto))as(parent&Ev).
assert(Gap:w2n msg+176<=w2n fp)by lia;assert(Room:w2n msg+176<=dimword 64)by(pose proof(w2n_lt fp);lia).
set(len:=Yaa(memory en)msg 120);pose proof(Ybp en msg 120)as L;destruct(Yj en msg 40)as[g]eqn:G;destruct(Yj en msg 48)as[bank]eqn:Bank.
pose proof(YGi en z parent msg fp sp len _ Me Ev Msg Fp Sp Order(or_introl Gap)Room L Run)as Len.
destruct(YS1 en z parent(n2w 0)msg fp sp len g bank _ Me Ev Cur Kind Msg Fp Sp Order
(or_introl Gap)Room L Len G Bank Run)as(f&_&_&Ef&_&Field&_).
pose proof(YeE input ctxt s0 k QG.entry_call Yfs en(strlit "evm_empty")D Open ltac:(cbn;auto))as Empty.
destruct(YUN en z parent(n2w 0)msg hp fp sp ret Me Empty(conj Hp(conj Fp Sp))
(conj Lo(conj Hi(conj Floor(conj Order(conj Top(conj Ah(conj Af As_))))))) (or_introl Gap)Room Len Ev Cur Kind Msg Run)as(_&Keep&_).
unfold YF in Active;rewrite(f_equal(@globals _ _)End:globals s=globals z),Ef in Active;injection Active as<-.
exists en,msg;split;[exact Open|split;[exact Msg|]].
rewrite(f_equal(@memory _ _)End:memory s=memory z);split;[unfold Yj;now rewrite(f_equal(@memory _ _)End:memory s=memory z)|auto].
Qed.
Theorem Yd9C input ctxt s0 k s child lower:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
YD QG.entry_call start(lower+1) ->YC QG.entry_call start(lower+1) ->
reached QG.entry_call start preparation s ->lower<=clock s ->YF s child ->
exists msg,Yj s child 112=panSem.Word msg/\w2n msg+176<=scratchStart.
Proof.
intros D start U P At Time Active.
destruct(Yd9B input ctxt s0 k s child lower D U P At Time Active)as(en&msg&_&_&V&Ext&_).
exists msg;auto.
Qed.
End QPK.

Module QacJ.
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
Import QT QN QU Qk2 QqA QQ QIT QFQ Qa0 Qa1 Qmg Qp8 Qeg.
Import asm.
Import panLang.
Open Scope N_scope.

Import QLz QnN QfG Qzn QpB Qqb QtC QbK.

Import Qt3 QbW Qqt QoW QcV Qat QaE QbS QaZ Qaw Qe5 Qak QaG QaK Qa6 QjK.
Local Opaque evaluate.
Import QpO.


Import QhR.

Import QY QZ Qim Qav Qhq Qig QaP QfU.
Import alignment.
Local Opaque Yi.

Import Qap.

Import QcZ QX0 Qk4 QQ Qnu QQt QFo QbZ Qgp Qda QbF QX3 QbK Qaw QaD QaZX QaAB.
Theorem Yd9D {F} (s t:state 64 F)parent kind msg ret:
mapped s ->Y8 s ->w2n msg+176<=scratchStart ->FLOOKUP(globals s) (strlit "ev")=Some(ValWord parent) ->Yqb s ->
Ya s(strlit "kind")kind ->Ya s(strlit "msg")msg ->
evaluate(Yh guestFn_frame_open,s)=(Some(panSem.Return ret),t) ->
exists child rec,ret=ValWord child/\ FLOOKUP(globals t)(strlit "ev")=Some(ValWord child) /\
FLOOKUP(globals t)(strlit "cur_cont")=Some(ValWord rec) /\ w2n rec+104<=w2n child/\ YdS child/\Yj t child 112=panSem.Word msg/\scratchStart<=w2n rec/\(rec+n2w 16)%w<>(msg+n2w 48)%w.
Proof.
intros Map Arenas Range Ev Cont K Msg E.
destruct(YaXd s t parent kind msg ret Ev Cont K Msg E)as(active&rec&prev&Ret&Global&_).
destruct(returned_decl _ _ _ _ _ _ _ E)as(pv&last&Read&Body& ->).
change(FLOOKUP(globals s) (strlit "ev")=Some pv)in Read;rewrite Ev in Read;injection Read as<-.
destruct(Ya8 _ _ _ _ _ _ _ _ Body)as(vs&pc&ls&sh&val&u&z&Args&Lookup&New&Tail& ->).
assert(Arg:vs=[ValWord msg]).
{ cbn[extra.OPT_MMAP eval set_var set_locals locals]in Args;rewrite FLOOKUP_UPDATE in Args;cbn in Args;rewrite Msg in Args;injection Args as<-;reflexivity. }
subst vs.
assert(Fn:FLOOKUP Yi(strlit "frame_new")=Some([(strlit "msg",One)],(Yh guestFn_frame_new,One)))by(vm_compute;reflexivity).
unfold lookup_code in Lookup;cbn[set_var set_locals code]in Lookup;rewrite(proj1 Map),Fn in Lookup;destruct(_&&_)%bool in Lookup;[injection Lookup as<- <- <-|discriminate Lookup].
lazymatch type of New with evaluate(_,?st)=_=>set(entry:=st)in New end.
destruct(Yd0f entry u msg val Map eq_refl New)as(child& -> &Arena&Cells&Field).
lazymatch type of Tail with evaluate(_,?st)=_=>set(v:=st)in Tail end.
assert(Ch:Ya v(strlit "child")child)by(unfold v,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity).
pose proof(YYc _ _ checked_open_return v z child ret Ch Tail)as Result.
rewrite Result in Ret;injection Ret as<-.
assert(Cv:code v=Yi)by exact(eq_trans(evaluate_code_invariant _ _ _ _ New) (proj1 Map)).
assert(Av:Y8 v)by exact(YbQo entry u _ Map Arenas New Logic.I).
destruct(YbQp v z child parent kind msg ret Cv Av Arena(YaXb _ _ _ _(Cont:Yqb entry)New))
as(ptr&Cur&Floor);try exact Ch;try exact Tail;try solve[unfold v,Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;assumption||reflexivity].
destruct(Yd0g s _ parent kind msg ret Map Ev Cont K Msg E)as(actual&record&Eq&Act&Active&Gap&Geom&Stored).
rewrite Result in Eq;injection Eq as<-;change(FLOOKUP(globals z)(strlit "cur_cont")=Some(ValWord record))in Active;
rewrite Cur in Active;injection Active as<-.
exists child,ptr;split;[exact Result|split;[exact Act|split;[exact Cur|split;[exact Gap|split;[exact Geom|split;[exact Stored|]]]]]].
split;[exact Floor|].
intro Eq;apply(f_equal w2n)in Eq;rewrite !Yq in Eq by(unfold scratchStart in Range,Floor;pose proof(proj1 Geom);change(dimword 64)with 18446744073709551616 in*;lia);lia.
Qed.
End QacJ.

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
Import Qow QAN Qrq QtT Qaa QI3 QI9 QQj Qby QwF Qy9 QbI Qjp Qaj Qau.
Import SourceSemantics Parameters.




Import QaEu.

Import QaF Qjq QiW QaMt Qabu QT1 Qi1.


Import Qvf QBu QbU Qfa Qwr Qta Qc0 Qa6 Qba QBW QBX Qbe QFt QGd QjQ Qye QJ QiN.
Import Qa3 ProtectedGlobal Qdh QF9 QFR Qgn.
Import Qf4 Qd3 Qi8 Qjv QbY Qbn QQ QGx Qnu QbF Qt7 QqN Qaj Qam Qcy QwJ QqR QbI QcP QDY QnV QjH QbE QgN QI2 QcZ Qab QMH QhR QPY QaAA QjD Qax Qbl QaP Qbx QZ Qmp QaAB Qf8 Q0D QUx Qow QAN Qrq QtT QI3 QI9 QaEr Qt1 QJJ Qqv QCk QNs QNJ Qtm QWM QaEw QaEx QaEy QaEv QQv QaF3 Qnc QU6 QaF6 Qav QaAc Qkw Qwe QqE Qai QbH Qe3 Qa5u Qda Qdy QcD QacI QbZ QaO QyC QNE QaM Qb7 QaB Qe6 QaN QCW QSH QA4 QPK QaYS QacJ Qg7 Qch QgH Qaa.
Theorem Yd9E input ctxt s0 k lower s:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
YD QG.entry_call start(lower+1) ->YC QG.entry_call start(lower+1) ->
reached QG.entry_call start preparation s ->lower<=clock s ->
exists rec,FLOOKUP(globals s)(strlit "cur_cont")=Some(ValWord rec) /\scratchStart<=w2n rec.
Proof.
intros D start U P Site Time.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YR guestAst _ s0 D)]).
pose proof(Yae _ _ _ D)as B.
destruct(Yd9A start s(proj1 M)Site)as(op&z&msg&ret&Open&Arg&K&Msg&Run&End&Clock).
destruct(Ycwn start s lower M B U P Site Time)as(m&W&Ext);unfold Ya in W,Msg;rewrite Msg in W;injection W as<-.
pose proof(YWn op z ret Run)as Tick;pose proof(Y3l start op(lower+1)M B U P Open ltac:(lia))as Arena.
pose proof(YeE input ctxt s0 k QG.entry_call Yfs op(strlit "cur_cont")D Open ltac:(cbn;auto))as Cur.
destruct(YeE input ctxt s0 k QG.entry_call Yfs op(strlit "ev")D Open ltac:(cbn;auto))as(parent&Ev).
destruct(Yd9D op z parent(n2w 0)msg ret(path_mapped _ _ _ _ M Open)Arena Ext Ev Cur K Arg Run)as(ch&rec&_&_&R&_&_&_&Low&_).
exists rec;rewrite(f_equal(@globals _ _)End:globals s=globals z);auto.
Qed.
End QacK.

Module QacL.
Import Base.
Import panLang.
Import panSem panProps.
Import Qbl Qds QJ Qbw Qag.

Open Scope N_scope.

Theorem Yd9F {F}(root:prog 64)(start:state 64 F)
(P:state 64 F->Prop)g b:
(forall s t,Yy t=Yy s ->P s ->P t) ->
ordinary_with_bytes b=true ->YdW root start P b ->
forall s q t,reached root start(While g b)s ->P s ->reached(While g b)s q t ->
exists head,reached root start(While g b)head/\P head/\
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
{ match goal with Run:evaluate(b,dec_clock s)=(?result,u),
Next:?result=None \/?result=Some Continue|-_=>
pose proof(YfQ b Ordinary _ _ _ Run)as Outcome;
destruct Next as[-> | ->];[exact Run|contradiction]
end. }
assert(Decrease:clock u<clock s).
{ pose proof(evaluate_clock _ _ _ _ Iteration)as Le;change(clock u<=clock s-1)in Le;lia. }
exact(IH(clock u)Decrease u eq_refl q t(reached_child _ _ _ _ _ _ Head Edge)
(Body _ _ _ StepBody Initial Iteration Logic.I)Within).
Qed.
End QacL.

Module QacM.
Import Base Classical.
Import words.
Import string.
Import finite_map.
Import mlstring.
Import panLang.
Import panSem.
Import Ast.
Import QN QJ Qaf QaP Qax Qbl Qbx Qds Qbw QacL QdP Qag Qao Qa7.
Section Prefix.
Variables(mark:prog 64->bool)(allow:funname->bool)(leaf:prog 64->bool)(callee:funname->bool).
Fixpoint reached_prefix_check(p:prog 64):bool:=
if excludes_site mark allow p then true else match p with
|Dec _ _ _ b=>reached_prefix_check b
|Seq a b=>reached_prefix_check a&&reached_prefix_check b&&(excludes_site mark allow b||YeR leaf callee a)
|If _ a b=>reached_prefix_check a&&reached_prefix_check b
|While _ b=>reached_prefix_check b&&ordinary_with_bytes b&&YeR leaf callee b
|DecCall _ _ f _ b=>allow f&&(excludes_site mark allow b||callee f) &&reached_prefix_check b
|Call(Some(_,None))f _=>allow f
|_=>false end.
Context {F:Type}(root:prog 64)(start:state 64 F)(P:state 64 F->Prop).
Hypothesis same:forall s t,Yy t=Yy s ->P s ->P t.
Hypothesis leaves:forall p,leaf p=true ->YdW root start P p.
Hypothesis calls:forall p f args,callee f=true ->YN p f args ->YcE root start P p f args.
Hypothesis closed:forallb(YaG mark allow)(functions guestAst)=true.
Theorem reached_prefix_sound p:reached_prefix_check p=true ->forall s q t,code s=Yi ->
reached root start p s ->P s ->reached p s q t ->mark q=true ->P t.
Proof.
induction p;intros Check st site fin C Root Init At Mark;cbn[reached_prefix_check]in Check;
match type of Check with context[if ?test then _ else _]=>destruct test eqn:Safe end;
try solve[pose proof(YaT mark allow closed _ _ _ _ C Safe At);congruence];try discriminate Check;
destruct(Ya2 _ _ _ _ At)as[(_& ->)|(x&u&Edge&Tail)];try exact Init;
pose proof(Yfb _ _ _ _ C Edge)as Cu;pose proof(reached_child _ _ _ _ _ _ Root Edge)as Next;
repeat rewrite andb_true_iff in Check.
- inversion Edge;subst;eapply IHp;[exact Check|exact Cu|exact Next|exact(same st(set_var m val st)eq_refl Init)|exact Tail|exact Mark].
- destruct Check as((L&R) &Prefix);inversion Edge;subst.
+eapply IHp1;eassumption.
+eapply IHp2;[exact R|exact Cu|exact Next| |exact Tail|exact Mark].
apply orb_true_iff in Prefix as[Bad|Good];[pose proof(YaT mark allow closed _ _ _ _ Cu Bad Tail);congruence|].
eapply(Yyl root start P same leaf callee leaves calls _ Good);[eapply reached_child;[exact Root|apply seq_left_run]|exact Init|eassumption|exact Logic.I].
- destruct Check as(L&R);inversion Edge;subst;match type of Tail with reached(if ?g then _ else _)_ _ _=>destruct g end;[eapply IHp1|eapply IHp2];eassumption.
- destruct Check as((Prefix&Ordinary) &Body).
destruct(Yd9F root start P e p same Ordinary
(Yyl root start P same leaf callee leaves calls _ Body)st site fin Root Init At)
as(head&AtHead&Live& [(_& ->)|(BodyAt&BodyLive&InBody)]).
+exact Live.
+assert(StartCode:code start=Yi)by(rewrite<-(Yll _ _ _ _ Root);exact C).
exact(IHp Prefix _ _ _(YP _ _ StartCode _ _ BodyAt)BodyAt BodyLive InBody Mark).
- destruct o as[[dst[handler|]]|];try discriminate Check;inversion Edge;subst.
match goal with E:QJ.entry_call _ _ _ _ _ _|- _=>pose proof(Yeq mark allow closed _ _ _ _ _ _ C E Check)as Off end.
pose proof(YaT mark allow closed _ _ _ _ Cu Off Tail);congruence.
- destruct Check as((Allowed&Effect) &Rest);inversion Edge;subst.
+match goal with E:QJ.entry_call _ _ _ _ _ _|- _=>pose proof(Yeq mark allow closed _ _ _ _ _ _ C E Allowed)as Off end.
pose proof(YaT mark allow closed _ _ _ _ Cu Off Tail);congruence.
+apply orb_true_iff in Effect as[Excluded|Paid].
{ pose proof(YaT mark allow closed _ _ _ _ Cu Excluded Tail);congruence. }
eapply IHp;[exact Rest|exact Cu|exact Next| |exact Tail|exact Mark].
lazymatch goal with E:QJ.entry_call _ _ _ _ _ _,B:evaluate(_,_)=(Some(panSem.Return _),?z) |- _=>
lazymatch goal with|-P ?endp=>apply(same z endp eq_refl)end;eapply(calls(DecCall m(shape_of val)m0 l x)m0 l Paid(conj eq_refl eq_refl));[exact Root|exact Init|exact E|exact B|exact Logic.I]end.
Qed.
End Prefix.
End QacM.

Module QacN.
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
Import Qow QAN Qrq QtT Qaa QI3 QI9 QQj Qby QwF Qy9 QbI Qjp Qaj Qau.
Import SourceSemantics Parameters.
Import QaEr Qt1 QJJ Qqv QCk QNs QNJ Qtm QQv QaEu QaO QaEv QacM QaEw Qbv Qae Qad.




Definition Yd9G:=List.map strlit["get_pre_state_account";"is_account_alive";"ext_code_of"].
End QacN.

Module QacO.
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
Import Qow QAN Qrq QtT Qaa QI3 QI9 QQj Qby QwF Qy9 QbI Qjp Qaj Qau.
Import SourceSemantics Parameters.




Import QaEu.

Import QaF Qjq QiW QaMt Qabu QT1.


Import Qvf QBu QbU Qfa Qwr Qta Qc0 Qa6 Qba QBW QBX Qbe QFt QGd QjQ Qye QJ QiN.
Import Qa3 ProtectedGlobal Qdh QF9 QFR Qgn.
Import Qf4 Qd3 Qi8 Qjv QbY Qbn QQ QGx Qnu QbF Qt7 QqN Qaj Qam Qcy QwJ QqR QbI QcP QDY QnV QjH QbE QgN QI2 QcZ Qab QMH QhR QPY QaAA Qax Qbl QaP Qbx QZ Qmp QaAB Qf8 Q0D QUx Qow QAN Qrq QtT QI3 QI9 QaEr Qt1 QJJ Qqv QCk QNs Qtm QWM QaEw QaEx QaEy QaEv QQv QaF3 Qnc QU6 QaF6 Qav QaAc Qkw Qwe QqE Qai QbH Qe3 Qa5u Qda Qdy QcD QacI QbZ QaO QyC QNE QaM Qb7 QaB Qe6 QaN QCW QSH QA4 QPK QaYS QacJ Qg7 Qch QgH Qaa QacK QaYP Qc6 Qgj Qve Qdn Qi1 Qan Qbv Qae Qad QwF QNJ QcB Qq2 QacN QjD.
Definition Yd9H(p:prog 64):=match p with
|Call _ f xs|DecCall _ _ f xs _=>bool_decide(f=strlit "htab_set")&&Y9P warm_addresses xs
|_=>false end.
Definition Yd9I:=Eval vm_compute in grow_preparation 16 Yd9G.
Definition Yd9J(f:funname):=existsb(fun g=>bool_decide(f=g))Yd9I.
Definition Yd9K f:=Yd9J f&&match FLOOKUP Yi f with
|Some(_,(p,_))=>YeR Ylh(call_frame_check YcwS YcwR 16 15)p
|None=>false end.
Example prior_query_writers:forallb Yd9K Yd9G=true/\
forallb(YaG Yd9H Yd9J)(functions guestAst)=true.
Proof. vm_compute;split;reflexivity. Qed.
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
Import Qow QAN Qrq QtT Qaa QI3 QI9 QQj Qby QwF Qy9 QbI Qjp Qaj Qau.
Import SourceSemantics Parameters.




Import QaEu.

Import QaF Qjq QiW QaMt Qabu QT1.


Import Qvf QBu QbU Qfa Qwr Qta Qc0 Qa6 Qba QBW QBX Qbe QFt QGd QjQ Qye QJ QiN.
Import Qa3 ProtectedGlobal Qdh QF9 QFR Qgn.
Import Qf4 Qd3 Qi8 Qjv QbY Qbn QQ QGx Qnu QbF Qt7 QqN Qaj Qam Qcy QwJ QqR QbI QcP QDY QnV QjH QbE QgN QI2 QcZ Qab QMH QhR QPY QaAA Qax Qbl QaP Qbx QZ Qmp QaAB Qf8 Q0D QUx Qow QAN Qrq QtT QI3 QI9 QaEr Qt1 QJJ Qqv QCk QNs Qtm QWM QaEw QaEx QaEy QaEv QQv QaF3 Qnc QU6 QaF6 Qav QaAc Qkw Qwe QqE Qai QbH Qe3 Qa5u Qda Qdy QcD QacI QbZ QaO QyC QNE QaM Qb7 QaB Qe6 QaN QCW QSH QA4 QPK QaYS QacJ Qg7 Qch QgH Qaa QacK QaYP Qc6 Qgj Qve Qdn Qi1 Qan Qbv Qae Qad QwF QNJ QcB Qq2 QacN QjD QacO.
Section Prewarm.
Context {F:Type}(en:state 64 F)(a:word 64)(initial:word_lab 64).
Hypothesis C:code en=Yi.
Hypothesis Spatial:forall site st leaf ys b l sh,reached YaI en site st ->
YN site leaf ys ->YcwR leaf=true ->QJ.entry_call st leaf ys b l sh ->
YeW b(set_locals l(dec_clock st))a.
Hypothesis Semantic:forall site name ys,YcwS name=true ->YN site name ys ->Yd9H site=false ->
YcE YaI en(Ymt a initial)site name ys.


End Prewarm.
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
Import Qow QAN Qrq QtT Qaa QI3 QI9 QQj Qby QwF Qy9 QbI Qjp Qaj Qau.
Import SourceSemantics Parameters.
Import QaEr Qt1 QJJ Qqv QCk QNs QNJ Qtm QQv QaEu QaO QaEv QacM QaEw Qbv Qae Qad QacN QZ.
Lemma Yd9L {F}(s:state 64 F)f args b ls rt ev addr:
code s=Yi ->FLOOKUP(globals s)(strlit "ev")=Some(ValWord ev) ->
YdS ev ->(forall i,List.In i[64;72;184;192] ->addr<>(ev+n2w i)%w) ->YoY f=true ->
QJ.entry_call s f args b ls rt ->YeW b(set_locals ls(dec_clock s))addr.
Proof.
intros C Ev Cells Below Fee Enter;assert(Member:fee_member f=true)by(unfold fee_member;rewrite Fee;reflexivity).
pose proof(Yeq YbRM fee_member fee_store_table s f args b ls rt C Enter Member)as Region.
assert(NoChange:keeps_key(strlit "ev")YmA b=true).
{ apply(Yz8 _ _(proj1 active_writer_table)_ _ _ _ _ _ C Enter).
unfold YoY in Fee;apply Bool.orb_true_iff in Fee as[F1|F2];[apply bool_decide_spec in F1;subst f|apply bool_decide_spec in F2;subst f];vm_compute;reflexivity. }
set(en:=set_locals ls(dec_clock s))in*;split.
- intros a e q dst v At D V;pose proof(YaT _ _ fee_store_table _ en _ q C Region At)as Check.
change(negb(YbRL a e)=false)in Check;apply Bool.negb_false_iff in Check.
destruct(YbRN a e Check)as(i&I& -> &Sc);destruct(Yae7 _ _ _ Sc V)as(w& ->).
pose proof(proj2(Yak _ _(proj1 active_writer_table)_ en _ _ C NoChange At))as G.
rewrite(Ydx q _ ev i(eq_trans G Ev))in D;injection D as<-;split;[|exact Logic.I].
exact(Below i I).
- intros a e q dst At;pose proof(YaT _ _ fee_store_table _ en _ q C Region At)as Bad;discriminate Bad.
Qed.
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
Import Qow QAN Qrq QtT Qaa QI3 QI9 QQj Qby QwF Qy9 QbI Qjp Qaj Qau.
Import SourceSemantics Parameters.
Import QaEr Qt1 QJJ Qqv QCk QNs QNJ Qtm QQv QaEu QaO QaEv Qc6 Qgj Qve QaMo Qa7 Qbi QaMl Qva QaMs QiW QaMm QaYP QacP QacO QacN QacQ QeJ Qqd Qbo QgB QaZ.
Theorem Yd9M input ctxt s0 k s t addr:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start Ygf s ->scratchStart<=w2n addr ->evaluate(Ygf,s)=(None,t) ->memory t addr=memory s addr.
Proof.
intros D start Root Floor Run.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YR guestAst _ s0 D)]).
pose proof(YP _ _(proj1 M)_ _ Root)as C.
destruct(Yc1 s t(Some(strlit "a"))_ _ Run)as(p&l&sh&v&z&Enter&Body&Exit&_).
pose proof Enter as(args&Args&Look&Tick).
assert(Fn:FLOOKUP Yi(strlit "acct_empty")=Some([],(Yh guestFn_acct_empty,One)))by(vm_compute;reflexivity).
pose proof(Yai _ _ _ _ _ _ _ _ _ C Fn Look)as ->.
set(en:=set_locals l(dec_clock s))in*.
assert(At:reached QG.entry_call start(Yh guestFn_acct_empty)en)by(eapply reached_child;[exact Root|eapply called_run;exact Enter]).
destruct(YJS _ _ _ _ _ _ _ _ _ _ At Body)as(vs&b&ls&rt&val&mid&last&A&L&Re&Make&_&Tail&Close).
lazymatch type of A with extra.OPT_MMAP _ ?xs=_=>assert(Site:YN(Yh guestFn_acct_empty)(strlit "acct_new")xs)by(split;reflexivity)end.
lazymatch type of Site with YN _ _ ?xs=>assert(Entry:QJ.entry_call en(strlit "acct_new")xs b ls rt)end.
{ exists vs;split;[exact A|split;[exact L|eapply Yao4;exact Body]]. }
assert(G:YhL start(strlit "empty_trie_root"))by(change(YhL s0(strlit "empty_trie_root"));eapply(Y08 _ guestAst _ s0 false);[discriminate|exact D|vm_compute;reflexivity]).
pose proof(Ybo7 start en _ _ b ls rt addr M(Yae _ _ _ D)G At Site Entry Floor)as Foot.
assert(Ce:code en=Yi)by exact C.
pose proof(YgR _(set_locals ls(dec_clock en))addr Ce Foot(_,_) (reached_root _ _) (Qbu.checked_callee _ _ _ _ _ _ Ce Entry)_ _ Make)as Keep.
change(memory(Yl t)addr=memory s addr);rewrite Exit,Close,(YjD _ _ _ _ Tail);exact Keep.
Qed.
End QacR.

Module QOh.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT Qaw Qae Qad QQ QU Qbf QBb QsS Qfo Qam.
Open Scope N_scope.
Local Opaque Yi guestAst evaluate.

Import Qxo QzF Qc5 QbL QaB QaS Qah Qqd QHj Q2Q Q1w Qfg Qdo Qvp.
Import SourceSemantics Parameters.
Import Qaf QG Qau QJ QQ Qac QacR QgB Qbw.
Theorem Yd9N input ctxt s0 k s t ret:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start(Yh guestFn_get_account)s ->evaluate(Yh guestFn_get_account,s)=(Some(panSem.Return ret),t) ->
exists args ls result z,extra.OPT_MMAP(eval s)[loc "addr"]=Some args/\lookup_code Yi(strlit "get_account_optional")args=Some(Yh guestFn_get_account_optional,(ls,One)) /\
evaluate(Yh guestFn_get_account_optional,set_locals ls(dec_clock s))=(Some(panSem.Return result),z) /\
forall a,scratchStart<=w2n a ->memory t a=memory z a.
Proof.
intros D start Site Run.
assert(C:code start=Yi)by exact(evaluate_decls_functions _ guestAst s0 D).
pose proof(YP _ _ C _ _ Site)as Cs;rewrite YvS in Site,Run.
destruct(YJS _ _ _ _ _ _ _ _ _ _ Site Run)as(args&pc&ls&rt&val&z&last&A&L&_&Get&Post&Tail&Final).
assert(Fn:FLOOKUP Yi(strlit "get_account_optional")=Some([(strlit "addr",One)],(Yh guestFn_get_account_optional,One)))by(vm_compute;reflexivity).
rewrite Cs in L;pose proof L as LL;unfold lookup_code in LL;rewrite Fn in LL;destruct(_&&_)%bool in LL;[injection LL as<- _<-|discriminate LL].
exists args,ls,val,z;split;[exact A|split;[exact L|split;[exact Get|]]];intros a High.
lazymatch type of Tail with evaluate(_,?st)=_=>set(b:=st)in*end.
destruct(YaD(If Yqn Ygf panLang.Skip)_ _ _ _ eq_refl Tail)as(u&Test&End).
change(memory(Yl t)a=memory z a);rewrite Final,(YjD _ _ _ _ End).
destruct(Yqd _ _ _ _ Test)as[(flag&V&Nonzero&Call)| ->];[|reflexivity].
assert(Guard:reached QG.entry_call start(If Yqn Ygf panLang.Skip)b)by(eapply reached_child;[exact Post|apply seq_left_run]).
assert(Active:reached QG.entry_call start Ygf b).
{ eapply reached_child;[exact Guard|];pose proof(branch_run Yqn Ygf panLang.Skip b flag V)as Choice.
destruct(bool_decide(flag=n2w 0))eqn:Z;[apply bool_decide_spec in Z;contradiction|exact Choice]. }
exact(Yd9M input ctxt s0 k b u a D Active High Call).
Qed.
End QOh.

Module Q5P.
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
Import Qjp QaCw QrR Qbd QgN QbD QaEp QaEt QAN.
Import SourceSemantics.
Import Qam QY QcG Qby QaL QaYP QT1 QeL Qa9 QcB Qh8 Qt1 Qab QQj QwF Qdn Qai.

Import Qcw Qf7 QeK QaYU QaYV QaYT QzI Qah.

Local Opaque guestAst Yi.
Import Qj0 QHj Q2Q Q1w Qgg Qcq Qa9 Qc8 Qvp QaZD QP4 Qgb Q8C QLu QDZ Qac QaV Q7m QOh QiW.
Lemma Yd9O input ctxt s0 k root rootst result lookup addr:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start root rootst ->Yd95 root rootst result lookup ->scratchStart<=w2n addr ->memory lookup addr=memory result addr.
Proof.
intros D start Root(get&final&acc&args&ls&value&Visit&Get&Args&Lookup&Body&Frame)Floor.
destruct(Yd9N input ctxt s0 k get final acc D(Yn _ _ _ _ _ _ Root Visit)Get)as(ys&ls' &v&z&A&L&E&High).
change(extra.OPT_MMAP(eval get)[Var Local(strlit "addr")]=Some ys)in A;rewrite Args in A;injection A as<-.
rewrite Lookup in L;injection L as<-;rewrite Body in E;injection E as<- <-.
change(memory(Yl lookup)addr=memory result addr);rewrite Frame;exact(High addr Floor).
Qed.
End Q5P.

Module QacS.
Import Qar QcF Qbd.
Import alignment.
Import QbQ Qaz Qbs QaV Qgo Qai QfD QZ Qg5 QgX.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ Qaf QaN Qeq Qah QcG Qe0 Qfh QcU Qdu QbO Qbv QdN QU QaS Qdx QcY ProtectedGlobal Qby Qco Qax.
Open Scope N_scope.

Import Parameters.
Import Qa9 Qbk Qf2 QbE QbH QfC Qay Qam Qa1 Qag Qak QQ Qaa QbC QaT Qdb Qfs Qf1 Qdi QeB Qbx QaY QG Qa7 Qad Qae Qao QbN.
Import SourceSemantics.
Import Qab Qaj QcT Qey Qbd QbQ Qd2 QaQ QaH Qdp QZ Qbl QG Qc6 QdS QeK QcC.
Local Opaque guestAst Yi.
Import Qek.
Import lemmas.
Import Qau QY QU Qaw Qak QZ Qdm Qc8 QcE Qfz QaT Qbk QeL QbE Qfq Qf6 QdR Qf9 Qbl Qab Qam QcS Qag Qg8 Qgi Qg2 Qgc Qhe QfX Qhg QgW Qhi Qhb QgY Qhj Qha Qgz QgJ QeU QfS QgQ Qan Qhp Qhr QaM Qhf Qhn Qcq QhC Qhx Qhy Qge QaB QhD Qht QcQ Qg4 QdJ Qay QhG Qho Qg3 QgR QgU Qbr Qch Qea QbC Qfg Qav Qah QhJ Qb0 QeD Qhk Qgt QbV QhW Qb5 QhO Qd6 Qhc QhS Qg9 QhU QhX QhM QeQ Qfr Qcr QhK Qdw Qdq Qev Qac Qaz Qfx Qfe Qbb Qas Qca QeR Qes Qf3 QaC QbA QaW Qdc Qdz Qa5.
Lemma tx_row_compatible r:List.In r tx_rows ->YNT r.
Proof. cbn[tx_rows List.In];intros H;repeat destruct H as[<-|H];try contradiction;unfold YNT,Yky;cbn[record_key_size record_stride];intuition(vm_compute;congruence). Qed.
Import QFL Qcl Qbt QCb QbG Qbb Qb1.
Definition message_access_rows:=[Build_record_table 152 20 24 4;Build_record_table 160 52 56 4].
Import QaA QcW.
Lemma Yn8 {F}(s:state 64 F)bs pl rows n bo arr tx log builder msg fence first owns:
(forall b len,YS bs pl rows n bo arr tx log builder fence first b len ->owns b len) ->
YaU s bs tx msg fence first owns ->YaZ s bs pl rows n bo arr tx log builder.
Proof.
intros Cover(hp&old&fresh&warm&Hp&Al&Hi&BG&TG&MG&Top&End&Bs&Ts&Block&Tx&Warm&Group&Names&Bounds).
exists hp,old,fresh;split;[exact Hp|split;[exact Al|split;[exact Hi|split;[exact BG|split;[lia|split;[exact Bs|split;[exact Ts|split;[exact Block|split;[exact Tx|]]]]]]]]].
assert(RowIncluded:forall b len,Ydi(Ybq bs pl rows n log bo arr builder tx)tx b len ->owns b len)by(intros b l O;apply Cover;now left).
split.
- rewrite map_app in Names;revert Names;generalize(map Yx warm);generalize(map Yx(old++fresh));intros xs ys;induction xs as[|a xs IH];intros Clean;[constructor|inversion Clean as[|? ? No Tail];subst;constructor;[intro I;apply No;apply in_or_app;now left|exact(IH Tail)]].
- split;[|intros b len O;exact(Bounds _ _(RowIncluded _ _ O))].
destruct(YczD s hp owns((old++fresh)++warm) (old++fresh)ltac:(intros;apply in_or_app;now left)Group)as(Has&Separated).
split;[|exact Separated];intros r R;destruct(Has r R)as(Ready&Apart);split;[exact Ready|];intros b len c k O Seg;exact(Apart _ _ _ _(RowIncluded _ _ O)Seg).
Qed.
End QacS.

Module QYN.
Import Qar QIl QPZ QaA QaV Qgo Qai QfD QZ Qg5 QgX.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ Qaf QaN Qeq Qah QcG Qe0 Qfh QcU Qdu QbO Qbv QdN QU QaS Qdx QcY ProtectedGlobal Qby Qco Qax.
Open Scope N_scope.

Import Parameters.
Import Qa9 Qbk Qf2 QbE QbH QfC Qay Qam Qa1 Qag Qak QQ Qaa QbC QaT Qdb Qfs Qf1 Qdi QeB Qbx QaY QG Qa7 Qad Qae Qao QbN.
Import SourceSemantics.
Import Qab Qaj QcT Qey Qbd QbQ Qd2 QaQ QaH Qdp QZ Qbl QG Qc6 QdS QeK QcC.
Local Opaque guestAst Yi.
Import Qek.
Import lemmas.
Import Qau QY QU Qaw Qak QZ Qdm Qc8 QcE Qfz QaT Qbk QeL QbE Qfq Qf6 QdR Qf9 Qbl Qab Qam QcS Qag Qg8 Qgi Qg2 Qgc Qhe QfX Qhg QgW Qhi Qhb QgY Qhj Qha Qgz QgJ QeU QfS QgQ Qan Qhp Qhr QaM Qhf Qhn Qcq QhC Qhx Qhy Qge QaB QhD Qht QcQ Qg4 QdJ Qay QhG Qho Qg3 QgR QgU Qbr Qch Qea QbC Qfg Qav Qah QhJ Qb0 QeD Qhk Qgt QbV QhW Qb5 QhO Qd6 Qhc QhS Qg9 QhU QhX QhM QeQ Qfr Qcr QhK Qdw Qdq Qev Qac Qaz Qfx Qfe Qbb Qas Qca QeR Qes Qf3 QaC QbA QaW Qdc Qdz Qa5 QfL QhZ Qb2 Qaq.
Import alignment.
Import Qcl Qbs QfZ Qeb Qbt Qb1 Qgm QcF QiM Qkc QfQ Qao Qcs Qcv Qdy Qcq Qf7 Qgg QcB Qcw Qj0.
Import alignment.
Import QgK QFb Qsm QiL QYc QOg QAn Qa8 QMe Qxj QBs Qca Qx1 QgG Qbo QcW QSJ QIl Q7m Q5P Qf8 QCr Qbs QAI QacS.
Theorem Yd9P input ctxt s0 k sys dispatch ex ef target value lower bs pl rows n bo arr tx log builder msg fence first(owns:word 64->N->Prop)(Cover:forall b l,YS bs pl rows n bo arr tx log builder fence first b l ->owns b l):
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start(Yh guestFn_process_unchecked_system_transaction)sys ->
reached(Yh guestFn_process_unchecked_system_transaction)sys YaI dispatch ->reached YaI dispatch(Yh guestFn_ext_code_of)ex ->
YD QG.entry_call start lower ->YC QG.entry_call start lower ->
lower<=clock(snd(evaluate(Yh guestFn_process_unchecked_system_transaction,sys))) ->
YaU ex bs tx msg fence first owns ->Yaj bs tx ->w2n YG<=w2n bs ->
Ya ex(strlit "addr")target ->w2n target+20<=dimword 64 ->
(forall a,Ycy target 20 a ->exists b len,owns b len/\YB b len a) ->
evaluate(Yh guestFn_ext_code_of,ex)=(Some(panSem.Return value),ef) ->
YaU ef bs tx msg fence first owns/\
(forall a,Ykt dispatch msg a ->memory ef a=memory ex a) /\
(forall a,YNC start bs a ->memory ef a=memory ex a).
Proof.
intros D start Sys Active LocalSite U P Time G Order Floor Key Fit Query Run.
pose proof(Yn _ _ _ _ _ _ Active LocalSite)as Site.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YR guestAst _ s0 D)]).
pose proof(path_mapped _ _ _ _ M(Yn _ _ _ _ _ _ Sys Site))as Me.
destruct(Yd96 _ _ ex ef target value(reached_root _ _) (proj1 Me)Key Run)
as(mark&after&result&rv&lookup&codefin&cv&Addr&Entry&Mark&After&Tail&Visit&Code&CodeAddr&Exit&Matched&_&_&Memory&_).
assert(Gm:YaU mark bs tx msg fence first owns)by(change(YaU(Yl mark)bs tx msg fence first owns);rewrite Entry;exact G).
assert(Mm:mapped mark)by(change(mapped(Yl mark));rewrite Entry;exact Me).
set(row:=Build_record_table 8 20 24 32).
destruct(Y96 mark after bs pl rows n bo arr tx log builder msg fence first owns Cover row target "addr" Mm Gm(or_introl eq_refl)Addr Fit Query Mark)as(Ga&Wa).
assert(Ka:Ya after(strlit "addr")target)by(destruct(Yc1 mark after None _ _ Mark)as(pc&l&sh&v&fin&En&Ev&Eq&Names);unfold Ya;rewrite Names;exact Addr).
pose proof(path_mapped _ _ _ _ Me After)as Ma.
set(protected:=fun a=>Ykt dispatch msg a \/YNC start bs a).
assert(Obs:forall a,protected a ->YHb owns a).
{ intros a[Dispatch|Older].
- exact(proj1(message_external_region ex bs tx msg fence first owns a G
(Cover _ _(or_intror(conj eq_refl eq_refl))) (YRJ _ _ _ Dispatch))).
- left;exists(n2w 88),(w2n bs+80-88);split.
+apply Cover;left;left;unfold Ybq;right;right;right;right;right;auto.
+unfold YB;change(w2n(n2w 88:word 64))with 88.
pose proof(Yd8w _ _ _ Older);pose proof(proj1(proj2 Older));lia. }
assert(Rpair:YaU result bs tx msg fence first owns/\forall a,protected a ->memory result a=memory after a).
{ destruct(Yx3 _ _ after result target rv After(proj1 Ma)Ka Tail)as[Hit|(m&z&last&v&A&Fm&W&Where&Read&Final)].
- split;[|intros a _;change(memory(Yl result)a=memory after a);now rewrite Hit].
change(YaU(Yl result)bs tx msg fence first owns);rewrite Hit;exact Ga.
- assert(G2:YaU m bs tx msg fence first owns)by(change(YaU(Yl m)bs tx msg fence first owns);rewrite Fm;exact Ga).
assert(M2:mapped m)by(change(mapped(Yl m));rewrite Fm;exact Ma).
destruct(Y96 m z bs pl rows n bo arr tx log builder msg fence first owns Cover row target "addr" M2 G2(or_introl eq_refl)A Fit Query W)as(G3&Wz).
assert(K3:Ya z(strlit "addr")target)by(destruct(Yc1 m z None _ _ W)as(pc&l&sh&w&fin&En&Ev&Eq&Names);unfold Ya;rewrite Names;exact A).
destruct(Yd93 input ctxt s0 k sys dispatch z last lower bs pl rows n bo arr tx log builder msg fence first owns Cover target v D Sys Active(Yn _ _ _ _ _ _ LocalSite Where)U P G3 Floor K3 Fit Query Read Time)as(End&Wb&Earlier).
split;[change(YaU(Yl result)bs tx msg fence first owns);rewrite Final;exact End|].
intros a O;change(memory(Yl result)a=memory after a);rewrite Final;change(memory last a=memory after a).
assert(Preserved:memory last a=memory z a)by(destruct O as[Legacy|Old];[exact(Wb a Legacy)|exact(Earlier a Old)]).
rewrite Preserved,(Wz a(Obs a O)).
change(memory(Yl m)a=memory after a);now rewrite Fm. }
destruct Rpair as(Gr&Wr).
pose proof Gr as(hp&old&fresh&warm&H&Al&Hi&BsFit&TxFit&MsgBase&MsgTop&FirstBound&BG&_).
destruct(Memory hp Me H Hi)as(next&Hn&Span&Ts&Dom&Byte&Old).
pose proof(Yn _ _ _ _ _ _ Site Visit)as Lookup;pose proof(Yn _ _ _ _ _ _ Sys Lookup)as Root.
pose proof(YXY start lookup next M(Yae _ _ _ D)Root Hn)as An.
destruct(Ymz input ctxt s0 k sys _ lookup D Sys Lookup)as(owner&BsL&Buf).
pose proof G as(h&o&f&warm0&_&_&_&_&_&_&_&_&B0&_).
assert(B:FLOOKUP(globals lookup)(strlit "bs")=FLOOKUP(globals ex)(strlit "bs"))by(exact(proj2(Yak _ _(proj1 Qc8.block_pointer_after_init) (Yh guestFn_ext_code_of)ex _ lookup(proj1 Me)eq_refl Visit))).
rewrite B,B0 in BsL;injection BsL as<-.
assert(Gl:YaU lookup bs tx msg fence first owns).
{ apply(YHg result lookup bs tx msg fence first owns hp next);try assumption;now rewrite B,B0,BG. }
destruct(Yd8V lookup codefin bs pl rows n bo arr tx log builder msg fence first owns Cover cv(path_mapped _ _ _ _ M Root)Gl Buf(proj1 Order)(proj2 Order)Code)as(End&Wc).
pose proof(proj2(Yd7m lookup codefin bs pl rows n bo arr tx log builder cv
(path_mapped _ _ _ _ M Root) (Yn8 lookup bs pl rows n bo arr tx log builder msg fence first owns Cover Gl)
Buf(proj1 Order)(proj2 Order)Code))as CodeOlder.
split;[change(YaU(Yl ef)bs tx msg fence first owns);rewrite Exit;exact End|].
assert(Chain:forall a,protected a ->memory codefin a=memory lookup a ->
memory lookup a=memory result a ->memory ef a=memory ex a).
{ intros a KeptWord CodeKeep Keep;change(memory(Yl ef)a=memory ex a);rewrite Exit;change(memory codefin a=memory ex a).
rewrite CodeKeep,Keep,(Wr a KeptWord),(Wa a(Obs a KeptWord));change(memory(Yl mark)a=memory ex a);now rewrite Entry. }
split.
- intros a O;apply Chain;[now left|exact(Wc a(YRJ _ _ _ O))|].
destruct O as[(_&Limit)|(High&_)];[apply Old;lia|].
exact(Yd9O input ctxt s0 k(Yh guestFn_ext_code_of)ex result lookup a
D(Yn _ _ _ _ _ _ Sys Site)Matched High).
- intros a Earlier;apply Chain;[now right| |].
+exact(CodeOlder a(Yd8w _ _ _ Earlier) (proj1(proj2 Earlier))).
+apply Old;pose proof(proj1(proj2 Earlier));lia.
Qed.
Theorem Yd9Q input ctxt s0 k sys dispatch ex ef target value lower bs pl rows n bo arr tx log builder msg fence first(owns:word 64->N->Prop)(Cover:forall b l,YS bs pl rows n bo arr tx log builder fence first b l ->owns b l):
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start(Yh guestFn_process_unchecked_system_transaction)sys ->
reached(Yh guestFn_process_unchecked_system_transaction)sys YaI dispatch ->reached YaI dispatch(Yh guestFn_ext_code_of)ex ->
YD QG.entry_call start lower ->YC QG.entry_call start lower ->
lower<=clock(snd(evaluate(Yh guestFn_process_unchecked_system_transaction,sys))) ->
YaU ex bs tx msg fence first owns ->Yaj bs tx ->w2n YG<=w2n bs ->
Ya ex(strlit "addr")target ->w2n target+20<=dimword 64 ->
(forall a,Ycy target 20 a ->exists b len,owns b len/\YB b len a) ->
evaluate(Yh guestFn_ext_code_of,ex)=(Some(panSem.Return value),ef) ->
YaU ef bs tx msg fence first owns/\forall a,Ykt dispatch msg a ->memory ef a=memory ex a.
Proof.
intros D start Sys At Site U P Time Group Order Floor Key Fit Query Run.
destruct(Yd9P input ctxt s0 k sys dispatch ex ef target value lower bs pl rows n bo arr tx log builder msg fence first owns Cover
D Sys At Site U P Time Group Order Floor Key Fit Query Run)as(Final&Keep&_).
exact(conj Final Keep).
Qed.
End QYN.

Module QacT.
Import QIl QPZ QaA QaV Qgo Qai QfD QZ Qg5 QgX.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ Qaf QaN Qeq Qah QcG Qe0 Qfh QcU Qdu QbO Qbv QdN QU QaS Qdx QcY ProtectedGlobal Qby Qco Qax.
Open Scope N_scope.

Import Parameters.
Import Qa9 Qbk Qf2 QbE QbH QfC Qay Qam Qa1 Qag Qak QQ Qaa QbC QaT Qdb Qfs Qf1 Qdi QeB Qbx QaY QG Qa7 Qad Qae Qao QbN.
Import SourceSemantics.
Import Qab Qaj QcT Qey Qbd QbQ Qd2 QaQ QaH Qdp QZ Qbl QG Qc6 QdS QeK QcC.
Local Opaque guestAst Yi.
Import Qek.
Import lemmas.
Import Qau QY QU Qaw Qak QZ Qdm Qc8 QcE Qfz QaT Qbk QeL QbE Qfq Qf6 QdR Qf9 Qbl Qab Qam QcS Qag Qg8 Qgi Qg2 Qgc Qhe QfX Qhg QgW Qhi Qhb QgY Qhj Qha Qgz QgJ QeU QfS QgQ Qan Qhp Qhr QaM Qhf Qhn Qcq QhC Qhx Qhy Qge QaB QhD Qht QcQ Qg4 QdJ Qay QhG Qho Qg3 QgR QgU Qbr Qch Qea QbC Qfg Qav Qah QhJ Qb0 QeD Qhk Qgt QbV QhW Qb5 QhO Qd6 Qhc QhS Qg9 QhU QhX QhM QeQ Qfr Qcr QhK Qdw Qdq Qev Qac Qaz Qfx Qfe Qbb Qas Qca QeR Qes Qf3 QaC QbA QaW Qdc Qdz Qa5 QfL QhZ Qb2 Qaq.
Import alignment.
Import Qcl Qbs QfZ Qeb Qbt Qb1 Qgm QcF QiM Qkc QfQ Qao Qcs Qcv Qdy Qcq Qf7 Qgg QcB Qcw Qj0.
Import alignment.
Import QgK QFb Qsm QiL QYc QOg QAn Qa8 QMe Qxj QBs Qca Qx1 QgG Qbo QcW QbG Qac3 QVW Qac4 QBJ QgD Qabz Qf8 QE7 QZ Qbn Qks Qac9 Q5q QacC QacE Qac8 QacF QbZ Qap Qjs QZX QacG QYN QSJ Q5X QL8 QBA QKg Q8W Qce QAN Qabu Qnk QiW.
Theorem Yd9R input ctxt s0 k sys en ended raised rv lower child bs pl rows n bo arr tx log builder msg fence first:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start(Yh guestFn_process_unchecked_system_transaction)sys ->
reached(Yh guestFn_process_unchecked_system_transaction)sys YaI en ->
YD QG.entry_call start lower ->YC QG.entry_call start lower ->
lower<=clock(snd(evaluate(Yh guestFn_process_unchecked_system_transaction,sys))) ->
YdS child ->YH child ->Yan en child 112 msg ->Ydc en child msg ->
YfV en msg bs ->YcV en bs pl rows n bo arr tx log builder msg fence first ->
Yaj bs tx ->w2n YG<=w2n bs ->Ygb en(child+n2w 168)%w ->
evaluate(YaI,en)=(Ydt raised rv,ended) ->YcV ended bs pl rows n bo arr tx log builder msg fence first.
Proof.
intros D start Sys Entry U P Time Cells Fr Link(tab&Ev&ChildSlot&MsgSlot)Inputs G Order Floor Ord Run.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YR guestAst _ s0 D)]).
pose proof(path_mapped _ _ _ _ M(Yn _ _ _ _ _ _ Sys Entry))as Me.
destruct(YD7 raised _ _ en ended child msg rv(reached_root _ _) (proj1 Me)Ev Link(YEu en msg bs Inputs)Run)
as(site&last&target&Visit&Eq&Key&Target&Name&Final&Eval).
pose proof Inputs as(ptr&Low&High&Field&_);rewrite Field in Target;injection Target as<-.
pose proof(path_mapped _ _ _ _ Me Visit)as Ms.
assert(Fn:FLOOKUP(code site)(strlit "ext_code_of")=Some([(strlit "addr",One)],(Yh guestFn_ext_code_of,Comb[One;One])))by(rewrite(proj1 Ms);vm_compute;reflexivity).
change(evaluate(DecCall(strlit "rcode")(Comb[One;One])(strlit "ext_code_of")[Var Local(strlit "recipient")](local_tail YGe),site)=(Ydt raised rv,last))in Eval.
destruct(YEw raised YaI en site last _ _ _ _ _ _ _ ptr rv(proj1 Ms) (YhN(strlit "ext_code_of")eq_refl)Visit Fn Key Eval)
as(ex&ef&val&post&end_post&AtEx&Arg&Frame&Call&Post&Tail&FramePost&Exit&Slot&Names).
assert(Gx:YcV ex bs pl rows n bo arr tx log builder msg fence first)by(change(YcV(Yl ex)bs pl rows n bo arr tx log builder msg fence first);rewrite Frame,Eq;exact G).
pose proof G as(hp&old&fresh&warm&_&_&_&Bf&Tf&Mf&Top&Hfirst&_).
set(base:=YS bs pl rows n bo arr tx log builder fence first).
assert(Fit:w2n bs+80<=dimword 64)by(pose proof(w2n_lt tx);lia).
assert(Q:forall a,Ycy ptr 20 a ->exists b len,base b len/\YB b len a).
{ intros a Owned;destruct(Yxr bs pl rows n log bo arr builder tx ptr 20 ltac:(unfold sourceBase in Low;lia)ltac:(lia)Fit a Owned)as(b&len&Cover&Cell);exists b,len;exact(conj(or_introl Cover)Cell). }
destruct(Yd9Q input ctxt s0 k sys en ex ef ptr val lower bs pl rows n bo arr tx log builder msg fence first base(fun _ _ O=>O)D Sys Entry AtEx U P Time Gx Order Floor Arg ltac:(lia)Q Call)as(Ge&Word).
assert(Mp:Ya post(strlit "msg")msg)by(unfold Ya;rewrite Names;[exact Name|discriminate]).
assert(Guard:exists gate z,reached YaI en Yfh gate/\Yl gate=Yl post/\evaluate(Yfh,gate)=(Ydt raised rv,z) /\Yl end_post=Yl z).
{ assert(Both:exists gate z,reached YaI en Yfh gate/\Ya gate(strlit "msg")msg/\Yl gate=Yl post/\evaluate(Yfh,gate)=(Ydt raised rv,z) /\Yl end_post=Yl z).
{ destruct raised;[exact(Yd88 _ _ _ _ msg rv(YP _ _(proj1 Me)_ _ Post)Post Mp Tail)|exact(YJy _ _ _ _ msg rv(YP _ _(proj1 Me)_ _ Post)Post Mp Tail)]. }
destruct Both as(gate&z&A&_&B&R&Z);exists gate,z;exact(conj A(conj B(conj R Z))). }
destruct Guard as(gate&z&Site&Gp&R&Z).
assert(Gg:YcV gate bs pl rows n bo arr tx log builder msg fence first)by(change(YcV(Yl gate)bs pl rows n bo arr tx log builder msg fence first);rewrite Gp,FramePost;exact Ge).
assert(Obs:forall a,Ykt en msg a ->memory gate a=memory en a).
{ intros a Where;change(memory(Yl gate)a=memory en a);rewrite Gp,FramePost;change(memory ef a=memory en a);rewrite(Word a Where);change(memory(Yl ex)a=memory en a);now rewrite Frame,Eq. }
assert(Handle:Ydc gate child msg).
{ exists tab;split;[rewrite(proj2(Yak _ _(proj1 active_writer_table)_ en _ _(proj1 Me)dispatch_keeps_ev Site));exact Ev|split];unfold Yj;rewrite Obs;try assumption.
- right;split;[rewrite Yq by(pose proof(proj1 Cells);lia);pose proof(proj1 Fr);lia|exact Ord].
- left;unfold YB;rewrite Yq by(pose proof(w2n_lt hp);lia);lia. }
pose proof(Yd8r input ctxt s0 k sys en gate z raised rv lower child bs pl rows n bo arr tx log builder msg fence first D Sys Entry Site U P Time Ev Cells Fr(proj2 Link)Gg Order Floor(fun _=>Handle)R)as End.
change(YcV(Yl ended)bs pl rows n bo arr tx log builder msg fence first);now rewrite Final,Exit,Z.
Qed.
End QacT.

Module Qkg.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Parameters.
Import QT QN QaAB QbK.
Open Scope N_scope.
Example open_preserves_arenas_check:arena_check(Yqa YbQm(strlit "frame_new"))(Yh guestFn_frame_open)=true.
Proof. vm_compute;reflexivity. Qed.
Theorem YGM {F}:@YaD3 F(Yh guestFn_frame_open).
Proof. apply(YvZ _(YaD9 _ _ YbQn)_ open_preserves_arenas_check). Qed.
End Qkg.

Module Qyh.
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
Import QG QT QN QJ Qaf Qab QQ Qaj Qau QbI Qfa QwM Q1W QvI Qai QbH Qav QjW QA4 QdQ Qfc QVi QiT QbF QY QbE QcI QCW QU QZ QaL QbD QlR QdG.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import Qap Qgp QaYS QaF Qac QaEz Qam Qc5 QgN QPK Qaa Qkg QaF6 QU6 Qda QaF3 Qnc QiW Qf8 Qjq Qe3 Qag Qdk.
Theorem Yt4 {F}(start x en entry:state 64 F)lower child a:
mapped start ->base_addr start=n2w sourceBase ->
YD QG.entry_call start(lower+1) ->YC QG.entry_call start(lower+1) ->
reached QG.entry_call start preparation x ->lower<=clock x ->opened_child_layout x child ->
reached preparation x YaY en ->Yy en=Yy x ->
reached YaY en YaI entry ->w2n child<=w2n a ->Ygb entry a.
Proof.
intros M B U P Rx T(Fr&Ev&rec&Cur&Gap)Re Eq Visit Above;pose proof(proj1 M)as C.
destruct(Yd9A start x C Rx)as(op&z&msg&ret&Open&_&_&_&Run&End&Clock).
pose proof(YWn op z ret Run)as Tick.
pose proof(Y3l start op(lower+1)M B U P Open ltac:(lia))as Arena.
destruct(YGM op z _(path_mapped _ _ _ _ M Open)Arena Run Logic.I)as(hp&fp&sp&Ptr&Ordered).
assert(G:globals en=globals x)by exact(f_equal snd Eq).
assert(A:Y8 en).
{ exists hp,fp,sp;split;[unfold YaL;rewrite G,(f_equal(@globals _ _)End:globals x=globals z);exact Ptr|exact Ordered]. }
pose proof(Yn _ _ _ _ _ _ Rx Re)as Depth;pose proof(YP _ _ C _ _ Depth)as Ce.
destruct(YES start en C Depth)as(_&other&R&Init);rewrite G,Cur in R;injection R as<-.
intros q u Seen Observer;pose proof(Yn _ _ _ _ _ _ Visit Seen)as Path.
split;[|exact(YbqJ start en u q M B Depth A Path Observer)].
destruct(YbqD en u(w2n rec)q Ce Init Path Observer)as(lo&hi&Lo&Hi&Bound).
exists lo,hi;split;[exact Lo|split;[exact Hi|lia]].
Qed.
End Qyh.

Module QDQ.
Import Qaa QaE Qat.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Qac QJ QaN QcI Q57 QN QT Qdk QaL QQ Qr6 Qe3 QdQ Qag QG Qaf Qam.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import Qabs Qjs Qdk Qfc Qabt Qaao QBD QWn.
Definition YBD {F}(raised:bool)(s finish t:state 64 F)(ret:v 64):Prop:=
if raised then exists h last,reached Yax s Yj0 h/\Yl h=Yl finish/\evaluate(Yj0,h)=(Some(panSem.Return ret),last) /\Yl t=Yl last/\
FLOOKUP(locals h)(strlit "msg")=FLOOKUP(locals s)(strlit "msg") /\(FLOOKUP(globals finish)(strlit "journal_n")=FLOOKUP(globals s)(strlit "journal_n") ->Yz0 h)
else Yd85 false s finish t ret.
Lemma Yd9S {F}(s t:state 64 F)ret:
code s=Yi ->evaluate(Yax,s)=(Some(panSem.Return ret),t) ->
YBD false s s t ret \/exists raised depth finish val,reached Yax s preparation s/\reached preparation s YaY depth/\Yy depth=Yy s/\
evaluate(YaY,depth)=(Ydt raised val,finish) /\YBD raised s finish t ret/\
(raised=true ->evaluate(preparation,s)=(Some(panSem.Return ret),t)).
Proof.
intros C Run.
assert(Site:reached Yax s(Seq preparation prepared)s).
{ eapply reached_child;[apply reached_root|apply seq_right_run;rewrite evaluate_eqn;reflexivity]. }
pose proof(reached_child _ _ _ _ _ _ Site(seq_left_run _ _ _))as Prep.
change(evaluate(Seq Skip(Seq preparation prepared),s)=(Some(panSem.Return ret),t))in Run.
rewrite Y6c,evaluate_eqn in Run;cbn[evaluate_body]in Run;rewrite fix_clock_evaluate in Run.
destruct(evaluate(preparation,s))as[[r|]mid]eqn:E;[destruct r;try discriminate Run|].
- injection Run as -> ->;destruct(Yd5Q s t ret C E)as(caller&last&At&Frame&Snap&Msg&Catch&Mem).
destruct(Yd5R caller last ret(YP _ _ C _ _ At)Catch)as(d&fail&exn&h&Entry&In&Throw&H&J&MsgH&Handler&Back).
right;exists true,d,fail,exn;split;[exact Prep|split;[exact(Yn _ _ _ _ _ _ At In)|]].
assert(Fr:Yl d=Yl s)by congruence;split;[change(Yy(Yl d)=Yy s);rewrite Fr;reflexivity|].
split;[exact Throw|split;[|intros _;reflexivity]].
exists h,last;split;[exact(Yn _ _ _ _ _ _ Prep(Yn _ _ _ _ _ _ At Handler))|split;[exact H|split;[exact Back|split;[exact Mem|split;[congruence|]]]]].
intros Kept;unfold Yz0 in*;rewrite J,Snap,(f_equal(@globals _ _)H:globals h=globals fail),Kept,(f_equal(@globals _ _)Frame:globals caller=globals s);reflexivity.
- pose proof(reached_child _ _ _ _ _ _ Site(seq_right_run _ _ _ _ E))as Post.
destruct(YaN YI preparation s)as(work&W).
destruct(YBd s mid work C E W)as[(Data&_)|(d&finish&v&j&_&Entry&Call&_&Data&_&_&At)].
+left;exists mid;auto.
+right;exists false,d,finish,v;split;[exact Prep|split;[exact At|split;[exact Entry|split;[exact Call|]]]].
split;[exists mid;exact(conj Post(conj Data Run))|intros Impossible;discriminate Impossible].
Qed.

Lemma Yd9T {F}(s t:state 64 F)ret:
code s=Yi ->evaluate(Yax,s)=(Some(panSem.Return ret),t) ->
YBD false s s t ret \/exists raised depth finish val,reached Yax s preparation s/\reached preparation s YaY depth/\Yy depth=Yy s/\
evaluate(YaY,depth)=(Ydt raised val,finish) /\YBD raised s finish t ret.
Proof.
intros C Run;destruct(Yd9S s t ret C Run)
as[Skip|(raised&depth&finish&val&Prep&Path&Frame&Call&Exit&Outcome)].
- now left.
- right;exists raised,depth,finish,val;exact(conj Prep(conj Path(conj Frame(conj Call Exit)))).
Qed.
End QDQ.

Module Qts.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Parameters.
Import QacI Qdk Qag QY Qf8 QbZ Qbn Qap QQ Qa3 Qg7 QN QJ Qaf QG QaU.
Open Scope N_scope.
Definition journal_key:=strlit "journal_n".
Example dispatch_journal_check:call_global_check journal_key(enabled(YFd journal_key))YaI=true.
Proof. vm_compute;reflexivity. Qed.
Local Opaque evaluate Yi.
Theorem Yd9U {F}(en t:state 64 F)ev msg te r:
mapped en ->FLOOKUP(globals en)(strlit "ev")=Some(ValWord ev) ->YH ev ->YdS ev ->
Yj en ev 112=panSem.Word msg ->w2n msg+176<=scratchStart ->Yj en msg 8=panSem.Word te ->
Yj en te 152=panSem.Word(n2w 0) ->evaluate(YaY,en)=(r,t) ->Yaf r ->
FLOOKUP(globals t)journal_key=FLOOKUP(globals en)journal_key.
Proof.
intros M Ev Fr Cells V Ext L Zero Run Flow.
set(P:=fun s:state 64 F=>FLOOKUP(globals s)journal_key=FLOOKUP(globals en)journal_key).
apply(Yd99 en ev msg te P r t);[|exact M|exact Ev|exact Fr|exact Cells|exact V|exact Ext|exact L|exact Zero| |exact Run|exact Flow|reflexivity].
- intros x y Eq Px;unfold P in*;now rewrite(f_equal snd Eq:globals y=globals x).
- intros entry Visit Active Value Prior o z E Good;unfold P in*.
rewrite(YbG _ _(@YmP F _)_ dispatch_journal_check entry z _(YP _ _(proj1 M)_ _ Visit)E);exact Prior.
Qed.
End Qts.

Module QacU.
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
Import Qow QAN Qrq QtT Qaa QI3 QI9 QQj Qby QwF Qy9 QbI Qjp Qaj Qau.
Import SourceSemantics Parameters.
Import QaEr Qt1 QJJ Qqv QCk QNs QNJ Qtm QQv QaEu QaO QaEv QaEw QaF Qjq QiW QaMt Qbn Qabu.

Import asm.
Import QKg QbL QaB.
Import panLang.
Import QVW QBJ QZX QiB Qac4 QacB Qad QcW Qae Qa3 Qab QKQ Q6U Qap QacD QaEx QaAc Qkw Qai QQ Qaw Qa5u QiW QaV QacC QacE Qf8 QUx QAN QaG Qabu.
Theorem Yd9V {F}(en s:state 64 F)ev msg addr a e dst value:
code en=Yi ->FLOOKUP(globals en)(strlit "ev")=Some(ValWord ev) ->
memaddrs en(ev+n2w 112)%w ->Yj en ev 112=panSem.Word msg ->
(forall i,List.In i[104;112;120;168] ->a=increment(strlit "msg")(n2w i) ->addr<>(msg+n2w i)%w) ->
reached YaI en(Store a e)s ->YVT(Store a e)=true ->
eval s a=Some(ValWord dst) ->eval s e=Some value ->misses_words addr dst(flatten value).
Proof.
intros C Ev D Cell Away At Mark Dest Value.
pose proof(YbR9 en s ev msg(Store a e)C Ev D Cell At Mark)as M.
destruct(YKg YVT Yn3 dispatch_writer_exclusion YaI
FEMPTY dispatch_message_shapes en s a e C ltac:(intros k sh Bad;discriminate Bad)At Mark value Value)as(w& ->).
destruct(YbRA a e Mark)as(i&In& ->).
rewrite(Ybd s _ msg _ M)in Dest;injection Dest as<-;split;[|exact Logic.I].
exact(Away i In eq_refl).
Qed.
Lemma Yd9W {F}(en s t:state 64 F)ev msg addr a e r:
mapped en ->FLOOKUP(globals en)(strlit "ev")=Some(ValWord ev) ->YdS ev ->
Yj en ev 112=panSem.Word msg ->(forall i,List.In i[104;112;120;168] ->a=increment(strlit "msg")(n2w i) ->addr<>(msg+n2w i)%w) ->(forall i,i<=192 ->addr<>(ev+n2w i)%w) ->
reached YaI en(Store a e)s ->YbRK a e=true ->evaluate(Store a e,s)=(r,t) ->
memory t addr=memory s addr.
Proof.
intros M Ev Cells V Away Below At Q E;pose proof(proj1 M)as C.
assert(Sep:forall dst v,eval s a=Some(ValWord dst) ->eval s e=Some v ->misses_words addr dst(flatten v)).
{ intros dst v Dest Val;unfold YbRK in Q;apply Bool.orb_true_iff in Q as[Message|Frame].
+apply(Yd9V en s ev msg addr a e dst v C Ev);try assumption.
rewrite(proj2 M);apply(proj2 Cells);try lia;reflexivity.
+destruct(YKg Y2L Yn3 dispatch_frame_nested YaI FEMPTY dispatch_frame_shapes
en s a e C ltac:(intros k sh Bad;discriminate Bad)At Frame v Val)as(w& ->).
destruct(YbRG a e Frame)as(i&Inside& ->).
pose proof(proj2(Yak _ _(proj1 active_writer_table)_ en _ _ C dispatch_keeps_ev At))as G.
change(eval s(Yfn(strlit "ev")i)=Some(ValWord dst))in Dest;
rewrite(Ydx s _ ev i(eq_trans G Ev))in Dest;injection Dest as<-;split;[|exact Logic.I].
assert(B:i<=80)by(destruct Inside as[<-|[<-|[<-|[]]]];lia).
apply Below;lia. }
rewrite evaluate_eqn in E;cbn[evaluate_body]in E.
destruct(eval s a)as[[[dst]| | ]|]eqn:A in E;try solve[injection E as<- <-;reflexivity].
destruct(eval s e)as[v|]eqn:Val in E;[|injection E as<- <-;reflexivity].
destruct(mem_stores _ _ _ _)as[m|]eqn:Put in E;injection E as<- <-;[|reflexivity].
exact(YB3 _ _ _ _ _ _(Sep dst v A Val)Put).
Qed.
Definition Yd9X(a:exp 64):=match a with Op Add[Var Local m;Const i]=>bool_decide(m=strlit "msg") &&(bool_decide(i=n2w 112)||bool_decide(i=n2w 120))|_=>false end.
Definition Yd9Y(p:prog 64):=Ylh p||match p with Store a e=>
YbRK a e&&(Y2L p||Yd9X a)|_=>false end.
Example final_store_check:YeR Yd9Y(fun f=>bool_decide(f=strlit "compute_jumpdests"))Yfz=true.
Proof. vm_compute;reflexivity. Qed.
Theorem YRH {F}(start en s t:state 64 F)lower child msg rv a:
mapped start ->base_addr start=n2w sourceBase ->YD QG.entry_call start lower ->YC QG.entry_call start lower ->
reached QG.entry_call start YaI en ->FLOOKUP(globals en)(strlit "ev")=Some(ValWord child) ->YdS child ->YH child ->
Yj en child 112=Word msg ->reached YaI en Yfz s ->
w2n a<scratchStart ->a<>(msg+n2w 112)%w ->a<>(msg+n2w 120)%w ->
evaluate(Yfz,s)=(Some(panSem.Return rv),t) ->lower<=clock t ->memory t a=memory s a.
Proof.
intros M B U P Root Ev Cells Fr Link At Low First Second Run Time.
pose proof(path_mapped _ _ _ _ M Root)as Me.
assert(Below:forall i,i<=192 ->a<>(child+n2w i)%w)by(intros i I Eq;subst a;rewrite Yq in Low by(pose proof(proj1 Cells);lia);pose proof(proj1 Fr);lia).
assert(Kept:YdW Yfz s(Ymt a(memory s a))Yfz).
{ refine(Yyl _ _ _(YwX a(memory s a))Yd9Y _ _ _ _ final_store_check).
- intros p H u o z Visit Val E Good;unfold Yd9Y in H;apply Bool.orb_true_iff in H as[Pure|Direct].
+exact(YwX _ _ _ _(Ydk _(@Yg5 _)p Pure u z o(YP _ _(proj1 Me)_ _(Yn _ _ _ _ _ _ At Visit))E)Val).
+destruct p;try discriminate Direct;apply Bool.andb_true_iff in Direct as[Q Offset].
match type of Q with YbRK ?dst ?val=true=>assert(Away:forall i,List.In i[104;112;120;168] ->dst=increment(strlit "msg")(n2w i) ->a<>(msg+n2w i)%w)end.
{ intros i Member ->;destruct Member as[<-|[<-|[<-|[<-|[]]]]];first[assumption|discriminate Offset]. }
unfold Ymt in*;rewrite(Yd9W en u z child msg a _ _ o Me Ev Cells Link Away Below(Yn _ _ _ _ _ _ At Visit)Q E);exact Val.
- intros site f args Name Here;apply bool_decide_spec in Name;subst f;apply(bitmap_keeps_heap_word start s lower a M B U P(Yn _ _ _ _ _ _ Root At));[now rewrite Run|exact Low|exact Here]. }
exact(Kept s _ t(reached_root _ _)eq_refl Run Logic.I).
Qed.
End QacU.

Module QacV.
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
Import Qow QAN Qrq QtT Qaa QI3 QI9 QQj Qby QwF Qy9 QbI Qjp Qaj Qau.
Import SourceSemantics Parameters.
Import QaEr Qt1 QJJ Qqv QCk QNs QNJ Qtm QQv QaEu QaO QaEv QaEw QaF Qjq QiW QaMt Qbn Qabu.

Import asm.
Import QKg QbL QaB.
Import panLang.
Import QVW QBJ QZX QiB Qac4 QacB Qad QcW Qae Qa3 Qab QKQ Q6U Qap QacD QaEx QaAc Qkw Qai QQ Qaw Qa5u QiW QaV QacC QacE QUx QAN Qabu QUw Qf8 QaG QacU.
Definition Yd9Z:prog 64:=Store(increment(strlit "msg")(n2w 168))(Const(n2w 1)).
Definition Yd9a:prog 64:=Store(increment(strlit "msg")(n2w 104))(Var Local(strlit "daddr")).
Example delegated_result_store_shape:Yn2=
Seq(Assign Local(strlit "code")(RField 0(Var Local(strlit "dcode"))))
(Seq(Assign Local(strlit "code_n")(RField 1(Var Local(strlit "dcode"))))(Seq Yd9Z Yd9a)).
Proof. reflexivity. Qed.

Theorem Yd9b {F}(en s t:state 64 F)child msg:
mapped en ->FLOOKUP(globals en)(strlit "ev")=Some(ValWord child) ->YdS child ->
Yj en child 112=Word msg ->reached YaI en Yn2 s ->
evaluate(Yn2,s)=(None,t) ->Yj t msg 168=Word(n2w 1).
Proof.
intros M Ev Cells Link At Run;rewrite delegated_result_store_shape in At,Run.
destruct(YK6 _ _ _ _ Run)as(u&A&B);destruct(YK6 _ _ _ _ B)as(v&X&Y);destruct(YK6 _ _ _ _ Y)as(z&Flag&Target).
pose proof(reached_child _ _ _ _ _ _ At(seq_right_run _ _ _ _ A))as Next.
pose proof(reached_child _ _ _ _ _ _ Next(seq_right_run _ _ _ _ X))as Both.
pose proof(reached_child _ _ _ _ _ _ Both(seq_left_run _ _ _))as One.
pose proof(reached_child _ _ _ _ _ _ Both(seq_right_run _ _ _ _ Flag))as Two.
assert(Dom:memaddrs en(child+n2w 112)%w)by(rewrite(proj2 M);apply(proj2 Cells);try lia;reflexivity).
pose proof(YbR9 en v child msg Yd9Z(proj1 M)Ev Dom Link One eq_refl)as Mv.
pose proof(YbR9 en z child msg Yd9a(proj1 M)Ev Dom Link Two eq_refl)as Mz.
destruct(YbH v z(increment(strlit "msg")(n2w 168))(Const(n2w 1))_(n2w 1) (Ybd v _ msg _ Mv)eq_refl Flag)as(_&Written&_).
set(e:=(Var Local(strlit "daddr"):exp 64)).
assert(Value:exists w,eval z e=Some(ValWord w)).
{ destruct(eval z e)as[val|]eqn:V.
- destruct(YKg YVT Yn3 dispatch_writer_exclusion YaI FEMPTY dispatch_message_shapes en z _ _(proj1 M)ltac:(intros k sh Bad;discriminate Bad)Two eq_refl val V)as(w& ->);eauto.
- exfalso;unfold Yd9a in Target;rewrite evaluate_eqn in Target;cbn[evaluate_body]in Target;rewrite(Ybd z _ msg _ Mz)in Target;change(eval z e=None)in V;unfold e in V;rewrite V in Target;discriminate. }
destruct Value as(w&V).
destruct(YbH z t(increment(strlit "msg")(n2w 104))e _ w(Ybd z _ msg _ Mz)V Target)as(_&_&Keep).
unfold Yj;rewrite Keep;[exact Written|intro Eq;apply WORD_EQ_ADD_LCANCEL in Eq;discriminate Eq].
Qed.
End QacV.
