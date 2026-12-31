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
Import QT QU QN Qax QQ Qib.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import Qae QhS Qaa QN QT Qr7 Qa6 Qbc Qao Qbb Qgv Qem QyN QdG Qab QCU.
Import Parameters.
Import Qv6 Qa7.
Import alignment.
Import Qau QXi Qha Qv6 QQA QyN QabE QYa QabI Qar QaDl QabZ.
Theorem Yd4y {F}(s t:state 64 F)r count frontier live nl rest n p d ret:let a:=table_arrays_at r in let tab:=Yq r in let ks:=array_keys a in let ns:=array_nodes a in let ord:=array_order a in let size:=Yav r in let stride:=table_stride r in let cap:=Yc9 a in let ni:=YTb frontier rest in let next:=YTr frontier rest in sourceBase<=w2n tab ->aligned 3 ns ->YdT s tab ks ns ord count size stride cap ->Ydt s tab(YsG rest)frontier cap stride ->YvZ s tab ns frontier(fun j=>live j \/j=nl)rest ->w2n frontier<=cap ->w2n next<=cap+1 ->live n ->w2n ni<=cap ->w2n nl<=cap ->w2n n<=cap ->w2n p<=cap ->mapped s ->Ya s(strlit "t")tab ->Ya s(strlit "d")d ->Ya s(strlit "nl")nl ->Ya s(strlit "n")n ->Ya s(strlit "p")p ->evaluate(Ypm,s)=(Some(panSem.Return ret),t) ->forall base bytes cell,YoF base bytes tab ks ns ord cap stride ->YA base bytes cell ->memory t cell=memory s cell.
Proof.
intros a tab ks ns ord size stride cap ni next Low Al Layout Head Pool Max Max' Ln BI BL BN BP M T Bit L N P Run;pose proof(proj1 M)as Code.
change Ypm with(DecCall(strlit "ni")One(strlit "htab_new_internal")[Var Local(strlit "t");Var Local(strlit "d")]Yvd)in Run.
destruct(Ybd _ _ _ _ _ _ _ _ Run)as(vs&pc&ls&sh&id&z&fin&Args&Look&Call&Tail& ->).
cbn[extra.OPT_MMAP eval]in Args;rewrite T,Bit in Args;injection Args as<-.
assert(Fn:FLOOKUP Yi(strlit "htab_new_internal")=Some([(strlit "t",One);(strlit "bit",One)],(Yh guestFn_htab_new_internal,One)))by(vm_compute;reflexivity).
unfold lookup_code in Look;rewrite Code,Fn in Look;destruct(_&&_)%bool in Look;[injection Look as<- <- <-|discriminate Look].
lazymatch type of Call with evaluate(_,?st)=_=>set(entry:=st)in*end.
destruct(Yd4T entry z r count frontier live nl rest d id Low Al Layout Head(Yd3n s entry _ _ _ _ _ eq_refl eq_refl Pool)Max M eq_refl eq_refl Call)as(-> &Lay&H&New).
lazymatch type of Tail with evaluate(_,?st)=_=>set(pre:=st)in*end.
assert(PoolPre:YvZ pre tab ns next(YkP live ni nl)(tl rest))by(exact(Yd3n z pre _ _ _ _ _ eq_refl eq_refl New)).
assert(Tp:Ya pre(strlit "t")tab)by(apply Yat;[discriminate|exact T]).
assert(Ip:Ya pre(strlit "ni")ni)by(apply YaT).
assert(Lp:Ya pre(strlit "nl")nl)by(apply Yat;[discriminate|exact L]).
assert(Np:Ya pre(strlit "n")n)by(apply Yat;[discriminate|exact N]).
assert(Pp:Ya pre(strlit "p")p)by(apply Yat;[discriminate|exact P]).
intros base bytes cell Apart Own.
transitivity(memory pre cell).
- pose proof Lay as(R&_&_&_&_&_&_&_&Ns&_).
assert(Read:eval pre(YeX 40)=Some(ValWord ns))by(exact(Ydv pre tab 40 ns Tp(proj1 Ns)(proj2 Ns))).
destruct Apart as(HT&_&NS&_);destruct Own as(Lo&Hi);unfold YU in HT,NS.
assert(Root:cell<>(tab+n2w 56)%w).
{ intro Eq;apply(f_equal w2n)in Eq;change(YmQ tab ns ord cap)in R;destruct R as(HR&_);rewrite Yo in Eq by(pose proof(w2n_lt ns);lia);lia. }
assert(Area:QFU.Ywp cell ns((cap+1)*32))by(unfold QFU.Ywp;lia).
exact(Ybjj pre fin tab ns ord cap ni nl n p ret cell R Root Area BI BL BN BP Tp Read Ip Lp Np Pp Tail).
- change(memory z cell=memory entry cell);destruct rest as[|j tail].
+exact(Yd4w entry z r count frontier d _ Layout Head Max M eq_refl eq_refl Call base bytes cell Apart Own).
+exact(Yd4x entry z r count frontier j tail(fun j=>live j \/j=nl)d _ Low Al Layout Head(Yd3n s entry _ _ _ _ _ eq_refl eq_refl Pool)Max M eq_refl eq_refl Call base bytes cell Apart Own).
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
Import QT QU QN Qax QQ.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QhS QN QT Qa6 Qbc Qao Qbb Qgv QyN Qab QCU.
Import Parameters.
Import Qv6 Qa7.
Import alignment.
Import Qau QXi Qha Qv6 QNX Q3B Q3s QyN QYa QabK QabE Qar QabY Qaba.
Theorem Yd4z {F}(s t:state 64 F)r pos frontier live tag i rest root n p d value ret:let a:=table_arrays_at r in let ns:=array_nodes a in let tab:=Yq r in let size:=Yav r in let ord:=array_order a in let cap:=Yc9 a in let ni:=YTb frontier rest in sourceBase<=w2n tab ->aligned 3 ns ->0<w2n pos ->Yr7 s r pos frontier live tag(i::rest)root ->live n ->insertion_parent live tag(YlV s ns)root d p n ->w2n d<w2n(tag n) ->mapped s ->Ya s(strlit "t")tab ->Ya s(strlit "d")d ->FLOOKUP(locals s)(strlit "value")=Some(Val value) ->Ya s(strlit "n")n ->Ya s(strlit "p")p ->evaluate(Ykg,s)=(Some(panSem.Return ret),t) ->forall base bytes cell,YoF base bytes tab(array_keys a)ns ord cap(table_stride r) ->YA base bytes cell ->memory t cell=memory s cell.
Proof.
intros a ns tab size ord cap ni Low Al Pos Row Sub Path Cut M T D V N P Run.
destruct(Yd4O s t r pos frontier live tag i rest root n p d value ret Low Al Pos Row Sub Path Cut M T D V N P Run)as(Journal&Balance&NewMax).
destruct Row as(Lay&Head&Pool&Bal&Nx&Bound&Linked&_).
pose proof Pool as(_&_&All&_);inversion All as[|? ? [Ix _]Others];subst.
change(0<w2n frontier<=cap)in Nx.
assert(Room:w2n pos<cap)by(unfold Yuu in Bal;assert(E:(w2n pos=?0)=false)by(apply N.eqb_neq;lia);rewrite E in Bal;lia).
assert(BI:w2n ni<=cap)by(destruct rest as[|j tail];[exact(proj2 Nx)|inversion Others as[|? ? [J _]_];subst;unfold ni,YTb;lia]).
assert(BN:w2n n<=cap)by(pose proof(Bound _ Sub);lia).
assert(BP:w2n p<=cap)by(destruct Path as[(-> &_)|(Alive&_)];[apply N.le_0_l|pose proof(Bound _ Alive);lia]).
change Ykg with(DecCall(strlit "nl")One(strlit "htab_new_leaf")[Var Local(strlit "t");Var Local(strlit "key");Var Local(strlit "value")]Ypm)in Run.
destruct(Ybd _ _ _ _ _ _ _ _ Run)as(vs&pc&ls&sh&id&z&fin&Args&Look&Call&Tail& ->).
cbn[extra.OPT_MMAP eval]in Args;rewrite T,V in Args;destruct(FLOOKUP(locals s)(strlit "key"));[injection Args as<-|discriminate Args].
assert(Fn:FLOOKUP Yi(strlit "htab_new_leaf")=Some([(strlit "t",One);(strlit "key",One);(strlit "value",One)],(Yh guestFn_htab_new_leaf,One)))by(vm_compute;reflexivity).
unfold lookup_code in Look;rewrite(proj1 M),Fn in Look;destruct(_&&_)%bool in Look;[injection Look as<- <- <-|discriminate Look].
lazymatch type of Call with evaluate(_,?st)=_=>set(entry:=st)in*end.
destruct(Yd4V entry z r pos frontier i rest live value id Low Al Lay Head(Yd3n s entry _ _ _ _ _ eq_refl eq_refl Pool)(proj2 Nx)Room M eq_refl eq_refl Call)as(-> &G&Lz&Hz&Pz).
lazymatch type of Tail with evaluate(_,?st)=_=>set(pre:=st)in*end.
assert(PoolPre:YvZ pre tab ns frontier(fun j=>live j \/j=i)rest)by(exact(Yd3n z pre _ _ _ _ _ eq_refl eq_refl Pz)).
assert(Mp:mapped pre)by(exact(YI _ entry _ _ Call M)).
assert(Tp:Ya pre(strlit "t")tab)by(apply Yat;[discriminate|exact T]).
assert(Dp:Ya pre(strlit "d")d)by(apply Yat;[discriminate|exact D]).
assert(Ip:Ya pre(strlit "nl")i)by(apply YaT).
assert(Np:Ya pre(strlit "n")n)by(apply Yat;[discriminate|exact N]).
assert(Pp:Ya pre(strlit "p")p)by(apply Yat;[discriminate|exact P]).
change(w2n(YTr frontier rest)<=cap)in NewMax.
assert(Fit:w2n(YTr frontier rest)<=cap+1)by lia.
assert(IL:w2n i<=cap)by lia.
intros base bytes cell Apart Own;transitivity(memory pre cell).
- exact(Yd4y pre fin r(pos+n2w 1)%w frontier live i rest n p d ret Low Al Lz Hz PoolPre(proj2 Nx)Fit Sub BI IL BN BP Mp Tp Dp Ip Np Pp Tail base bytes cell Apart Own).
- change(memory z cell=memory entry cell).
assert(Nz:i<>n2w 0)by(intro E;rewrite E in Ix;change(0<0<w2n frontier)in Ix;lia).
exact(Yd4v entry z tab i frontier size(table_stride r)(array_keys a)ns ord pos cap value _ M eq_refl eq_refl Head Nz IL Room Lay Call base bytes cell Apart Own).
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
Import QT QU QN QQ Qgx.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QhS QN QT Qr7 Qa6 Qao Qbb Qgv QyN QdP.
Import Q6y Q3B Q3s.
Import alignment.
Import Parameters.
Import QaBc Q8m QmP QaBZ QAh Qab QaCA QaBg QmD.
Import alignment.
Import Parameters.
Import QNX QabE QFn Qau Qa7 Qabb Qar.
Theorem Yd50 {F}(s t:state 64 F)r pos frontier live tag i rest root d value key side leaf ret:let a:=table_arrays_at r in let ns:=array_nodes a in let tab:=Yq r in let size:=Yav r in let ord:=array_order a in let cap:=Yc9 a in let ni:=YTb frontier rest in let bits:=(n2w size*n2w 8)%w in let stored:=fun j=>slot_address(array_keys a)j(table_stride r)in sourceBase<=w2n tab ->aligned 3 ns ->0<w2n pos ->Yr7 s r pos frontier live tag(i::rest)root ->YAQ tab ord cap key size ->w2n key+size<=dimword 64 ->mapped s ->Ya s(strlit "t")tab ->Ya s(strlit "d")d ->FLOOKUP(locals s)(strlit "value")=Some(Val value) ->Ya s(strlit "key")key ->w2n d<w2n bits ->tag leaf=bits ->Yc5 s key d=Some side ->Yc5 s(stored leaf)d=Some(negb side) ->(forall q,w2n q<w2n d ->Yc5 s key q=Yc5 s(stored leaf)q) ->lookup_path(YuD s ns key tag)(fun j=>j=n2w 0 \/tag j=bits)root leaf ->evaluate(YFY Ykg,s)=(Some(panSem.Return ret),t) ->forall base bytes cell,YoF base bytes tab(array_keys a)ns ord cap(table_stride r) ->YA base bytes cell ->memory t cell=memory s cell.
Proof.
intros a ns tab size ord cap ni bits stored Low Al Pos Row Above SR M T D V Key Cut Leaf Query Opp Earlier Path Run.
pose proof Row as(Lay&Head&Pool&Bal&Nx&Before& (Index&_) &Parts&Prefix).
change(YLJ s ns live tag stored(n2w(size*8)))in Parts;change(YQR s ns live tag stored(n2w(size*8)))in Prefix;rewrite<-word_mul_n2w in Parts,Prefix;fold bits in Parts,Prefix.
pose proof Index as((Lo&NR&OR) &_&_&_& [ND NV] &_& [RD RV] & (Tree&Top&_) &_).
assert(NZ:forall j,live j ->j<>n2w 0)by(intros j L Eq;specialize(Before j L);rewrite Eq in Before;change(0<0<w2n frontier)in Before;lia).
destruct(YbaP s t Ykg ns root bits live tag d key stored leaf ret NZ Tree Top D Cut Key Leaf Parts ltac:(rewrite Query,Opp;destruct side;discriminate)Path(Ydv s tab 40 ns T ND NV)(Ydv s tab 56 root T RD RV)Run)as(u&fin& (n&p&I&L&P&Par&Strict&Located) &Fr&Loc&Tail&Final).
assert(Tu:Ya u(strlit "t")tab)by(unfold Ya;rewrite(Loc(strlit "t")eq_refl ltac:(discriminate)ltac:(discriminate)ltac:(discriminate));exact T).
assert(Du:Ya u(strlit "d")d)by(unfold Ya;rewrite(Loc(strlit "d")eq_refl ltac:(discriminate)ltac:(discriminate)ltac:(discriminate));exact D).
assert(Vu:FLOOKUP(locals u)(strlit "value")=Some(Val value))by(rewrite(Loc(strlit "value")eq_refl ltac:(discriminate)ltac:(discriminate)ltac:(discriminate));exact V).
assert(Ku:Ya u(strlit "key")key)by(unfold Ya;rewrite(Loc(strlit "key")eq_refl ltac:(discriminate)ltac:(discriminate)ltac:(discriminate));exact Key).
assert(Facts:YDz s ns bits live tag stored n leaf d side).
{ split;[exact Located|split;[exact Leaf|split;[exact Parts|split;[exact Prefix|]]]].
intros x X Desc;rewrite(Prefix n x leaf L X Leaf Desc Located d Strict);exact Opp. }
assert(Ru:Yr7 u r pos frontier live tag(i::rest)root).
{ apply(YKK s u);[exact(f_equal(@memory 64 F)Fr)|exact(f_equal(@memaddrs 64 F)Fr)|exact(f_equal(@be 64 F)Fr)|exact Row]. }
assert(Fu:YDz u ns bits live tag stored n leaf d side)by(change(YDz(Yl u)ns bits live tag stored n leaf d side);rewrite Fr;exact Facts).
assert(Ju:insertion_parent live tag(YlV u ns)root d p n)by(change(insertion_parent live tag(YlV(Yl u)ns)root d p n);rewrite Fr;exact Par).
assert(Qu:Yc5 u key d=Some side)by(change(Yc5(Yl u)key d=Some side);rewrite Fr;exact Query).
assert(Eu:forall q,w2n q<w2n d ->Yc5 u key q=Yc5 u(stored leaf)q)by(change(forall q,w2n q<w2n d ->Yc5(Yl u)key q=Yc5(Yl u)(stored leaf)q);rewrite Fr;exact Earlier).
assert(Mu:mapped u)by(change(mapped(Yl u));rewrite Fr;exact M).
intros base bytes cell Apart Own.
rewrite<-(f_equal(@memory 64 F)Final:memory fin=memory t).
transitivity(memory u cell);[exact(Yd4z u fin r pos frontier live tag i rest root n p d value ret Low Al Pos Ru L Ju Strict Mu Tu Du Vu I P Tail base bytes cell Apart Own)|].
now rewrite(f_equal(@memory 64 F)Fr:memory u=memory s).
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
Import QT QU QN QQ Qgx.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QhS QN QT Qa6 Qbc Qao Qbb Qgv QdP.
Import Q6y.
Import alignment.
Import Parameters.
Import Q8m QaBZ QmD QNL QQd Qab Qd0 QNX QabX QFn Qau Qa7 Qabc Qar.
Theorem Yd51 {F}(s t:state 64 F)r pos frontier live tag i rest root value key leaf ret:let a:=table_arrays_at r in let nodes:=array_nodes a in let tab:=Yq r in let size:=Yav r in let order:=array_order a in let cap:=Yc9 a in let stored:=fun j=>slot_address(array_keys a)j(table_stride r)in let bits:=(n2w size*n2w 8)%w in sourceBase<=w2n tab ->aligned 3 nodes ->0<w2n pos ->Yr7 s r pos frontier live tag(i::rest)root ->YAQ tab order cap key size ->w2n key+size<=dimword 64 ->mapped s ->Ya s(strlit "t")tab ->FLOOKUP(locals s)(strlit "value")=Some(Val value) ->Ya s(strlit "key")key ->Ya s(strlit "klen")(n2w size) ->Ylf size ->Ya s(strlit "leaf")leaf ->live leaf ->tag leaf=bits ->eval s Ypd=Some(ValWord(stored leaf)) ->lookup_path(YuD s nodes key tag)(fun j=>j=n2w 0 \/tag j=bits)root leaf ->evaluate(Yr0,s)=(Some(panSem.Return ret),t) ->forall base bytes cell,YoF base bytes tab(array_keys a)nodes order cap(table_stride r) ->YA base bytes cell ->memory t cell=memory s cell.
Proof.
intros a nodes tab size order cap stored bits Low Al Pos Row Above SR M T V Key Len Width Leaf Live Tag A Path Run.
destruct(YbbK s t(stored leaf)key size ret M Key A Len Width Run)as[(f&w&fin&Ne&Up&Frame)|(f&g&d&fin&side&Small&Side&Opp&Earlier&New&Frame)].
- lazymatch type of Up with evaluate(_,?st)=_=>set(pre:=st)in Up end.
assert(Ru:Yr7 pre r pos frontier live tag(i::rest)root)by(exact(YKK s pre _ _ _ _ _ _ _ eq_refl eq_refl eq_refl Row)).
assert(Tu:Ya pre(strlit "t")tab)by(unfold pre,Ya;cbn[set_clock set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact T).
assert(Iu:Ya pre(strlit "leaf")leaf)by(unfold pre,Ya;cbn[set_clock set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact Leaf).
assert(Vu:eval pre(Var Local(strlit "value"))=Some(Val value))by(unfold pre;cbn[eval set_clock set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact V).
pose proof(proj2(Yd4q pre fin r pos frontier live tag(i::rest)root leaf value ret Ru Live ltac:(rewrite<-word_mul_n2w;exact Tag)Tu Iu Vu Up))as Writes.
intros base bytes cell(HT&KS&NS&OS)Own.
rewrite(f_equal(@memory 64 F)Frame:memory t=memory fin);apply Writes.
intros(b&len&Seg&At);unfold YA in At,Own;unfold YU in HT,KS,NS,OS.
destruct Seg as[(-> & ->)|[(-> & ->)|[(-> & ->)|(-> & ->)]]];unfold tab,nodes,order,cap,a in*;lia.
- lazymatch type of New with evaluate(_,?st)=_=>set(pre:=st)in New end.
assert(Ru:Yr7 pre r pos frontier live tag(i::rest)root)by(exact(YKK s pre _ _ _ _ _ _ _ eq_refl eq_refl eq_refl Row)).
assert(Cut:w2n d<w2n bits)by(unfold bits;rewrite word_mul_n2w,w2n_n2w,N.mod_small;[exact Small|destruct Width as[[->|[->|[->| ->]]]| ->];reflexivity]).
assert(Tu:Ya pre(strlit "t")tab)by(unfold pre,Ya;cbn[set_clock set_var set_locals locals];rewrite !FLOOKUP_UPDATE;exact T).
assert(Ku:Ya pre(strlit "key")key)by(unfold pre,Ya;cbn[set_clock set_var set_locals locals];rewrite !FLOOKUP_UPDATE;exact Key).
assert(Vu:FLOOKUP(locals pre)(strlit "value")=Some(Val value))by(unfold pre;cbn[set_clock set_var set_locals locals];rewrite !FLOOKUP_UPDATE;exact V).
assert(Du:Ya pre(strlit "d")d)by apply YaT.
intros base bytes cell Apart Own;rewrite(f_equal(@memory 64 F)Frame:memory t=memory fin).
exact(Yd50 pre fin r pos frontier live tag i rest root d value key side leaf ret Low Al Pos Ru Above SR M Tu Du Vu Ku Cut Tag Side Opp Earlier Path New base bytes cell Apart Own).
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
Import QT QU QN Qax QQ Qib Qgx.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QhS Qa1 QN QT Qr7 Qa6 Qbc Qao Qbb Qgv QeL QaK QdP.
Import Q6y.
Import alignment.
Import Parameters.
Import Q8m QaBZ QmD QNL QQd Qab QaC9 QUO QrI QxM QeL Q7O Qd0 QNX QFn Qau Qa7 Qabd Qar.
Theorem Yd52 {F}(s t:state 64 F)r pos frontier live tag i rest root value key ret:let a:=table_arrays_at r in let nodes:=array_nodes a in let tab:=Yq r in let size:=Yav r in let order:=array_order a in let cap:=Yc9 a in let keys:=array_keys a in let stride:=table_stride r in let stored:=fun j=>slot_address keys j stride in sourceBase<=w2n tab ->aligned 3 nodes ->0<w2n pos ->Yr7 s r pos frontier live tag(i::rest)root ->YAQ tab order cap key size ->w2n key+size<=dimword 64 ->mapped s ->Ya s(strlit "t")tab ->FLOOKUP(locals s)(strlit "value")=Some(Val value) ->Ya s(strlit "key")key ->Ylf size ->evaluate(Yh guestFn_htab_set,s)=(Some(panSem.Return ret),t) ->forall base bytes cell,YoF base bytes tab keys nodes order cap stride ->YA base bytes cell ->memory t cell=memory s cell.
Proof.
intros a nodes tab size order cap keys stride stored Low Al Pos Row Above SR M T V K Width Run.
pose proof Row as(Lay&Head&Pool&Bal&Nx&Before& (Index&_) &Parts&Prefix).
pose proof Index as(R&_&Len&_&Ns&_&Root& (Tree&Top&_) &_).
pose proof Lay as(_&_&_&_&_&_&Str&Ks&_).
destruct(returned_decl _ _ _ _ _ _ _ Run)as(len&last1&Read&R1& ->).
change(eval s(YeX 0)=Some len)in Read;rewrite(Ydv _ _ _ _ T(proj1 Len) (proj2 Len))in Read;injection Read as<-.
destruct(returned_decl _ _ _ _ _ _ _ R1)as(str&last2&ReadS&R2& ->).
assert(T1:Ya(set_var(strlit "klen")(ValWord(n2w size))s)(strlit "t")tab)by(apply Yat;[discriminate|exact T]).
change(eval(set_var(strlit "klen")(ValWord(n2w size))s)(YeX 8)=Some str)in ReadS.
rewrite(Ydv _ _ _ _ T1(proj1 Str)(proj2 Str))in ReadS;injection ReadS as<-.
lazymatch type of R2 with evaluate(_,?st)=_=>set(before:=st)in*end.
assert(Tb:Ya before(strlit "t")tab)by(unfold before,Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;exact T).
destruct(Ybd _ _ _ _ _ _ _ _ R2)as(vs&b&ls&rt&val&z&u&A&L&Call&Tail& ->);clear Run R1 R2.
assert(Kb:Ya before(strlit "key")key)by(unfold before,Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;exact K).
cbn[extra.OPT_MMAP eval]in A;rewrite Tb,Kb in A;injection A as<-.
assert(Fn:FLOOKUP Yi(strlit "htab_find_leaf")=Some([(strlit "t",One);(strlit "key",One)],(Yh guestFn_htab_find_leaf,One)))by(vm_compute;reflexivity).
unfold lookup_code in L;change(code before)with(code s)in L;rewrite(proj1 M),Fn in L;destruct(_&&_)%bool in L;[|discriminate L].
injection L as B LS RT;subst b ls rt.
lazymatch type of Call with evaluate(_,?st)=_=>set(entry:=st)in*end.
destruct(YbbS entry z tab(n2w size)nodes root live tag key val eq_refl eq_refl Len Ns Root Tree Top Call)as(leaf& -> &Valid&Path).
destruct(YbXM entry z tab(n2w size)nodes root live tag _ eq_refl Len Ns Root Tree Top Call)as(other&Eq&_&Terminal);injection Eq as<-.
assert(NZ:leaf<>n2w 0)by(intro Eq;pose proof(Before leaf Valid)as B;rewrite Eq in B;change(0<0<w2n frontier)in B;lia).
destruct Terminal as[Zero|Tag];[contradiction|].
pose proof(YzD entry z _(proj1 M)Call)as Frame.
destruct(returned_decl _ _ _ _ _ _ _ Tail)as(keyptr&last&KR&End& ->).
lazymatch type of KR with eval ?q _=_=>set(lookup_end:=q)in*end.
assert(Tl:Ya lookup_end(strlit "t")tab)by(unfold lookup_end,before,Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;exact T).
assert(KSlot:Yao lookup_end tab 32 keys)by(change(Yao(Yl z)tab 32 keys);rewrite Frame;exact Ks).
change(eval lookup_end(YeX 32)=Some keyptr)in KR;rewrite(Ydv _ _ _ _ Tl(proj1 KSlot)(proj2 KSlot))in KR;injection KR as<-.
lazymatch type of End with evaluate(_,?st)=_=>set(st0:=st)in*end.
assert(F0:Yl st0=Yl s)by exact Frame.
assert(L:Ya st0(strlit "leaf")leaf)by(unfold st0,lookup_end,Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;reflexivity).
change(evaluate(Seq(If Ynf Ysx panLang.Skip)Yr0,st0)=(Some(panSem.Return ret),last))in End.
rewrite evaluate_eqn in End;cbn[evaluate_body]in End;rewrite fix_clock_evaluate,(evaluate_eqn(If _ _ _))in End;cbn[evaluate_body]in End.
assert(Z:eval st0 Ynf=Some(ValWord(n2w 0))).
{ cbn[Ynf eval];rewrite L;cbn[ValWord word_cmp];destruct(bool_decide(leaf=n2w 0))eqn:Q;[apply bool_decide_spec in Q;contradiction|reflexivity]. }
rewrite Z in End;change(negb(bool_decide((n2w 0:word 64)=n2w 0)))with false in End.
rewrite(evaluate_eqn panLang.Skip)in End;cbn[evaluate_body]in End.
assert(Adr:eval st0 Ypd=Some(ValWord(stored leaf))).
{ unfold Ypd,st0,lookup_end,before;cbn[eval extra.OPT_MMAP set_var set_locals locals];rewrite !FLOOKUP_UPDATE.
change(Some(ValWord(keys+(leaf*n2w stride+n2w 0))%w)=Some(ValWord(slot_address keys leaf stride))).
unfold slot_address,byte_offset;rewrite(proj1 WORD_ADD_0),<-(n2w_w2n leaf)at 1;rewrite word_mul_n2w;reflexivity. }
intros base bytes cell Apart Own;change(memory last cell=memory s cell);rewrite<-(f_equal(@memory 64 F)F0:memory st0=memory s).
refine(Yd51 st0 last r pos frontier live tag i rest root value key leaf ret _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ base bytes cell Apart Own).
- exact Low.
- exact Al.
- exact Pos.
- apply(YKK s st0);[exact(f_equal(@memory 64 F)F0)|exact(f_equal(@memaddrs 64 F)F0)|exact(f_equal(@be 64 F)F0)|exact Row].
- exact Above.
- exact SR.
- exact(YI _ entry _ _ Call M).
- unfold st0,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact Tl.
- unfold st0,lookup_end,before;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;exact V.
- unfold st0,lookup_end,before,Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;exact K.
- unfold st0,lookup_end,before,Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;reflexivity.
- exact Width.
- exact L.
- exact Valid.
- exact Tag.
- exact Adr.
- change(lookup_path(YuD(Yl st0)nodes key tag)(fun j=>j=n2w 0 \/tag j=(n2w size*n2w 8)%w)root leaf);rewrite F0;exact Path.
- exact End.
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
Import QT QU QN Qax QQ QZ Qam.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QhS Qaa QaH Qa1 Qam QN QT Qa6 Qbc QaZ Qao Qbb Qgv Qem QeL QaK QdG QxM Qdg QrI Qab QBI Qme Qar QaDb QFU.
Lemma Yd53 {F} (s t:state 64 F)tab idx size stride keys nodes order pos cap value ret:mapped s ->Ya s(strlit "t")tab ->FLOOKUP(locals s)(strlit "value")=Some(Val value) ->Ydt s tab(n2w 0)idx cap stride ->w2n idx<=cap ->w2n pos<cap ->YdT s tab keys nodes order pos size stride cap ->evaluate(Ysx,s)=(Some(panSem.Return ret),t) ->forall base bytes cell,YoF base bytes tab keys nodes order cap stride ->YA base bytes cell ->memory t cell=memory s cell.
Proof.
intros M T V Head Ix Bound Layout Run.
destruct(Ybd _ _ _ _ _ _ _ _ Run)as(vs&b&ls&rt&val&z&u&A&L&Call&Tail& ->).
cbn[extra.OPT_MMAP eval]in A;rewrite T,V in A;destruct(FLOOKUP(locals s)(strlit "key"));[injection A as<-|discriminate].
assert(Fn:FLOOKUP Yi(strlit "htab_new_leaf")=Some([(strlit "t",One);(strlit "key",One);(strlit "value",One)],(Yh guestFn_htab_new_leaf,One)))by(vm_compute;reflexivity).
unfold lookup_code in L.
rewrite(proj1 M),Fn in L.
destruct(_&&_)%bool in L;[|discriminate L].
injection L as B LS RT;subst b ls rt.
lazymatch type of Call with evaluate(_,?st)=_=>set(entry:=st)in*end.
destruct(Y7D entry z tab idx size stride keys nodes order pos cap value val M eq_refl eq_refl Head Ix Bound Layout Call)as(Id&G&H&Lay).
subst val;lazymatch type of Tail with evaluate(_,?st)=_=>set(pre:=st)in*end.
assert(Tp:Ya pre(strlit "t")tab)by(apply Yat;[discriminate|exact T]).
destruct(YcY _ _ _ _ _ _ Tail)as(post&Put&End).
destruct(YbS pre post _(Var Local(strlit "nl"))_ _(Ybh pre _ _(n2w 56)Tp) (YaT _ _ _)Put)as(_&_&Else).
rewrite evaluate_eqn in End;cbn[evaluate_body eval]in End;destruct(_<=?_)in End;[injection End as<- <-|discriminate].
intros base bytes cell(HT&KS&NS&OS) (Lo&Hi).
unfold YU in HT,KS,NS,OS;pose proof Layout as((HR&NR&OR) &KL&KR&Pos&Width&_).
assert(Header:forall off,off<88 ->cell<>(tab+n2w off)%w).
{ intros off Small Eq;apply(f_equal w2n)in Eq;rewrite Yo in Eq by(pose proof(w2n_lt nodes);lia);lia. }
change(memory post cell=memory s cell);rewrite Else by(apply Header;lia).
apply(YbjP entry z tab idx size stride keys nodes order pos cap value _ M eq_refl eq_refl Head Ix Bound Layout Call cell).
- destruct KS as[K|K];[left;lia|right];pose proof(N.mul_le_mono_r _ _ stride Ix);rewrite N.mul_add_distr_r,N.mul_1_l in K;lia.
- apply(Ybjh tab nodes order cap idx cell(proj1 Layout)Ix);unfold Ywp;lia.
- intro Eq;apply(f_equal w2n)in Eq;rewrite(YOq order pos cap OR Pos)in Eq;lia.
- apply Header;lia.
- apply Header;lia.
Qed.
Theorem Yd54 {F} (s t:state 64 F)tab idx size stride keys nodes order pos cap value ret:mapped s ->Ya s(strlit "t")tab ->FLOOKUP(locals s)(strlit "value")=Some(Val value) ->Yej s tab ->Ydt s tab(n2w 0)idx cap stride ->w2n idx<=cap ->w2n pos<cap ->YdT s tab keys nodes order pos size stride cap ->evaluate(Yh guestFn_htab_set,s)=(Some(panSem.Return ret),t) ->forall base bytes cell,YoF base bytes tab keys nodes order cap stride ->YA base bytes cell ->memory t cell=memory s cell.
Proof.
intros M T V Empty Head Ix Bound Layout Run.
destruct(returned_decl _ _ _ _ _ _ _ Run)as(len&last1&_&R1& ->).
destruct(returned_decl _ _ _ _ _ _ _ R1)as(str&last2&_&R2& ->).
lazymatch type of R2 with evaluate(_,?st)=_=>set(before:=st)in*end.
assert(Tb:Ya before(strlit "t")tab)by(unfold before,Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;exact T).
destruct(Ybd _ _ _ _ _ _ _ _ R2)as(vs&b&ls&rt&val&z&u&A&L&Call&Tail& ->);clear Run R1 R2.
cbn[extra.OPT_MMAP eval]in A;rewrite Tb in A;destruct(FLOOKUP(locals before)(strlit "key"));[injection A as<-|discriminate A].
assert(Fn:FLOOKUP Yi(strlit "htab_find_leaf")=Some([(strlit "t",One);(strlit "key",One)],(Yh guestFn_htab_find_leaf,One)))by(vm_compute;reflexivity).
unfold lookup_code in L;change(code before)with(code s)in L;rewrite(proj1 M),Fn in L;destruct(_&&_)%bool in L;[|discriminate L].
injection L as B LS RT;subst b ls rt.
lazymatch type of Call with evaluate(_,?st)=_=>set(entry:=st)in*end.
pose proof(YaZI entry z tab val eq_refl Empty Call)as ->.
pose proof(YzD entry z _(proj1 M)Call)as Frame.
assert(Mem:memory z=memory s)by exact(f_equal(@memory 64 F)Frame).
assert(Gl:globals z=globals s)by exact(f_equal(@globals 64 F)Frame).
pose proof(proj1(evaluate_invariants _ _ _ _ Call))as Dom;change(memaddrs z=memaddrs s)in Dom.
destruct(returned_decl _ _ _ _ _ _ _ Tail)as(kptr&fin&_&Branch& ->).
lazymatch type of Branch with evaluate(_,?st)=_=>set(st0:=st)in*end.
assert(T0:Ya st0(strlit "t")tab)by(unfold st0,Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;exact Tb).
assert(V0:FLOOKUP(locals st0)(strlit "value")=Some(Val value))by(unfold st0,before;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;exact V).
assert(Zero:Ya st0(strlit "leaf") (n2w 0))by(unfold st0,Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;reflexivity).
assert(G:eval st0 Ynf=Some(ValWord(n2w 1)))by(cbn[Ynf eval];rewrite Zero;reflexivity).
lazymatch type of Branch with evaluate(Seq _ ?other,_) =_=>change(evaluate(Seq(If Ynf Ysx panLang.Skip)other,st0)=(Some(panSem.Return ret),fin))in Branch end.
rewrite evaluate_eqn in Branch;cbn[evaluate_body]in Branch;rewrite fix_clock_evaluate,(evaluate_eqn(If _ _ _))in Branch;cbn[evaluate_body]in Branch;rewrite G in Branch.
change(negb(bool_decide((n2w 1:word 64)=n2w 0)))with true in Branch.
destruct(evaluate(Ysx,st0))as[[r|]finish]eqn:R;[injection Branch as -> ->|exact(False_ind _(YaaM st0 finish R))].
assert(Head0:Ydt st0 tab(n2w 0)idx cap stride)by(unfold Ydt,Yj;change(memaddrs st0)with(memaddrs z);change(memory st0)with(memory z);rewrite Dom,Mem;exact Head).
assert(Layout0:YdT st0 tab keys nodes order pos size stride cap)by(change(YdT z tab keys nodes order pos size stride cap);unfold YdT,Yao,Yj;rewrite Dom,Mem;exact Layout).
intros base bytes cell Apart Within;change(memory fin cell=memory s cell);rewrite<-Mem.
exact(Yd53 st0 fin tab idx size stride keys nodes order pos cap value ret(YI _ entry _ _ Call M)T0 V0 Head0 Ix Bound Layout0 R base bytes cell Apart Within).
Qed.
End Qabf.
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
Import QT QU QN Qax QQ Qam.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QhS Qaa QaH Qam QN QT Qa6 Qbc QaZ Qao Qbb Qgv Qem QeL QdG Qab QCU.
Import Parameters.
Import Qv6 Qa7.
Import alignment.
Import Qau QXi Qha Qme Qv6 Q0B QYa QabO QFU Qar.
Theorem Yd55 {F}(s t:state 64 F)r next i rest value ret:let a:=table_arrays_at r in let tab:=Yq r in let ks:=array_keys a in let ns:=array_nodes a in let ord:=array_order a in let size:=Yav r in let stride:=table_stride r in let cap:=Yc9 a in sourceBase<=w2n tab ->aligned 3 ns ->YdT s tab ks ns ord(n2w 0)size stride cap ->Ydt s tab i next cap stride ->YvZ s tab ns next(fun _=>False)(i::rest) ->Yuu(n2w 0)next(i::rest) ->w2n next<=cap ->mapped s ->Ya s(strlit "t")tab ->FLOOKUP(locals s)(strlit "value")=Some(Val value) ->evaluate(Ysx,s)=(Some(panSem.Return ret),t) ->forall base bytes cell,YoF base bytes tab ks ns ord cap stride ->YA base bytes cell ->memory t cell=memory s cell.
Proof.
intros a tab ks ns ord size stride cap Low Align Layout Head Pool Bal Max M T V Run.
pose proof Pool as(_&_&All&_);inversion All as[|? ? [Inside _]TailFree];subst.
destruct(Ybd _ _ _ _ _ _ _ _ Run)as(vs&b&ls&rt&val&z&u&A&L&Call&Tail& ->).
cbn[extra.OPT_MMAP eval]in A;rewrite T,V in A;destruct(FLOOKUP(locals s)(strlit "key"));[injection A as<-|discriminate].
assert(Fn:FLOOKUP Yi(strlit "htab_new_leaf")=Some([(strlit "t",One);(strlit "key",One);(strlit "value",One)],(Yh guestFn_htab_new_leaf,One)))by(vm_compute;reflexivity).
unfold lookup_code in L.
rewrite(proj1 M),Fn in L.
destruct(_&&_)%bool in L;[|discriminate L].
injection L as B LS RT;subst b ls rt.
lazymatch type of Call with evaluate(_,?st)=_=>set(entry:=st)in*end.
assert(PoolEn:YvZ entry tab ns next(fun _=>False)(i::rest))by(exact(Yd3n s entry _ _ _ _ _ eq_refl eq_refl Pool)).
destruct(Yd3x entry z r next i rest value val Low Align Layout Head PoolEn Bal Max M eq_refl eq_refl Call)as(Id&G&Lay&H&New&B&Tag&Cell&Back&Parent).
subst val;lazymatch type of Tail with evaluate(_,?st)=_=>set(pre:=st)in*end.
assert(Tp:Ya pre(strlit "t")tab)by(apply Yat;[discriminate|exact T]).
destruct(YcY _ _ _ _ _ _ Tail)as(post&Put&End).
destruct(YbS pre post _(Var Local(strlit "nl"))_ _(Ybh pre _ _(n2w 56)Tp) (YaT _ _ _)Put)as(_&_&Else).
rewrite evaluate_eqn in End;cbn[evaluate_body eval]in End;destruct(_<=?_)in End;[injection End as<- <-|discriminate].
intros base bytes cell(HT&KS&NS&OS) (Lo&Hi).
unfold YU in HT,KS,NS,OS;pose proof Layout as((HR&NR&OR) &KL&KR&Pos&Width&_).
assert(Header:forall off,off<88 ->cell<>(tab+n2w off)%w).
{ intros off Small Eq;apply(f_equal w2n)in Eq;rewrite Yo in Eq by(pose proof(w2n_lt ns);lia);lia. }
change(memory post cell=memory s cell);rewrite Else by(apply Header;lia).
assert(Nz:i<>n2w 0)by(intro E;rewrite E in Inside;change(0<0<w2n next)in Inside;lia).
apply(Yd4Z entry z tab i next size stride ks ns ord(n2w 0)cap value _ M eq_refl eq_refl Head Nz ltac:(lia)ltac:(change(0<cap);lia)Layout Call cell).
- destruct KS as[K|K];[left;lia|right];assert(Bd:w2n i*stride<=cap*stride)by(apply N.mul_le_mono_r;lia).
rewrite N.mul_add_distr_r,N.mul_1_l in K;lia.
- apply(Ybjh tab ns ord cap i cell(proj1 Layout)ltac:(lia));unfold Ywp;lia.
- intro Eq;apply(f_equal w2n)in Eq;rewrite(YOq ord(n2w 0)cap OR(N.le_0_l _))in Eq;change(w2n(n2w 0:word 64))with 0 in Eq;lia.
- apply Header;lia.
- apply Header;lia.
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
Import QT QU QN Qax QQ QZ.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QhS Qa1 QN QT Qa6 Qao Qbb Qgv Qem QeL QaK QdG QxM Qdg QrI Qab QCU.
Import Parameters.
Import Qv6 Qa7.
Import alignment.
Import Qau QXi Qha Qv6 QYa Qdg Qabg Qar.
Theorem Yd56 {F}(s t:state 64 F)r next i rest value ret:let a:=table_arrays_at r in let tab:=Yq r in let ks:=array_keys a in let ns:=array_nodes a in let ord:=array_order a in let size:=Yav r in let stride:=table_stride r in let cap:=Yc9 a in sourceBase<=w2n tab ->aligned 3 ns ->YdT s tab ks ns ord(n2w 0)size stride cap ->Ydt s tab i next cap stride ->YvZ s tab ns next(fun _=>False)(i::rest) ->Yuu(n2w 0)next(i::rest) ->w2n next<=cap ->mapped s ->Ya s(strlit "t")tab ->FLOOKUP(locals s)(strlit "value")=Some(Val value) ->Yej s tab ->evaluate(Yh guestFn_htab_set,s)=(Some(panSem.Return ret),t) ->forall base bytes cell,YoF base bytes tab ks ns ord cap stride ->YA base bytes cell ->memory t cell=memory s cell.
Proof.
intros a tab ks ns ord size stride cap Low Align Layout Head Pool Bal Max M T V Empty Run.
destruct(returned_decl _ _ _ _ _ _ _ Run)as(len&last1&_&R1& ->).
destruct(returned_decl _ _ _ _ _ _ _ R1)as(str&last2&_&R2& ->).
lazymatch type of R2 with evaluate(_,?st)=_=>set(before:=st)in*end.
assert(Tb:Ya before(strlit "t")tab)by(unfold before,Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;exact T).
destruct(Ybd _ _ _ _ _ _ _ _ R2)as(vs&b&ls&rt&val&z&u&A&L&Call&Tail& ->);clear Run R1 R2.
cbn[extra.OPT_MMAP eval]in A;rewrite Tb in A;destruct(FLOOKUP(locals before)(strlit "key"));[injection A as<-|discriminate A].
assert(Fn:FLOOKUP Yi(strlit "htab_find_leaf")=Some([(strlit "t",One);(strlit "key",One)],(Yh guestFn_htab_find_leaf,One)))by(vm_compute;reflexivity).
unfold lookup_code in L;change(code before)with(code s)in L;rewrite(proj1 M),Fn in L;destruct(_&&_)%bool in L;[|discriminate L].
injection L as B LS RT;subst b ls rt.
lazymatch type of Call with evaluate(_,?st)=_=>set(entry:=st)in*end.
pose proof(YaZI entry z tab val eq_refl Empty Call)as ->.
pose proof(YzD entry z _(proj1 M)Call)as Frame.
assert(Mem:memory z=memory s)by exact(f_equal(@memory 64 F)Frame).
assert(Gl:globals z=globals s)by exact(f_equal(@globals 64 F)Frame).
pose proof(proj1(evaluate_invariants _ _ _ _ Call))as Dom;change(memaddrs z=memaddrs s)in Dom.
destruct(returned_decl _ _ _ _ _ _ _ Tail)as(kptr&fin&_&Branch& ->).
lazymatch type of Branch with evaluate(_,?st)=_=>set(st0:=st)in*end.
assert(T0:Ya st0(strlit "t")tab)by(unfold st0,Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;exact Tb).
assert(V0:FLOOKUP(locals st0)(strlit "value")=Some(Val value))by(unfold st0,before;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;exact V).
assert(Zero:Ya st0(strlit "leaf") (n2w 0))by(unfold st0,Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;reflexivity).
assert(G:eval st0 Ynf=Some(ValWord(n2w 1)))by(cbn[Ynf eval];rewrite Zero;reflexivity).
lazymatch type of Branch with evaluate(Seq _ ?other,_) =_=>change(evaluate(Seq(If Ynf Ysx panLang.Skip)other,st0)=(Some(panSem.Return ret),fin))in Branch end.
rewrite evaluate_eqn in Branch;cbn[evaluate_body]in Branch;rewrite fix_clock_evaluate,(evaluate_eqn(If _ _ _))in Branch;cbn[evaluate_body]in Branch;rewrite G in Branch.
change(negb(bool_decide((n2w 1:word 64)=n2w 0)))with true in Branch.
destruct(evaluate(Ysx,st0))as[[res|]finish]eqn:R;[injection Branch as -> ->|exact(False_ind _(YaaM st0 finish R))].
assert(Head0:Ydt st0 tab i next cap stride)by(unfold Ydt,Yj;change(memaddrs st0)with(memaddrs z);change(memory st0)with(memory z);rewrite Dom,Mem;exact Head).
assert(Layout0:YdT st0 tab ks ns ord(n2w 0)size stride cap)by(change(YdT z tab ks ns ord(n2w 0)size stride cap);unfold YdT,Yao,Yj;rewrite Dom,Mem;exact Layout).
assert(Pool0:YvZ st0 tab ns next(fun _=>False)(i::rest))by(exact(Yd3n s st0 _ _ _ _ _ Mem Dom Pool)).
intros base bytes cell Away In;change(memory fin cell=memory s cell);rewrite<-Mem.
exact(Yd55 st0 fin r next i rest value ret Low Align Layout0 Head0 Pool0 Bal Max(YI _ entry _ _ Call M)T0 V0 R base bytes cell Away In).
Qed.
End Qabh.
Module QXF.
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
Import QT QU QN QQ.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QhS QN QT Qa6 Qao Qbb Qgv Qdg Qab QCU.
Import Parameters.
Import Qv6 Qa7.
Import alignment.
Import Qau QaL QXi Qha Qv6 Qdg Qabf Qabh Qar.
Theorem Yd57 {F}(s t:state 64 F)hp r value ret:Ybj s hp r ->Yej s(Yq r) ->mapped s ->Ya s(strlit "t")(Yq r) ->FLOOKUP(locals s)(strlit "value")=Some(Val value) ->evaluate(Yh guestFn_htab_set,s)=(Some(panSem.Return ret),t) ->forall base bytes cell,let a:=table_arrays_at r in YoF base bytes(Yq r)(array_keys a)(array_nodes a)(array_order a)(Yc9 a)(table_stride r) ->YA base bytes cell ->memory t cell=memory s cell.
Proof.
intros(Base&Width&Wide&Min&Ak&An&Ao&End&pos&next&live&slots&Lay&Head&Pool&Bal&Nx&Bound&Shape)Empty M T V Run.
assert(Zero:pos=n2w 0).
{ destruct Shape as[(Z&_)|(_&root&tag&Index&_)];[exact Z|].
destruct Index as(_&_&_&_&_&_& (_&Root) & (_&Top&_) &_);unfold Yej in Empty;rewrite Empty in Root;injection Root as Eq;pose proof(Bound _ Top)as B;rewrite<-Eq in B;change(0<0<w2n next)in B;lia. }
subst pos.
intros base bytes cell a Apart Within;destruct slots as[|i rest].
- assert(E:next=n2w 1)by(unfold Yuu in Bal;change(w2n next=1)in Bal;rewrite<-(n2w_w2n next),Bal;reflexivity);subst next.
exact(Yd54 s t(Yq r)(n2w 1)(Yav r)(table_stride r)(array_keys a)(array_nodes a)(array_order a)(n2w 0)(Yc9 a)value ret M T V Empty Head(proj2 Nx)ltac:(change(0<Yc9 a);unfold a;lia)Lay Run base bytes cell Apart Within).
- assert(Pool':YvZ s(Yq r)(array_nodes(table_arrays_at r))next(fun _=>False)(i::rest)).
{ destruct Pool as(H&U&A&Links);split;[exact H|split;[exact U|split;[|exact Links]]].
eapply Forall_impl;[|exact A];intros j[B _];split;[exact B|tauto]. }
exact(Yd56 s t r next i rest value ret Base An Lay Head Pool' Bal(proj2 Nx)M T V Empty Run base bytes cell Apart Within).
Qed.
End QXF.
Module Q1t.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ QaN Qc4 ProtectedGlobal.
Open Scope N_scope.
Import Parameters.
Import QaX.
Import SourceSemantics.
Import QaT.
Local Opaque guestAst Yi.
Import lemmas.
Import QgU QbX Qab Qau Qfq Qa7 Qar.
Import alignment.
Import QaL Qoq Qgg QaP.
Theorem Yd58 {F}(s t:state 64 F)hp owns prefix r suffix:let members:=prefix++r::suffix in Ydc s hp owns members ->List.NoDup(map Yq members) ->memaddrs t=memaddrs s ->be t=be s ->(forall b n a,YoF b n(Yq r)(array_keys(table_arrays_at r))(array_nodes(table_arrays_at r))(array_order(table_arrays_at r))(Yc9(table_arrays_at r))(table_stride r) ->YA b n a ->memory t a=memory s a) ->YYM t hp(Yq r)(Yav r)(table_stride r)(table_arrays_at r) ->Ydc t hp owns members/\ forall b n a,owns b n ->YA b n a ->memory t a=memory s a.
Proof.
intros members(Items&Pairs)Unique Dom Byte Writes New.
assert(R:List.In r members)by(unfold members;apply in_or_app;right;left;reflexivity).
split.
- split;[|exact Pairs];intros q Q;destruct(Items q Q)as((Base&Width&Wide&Rep) &Apart);split;[|exact Apart].
split;[exact Base|split;[exact Width|split;[exact Wide|]]].
destruct(classical_dec(q=r))as[->|Other];[exact New|].
assert(InRest:List.In q(prefix++suffix)).
{ unfold members in Q;apply in_app_or in Q as[Left|[Eq|Right]];apply in_or_app;auto;congruence. }
assert(Diff:Yq r<>Yq q).
{ intro Eq;unfold members in Unique;rewrite map_app in Unique;cbn[map]in Unique.
apply(List.NoDup_remove_2(map Yq prefix)(map Yq suffix)(Yq r)Unique);rewrite<-map_app,Eq;apply in_map;exact InRest. }
apply(Yl6 s t hp hp _ _ _(table_lanes q)_ Rep(N.le_refl _)Width eq_refl Dom Byte).
intros b n a Seg Cell;apply(Writes b n a);[exact(proj1(YfH _ _)(Pairs r q R Q Diff)b n Seg)|exact Cell].
- intros b n a O Cell;apply(Writes b n a);[exact(proj1(YfH _ _)(proj2(Items r R))b n O)|exact Cell].
Qed.
End Q1t.
Module Qabi.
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
Import QT QU QN QQ.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QhS QN QT Qr7 Qa6 Qao Qbb Qgv QyN QdP.
Import Q6y Q3B Q3s.
Import alignment.
Import Parameters.
Import QaBc Q8m QmP QaBZ QAh Qab QaBg QmD.
Import alignment.
Import Parameters.
Import QNX QabE QFn Qau Qa7 Qabb Qar.
Theorem Yd59 {F}(s t:state 64 F)r pos frontier live tag i rest root d value key side leaf ret:let a:=table_arrays_at r in let ns:=array_nodes a in let tab:=Yq r in let size:=Yav r in let ord:=array_order a in let cap:=Yc9 a in let ni:=YTb frontier rest in let bits:=(n2w size*n2w 8)%w in let stored:=fun j=>slot_address(array_keys a)j(table_stride r)in sourceBase<=w2n tab ->aligned 3 ns ->0<w2n pos ->Yr7 s r pos frontier live tag(i::rest)root ->mapped s ->Ya s(strlit "t")tab ->Ya s(strlit "d")d ->FLOOKUP(locals s)(strlit "value")=Some(Val value) ->Ya s(strlit "key")key ->w2n d<w2n bits ->tag leaf=bits ->Yc5 s key d=Some side ->Yc5 s(stored leaf)d=Some(negb side) ->(forall q,w2n q<w2n d ->Yc5 s key q=Yc5 s(stored leaf)q) ->lookup_path(YuD s ns key tag)(fun j=>j=n2w 0 \/tag j=bits)root leaf ->evaluate(YFY Ykg,s)=(Some(panSem.Return ret),t) ->forall base bytes cell,YoF base bytes tab(array_keys a)ns ord cap(table_stride r) ->YA base bytes cell ->memory t cell=memory s cell.
Proof.
intros a ns tab size ord cap ni bits stored Low Al Pos Row M T D V Key Cut Leaf Query Opp Earlier Path Run.
pose proof Row as(Lay&Head&Pool&Bal&Nx&Before& (Index&_) &Parts&Prefix).
change(YLJ s ns live tag stored(n2w(size*8)))in Parts;change(YQR s ns live tag stored(n2w(size*8)))in Prefix;rewrite<-word_mul_n2w in Parts,Prefix;fold bits in Parts,Prefix.
pose proof Index as((Lo&NR&OR) &_&_&_& [ND NV] &_& [RD RV] & (Tree&Top&_) &_).
assert(NZ:forall j,live j ->j<>n2w 0)by(intros j L Eq;specialize(Before j L);rewrite Eq in Before;change(0<0<w2n frontier)in Before;lia).
destruct(YbaP s t Ykg ns root bits live tag d key stored leaf ret NZ Tree Top D Cut Key Leaf Parts ltac:(rewrite Query,Opp;destruct side;discriminate)Path(Ydv s tab 40 ns T ND NV)(Ydv s tab 56 root T RD RV)Run)as(u&fin& (n&p&I&L&P&Par&Strict&Located) &Fr&Loc&Tail&Final).
assert(Tu:Ya u(strlit "t")tab)by(unfold Ya;rewrite(Loc(strlit "t")eq_refl ltac:(discriminate)ltac:(discriminate)ltac:(discriminate));exact T).
assert(Du:Ya u(strlit "d")d)by(unfold Ya;rewrite(Loc(strlit "d")eq_refl ltac:(discriminate)ltac:(discriminate)ltac:(discriminate));exact D).
assert(Vu:FLOOKUP(locals u)(strlit "value")=Some(Val value))by(rewrite(Loc(strlit "value")eq_refl ltac:(discriminate)ltac:(discriminate)ltac:(discriminate));exact V).
assert(Ru:Yr7 u r pos frontier live tag(i::rest)root).
{ apply(YKK s u);[exact(f_equal(@memory 64 F)Fr)|exact(f_equal(@memaddrs 64 F)Fr)|exact(f_equal(@be 64 F)Fr)|exact Row]. }
assert(Ju:insertion_parent live tag(YlV u ns)root d p n)by(change(insertion_parent live tag(YlV(Yl u)ns)root d p n);rewrite Fr;exact Par).
assert(Mu:mapped u)by(change(mapped(Yl u));rewrite Fr;exact M).
intros base bytes cell Apart Own.
rewrite<-(f_equal(@memory 64 F)Final:memory fin=memory t).
transitivity(memory u cell);[exact(Yd4z u fin r pos frontier live tag i rest root n p d value ret Low Al Pos Ru L Ju Strict Mu Tu Du Vu I P Tail base bytes cell Apart Own)|].
now rewrite(f_equal(@memory 64 F)Fr:memory u=memory s).
Qed.
End Qabi.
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
Import QT QU QN QQ.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QhS QN QT Qa6 Qbc Qao Qbb Qgv QdP.
Import Q6y.
Import alignment.
Import Parameters.
Import Q8m QaBZ QmD QNL QQd Qab Qd0 QNX QabX QFn Qau Qa7 Qabi Qar.
Theorem Yd5A {F}(s t:state 64 F)r pos frontier live tag i rest root value key leaf ret:let a:=table_arrays_at r in let nodes:=array_nodes a in let tab:=Yq r in let size:=Yav r in let order:=array_order a in let cap:=Yc9 a in let stored:=fun j=>slot_address(array_keys a)j(table_stride r)in let bits:=(n2w size*n2w 8)%w in sourceBase<=w2n tab ->aligned 3 nodes ->0<w2n pos ->Yr7 s r pos frontier live tag(i::rest)root ->mapped s ->Ya s(strlit "t")tab ->FLOOKUP(locals s)(strlit "value")=Some(Val value) ->Ya s(strlit "key")key ->Ya s(strlit "klen")(n2w size) ->Ylf size ->Ya s(strlit "leaf")leaf ->live leaf ->tag leaf=bits ->eval s Ypd=Some(ValWord(stored leaf)) ->lookup_path(YuD s nodes key tag)(fun j=>j=n2w 0 \/tag j=bits)root leaf ->evaluate(Yr0,s)=(Some(panSem.Return ret),t) ->forall base bytes cell,YoF base bytes tab(array_keys a)nodes order cap(table_stride r) ->YA base bytes cell ->memory t cell=memory s cell.
Proof.
intros a nodes tab size order cap stored bits Low Al Pos Row M T V Key Len Width Leaf Live Tag A Path Run.
destruct(YbbK s t(stored leaf)key size ret M Key A Len Width Run)as[(f&w&fin&Ne&Up&Frame)|(f&g&d&fin&side&Small&Side&Opp&Earlier&New&Frame)].
- lazymatch type of Up with evaluate(_,?st)=_=>set(pre:=st)in Up end.
assert(Ru:Yr7 pre r pos frontier live tag(i::rest)root)by(exact(YKK s pre _ _ _ _ _ _ _ eq_refl eq_refl eq_refl Row)).
assert(Tu:Ya pre(strlit "t")tab)by(unfold pre,Ya;cbn[set_clock set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact T).
assert(Iu:Ya pre(strlit "leaf")leaf)by(unfold pre,Ya;cbn[set_clock set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact Leaf).
assert(Vu:eval pre(Var Local(strlit "value"))=Some(Val value))by(unfold pre;cbn[eval set_clock set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact V).
pose proof(proj2(Yd4q pre fin r pos frontier live tag(i::rest)root leaf value ret Ru Live ltac:(rewrite<-word_mul_n2w;exact Tag)Tu Iu Vu Up))as Writes.
intros base bytes cell(HT&KS&NS&OS)Own.
rewrite(f_equal(@memory 64 F)Frame:memory t=memory fin);apply Writes.
intros(b&len&Seg&At);unfold YA in At,Own;unfold YU in HT,KS,NS,OS.
destruct Seg as[(-> & ->)|[(-> & ->)|[(-> & ->)|(-> & ->)]]];unfold tab,nodes,order,cap,a in*;lia.
- lazymatch type of New with evaluate(_,?st)=_=>set(pre:=st)in New end.
assert(Ru:Yr7 pre r pos frontier live tag(i::rest)root)by(exact(YKK s pre _ _ _ _ _ _ _ eq_refl eq_refl eq_refl Row)).
assert(Cut:w2n d<w2n bits)by(unfold bits;rewrite word_mul_n2w,w2n_n2w,N.mod_small;[exact Small|destruct Width as[[->|[->|[->| ->]]]| ->];reflexivity]).
assert(Tu:Ya pre(strlit "t")tab)by(unfold pre,Ya;cbn[set_clock set_var set_locals locals];rewrite !FLOOKUP_UPDATE;exact T).
assert(Ku:Ya pre(strlit "key")key)by(unfold pre,Ya;cbn[set_clock set_var set_locals locals];rewrite !FLOOKUP_UPDATE;exact Key).
assert(Vu:FLOOKUP(locals pre)(strlit "value")=Some(Val value))by(unfold pre;cbn[set_clock set_var set_locals locals];rewrite !FLOOKUP_UPDATE;exact V).
assert(Du:Ya pre(strlit "d")d)by apply YaT.
intros base bytes cell Apart Own;rewrite(f_equal(@memory 64 F)Frame:memory t=memory fin).
exact(Yd59 pre fin r pos frontier live tag i rest root d value key side leaf ret Low Al Pos Ru M Tu Du Vu Ku Cut Tag Side Opp Earlier Path New base bytes cell Apart Own).
Qed.
End Qabj.
Module Qabk.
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
Import QT QU QN Qax QQ Qib.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QhS Qa1 QN QT Qr7 Qa6 Qbc Qao Qbb Qgv QeL QaK QdP.
Import Q6y.
Import alignment.
Import Parameters.
Import Q8m QaBZ QmD QNL QQd Qab QaC9 QUO QrI QxM QeL Q7O Qd0 QNX QFn Qau Qa7 Qabj Qar.
Theorem Yd5B {F}(s t:state 64 F)r pos frontier live tag i rest root value key ret:let a:=table_arrays_at r in let nodes:=array_nodes a in let tab:=Yq r in let size:=Yav r in let order:=array_order a in let cap:=Yc9 a in let keys:=array_keys a in let stride:=table_stride r in let stored:=fun j=>slot_address keys j stride in sourceBase<=w2n tab ->aligned 3 nodes ->0<w2n pos ->Yr7 s r pos frontier live tag(i::rest)root ->mapped s ->Ya s(strlit "t")tab ->FLOOKUP(locals s)(strlit "value")=Some(Val value) ->Ya s(strlit "key")key ->Ylf size ->evaluate(Yh guestFn_htab_set,s)=(Some(panSem.Return ret),t) ->forall base bytes cell,YoF base bytes tab keys nodes order cap stride ->YA base bytes cell ->memory t cell=memory s cell.
Proof.
intros a nodes tab size order cap keys stride stored Low Al Pos Row M T V K Width Run.
pose proof Row as(Lay&Head&Pool&Bal&Nx&Before& (Index&_) &Parts&Prefix).
pose proof Index as(R&_&Len&_&Ns&_&Root& (Tree&Top&_) &_).
pose proof Lay as(_&_&_&_&_&_&Str&Ks&_).
destruct(returned_decl _ _ _ _ _ _ _ Run)as(len&last1&Read&R1& ->).
change(eval s(YeX 0)=Some len)in Read;rewrite(Ydv _ _ _ _ T(proj1 Len) (proj2 Len))in Read;injection Read as<-.
destruct(returned_decl _ _ _ _ _ _ _ R1)as(str&last2&ReadS&R2& ->).
assert(T1:Ya(set_var(strlit "klen")(ValWord(n2w size))s)(strlit "t")tab)by(apply Yat;[discriminate|exact T]).
change(eval(set_var(strlit "klen")(ValWord(n2w size))s)(YeX 8)=Some str)in ReadS.
rewrite(Ydv _ _ _ _ T1(proj1 Str)(proj2 Str))in ReadS;injection ReadS as<-.
lazymatch type of R2 with evaluate(_,?st)=_=>set(before:=st)in*end.
assert(Tb:Ya before(strlit "t")tab)by(unfold before,Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;exact T).
destruct(Ybd _ _ _ _ _ _ _ _ R2)as(vs&b&ls&rt&val&z&u&A&L&Call&Tail& ->);clear Run R1 R2.
assert(Kb:Ya before(strlit "key")key)by(unfold before,Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;exact K).
cbn[extra.OPT_MMAP eval]in A;rewrite Tb,Kb in A;injection A as<-.
assert(Fn:FLOOKUP Yi(strlit "htab_find_leaf")=Some([(strlit "t",One);(strlit "key",One)],(Yh guestFn_htab_find_leaf,One)))by(vm_compute;reflexivity).
unfold lookup_code in L;change(code before)with(code s)in L;rewrite(proj1 M),Fn in L;destruct(_&&_)%bool in L;[|discriminate L].
injection L as B LS RT;subst b ls rt.
lazymatch type of Call with evaluate(_,?st)=_=>set(entry:=st)in*end.
destruct(YbbS entry z tab(n2w size)nodes root live tag key val eq_refl eq_refl Len Ns Root Tree Top Call)as(leaf& -> &Valid&Path).
destruct(YbXM entry z tab(n2w size)nodes root live tag _ eq_refl Len Ns Root Tree Top Call)as(other&Eq&_&Terminal);injection Eq as<-.
assert(NZ:leaf<>n2w 0)by(intro Eq;pose proof(Before leaf Valid)as B;rewrite Eq in B;change(0<0<w2n frontier)in B;lia).
destruct Terminal as[Zero|Tag];[contradiction|].
pose proof(YzD entry z _(proj1 M)Call)as Frame.
destruct(returned_decl _ _ _ _ _ _ _ Tail)as(keyptr&last&KR&End& ->).
lazymatch type of KR with eval ?q _=_=>set(lookup_end:=q)in*end.
assert(Tl:Ya lookup_end(strlit "t")tab)by(unfold lookup_end,before,Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;exact T).
assert(KSlot:Yao lookup_end tab 32 keys)by(change(Yao(Yl z)tab 32 keys);rewrite Frame;exact Ks).
change(eval lookup_end(YeX 32)=Some keyptr)in KR;rewrite(Ydv _ _ _ _ Tl(proj1 KSlot)(proj2 KSlot))in KR;injection KR as<-.
lazymatch type of End with evaluate(_,?st)=_=>set(st0:=st)in*end.
assert(F0:Yl st0=Yl s)by exact Frame.
assert(L:Ya st0(strlit "leaf")leaf)by(unfold st0,lookup_end,Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;reflexivity).
change(evaluate(Seq(If Ynf Ysx panLang.Skip)Yr0,st0)=(Some(panSem.Return ret),last))in End.
rewrite evaluate_eqn in End;cbn[evaluate_body]in End;rewrite fix_clock_evaluate,(evaluate_eqn(If _ _ _))in End;cbn[evaluate_body]in End.
assert(Z:eval st0 Ynf=Some(ValWord(n2w 0))).
{ cbn[Ynf eval];rewrite L;cbn[ValWord word_cmp];destruct(bool_decide(leaf=n2w 0))eqn:Q;[apply bool_decide_spec in Q;contradiction|reflexivity]. }
rewrite Z in End;change(negb(bool_decide((n2w 0:word 64)=n2w 0)))with false in End.
rewrite(evaluate_eqn panLang.Skip)in End;cbn[evaluate_body]in End.
assert(Adr:eval st0 Ypd=Some(ValWord(stored leaf))).
{ unfold Ypd,st0,lookup_end,before;cbn[eval extra.OPT_MMAP set_var set_locals locals];rewrite !FLOOKUP_UPDATE.
change(Some(ValWord(keys+(leaf*n2w stride+n2w 0))%w)=Some(ValWord(slot_address keys leaf stride))).
unfold slot_address,byte_offset;rewrite(proj1 WORD_ADD_0),<-(n2w_w2n leaf)at 1;rewrite word_mul_n2w;reflexivity. }
intros base bytes cell Apart Own;change(memory last cell=memory s cell);rewrite<-(f_equal(@memory 64 F)F0:memory st0=memory s).
refine(Yd5A st0 last r pos frontier live tag i rest root value key leaf ret _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ base bytes cell Apart Own).
- exact Low.
- exact Al.
- exact Pos.
- apply(YKK s st0);[exact(f_equal(@memory 64 F)F0)|exact(f_equal(@memaddrs 64 F)F0)|exact(f_equal(@be 64 F)F0)|exact Row].
- exact(YI _ entry _ _ Call M).
- unfold st0,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact Tl.
- unfold st0,lookup_end,before;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;exact V.
- unfold st0,lookup_end,before,Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;exact K.
- unfold st0,lookup_end,before,Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;reflexivity.
- exact Width.
- exact L.
- exact Valid.
- exact Tag.
- exact Adr.
- change(lookup_path(YuD(Yl st0)nodes key tag)(fun j=>j=n2w 0 \/tag j=(n2w size*n2w 8)%w)root leaf);rewrite F0;exact Path.
- exact End.
Qed.
End Qabk.
Module Qabl.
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
Import QT QU QN Qax QQ.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QhS Qaa Qad QN QT Qa6 Qbc Qao Qbb Qgv Qem QyN QdG Qab QCU.
Import Parameters.
Import Qv6 Qa7.
Import alignment.
Import Qau QXi Qha Qv6 Q3B Q3s QyN QPx QYa QabK QabE Qar QabY Qaba.
Definition Yd5C {F}(s:state 64 F)r pos next live tag slots root:=let a:=table_arrays_at r in let tab:=Yq r in let ks:=array_keys a in let ns:=array_nodes a in let ord:=array_order a in let size:=Yav r in let stride:=table_stride r in let cap:=Yc9 a in YdT s tab ks ns ord pos size stride cap/\Ydt s tab(YsG slots)next cap stride/\ YvZ s tab ns next live slots/\Yuu pos next slots/\0<w2n next<=cap/\(forall i,live i ->0<w2n i<w2n next) /\ Yvz s tab ns ord root size pos cap live tag(fun i=>QmD.slot_address ks i stride).
Theorem Yd5D {F}(s t:state 64 F)r pos frontier live tag i rest root n p d value ret:let a:=table_arrays_at r in let ns:=array_nodes a in let tab:=Yq r in let size:=Yav r in let ord:=array_order a in let cap:=Yc9 a in let ni:=YTb frontier rest in sourceBase<=w2n tab ->aligned 3 ns ->0<w2n pos ->Yd5C s r pos frontier live tag(i::rest)root ->live n ->insertion_parent live tag(YlV s ns)root d p n ->w2n d<w2n(tag n) ->mapped s ->Ya s(strlit "t")tab ->Ya s(strlit "d")d ->FLOOKUP(locals s)(strlit "value")=Some(Val value) ->Ya s(strlit "n")n ->Ya s(strlit "p")p ->evaluate(Ykg,s)=(Some(panSem.Return ret),t) ->forall base bytes cell,YoF base bytes tab(array_keys a)ns ord cap(table_stride r) ->YA base bytes cell ->memory t cell=memory s cell.
Proof.
intros a ns tab size ord cap ni Low Al Pos Row Sub Path Cut M T D V N P Run.
destruct Row as(Lay&Head&Pool&Bal&Nx&Bound&Routed).
pose proof Pool as(_&_&All&_);inversion All as[|? ? [Ix _]Others];subst.
change(0<w2n frontier<=cap)in Nx.
assert(Room:w2n pos<cap)by(unfold Yuu in Bal;assert(E:(w2n pos=?0)=false)by(apply N.eqb_neq;lia);rewrite E in Bal;lia).
assert(BI:w2n ni<=cap)by(destruct rest as[|j tail];[exact(proj2 Nx)|inversion Others as[|? ? [J _]_];subst;unfold ni,YTb;lia]).
assert(BN:w2n n<=cap)by(pose proof(Bound _ Sub);lia).
assert(BP:w2n p<=cap)by(destruct Path as[(-> &_)|(Alive&_)];[apply N.le_0_l|pose proof(Bound _ Alive);lia]).
change Ykg with(DecCall(strlit "nl")One(strlit "htab_new_leaf")[Var Local(strlit "t");Var Local(strlit "key");Var Local(strlit "value")]Ypm)in Run.
destruct(Ybd _ _ _ _ _ _ _ _ Run)as(vs&pc&ls&sh&id&z&fin&Args&Look&Call&Tail& ->).
cbn[extra.OPT_MMAP eval]in Args;rewrite T,V in Args;destruct(FLOOKUP(locals s)(strlit "key"));[injection Args as<-|discriminate Args].
assert(Fn:FLOOKUP Yi(strlit "htab_new_leaf")=Some([(strlit "t",One);(strlit "key",One);(strlit "value",One)],(Yh guestFn_htab_new_leaf,One)))by(vm_compute;reflexivity).
unfold lookup_code in Look;rewrite(proj1 M),Fn in Look;destruct(_&&_)%bool in Look;[injection Look as<- <- <-|discriminate Look].
lazymatch type of Call with evaluate(_,?st)=_=>set(entry:=st)in*end.
destruct(Yd4V entry z r pos frontier i rest live value id Low Al Lay Head(Yd3n s entry _ _ _ _ _ eq_refl eq_refl Pool)(proj2 Nx)Room M eq_refl eq_refl Call)as(-> &G&Lz&Hz&Pz).
lazymatch type of Tail with evaluate(_,?st)=_=>set(pre:=st)in*end.
assert(PoolPre:YvZ pre tab ns frontier(fun j=>live j \/j=i)rest)by(exact(Yd3n z pre _ _ _ _ _ eq_refl eq_refl Pz)).
assert(Mp:mapped pre)by(exact(YI _ entry _ _ Call M)).
assert(Tp:Ya pre(strlit "t")tab)by(apply Yat;[discriminate|exact T]).
assert(Dp:Ya pre(strlit "d")d)by(apply Yat;[discriminate|exact D]).
assert(Ip:Ya pre(strlit "nl")i)by(apply YaT).
assert(Np:Ya pre(strlit "n")n)by(apply Yat;[discriminate|exact N]).
assert(Pp:Ya pre(strlit "p")p)by(apply Yat;[discriminate|exact P]).
assert(Fit:w2n(YTr frontier rest)<=cap+1).
{ destruct rest;cbn[YTr];[rewrite Yo;[lia|pose proof Lay as((_&_&OR) &_);change(w2n Yy)with 2952790016 in OR;change(dimword 64)with 18446744073709551616;change(w2n ord+(cap+1)*8<=2952790016)in OR;lia]|lia]. }
assert(IL:w2n i<=cap)by lia.
intros base bytes cell Apart Own;transitivity(memory pre cell).
- exact(Yd4y pre fin r(pos+n2w 1)%w frontier live i rest n p d ret Low Al Lz Hz PoolPre(proj2 Nx)Fit Sub BI IL BN BP Mp Tp Dp Ip Np Pp Tail base bytes cell Apart Own).
- change(memory z cell=memory entry cell).
assert(Nz:i<>n2w 0)by(intro E;rewrite E in Ix;change(0<0<w2n frontier)in Ix;lia).
exact(Yd4v entry z tab i frontier size(table_stride r)(array_keys a)ns ord pos cap value _ M eq_refl eq_refl Head Nz IL Room Lay Call base bytes cell Apart Own).
Qed.
End Qabl.
Module Qabm.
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
Import QT QU QN QQ.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QhS QN QT Qr7 Qa6 Qao Qbb Qgv QyN QdP.
Import Q6y Q3B Q3s.
Import alignment.
Import Parameters.
Import QaBc Q8m QmP QaBZ QAh Qab QaBg QmD.
Import alignment.
Import Parameters.
Import QabE Qau Qa7 Qar QYa Qabl.
Lemma Yd5E {F}(s t:state 64 F)r pos next live tag slots root:memory t=memory s ->memaddrs t=memaddrs s ->be t=be s ->Yd5C s r pos next live tag slots root ->Yd5C t r pos next live tag slots root.
Proof.
intros M D B(Layout&Head&Pool&Balance&Nx&Bound&Tree).
pose proof(Yd3n s t _ _ _ _ _ M D Pool)as Freed.
destruct s,t;cbn[panSem.memory panSem.memaddrs panSem.be]in M,D,B;subst.
split;[exact Layout|split;[exact Head|split;[exact Freed|split;[exact Balance|split;[exact Nx|split;[exact Bound|exact Tree]]]]]].
Qed.
Theorem Yd5F {F}(s t:state 64 F)r pos frontier live tag i rest root d value key side leaf ret:let a:=table_arrays_at r in let ns:=array_nodes a in let tab:=Yq r in let size:=Yav r in let ord:=array_order a in let cap:=Yc9 a in let ni:=YTb frontier rest in let bits:=(n2w size*n2w 8)%w in let stored:=fun j=>slot_address(array_keys a)j(table_stride r)in sourceBase<=w2n tab ->aligned 3 ns ->0<w2n pos ->Yd5C s r pos frontier live tag(i::rest)root ->mapped s ->Ya s(strlit "t")tab ->Ya s(strlit "d")d ->FLOOKUP(locals s)(strlit "value")=Some(Val value) ->Ya s(strlit "key")key ->w2n d<w2n bits ->tag leaf=bits ->Yc5 s key d=Some side ->Yc5 s(stored leaf)d=Some(negb side) ->(forall q,w2n q<w2n d ->Yc5 s key q=Yc5 s(stored leaf)q) ->lookup_path(YuD s ns key tag)(fun j=>j=n2w 0 \/tag j=bits)root leaf ->evaluate(YFY Ykg,s)=(Some(panSem.Return ret),t) ->forall base bytes cell,YoF base bytes tab(array_keys a)ns ord cap(table_stride r) ->YA base bytes cell ->memory t cell=memory s cell.
Proof.
intros a ns tab size ord cap ni bits stored Low Al Pos Row M T D V Key Cut Leaf Query Opp Earlier Path Run.
pose proof Row as(Lay&Head&Pool&Bal&Nx&Before&Index&Parts&Prefix).
change(YLJ s ns live tag stored(n2w(size*8)))in Parts;change(YQR s ns live tag stored(n2w(size*8)))in Prefix;rewrite<-word_mul_n2w in Parts,Prefix;fold bits in Parts,Prefix.
pose proof Index as((Lo&NR&OR) &_&_&_& [ND NV] &_& [RD RV] & (Tree&Top&_) &_).
assert(NZ:forall j,live j ->j<>n2w 0)by(intros j L Eq;specialize(Before j L);rewrite Eq in Before;change(0<0<w2n frontier)in Before;lia).
destruct(YbaP s t Ykg ns root bits live tag d key stored leaf ret NZ Tree Top D Cut Key Leaf Parts ltac:(rewrite Query,Opp;destruct side;discriminate)Path(Ydv s tab 40 ns T ND NV)(Ydv s tab 56 root T RD RV)Run)as(u&fin& (n&p&I&L&P&Par&Strict&Located) &Fr&Loc&Tail&Final).
assert(Tu:Ya u(strlit "t")tab)by(unfold Ya;rewrite(Loc(strlit "t")eq_refl ltac:(discriminate)ltac:(discriminate)ltac:(discriminate));exact T).
assert(Du:Ya u(strlit "d")d)by(unfold Ya;rewrite(Loc(strlit "d")eq_refl ltac:(discriminate)ltac:(discriminate)ltac:(discriminate));exact D).
assert(Vu:FLOOKUP(locals u)(strlit "value")=Some(Val value))by(rewrite(Loc(strlit "value")eq_refl ltac:(discriminate)ltac:(discriminate)ltac:(discriminate));exact V).
assert(Ru:Yd5C u r pos frontier live tag(i::rest)root).
{ apply(Yd5E s u);[exact(f_equal(@memory 64 F)Fr)|exact(f_equal(@memaddrs 64 F)Fr)|exact(f_equal(@be 64 F)Fr)|exact Row]. }
assert(Ju:insertion_parent live tag(YlV u ns)root d p n)by(change(insertion_parent live tag(YlV(Yl u)ns)root d p n);rewrite Fr;exact Par).
assert(Mu:mapped u)by(change(mapped(Yl u));rewrite Fr;exact M).
intros base bytes cell Apart Own.
rewrite<-(f_equal(@memory 64 F)Final:memory fin=memory t).
transitivity(memory u cell);[exact(Yd5D u fin r pos frontier live tag i rest root n p d value ret Low Al Pos Ru L Ju Strict Mu Tu Du Vu I P Tail base bytes cell Apart Own)|].
now rewrite(f_equal(@memory 64 F)Fr:memory u=memory s).
Qed.
End Qabm.
Module Qabn.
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
Import QT QU QN QQ.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QhS QN QT Qr7 Qa6 Qbc Qao Qbb Qgv QdP.
Import Q6y.
Import alignment.
Import Parameters.
Import Q8m QaBZ QmD QNL QQd Qab Qd0 Qau Qa7 Qar Qabl Qabm QaBr QFU.
Theorem Yd5G {F}(s t:state 64 F)r pos frontier live tag i rest root value key leaf ret:let a:=table_arrays_at r in let nodes:=array_nodes a in let tab:=Yq r in let size:=Yav r in let order:=array_order a in let cap:=Yc9 a in let stored:=fun j=>slot_address(array_keys a)j(table_stride r)in let bits:=(n2w size*n2w 8)%w in sourceBase<=w2n tab ->aligned 3 nodes ->0<w2n pos ->Yd5C s r pos frontier live tag(i::rest)root ->mapped s ->Ya s(strlit "t")tab ->FLOOKUP(locals s)(strlit "value")=Some(Val value) ->Ya s(strlit "key")key ->Ya s(strlit "klen")(n2w size) ->Ylf size ->Ya s(strlit "leaf")leaf ->live leaf ->tag leaf=bits ->eval s Ypd=Some(ValWord(stored leaf)) ->lookup_path(YuD s nodes key tag)(fun j=>j=n2w 0 \/tag j=bits)root leaf ->evaluate(Yr0,s)=(Some(panSem.Return ret),t) ->forall base bytes cell,YoF base bytes tab(array_keys a)nodes order cap(table_stride r) ->YA base bytes cell ->memory t cell=memory s cell.
Proof.
intros a nodes tab size order cap stored bits Low Al Pos Row M T V Key Len Width Leaf Live Tag A Path Run.
destruct(YbbK s t(stored leaf)key size ret M Key A Len Width Run)as[(f&w&fin&Ne&Up&Frame)|(f&g&d&fin&side&Small&Side&Opp&Earlier&New&Frame)].
- lazymatch type of Up with evaluate(_,?st)=_=>set(pre:=st)in Up end.
assert(Ru:Yd5C pre r pos frontier live tag(i::rest)root)by(exact(Yd5E s pre _ _ _ _ _ _ _ eq_refl eq_refl eq_refl Row)).
assert(Tu:Ya pre(strlit "t")tab)by(unfold pre,Ya;cbn[set_clock set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact T).
assert(Iu:Ya pre(strlit "leaf")leaf)by(unfold pre,Ya;cbn[set_clock set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact Leaf).
assert(Vu:eval pre(Var Local(strlit "value"))=Some(Val value))by(unfold pre;cbn[eval set_clock set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact V).
destruct Ru as(Lay&Head&Pool&Bal&Nx&Bound&Tree).
pose proof Lay as(Ranges&_&_&_&_&_&_&_&Ns&_).
destruct(Ybau _ _ _ _ _ _(Ydv pre tab 40 nodes Tu(proj1 Ns)(proj2 Ns))Iu Vu Up)as(Dom&Writes).
intros base bytes cell(_&_&NS&_) (Lo&Hi).
rewrite(f_equal(@memory 64 F)Frame:memory t=memory fin);apply Writes.
intros Eq;apply(Ybjh tab nodes order cap leaf cell Ranges ltac:(change(0<w2n frontier<=cap)in Nx;pose proof(Bound _ Live);lia)ltac:(unfold Ywp,YU in*;lia)).
exists 8;split;[cbn;auto|exact Eq].
- lazymatch type of New with evaluate(_,?st)=_=>set(pre:=st)in New end.
assert(Ru:Yd5C pre r pos frontier live tag(i::rest)root)by(exact(Yd5E s pre _ _ _ _ _ _ _ eq_refl eq_refl eq_refl Row)).
assert(Cut:w2n d<w2n bits)by(unfold bits;rewrite word_mul_n2w,w2n_n2w,N.mod_small;[exact Small|destruct Width as[[->|[->|[->| ->]]]| ->];reflexivity]).
assert(Tu:Ya pre(strlit "t")tab)by(unfold pre,Ya;cbn[set_clock set_var set_locals locals];rewrite !FLOOKUP_UPDATE;exact T).
assert(Ku:Ya pre(strlit "key")key)by(unfold pre,Ya;cbn[set_clock set_var set_locals locals];rewrite !FLOOKUP_UPDATE;exact Key).
assert(Vu:FLOOKUP(locals pre)(strlit "value")=Some(Val value))by(unfold pre;cbn[set_clock set_var set_locals locals];rewrite !FLOOKUP_UPDATE;exact V).
assert(Du:Ya pre(strlit "d")d)by apply YaT.
intros base bytes cell Apart Own;rewrite(f_equal(@memory 64 F)Frame:memory t=memory fin).
exact(Yd5F pre fin r pos frontier live tag i rest root d value key side leaf ret Low Al Pos Ru M Tu Du Vu Ku Cut Tag Side Opp Earlier Path New base bytes cell Apart Own).
Qed.
End Qabn.
Module Qabo.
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
Import QT QU QN Qax QQ Qib.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QhS Qa1 QN QT Qr7 Qa6 Qbc Qao Qbb Qgv QeL QaK QdP.
Import Q6y.
Import alignment.
Import Parameters.
Import Q8m QaBZ QmD QNL QQd Qab QaC9 QUO QrI QxM QeL Q7O Qd0 Qau Qa7 Qar Qabl Qabm Qabn.
Theorem Yd5H {F}(s t:state 64 F)r pos frontier live tag i rest root value key ret:let a:=table_arrays_at r in let nodes:=array_nodes a in let tab:=Yq r in let size:=Yav r in let order:=array_order a in let cap:=Yc9 a in let keys:=array_keys a in let stride:=table_stride r in let stored:=fun j=>slot_address keys j stride in sourceBase<=w2n tab ->aligned 3 nodes ->0<w2n pos ->Yd5C s r pos frontier live tag(i::rest)root ->mapped s ->Ya s(strlit "t")tab ->FLOOKUP(locals s)(strlit "value")=Some(Val value) ->Ya s(strlit "key")key ->Ylf size ->evaluate(Yh guestFn_htab_set,s)=(Some(panSem.Return ret),t) ->forall base bytes cell,YoF base bytes tab keys nodes order cap stride ->YA base bytes cell ->memory t cell=memory s cell.
Proof.
intros a nodes tab size order cap keys stride stored Low Al Pos Row M T V K Width Run.
pose proof Row as(Lay&Head&Pool&Bal&Nx&Before&Index&Parts&Prefix).
pose proof Index as(R&_&Len&_&Ns&_&Root& (Tree&Top&_) &_).
pose proof Lay as(_&_&_&_&_&_&Str&Ks&_).
destruct(returned_decl _ _ _ _ _ _ _ Run)as(len&last1&Read&R1& ->).
change(eval s(YeX 0)=Some len)in Read;rewrite(Ydv _ _ _ _ T(proj1 Len) (proj2 Len))in Read;injection Read as<-.
destruct(returned_decl _ _ _ _ _ _ _ R1)as(str&last2&ReadS&R2& ->).
assert(T1:Ya(set_var(strlit "klen")(ValWord(n2w size))s)(strlit "t")tab)by(apply Yat;[discriminate|exact T]).
change(eval(set_var(strlit "klen")(ValWord(n2w size))s)(YeX 8)=Some str)in ReadS.
rewrite(Ydv _ _ _ _ T1(proj1 Str)(proj2 Str))in ReadS;injection ReadS as<-.
lazymatch type of R2 with evaluate(_,?st)=_=>set(before:=st)in*end.
assert(Tb:Ya before(strlit "t")tab)by(unfold before,Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;exact T).
destruct(Ybd _ _ _ _ _ _ _ _ R2)as(vs&b&ls&rt&val&z&u&A&L&Call&Tail& ->);clear Run R1 R2.
assert(Kb:Ya before(strlit "key")key)by(unfold before,Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;exact K).
cbn[extra.OPT_MMAP eval]in A;rewrite Tb,Kb in A;injection A as<-.
assert(Fn:FLOOKUP Yi(strlit "htab_find_leaf")=Some([(strlit "t",One);(strlit "key",One)],(Yh guestFn_htab_find_leaf,One)))by(vm_compute;reflexivity).
unfold lookup_code in L;change(code before)with(code s)in L;rewrite(proj1 M),Fn in L;destruct(_&&_)%bool in L;[|discriminate L].
injection L as B LS RT;subst b ls rt.
lazymatch type of Call with evaluate(_,?st)=_=>set(entry:=st)in*end.
destruct(YbbS entry z tab(n2w size)nodes root live tag key val eq_refl eq_refl Len Ns Root Tree Top Call)as(leaf& -> &Valid&Path).
destruct(YbXM entry z tab(n2w size)nodes root live tag _ eq_refl Len Ns Root Tree Top Call)as(other&Eq&_&Terminal);injection Eq as<-.
assert(NZ:leaf<>n2w 0)by(intro Eq;pose proof(Before leaf Valid)as B;rewrite Eq in B;change(0<0<w2n frontier)in B;lia).
destruct Terminal as[Zero|Tag];[contradiction|].
pose proof(YzD entry z _(proj1 M)Call)as Frame.
destruct(returned_decl _ _ _ _ _ _ _ Tail)as(keyptr&last&KR&End& ->).
lazymatch type of KR with eval ?q _=_=>set(lookup_end:=q)in*end.
assert(Tl:Ya lookup_end(strlit "t")tab)by(unfold lookup_end,before,Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;exact T).
assert(KSlot:Yao lookup_end tab 32 keys)by(change(Yao(Yl z)tab 32 keys);rewrite Frame;exact Ks).
change(eval lookup_end(YeX 32)=Some keyptr)in KR;rewrite(Ydv _ _ _ _ Tl(proj1 KSlot)(proj2 KSlot))in KR;injection KR as<-.
lazymatch type of End with evaluate(_,?st)=_=>set(st0:=st)in*end.
assert(F0:Yl st0=Yl s)by exact Frame.
assert(L:Ya st0(strlit "leaf")leaf)by(unfold st0,lookup_end,Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;reflexivity).
change(evaluate(Seq(If Ynf Ysx panLang.Skip)Yr0,st0)=(Some(panSem.Return ret),last))in End.
rewrite evaluate_eqn in End;cbn[evaluate_body]in End;rewrite fix_clock_evaluate,(evaluate_eqn(If _ _ _))in End;cbn[evaluate_body]in End.
assert(Z:eval st0 Ynf=Some(ValWord(n2w 0))).
{ cbn[Ynf eval];rewrite L;cbn[ValWord word_cmp];destruct(bool_decide(leaf=n2w 0))eqn:Q;[apply bool_decide_spec in Q;contradiction|reflexivity]. }
rewrite Z in End;change(negb(bool_decide((n2w 0:word 64)=n2w 0)))with false in End.
rewrite(evaluate_eqn panLang.Skip)in End;cbn[evaluate_body]in End.
assert(Adr:eval st0 Ypd=Some(ValWord(stored leaf))).
{ unfold Ypd,st0,lookup_end,before;cbn[eval extra.OPT_MMAP set_var set_locals locals];rewrite !FLOOKUP_UPDATE.
change(Some(ValWord(keys+(leaf*n2w stride+n2w 0))%w)=Some(ValWord(slot_address keys leaf stride))).
unfold slot_address,byte_offset;rewrite(proj1 WORD_ADD_0),<-(n2w_w2n leaf)at 1;rewrite word_mul_n2w;reflexivity. }
intros base bytes cell Apart Own;change(memory last cell=memory s cell);rewrite<-(f_equal(@memory 64 F)F0:memory st0=memory s).
refine(Yd5G st0 last r pos frontier live tag i rest root value key leaf ret _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ base bytes cell Apart Own).
- exact Low.
- exact Al.
- exact Pos.
- apply(Yd5E s st0);[exact(f_equal(@memory 64 F)F0)|exact(f_equal(@memaddrs 64 F)F0)|exact(f_equal(@be 64 F)F0)|exact Row].
- exact(YI _ entry _ _ Call M).
- unfold st0,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact Tl.
- unfold st0,lookup_end,before;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;exact V.
- unfold st0,lookup_end,before,Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;exact K.
- unfold st0,lookup_end,before,Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;reflexivity.
- exact Width.
- exact L.
- exact Valid.
- exact Tag.
- exact Adr.
- change(lookup_path(YuD(Yl st0)nodes key tag)(fun j=>j=n2w 0 \/tag j=(n2w size*n2w 8)%w)root leaf);rewrite F0;exact Path.
- exact End.
Qed.
End Qabo.
Module QDj.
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
Import QT QU QN QQ.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import Qae QhS Qad QN QT Qa6 Qao Qbb Qgv Qab QCU.
Import Parameters.
Import Qv6 Qa7.
Import alignment.
Import Qau QaL QXi Qha Qv6 QXF Qar Q8D Qbi Qabo.
Theorem YMN {F}(s t:state 64 F)hp r key value ret:let a:=table_arrays_at r in let tab:=Yq r in let size:=Yav r in let cap:=Yc9 a in Ybj s hp r ->Yn s hp ->w2n hp<=w2n Yy ->mapped s ->Ya s(strlit "t")tab ->Ya s(strlit "key")key ->Ya s(strlit "value")value ->evaluate(Yh guestFn_htab_set,s)=(Some(panSem.Return ret),t) ->forall cell,w2n Yy<=w2n cell ->memory t cell=memory s cell.
Proof.
intros a tab size cap Ready Heap Limit M T K V Run cell High.
assert(Apart:YoF cell 8 tab(array_keys a)(array_nodes a)(array_order a)cap(Qau.table_stride r)).
{ apply(proj1(YfH(fun b n=>b=cell/\n=8)r));[|exact(conj eq_refl eq_refl)].
intros b n c w[-> ->]Seg;right;destruct Ready as(Base&Width&Wide&Contents);pose proof(YcF s hp _ _ _ _ Contents Base Wide c w Seg)as(_&_&End);lia. }
assert(Own:YA cell 8 cell)by(unfold YA;lia).
pose proof Ready as(Low&Width&Wide&Min&Ak&An&Ao&End&pos&frontier&live&slots&Lay&Head&Pool&Bal&Nx&Bound&Shape).
destruct Shape as[(_&Empty&_)|(Pos&root&tag&Routed)].
- exact(Yd57 s t hp r _ ret Ready Empty M T V Run cell 8 cell Apart Own).
- change(0<w2n frontier<=cap)in Nx;destruct slots as[|i rest].
+assert(Room:w2n pos<cap)by(unfold Yuu in Bal;assert(E:(w2n pos=?0)=false)by(apply N.eqb_neq;lia);rewrite E in Bal;cbn[length]in Bal;lia).
pose proof Lay as((HR&NR&OR) &KL&KN&_);change(w2n(array_order a)+(cap+1)*8<=w2n hp)in End.
refine(YcPU s t tab hp(array_keys a)(array_nodes a)(array_order a)pos size(Qau.table_stride r)cap frontier(Word value)key ret _(proj1 Nx)ltac:(lia)ltac:(lia)_ Heap _ Limit M T V K Width Run cell High).
*split;[exact(conj Lay Head)|exists root,live,tag;auto].
*change(1<=array_half a)in Min;unfold cap,Yc9;lia.
*change(w2n tab+88<=w2n hp);change(w2n tab+88<=w2n(array_nodes a))in HR;change(w2n(array_nodes a)+(cap+1)*32<=w2n(array_order a))in NR;lia.
+refine(Yd5H s t r pos frontier live tag i rest root(Word value)key ret Low An Pos _ M T V K Width Run cell 8 cell Apart Own).
exact(conj Lay(conj Head(conj Pool(conj Bal(conj Nx(conj Bound Routed)))))).
Qed.
End QDj.
Module Qabp.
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
Import QT QU QN QQ.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import Qae QhS Qad QN QT Qa6 Qao Qbb Qgv Qab QCU.
Import Parameters.
Import Qv6 Qa7.
Import alignment.
Import Qau QXi Qha Qv6 QcI Qabe QXF Qar Q2h.
Theorem Yd5I {F}(s t:state 64 F)hp r key value ret:let a:=table_arrays_at r in let tab:=Yq r in let size:=Yav r in let cap:=Yc9 a in YaR s hp r ->Yn s hp ->w2n hp<=w2n Yy ->w2n key+size+7<=w2n tab ->mapped s ->Ya s(strlit "t")tab ->Ya s(strlit "key")key ->Ya s(strlit "value")value ->evaluate(Yh guestFn_htab_set,s)=(Some(panSem.Return ret),t) ->forall base bytes cell,88<=w2n base ->24<=bytes ->w2n base+bytes<=w2n hp ->YoF base bytes tab(array_keys a)(array_nodes a)(array_order a)cap(Qau.table_stride r) ->YA base bytes cell ->memory t cell=memory s cell.
Proof.
intros a tab size cap(Ready&Shape)Heap Limit Older M T K V Run base bytes cell Base Len Top Apart Own.
destruct Shape as[Empty|(pos&frontier&live&tag&slots&root&Pos&Row)].
- exact(Yd57 s t hp r _ ret Ready Empty M T V Run base bytes cell Apart Own).
- destruct Ready as(Low&Width&Wide&Min&Ak&An&Ao&End&Rep).
destruct slots as[|i rest].
+destruct(Yd4I s r pos frontier live tag root Row)as(Fresh&rt&l&g& (Routed&Journal) &Bound).
destruct Row as(Lay&Head&Pool&Bal&Nx&_);change(0<w2n frontier<=cap)in Nx.
assert(Room:w2n pos<cap)by(unfold Yuu in Bal;assert(E:(w2n pos=?0)=false)by(apply N.eqb_neq;lia);rewrite E in Bal;cbn[length]in Bal;lia).
pose proof Lay as((HR&NR&OR) &KL&KN&_);change(w2n(array_order a)+(cap+1)*8<=w2n hp)in End.
refine(Yblh s t tab(array_keys a)(array_nodes a)(array_order a)pos size(Qau.table_stride r)cap frontier hp key value ret base bytes M Heap _ Limit _ T K V _ Base Len Top Apart Run cell Own).
*change(w2n tab+88<=w2n hp);change(w2n tab+88<=w2n(array_nodes a))in HR;change(w2n(array_nodes a)+(cap+1)*32<=w2n(array_order a))in NR;lia.
*change(1<=array_half a)in Min;unfold cap,Yc9;lia.
*right;split;[exact Width|split;[split;[exact Fresh|exists rt,l,g;auto]|lia|| (repeat split;lia)]].
+exact(Yd52 s t r pos frontier live tag i rest root(Word value)key ret Low An Pos Row(or_intror Older)ltac:(pose proof(w2n_lt tab);lia)M T V K Width Run base bytes cell Apart Own).
Qed.
End Qabp.
Module Qabq.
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
Import QT QU QN QQ.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import Qae QhS Qaa Qad QN QT Qa6 Qao Qbb Qgv Qab QCU.
Import Parameters.
Import Qv6 Qa7.
Import alignment.
Import Qau QXi Qha Qv6 QFn QcI QHA QtC Q1P Q0Y QgQ Qct Qon.
Theorem Yd5J {F}(s t:state 64 F)hp r key value ret:let a:=table_arrays_at r in let tab:=Yq r in let size:=Yav r in YaR s hp r ->Yn s hp ->aligned 3 hp ->w2n hp<=w2n Yy ->w2n key+size+7<=w2n tab ->mapped s ->Ya s(strlit "t")tab ->Ya s(strlit "key")key ->FLOOKUP(locals s)(strlit "value")=Some(Val value) ->evaluate(Yh guestFn_htab_set,s)=(Some(panSem.Return ret),t) ->YaR t hp r \/exists nodes order stop,Yn t stop/\aligned 3 stop/\YaR t stop(relocated_row r hp nodes order).
Proof.
intros a tab size(Ready&Shape)Heap Al Lim Older M T K V Run.
destruct Shape as[Empty|(pos&frontier&live&tag&slots&root&Pos&Row)].
{ left;exact(proj2(Yd4H s t hp r value ret Ready Empty M T V Run)). }
set(cap:=Yc9 a).
destruct(classical_dec(slots=[] /\w2n frontier=cap))as[(-> &Full)|Spare].
- assert(Q:YpJ tab hp(array_keys a)(array_nodes a)(array_order a)cap(Qau.table_stride r)key size).
{ pose proof(proj1 Row)as Lay;pose proof Lay as((_&NR&_) &KL&_).
destruct Ready as(_&_&_&_&_&_&_&End&_).
change(w2n tab+88<=w2n(array_keys a))in KL;change(w2n(array_nodes a)+(cap+1)*32<=w2n(array_order a))in NR.
pose proof(proj1(proj1 Lay))as Lo;change(w2n tab+88<=w2n(array_nodes a))in Lo.
change(w2n(array_order a)+(cap+1)*8<=w2n hp)in End.
split;[apply Ybl0;lia|split;[lia|apply(Ybl2 s tab(array_keys a)(array_nodes a)(array_order a)pos size(Qau.table_stride r)cap key Lay);[apply Ybl0;lia|lia]]]. }
exact(Yd4K s t hp r pos frontier live tag root key value ret Ready Pos Row Full Heap Al Lim Q M T K V Run).
- left;pose proof Row as(Lay&Head&Pool&Bal&Nx&Rest);change(0<w2n frontier<=cap)in Nx.
assert(Room:Yd4n frontier slots cap).
{ intro E;subst slots;assert(Ne:w2n frontier<>cap)by tauto.
unfold Yuu in Bal;assert(Z:(w2n pos=?0)=false)by(apply N.eqb_neq;lia);rewrite Z in Bal;change(w2n frontier=2*w2n pos+0)in Bal.
unfold cap,Yc9 in*;lia. }
destruct Ready as(Base&Width&Step&Min&Ak&An&Ao&End&Rep).
assert(Fit:w2n key+size<=dimword 64)by(pose proof(w2n_lt tab);lia).
destruct(Yd4u s t r pos frontier live tag slots root value key ret Base An Pos Row Room(or_intror Older)Fit M T V K Width Run)as[Old|(p&d&New)].
+split;[exact(conj Base(conj Width(conj Step(Yd44 t r hp _ _ _ _ _ _ Min Ak An Ao End Pos Old))))|right;do 6 eexists;exact(conj Pos Old)].
+pose proof Lay as((_&_&Limit) &_&_&Bound&_);change(w2n Yy)with 2952790016 in Limit.
assert(P:0<w2n(pos+n2w 1)%w)by(rewrite Yo;[lia|change(dimword 64)with 18446744073709551616;lia]).
split;[exact(conj Base(conj Width(conj Step(Yd44 t r hp _ _ _ _ _ _ Min Ak An Ao End P New))))|right;do 6 eexists;exact(conj P New)].
Qed.
End Qabq.
Module Qabr.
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
Import QN QT QaP Qaa QhS Qeg.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QJ Qms.
Import Qhi Qgq Qd0 QdG Qjs Qj0 Qab.
Import alignment.
Import Qnm Qh8.
Import QlP Qnk.
Import QnZ Qn0.
Local Abbreviation union_body:= (Yh guestFn_htab_union_into).
Local Abbreviation setter:= (Yh guestFn_htab_set).
Import Qnl Qar QdZ QeL QaK QoE QeU Qme QhR Qnu Qou QmP Qk2 QmD QkE QZ QPx Qjj Qa7 Qv6 Qaa3 QNX Qau Qoq QaJs.
Theorem Yd5K {F}(s t:state 64 F)r pos next live tag slots root:let a:=table_arrays_at r in let tab:=Yq r in let size:=Yav r in let stride:=table_stride r in let lanes:=table_lanes r in let ks:=array_keys a in let ns:=array_nodes a in let ord:=array_order a in let cap:=Yc9 a in aligned 3 ks ->Ylf size ->memaddrs t=memaddrs s ->be t=be s -> (forall b len cell,YV r b len ->YA b len cell ->memory t cell=memory s cell) ->Yr7 s r pos next live tag slots root ->Yr7 t r pos next live tag slots root.
Proof.
intros a tab size stride lanes ks ns ord cap Al Width Dom Endian Same(Layout&Head&Pool&Balance&Nx&Bound& (Idx&Parents&Entries) &Part&Prefix).
change(YdT s tab ks ns ord pos size stride cap)in Layout;change(0<w2n next<=cap)in Nx.
assert(Step:stride=8*lanes)by reflexivity.
change(forall b n cell,Yth tab ks ns ord cap stride b n ->YA b n cell ->memory t cell=memory s cell)in Same.
pose proof Layout as((Floor&NR&OR) &KF&KN&Pc&Small&Len&Str&Ks&Ns&Count&Ord).
assert(Slot:forall off v,off<=80 ->Yao s tab off v ->Yao t tab off v).
{ intros off v O[D V];split;[rewrite Dom;exact D|unfold Yj;rewrite(Same tab 88 _(or_introl(conj eq_refl eq_refl)));[exact V|]].
unfold YA;rewrite Yo by(pose proof(w2n_lt ns);lia);lia. }
assert(AnyNode:forall i off,0<w2n i<w2n next ->off<32 ->memory t(YbZ ns i(n2w off))=memory s(YbZ ns i(n2w off))).
{ intros i off Valid O;apply(Same ns((cap+1)*32));[right;right;left;auto|].
assert(Of:w2n(n2w off:word 64)=off)by(rewrite w2n_n2w,N.mod_small;[reflexivity|change(off<18446744073709551616);lia]).
unfold YA;rewrite(Yr4 ns i(n2w off)cap ltac:(pose proof(w2n_lt ord);lia)ltac:(lia)ltac:(lia)),Of;lia. }
assert(Node:forall i off,live i ->off<32 ->memory t(YbZ ns i(n2w off))=memory s(YbZ ns i(n2w off)))by(intros;eapply AnyNode;auto).
assert(Routed:Yvz t tab ns ord root size pos cap live tag(fun i=>QmD.slot_address ks i stride)).
{ pose proof Idx as(_&_&_&_&_&_&Root&Tree&Rows).
split.
+split;[exact(proj1 Layout)|split;[exact Pc|]].
repeat first[split;[apply Slot;[lia|assumption]|]|split;[apply(Y2b s t ns ns root _ cap live tag Tree);intros i off Alive O;split;[apply Node;assumption|rewrite Dom;auto]|]].
intros j In;destruct(Rows j In)as(i&Read&Alive);exists i;split;[|exact Alive].
rewrite(Same ord((cap+1)*8));[exact Read|right;right;right;auto|].
unfold YA;rewrite(YOq ord j cap OR ltac:(lia));lia.
+set(bits:=n2w(size*8):word 64)in*.
assert(Tree0:YrH s ns bits live tag)by(unfold bits;rewrite<-word_mul_n2w;exact(proj1 Tree)).
apply(Ybay s t ns ns bits live tag Tree0(fun i=>QmD.slot_address ks i stride)(fun i=>QmD.slot_address ks i stride));[| |exact Part|exact Prefix].
*intros i side Alive _;unfold Yk1;destruct side;rewrite Node by(assumption||lia);reflexivity.
*intros i q Alive Tag Cut;pose proof(Bound i Alive)as Valid.
assert(Fit:w2n ks+(cap+1)*stride<dimword 64)by(pose proof(w2n_lt ns);lia).
destruct(Ybln ks i size stride lanes cap Al Step Small ltac:(lia)Fit)as(_&Cells).
assert(A:QmD.slot_address ks i stride=(ks+i*n2w stride)%w).
{ unfold QmD.slot_address,byte_offset;rewrite<-(n2w_w2n i)at 2;rewrite word_mul_n2w;reflexivity. }
assert(J:w2n q/8<size).
{ unfold bits in Cut;rewrite w2n_n2w in Cut;apply N.Div0.div_lt_upper_bound;pose proof(N.mod_le(size*8)(dimword 64)ltac:(discriminate));lia. }
unfold Yc5,YhU,mem_load_byte;rewrite Dom,Endian,A.
rewrite(Same ks((cap+1)*stride));[reflexivity|right;left;auto|apply Cells;exists(w2n q/8);auto]. }
split.
- change(YdT t tab ks ns ord pos size stride cap);pose proof(proj1 Layout)as Range;unfold YdT;repeat first[assumption|solve[eapply Slot;[lia|assumption]]|split;[apply Slot;[lia|assumption]|]|split;[assumption|]].
- split;[|].
+intros off v Cases;apply Slot;[destruct Cases as[[= -> ->]|[[= -> ->]|[[= -> ->]|[= -> ->]]]];lia|apply Head;exact Cases].
+split.
*destruct Pool as(H&U&All&Links);split;[apply Slot;[lia|exact H]|split;[exact U|split;[exact All|]]].
apply(YcTY s t ns slots Links);intros i I;apply AnyNode;[rewrite Forall_forall in All;exact(proj1(All i I))|lia].
*split;[exact Balance|split;[exact Nx|split;[exact Bound|]]].
split;[|exact(proj2 Routed)];split;[exact(proj1 Routed)|split].
-- pose proof Idx as(_&_&_&_&_&_&_& (Tree&Top&_) &_).
exact(Yd0B s(memory t)ns ns root(n2w size*n2w 8)%w live tag Parents Tree Top Node).
-- intros j J;destruct(Entries j J)as(i&E&I&Tag&Back);exists i;split.
++change(memory t(YfO ord j)=Word i);rewrite(Same ord((cap+1)*8));[exact E|right;right;right;auto|].
unfold YA;rewrite(YOq ord j cap OR ltac:(lia));lia.
++split;[exact I|split;[exact Tag|change(Yge(memory t)ns i 16=j);unfold Yge;rewrite Node by(exact I||lia);exact Back]].
Qed.
End Qabr.
Module Qfj.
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
Import QN QT QaP Qaa QhS Qeg.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QJ Qms.
Import Qhi Qgq Qdg Qjs Qj0 Qab.
Import alignment.
Import Qh8.
Import QlP Qnk.
Import QnZ Qn0.
Local Abbreviation union_body:= (Yh guestFn_htab_union_into).
Local Abbreviation setter:= (Yh guestFn_htab_set).
Import Qnl Qar QdZ QoE QZ Qjj Qa7 Qv6 QcI Qau Qoq QaP Qabr QG2 Qmk.
Lemma YeM {F}(s t:state 64 F)hp r:YaR s hp r ->memaddrs t=memaddrs s ->be t=be s -> (forall b len cell,YV r b len ->YA b len cell ->memory t cell=memory s cell) ->YaR t hp r.
Proof.
intros((Base&Width&Wide&Rep) &Shape)Dom Byte Same;pose proof Rep as(Min&Al&An&Ao&End&pos&next&live&slots&Layout&_).
split.
- split;[exact Base|split;[exact Width|split;[exact Wide|exact(Yl6 s t hp hp _ _ _(table_lanes r)_ Rep(N.le_refl _)Width eq_refl Dom Byte Same)]]].
- destruct Shape as[Empty|(p&q&vl&tag&free&root&Pos&Linked)].
+left;unfold Yej,Yj in*.
rewrite(Same(Yq r)88 _(or_introl(conj eq_refl eq_refl)));[exact Empty|].
destruct Layout as((Floor&NR&OR) &_);unfold YA;rewrite Yo by(pose proof(w2n_lt(array_nodes(table_arrays_at r)));lia);lia.
+right;exists p,q,vl,tag,free,root;split;[exact Pos|exact(Yd5K s t r p q vl tag free root Al Width Dom Byte Same Linked)].
Qed.
Lemma Yd5L {F}(s t:state 64 F)hp changed other:YaR s hp other ->Yau(YV other)changed ->memaddrs t=memaddrs s ->be t=be s ->YvP(YER changed)(memory s)(memory t) ->YaR t hp other.
Proof.
intros Row Sep D B W;apply(YeM s t hp other Row D B).
intros b len addr Seg Cell;apply W;apply(Yd34 changed b len addr);[intros c k e n[-> ->]S;exact(Sep b len e n Seg S)|exact Cell].
Qed.
End Qfj.
Module Qabs.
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
Import QT QU QN QQ.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import Qae QhS Qad QN QT Qa6 Qao Qbb Qgv Qab.
Import Parameters.
Import Qa7.
Import alignment.
Import Qau QaL QXi Qha QcI Qabp Qabq QtC Qfj Qbi.
Lemma Yd5M {F}(s t:state 64 F)hp stop row peer ns ord:Ybj s hp peer ->Ybj t stop(relocated_row row hp ns ord) ->Yau(YV peer)row ->Yau(YV peer)(relocated_row row hp ns ord).
Proof.
intros(Base&Width&Wide&Rep)(_&_&_&Min&Ak&An&Ao&End&pos&next&live&slots&Layout&_)Old.
pose proof Layout as((H&NR&OR) &KL&KN&_).
intros b len c n Seg Target;pose proof(YcF s hp _ _ _ _ Rep Base Wide b len Seg)as(_&_&Below).
destruct Target as[(-> & ->)|[(-> & ->)|[(-> & ->)|(-> & ->)]]].
- apply(Old b len(Yq row)88 Seg);left;auto.
- left;exact Below.
- left;cbn[relocated_row table_arrays_at array_keys array_nodes]in KN|-*;lia.
- left;cbn[relocated_row table_arrays_at array_keys array_nodes array_order]in KN,NR|-*;lia.
Qed.
Theorem Yd5N {F}(s t:state 64 F)hp r peer key value ret:YaR s hp r ->YaR s hp peer ->Yau(YV peer)r ->Yn s hp ->aligned 3 hp ->w2n hp<=w2n Yy ->w2n key+Yav r+7<=w2n(Yq r) ->mapped s ->Ya s(strlit "t")(Yq r) ->Ya s(strlit "key")key ->Ya s(strlit "value")value ->evaluate(Yh guestFn_htab_set,s)=(Some(panSem.Return ret),t) ->YaR t hp peer/\(YaR t hp r \/exists ns ord stop,Yn t stop/\aligned 3 stop/\ YaR t stop(relocated_row r hp ns ord) /\Yau(YV peer)(relocated_row r hp ns ord)).
Proof.
intros Row Peer Apart Ptr Al Limit Older M T K V Run.
pose proof(Yd5I s t hp r key value ret Row Ptr Limit Older M T K V Run)as W.
pose proof Peer as((Base&Width&Wide&Contents) &_).
split.
- apply(YeM s t hp peer Peer(proj1(evaluate_invariants _ _ _ _ Run))(proj1(proj2(proj2(evaluate_invariants _ _ _ _ Run))))).
intros b len c Seg Own;destruct(YcF s hp _ _ _ _ Contents Base Wide b len Seg)as(Low&Len&Top).
exact(W b len c Low Len Top(proj1(YfH _ _)Apart b len Seg)Own).
- destruct(Yd5J s t hp r key(Word value)ret Row Ptr Al Limit Older M T K V Run)as[Same|(ns&ord&stop&Hp&Align&New)].
+left;exact Same.
+right;exists ns,ord,stop;exact(conj Hp(conj Align(conj New(Yd5M s t hp stop r peer ns ord(proj1 Peer)(proj1 New)Apart)))).
Qed.
End Qabs.
Module Q4v.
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
Import QT QN.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QhS Qaa QN QT Qa6 Qao Qbb Qgv Qab.
Import Parameters.
Import Qa7.
Import alignment.
Import Qau QaL QXi Qha Qmk Qar QtC QG2.
Lemma Yd5O {F}(t:state 64 F)r hp ns ord stop base bytes:Ybj t stop(relocated_row r hp ns ord) ->w2n base+bytes<=w2n hp ->YU base bytes(Yq r)88 ->Yau(fun b n=>b=base/\n=bytes)(relocated_row r hp ns ord).
Proof.
intros(_&_&_&Min&Ak&An&Ao&End&pos&next&live&slots&Layout&_)Below Header.
pose proof Layout as((H&NR&OR) &KL&KN&_).
intros b len c n[-> ->]Target;destruct Target as[(-> & ->)|[(-> & ->)|[(-> & ->)|(-> & ->)]]].
- exact Header.
- left;exact Below.
- left;cbn[relocated_row table_arrays_at array_keys array_nodes]in KN|-*;lia.
- left;cbn[relocated_row table_arrays_at array_keys array_nodes array_order]in KN,NR|-*;lia.
Qed.
Lemma Yd5P r child:w2n child+280<=dimword 64 ->Yau(fun b n=>b=child/\n=280)r -> ~YER r(child+n2w 176)%w/\ ~YER r(child+n2w 272)%w.
Proof.
intros Room Apart;split;apply(Yd34 r child 280);try exact Apart;unfold YA;rewrite Yo by lia;lia.
Qed.
End Q4v.
Module QkU.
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
Import QT QN.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QhS QN QT Qa6 Qao Qbb Qgv Qab.
Import Parameters.
Import Qa7.
Import alignment.
Import Qau QXi Qha QcI.
Lemma Yrr {F}(s:state 64 F)hp stop r:w2n hp<=w2n stop ->YaR s hp r ->YaR s stop r.
Proof.
intros H((Base&W&S&Min&Ak&An&Ao&End&Rest) &Link).
exact(conj(conj Base(conj W(conj S(conj Min(conj Ak(conj An(conj Ao(conj(N.le_trans _ _ _ End H)Rest))))))))Link).
Qed.
End QkU.
Module Q1n.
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
Import QyQ.
Open Scope N_scope.
Import QN QT.
Import FrameIterationWork Qer.
Import Qvv Qa6 Qa3 Qa5 QJ.
Import ProtectedGlobal.
Import QQ Qab.
Local Opaque evaluate.
Import QaI Qba Qaf QG.
Import SourceSemantics.
Import Qah Qak Qbz Qco Qaq QaU QhK Qdu Qao.
Import asm.
Import panLang.
Import Qhk.
Import Parameters.
Import QY Qah Qaw.
Import SourceSemantics Parameters.
Import QFK Qxe QWs QaP Qdo Qhl Qyi QaMs Qa4 Qba QaMp Qyp QaMw Qkk QaMq QaMx QaN6 QDj QaL Qae Qau Qad.
Definition Yd5Q {F}(s:state 64 F)tab:=exists hp r,Yn s hp/\w2n hp<=w2n Yy/\Yq r=tab/\Ybj s hp r.
Lemma Yd5R {F}(s t:state 64 F)field holder tab key addr r:mapped s ->YEK s field holder tab key ->Yd5Q s tab ->w2n Yy<=w2n addr ->evaluate(Yh guestFn_htab_set,s)=(r,t) ->Yah r ->memory t addr=memory s addr.
Proof.
intros M Fields(hp&row&Ptr&Limit& <- &Row)High Run Flow.
destruct(YcNl s t r(proj1 M)Run Flow)as(rv& ->).
unfold YEK in Fields;destruct(YV6 field)as[[g off]name];destruct Fields as(_&_&_&T&K&V).
exact(YMN s t hp row key(n2w 1)rv Row Ptr Limit M T K V Run addr High).
Qed.
Definition Yd5S {F}(en:state 64 F)addr:=forall site s xs b ls rt,reached YaL en site s ->YN site(strlit "htab_set")xs ->QJ.entry_call s(strlit "htab_set")xs b ls rt ->forall field h tab key,YEK(set_locals ls(dec_clock s))field h tab key -> (YcPV(set_locals ls(dec_clock s))tab \/Yd5Q(set_locals ls(dec_clock s))tab) \/Yfs b(set_locals ls(dec_clock s))addr.
Theorem Yd5T input ctxt s0 k en addr initial:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in reached QG.entry_call start YaL en ->scratchStart<=w2n addr ->YgA en addr ->Yd5S en addr ->YcOc en addr initial.
Proof.
intros D start Root Floor Order Htab.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YQ guestAst _ s0 D)]).
assert(Base:base_addr start=n2w sourceBase)by exact(Yab _ _ _ D).
refine(YcP6 input ctxt s0 k en addr initial D Root Floor _ _).
- intros site xs Here u b ls rt r t Visit Prior Enter E Flow.
assert(Cu:code u=Yi)by(rewrite(Ymf _ _ _ _ Visit),(Ymf _ _ _ _ Root);exact(proj1 M)).
destruct(YcNh en u site xs(YJ _ _(proj1 M)_ _ Root)Visit Here)as(field& ->).
destruct(YBh u field b ls rt Cu Enter)as(-> &h&tab&key&Fields&_).
destruct(Htab _ _ _ _ _ _ Visit Here Enter field h tab key Fields)as[Layout|Writes].
+assert(Mu:mapped(set_locals ls(dec_clock u)))by(split;[exact Cu|change(memaddrs u=ordinaryDomain);rewrite(YbJ _ _ _ _ Visit),(YbJ _ _ _ _ Root);exact(proj2 M)]).
destruct Layout as[Fresh|Linked];unfold Ynj in*;[rewrite(YcPW _ t field h tab key addr r Mu Fields Fresh Floor E Flow)|rewrite(Yd5R _ t field h tab key addr r Mu Fields Linked Floor E Flow)];exact Prior.
+unfold Ynj in*;rewrite(YhB _(set_locals ls(dec_clock u))addr Cu Writes(_,_) (reached_root _ _) (Qbz.checked_callee _ _ _ _ _ _ Cu Enter)r t E);exact Prior.
- intros site xs Here u b ls rt r t Visit Prior Enter E Flow.
pose proof(reached_trans _ _ _ _ _ _ Root Visit)as All;assert(Lane:=YcP3 start u site xs _ ls rt M Base All Here Enter).
destruct(Order _ _ Visit(YbqP _ _ _ Here(or_intror eq_refl)))as[(lo&hi&_&Sp&Bound)(hp&fp&sp&Ptr&Ordered)].
assert(Arenas:YcOQ(set_locals ls(dec_clock u))addr).
{ destruct(proj2 Ptr)as(_&S);change(FLOOKUP(globals u)(strlit "scratch_ptr")=Some(ValWord sp))in S.
rewrite S in Sp;injection Sp as<-;exists hp,fp,sp;exact(conj Ptr(conj Ordered(proj2 Bound))). }
assert(Fields:YcOP(set_locals ls(dec_clock u))).
{ split;[|exact Lane];intros i e st val In Seen Read.
assert(Cs:code u=Yi)by exact(YJ _ _(proj1 M)_ _ All).
pose proof Enter as(vs&Args&Look&Tick);pose proof(Yak _ _ _ _ _ _ _ _ _ Cs decoder_code Look)as Eq;subst b.
exact(YcOa start u st site xs _ ls rt i e val(proj1 M) (YZA input ctxt s0 k D)All Here Enter Seen Read). }
unfold Ynj in*;rewrite(YcOS start u t site xs b ls rt r addr M Base All Here Enter Floor Arenas Fields E Flow);exact Prior.
Qed.
End Q1n.
Module Qabt.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QT QN QU Qao Qab Qib.
Open Scope N_scope.
Local Opaque Yi evaluate.
Import QrI QdP QZ.
Import asm.
Import QlW QaR QfC Qqm QJ QaK QaAo.
Lemma Yd5U {F} (s u t:state 64 F)tab current r:code s=Yi ->Ya s(strlit "t")tab ->Yao s tab 24 current ->YbXO s tab current ->Yan YOL s=true ->evaluate(truncate_body,dec_clock s)=(None,u) ->evaluate(YUL,s)=(r,t) ->r<>Some TimeOut ->Ya u(strlit "t")tab/\Yao u tab 24(current-n2w 1)%w.
Proof.
intros Code T Count Layout On Body Loop Good.
destruct(YaXy s u t r Code On Body Loop Good)as(args&ls&sh&entry&fin&_&Fr&_&Delete&Out&Arg).
pose proof(f_equal(@memory 64 F)Fr:memory entry=memory s)as Mem.
pose proof(f_equal(@memaddrs 64 F)Fr:memaddrs entry=memaddrs s)as Dom.
assert(CodeE:code entry=Yi)by(rewrite(f_equal(@code 64 F)Fr:code entry=code s);exact Code).
assert(CountE:Yao entry tab 24 current)by(unfold Yao,Yj;rewrite Dom,Mem;exact Count).
pose proof(YbXQ entry fin tab current CodeE(Arg tab T)CountE(YbXP s entry _ _ Mem Dom Layout)Delete)as New.
split;[unfold Ya;rewrite(proj1(YaXx(dec_clock s)u Code Body));exact T|].
unfold Yao,Yj;rewrite(f_equal(@memory 64 F)Out:memory u=memory fin),(f_equal(@memaddrs 64 F)Out:memaddrs u=memaddrs fin);exact New.
Qed.
End Qabt.
Module Qabu.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QT QN QU Qao Qab Qib.
Open Scope N_scope.
Local Opaque Yi evaluate.
Import QrI QdP QZ.
Import asm.
Import QlW Qbc QQ Qbu QaR Qap QaA QfC Qqm QJ QWl QaK Qr7 QaAo Qabt Qa2z QcI QaL Qau QkY Qbv Qa7 QTD.
Lemma Yd5V {F}(s:state 64 F)hp r:Ybj s hp r ->Yao s(Yq r)24(Y8(memory s)(Yq r)24).
Proof.
intros(_&_&_&_&_&_&_&_&pos&next&live&slots&Layout&_).
destruct Layout as(_&_&_&_&_&_&_&_&_& (D&Cell) &_);unfold Y8,Yj in*;rewrite Cell;exact(conj D Cell).
Qed.
Lemma Yd5W {F}(s:state 64 F)hp r current:Ybj s hp r ->Yj s(Yq r)24=Word current ->0<w2n current ->YbXO s(Yq r)current/\YaaG s(Yq r)(Yav r).
Proof.
intros(_&_&_&_&_&_&_&_&pos&next&live&slots&Layout&_&_&_&_&_&Shape)Cell Positive.
destruct Layout as(_&_&_&_&_&Len&_&_&Ns& (_&Count) &_);rewrite Cell in Count;injection Count as Eq;subst pos.
destruct Shape as[(Zero&_)|(Pos&root&tag&Index&_)].
{ rewrite Zero in Positive;change(0<0)in Positive;lia. }
split;[exact(YbXS _ _ _ _ _ _ _ _ _ _ Positive Index)|].
destruct Index as(_&_&_&_&_&_&Root& (Tree&Top&_) &_).
do 2 eexists;exists live,tag;split;[intros off w[E|[E|E]];injection E as -> ->;first[exact Len|exact Ns|exact Root]|auto].
Qed.
Theorem Yd5X {F}(start finish:state 64 F)hp row saved n price r k:YaR start hp row ->YaaA start(Yq row)saved n ->Yav row+32<dimword 64 ->Yaa0(YPu(n2w 1)(Yav row*8))(Yav row)=Some price ->evaluate(YUL,start)=(r,finish) ->r<>Some TimeOut ->source_work YF YUL start=Some k ->k<=7+(7+(27+price))*n.
Proof.
intros Live Header Fit Calc Run Good Work;set(tab:=Yq row)in*.
pose proof Header as(M0&T0&N0&_).
eapply(YnU YF YOL truncate_body(fun s j=>truncate_reached start s/\ evaluate(YUL,s)=(r,finish) /\ YaaA s tab saved j) (27+price)); [|exact(conj(truncate_first start) (conj Run Header))|exact Run|exact Good|exact Work].
intros s j v res u(Reach&Loop&Mapped&T&N&D&current&Cell& ->)Guard NZ Clock Body Ok.
pose proof(Yaa7 _ _ _ _ _ T N D Cell Guard NZ)as Above.
destruct(Yd4G start s hp row saved M0 T0 N0 Live Reach)as(_&_&_&Ready&Shape).
destruct(Yd5W s hp row current Ready Cell ltac:(lia))as(Layout&Ordered).
split;[intros h W;exact(YaaH(dec_clock s)tab(Yav row)price Mapped T Fit Ordered Calc res u h Body Ok W)|].
destruct res as[res|];[destruct res;try lia;exfalso;eapply Yaa8;exact Body|].
assert(On:Yan YOL s=true).
{ unfold Yan;rewrite Guard;cbn[ValWord];destruct(bool_decide(v=n2w 0))eqn:Z;[apply bool_decide_spec in Z;contradiction|].
destruct(clock s=?0)eqn:C;[apply N.eqb_eq in C;lia|reflexivity]. }
destruct(Yd5U s u finish tab current r(proj1 Mapped)T(conj D Cell)Layout On Body Loop Good)as(Tu&Du&New).
set(next:=(current-n2w 1)%w)in*.
assert(Rank:w2n next+1=w2n current)by(unfold next;rewrite word_sub_w2n by(apply WORD_LS;change(1<=w2n current);lia);change(w2n current-1+1=w2n current);lia).
destruct(YaXx(dec_clock s)u(proj1 Mapped)Body)as(Loc&_).
exists(w2n next-w2n saved);split;[lia|split;[eapply truncate_next;eassumption|]].
split.
{ change(evaluate(While YOL truncate_body,s)=(r,finish))in Loop;rewrite evaluate_eqn in Loop;cbn[evaluate_body]in Loop;rewrite Guard in Loop;cbn[ValWord]in Loop.
destruct(bool_decide(v=n2w 0))eqn:Z;[apply bool_decide_spec in Z;contradiction|];destruct(clock s=?0)eqn:X;[apply N.eqb_eq in X;lia|].
cbn[negb]in Loop;rewrite fix_clock_evaluate,Body in Loop;exact Loop. }
split;[exact(YI truncate_body(dec_clock s)u None Body Mapped)|split;[unfold Ya;rewrite Loc;exact T|split;[unfold Ya;rewrite Loc;exact N|]]].
split;[rewrite(proj1(evaluate_invariants _ _ _ _ Body));exact D|exists next;split;[exact New|reflexivity]].
Qed.
Theorem Yd5Y {F}(s:state 64 F)hp row saved price:mapped s ->Ya s(strlit "t")(Yq row) ->Ya s(strlit "n")saved ->YaR s hp row ->Yav row+32<dimword 64 ->Yaa0(YPu(n2w 1)(Yav row*8))(Yav row)=Some price ->Qb5.Ybr s(Yh guestFn_htab_truncate) (15+(7+(27+price))*(w2n(Y8(memory s)(Yq row)24)-w2n saved)).
Proof.
intros M T N Live Fit Calc.
set(excess:=w2n(Y8(memory s)(Yq row)24)-w2n saved).
replace(15+(7+(27+price))*excess)with(5+(1+((7+(7+(27+price))*excess)+2)))by lia.
apply YaaB;intros v Read t u k Run Good Work.
set(en:=set_var(strlit "stride")v s)in*.
apply(Yd5X en u hp row saved excess price t k);try assumption.
- apply(YiF s en hp row);[unfold en,Yl,set_var;destruct s;reflexivity|exact Live].
- destruct(Yd5V s hp row(proj1 Live))as(D&Cell).
split;[exact M|split;[apply Yat;[discriminate|exact T]|split;[apply Yat;[discriminate|exact N]|split;[exact D|eexists;split;[exact Cell|reflexivity]]]]].
Qed.
Definition Yd5Z size excess:=option_map(fun price=>15+(7+(27+price))*excess)(Yaa0(YPu(n2w 1)(size*8))size).
Theorem Yd5a {F}(s:state 64 F)hp row saved bound:mapped s ->Ya s(strlit "t")(Yq row) ->Ya s(strlit "n")saved ->YaR s hp row ->Yav row+32<dimword 64 ->Yd5Z(Yav row)(w2n(Y8(memory s)(Yq row)24)-w2n saved)=Some bound ->Qb5.Ybr s(Yh guestFn_htab_truncate)bound.
Proof.
intros M T N Live Fit Quote;unfold Yd5Z in Quote;destruct(Yaa0 _ _)as[price|]eqn:Q;[injection Quote as<-|discriminate].
exact(Yd5Y s hp row saved price M T N Live Fit Q).
Qed.
End Qabu.
Module Qabv.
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
Import QU QQ Qib QaaX QaaY QrI QaP Qa1 QT QN Qqm QaR Qaz Qbc.
Open Scope N_scope.
Local Opaque evaluate.
Import Qab QcI Qmk Qau QaP.
Lemma Yd5b {F}(s t:state 64 F)hp row:mapped s ->Ya s(strlit "t")(Yq row) ->YaR s hp row ->evaluate(truncate_body,s)=(None,t) ->YvP(YER row)(memory s)(memory t).
Proof.
intros M T Row Run;destruct(YaXx s t(proj1 M)Run)as(_&ret& (args&ls&sh&en&last&Lookup&At&Vars&Del&End&Tab) &_).
destruct(YiF s en hp row At Row)as(Ready&_).
assert(Code:code en=Yi)by(rewrite(f_equal(@code 64 F)At:code en=code s);exact(proj1 M)).
intros addr Out;rewrite(f_equal(@memory 64 F)End:memory t=memory last),(Ywu en last row hp ret Ready Code(Tab _ T)Del addr Out),(f_equal(@memory 64 F)At:memory en=memory s);reflexivity.
Qed.
Theorem Yd5c {F}(s t:state 64 F)hp row:mapped s ->Ya s(strlit "t")(Yq row) ->YaR s hp row ->evaluate(YUL,s)=(None,t) ->YaR t hp row/\YvP(YER row)(memory s)(memory t).
Proof.
remember(clock s)as fuel;revert s Heqfuel;induction fuel as[fuel IH]using(well_founded_induction N.lt_wf_0).
intros s ->Map T Row Run.
change(evaluate(While YOL truncate_body,s)=(None,t))in Run;rewrite evaluate_eqn in Run;cbn[evaluate_body]in Run.
destruct(eval s YOL)as[[[v]| | ]|]eqn:G;try discriminate Run.
destruct(negb(bool_decide(v=n2w 0)))eqn:Take in Run;[|injection Run as<-;split;[exact Row|intros a _;reflexivity]].
destruct(clock s=?0)eqn:C in Run;[discriminate Run|];rewrite fix_clock_evaluate in Run.
destruct(evaluate(truncate_body,dec_clock s))as[[exit|]u]eqn:Body in Run.
{ destruct exit;try discriminate Run;exfalso;first[exact(Yd16 _ _ Body)|exact(Yaa8 _ _ Body)]. }
assert(Dec:YaR(dec_clock s)hp row)by(apply(YiF s _ hp row);[unfold Yl,dec_clock;destruct s;reflexivity|exact Row]).
destruct(Yd4F(dec_clock s)u hp row Map T Dec Body)as(Loc&Next).
pose proof(Yd5b(dec_clock s)u hp row Map T Dec Body)as First.
pose proof(evaluate_clock _ _ _ _ Body)as Clock;change(clock u<=clock s-1)in Clock;apply N.eqb_neq in C.
destruct(IH(clock u)ltac:(lia)u eq_refl(YI _ _ _ _ Body Map)ltac:(unfold Ya;rewrite Loc;exact T)Next Run)as(Final&More).
split;[exact Final|intros addr Out;rewrite(More addr Out);exact(First addr Out)].
Qed.
Theorem Yd5d {F}(s t:state 64 F)hp row ret:mapped s ->Ya s(strlit "t")(Yq row) ->YaR s hp row ->evaluate(Yh guestFn_htab_truncate,s)=(Some(panSem.Return ret),t) ->YaR t hp row/\YvP(YER row)(memory s)(memory t).
Proof.
intros M T Row Run.
destruct(returned_decl _ _ _ _ _ _ _ Run)as(v&fin&_&Tail& ->).
set(entry:=set_var(strlit "stride")v s)in*.
destruct(YdE YUL(panLang.Return(panLang.Const(n2w 0)))entry fin ret(fun a b w=>Yd1B YOL truncate_body a b w eq_refl)Tail)as(u&Loop&End).
rewrite evaluate_eqn in End;cbn[evaluate_body eval]in End;destruct(_<=?_)in End;[injection End as _<-|discriminate End].
assert(RowEn:YaR entry hp row)by(apply(YiF s entry hp row);[unfold entry,Yl,set_var;destruct s;reflexivity|exact Row]).
destruct(Yd5c entry u hp row M(Yat s(strlit "stride")v(strlit "t")_ ltac:(discriminate)T)RowEn Loop)as(L&W).
split;[apply(YiF u _ hp row);[unfold Yl,empty_locals;destruct u;reflexivity|exact L]|exact W].
Qed.
End Qabv.
Module Qabw.
Import Base Classical.
Import words.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import Ast.
Import QN QT QU QQ QJ QaMy Qib Qbv QaP.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QbY QsH Qlg Qao Qap QaA Qqm QabA QcI Qabv Qabu Qmk Qau Qa2z Qr7 Qab.
Theorem Yd5e {F}(s t:state 64 F)child ti ni hp row price k:mapped s ->Ya s(strlit "child")child ->Yq row=Y8(memory s)child ti ->YaR s hp row ->Yav row+32<dimword 64 ->Yaa0(YPu(n2w 1)(Yav row*8))(Yav row)=Some price ->evaluate(YXr ti ni,s)=(None,t) ->source_work YF(YXr ti ni)s=Some k ->locals t=locals s/\YaR t hp row/\YvP(YER row)(memory s)(memory t) /\ k<=24+(7+(27+price))*Yd4C(memory s)child ti ni.
Proof.
intros Map Child Addr Live Fit Calc Run Work.
set(tab:=Y8(memory s)child ti)in*;set(saved:=Y8(memory s)child ni).
destruct(YCQ _ _ _ _ _ Run Work)as(vs&b&ls&sh&rv&z&j&Args&L&Call&J& -> & ->).
change(extra.OPT_MMAP(eval s)[YlK ti;YlK ni]=Some vs)in Args;cbn[extra.OPT_MMAP]in Args.
destruct(eval s(YlK ti))as[x|]eqn:A;try discriminate Args.
destruct(eval s(YlK ni))as[y|]eqn:B;try discriminate Args;injection Args as<-.
destruct(YcPG s child ti x Child A)as(_& ->);destruct(YcPG s child ni y Child B)as(_& ->).
unfold lookup_code in L;rewrite(proj1 Map),truncate_decl in L;destruct(_&&_)%bool in L;[injection L as<- <- <-|discriminate L].
lazymatch type of Call with evaluate(_,?st)=_=>set(en:=st)in*end.
assert(Row:YaR en hp row)by(apply(Yid s en hp row);[reflexivity|reflexivity|reflexivity|exact Live]).
assert(Tab:Ya en(strlit "t")(Yq row))by(rewrite Addr;reflexivity).
pose proof(Yd5Y en hp row saved price Map Tab eq_refl Row Fit Calc(Some(panSem.Return rv))z j Call ltac:(discriminate)J)as Bound.
destruct(Yd5d en z hp row rv Map Tab Row Call)as(Kept&Frame).
split;[reflexivity|split;[apply(Yid z _ hp row);[reflexivity|reflexivity|reflexivity|exact Kept]|split;[exact Frame|]]].
unfold Yd4C;fold tab saved;change(9+j<=24+(7+(27+price))*(w2n(Y8(memory s)tab 24)-w2n saved)).
change(j<=15+(7+(27+price))*(w2n(Y8(memory s)(Yq row)24)-w2n saved))in Bound;rewrite Addr in Bound;lia.
Qed.
End Qabw.
Module QDR.
Import Base Classical.
Import words.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QG QN QT QU QQ QJ Qac QaY Qib Qaab Qbv QaP.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QbY Qao Qap QaA Qqm QaAW QabA QcI Qfj Qmk Qau Qab Qabw Qa7 QabB QaMz.
Definition Yd5f {F}(start:state 64 F):=forall s child,reached QG.entry_call start(Yh guestFn_rollback_child_access)s ->Ya s(strlit "child")child ->exists hp account storage,~YER account(child+n2w 176)%w/\ Yq account=Y8(memory s)child 168/\Yq storage=Y8(memory s)child 176/\ Yav account=20/\Yav storage=52/\YaR s hp account/\YaR s hp storage/\ Yau(YV storage)account.
Theorem Yd5g {F}(start:state 64 F):mapped start ->Yd5f start ->YcPI start.
Proof.
intros Map Rows caller child ti ni entry Prefix Ch Reach Mem m tab saved T N Paid Live.
assert(J:exists bytes,@Yd1G F tab bytes m).
{ unfold tab,m;destruct Prefix as[(-> & -> &Here)|(-> & -> &s&Here&A)].
- destruct(Rows caller child Here Ch)as(hp&account&storage&Outside&Ac&St&A20&S52&AR&SR&Away).
rewrite<-Ac;eexists;apply Yd4E;exact(proj2 AR).
- assert(C:Ya s(strlit "child")child)by(unfold Ya in*;rewrite(Yh8 _ _ _ _ A)in Ch;exact Ch).
destruct(Rows s child Here C)as(hp&account&storage&Outside&Ac&St&A20&S52&AR&SR&Away).
pose proof(path_mapped _ _ _ _ Map Here)as M.
destruct(YaD YF(YXr 168 264)s)as(j&J).
destruct(Yd5e s caller child 168 264 hp account 8234 j M C Ac AR ltac:(rewrite A20;reflexivity)ltac:(rewrite A20;vm_compute;reflexivity)A J)as(Loc&AM&Write&AC).
pose proof(Yd5L s caller hp account storage SR Away(proj1(evaluate_invariants _ _ _ _ A))(proj1(proj2(proj2(evaluate_invariants _ _ _ _ A))))Write)as SM.
assert(Slot:Y8(memory caller)child 176=Y8(memory s)child 176).
{ unfold Y8;f_equal;exact(Write _ Outside). }
rewrite Slot,<-St;eexists;apply Yd4E;exact(proj2 SM). }
destruct J as(bytes&Journal).
destruct(Yd4D tab bytes saved m Journal)as(fuel&n&Calc&Cap&Delta).
left;eexists _,_,n;split;[exact Calc|rewrite reflected_heap_node_limit in Cap;change(N.of_nat n<=18446744073709551616);lia].
Qed.
End QDR.
Module Qds.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QT QN Qcd Qbd QaP Qao Qer QaI FrameIterationWork QJ Qab.
Open Scope N_scope.
Import Parameters.
Import QmE Qbs Qag ProtectedGlobal.
Definition YmO:=List.map strlit["heap_ptr";"bs";"ts"].
Example table_helper_keys:forallb(fun k=>forallb(entry_ok k(Ydx Yd38))(functions guestAst))YmO=true.
Proof. vm_compute;reflexivity. Qed.
Local Opaque dispatcher evaluate Yi.
End Qds.
Module QMH.
Import Qat.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ QaN Qc4 QU ProtectedGlobal.
Open Scope N_scope.
Import Parameters.
Import QQ QaX.
Import SourceSemantics.
Import QaT.
Local Opaque guestAst Yi.
Import lemmas.
Import QZ QU QgU QbX Qab Qau Qfq Qa0 Qa7 Qar.
Import alignment.
Import QcJ QbC Qez QbA Qck Qj8.
Lemma Yd5h {F}(s t:state 64 F)bs pl rows n bo arr tx log builder addr:mapped s ->Ya2 s bs pl rows n bo arr tx log builder ->96<=w2n addr ->w2n addr+20<=w2n bs ->Ya s(strlit "addr")addr ->evaluate(Yd5 8 "addr",s)=(None,t) ->Ya2 t bs pl rows n bo arr tx log builder/\ forall b len a,YdC(Ybz bs pl rows n log bo arr builder tx)tx b len ->YA b len a ->memory t a=memory s a.
Proof.
intros M G Low High Addr Run;pose proof G as(hp&old&fresh&H&Al&End&BsFit&TxFit&Bs&Ts&Block&Tx&Unique&Gr&Bounds).
set(row:=Build_record_table 8 20 24 32).
assert(Member:List.In row tx_rows)by(left;reflexivity).
destruct(Ybo s tx tx_rows fresh row Tx Member)as(pre&item&post&_& (Slot&_)).
destruct(YlX s t 8 "addr" tx(Yq item)addr(proj1 M)Ts Slot Addr Run)as(en&fin&rv&T&K&V&Entry&Body&Exit).
assert(Ge:Ya2 en bs pl rows n bo arr tx log builder)by(change(Ya2(Yl en)bs pl rows n bo arr tx log builder);rewrite Entry;exact G).
assert(Se:Yj en tx(record_offset row)=Word(Yq item))by(change(Yj(Yl en)tx(record_offset row)=Word(Yq item));rewrite Entry;exact(proj2 Slot)).
assert(Me:mapped en)by(change(mapped(Yl en));rewrite Entry;exact M).
assert(Fit:w2n bs+80<=dimword 64)by(pose proof(w2n_lt tx);lia).
destruct(YcyW en fin bs pl rows n bo arr tx log builder row(Yq item)addr(n2w 1)rv Ge Member Se Me T K V ltac:(change(w2n addr+20<=dimword 64);lia) (Yyk bs pl rows n log bo arr builder tx addr 20 Low High Fit)Body)as(Done&Words).
split;[change(Ya2(Yl t)bs pl rows n bo arr tx log builder);rewrite Exit;exact Done|].
intros b len a O C;change(memory(Yl t)a=memory(Yl s)a);rewrite Exit,<-Entry;exact(Words b len a O C).
Qed.
End QMH.
Module QyB.
Import Qat QjB QcJ Qay Qai.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ QaN Qc4 QU ProtectedGlobal.
Open Scope N_scope.
Import Parameters.
Import QQ Qgj QgK QaX QG Qae Qad.
Import SourceSemantics.
Import Qac Qah QaT QG.
Local Opaque guestAst Yi.
Import lemmas.
Import Qaw QU Qax Qac QgU QaD QbX Qab Qay Qau Qfq Qa7 Qar.
Import alignment.
Import QcJ QbC Qez Qck QhD QbJ QMH Qo4 QjD Qr3 Qsa QHz Qbl.
Lemma returning_ext_target {F}(s t:state 64 F)ret:code s=Yi ->evaluate(Y6x,s)=(Some(panSem.Return ret),t) ->exists target,Ya s(strlit "target")target.
Proof.
intros C Run;change(evaluate(DecCall(strlit "code")(Comb[One;One])(strlit "ext_code_of")[Var Local(strlit "target")](local_tail Y6x),s)=(Some(panSem.Return ret),t))in Run.
destruct(Ybd _ _ _ _ _ _ _ _ Run)as(vs&pc&ls&rt&v&z&u&Args&Look&_).
cbn[extra.OPT_MMAP eval]in Args;destruct(FLOOKUP(locals s)(strlit "target"))as[arg|]eqn:Arg;[injection Args as<-|discriminate Args].
assert(Fn:FLOOKUP Yi(strlit "ext_code_of")=Some([(strlit "addr",One)],(Yh guestFn_ext_code_of,Comb[One;One])))by(vm_compute;reflexivity).
unfold lookup_code in Look;rewrite C,Fn in Look;destruct(_&&_)%bool eqn:Check;[|discriminate Look].
apply andb_true_iff in Check as(_&Sh);apply bool_decide_spec in Sh;inversion Sh as[|a a' l l' Shape Nil];subst.
destruct(YfC arg(eq_sym Shape))as[target ->];exists target;exact Arg.
Qed.
Import QD5.
Definition Yd5i {F}(sys codefin fin:state 64 F)(ret:v 64):Prop:=exists ready last,reached(Yh guestFn_process_unchecked_system_transaction)sys YlY ready/\Yl ready=Yl codefin/\evaluate(YlY,ready)=(Some(panSem.Return ret),last) /\Yl fin=Yl last/\clock fin=clock last.
Definition Yd5j {F}(sys result fin:state 64 F)(target:word 64)(ret:v 64):Prop:=exists lookup codefin cv,reached(Yh guestFn_process_unchecked_system_transaction)sys(Yh guestFn_get_code)lookup/\ evaluate(Yh guestFn_get_code,lookup)=(Some(panSem.Return cv),codefin) /\Ya lookup(strlit "addr")target/\Yd5i sys codefin fin ret/\ forall hp,Yn result hp ->w2n hp<=w2n Yy ->exists next,Yn lookup next/\w2n hp<=w2n next<=w2n Yy/\FLOOKUP(globals lookup)(strlit "ts")=FLOOKUP(globals result)(strlit "ts") /\memaddrs lookup=memaddrs result/\be lookup=be result/\(forall a,w2n a+8<=w2n hp ->memory lookup a=memory result a).
Theorem Yd5k input ctxt s0 k sys fin lower bs pl rows n bo arr ret:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in reached QG.entry_call start(Yh guestFn_process_unchecked_system_transaction)sys ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->lower<=clock sys ->evaluate(Yh guestFn_process_unchecked_system_transaction,sys)=(Some(panSem.Return ret),fin) ->sourceBase<=w2n bs ->FLOOKUP(globals sys)(strlit "bs")=Some(ValWord bs) ->YGD sys bs pl rows n bo arr ->exists mid mark after target tx log builder,evaluate(Qc0.fresh_tx_call,sys)=(None,mid) /\ Ya sys(strlit "target")target/\Yl mark=Yl mid/\Ya mark(strlit "addr")target/\ evaluate(Yd5 8 "addr",mark)=(None,after) /\Ya2 after bs pl rows n bo arr tx log builder/\ (forall b len a,YdC(Ybz bs pl rows n log bo arr builder tx)tx b len ->YA b len a ->memory after a=memory mid a) /\ w2n(YD bs)+64<=w2n tx/\96<=w2n target/\w2n target+24<=w2n bs/\reached(Yh guestFn_process_unchecked_system_transaction)sys(YnA(Yh guestFn_get_account_optional))after/\exists result value,evaluate(YnA(Yh guestFn_get_account_optional),after)=(Some(panSem.Return value),result) /\Yd5j sys result fin target ret.
Proof.
intros D start At U P Cut Run Base Bs Init;assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YQ guestAst _ s0 D)]).
pose proof(path_mapped _ _ _ _ M At)as Ms;pose proof(Yab _ _ _ D)as Bs0.
change(evaluate(Seq Qc0.fresh_tx_call Y6x,sys)=(Some(panSem.Return ret),fin))in Run.
destruct(YaE Qc0.fresh_tx_call _ _ _ _ eq_refl Run)as(mid&Fresh&Tail).
assert(R:reached QG.entry_call start Qc0.fresh_tx_call sys)by(eapply reached_child;[exact At|apply seq_left_run]).
destruct(Ycxb start sys mid lower bs pl rows n bo arr M Bs0 R U P Cut Fresh Base Bs Init)as(tx&log&builder&Ready).
assert(EndKey:w2n(YD bs)+64<=w2n tx).
{ pose proof Init as(h&lo&b&buf&olds&Ptr&_&_&_&_&_&_&_&_&Bounds).
pose proof Ready as(stop&old&new&_&_&_&_&_&_&Ts&_).
destruct(Ytq start sys mid lower M Bs0 R U P Cut Fresh)as(v&H&T&_).
unfold Yn in H;rewrite Ptr in H;injection H as<-;rewrite Ts in T;injection T as<-.
apply(proj2(proj2(Bounds(YD bs)64 ltac:(right;right;right;left;left;left;split;reflexivity)))).
}
pose proof(YI _ _ _ _ Fresh Ms)as Mm.
destruct(returning_ext_target mid fin ret(proj1 Mm)Tail)as(target&Key).
assert(KeyS:Ya sys(strlit "target")target).
{ destruct(Ydi sys mid None _ _ Fresh)as(sub&lk&rk&vk&fk&En&Body&Fr&Names).
unfold Ya in Key|-*;rewrite Names in Key;exact Key. }
destruct(YcRU start sys target(proj1 M)At KeyS)as(g&Member&Actual).
destruct(YcRX start sys g M Bs0 At Member)as(ptr&G&Lo&_);rewrite Actual in G;injection G as<-.
destruct(Y9W input ctxt s0 k sys target D At KeyS)as(owner&B&Hi);rewrite Bs in B;injection B as<-.
assert(Fn:FLOOKUP(code mid)(strlit "ext_code_of")=Some([(strlit "addr",One)],(Yh guestFn_ext_code_of,Comb[One;One])))by(rewrite(proj1 Mm);vm_compute;reflexivity).
change(evaluate(DecCall(strlit "code")(Comb[One;One])(strlit "ext_code_of")[Var Local(strlit "target")](local_tail Y6x),mid)=(Some(panSem.Return ret),fin))in Tail.
assert(Mid:reached(Yh guestFn_process_unchecked_system_transaction)sys Y6x mid)by(eapply reached_child;[apply reached_root|exact(seq_right_run _ _ _ _ Fresh)]).
destruct(YLm _ _ _ _ _ _ _ _ _ _ Mid Tail)as(vs&pc&ls&rt&ev&ef&last&Args&Look&SiteEx&Call&Post&Running&Exit).
cbn[extra.OPT_MMAP eval]in Args;rewrite Key in Args;injection Args as<-.
unfold lookup_code in Look;rewrite Fn in Look;destruct(_&&_)%bool in Look;[injection Look as<- <- <-|discriminate Look].
destruct(YctP _ _ _ _ target ev SiteEx(proj1 Mm)eq_refl Call)as(mark&after&result&value&lookup&codefin&cv&Addr&Frame&Mark&AfterAt&After&Site&Code&CodeKey&Ef&Credit&Slice&Memory&Carry).
assert(Done:Yd5i sys codefin fin ret).
{ lazymatch type of Running with evaluate(_,?ready)=_=>exists ready,last end;split;[exact Post|split;[exact Ef|split;[exact Running|split;[exact Exit|]]]].
destruct(Ybd _ _ _ _ _ _ _ _ Tail)as(vs1&b1&ls1&rt1&val1&end1&last1&A1&L1&E1&T1&Close).
cbn[extra.OPT_MMAP eval]in A1;rewrite Key in A1;injection A1 as<-.
unfold lookup_code in L1;rewrite Fn in L1;destruct(_&&_)%bool in L1;[injection L1 as<- <- <-|discriminate L1].
rewrite Call in E1;injection E1 as<- <-;change(evaluate(YlY,set_var(strlit "code")ev(set_locals(locals mid)ef))=(Some(panSem.Return ret),last1))in T1;change(evaluate(YlY,set_var(strlit "code")ev(set_locals(locals mid)ef))=(Some(panSem.Return ret),last))in Running;rewrite Running in T1;injection T1 as<-;now rewrite Close.
}
assert(Cont:Yd5j sys result fin target ret)by(exists lookup,codefin,cv;split;[exact Site|split;[exact Code|split;[exact CodeKey|split;[exact Done|intros hp;exact(Memory hp Mm)]]]]).
assert(Gm:Ya2 mark bs pl rows n bo arr tx log builder)by(change(Ya2(Yl mark)bs pl rows n bo arr tx log builder);rewrite Frame;exact Ready).
assert(Map:mapped mark)by(change(mapped(Yl mark));rewrite Frame;exact Mm).
destruct(Yd5h mark after bs pl rows n bo arr tx log builder target Map Gm ltac:(unfold sourceBase in Lo;lia)ltac:(lia)Addr Mark)as(Result&Kept).
exists mid,mark,after,target,tx,log,builder;split;[exact Fresh|split;[exact KeyS|split;[exact Frame|split;[exact Addr|split;[exact Mark|split;[exact Result|]]]]]].
split;[|split;[exact EndKey|split;[unfold sourceBase in Lo;lia|split;[exact Hi|split;[exact AfterAt|exists result,value;auto]]]]].
intros b len a O Cell;rewrite(Kept b len a O Cell);change(memory(Yl mark)a=memory mid a);rewrite Frame;reflexivity.
Qed.
End QyB.
Module Q7j.
Import Qay QaW Qai.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ QaN Qc4 QU ProtectedGlobal.
Open Scope N_scope.
Import Parameters.
Import QQ Qgj QgK QaX QG Qae.
Import SourceSemantics.
Import Qah QaT QG.
Local Opaque guestAst.
Local Transparent Yi.
Import lemmas.
Import Qaw QU QgU QbX Qab Qay Qau Qfq Qa0 Qa7.
Import alignment.
Import QbC Qck QbJ QMH Qr3 Qsa Qbl QyB Qxq QAn QcQ Q6r QjB.
Theorem Yd5l input ctxt s0 k sys fin lower bs pl rows n bo arr ret:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in reached QG.entry_call start(Yh guestFn_process_unchecked_system_transaction)sys ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->lower<=clock fin ->evaluate(Yh guestFn_process_unchecked_system_transaction,sys)=(Some(panSem.Return ret),fin) ->sourceBase<=w2n bs ->FLOOKUP(globals sys)(strlit "bs")=Some(ValWord bs) ->YGD sys bs pl rows n bo arr ->exists st last rv target tx log builder,reached(Yh guestFn_process_unchecked_system_transaction)sys block_lookup_tail st/\ evaluate(block_lookup_tail,st)=(Some(panSem.Return rv),last) /\lower<=clock last/\ Ya st(strlit "addr")target/\w2n(YD bs)+64<=w2n tx/\96<=w2n target/\w2n target+24<=w2n bs/\Ya2 st bs pl rows n bo arr tx log builder/\ (exists owner,Yn sys owner/\ (112<=w2n owner ->block_prefix_frame sys st owner)) /\ exists result,Yl result=Yl last/\Yd5j sys result fin target ret.
Proof.
intros D start At U P Cut Run Base Bs Init;assert(M:mapped start).
{ split;[change(code s0=Yi);unfold Yi;exact(evaluate_decls_functions _ guestAst s0 D)|exact(YQ guestAst _ s0 D)]. }
destruct(Yd5k input ctxt s0 k sys fin lower bs pl rows n bo arr ret D At U P ltac:(pose proof(evaluate_clock _ _ _ _ Run);lia)Run Base Bs Init)as(mid&mark&after&target&tx&log&builder&Fresh&Target&Frame&Addr&Mark&Group&_&KeyEnd&Low&High&AfterAt&result&value&Tail&Cont).
destruct(ProofBatch0049.Qxq.YcaQ start sys mid mark after target M(Yab _ _ _ D)At Fresh Frame Addr Mark)as(owner&hp&src&frontier&Ma&OwnerLo&Span&Span' &Hi&Ts&H&Src&Live&Later).
set(wr:=Build_record_table 16 20 24 32).
destruct(Later wr ltac:(unfold wr;cbn[tx_rows List.tl List.In];tauto)ltac:(reflexivity|| (vm_compute;discriminate)))as(tab&stop& (Field&Fit&ks&ns&ord&half&Lay&Head&Empty&_) &_).
assert(AddrA:Ya after(strlit "addr")target).
{ destruct(Ydi mark after None _ _ Mark)as(pc&l&sh&v&m&Ent&Ev&Eq&Names);unfold Ya;rewrite Names;exact Addr. }
destruct(Ycu2 _ _ after result owner tab target value AfterAt(proj1 Ma)Ts Field Empty AddrA Tail)as(second&st&last&rv&SecondAddr&Entry&Second&St&Read&Final).
assert(Ms:mapped second)by(change(mapped(Yl second));rewrite Entry;exact Ma).
assert(Gs:Ya2 second bs pl rows n bo arr tx log builder)by(change(Ya2(Yl second)bs pl rows n bo arr tx log builder);rewrite Entry;exact Group).
destruct(Yd5h second st bs pl rows n bo arr tx log builder target Ms Gs Low ltac:(lia)SecondAddr Second)as(Post&Keep).
assert(AddrS:Ya st(strlit "addr")target).
{ destruct(Ydi second st None _ _ Second)as(pc&l&sh&v&m&Ent&Ev&Eq&Names);unfold Ya;rewrite Names;exact SecondAddr. }
pose proof(YaP _ _ _ _ St)as End;rewrite Run,Read in End;cbn[snd]in End.
assert(Enough:lower<=clock last)by lia.
assert(SecondOwner:FLOOKUP(globals second)(strlit "ts")=Some(ValWord owner)).
{ change(FLOOKUP(globals(Yl second))(strlit "ts")=Some(ValWord owner));now rewrite Entry. }
assert(SecondHeap:Yn second hp).
{ change(Yn(Yl second)hp);now rewrite Entry. }
pose proof(YcuD start sys mid mark after second st target lower owner hp M(Yab _ _ _ D)At Fresh Frame Addr Mark Entry SecondAddr Second SecondOwner SecondHeap U P ltac:(pose proof(evaluate_clock _ _ _ _ Run);lia))as Old.
exists st,last,rv,target,tx,log,builder;split;[exact St|split;[exact Read|split;[exact Enough|]]].
split;[exact AddrS|split;[exact KeyEnd|split;[exact Low|split;[exact High|split;[exact Post|]]]]].
split;[exists owner;exact Old|exists result;exact(conj Final Cont)].
Qed.
Theorem Yd5m input ctxt s0 k sys fin lower bs pl rows n bo arr ret:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in reached QG.entry_call start(Yh guestFn_process_unchecked_system_transaction)sys ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->lower<=clock fin ->evaluate(Yh guestFn_process_unchecked_system_transaction,sys)=(Some(panSem.Return ret),fin) ->sourceBase<=w2n bs ->FLOOKUP(globals sys)(strlit "bs")=Some(ValWord bs) ->YGD sys bs pl rows n bo arr ->exists st last rv target tx log builder,reached(Yh guestFn_process_unchecked_system_transaction)sys block_lookup_tail st/\ evaluate(block_lookup_tail,st)=(Some(panSem.Return rv),last) /\lower<=clock last/\ Ya st(strlit "addr")target/\w2n(YD bs)+64<=w2n tx/\96<=w2n target/\w2n target+24<=w2n bs/\Ya2 st bs pl rows n bo arr tx log builder/\exists result,Yl result=Yl last/\Yd5j sys result fin target ret.
Proof.
intros D start At U P Cut Run Base Bs Init.
destruct(Yd5l input ctxt s0 k sys fin lower bs pl rows n bo arr ret D At U P Cut Run Base Bs Init)as(st&last&rv&target&tx&log&builder&Site&Read&Enough&Addr&Order&Lo&Hi&Post&_&Continuation).
exists st,last,rv,target,tx,log,builder;exact(conj Site(conj Read(conj Enough(conj Addr(conj Order(conj Lo(conj Hi(conj Post Continuation)))))))).
Qed.
End Q7j.
Module QpQ.
Import Qai.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ Qaf QaN Qag Qc4 ProtectedGlobal.
Open Scope N_scope.
Import Parameters.
Import QQ QaX QG Qae Qaq.
Import SourceSemantics.
Import Qah QaT QG.
Local Opaque guestAst Yi.
Import lemmas.
Import Qaw QgU Qan Qcr Qag QbX Qab Qau Qfq Qa7.
Import alignment.
Import Qck Qho QlI QgF Qaq Qci Qd6 Qcr Qg5 Qhu QcR QcQ.
Import alignment.
Import QhN.
Theorem Yd5n input ctxt s0 k en last lower bs pl rows n bo arr tx log builder nib rv:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in reached QG.entry_call start after_block_read en ->FLOOKUP(globals en)YaF=Some(ValWord nib) ->w2n nib+64<=w2n bs ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->Ya2 en bs pl rows n bo arr tx log builder ->w2n YG<=w2n bs ->evaluate(after_block_read,en)=(Some(panSem.Return rv),last) ->lower<=clock last ->Ya2 last bs pl rows n bo arr tx log builder.
Proof.
intros D start At Nib Nlo U P G Floor Run Time.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YQ guestAst _ s0 D)]).
pose proof(Yab _ _ _ D)as Base;pose proof(YJ _ _(proj1 M)_ _ At)as C.
pose proof G as(hp&old&fresh&Hp&Al&Hi&BsFit&TxFit&Bs&Ts&Block&Tx&Unique&Gr&Bounds).
assert(Old:forall x,w2n bs<=w2n x ->w2n x+8<=w2n hp ->memory last x=memory en x).
{ intros x L H;apply(YkD en last x rv C);[|exact Run].
apply(initialized_witness_word input ctxt s0 k en last hp nib x lower rv D At Hp Hi H Nib);try assumption;lia. }
destruct(YhV after_block_read en last(w2n hp)rv C eq_refl eq_refl eq_refl(ex_intro _ hp(conj Hp(conj(N.le_refl _)Hi)))Run)as(next&H&Span).
assert(Range:YgD en).
{ exists hp;split;[exact Hp|unfold Yuj;change(w2n hp<=scratchStart)in Hi;assert(sourceBase<=w2n YG)by(vm_compute;discriminate);split;[lia|exact(conj Hi Al)]]. }
destruct(YwY QG.entry_call start 0(proj1 M)Base(Ywd start M Base)(after_block_read,en)At eq_refl _ _ Run Logic.I(N.le_0_l _)Range)as(other&Ptr&_&_&Align).
unfold Yn in H;rewrite H in Ptr;injection Ptr as<-.
destruct(evaluate_invariants _ _ _ _ Run)as(Dom&_&Byte&_).
assert(Gl:Y4E en last).
{ intros g In;pose proof witness_withdrawal_globals as All;rewrite forallb_forall in All;specialize(All g In);apply andb_true_iff in All as(OK&Check);exact(Yap _ _ OK(_,en)C Check _ _ Run). }
apply(Yd2z en last bs pl rows n bo arr tx log builder hp next G Hp H Align Span);try assumption;apply Gl;unfold Yxu;cbn[List.map List.In];tauto.
Qed.
End QpQ.
Module QJB.
Import Qai.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ QaN Qc4 ProtectedGlobal.
Open Scope N_scope.
Import Parameters.
Import QY Qgj QaX QG.
Import SourceSemantics.
Import QaT QG.
Local Opaque guestAst Yi.
Import lemmas.
Import QgU Qan QbX Qab Qau Qfq Qa7.
Import alignment.
Import Qck QcQ QlB.
Import alignment.
Import QpQ.
Theorem Yd5o input ctxt s0 k sys en last lower bs pl rows n bo arr tx log builder rv:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in reached QG.entry_call start(Yh guestFn_process_unchecked_system_transaction)sys ->reached(Yh guestFn_process_unchecked_system_transaction)sys after_block_read en ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->Ya2 en bs pl rows n bo arr tx log builder ->w2n YG<=w2n bs ->evaluate(after_block_read,en)=(Some(panSem.Return rv),last) ->lower<=clock last ->Ya2 last bs pl rows n bo arr tx log builder.
Proof.
intros D start Sys Site U P G Floor Run Time.
pose proof G as(hp&old&fresh&_&_&_&_&_&Bs&_).
destruct(Ycv6 input ctxt s0 k sys after_block_read en D Sys Site)as(owner&nib&B&Nib&Nlo).
rewrite Bs in B;injection B as<-.
exact(Yd5n input ctxt s0 k en last lower bs pl rows n bo arr tx log builder nib rv D(reached_trans _ _ _ _ _ _ Sys Site)Nib Nlo U P G Floor Run Time).
Qed.
End QJB.
Module Q66.
Import QaW Qai.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ QaN Qc4 QU ProtectedGlobal.
Open Scope N_scope.
Import Parameters.
Import QQ QY Qgj QgK QaX QG.
Import SourceSemantics.
Import Qac Qah QaT QG.
Local Opaque guestAst Yi.
Import lemmas.
Import QU Qac QgU Qan QbX Qab Qau Qfq Qa7.
Import alignment.
Import Qck QcQ.
Import alignment.
Import QJB Qvu QjH.
Theorem Yd5p input ctxt s0 k sys st last lower bs pl rows n bo arr tx log builder target rv:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in reached QG.entry_call start(Yh guestFn_process_unchecked_system_transaction)sys ->reached(Yh guestFn_process_unchecked_system_transaction)sys block_lookup_tail st ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->Ya2 st bs pl rows n bo arr tx log builder ->w2n YG<=w2n bs ->Ya st(strlit "addr")target ->96<=w2n target ->w2n target+20<=w2n bs ->evaluate(block_lookup_tail,st)=(Some(panSem.Return rv),last) ->lower<=clock(snd(evaluate(Yh guestFn_process_unchecked_system_transaction,sys))) ->Ya2 last bs pl rows n bo arr tx log builder.
Proof.
intros D start Sys Site U P G Floor Addr Low High Run Time.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YQ guestAst _ s0 D)]).
pose proof(path_mapped _ _ _ _ M(reached_trans _ _ _ _ _ _ Sys Site))as Ms.
destruct(Yqj _ _ st last target rv Site(proj1 Ms)Addr Run)as[Eq|(en&fin&before&done_&v&AtMark&Entry&Key&Mark&Next&_&AtW&Read&Exit)].
- change(Ya2(Yl last)bs pl rows n bo arr tx log builder);rewrite Eq;exact G.
- assert(MarkG:Ya2 en bs pl rows n bo arr tx log builder)by(change(Ya2(Yl en)bs pl rows n bo arr tx log builder);rewrite Entry;exact G).
assert(Me:mapped en)by(change(mapped(Yl en));rewrite Entry;exact Ms).
destruct(Yd3M en fin bs pl rows n bo arr tx log builder target v Me MarkG Low High Key Mark)as(Fin&Kept).
assert(Gw:Ya2 before bs pl rows n bo arr tx log builder)by(change(Ya2(Yl before)bs pl rows n bo arr tx log builder);rewrite Next;exact Fin).
pose proof(YaP _ _ _ _ AtW)as End;rewrite Read in End;cbn[snd]in End.
pose proof(Yd5o input ctxt s0 k sys before done_ lower bs pl rows n bo arr tx log builder rv D Sys AtW U P Gw Floor Read ltac:(lia))as Gt.
change(Ya2(Yl last)bs pl rows n bo arr tx log builder);rewrite Exit;exact Gt.
Qed.
End Q66.
Module QA5.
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
Import QaN Qva Qav QG Qke QfT.
Import QN QJ ProtectedGlobal.
Import string.
Open Scope N_scope.
Import Parameters.
Import Qav Qae.
Import alignment.
Import QwC.
Import panLang.
Definition Yd5q(p:prog 64):=match p with DecCall _ _ f[Var Local h;Var Global g;_]_=>bool_decide(f=strlit "memeq")&&bool_decide(h=strlit "code_hash")&&bool_decide(g=strlit "empty_code_hash")|_=>false end.
Example code_lookup_observer:forallb(YaG Yd5q writer_family)(functions guestAst)=true/\ forallb(YaG Yd5q YjP)(functions guestAst)=true.
Proof. vm_compute;split;reflexivity. Qed.
Theorem YZX {F}(start s:state 64 F)hp:mapped start ->base_addr start=n2w sourceBase ->reached QG.entry_call start(Yh guestFn_get_code)s ->Yn s hp ->aligned 3 hp.
Proof.
intros M Base At H;destruct(YCA Yd5q(proj1 code_lookup_observer)(proj2 code_lookup_observer)eq_refl eq_refl eq_refl start s(Yh guestFn_get_code)M Base eq_refl At)as(p&Ptr&_&_&Al).
unfold Yn in H;rewrite H in Ptr;injection Ptr as<-;exact Al.
Qed.
End QA5.
Module Q7L.
Import Qay Qai.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ QaN Qag Qc4 QU ProtectedGlobal.
Open Scope N_scope.
Import Parameters.
Import QQ QY Qgj QgK QaX QG.
Import SourceSemantics.
Import Qac Qah QaT QG.
Local Opaque guestAst Yi.
Import lemmas.
Import Qaw QU Qdh Qac QgU Qan Qgb Qag QbX Qab Qay Qau Qfq Qa7.
Import alignment.
Import QbC Qck QbJ Qr3 Qsa QyB Q7j Q66 QhN QA5.
Theorem Yd5r input ctxt s0 k sys fin lower bs pl rows n bo arr ret:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in reached QG.entry_call start(Yh guestFn_process_unchecked_system_transaction)sys ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->lower<=clock fin ->evaluate(Yh guestFn_process_unchecked_system_transaction,sys)=(Some(panSem.Return ret),fin) ->sourceBase<=w2n bs ->FLOOKUP(globals sys)(strlit "bs")=Some(ValWord bs) ->YGD sys bs pl rows n bo arr ->w2n YG<=w2n bs ->exists lookup codefin cv target tx log builder,reached(Yh guestFn_process_unchecked_system_transaction)sys(Yh guestFn_get_code)lookup/\ evaluate(Yh guestFn_get_code,lookup)=(Some(panSem.Return cv),codefin) /\Ya lookup(strlit "addr")target/\ w2n(YD bs)+64<=w2n tx/\96<=w2n target/\w2n target+24<=w2n bs/\Ya2 lookup bs pl rows n bo arr tx log builder/\Yd5i sys codefin fin ret.
Proof.
intros D start At U P Cut Run Base Bs Init Floor.
destruct(Yd5m input ctxt s0 k sys fin lower bs pl rows n bo arr ret D At U P Cut Run Base Bs Init)as(st&last&rv&target&tx&log&builder&Site&Read&Enough&Addr&KeyEnd&Low&High&G&result&Final&lookup&codefin&cv&CodeAt&Code&Key&Done&Memory).
assert(End:lower<=clock(snd(evaluate(Yh guestFn_process_unchecked_system_transaction,sys))))by(rewrite Run;exact Cut).
pose proof(Yd5p input ctxt s0 k sys st last lower bs pl rows n bo arr tx log builder target rv D At Site U P G Floor Addr Low ltac:(lia)Read End)as After.
assert(Gr:Ya2 result bs pl rows n bo arr tx log builder)by(change(Ya2(Yl result)bs pl rows n bo arr tx log builder);rewrite Final;exact After).
pose proof Gr as(hp&old&fresh&Ptr&Al&Hi&Fit&TFit&B&_).
destruct(Memory hp Ptr Hi)as(next&Hn&Span&Ts&Dom&Byte&Keep).
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YQ guestAst _ s0 D)]).
assert(Aln:aligned 3 next)by(exact(YZX start lookup next M(Yab _ _ _ D) (reached_trans _ _ _ _ _ _ At CodeAt)Hn)).
assert(Bn:FLOOKUP(globals lookup)(strlit "bs")=FLOOKUP(globals result)(strlit "bs")).
{ rewrite B,<-Bs;exact(proj2(Yaj _ _(proj1 Qdh.block_pointer_after_init) (Yh guestFn_process_unchecked_system_transaction)sys _ lookup(proj1(path_mapped _ _ _ _ M At))eq_refl CodeAt)). }
exists lookup,codefin,cv,target,tx,log,builder;split;[exact CodeAt|split;[exact Code|split;[exact Key|split;[exact KeyEnd|split;[exact Low|split;[exact High|]]]]]].
split;[|exact Done].
apply(Yd2z result lookup bs pl rows n bo arr tx log builder hp next);try assumption.
intros a _ Bound;exact(Keep a Bound).
Qed.
End Q7L.
Module QR2.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ QaN Qc4 ProtectedGlobal.
Open Scope N_scope.
Import Parameters.
Import QaX.
Import SourceSemantics.
Import QaT.
Local Opaque guestAst Yi.
Import lemmas.
Import QgU QaD QbX Qab Qau Qfq Qa7.
Import alignment.
Import QbJ QcE QZe QaD QjD QdR.
Fixpoint returning_tail_at(ds:list lexical_edge)(p:prog 64):option(prog 64):=match ds with|[]=>Some p|d::more=>match d,p with|seq_second,Seq a q=>if falls_through a then returning_tail_at more q else None|binding_tail,DecCall _ _ _ _ q=>returning_tail_at more q|_,_=>None end end.
Lemma Yd5s {F} ds p goal(s t:state 64 F)ret:returning_tail_at ds p=Some goal ->evaluate(p,s)=(Some(panSem.Return ret),t) ->exists en last,follows_route ds p s goal en/\evaluate(goal,en)=(Some(panSem.Return ret),last) /\Yl t=Yl last/\clock t=clock last.
Proof.
revert p s t;induction ds as[|d ds IH];intros p s t Path Run.
- injection Path as<-;exists s,t;repeat split;auto.
- destruct d,p;cbn[returning_tail_at]in Path;try discriminate Path.
+lazymatch type of Path with context[falls_through ?q]=>destruct(falls_through q)eqn:Fall;[|discriminate Path]end.
destruct(YaE _ _ _ _ _ Fall Run)as(mid&Pre&Tail).
destruct(IH _ _ _ Path Tail)as(en&last&Route&E&Frame&Time).
exists en,last;split;[do 2 eexists;split;[reflexivity|split;[apply seq_right_run;exact Pre|exact Route]]|auto].
+destruct(YcI0 _ _ _ _ _ _ _ _ Run)as(mid&done_&Edge&Tail& ->).
destruct(IH _ _ _ Path Tail)as(en&last&Route&E&Frame&Time).
exists en,last;split;[do 2 eexists;split;[reflexivity|exact(conj Edge Route)]|exact(conj E(conj Frame Time))].
Qed.
Example returning_system_constructor_path:returning_tail_at YHh YlY=Some YhN.
Proof. reflexivity. Qed.
End QR2.
Module QLC.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ QaN Qc4 ProtectedGlobal.
Open Scope N_scope.
Import Parameters.
Import QbE QaX QG.
Import SourceSemantics.
Import QaT QG.
Local Opaque guestAst Yi.
Import lemmas.
Import QgU QbX Qab Qau Qfq Qa7.
Import alignment.
Import QbJ QjD Qa2.
Fixpoint tail_key_check key depth(ds:list lexical_edge)(p:prog 64):bool:=match ds with|[]=>true|d::rest=>match d,p with|seq_second,Seq a q=>call_global_check key(preserves_key key depth)a&&tail_key_check key depth rest q|declaration_tail,Dec _ _ _ q=>true&&tail_key_check key depth rest q|binding_tail,DecCall _ _ f _ q=>preserves_key key depth f&&tail_key_check key depth rest q|_,_=>false end end.
Lemma YIJ {F} key depth ds p(s:state 64 F)goal t:code s=Yi ->tail_key_check key depth ds p=true ->follows_route ds p s goal t ->FLOOKUP(globals t)key=FLOOKUP(globals s)key.
Proof.
revert p s;induction ds as[|d ds IH];intros p s C Check Route;[destruct Route as[_<-];reflexivity|].
destruct Route as(b&u&Below&Edge&Tail).
destruct d,p;cbn[tail_key_check]in Check;try discriminate Check;injection Below as<-;apply Bool.andb_true_iff in Check as[First More];rewrite(IH _ u(YfB _ _ _ _ C Edge)More Tail).
- inversion Edge;subst;try reflexivity.
eapply(YbP key _(YbL key depth));eassumption.
- inversion Edge;reflexivity.
- inversion Edge;subst;try reflexivity.
lazymatch goal with En:QJ.entry_call s ?f _ ?body ?ls ?rt,R:evaluate(?body,_)=(Some(panSem.Return _),?z) |- _=>destruct En as(vs&_&Look&_);rewrite C in Look;exact(YbL key depth f First vs body ls rt Look(set_locals ls(dec_clock s))z _ C R)end.
Qed.
Example system_constructor_keys:tail_key_check(strlit "bs")6 YHh YlY=true/\ tail_key_check(strlit "ts")6 YHh YlY=true.
Proof. vm_compute;split;reflexivity. Qed.
End QLC.
Module Qabx.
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
Import QN QT QJ QQ Qac Qad Qae QaT Qab QU.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QY QjD QdR QaX.
Import QaNZ QbE Qdt Qak.
Import QaRf QWB QaRg QQF QaS QaRk QaRl QaRP Qzo.
Local Abbreviation sysbody:=(Yh guestFn_process_unchecked_system_transaction).
Local Definition ctor(env:bool):=if env then Yh guestFn_te_new else Yh guestFn_msg_new.
Lemma Yd5t {F} env(s t:state 64 F)hp ret:code s=Yi ->Yn s hp ->w2n hp<=w2n Yy ->evaluate(ctor env,s)=(Some(panSem.Return ret),t) ->forall a,w2n a+8<=w2n hp ->memory t a=memory s a.
Proof.
intros C Hp Hi Run.
destruct env.
- destruct(new_environment_heap_prefix s t ret C Run)as(base&Hb&_&Keep).
unfold Yn in Hb,Hp;rewrite Hp in Hb;injection Hb as<-;apply Keep;change(w2n hp+200<=18446744073709551616);change(w2n hp<=2952790016)in Hi;lia.
- destruct(Ybvs s t ret C Run)as(base&Hb&_&Keep).
unfold Yn in Hb,Hp;rewrite Hp in Hb;injection Hb as<-;apply Keep;change(w2n hp+176<=18446744073709551616);change(w2n hp<=2952790016)in Hi;lia.
Qed.
Lemma Yd5u {F}(sys ready wrapper:state 64 F)hp:mapped ready ->Yn ready hp ->w2n hp<=w2n Yy ->reached sysbody sys YbSM ready ->follows_route YbSN YbSM ready YhN wrapper ->exists warm,reached sysbody sys YcbR warm/\ follows_route Ycbq YcbR warm YhN wrapper/\ (exists msg,Ya warm(strlit "m")msg/\w2n hp<=w2n msg/\w2n msg<=w2n Yy/\YaK(w2n msg)(globals warm)) /\ forall a,w2n a+8<=w2n hp ->memory warm a=memory ready a.
Proof.
intros M Hp Hi At Path.
change(follows_route(binding_tail::QWB.system_field_steps)YbSM ready YhN wrapper)in Path.
destruct Path as(q&en& [= <-] &Edge&Rest);pose proof(reached_child _ _ _ _ _ _ At Edge)as Entry.
destruct(YlU _ _ _ _ _ _ _ _ ready en system_constructor_route(proj1 M)Edge)as(pc&ls&rt&ret&z& (vs&Args&Look&_) &Run& ->).
assert(Fn:FLOOKUP Yi(strlit "msg_new")=Some([],(Yh guestFn_msg_new,One)))by(vm_compute;reflexivity).
pose proof(Yak _ _ _ _ _ _ _ _ _(proj1 M)Fn Look)as ->.
lazymatch type of Run with evaluate(_,?s)=_=>pose proof(Ycbp s z hp ret(proj1 M)Hp Hi Run)as FitMsg;destruct(Ycbn s z ret(proj1 M)Run)as(base&Old& -> &EndHp&_)end.
change(Yn ready base)in Old;unfold Yn in Old;rewrite Hp in Old;injection Old as<-.
lazymatch type of Rest with follows_route _ _ ?st _ _=>set(en:=st)in*end.
assert(K:Ya en(strlit "m")hp)by(unfold en,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity).
assert(Me:mapped en)by(exact(YI _ _ _ _ Run M)).
destruct(YcbQ _ _ _ _ _ system_message_store_check en wrapper hp Ycbq YhN Me K ltac:(change(w2n hp+176<=18446744073709551616);change(w2n hp<=2952790016)in Hi;lia)Rest)as(warm&Site&Tail&Loc&Glob&_&Keep).
exists warm;split;[exact(reached_trans _ _ _ _ _ _ Entry Site)|split;[exact Tail|split]].
{ exists hp;split;[unfold Ya;rewrite Loc;exact K|split;[lia|split;[exact Hi|]]].
rewrite Glob;change(YaK(w2n hp)(globals z)).
exists(Yac hp(n2w 176));split;[exact EndHp|change(w2n hp+176<=w2n(Yac hp(n2w 176))<=w2n Yy)in FitMsg;lia]. }
intros a Fit;rewrite Keep by lia;exact(Yd5t false(set_locals ls(dec_clock ready))z hp _(proj1 M)Hp Hi Run a Fit).
Qed.
Lemma Yd5v {F}(sys ready wrapper:state 64 F)hp:mapped ready ->Yn ready hp ->w2n hp<=w2n Yy ->reached sysbody sys YlY ready ->follows_route YHh YlY ready YhN wrapper ->exists warm,reached sysbody sys YcbR warm/\ follows_route Ycbq YcbR warm YhN wrapper/\ (exists msg,Ya warm(strlit "m")msg/\w2n hp<=w2n msg/\w2n msg<=w2n Yy/\YaK(w2n msg)(globals warm)) /\ forall a,w2n a+8<=w2n hp ->memory warm a=memory ready a.
Proof.
intros M Hp Hi At Path;change(follows_route(binding_tail::YcbS)YcRm ready YhN wrapper)in Path.
destruct Path as(q&env& [= <-] &Edge&Rest);pose proof(reached_child _ _ _ _ _ _ At Edge)as Entry.
destruct(YlU _ _ _ _ _ _ _ _ ready env environment_route_to_output(proj1 M)Edge)as(pc&ls&rt&ret&z& (vs&Args&Look&_) &Run& ->).
assert(Fn:FLOOKUP Yi(strlit "te_new")=Some([],(Yh guestFn_te_new,One)))by(vm_compute;reflexivity).
pose proof(Yak _ _ _ _ _ _ _ _ _(proj1 M)Fn Look)as ->.
lazymatch type of Run with evaluate(_,?s)=_=>destruct(YbxF s z ret(proj1 M)Run)as(base&Old& -> &Next&_);pose proof(YcRp s z hp _(proj1 M)Hp Hi Run)as Bounds end.
change(Yn ready base)in Old;unfold Yn in Old;rewrite Hp in Old;injection Old as<-.
lazymatch type of Rest with follows_route _ _ ?st _ _=>set(en:=st)in*end.
assert(K:Ya en(strlit "te")hp)by(unfold en,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity).
assert(Me:mapped en)by(exact(YI _ _ _ _ Run M)).
destruct(YcbQ _ _ _ _ _ system_environment_store_check en wrapper hp YbSN YhN Me K ltac:(change(w2n hp+200<=18446744073709551616);change(w2n hp<=2952790016)in Hi;lia)Rest)as(msg&Site&Tail&_&Globals&_&Keep).
assert(Heap:Yn msg(Yac hp(n2w 200)))by(unfold Yn;rewrite Globals;exact Next).
destruct(Yd5u sys msg wrapper _(path_mapped _ _ _ _ Me Site)Heap(proj2 Bounds) (reached_trans _ _ _ _ _ _ Entry Site)Tail)as(warm&WarmAt&Final& (m&Msg&Gap&HiMsg&Credit) &FinalKeep).
exists warm;split;[exact WarmAt|split;[exact Final|split]].
{ exists m;split;[exact Msg|split;[lia|auto]]. }
intros a Fit;rewrite FinalKeep by lia;rewrite Keep by lia;exact(Yd5t true(set_locals ls(dec_clock ready))z hp _(proj1 M)Hp Hi Run a Fit).
Qed.
End Qabx.
Module QQa.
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
Import QN QT QJ QQ Qac Qad Qae Qca QaT Qab QU.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QjD QdR QaX.
Import QbE Qdt Qak.
Import QaRf.
Import Qhi QaS QaHL Qrd QnF QaRl QaM Qabx.
Section MemoryWarm.
Context {F:Type}(msg limit:word 64)(orig:state 64 F).
Hypothesis Fits:w2n msg+176<=dimword 64.
Hypothesis Cut:w2n limit<=w2n msg.
Definition warm_inputs(s:state 64 F):=mapped s/\Ya s(strlit "m")msg/\YaK(w2n msg)(globals s) /\(forall a,w2n a+8<=w2n limit ->memory s a=memory orig a).
Definition warm_route_frame ds p:=forall(s last:state 64 F),warm_inputs s ->follows_route ds p s YhN last ->warm_inputs last.
Lemma warm_frame_store ds p addr e off:Yzh(strlit "m")addr=Some off ->off<176 ->p<>Store addr e ->warm_route_frame ds p ->warm_route_frame(seq_second::ds)(Seq(Store addr e)p).
Proof.
intros A O Ne More s last(M&Msg&Hp&R)(q&u& [= <-] &Edge&Tail);inversion Edge;subst;[congruence|].
lazymatch goal with E:evaluate(Store _ _,s)=(None,u) |- _=>pose proof(Ybl _ _ _ _ E)as(L&G);destruct(evaluate_invariants _ _ _ _ E)as(D&_&Byte&_);apply(More u last);[|exact Tail];split;[exact(YI _ _ _ _ E M)|split;[unfold Ya;rewrite L;exact Msg|split;[rewrite G;exact Hp|]]];intros a Below;rewrite<-(R a Below);exact(proj1(record_store _ _ _ _ _ A O F s u None msg a M Msg Fits ltac:(lia)E))end.
Qed.
Lemma warm_frame_binding ds bind sh args tail:bind<>strlit "m" ->unique_route(binding_tail::ds)YNP(DecCall bind sh(strlit "htab_new")args tail)YhN ->warm_route_frame ds tail ->warm_route_frame(binding_tail::ds)(DecCall bind sh(strlit "htab_new")args tail).
Proof.
intros Ne Unique More s last(M&Msg&Hp&R)(q&u& [= <-] &Edge&Tail).
destruct(YlU _ _ _ _ _ _ _ _ s u Unique(proj1 M)Edge)as(pc&ls&rt&ret&z& (vs&Args&Look&_) &Run& ->).
assert(Fn:FLOOKUP Yi(strlit "htab_new")=Some([(strlit "key_len",One);(strlit "cap",One)],(Yh guestFn_htab_new,One)))by(vm_compute;reflexivity).
pose proof(Yak _ _ _ _ _ _ _ _ _(proj1 M)Fn Look)as ->.
apply(More(set_var bind ret(set_locals(locals s)z))last);[|exact Tail];split;[exact(YI _ _ _ _ Run M)|split].
- unfold Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide _);[congruence|exact Msg].
- rewrite(proj1 M)in Look;split.
+eapply(Y4z(set_locals ls(dec_clock s))z(Yh guestFn_htab_new) (Some(panSem.Return ret))_ ltac:(vm_compute;reflexivity)M Hp Run);eauto.
+destruct Hp as(hp&P&Floor&Hi);destruct(evaluate_invariants _ _ _ _ Run)as(D&_&Byte&_).
intros a Below;rewrite<-(R a Below);exact(YbjK(set_locals ls(dec_clock s))z hp _ a M P Hi ltac:(lia)Run).
Qed.
Lemma warm_to_wrapper:warm_route_frame Ycbq YcbR.
Proof.
change(warm_route_frame[binding_tail;seq_second;binding_tail;seq_second;seq_second] (DecCall(strlit "aa")One(strlit "htab_new")(YHL 20 4) (Seq(Store(increment(strlit "m")(n2w 152))(Var Local(strlit "aa"))) (DecCall(strlit "ak")One(strlit "htab_new")(YHL 52 4) (Seq(Store(increment(strlit "m")(n2w 160))(Var Local(strlit "ak")))(Seq Skip YhN)))))).
repeat first[apply warm_frame_binding;[discriminate|vm_compute;repeat split;reflexivity|]|eapply warm_frame_store;[reflexivity|vm_compute;reflexivity|discriminate|]].
intros s last Row(q&u& [= <-] &Edge&_& <-);inversion Edge;subst;try discriminate.
match goal with E:evaluate(Skip,_)=(None,_) |- _=>rewrite evaluate_eqn in E;injection E as<-;exact Row end.
Qed.
End MemoryWarm.
Theorem Y3a {F}(sys ready wrapper:state 64 F)hp:mapped sys ->mapped ready ->Yn ready hp ->w2n hp<=w2n Yy ->reached(Yh guestFn_process_unchecked_system_transaction)sys YlY ready ->follows_route YHh YlY ready YhN wrapper ->exists msg,Ya wrapper(strlit "m")msg/\w2n hp<=w2n msg/\YaK(w2n msg)(globals wrapper) /\(forall a,w2n a+8<=w2n hp ->memory wrapper a=memory ready a).
Proof.
intros Msys M Hp Hi At Path.
destruct(Yd5v sys ready wrapper hp M Hp Hi At Path)as(warm&Warm&Tail& (msg&Msg&Low&Limit&Credit) &Keep).
assert(W:warm_inputs msg hp ready warm)by(exact(conj(path_mapped _ _ _ _ Msys Warm)(conj Msg(conj Credit Keep)))).
destruct(warm_to_wrapper msg hp ready ltac:(change(w2n msg+176<=18446744073709551616);change(w2n msg<=2952790016)in Limit;lia)ltac:(lia)warm wrapper W Tail)as(_&Name&Floor&End).
exists msg;auto.
Qed.
End QQa.
Module QQ5.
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
Import QaN Qva Qav QG Qke QfT.
Import QN QJ ProtectedGlobal.
Import string.
Open Scope N_scope.
Import Parameters.
Import Qav Qae.
Import alignment.
Import QwC.
Import panLang.
Import Qdt QdR.
Example system_wrapper_heap_observer:forallb(YaG YNP writer_family)(functions guestAst)=true/\ forallb(YaG YNP YjP)(functions guestAst)=true.
Proof. vm_compute;split;reflexivity. Qed.
Theorem Yd5w {F}(start s:state 64 F)hp:mapped start ->base_addr start=n2w sourceBase ->reached QG.entry_call start YhN s ->Yn s hp ->aligned 3 hp.
Proof.
intros M Base At H;destruct(YCA YNP(proj1 system_wrapper_heap_observer)(proj2 system_wrapper_heap_observer)eq_refl eq_refl eq_refl start s YhN M Base eq_refl At)as(p&Ptr&_&_&Al).
unfold Yn in H;rewrite H in Ptr;injection Ptr as<-;exact Al.
Qed.
End QQ5.
Module QGy.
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
Import QU QhK QaN QaX Qa3 Qax Qa6 Qad Qbb QbJ.
Import Parameters.
Import lemmas.
Import Qkl Qep Qae Qa9y QdA Qad.
Local Opaque evaluate Yi.
Import QaT QU.
Theorem new_environment_heap_prefix {F}(s t:state 64 F)ret:code s=Yi ->evaluate(Yh guestFn_te_new,s)=(Some(panSem.Return ret),t) ->exists m,Yn s m/\ret=ValWord m/\ (w2n m+200<=dimword 64 ->forall cell,w2n cell+8<=w2n m ->memory t cell=memory s cell).
Proof.
intros C E;destruct(Ybd _ _ _ _ _ _ _ _ E)as(vs&pc&ls&rt&val&u&last&A&L&B&Body& ->).
injection A as<-;unfold lookup_code in L;rewrite C,Yex in L;destruct(_&&_)%bool in L;[injection L as BP LS RT;subst pc ls rt|discriminate].
lazymatch type of B with evaluate(_,?st)=_=>destruct(YdU st u(n2w 200)val C eq_refl B)as(m&Hp&Space&Lim& -> &Mem&G)end.
lazymatch type of Body with evaluate(_,?st)=_=>set(entry:=st)in Body end.
assert(M:Ya entry(strlit "te")m)by(unfold entry,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity).
destruct(Yre _ _ _ _ _ _ Body)as(args&p&ls2&rt2&val&z&A&L2&Clear&End).
cbn[extra.OPT_MMAP eval]in A;rewrite M in A;injection A as<-.
pose proof(Yuw _ _ _ _ End)as V;change(FLOOKUP(locals entry)(strlit "te")=Some ret)in V;rewrite M in V;injection V as<-.
apply YML in End;subst last;exists m;split;[exact Hp|split;[reflexivity|]].
assert(Ce:code entry=Yi)by exact(eq_trans(evaluate_code_invariant _ _ _ _ B)C).
unfold lookup_code in L2;rewrite Ce,YYs in L2;destruct(_&&_)%bool in L2;[injection L2 as BP LS RT;subst p ls2 rt2|discriminate L2].
intros Room cell Low;lazymatch type of Clear with evaluate(_,?st)=_=>pose proof(YbS1 st z m 200 _ eq_refl eq_refl ltac:(reflexivity)Room Clear)as Keep end.
change(memory z cell=memory s cell);rewrite Keep by(left;exact Low);change(memory u cell=memory s cell);rewrite Mem;reflexivity.
Qed.
Local Definition ctor(env:bool):=(if env then Yh guestFn_te_new else Yh guestFn_msg_new).
End QGy.
Module Q9J.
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
Import QT QN.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QhS Qaz QN QT Qa6 Qao Qd8 Qk1 Qbb Qgv QdP.
Import Q6y.
Import alignment.
Import Q8m Q6y Qbb.
Lemma YQV {F} (s t:state 64 F)buf ret:code s=Yi ->FLOOKUP(globals s)(strlit "sk_buf")=Some(ValWord buf) ->w2n buf+52<=dimword 64 ->evaluate(Yh guestFn_sk_make,s)=(Some(panSem.Return ret),t) ->ret=ValWord buf.
Proof.
intros C Buf Fit E.
pose proof(globals_check_sound _ YBQ(Yh guestFn_sk_make)eq_refl s t _ C E)as G.
change(evaluate(Seq Yabh(Seq Yabi Yabj),s)=(Some(panSem.Return ret),t))in E.
destruct(YdE _ _ _ _ _(Ync Yabh eq_refl)E)as(u&One&Tail).
destruct(YdE _ _ _ _ _(Ync Yabi eq_refl)Tail)as(v&Two&End).
assert(Cu:code u=Yi)by exact(eq_trans(evaluate_code_invariant _ _ _ _ One)C).
assert(Gu:globals u=globals s)by exact(globals_check_sound _ YBQ Yabh eq_refl _ _ _ C One).
assert(Gv:globals v=globals u)by exact(globals_check_sound _ YBQ Yabi eq_refl _ _ _ Cu Two).
unfold Yabj in End;rewrite evaluate_eqn in End;cbn[evaluate_body eval]in End;rewrite Gv,Gu,Buf in End;destruct(_<=?_)in End;[injection End as<- _;reflexivity|discriminate End].
Qed.
End Q9J.
Module Qaby.
Import Qat.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ QaN Qc4 QU ProtectedGlobal.
Open Scope N_scope.
Import Parameters.
Import QQ QaX.
Import SourceSemantics.
Import QaT.
Local Opaque guestAst Yi.
Import lemmas.
Import QZ QU QgU QbX Qab Qay Qau Qfq Qa0 Qa7 Qct Qar.
Import alignment.
Import QcJ QbC Qez QbA Qck Qj8 QhH Qay.
Import alignment.
Lemma Yd5x {F}(s t:state 64 F)bs pl rows n bo arr tx log builder:mapped s ->Ya2 s bs pl rows n bo arr tx log builder ->let addr:=YD bs in w2n addr+64<=dimword 64 ->Ya s(strlit "k")addr ->evaluate(Yd5 40 "k",s)=(None,t) ->Ya2 t bs pl rows n bo arr tx log builder/\ forall b len a,YdC(Ybz bs pl rows n log bo arr builder tx)tx b len ->YA b len a ->memory t a=memory s a.
Proof.
intros M G addr FitKey Addr Run;pose proof G as(hp&old&fresh&H&Al&End&BsFit&TxFit&Bs&Ts&Block&Tx&Unique&Gr&Bounds).
set(row:=Build_record_table 40 52 56 8).
assert(Member:List.In row tx_rows)by(unfold row,tx_rows;cbn[List.In];tauto).
destruct(Ybo s tx tx_rows fresh row Tx Member)as(pre&item&post&_& (Slot&_)).
destruct(YlX s t 40 "k" tx(Yq item)addr(proj1 M)Ts Slot Addr Run)as(en&fin&rv&T&K&V&Entry&Body&Exit).
assert(Ge:Ya2 en bs pl rows n bo arr tx log builder)by(change(Ya2(Yl en)bs pl rows n bo arr tx log builder);rewrite Entry;exact G).
assert(Se:Yj en tx(record_offset row)=Word(Yq item))by(change(Yj(Yl en)tx(record_offset row)=Word(Yq item));rewrite Entry;exact(proj2 Slot)).
assert(Me:mapped en)by(change(mapped(Yl en));rewrite Entry;exact M).
assert(Fit:w2n bs+80<=dimword 64)by(pose proof(w2n_lt tx);lia).
assert(Covered:forall a,YcJ addr(record_key_size row)a ->exists b len,YdC(Ybz bs pl rows n log bo arr builder tx)tx b len/\YA b len a).
{ intros cell(j&J& ->);change(j<52)in J;exists addr,64;split;[apply active_key_region|].
unfold YA;rewrite(Yov addr 52 j ltac:(lia)J).
assert(A:aligned 3 addr)by(apply aligned_align);apply aligned_w2n in A;change(w2n addr mod 8=0)in A.
pose proof(N.div_mod(w2n addr)8 ltac:(discriminate));lia. }
destruct(YcyW en fin bs pl rows n bo arr tx log builder row(Yq item)addr(n2w 1)rv Ge Member Se Me T K V ltac:(change(w2n addr+52<=dimword 64);lia)Covered Body)as(Done&Words).
split;[change(Ya2(Yl t)bs pl rows n bo arr tx log builder);rewrite Exit;exact Done|].
intros b len a O C;change(memory(Yl t)a=memory(Yl s)a);rewrite Exit,<-Entry;exact(Words b len a O C).
Qed.
End Qaby.
Module QDg.
Import Qat.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import QN QT QJ QQ Qez QaT Qae Qab QU Qar.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import Qh8 Qhl.
Import lemmas.
Import QaD Qax.
Import panLang.
Import Parameters.
Import alignment.
Import QaX.
Local Abbreviation code_row:=(Build_record_table 40 52 56 8).
Import Qfl Qar Qbc Qak Q6h QPP Qbf Qaj Qac Qd8 QcW QbJ.
Local Abbreviation getcode:=(Yh guestFn_get_code).
Import QQv Qmc Qbb QaYY QTy Q9J QhN QhH Qaby Qck Qay.
Lemma active_same_data {F}(s t:state 64 F)bs pl rows n bo arr tx log builder:Ya2 s bs pl rows n bo arr tx log builder ->Yx t=Yx s ->memaddrs t=memaddrs s ->be t=be s ->Ya2 t bs pl rows n bo arr tx log builder.
Proof.
intros G Data Dom Byte;pose proof G as(hp&old&fresh&Ptr&Al&Hi&_).
pose proof(f_equal snd Data:globals t=globals s)as Gl.
apply(Yd2z s t bs pl rows n bo arr tx log builder hp hp);try assumption;try lia;try now rewrite Gl.
- unfold Yn;rewrite Gl;exact Ptr.
- intros;now rewrite(f_equal fst Data:memory t=memory s).
Qed.
Import QeM Qar QbC.
Theorem Yd5y {F}(s t:state 64 F)bs pl rows n bo arr tx log builder ret:let buf:=YD bs in mapped s ->Ya2 s bs pl rows n bo arr tx log builder ->FLOOKUP(globals s)(strlit "sk_buf")=Some(ValWord buf) ->w2n bs+80<=w2n buf ->w2n buf+64<=w2n tx ->evaluate(getcode,s)=(Some(panSem.Return ret),t) ->Ya2 t bs pl rows n bo arr tx log builder/\ QeM.older_words s t bs.
Proof.
intros buf M G Buf Lo Floor Run.
pose proof(proj1(evaluate_invariants _ _ _ _ Run))as Dom.
pose proof(proj1(proj2(proj2(evaluate_invariants _ _ _ _ Run))))as Byte.
destruct(YPE _(Yb2 8)_ _ _(proj1 get_code_read_prefix)s t ret(proj1 M)Run)as[Data|(en&last&At&Body&Before&Final)].
- split;[exact(active_same_data s t bs pl rows n bo arr tx log builder G Data Dom Byte)|].
intros addr _ _;now rewrite(f_equal fst Data:memory t=memory s).
- pose proof(path_mapped _ _ _ _ M At)as Me.
assert(De:memaddrs en=memaddrs s)by(rewrite(proj2 Me);exact(eq_sym(proj2 M))).
assert(Be:be en=be s).
{ clear -At;induction At;[reflexivity|];rewrite<-IHAt;destruct H;try reflexivity;try match goal with E:evaluate(_,_) = (_,_) |- _=>exact(proj1(proj2(proj2(evaluate_invariants _ _ _ _ E))))end. }
pose proof(active_same_data s en bs pl rows n bo arr tx log builder G Before De Be)as Ge0.
rewrite(proj1 code_insert_suffix)in Body.
destruct(Ybd _ _ _ _ _ _ _ _ Body)as(vs&b&ls&rt&val&z&last' &A&L&Make&Tail&Close).
destruct(YfC val(Ypw _ _ _ _ _ _ _ _ _ _ _ _ _ Body A L Make))as[key ->].
assert(Fn:FLOOKUP Yi(strlit "sk_make")=Some([(strlit "addr",One);(strlit "key",One)],(Yh guestFn_sk_make,One)))by(vm_compute;reflexivity).
pose proof(Yak _ _ _ _ _ _ _ _ _(proj1 Me)Fn L)as ->.
pose proof(f_equal snd Before:globals en=globals s)as Ge.
lazymatch type of Make with evaluate(_,?entry)=_=>assert(Sk:FLOOKUP(globals entry)(strlit "sk_buf")=Some(ValWord buf))by(change(FLOOKUP(globals en)(strlit "sk_buf")=Some(ValWord buf));rewrite Ge;exact Buf);pose proof(YQV entry z buf(ValWord key)(proj1 Me)Sk ltac:(pose proof(w2n_lt tx);lia)Make)as Id;assert(EqualKey:key=buf)by(now injection Id);destruct(YjL entry z buf(ValWord key)(proj1 Me)Sk ltac:(pose proof(w2n_lt tx);lia)Make)as(Gz&Around);pose proof(Y6M entry z bs pl rows n bo arr tx log builder Ge0 Lo Floor Gz(proj1(evaluate_invariants _ _ _ _ Make)) (proj1(proj2(proj2(evaluate_invariants _ _ _ _ Make))))Around)as Gz0 end.
lazymatch type of Tail with evaluate(_,?bound)=_=>set(u:=bound)in*end.
destruct(YaE(Yd5 40 "k")_ _ _ _ eq_refl Tail)as(mid&Write&Last).
assert(Mu:mapped u)by exact(YI _ _ _ _ Make Me).
assert(Key:Ya u(strlit "k")buf)by(rewrite<-EqualKey;unfold u;apply YaT).
destruct(Yd5x u mid bs pl rows n bo arr tx log builder Mu Gz0 ltac:(change(w2n buf+64<=dimword 64);pose proof(w2n_lt tx);lia)Key Write)as(Gm&KeepMark).
pose proof(YI _ _ _ _ Write Mu)as Mm;pose proof(YI _ _ _ _ Run M)as Mt.
pose proof(YdA _(Yb2 8)YIR(proj2 code_insert_suffix)_ _ _(proj1 Mm)Last)as LastData.
assert(All:Yx t=Yx mid)by(rewrite Final,Close;exact LastData).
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
*left;unfold Ybz;right;right;right;right;right;auto.
*unfold YA;change(w2n(n2w 88:word 64))with 88;lia.
Qed.
Theorem Yd5z {F}(s t:state 64 F)bs pl rows n bo arr tx log builder ret:let buf:=YD bs in mapped s ->Ya2 s bs pl rows n bo arr tx log builder ->FLOOKUP(globals s)(strlit "sk_buf")=Some(ValWord buf) ->w2n bs+80<=w2n buf ->w2n buf+64<=w2n tx ->evaluate(getcode,s)=(Some(panSem.Return ret),t) ->Ya2 t bs pl rows n bo arr tx log builder.
Proof.
intros buf M G Buf Lo Floor Run.
exact(proj1(Yd5y s t bs pl rows n bo arr tx log builder ret M G Buf Lo Floor Run)).
Qed.
End QDg.
Module Qabz.
Import QaC QEw Qbs Qay QaW Qai.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ QaN Qc4 QU ProtectedGlobal.
Open Scope N_scope.
Import Parameters.
Import QQ QY Qby Qgj QgK QaX QG Qae.
Import SourceSemantics.
Import Qac Qah QaT QG.
Local Opaque guestAst Yi.
Import lemmas.
Import Qaw QU Qac QgU Qan Qby QbX Qab Qay Qau Qce Qfq Qa7.
Import alignment.
Import QbC Qck QbJ QjD Qr3 Qsa Q7L QR2 QLC QQa QQ5 QDg Qce QdR Qa9.
Theorem Yd60 input ctxt s0 k sys fin lower bs pl rows n bo arr ret:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in reached QG.entry_call start(Yh guestFn_process_unchecked_system_transaction)sys ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->lower<=clock fin ->evaluate(Yh guestFn_process_unchecked_system_transaction,sys)=(Some(panSem.Return ret),fin) ->sourceBase<=w2n bs ->FLOOKUP(globals sys)(strlit "bs")=Some(ValWord bs) ->YGD sys bs pl rows n bo arr ->w2n YG<=w2n bs ->w2n bs+80<=w2n(YD bs) ->exists wrapper last msg tx log builder,reached(Yh guestFn_process_unchecked_system_transaction)sys YhN wrapper/\ evaluate(YhN,wrapper)=(Some(panSem.Return ret),last) /\Yl fin=Yl last/\clock fin=clock last/\ Ya wrapper(strlit "m")msg/\(Yal bs tx/\w2n YG<=w2n bs) /\Ya2 wrapper bs pl rows n bo arr tx log builder/\exists fence first,Yc7 wrapper bs pl rows n bo arr tx log builder msg fence first.
Proof.
intros D start At U P Cut Run Base Bs Init Floor Lo.
destruct(Yd5r input ctxt s0 k sys fin lower bs pl rows n bo arr ret D At U P Cut Run Base Bs Init Floor)as(lookup&codefin&cv&target&tx&log&builder&CodeAt&Code&Key&End&Low&High&Group&ready&extlast&Ready&Frame&Ext&Exit&Time).
destruct(YmX input ctxt s0 k sys _ lookup D At CodeAt)as(owner&B&Buf).
pose proof Group as(h&old&fresh&_&_&_&_&_&BG&_);rewrite BG in B;injection B as<-.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YQ guestAst _ s0 D)]).
pose proof(path_mapped _ _ _ _ M At)as Ms;pose proof(path_mapped _ _ _ _ Ms Ready)as Mr.
pose proof(Yd5z lookup codefin bs pl rows n bo arr tx log builder cv(path_mapped _ _ _ _ Ms CodeAt)Group Buf Lo End Code)as Fin.
assert(Gr:Ya2 ready bs pl rows n bo arr tx log builder)by(change(Ya2(Yl ready)bs pl rows n bo arr tx log builder);rewrite Frame;exact Fin).
destruct(Yd5s YHh YlY YhN ready extlast ret returning_system_constructor_path Ext)as(wrapper&last&Route&Wrap&Frames&Times).
pose proof(YdG _ _ _ _ _ Route)as From.
pose proof(reached_trans _ _ _ _ _ _ Ready From)as W;pose proof(path_mapped _ _ _ _ Ms W)as Mw.
pose proof Gr as(hp&o&f&Ptr&Al&Hi&_).
destruct(Y3a sys ready wrapper hp Ms Mr Ptr Hi Ready Route)as(msg&Name&LowMsg& (next&Hn&Span) &Keep).
pose proof(Yd5w start wrapper next M(Yab _ _ _ D) (reached_trans _ _ _ _ _ _ At W)Hn)as Aln.
pose proof(YaP _ _ _ _ W)as T;rewrite Run,Wrap in T;cbn[snd]in T.
pose proof(evaluate_clock _ _ _ _ Wrap)as Tw.
destruct(YcxX input ctxt s0 k wrapper msg lower D(reached_trans _ _ _ _ _ _ At W)U P ltac:(lia)Name)as(first&ak&stop&P1&P2&BaseF&BeforeF&GapF&Cold&Storage).
pose proof(proj1 Storage)as Hs;unfold Yn in Hs;rewrite Hn in Hs;injection Hs as<-.
assert(Fr:table_heap_frame ready wrapper hp next).
{ constructor;try assumption;try lia.
- exact(YIJ _ _ _ _ _ _ _(proj1 Mr)(proj1 system_constructor_keys)Route).
- exact(YIJ _ _ _ _ _ _ _(proj1 Mr)(proj2 system_constructor_keys)Route).
- now rewrite(proj2 Mw),(proj2 Mr).
- clear -From;induction From;[reflexivity|];rewrite<-IHFrom;destruct H;try reflexivity;try match goal with E:evaluate(_,_) = (_,_) |- _=>exact(proj1(proj2(proj2(evaluate_invariants _ _ _ _ E))))end.
}
exists wrapper,last,msg,tx,log,builder;split;[exact W|split;[exact Wrap|split;[now rewrite Exit|split;[lia|split;[exact Name|]]]]].
split;[exact(conj(conj Lo End)Floor)|].
split;[exact(Y7u ready wrapper bs pl rows n bo arr tx log builder hp next Gr Fr)|].
exists hp,first;destruct Fr as[_ _ _ _ Bsg Tsg Dom Byte _].
exact(Ycxc ready wrapper bs pl rows n bo arr tx log builder msg hp first ak next Gr Ptr LowMsg Dom Byte Keep Bsg Tsg P1 P2 BaseF BeforeF GapF Cold Storage).
Qed.
End Qabz.
Module Q4f.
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
Import QhK Qdc QaN QaX Qa3 Qax Qa6 Qgm Qad QhP Qph Qbb Qbt QbJ.
Import Parameters.
Import lemmas.
Import QoN QjL.
Local Opaque YdO evaluate guestAst Yi.
Lemma Yd61 {F}(s t:state 64 F)q msg:code s=Yi ->Ypy s msg ->follows_route Ypg YhF s q t ->forall a,w2n a+8<=w2n msg+176 ->memory t a=memory s a.
Proof.
intros C(hp&fp&sp&P&O&End)H cell Below;rewrite YbS8 in H.
destruct H as(p&a& [= <-] &Skip&b&v& [= <-] &Alloc&c&z& [= <-] &Clear&f&last& [= <-] &Decl&Q&T);subst q t.
inversion Skip;subst;match goal with E:evaluate(panLang.Skip,_)=(None,_) |- _=>rewrite evaluate_eqn in E;injection E as<- end.
unfold YbS7 in Alloc;inversion Alloc;subst.
- match goal with E:QJ.entry_call _ _ _ _ _ _|- _=>destruct E as(vs&Args&L&_);injection Args as<-;unfold lookup_code in L;rewrite C,Yex in L;destruct(_&&_)%bool in L;discriminate L end.
- match goal with Enter:QJ.entry_call _ _ _ _ _ _,Body:evaluate(_,_)=(Some(panSem.Return _),_) |- _=>destruct Enter as(vs&A&L&_);injection A as<-;rewrite C in L;destruct(YAp _ _ _ _(dec_clock s)_ hp fp sp _ C P O L Body)as(-> &Room&New&Order&Mem)end.
change(w2n hp+96<=w2n(Yac hp(n2w 96)))in Room.
unfold YbS6 in Clear;inversion Clear;subst.
assert(Cu:code u=Yi)by exact(eq_trans(evaluate_code_invariant _ _ _ _ H7)C).
lazymatch goal with E:evaluate(YbS4,?st)=(None,?u) |- _=>assert(AtOut:eval st(loc "out")=Some(ValWord hp))by(unfold loc;cbn[eval set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity);pose proof(YQd st u(loc "out")(Const(n2w 96))hp 96 Cu AtOut eq_refl ltac:(vm_compute;reflexivity)ltac:(pose proof(w2n_lt(Yac hp(n2w 96)));lia)E)as(Loc&Glob&Clean)end.
unfold YbS5 in Decl;inversion Decl;subst;cbn[set_var set_locals memory];rewrite Clean.
+cbn[set_var set_locals memory];rewrite Mem;reflexivity.
+left;lia.
Qed.
End Q4f.
Module Qac0.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import asm.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QU QfC Qgv Qa6.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QnG Qak Qbt QaN QaI QJ Qf1.
Local Opaque Ybe YdO YkY evaluate Yi guestAst.
Import QCu QcE QGw.
Local Opaque create_branch YCM Ytp evaluate Yi.
Import QaP Qhi Qgq.
Import SourceSemantics Parameters.
Import alignment.
Import Qab QaP.
Import ffi.
Import QaX.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import asm.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QU QfC Qgv Qa6.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QnG Qak Qbt QaN QaI QJ Qf1.
Local Opaque Ybe YdO YkY evaluate Yi guestAst.
Import QT.
Local Lemma Yd62 {F} (s t:state 64 F)rv msg:Ya s(strlit "msg")msg ->code s=Yi ->eval s YMO=Some(ValWord(n2w 0)) ->evaluate(YdO,s)=(Some(panSem.Return rv),t) ->exists entry mid out frame,Ya s(strlit "out")out/\reached YdO s Ycl entry/\ evaluate(Ycl,entry)=(Some(panSem.Return(ValWord frame)),mid) /\ Yl entry=Yl s/\Ya entry(strlit "msg")msg.
Proof.
intros Msg C Guard E;rewrite(proj2 YrR)in E.
set(sel:=If YMO create_branch YKX).
assert(Route:evaluate(sel,s)=evaluate(YKX,s))by(unfold sel;rewrite(evaluate_eqn(If _ _ _));cbn[evaluate_body];rewrite Guard;reflexivity).
rewrite evaluate_eqn in E;cbn[evaluate_body]in E;rewrite fix_clock_evaluate in E;fold sel in E;rewrite Route in E.
destruct(evaluate(YKX,s))as[[r|]u]eqn:Call.
{ injection E as -> ->;exfalso;exact(QcE.YiI YKX eq_refl _ _ _ Call). }
destruct(Yqi _ _ _ _ _ Call)as(vs&p&ls&rt&ret&mid&Args&Look&Exec& ->).
assert(D:FLOOKUP Yi(strlit "process_message")=Some([(strlit "msg",One)],(Ycl,One)))by(vm_compute;reflexivity).
pose proof(Yak _ _ _ _ _ _ _ _ _ C D Look)as ->.
assert(Clock:clock s<>0)by(intro Z;unfold YKX in Call;rewrite evaluate_eqn in Call;cbn[evaluate_body]in Call;rewrite Args,Look,Z in Call;discriminate Call).
set(entry:=set_locals ls(dec_clock s))in*;set(post:=set_var(strlit "frame")ret(set_locals(locals s)mid))in*.
destruct(YbCr post t rv E)as(out&frame&Out&Frame).
assert(Ret:ret=ValWord frame)by(unfold post,Ya in Frame;cbn[set_var set_locals locals]in Frame;rewrite FLOOKUP_UPDATE in Frame;injection Frame as Eq;exact Eq).
subst ret.
assert(Reach:reached YdO s Ycl entry).
{ rewrite(proj2 YrR);eapply reached_child;[eapply reached_child;[eapply reached_child;[apply reached_root|apply seq_left_run]|exact(branch_run _ _ _ _ _ Guard)]|].
eapply(called_run _ _ _ _ Ycl ls rt);exists vs;auto. }
exists entry,mid,out,frame;split;[exact Out|split;[exact Reach|split;[exact Exec|]]].
split;[reflexivity|].
cbn[extra.OPT_MMAP eval]in Args;rewrite Msg in Args;injection Args as<-.
unfold lookup_code in Look;rewrite C,D in Look;destruct(_&&_)%bool in Look;[injection Look as Ls _;unfold entry;rewrite<-Ls;reflexivity|discriminate Look].
Qed.
Import QaT.
End Qac0.
Module Q8c.
Import Qbs QmW.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import asm.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QU QfC Qgv Qa6 QZ.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QnG Qbt QY QaN QQ QaI QJ Qf1.
Local Opaque Ybe YdO YkY evaluate Yi guestAst.
Import QCu QGw.
Local Opaque create_branch YCM Ytp evaluate Yi.
Import Qad QaP Qhi Qgq.
Import SourceSemantics Parameters.
Import alignment.
Import Qab Qaf Qae QaP.
Import ffi.
Import Qgm QaX Qxh QjL QoN Qaa QDc.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import asm.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QU QfC Qgv Qa6 QZ.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QnG Qbt QY QaN QQ QaI QJ Qf1.
Local Opaque Ybe YdO YkY evaluate Yi guestAst.
Import QT Qck QLC.
Example wrapper_allocation_keys:tail_key_check(strlit "bs")5 Ypg YhF=true/\tail_key_check(strlit "ts")5 Ypg YhF=true.
Proof. vm_compute;split;reflexivity. Qed.
Import Qac0 Qt2 Qac.
Lemma Yd63 {F}(s t:state 64 F)msg ptr te bs pl rows n bo arr tx log builder out:mapped s ->Ya s(strlit "msg")msg ->Ypy s msg ->Yj s msg 24=panSem.Word ptr ->sourceBase<=w2n ptr ->Yht s msg te ->Ya2 s bs pl rows n bo arr tx log builder ->evaluate(Ybe,s)=(Some(panSem.Return(ValWord out)),t) ->exists en mid frame,reached Ybe s Ycl en/\evaluate(Ycl,en)=(Some(panSem.Return(ValWord frame)),mid) /\ Ya en(strlit "msg")msg/\Yht en msg te/\Ya2 en bs pl rows n bo arr tx log builder/\exists hp stop,table_heap_frame s en hp stop.
Proof.
intros M Msg Region Cell Bound Empty G Run;pose proof(proj1 M)as C.
destruct(Yg9 _ _ _ _(proj1 YrR)_ _ _ _ _(reached_root Ybe s)Run)as(route&last&Path&Visit&_&R).
pose proof(Y60 _ _ _ _ _ Path)as Steps;change(follows_route Ypg YhF s YdO route)in Steps.
destruct(YRG s route YdO msg ptr C Msg Region Cell Steps)as(_&Arg&Read&base&Out&Fit).
destruct(Qac0.Yd62 route last _ msg Arg(YJ _ _ C _ _ Visit) (Ycyc route last msg ptr _ Arg Read Bound R)R)as(en&mid&base' &frame&Out' &Sub&Call&Frame&In).
pose proof(reached_trans _ _ _ _ _ _ Visit Sub)as RR.
destruct Region as(hp&fp&sp&P&O&End).
pose proof G as(h&old&fresh&H&Al&Hi&_);pose proof(proj1 P)as Hp;unfold Yn in H;rewrite Hp in H;injection H as<-.
destruct(YMB s route YdO hp fp sp C P O Steps)as(Ptrs&Order&Span&Keep).
set(stop:=Yac hp(n2w 96))in*.
pose proof(path_mapped _ _ _ _ M Visit)as Mr.
assert(Gr:table_heap_frame s route hp stop).
{ constructor;[exact(proj1 P)|exact(proj1 Ptrs)|..].
- destruct Order as(_&_&_&_&_&Aln&_);exact Aln.
- change(w2n hp<=w2n stop<=scratchStart);destruct Order as(_&HiStop&_);lia.
- exact(YIJ _ _ _ _ _ _ _ C(proj1 wrapper_allocation_keys)Steps).
- exact(YIJ _ _ _ _ _ _ _ C(proj2 wrapper_allocation_keys)Steps).
- now rewrite(proj2 Mr),(proj2 M).
- clear -Visit;induction Visit;[reflexivity|];rewrite<-IHVisit;destruct H;try reflexivity;try match goal with E:evaluate(_,_) = (_,_) |- _=>exact(proj1(proj2(proj2(evaluate_invariants _ _ _ _ E))))end.
- exact Keep. }
exists en,mid,frame;split;[exact RR|split;[exact Call|split;[exact In|]]].
split.
- destruct Empty as(Sz&Gap&Link&Zero);split;[exact Sz|split;[exact Gap|]].
assert(W:forall a,w2n a+8<=w2n hp ->memory en a=memory s a)by(intros a B;change(memory(Yl en)a=memory s a);rewrite Frame;exact(Keep a B)).
split;unfold Yj in*;rewrite W;first[assumption|rewrite Yo by(pose proof(w2n_lt hp);lia);lia].
- assert(Ge:table_heap_frame s en hp stop)by(exact(Yd31 s route en hp stop Frame Gr)).
split;[exact(Y7u s en bs pl rows n bo arr tx log builder hp stop G Ge)|exists hp,stop;exact Ge].
Qed.
End Q8c.
Module QAf.
Import Base Classical.
Import string.
Import words.
Import finite_map.
Import mlstring.
Import panLang.
Import panSem panProps.
Import QN QJ Qof QUp QbT.
Import Parameters.
Import QN QJ Qof QbT.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import Qab QdR QbJ.
Import extra.
Example actual_system_out_bind:YbfL=YhN/\YbfL=DecCall(strlit "out")One(strlit "process_message_call")[Var Local(strlit "m")]YbfK.
Proof. split;reflexivity. Qed.
End QAf.
Module Qac1.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ Qaf QaN Qag Qc4 QU ProtectedGlobal.
Open Scope N_scope.
Import Parameters.
Import Qa8 QQ Qby Qgj QgK QbE QaX QG.
Import SourceSemantics.
Import Qah QaT QG.
Local Opaque guestAst Yi.
Import lemmas.
Import Qaw QZ QU Qdh Qsa Qut Qgj QnJ.
Local Opaque functions keeps_key Qag.entry_ok YE6 forallb.
Import QHz QuJ QaNW QbE QjD QdR QnJ Qai.
Theorem Yd64 input ctxt s0 k call msg lower:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in reached QG.entry_call start YhN call ->Ya call(strlit "m")msg ->lower<=clock call ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->exists target bs,Yj call msg 24=panSem.Word target/\FLOOKUP(globals call)(strlit "bs")=Some(ValWord bs) /\w2n target+24<=w2n bs.
Proof.
intros D start Site Msg Cut U P.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YQ guestAst _ s0 D)]).
destruct(YcR3 start call(proj1 M)Site)as(sys&mid&ex&ef&target&ev&mark&after&Root&Route&_&_&_&Target&_).
destruct(Y9W input ctxt s0 k sys target D Root Target)as(bs&B&Old).
destruct(YcRb start call msg lower M(Yab _ _ _ D)Site U P Cut Msg)as(p&Name&_&_&Cell&_).
assert(T:Ya call(strlit "target")target)by(unfold Ya;rewrite(YmY _ _ _ _(strlit "target")_ _ system_prefix_to_out ltac:(vm_compute;reflexivity) (YJ _ _(proj1 M)_ _ Root)Route);exact Target).
unfold Ya in Name,T;rewrite T in Name;injection Name as<-.
exists target,bs;split;[exact Cell|split;[|exact Old]].
rewrite(proj2(Yaj _ _(proj1 QnJ.block_pointer_after_init)_ _ _ _(YJ _ _(proj1 M)_ _ Root) (eq_refl:keeps_key(strlit "bs")Ydu(Yh guestFn_process_unchecked_system_transaction)=true) (YdG _ _ _ _ _ Route)));exact B.
Qed.
End Qac1.
Module QDf.
Import QaC Qbs QaI Qai Qaa.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ QaN Qc4 QU ProtectedGlobal.
Open Scope N_scope.
Import Parameters.
Import QQ QaX QG Qae.
Import SourceSemantics.
Import Qah QaT Qaa QG.
Local Opaque guestAst Yi.
Import lemmas.
Import Qaw QZ QU Qaa QgU QbX Qab Qau Qfq Qa7.
Import alignment.
Import QbJ QdR Qac1 QaNW QTO QTT QWB Q5E.
Definition Ygk {F}(s:state 64 F)(msg bs:word 64):=exists ptr,sourceBase<=w2n ptr/\w2n ptr+24<=w2n bs/\Yj s msg 24=Word ptr/\Yj s msg 32=Word ptr/\ Yj s msg 104=Word ptr/\Yj s msg 136=Word(n2w 0) /\forall j,7<=j<=10 ->Yj s msg(8*j)=Word(n2w 0).
Lemma YFI {F}(s:state 64 F)msg bs:Ygk s msg bs ->Yd1y s msg.
Proof. intros(ptr&L&_&V&R&_&_&Z);split;[exists ptr;auto|exact Z]. Qed.
Lemma Y2B {F}(s t:state 64 F)msg bs hp stop:Ygk s msg bs ->table_heap_frame s t hp stop ->w2n msg+176<=w2n hp ->Ygk t msg bs.
Proof.
intros(ptr&L&End&V&R&Code&Flag&Z)[_ _ _ _ _ _ _ _ Keep]Fit.
exists ptr;split;[exact L|split;[exact End|]];unfold Yj in*.
assert(K:forall off,off+8<=176 ->memory t(msg+n2w off)%w=memory s(msg+n2w off)%w).
{ intros off Small;apply Keep;rewrite Yo by(pose proof(w2n_lt hp);lia);lia. }
split;[rewrite K by lia;exact V|split;[rewrite K by lia;exact R|split;[rewrite K by lia;exact Code|split;[rewrite K by lia;exact Flag|intros j J;rewrite K by lia;exact(Z j J)]]]].
Qed.
Lemma YQs {F}(s t:state 64 F)bs pl rows n bo arr tx log builder msg fence first hp stop:Yc7 s bs pl rows n bo arr tx log builder msg fence first ->table_heap_frame s t hp stop ->w2n msg+176<=w2n hp.
Proof.
intros(h&old&fresh&warm&H&_&_&_&_&_&Top&Limit&_) [P _ _ _ _ _ _ _ _].
unfold Yn in H;rewrite P in H;injection H as<-;lia.
Qed.
Theorem Yd65 input ctxt s0 k wrapper msg lower bs:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in reached QG.entry_call start YhN wrapper ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->lower<=clock wrapper ->Ya wrapper(strlit "m")msg ->FLOOKUP(globals wrapper)(strlit "bs")=Some(ValWord bs) ->Ygk wrapper msg bs.
Proof.
intros D start At U P Time Msg Bs;assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YQ guestAst _ s0 D)]).
destruct(YcRb start wrapper msg lower M(Yab _ _ _ D)At U P Time Msg)as(ptr&Target&L&_&V&Rec).
destruct(Yd64 input ctxt s0 k wrapper msg lower D At Msg Time U P)as(v&base&Q&B&End).
rewrite V in Q;injection Q as<-;rewrite Bs in B;injection B as<-.
exists ptr;split;[exact L|split;[exact End|split;[exact V|split;[exact Rec|split;[exact(YcbP start wrapper msg ptr lower M(Yab _ _ _ D)At U P Time Msg Target)|split;[exact(YcSO input ctxt s0 k wrapper msg lower D At U P Time Msg)|]]]]]].
intros j J;exact(Yd1x input ctxt s0 k wrapper msg lower j J D At U P Time Msg).
Qed.
End QDf.
Module Qac2.
Import Qai.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ QaN Qc4 ProtectedGlobal.
Open Scope N_scope.
Import Parameters.
Import QY Qgj QaX QG.
Import SourceSemantics.
Import QaT QG.
Local Opaque guestAst Yi.
Import lemmas.
Import QgU QbX Qb2 Qfs QcD QdT Qdz Qab Qay QfG Qau Qce Qfq QbC.
Theorem Yd66 input ctxt s0 k sys lower:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in reached QG.entry_call start(Yh guestFn_process_unchecked_system_transaction)sys ->lower<=clock sys ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->exists b first bo arr pl rows n bs,reached QG.entry_call start YaO b/\ reached YaO b(Yh guestFn_process_unchecked_system_transaction)first/\ Yl first=Yl b/\(first=sys \/Y2N Yk3 b Yoh first sys) /\ YFl first bo arr(n2w 0) /\withdrawal_inputs b pl rows n bs/\w2n bs+80<=w2n(YD bs) /\YGD first bs pl rows n bo arr.
Proof.
intros D start Sys Cut U P.
destruct(YcxJ input ctxt s0 k sys lower D Sys Cut U P)as(b&first&hdr&bo&arr&pl&rows&n&bs&Visit&At&Frame&Which&J&W&KeyEnd&Low&Group&Builder).
pose proof(YmX input ctxt s0 k first _ first D(reached_trans _ _ _ _ _ _ Visit At)(reached_root _ _))as Key.
exists b,first,bo,arr,pl,rows,n,bs;exact(conj Visit(conj At(conj Frame(conj Which(conj J(conj W(conj(proj1(proj2 Group))(YcxS b first hdr bs pl rows n bo arr Frame W Group KeyEnd Low Key J Builder)))))))).
Qed.
End Qac2.
Module Qac3.
Import Base Classical.
Import words.
Import finite_map.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import QJ QaN Qab.
Open Scope N_scope.
Local Opaque evaluate.
Import QN QT QzU.
Lemma Yd67 {F} root(start s t:state 64 F)key sh f args q ret:code s=Yi ->@YbNh F f ->reached root start(DecCall key sh f args q)s ->evaluate(DecCall key sh f args q,s)=(Some(Exception(strlit "EvmErr")ret),t) ->exists vs b ls rt v mid last,extra.OPT_MMAP(eval s)args=Some vs/\lookup_code(code s)f vs=Some(b,(ls,rt)) /\ reached root start b(set_locals ls(dec_clock s)) /\evaluate(b,set_locals ls(dec_clock s))=(Some(panSem.Return v),mid) /\ reached root start q(set_var key v(set_locals(locals s)mid)) /\ evaluate(q,set_var key v(set_locals(locals s)mid))=(Some(Exception(strlit "EvmErr")ret),last) /\Yl t=Yl last.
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
End Qac3.
Module QkV.
Import Base Classical.
Import words.
Import finite_map.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import QJ QaN Qab.
Open Scope N_scope.
Local Opaque evaluate.
Import QN QT QzU Qac3 QhD Qa1.
Definition YdK(raised:bool)(v:panSem.v 64):option(result 64):=Some(if raised then Exception(strlit "EvmErr")v else panSem.Return v).
Lemma Yd68 {F} raised root(start s t:state 64 F)key sh f args q ret:code s=Yi ->@YbNh F f ->reached root start(DecCall key sh f args q)s ->evaluate(DecCall key sh f args q,s)=(YdK raised ret,t) ->exists vs b ls rt v mid last,extra.OPT_MMAP(eval s)args=Some vs/\lookup_code(code s)f vs=Some(b,(ls,rt)) /\ reached root start b(set_locals ls(dec_clock s)) /\evaluate(b,set_locals ls(dec_clock s))=(Some(panSem.Return v),mid) /\ reached root start q(set_var key v(set_locals(locals s)mid)) /\ evaluate(q,set_var key v(set_locals(locals s)mid))=(YdK raised ret,last) /\Yl t=Yl last.
Proof. intros C Safe;destruct raised;[apply Yd67;assumption|apply YLm]. Qed.
Lemma Yd69 {F} raised name sh e p(s t:state 64 F)value:evaluate(Dec name sh e p,s)=(YdK raised value,t) ->exists v u,eval s e=Some v/\ evaluate(p,set_var name v s)=(YdK raised value,u) /\ t=set_locals(res_var(locals u) (name,FLOOKUP(locals s)name))u.
Proof.
destruct raised;[|apply returned_decl]. cbn[YdK];rewrite evaluate_eqn;cbn[evaluate_body]. destruct(eval s e)as[v|];[|discriminate];destruct(bool_decide _);[|discriminate]. destruct(evaluate(p,_))as[r u]eqn:B;intros[= -> <-];exists v,u;auto.
Qed.
Lemma Yd6A {F} raised(s t:state 64 F)g arm q ret: (forall w,eval s g=Some(ValWord w) ->w=n2w 0) ->evaluate(Seq(If g arm Skip)q,s)=(YdK raised ret,t) ->evaluate(q,s)=(YdK raised ret,t).
Proof.
all:destruct raised;cbn[YdK];intros Zero Run;rewrite evaluate_eqn in Run;cbn[evaluate_body]in Run;rewrite fix_clock_evaluate,(evaluate_eqn(If _ _ _))in Run;cbn[evaluate_body]in Run.
all:destruct(eval s g)as[[[w]| |]|]eqn:V;try discriminate Run;specialize(Zero w eq_refl);subst w.
all:change(negb(bool_decide((n2w 0:word 64)=n2w 0)))with false in Run;rewrite(evaluate_eqn Skip)in Run;exact Run.
Qed.
Lemma Yd6B {F} raised root(start s t:state 64 F)g arm q ret:reached root start(Seq(If g arm Skip)q)s ->(forall w,eval s g=Some(ValWord w) ->w=n2w 0) ->evaluate(Seq(If g arm Skip)q,s)=(YdK raised ret,t) ->reached root start q s.
Proof.
all:destruct raised;cbn[YdK];intros At Zero Run;apply(reached_child _ _ _ _ _ _ At);apply seq_right_run.
all:rewrite evaluate_eqn in Run;cbn[evaluate_body]in Run;rewrite fix_clock_evaluate,(evaluate_eqn(If _ _ _))in Run;cbn[evaluate_body]in Run.
all:rewrite evaluate_eqn;cbn[evaluate_body];destruct(eval s g)as[[[w]| |]|]eqn:V;try discriminate Run.
all:specialize(Zero w eq_refl);subst;reflexivity.
Qed.
End QkV.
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
Import QyQ.
Open Scope N_scope.
Import QN QT.
Import FrameIterationWork Qer.
Import Qvv Qa6 Qa3 Qa5 QJ.
Import ProtectedGlobal.
Import Qab.
Local Opaque evaluate.
Import QaI.
Import SourceSemantics.
Import QhK Qdu Qao.
Import asm.
Import panLang.
Import Qhk.
Import Parameters.
Import SourceSemantics Parameters.
Import QkV.
Definition Yd6C:prog 64:=Call(Some(None,None))(strlit "prepare_dispatch")[].
Definition Yd6D:prog 64:=Seq Skip(panLang.Return(Const(n2w 0))).
Lemma Y4r {F}(s:state 64 F)q:evaluate(Seq Skip q,s)=evaluate(q,s).
Proof. rewrite evaluate_eqn;cbn[evaluate_body];rewrite fix_clock_evaluate,(evaluate_eqn Skip);reflexivity. Qed.
Lemma Yd6E {F}(s:state 64 F):evaluate(Yd6D,s)=(Some(panSem.Return(ValWord(n2w 0))),empty_locals s).
Proof. unfold Yd6D;rewrite Y4r,evaluate_eqn;reflexivity. Qed.
Lemma Yd6F {F} raised(s t:state 64 F)rv:code s=Yi ->evaluate(Seq Yd6C Yd6D,s)=(YdK raised rv,t) ->exists en fin v,reached(Seq Yd6C Yd6D)s YaL en/\Yl en=Yl s/\ evaluate(YaL,en)=(YdK raised v,fin) /\Yl t=Yl fin.
Proof.
intros C Run;rewrite evaluate_eqn in Run;cbn[evaluate_body]in Run;rewrite fix_clock_evaluate in Run.
assert(Fn:FLOOKUP Yi(strlit "prepare_dispatch")=Some([],(YaL,One)))by(vm_compute;reflexivity).
unfold Yd6C in Run;rewrite(evaluate_eqn(Call _ _ _))in Run;cbn[evaluate_body extra.OPT_MMAP]in Run.
assert(L:lookup_code(code s)(strlit "prepare_dispatch")([]:list(panSem.v 64))=Some(YaL,(FEMPTY,One))).
{ unfold lookup_code;rewrite C,Fn;cbn[list.LENGTH list.ZIP List.map fst snd].
assert(Distinct:list.LIST_REL(fun(arg:varname*shape)(v:panSem.v 64)=>snd arg=shape_of v)[][])by constructor.
now rewrite((proj2(bool_decide_spec _))Distinct). }
rewrite L in Run.
destruct(clock s=?0)eqn:Tick;[destruct raised;discriminate Run|];apply N.eqb_neq in Tick;rewrite fix_clock_evaluate in Run.
set(en:=set_locals FEMPTY(dec_clock s)).
assert(At:reached(Seq Yd6C Yd6D)s YaL en).
{ eapply reached_child;[eapply reached_child;[apply reached_root|apply seq_left_run]|];unfold Yd6C;apply called_run with(rt:=One);exists[];split;[reflexivity|split;[exact L|exact Tick]]. }
lazymatch type of Run with context[evaluate(YaL,?st)]=>change st with en in Run end.
destruct(evaluate(YaL,en))as[[r|]fin]eqn:R;[destruct r|];try(destruct raised;discriminate Run).
all:try match type of Run with context[negb ?test]=>destruct(negb test)eqn:Check;[destruct raised;discriminate Run|]end.
all:try rewrite Yd6E in Run.
all:destruct raised;cbn[YdK]in Run;try discriminate Run;injection Run as Eq End;subst;do 3 eexists;split;[exact At|split;[reflexivity|split;[exact R|reflexivity]]].
Qed.
End Qac4.
Module Qac5.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Qab QJ QaN QN QT Qdj QaI Qfx QG Qak.
Open Scope N_scope.
Local Opaque evaluate Yi.
Lemma Yd6G {F}(s t:state 64 F)ret:code s=Yi ->evaluate(YKu,s)=(Some(panSem.Return ret),t) ->exists en failed exn handler,Yl en=Yl s/\ reached YKu s Ya0 en/\ evaluate(Ya0,en)=(Some(Exception(strlit "EvmErr")exn),failed) /\ Yl handler=Yl failed/\ reached YKu s YkN handler/\ evaluate(YkN,handler)=(Some(panSem.Return ret),t).
Proof.
intros C Run;unfold YKu in Run;rewrite evaluate_eqn in Run;cbn[evaluate_body extra.OPT_MMAP]in Run.
destruct(lookup_code _ _ _)as[[b[ls rt]]|]eqn:L;[|discriminate Run].
assert(Fn:FLOOKUP Yi(strlit "depth0_prepare")=Some([],(Ya0,One)))by(vm_compute;reflexivity).
pose proof(Yak _ _ _ _ _ _ _ _ _ C Fn L)as ->.
destruct(clock s=?0)eqn:Cl;[discriminate Run|apply N.eqb_neq in Cl];rewrite fix_clock_evaluate in Run.
assert(Enter:QJ.entry_call s(strlit "depth0_prepare")[]Ya0 ls rt)by(exists[];auto).
set(en:=set_locals ls(dec_clock s))in*;destruct(evaluate(Ya0,en))as[[res|]failed]eqn:E;[destruct res|];try discriminate Run.
all:try solve[destruct(negb _)in Run;discriminate Run].
destruct(bool_decide _)eqn:Tag in Run;[apply bool_decide_spec in Tag;subst|discriminate Run].
destruct(FLOOKUP _ _)as[sh|]eqn:Shape in Run;[|discriminate Run];destruct(_&&_)%bool eqn:Good in Run;[|discriminate Run].
apply andb_true_iff in Good as(S&V);apply bool_decide_spec in S.
lazymatch type of Run with evaluate(_,?h)=_=>exists en,failed,v,h end.
split;[reflexivity|split;[eapply reached_child;[apply reached_root|eapply called_run;exact Enter]|]].
split;[exact E|split;[reflexivity|split;[eapply reached_child;[apply reached_root|eapply handler_run;eassumption]|exact Run]]].
Qed.
Import QaP.
End Qac5.
Module QZ2.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Qab QJ QaN QN QT Qdj QaI Qfx Qaj.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import Qdj Qfp.
Definition Yd6H {F} (raised:bool) (s finish t:state 64 F)(ret:panSem.v 64):Prop:=if raised then exists h last,reached YaA s YkN h/\Yl h=Yl finish/\evaluate(YkN,h)=(Some(panSem.Return ret),last) /\memory t=memory last else exists post,reached YaA s prepared post/\Yx post=Yx finish/\evaluate(prepared,post)=(Some(panSem.Return ret),t).
End QZ2.
Module Qoo.
Import Base Classical.
Import words.
Import string.
Import finite_map.
Import mlstring.
Import panLang.
Import Ast.
Import QN Qav.
Open Scope N_scope.
Import panSem.
Import Q6q QzU QJ.
Definition Yd6I:=map strlit[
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
Definition Ypr(f:funname):=existsb(fun n=>bool_decide(f=n))Yd6I.
Definition Y8o(p:prog 64):=match p with Raise tag _=>bool_decide(tag=strlit "EvmErr")|_=>false end.
Example dispatch_nonfee_closed:forallb(YaG Y8o Ypr)(functions guestAst)=true.
Proof. vm_compute;reflexivity. Qed.
Local Opaque Yi guestAst evaluate.
Lemma Yin {F} f:Ypr f=true ->@YbNh F f.
Proof.
intros Name args p ls rt L s t err C E.
unfold lookup_code in L;destruct(FLOOKUP Yi f)as[[ps[b sh]]|]eqn:Decl;[|discriminate L].
destruct(_&&_)%bool in L;[injection L as<- _<-|discriminate L].
pose proof(Yayw Y8o Ypr dispatch_nonfee_closed f ps b sh Decl Name)as Check.
destruct(YcCx(strlit "EvmErr")err(b,s)t E)as(label&e&u&At& -> &_).
pose proof(YaS Y8o Ypr dispatch_nonfee_closed b s(Raise(strlit "EvmErr")e)u C Check At)as Abs;discriminate Abs.
Qed.
End Qoo.
Module Q9A.
Import Base Classical.
Import words alignment.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import Parameters.
Import QT QN QJ QU Qof QUp QaP Qhi Qeg.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import finite_map.
Import panLang.
Import Qhl Qj0.
Import SourceSemantics.
Import QBb QaI Qab Qao Qfp.
Local Opaque guestAst.
Import FrameIterationWork Qfx Qab.
Import QaT.
Import alignment.
Import QTO Qf1.
Import lemmas.
Import asm.
Import panLang.
Import QbJ Qak.
Local Opaque guestAst Yi evaluate.
Import QaN Qab QNC Qac3 Qoo.
Lemma Yd6J {F} root(start s t:state 64 F)key sh e q err:reached root start(Dec key sh e q)s ->evaluate(Dec key sh e q,s)=(Some(Exception(strlit "EvmErr")err),t) ->exists v u,reached root start q(set_var key v s) /\ evaluate(q,set_var key v s)=(Some(Exception(strlit "EvmErr")err),u) /\Yl t=Yl u.
Proof.
intros At E;rewrite evaluate_eqn in E;cbn[evaluate_body]in E;destruct(eval s e)as[v|]eqn:V;[|discriminate].
destruct(bool_decide _)eqn:S;[apply bool_decide_spec in S|discriminate].
destruct(evaluate(q,_))as[r u]eqn:R;injection E as -> <-;exists v,u;split;[eapply reached_child;[exact At|apply dec_run;assumption]|split;[exact R|reflexivity]].
Qed.
Theorem Yd6K {F} root(start s t:state 64 F)msg ret:code s=Yi ->reached root start Yd2G s ->Ya s(strlit "msg")msg ->evaluate(Yd2G,s)=(Some(Exception(strlit "EvmErr")ret),t) ->exists u z,reached root start YfI u/\Ya u(strlit "msg")msg/\Yl u=Yl s/\evaluate(YfI,u)=(Some(Exception(strlit "EvmErr")ret),z) /\Yl t=Yl z.
Proof.
intros C At Msg Run;rewrite code_resume_shape in At,Run.
destruct(Yd6J _ _ _ _ _ _ _ _ _ At Run)as(v&l&A&Body&Exit).
destruct(Yd6J _ _ _ _ _ _ _ _ _ A Body)as(n&l' &A' &Next&Exit').
destruct(Yd67 _ _ _ _ _ _ _ _ _ _(C:code(set_var(strlit "code_n")n(set_var(strlit "code")v s))=Yi) (Yin(strlit "get_delegated_code_address")eq_refl)A' Next)as(vs&pc&ls&rt&val&z&last&Args&Look&_&Test&Post&Tail&Final).
assert(Fn:FLOOKUP Yi(strlit "get_delegated_code_address")=Some([(strlit "code",One);(strlit "n",One)],(Yh guestFn_get_delegated_code_address,One)))by(vm_compute;reflexivity).
change(lookup_code(code s)(strlit "get_delegated_code_address")vs=Some(pc,(ls,rt)))in Look;pose proof(Yak _ _ _ _ _ _ _ _ _ C Fn Look)as ->.
lazymatch type of Tail with evaluate(_,?post)=_=>exists post,last end;split;[exact Post|split].
- unfold Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;exact Msg.
- split;[lazymatch type of Test with evaluate(_,?callee)=_=>exact(Yd2J callee _ _ C Test)end|split;[exact Tail|now rewrite Exit,Exit',Final]].
Qed.
End Q9A.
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
Import QyQ.
Open Scope N_scope.
Import Qam QZ QN QT QU.
Import FrameIterationWork Qer.
Import Qvv Qa6 Qa3 Qa5 QJ.
Import ProtectedGlobal.
Import QQ Qab.
Local Opaque evaluate.
Import QaI.
Import SourceSemantics.
Import Qag Qcl Qco QhK Qdu Qao Qcc.
Import asm.
Import panLang.
Import Qhk Q1z.
Import Parameters.
Import QEj.
Import SourceSemantics Parameters.
Import QFK Qxe QWs QaP QaMx.
Theorem Yd6L {F}(en s:state 64 F)ev msg addr a e dst value:code en=Yi ->FLOOKUP(globals en)(strlit "ev")=Some(ValWord ev) ->memaddrs en(ev+n2w 112)%w ->Yj en ev 112=panSem.Word msg -> (forall i,List.In i[104;112;120;168] ->addr<>(msg+n2w i)%w) ->reached YaL en(Store a e)s ->YX0(Store a e)=true ->eval s a=Some(ValWord dst) ->eval s e=Some value ->misses_words addr dst(flatten value).
Proof.
intros C Ev D Cell Away At Mark Dest Value.
pose proof(YbRB en s ev msg(Store a e)C Ev D Cell At Mark)as M.
destruct(YL0 YX0 Yo7 dispatch_writer_exclusion YaL FEMPTY dispatch_message_shapes en s a e C ltac:(intros k sh Bad;discriminate Bad)At Mark value Value)as(w& ->).
destruct(YbRC a e Mark)as(i&In& ->).
rewrite(Ybh s _ msg _ M)in Dest;injection Dest as<-;split;[|exact Logic.I].
exact(Away i In).
Qed.
Lemma Yd6M {F}(en s t:state 64 F)ev msg addr a e r:mapped en ->FLOOKUP(globals en)(strlit "ev")=Some(ValWord ev) ->Yd4 ev ->Yj en ev 112=panSem.Word msg ->(forall i,List.In i[104;112;120;168] ->addr<>(msg+n2w i)%w) ->(forall i,i<=192 ->addr<>(ev+n2w i)%w) ->reached YaL en(Store a e)s ->YbRM a e=true ->evaluate(Store a e,s)=(r,t) ->memory t addr=memory s addr.
Proof.
intros M Ev Cells V Away Below At Q E;pose proof(proj1 M)as C.
assert(Sep:forall dst v,eval s a=Some(ValWord dst) ->eval s e=Some v ->misses_words addr dst(flatten v)).
{ intros dst v Dest Val;unfold YbRM in Q;apply Bool.orb_true_iff in Q as[Message|Frame].
+apply(Yd6L en s ev msg addr a e dst v C Ev);try assumption.
rewrite(proj2 M);apply(proj2 Cells);try lia;reflexivity.
+destruct(YL0 Y5b Yo7 dispatch_frame_nested YaL FEMPTY dispatch_frame_shapes en s a e C ltac:(intros k sh Bad;discriminate Bad)At Frame v Val)as(w& ->).
destruct(YbRI a e Frame)as(i&Inside& ->).
pose proof(proj2(Yaj _ _(proj1 active_writer_table)_ en _ _ C dispatch_keeps_ev At))as G.
change(eval s(YfK(strlit "ev")i)=Some(ValWord dst))in Dest;rewrite(YdJ s _ ev i(eq_trans G Ev))in Dest;injection Dest as<-;split;[|exact Logic.I].
assert(B:i<=80)by(destruct Inside as[<-|[<-|[<-|[]]]];lia).
apply Below;lia. }
rewrite evaluate_eqn in E;cbn[evaluate_body]in E.
destruct(eval s a)as[[[dst]| | ]|]eqn:A in E;try solve[injection E as<- <-;reflexivity].
destruct(eval s e)as[v|]eqn:Val in E;[|injection E as<- <-;reflexivity].
destruct(mem_stores _ _ _ _)as[m|]eqn:Put in E;injection E as<- <-;[|reflexivity].
exact(YDs _ _ _ _ _ _(Sep dst v A Val)Put).
Qed.
End Qac6.
Module Q12.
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
Import QyQ.
Open Scope N_scope.
Import QT.
Import FrameIterationWork Qer.
Import Qvv Qa6 Qa3 Qa5 QJ.
Import ProtectedGlobal.
Import Qab.
Local Opaque evaluate.
Import QaI.
Import SourceSemantics.
Import QhK Qgk Qdu Qao.
Import asm.
Import panLang.
Import Parameters.
Import QEj.
Import SourceSemantics Parameters.
Import QFK Qxe QWs QaP QaMx.
Import asm.
Import QNC.
Import panLang.
Definition Yd6N:=match YfI with Seq(If _ p _)_=>p|_=>panLang.Skip end.
Definition YfZ:=match YfI with Seq _ p=>p|_=>panLang.Skip end.
Definition Yd6O:exp 64:=Cmp asm.NotEqual(Var Local(strlit "da"))(Const(n2w 0)).
Example delegation_tail_shape:YfI=Seq(If Yd6O Yd6N panLang.Skip)YfZ.
Proof. reflexivity. Qed.
Definition Y25(p:prog 64):=Yl5 p||match p with Store a e=>YbRM a e|_=>false end.
Example dispatch_final_check:Ye9 Y25(fun f=>bool_decide(f=strlit "compute_jumpdests"))YfZ=true.
Proof. vm_compute;reflexivity. Qed.
End Q12.
Module Qac7.
Import Base.
Import words.
Import finite_map.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Qab Qaj QJ QT QN.
Open Scope N_scope.
Import Ast.
Import string.
Import Qeg QaX.
Import asm.
Import Qab Qaj Qeg QaBZ.
Import lemmas.
Import Qbf.
Local Abbreviation has_body:= (Yh guestFn_htab_has).
Local Abbreviation find_body:= (Yh guestFn_htab_find_leaf).
Local Opaque evaluate Yi.
Lemma Yd6P {F}:@Y3Z F(Yh guestFn_is_warm_address).
Proof. apply(YdA _(Yb2 3));vm_compute;reflexivity. Qed.
End Qac7.
Module QY5.
Import Base Classical.
Import words alignment.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import Parameters.
Import QT QN QJ Qof QUp QaP Qhi Qeg.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import finite_map.
Import panLang.
Import Qhl Qj0.
Import SourceSemantics.
Import QBb QaI Qab Qao Qfp.
Local Opaque guestAst.
Import FrameIterationWork Qfx Qab.
Import QaT.
Import alignment.
Import QTO Qf1.
Import lemmas.
Import asm.
Import panLang.
Import QbJ Qo4 QjD.
Local Opaque guestAst Yi evaluate.
Import QaN Qab Qxi QqB Qbb.
Definition Yd6Q:=local_tail Yla.
Definition YjM:=match Yd6Q with Seq _ p=>p|_=>Skip end.
Definition Yd6R(n:N):prog 64:=Call(Some(None,None))(strlit "charge_gas")[Const(n2w n)].
Definition delegated_warm:=Call(Some(None,None))(strlit "warm_address")[Var Local(strlit "daddr")]:prog 64.
Definition warm_test:exp 64:=Cmp asm.NotEqual(Var Local(strlit "warm"))(Const(n2w 0)).
Example cold_access_shape:Yla=DecCall(strlit "warm")One(strlit "is_warm_address")[Var Local(strlit "daddr")]Yd6Q/\ Yd6Q=Seq(If warm_test(Yd6R 100)(Seq(Yd6R 3000)delegated_warm))YjM.
Proof. split;reflexivity. Qed.
End QY5.
Module Q5V.
Import Base Classical.
Import words alignment.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import Parameters.
Import QT QN QJ QQ QU Qof QUp QZ QaP Qhi Qeg.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import finite_map.
Import panLang.
Import Qhl Qj0.
Import SourceSemantics.
Import QBb QaI Qab Qao Qfp.
Local Opaque guestAst.
Import FrameIterationWork Qfx Qab.
Import QaT QaK.
Import alignment.
Import QTO Qf1.
Import lemmas.
Import asm.
Import panLang.
Import QbJ Qc2.
Local Opaque guestAst Yi evaluate.
Import QaN Qab Qbl QqB Qbb QaK.
Import QY5 QaT QaD QiN Qc2.
Definition warm_mark_args:list(exp 64):=[YgT 168;Var Local(strlit "addr");Const(n2w 1)].
Definition warm_mark:=Call(Some(None,None))(strlit "htab_set")warm_mark_args.
Import Qdi Qha Qa7 Qct Qar.
Lemma Yd6S {F}(s t:state 64 F)child tab key:mapped s ->Ya s(strlit "daddr")key ->FLOOKUP(globals s)(strlit "ev")=Some(ValWord child) ->Yao s child 168 tab ->evaluate(delegated_warm,s)=(None,t) ->exists setter_entry fin rv,Yl setter_entry=Yl s/\Yl t=Yl fin/\locals t=locals s/\ Ya setter_entry(strlit "t")tab/\Ya setter_entry(strlit "key")key/\ Ya setter_entry(strlit "value")(n2w 1) /\ evaluate(Yh guestFn_htab_set,setter_entry)=(Some(panSem.Return rv),fin).
Proof.
intros M K Ev(D&Slot)Run.
destruct(Ydi s t None _ _ Run)as(b&ls&sh&ret&z& (vs&Args&Look&_) &Call&Outer&Names).
cbn[extra.OPT_MMAP eval]in Args;rewrite K in Args;injection Args as<-.
assert(Fn:FLOOKUP Yi(strlit "warm_address")=Some([(strlit "addr",One)],(Yh guestFn_warm_address,One)))by(vm_compute;reflexivity).
unfold lookup_code in Look;rewrite(proj1 M),Fn in Look;destruct(_&&_)%bool in Look;[injection Look as<- <- <-|discriminate Look].
lazymatch type of Call with evaluate(_,?st)=_=>set(entry:=st)in*end.
change(evaluate(Seq warm_mark(panLang.Return(Const(n2w 0))),entry)=(Some(panSem.Return ret),z))in Call;destruct(YaE warm_mark _ entry z ret eq_refl Call)as(mid&Write&End).
assert(EndFrame:Yl z=Yl mid).
{ rewrite evaluate_eqn in End;cbn[evaluate_body eval]in End;destruct(_<=?_)in End;injection End as _<-;reflexivity. }
destruct(Ydi entry mid None _ _ Write)as(pc&l&rt&rv&fin& (vals&Read&L&_) &SetCall&Inner&_).
change(extra.OPT_MMAP(eval entry)[YgT 168;Var Local(strlit "addr");Const(n2w 1)]=Some vals)in Read.
cbn[extra.OPT_MMAP]in Read;rewrite(Ye1 entry child 168 tab Ev D Slot)in Read.
change(eval entry(Var Local(strlit "addr")))with(Some(ValWord key))in Read;injection Read as<-.
assert(Fs:FLOOKUP Yi(strlit "htab_set")=Some([(strlit "t",One);(strlit "key",One);(strlit "value",One)],(Yh guestFn_htab_set,One)))by(vm_compute;reflexivity).
unfold lookup_code in L;change(code entry)with(code s)in L;rewrite(proj1 M),Fs in L;destruct(_&&_)%bool in L;[injection L as<- <- <-|discriminate L].
lazymatch type of SetCall with evaluate(_,?st)=_=>set(setter_entry:=st)in*end.
exists setter_entry,fin,rv.
split;[reflexivity|split;[now rewrite Outer,EndFrame,Inner|split;[exact Names|]]].
exact(conj eq_refl(conj eq_refl(conj eq_refl SetCall))).
Qed.
Theorem Yd6T {F}(s t:state 64 F)child tab key bs tx msg fence first owns:mapped s ->Ya s(strlit "daddr")key ->FLOOKUP(globals s)(strlit "ev")=Some(ValWord child) ->Yao s child 168 tab ->Yj s msg 152=Word tab ->YaV s bs tx msg fence first owns ->owns bs 80 ->owns tx 72 ->owns fence(w2n first-w2n fence) ->w2n key+20<=dimword 64 -> (forall a,YcJ key 20 a ->exists b len,owns b len/\YA b len a) ->evaluate(delegated_warm,s)=(None,t) ->locals t=locals s/\YaV t bs tx msg fence first owns/\ forall b len a,owns b len ->YA b len a ->memory t a=memory s a.
Proof.
intros M K Ev Slot MsgSlot G Bs Tx Fam Fit Q Run.
destruct(Yd6S s t child tab key M K Ev Slot Run)as(setter_entry&fin&rv&Input&Output&Names&Table&Key&Value&SetCall).
assert(Gs:YaV setter_entry bs tx msg fence first owns).
{ change(YaV(Yl setter_entry)bs tx msg fence first owns);rewrite Input;exact G. }
assert(Ms:mapped setter_entry).
{ change(mapped(Yl setter_entry));rewrite Input;exact M. }
assert(SlotS:Yj setter_entry msg 152=Word tab).
{ change(Yj(Yl setter_entry)msg 152=Word tab);rewrite Input;exact MsgSlot. }
set(row:=Build_record_table 152 20 24 4).
destruct(Yd36 setter_entry fin bs tx msg fence first owns warm_fields row tab key(n2w 1)rv Bs Tx Fam Gs(or_introl eq_refl)SlotS Ms Table Key Value Fit Q SetCall)as(Group&Keep).
split;[exact Names|split].
- change(YaV(Yl t)bs tx msg fence first owns);rewrite Output;exact Group.
- intros b len a O C;change(memory(Yl t)a=memory(Yl s)a).
rewrite Output,<-Input;exact(Keep b len a O C).
Qed.
End Q5V.
Module Qac8.
Import Base Classical.
Import words alignment.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import Parameters.
Import QT QN QJ QQ QU Qof QUp QaP Qhi Qeg.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import finite_map.
Import panLang.
Import Qhl Qj0.
Import SourceSemantics.
Import QBb QaI Qab Qao Qfp.
Local Opaque guestAst.
Import FrameIterationWork Qfx Qab.
Import QaT.
Import alignment.
Import QTO Qf1.
Import lemmas.
Import asm.
Import panLang.
Import QbJ.
Local Opaque guestAst Yi evaluate.
Import QaN Qab Q12 Qxi Qbl QqB Qbb Qd8.
Example delegation_alloc_shape:Yd6N=YzX. Proof. reflexivity. Qed.
Lemma Yd6U {F}(s t:state 64 F)dst:mapped s ->Ya s(strlit "daddr")dst ->w2n dst+20<=dimword 64 ->evaluate(YbeR,s)=(None,t) ->locals t=locals s/\globals t=globals s/\YdS s t(w2n dst)20.
Proof.
intros M Key Room Run;destruct(Ydi s t None _ _ Run)as(b&ls&rt&ret&z& (vs&Args&Look&_) &Body&Frame&Loc).
cbn[YbeQ extra.OPT_MMAP eval]in Args;rewrite Key in Args;destruct(FLOOKUP(locals s)(strlit "da"))as[v|]in Args;[injection Args as<-|discriminate Args].
unfold lookup_code in Look;rewrite(proj1 M),(proj2 scan_code_lookup)in Look;destruct(_&&_)%bool in Look;[injection Look as<- <- <-|discriminate Look].
lazymatch type of Body with evaluate(_,?en)=_=>pose proof(YXV en z dst 20 ret eq_refl eq_refl ltac:(reflexivity)Room Body)as Cells;pose proof(YOk en z _(proj1 M)Body)as Globals end.
split;[exact Loc|split;[change(globals(Yl t)=globals s);rewrite Frame;exact Globals|]].
intros a Away;change(memory(Yl t)a=memory s a);rewrite Frame;exact(Cells a Away).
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
Import QT QN QJ Qof QUp QaP Qhi Qeg.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import finite_map.
Import panLang.
Import Qhl Qj0.
Import SourceSemantics.
Import QBb QaI Qab Qao Qfp.
Local Opaque guestAst.
Import FrameIterationWork Qfx Qab.
Import QaT.
Import alignment.
Import QTO Qf1.
Import lemmas.
Import asm.
Import panLang.
Import QbJ.
Local Opaque guestAst Yi evaluate.
Import QaN Qab QqB Qbb.
Import QlN Qoo Qus.
Lemma Yd6V {F} p:evm_error_free Ypr p=true ->@YEe F p.
Proof. exact(YA0 Ypr(@Yin F)p). Qed.
Import QHU.
Lemma Yd6W {F}(s t:state 64 F)f name arg w body tag err:FLOOKUP(code s)f=Some([(name,One)],(body,One)) ->eval s arg=Some(ValWord w) ->evaluate(Y6B f arg,s)=(Some(Exception tag err),t) ->exists last,evaluate(body,unary_entry s name w)=(Some(Exception tag err),last) /\memory t=memory last.
Proof.
intros Fn A E;rewrite evaluate_eqn in E;cbn[Y6B evaluate_body extra.OPT_MMAP]in E;rewrite A in E;cbn[option.OPTION_BIND Basics.compose]in E.
unfold lookup_code in E;rewrite Fn in E;destruct(_&&_)%bool in E;[|discriminate].
destruct(clock s=?0)in E;[discriminate|];rewrite fix_clock_evaluate in E.
destruct(evaluate(body,_))as[[r|]last]eqn:B;[destruct r|];try discriminate E.
- destruct(negb _)in E;discriminate E.
- injection E as -> -> <-;exists last;split;reflexivity.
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
Import QT QN QJ Qof QUp QaP Qhi Qeg.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import finite_map.
Import panLang.
Import Qhl Qj0.
Import SourceSemantics.
Import QBb QaI Qab Qao Qfp.
Local Opaque guestAst.
Import FrameIterationWork Qfx Qab.
Import QaT.
Import alignment.
Import QTO Qf1.
Import lemmas.
Import asm.
Import panLang.
Import QbJ.
Local Opaque guestAst Yi evaluate.
Import QaN Qab Q12 QqB Qbb.
Import QNC Qac9 Qus QaMg.
Lemma Yd6X {F} p q(s t:state 64 F)err:code s=Yi ->@YEe F p ->evaluate(Seq p q,s)=(Some(Exception(strlit "EvmErr")err),t) ->exists mid,evaluate(p,s)=(None,mid) /\evaluate(q,mid)=(Some(Exception(strlit "EvmErr")err),t).
Proof.
intros C Safe E;rewrite evaluate_eqn in E;cbn[evaluate_body]in E;rewrite fix_clock_evaluate in E.
destruct(evaluate(p,s))as[[r|]mid]eqn:Run;[injection E as -> <-;exfalso;exact(Safe _ _ _ C Run)|exists mid;auto].
Qed.
Lemma Yd6Y {F} root(start s t:state 64 F)err:reached root start YfI s ->code s=Yi ->evaluate(YfI,s)=(Some(Exception(strlit "EvmErr")err),t) ->reached root start Yd6N s/\ evaluate(Yd6N,s)=(Some(Exception(strlit "EvmErr")err),t).
Proof.
intros Site C Run;rewrite delegation_tail_shape in Site,Run.
pose proof(YcMx _ _ s t err C(Yd6V YfZ eq_refl)Run)as Branch.
rewrite evaluate_eqn in Branch;cbn[evaluate_body]in Branch;destruct(eval s Yd6O)as[[[w]| |]|]eqn:G;try discriminate Branch.
pose proof(branch_run Yd6O Yd6N panLang.Skip s w G)as B.
destruct(negb _)eqn:Which in Branch,B;[split;[eapply reached_child;[eapply reached_child;[exact Site|apply seq_left_run]|exact B]|exact Branch]|rewrite evaluate_eqn in Branch;discriminate].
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
Import QT QN QJ QQ QU Qof QUp QaP Qhi Qeg.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import finite_map.
Import panLang.
Import Qhl Qj0 Qad Qae.
Import SourceSemantics.
Import QBb QaI Qab Qao Qfp.
Local Opaque guestAst.
Import FrameIterationWork Qfx Qab.
Import QaT Qae.
Import alignment.
Import QTO Qf1.
Import lemmas.
Import asm.
Import panLang.
Import QbJ Qax.
Local Opaque guestAst Yi evaluate.
Import QaN Qab Q12 Qxi QEv QaZ Qad Qae QqB Qbb Qac8 QacA Qac3 Qoo QzU Qac9 QbS Qdi.
Definition delegation_outcome(err:option(v 64)):=match err with Some e=>Some(Exception(strlit "EvmErr")e)|None=>None end.
Lemma finished_delegation_bind {F} root(start s t:state 64 F)k sh f args q err:code s=Yi ->@YbNh F f ->reached root start(DecCall k sh f args q)s ->evaluate(DecCall k sh f args q,s)=(delegation_outcome err,t) ->exists vs b ls rt val z last,extra.OPT_MMAP(eval s)args=Some vs/\lookup_code(code s)f vs=Some(b,(ls,rt)) /\ evaluate(b,set_locals ls(dec_clock s))=(Some(panSem.Return val),z) /\reached root start q(set_var k val(set_locals(locals s)z)) /\ evaluate(q,set_var k val(set_locals(locals s)z))=(delegation_outcome err,last) /\Yl t=Yl last.
Proof.
intros C Safe R E;destruct err as[e|].
- destruct(Yd67 _ _ _ _ _ _ _ _ _ _ C Safe R E)as(vs&b&ls&rt&v0&z&last&Args&Look&_&Run&Site&End&Exit).
exists vs,b,ls,rt,v0,z,last;auto 7.
- destruct(YBo _ _ _ _ _ _ _ _ _ R E)as(vs&b&ls&rt&v0&z&last&Args&Look&_&Run&_&Site&End& ->).
exists vs,b,ls,rt,v0,z,last;repeat first[split;[assumption|]|assumption|reflexivity].
Qed.
Definition Yd6Z {F}(gate copied:state 64 F)hp stop:=Yn gate hp/\globals copied=globals gate|+(strlit "heap_ptr",ValWord stop) /\YdS gate copied(w2n hp)20.
Theorem Yd6a {F} (gate after:state 64 F)err bs tx msg fence first owns:mapped gate ->YaV gate bs tx msg fence first owns ->evaluate(Yd6N,gate)=(delegation_outcome err,after) ->exists hp stop copied last,reached Yd6N gate Yla copied/\evaluate(Yla,copied)=(delegation_outcome err,last) /\ Yl after=Yl last/\Ya copied(strlit "daddr")hp/\(aligned 3 hp/\w2n hp+24<=w2n stop/\Yd6Z gate copied hp stop) /\ YaV copied bs tx msg fence first(Yai owns hp stop).
Proof.
intros Mg G Run;pose proof(reached_root Yd6N gate)as Visit;rewrite delegation_alloc_shape in Visit,Run;unfold YzX in Visit,Run.
pose proof G as(hp&old&fresh&warm&Ptr&Al&Bound&_).
destruct(finished_delegation_bind _ _ _ _ _ _ _ _ _ err(proj1 Mg)(Yin(strlit "alloc")eq_refl)Visit Run)as(vs&b&ls&rt&val&z&last&Args&Look&Alloc&Site&Body&Exit).
injection Args as<-;unfold lookup_code in Look;rewrite(proj1 Mg),Yex in Look;destruct(_&&_)%bool in Look;[injection Look as<- <- <-|discriminate Look].
lazymatch type of Alloc with evaluate(_,?en)=_=>destruct(YdU en z(n2w 24)val(proj1 Mg)eq_refl Alloc)as(p&H&Room&Limit& -> &Mem&Gl)end.
change(Yn gate p)in H;unfold Yn in H;rewrite Ptr in H;injection H as<-.
specialize(Room Bound);change(w2n hp+24<=w2n(Yac hp(n2w 24)))in Room.
lazymatch type of Body with evaluate(_,?st)=_=>set(before:=st)in*end.
assert(Mb:mapped before)by(exact(YI _ _ _ _ Alloc Mg)).
assert(CopyTail:exists copied,evaluate(YbeR,before)=(None,copied) /\evaluate(Yla,copied)=(delegation_outcome err,last)).
{ destruct err as[e|];[exact(Yd6X _ _ _ _ e(proj1 Mb)(Yd6V YbeR eq_refl)Body)|exact(Ya1 _ _ _ _ Body)]. }
destruct CopyTail as(copied&Copy&Tail).
assert(Key:Ya before(strlit "daddr")hp)by(unfold before,Ya;cbn[set_var locals set_locals];rewrite FLOOKUP_UPDATE;reflexivity).
destruct(Yd6U before copied hp Mb Key ltac:(pose proof(w2n_lt(Yac hp(n2w 24)));lia)Copy)as(Names&Globals&Kept).
set(stop:=Yac hp(n2w 24))in*.
assert(BG:globals copied=globals gate|+(strlit "heap_ptr",ValWord stop))by(exact(eq_trans Globals Gl)).
pose proof(evaluate_invariants _ _ _ _ Alloc)as(D1&_&B1&_);pose proof(evaluate_invariants _ _ _ _ Copy)as(D2&_&B2&_).
assert(Obs:Yd6Z gate copied hp stop).
{ split;[exact Ptr|split;[exact BG|intros a Away;rewrite(Kept a Away);exact(f_equal(fun m=>m a)Mem)]]. }
exists hp,stop,copied,last;split;[eapply reached_child;[exact Site|apply seq_right_run;exact Copy]|split;[exact Tail|split;[exact Exit|split;[unfold Ya;rewrite Names;exact Key|split;[exact(conj Al(conj Room Obs))|]]]]].
apply(Ycy4 gate copied bs tx msg fence first hp stop owns G Ptr).
- unfold Yn;rewrite BG,FLOOKUP_UPDATE;reflexivity.
- unfold stop,Yac;apply aligned_align.
- exact(conj Room Limit).
- rewrite BG,FLOOKUP_UPDATE;reflexivity.
- rewrite BG,FLOOKUP_UPDATE;reflexivity.
- exact(eq_trans D2 D1).
- exact(eq_trans B2 B1).
- intros a Fit;rewrite(Kept a)by(left;exact Fit);exact(f_equal(fun m=>m a)Mem).
Qed.
End QacB.
Module QlZ.
Import Base Classical.
Import words alignment.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import Parameters.
Import QT QN QJ Qof QUp QZ QaP Qhi Qeg.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import finite_map.
Import panLang.
Import Qhl Qj0 Qaa Qae.
Import SourceSemantics.
Import QBb QaI Qab Qao Qfp.
Local Opaque guestAst.
Import FrameIterationWork Qfx Qab.
Import QaT Qae Qaa.
Import alignment.
Import QTO Qf1.
Import lemmas.
Import asm.
Import panLang.
Import QbJ.
Local Opaque guestAst Yi evaluate.
Import QaN Qab Qae QqB Qbb.
Import QaT QiN.
Definition warm_mark_args:list(exp 64):=[YgT 168;Var Local(strlit "addr");Const(n2w 1)].
Definition warm_mark:=Call(Some(None,None))(strlit "htab_set")warm_mark_args.
Import Qdi Qha Qa7 Q5V Qao QacB.
Definition Ydq {F}(s:state 64 F)child msg:=exists tab,FLOOKUP(globals s)(strlit "ev")=Some(ValWord child) /\ Yj s child 168=Word tab/\Yj s msg 152=Word tab.
Lemma YMg {F}(s t:state 64 F)child bs tx msg fence first owns hp stop:YH child ->YaV s bs tx msg fence first owns ->Ydq s child msg ->Yd6Z s t hp stop ->Ydq t child msg.
Proof.
intros Fr(h&old&fresh&warm&H&_&Hi&_&_&_&MsgLo&Top&_) (tab&Ev&Slot&Field) (Ptr&Gl&Copy).
unfold Yn in H;rewrite Ptr in H;injection H as<-.
exists tab;split;[rewrite Gl,FLOOKUP_UPDATE;exact Ev|split];unfold Yj;rewrite Copy;try assumption.
- right;rewrite Yo by(pose proof(proj1(proj2 Fr))as Cap;change(w2n child+280<=2965299200)in Cap;change(dimword 64)with 18446744073709551616;lia);pose proof(proj1 Fr);change(w2n hp<=scratchStart)in Hi;lia.
- left;rewrite Yo by(pose proof(w2n_lt hp);lia);lia.
Qed.
End QlZ.
Module QacC.
Import QDf QaC Qbs Qbc QaI QcW Qay Qai.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ QaN Qc4 QfF QbT Qbt QU ProtectedGlobal.
Open Scope N_scope.
Import Parameters.
Import QQ QY Qgj QaX QG.
Import SourceSemantics.
Import Qac Qah QaT QG.
Local Opaque guestAst Yi.
Import lemmas.
Import Qaw QU Qac QgU Qan QaJ QaD QbX Qab Qay Qau Qfq Qa7.
Import alignment.
Import QbC Qck QhD QbJ Qr3 QdR QmW QKi Qabz Q8c QAf QbT Qqk Qbt QfF Qa9 Qbs.
Theorem Yd6b input ctxt s0 k sys fin lower bs pl rows n bo arr ret:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in reached QG.entry_call start(Yh guestFn_process_unchecked_system_transaction)sys ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->lower<=clock fin ->evaluate(Yh guestFn_process_unchecked_system_transaction,sys)=(Some(panSem.Return ret),fin) ->sourceBase<=w2n bs ->FLOOKUP(globals sys)(strlit "bs")=Some(ValWord bs) ->YGD sys bs pl rows n bo arr ->w2n YG<=w2n bs ->w2n bs+80<=w2n(YD bs) ->exists en mid frame msg te before returned out tx log builder,reached(Yh guestFn_process_unchecked_system_transaction)sys Ycl en/\ evaluate(Ycl,en)=(Some(panSem.Return(ValWord frame)),mid) /\Ya en(strlit "msg")msg/\Yht en msg te/\ (Yal bs tx/\w2n YG<=w2n bs) /\Ya2 en bs pl rows n bo arr tx log builder/\(exists fence first,Yc7 en bs pl rows n bo arr tx log builder msg fence first) /\Ygk en msg bs/\ reached(Yh guestFn_process_unchecked_system_transaction)sys YeH before/\ Ya before(strlit "out")out/\Yl before=Yl returned/\ exists wrapper entry hp stop,reached(Yh guestFn_process_unchecked_system_transaction)sys YhN wrapper/\ Yl entry=Yl wrapper/\reached(Yh guestFn_process_unchecked_system_transaction)sys Ybe entry/\ reached Ybe entry Ycl en/\evaluate(Ybe,entry)=(Some(panSem.Return(ValWord out)),returned) /\ Ya2 entry bs pl rows n bo arr tx log builder/\table_heap_frame entry en hp stop.
Proof.
intros D start At U P Cut Run Base Bs Init Floor Lo.
destruct(Yd60 input ctxt s0 k sys fin lower bs pl rows n bo arr ret D At U P Cut Run Base Bs Init Floor Lo)as(wrapper&last&msg&tx&log&builder&Site&Wrap&Exit&Time&Msg&Order&G&fence&first&Warm).
pose proof(Yay _ _ _ _ Site)as Upper;pose proof(evaluate_clock _ _ _ _ Wrap)as End.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YQ guestAst _ s0 D)]).
pose proof(reached_trans _ _ _ _ _ _ At Site)as Root;pose proof(path_mapped _ _ _ _ M Root)as Mw.
destruct(YJs start wrapper msg lower M(Yab _ _ _ D)Root U P ltac:(lia)Msg)as(ptr&Low&Region&Cell).
destruct(Yd1g input ctxt s0 k wrapper msg lower D Root U P ltac:(lia)Msg)as(te&_&Gap&Sized&Link&Zero).
assert(Empty:Yht wrapper msg te)by(exact(conj Sized(conj Gap(conj Link Zero)))).
pose proof G as(h0&o0&f0&_&_&_&_&_&B0&_).
pose proof(Yd65 input ctxt s0 k wrapper msg lower bs D Root U P ltac:(lia)Msg B0)as Inputs.
pose proof Site as WrapperSite.
rewrite<-(proj1 actual_system_out_bind),(proj2 actual_system_out_bind)in Site,Wrap.
destruct(YLm _ _ _ _ _ _ _ _ _ _ Site Wrap)as(vs&pc&ls&rt&val&returned&post&Args&Look&In&R&Post&Tail&EqF).
cbn[extra.OPT_MMAP eval]in Args;rewrite Msg in Args;injection Args as<-.
pose proof Look as L;unfold lookup_code in Look;rewrite(proj1 Mw),output_wrapper_decl in Look;destruct(_&&_)%bool in Look;[injection Look as<- <- <-|discriminate Look].
destruct(YfC val(Ypw _ _ _ _ _ _ _ _ _ _ _ _ _ Wrap ltac:(cbn[extra.OPT_MMAP eval];rewrite Msg;reflexivity)L R))as(out& ->).
lazymatch type of R with evaluate(_,?e)=_=>set(entry:=e)in*end.
assert(G0:Ya2 entry bs pl rows n bo arr tx log builder)by exact G.
destruct(Yd63 entry returned msg ptr te bs pl rows n bo arr tx log builder out Mw eq_refl Region Cell Low Empty G0 R)as(en&mid&frame&E&Body&Name&InitMsg&Good&h&stop&Prefix).
assert(WarmE:Yc7 en bs pl rows n bo arr tx log builder msg fence first)by(exact(YDl entry en bs pl rows n bo arr tx log builder msg fence first h stop Warm Prefix)).
assert(ArgsEn:Ygk en msg bs)by(exact(Y2B entry en msg bs h stop Inputs Prefix(YQs entry en bs pl rows n bo arr tx log builder msg fence first h stop Warm Prefix))).
rewrite system_tail_shape in Post,Tail.
destruct(YaE panLang.Skip _ _ _ _ eq_refl Tail)as(before&Skip&Rest).
pose proof(reached_child _ _ _ _ _ _ Post(seq_right_run _ _ _ _ Skip))as I.
rewrite evaluate_eqn in Skip;injection Skip as<-.
exists en,mid,frame,msg,te,(set_var(strlit "out")(ValWord out)(set_locals(locals wrapper)returned)),returned,out,tx,log,builder.
split;[exact(reached_trans _ _ _ _ _ _ In E)|split;[exact Body|split;[exact Name|split;[exact InitMsg|split;[exact Order|]]]]].
split;[exact Good|split;[exists fence,first;exact WarmE|split;[exact ArgsEn|split;[exact I|split;[apply YaT|split;[reflexivity|]]]]]].
exists wrapper,entry,h,stop;split;[exact WrapperSite|split;[reflexivity|]].
exact(conj In(conj E(conj R(conj G0 Prefix)))).
Qed.
End QacC.
Module QacD.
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
Import QG QT QN QJ Qaf Qac QQ Qah Qaw QbK QfQ Qai QBb Qfp Qjm QZ QCX QU Qaa QaI QbJ.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import Qao Qfx Qbv QlZ Qaaw Qjq Qcq.
Theorem Yd6c input ctxt s0 k x ls rt t child lower:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in YC QG.entry_call start(lower+1) ->YB QG.entry_call start(lower+1) ->reached QG.entry_call start root_open x ->QJ.entry_call x(strlit "frame_open")[Var Local(strlit "msg");Const(n2w 0)]YfJ ls rt ->evaluate(YfJ,set_locals ls(dec_clock x))=(Some(panSem.Return(ValWord child)),t) ->lower<=clock t ->forall msg tab,w2n msg+176<=scratchStart ->Ya x(strlit "msg")msg ->Yj x msg 152=Word tab -> (forall i,i=152 \/i=160 ->w2n(Y8(memory x)msg i)+32<=scratchStart) ->Ydq t child msg.
Proof.
intros D start U P Site Enter Run Time msg tab Sized Mx Slot Tabs.
assert(C:code start=Yi)by exact(evaluate_decls_functions _ guestAst s0 D).
assert(M:mapped start)by(split;[exact C|exact(YQ guestAst _ s0 D)]).
assert(B:base_addr start=n2w sourceBase)by exact(Yab _ _ _ D).
set(en:=set_locals ls(dec_clock x))in*.
assert(Visit:reached QG.entry_call start YfJ en).
{ eapply reached_child;[exact Site|unfold root_open;apply bound_run with(rt:=rt);exact Enter]. }
assert(Me:=path_mapped _ _ _ _ M Visit).
pose proof(YWU en t _ Run)as Strict.
pose proof(Y5L start en(lower+1)M B U P Visit ltac:(lia))as Arena.
assert(Binds:Ya en(strlit "kind")(n2w 0) /\exists msg,Ya x(strlit "msg")msg/\Ya en(strlit "msg")msg).
{ destruct Enter as(vs&Args&Lookup&Tick).
cbn[extra.OPT_MMAP eval]in Args;destruct(FLOOKUP(locals x)(strlit "msg"))as[v|]eqn:V in Args;[injection Args as<-|discriminate Args].
unfold lookup_code in Lookup;rewrite(YJ _ _ C _ _ Site),Ybpx in Lookup.
destruct(_&&_)%bool eqn:Sh in Lookup;[injection Lookup as L _|discriminate Lookup].
apply andb_true_iff in Sh as(_&S);apply bool_decide_spec in S;inversion S as[|a a' b b' Shape Rest];subst.
destruct(YfC v(eq_sym Shape))as[other ->].
unfold en,Ya;cbn[set_locals locals];split;[vm_compute;reflexivity|exists other;split;[exact V|vm_compute;reflexivity]]. }
destruct Binds as(Kind&m&Arg&Msg);unfold Ya in Arg,Mx;rewrite Mx in Arg;injection Arg as<-.
destruct(Arena)as(hp&fp&sp& (Hp&Fp&Sp) &Lo&Hi&Floor&Order&Top&Ah&Af&As_).
pose proof(YeQ input ctxt s0 k QG.entry_call YfJ en(strlit "evm_empty")D Visit ltac:(cbn;auto))as Empty.
pose proof(YeQ input ctxt s0 k QG.entry_call YfJ en(strlit "cur_cont")D Visit ltac:(cbn;auto))as Cur.
destruct(YeQ input ctxt s0 k QG.entry_call YfJ en(strlit "ev")D Visit ltac:(cbn;auto))as(parent&Ev).
assert(Gap:w2n msg+176<=w2n fp)by lia.
assert(Room:w2n msg+176<=dimword 64)by(pose proof(w2n_lt fp);lia).
set(len:=Y8(memory en)msg 120);pose proof(Ybs en msg 120)as L.
pose proof(YHr en t parent msg fp sp len _ Me Ev Msg Fp Sp Order(or_introl Gap)Room L Run)as Fit.
destruct(Yd3L input ctxt s0 k en t msg(n2w 0) (ValWord child)hp fp sp D Visit Kind Msg(conj Hp(conj Fp Sp)) (conj Lo(conj Hi(conj Floor(conj Order(conj Top(conj Ah(conj Af As_)))))))Sized Room Fit Tabs Run)as(ch& [= <-] &Global& (Addr&_) &_).
destruct(YWT en t parent(n2w 0)msg hp fp sp _ Me Empty(conj Hp(conj Fp Sp)) (conj Lo(conj Hi(conj Floor(conj Order(conj Top(conj Ah(conj Af As_))))))) (or_introl Gap)Room Fit Ev Cur Kind Msg Run)as(_&Keep&_).
exists tab;split;[exact Global|split].
- pose proof(Ybs t child 168)as Word;rewrite Addr in Word;unfold Y8 in Word;change(Yj en msg 152=panSem.Word tab)in Slot;unfold Yj in Slot;rewrite Slot in Word;exact Word.
- unfold Yj;rewrite Keep;[exact Slot|rewrite Yo by lia;lia].
Qed.
End QacD.
Module QacE.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ QaN Qc4 ProtectedGlobal.
Open Scope N_scope.
Import Parameters.
Import QaX.
Import SourceSemantics.
Import QaT.
Local Opaque guestAst Yi.
Import lemmas.
Import QZ QgU QbX Qab Qau Qfq QbM Qa7.
Import alignment.
Import QbA Qau Qa7 Qdi Qha QaC.
Lemma Yd6d {F}(s:state 64 F)bs tx msg fence first owns:YaV s bs tx msg fence first owns ->forall i,i=152 \/i=160 ->exists tab,Yj s msg i=Word tab/\w2n tab+88<=scratchStart.
Proof.
intros(hp&old&fresh&warm&H&Al&Hi&_&_&_&_&_&_&_&_&_&Warm&Group&_)i I.
assert(Row:exists row,List.In row message_access_rows/\record_offset row=i)by(destruct I as[->| ->];[exists(Build_record_table 152 20 24 4);split;[now left|reflexivity]|exists(Build_record_table 160 52 56 4);split;[right;now left|reflexivity]]).
destruct Row as(row&R& <-);destruct(Ybo _ _ _ _ _ Warm R)as(pre&item&post&Eq& ((Dom&Field) &_)).
assert(Member:List.In item((old++fresh)++warm))by(apply in_or_app;right;rewrite Eq;apply in_elt).
pose proof(Ydn s hp item(Yq item)88(proj1(proj1 Group item Member))ltac:(left;auto))as(_&Fit).
exists(Yq item);split;[exact Field|change(w2n hp<=scratchStart)in Hi;lia].
Qed.
End QacE.
Module Q7k.
Import Qbs Qae QPo.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import asm.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QU QfC Qgv Qa6 QZ.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QnG Qak Qbt Qfv QY QaN QQ QaI QJ Qf1.
Local Opaque Ybe YdO YkY evaluate Yi guestAst.
Import QbJ Qao QcW QCX QdF QjJ Qaf Qfx Qek QY Qah Qai QaI QfQ Qfp Qab.
Import Parameters SourceSemantics.
Local Opaque Yi guestAst evaluate.
Import QmW Qxh QaX QZ Qck QLC Qa2 Qac.
Definition opening_group_key(k:mlstring):=tail_key_check k 4[seq_second;seq_second;declaration_tail;declaration_tail]Ycl&&call_global_check k(preserves_key k 10)YfJ.
Example opening_group_keys:forallb opening_group_key(map strlit["bs";"ts";"heap_ptr"])=true.
Proof. vm_compute;reflexivity. Qed.
Import Qbv QacD QlZ QacE QaC.
Lemma Yd6e input ctxt s0 k lower s t frame msg te bs pl rows n bo arr tx log builder:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in YC QG.entry_call start(lower+1) ->YB QG.entry_call start(lower+1) ->reached QG.entry_call start Ycl s ->Ya s(strlit "msg")msg ->Yht s msg te ->Ya2 s bs pl rows n bo arr tx log builder ->evaluate(Ycl,s)=(Some(panSem.Return(ValWord frame)),t) ->lower<=clock t ->exists after last,reached Ycl s YaA after/\evaluate(YaA,after)=(Some(panSem.Return(ValWord frame)),last) /\ (Ya after(strlit "child")frame/\Ya after(strlit "msg")msg) /\opened_child_layout after frame/\YmR after frame/\ Yj after frame 112=panSem.Word msg/\Yht after msg te/\Ya2 after bs pl rows n bo arr tx log builder/\exists hp,table_heap_frame s after hp hp/\forall fence first,Yc7 s bs pl rows n bo arr tx log builder msg fence first ->Ydq after frame msg.
Proof.
intros D start Prior Saved Site Msg Fields G Run Time;rename frame into child.
assert(C:code start=Yi)by exact(evaluate_decls_functions _ guestAst s0 D).
destruct(Yg9 _ _ _ _ process_open_site _ _ _ _ _(reached_root Ycl s)Run)as(b&z&Path&At&_&E).
destruct(Ysm _ _ _ _ _ Path _ _ E)as(post&Same&Data);rewrite Run in Same;injection Same as<-.
destruct(Yzo _ _ _ _ _ _ _ _ _ _ At E)as(vs&pc&ls&sh&v&mid&last&A&L&Reach&Body&TailSite&Exec).
pose proof(reached_trans _ _ _ _ _ _ Site At)as Root;pose proof(YJ _ _ C _ _ Root)as Cb;pose proof(Yak _ _ _ _ _ _ _ _ _ Cb Ybpx L)as ->.
destruct(YfC v(Ypw _ _ _ _ _ _ _ _ _ _ _ _ _ E A L Body))as(rv& ->).
lazymatch type of Exec with evaluate(_,?st)=_=>set(after:=st)in*end.
assert(Ptr:Ya after(strlit "child")rv)by(unfold after,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity).
pose proof(YbQH 12(strlit "child")_(proj2 child_return_checks)after last _ rv Ptr Exec)as Value;injection Value as<-.
assert(Tick:clock b<>0)by(pose proof(Y0d _ _ _ _ _ _ _ _ E);lia).
assert(Enter:QJ.entry_call b(strlit "frame_open")[Var Local(strlit "msg");Const(n2w 0)]YfJ ls sh)by(exists vs;auto).
pose proof(f_equal fst Data:memory t=memory z)as Exit;rewrite(YbRl _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ E A L Body Exec)in Exit.
pose proof(evaluate_clock _ _ _ _ Exec)as Tm.
pose proof(YCk _ _ _ _ TailSite)as Clock;rewrite Run,Exec in Clock;cbn[snd]in Clock;assert(Tl:lower<=clock last)by lia.
destruct(Y1K input ctxt s0 k b ls sh mid child lower D Prior Saved Root Enter Body ltac:(unfold after in Tm;exact(N.le_trans _ _ _ Tl Tm)))as(Packet&Layout).
destruct(Yd1f s b msg Path Msg)as(Bm&Mem).
assert(Fb:Yht b msg te)by(unfold Yht,Yj in*;now rewrite Mem).
destruct(Yd1d input ctxt s0 k b ls sh mid child lower D Prior Saved Root Enter Body ltac:(unfold after in Tm;exact(N.le_trans _ _ _ Tl Tm))msg te Bm Fb)as(Link&Env&Heap).
assert(M:mapped start)by(split;[exact C|exact(YQ guestAst _ s0 D)]).
pose proof(Y60 _ _ _ _ _ Path)as Steps;change(follows_route[seq_second;seq_second;declaration_tail;declaration_tail]Ycl s root_open b)in Steps.
assert(Keys:forall key,List.In key(map strlit["bs";"ts";"heap_ptr"]) ->FLOOKUP(globals after)key=FLOOKUP(globals s)key).
{ intros key I;pose proof opening_group_keys as Checks;rewrite forallb_forall in Checks;specialize(Checks key I);unfold opening_group_key in Checks;apply Bool.andb_true_iff in Checks as[Prefix Open].
change(FLOOKUP(globals mid)key=FLOOKUP(globals s)key);rewrite(YbP key _(YbL key 10)YfJ Open(set_locals ls(dec_clock b))mid _ Cb Body).
exact(YIJ _ _ _ _ _ _ _(YJ _ _ C _ _ Site)Prefix Steps). }
assert(Name:Ya after(strlit "msg")msg)by(unfold after,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact Bm).
exists after,last;split;[exact TailSite|split;[exact Exec|split;[exact(conj Ptr Name)|split;[exact Layout|split;[exact Packet|split;[exact Link|split;[exact Env|]]]]]]].
pose proof G as(hp&old&fresh&H&Al&Hi&_).
pose proof(path_mapped _ _ _ _ M Site)as Ms;pose proof(path_mapped _ _ _ _ Ms TailSite)as Ma.
assert(Fr:table_heap_frame s after hp hp).
{ constructor;try assumption;try lia.
- unfold Yn;rewrite Keys;[exact H|cbn;tauto].
- apply Keys;cbn;tauto.
- apply Keys;cbn;tauto.
- now rewrite(proj2 Ma),(proj2 Ms).
- clear -TailSite;induction TailSite;[reflexivity|];rewrite<-IHTailSite;destruct H;try reflexivity;try match goal with E:evaluate(_,_) = (_,_) |- _=>exact(proj1(proj2(proj2(evaluate_invariants _ _ _ _ E))))end.
- intros a Roof;change(memory mid a=memory s a);rewrite Heap;[apply(f_equal(fun mem=>mem a)Mem)|change(w2n hp<=scratchStart)in Hi;lia]. }
split;[exact(Y7u s after bs pl rows n bo arr tx log builder hp hp G Fr)|exists hp;split;[exact Fr|]].
intros fence first Warm;set(owns:=YS bs pl rows n bo arr tx log builder fence first).
pose proof(Yd6d s bs tx msg fence first owns Warm)as Handles.
destruct(Handles 152(or_introl eq_refl))as(tab&Addr&FitTab).
assert(Tabs:forall i,i=152 \/i=160 ->w2n(Y8(memory b)msg i)+32<=scratchStart).
{ intros i I;destruct(Handles i I)as(q&Slot&Fit);unfold Y8;rewrite Mem;unfold Yj in Slot;rewrite Slot;change(w2n q+32<=scratchStart);lia. }
assert(Slot:Yj b msg 152=Word tab)by(unfold Yj;rewrite Mem;exact Addr).
exact(Yd6c input ctxt s0 k b ls sh mid child lower D Prior Saved Root Enter Body ltac:(unfold after in Tm;exact(N.le_trans _ _ _ Tl Tm))msg tab(proj1 Fb)Bm Slot Tabs).
Qed.
End Q7k.
Module QxD.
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
Import QyQ.
Open Scope N_scope.
Import QZ QN QT QU.
Import FrameIterationWork Qer.
Import Qvv Qc2 Qa6 Qa3 Qa5 QJ.
Import ProtectedGlobal.
Import Qab.
Local Opaque evaluate.
Import QaI.
Import SourceSemantics.
Import QhK Qdu Qao Qdj.
Import asm.
Import panLang.
Import Qhk.
Import Parameters.
Import QY.
Import SourceSemantics Parameters.
Import QOl QUo.
Import QBT QaEk Qac4 QkV.
Lemma YRl {F} raised(en t:state 64 F)ev msg te rv:code en=Yi ->FLOOKUP(globals en)(strlit "ev")=Some(ValWord ev) ->memaddrs en(ev+n2w 112)%w ->Yj en ev 112=panSem.Word msg ->Yj en msg 8=panSem.Word te ->Yj en te 152=panSem.Word(n2w 0) ->evaluate(Ya0,en)=(YdK raised rv,t) ->exists st fin v,reached Ya0 en YaL st/\Yl st=Yl en/\ evaluate(YaL,st)=(YdK raised v,fin) /\Yl t=Yl fin.
Proof.
intros C Ev Dom Msg Env Zero Run;rewrite depth_message_origin,Y4r in Run.
assert(Site:reached Ya0 en YboX en).
{ rewrite depth_message_origin;eapply reached_child;[apply reached_root|apply seq_right_run;rewrite evaluate_eqn;reflexivity]. }
unfold YboX in Run.
destruct(Yd69 _ _ _ _ _ _ _ _ Run)as(v&u&Read&Tail& ->).
rewrite(Ye1 en ev 112 msg Ev Dom Msg)in Read;injection Read as<-.
set(ms:=set_var(strlit "msg")(ValWord msg)en)in*.
assert(M:Ya ms(strlit "msg")msg)by(unfold ms;apply YaT).
assert(Here:reached Ya0 en YboW ms).
{ eapply reached_child;[exact Site|unfold YboX;apply dec_run;[apply(Ye1 en ev 112 msg Ev Dom Msg)|reflexivity]]. }
rewrite depth_environment_shape in Tail,Here.
destruct(Yd69 _ _ _ _ _ _ _ _ Tail)as(v&z&Rd&R& ->).
pose proof Rd as Raw;unfold Ykf in Rd;cbn[eval]in Rd;rewrite(Ybh ms _ _(n2w 8)M)in Rd;cbn[ValWord mem_load mem_load_f is_wf_shape]in Rd;destruct(classical_dec _)in Rd;[|discriminate Rd].
change(memory ms(msg+n2w 8)%w)with(Yj en msg 8)in Rd;rewrite Env in Rd;injection Rd as<-.
set(ts:=set_var(strlit "te")(ValWord te)ms)in*.
assert(A:reached Ya0 en(Seq depth_authorizations Yd1m)ts).
{ eapply reached_child;[exact Here|apply dec_run;[exact Raw|reflexivity]]. }
rewrite authorization_shape in A,R.
assert(Z:forall w,eval ts Yd1i=Some(ValWord w) ->w=n2w 0)by(intros w Test;apply(Yd1k ts te w);[unfold ts;apply YaT|exact Zero|exact Test]).
pose proof(Yd6B raised _ _ _ _ _ _ _ _ A Z R)as S.
pose proof(Yd6A raised _ _ _ _ _ _ Z R)as Y.
change(evaluate(Seq Skip(Seq Yd6C Yd6D),ts)=(YdK raised rv,z))in Y;rewrite Y4r in Y.
assert(B:reached Ya0 en(Seq Yd6C Yd6D)ts).
{ eapply reached_child;[exact S|apply seq_right_run;rewrite evaluate_eqn;reflexivity]. }
destruct(Yd6F raised ts z rv C Y)as(entry&fin&val&Visit&Frame&Exec&Exit).
exists entry,fin,val;split;[exact(reached_trans _ _ _ _ _ _ B Visit)|exact(conj Frame(conj Exec Exit))].
Qed.
End QxD.
Module Q7l.
Import Base Classical.
Import words alignment.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import Parameters.
Import QT QN QJ Qbt QU Qof QUp QZ QaP Qhi Qeg.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import finite_map.
Import panLang.
Import Qhl Qj0.
Import SourceSemantics.
Import QBb QaI Qab Qao Qfp.
Local Opaque guestAst.
Import FrameIterationWork Qfx Qab Qhk.
Import QaT QaK.
Import alignment.
Import QTO QTT Qhk Qf1.
Import lemmas.
Import asm.
Import panLang.
Import Qaam QbJ Qak Qc2 QNP.
Local Opaque guestAst Yi evaluate.
Import Qoo QkV QzU.
Lemma YFJ {F} raised root(start s t:state 64 F)bind sh fn key tail callee psh val ret:code s=Yi ->@YbNh F fn ->reached root start(DecCall bind sh fn[Var Local key]tail)s ->FLOOKUP(code s)fn=Some([(strlit "addr",One)],(callee,psh)) ->Ya s key val ->evaluate(DecCall bind sh fn[Var Local key]tail,s)=(YdK raised ret,t) ->exists en fin v post last,reached root start callee en/\Ya en(strlit "addr")val/\Yl en=Yl s/\evaluate(callee,en)=(Some(panSem.Return v),fin) /\reached root start tail post/\evaluate(tail,post)=(YdK raised ret,last) /\Yl post=Yl fin/\Yl t=Yl last/\FLOOKUP(locals post)bind=Some v/\forall other,other<>bind ->FLOOKUP(locals post)other=FLOOKUP(locals s)other.
Proof.
intros Cs Safe At Decl K Run;destruct(Yd68 raised _ _ _ _ _ _ _ _ _ _ Cs Safe At Run)as(vs&p&ls&rt&v&z&u&Args&Lookup&Enter&Body&Post&Tail&Final).
cbn[extra.OPT_MMAP eval]in Args;unfold Ya in K;rewrite K in Args;injection Args as<-.
unfold lookup_code in Lookup;rewrite Decl in Lookup;destruct(_&&_)%bool in Lookup;[injection Lookup as<- <- <-|discriminate Lookup].
lazymatch type of Body with evaluate(_,?st)=_=>lazymatch type of Tail with evaluate(_,?post)=_=>exists st,z,v,post,u end end;split;[exact Enter|split;[reflexivity|split;[reflexivity|split;[exact Body|split;[exact Post|split;[exact Tail|split;[reflexivity|split;[exact Final|split;[cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide _);congruence|intros other Diff;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide _);congruence]]]]]]]]].
Qed.
Theorem YFg {F} raised root(start en t:state 64 F)child msg ret:reached root start YaL en ->code en=Yi ->FLOOKUP(globals en)(strlit "ev")=Some(ValWord child) ->Yao en child 112 msg ->Yd1y en msg ->evaluate(YaL,en)=(YdK raised ret,t) ->exists st last recipient,reached root start YHn st/\Yl st=Yl en/\Ya st(strlit "recipient")recipient/\ Yj en msg 24=panSem.Word recipient/\Ya st(strlit "msg")msg/\Yl t=Yl last/\evaluate(YHn,st)=(YdK raised ret,last).
Proof.
intros At C Ev(D&Cell)Inputs Run.
rewrite dispatch_reads_message in Run,At;destruct(Yd69 raised _ _ _ _ _ _ _ Run)as(val&last&Read&Tail&Exit1).
pose proof Read as Rmsg.
rewrite(Ye1 en child 112 msg Ev D Cell)in Read;injection Read as<-.
set(s:=set_var(strlit "msg")(ValWord msg)en)in*.
assert(M:Ya s(strlit "msg")msg)by(unfold s,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity).
assert(Hit:reached root start YbR9 s)by(eapply reached_child;[exact At|apply dec_run;[exact Rmsg|reflexivity]]).
rewrite recipient_prefix in Tail,Hit.
pose proof(Yd6B raised root start s last _ _ _ ret Hit(fun w=>Yd29 s msg w M Inputs)Tail)as Decl.
pose proof(Yd6A raised s last YMO create_arm _ ret(fun w=>Yd29 s msg w M Inputs)Tail)as Past.
destruct(Yd69 raised _ _ _ _ _ _ _ Past)as(v&last2&Read2&Next&Exit2).
destruct(proj1 Inputs)as(ptr&_&Target&Rec).
assert(Value:v=ValWord ptr).
{ unfold Yd2C in Read2;cbn[eval]in Read2;rewrite(Ybh s _ _ _ M)in Read2.
cbn[ValWord mem_load mem_load_f is_wf_shape]in Read2;lazymatch type of Read2 with context[classical_dec ?X]=>destruct(classical_dec X)in Read2 end;[|discriminate Read2].
change(memory s(msg+n2w 32)%w=panSem.Word ptr)in Rec;rewrite Rec in Read2;now injection Read2. }
subst v.
set(u:=set_var(strlit "recipient")(ValWord ptr)s)in*.
assert(Mu:Ya u(strlit "msg")msg)by(unfold u,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact M).
assert(Bind:reached root start(DecCall(strlit "vz")One(strlit "u256_is_zero")[Yd28](Seq(If Yd2E Yd2D Skip)YHn))u)by(eapply reached_child;[exact Decl|apply dec_run;[exact Read2|reflexivity]]).
destruct(Yd68 raised _ _ _ _ _ _ _ _ _ _(C:code u=Yi) (Yin(strlit "u256_is_zero")eq_refl)Bind Next)as(vs&pc&ls&rt&vz&z&last3&Args&Look&_&Call&Post&End&Exit3).
assert(Cu:code u=Yi)by exact C.
pose proof(Yd2B u z msg pc ls rt vs vz Cu Mu Inputs Args ltac:(rewrite<-Cu;exact Look)Call)as ->.
pose proof(Yak _ _ _ _ _ _ _ _ _ Cu YaJc Look)as ->.
pose proof(YDy(fun x:state 64 F=>x)(fun _=>false)ltac:(intros f H;discriminate H) (Yh guestFn_u256_is_zero)eq_refl(set_locals ls(dec_clock u))z _ Cu Call)as Fr.
lazymatch type of End with evaluate(_,?post)=_=>exists post,last3,ptr end.
split;[eapply Yd6B;[exact Post| |exact End];intros w V;unfold Yd2E in V;cbn[eval set_var set_locals locals]in V;rewrite FLOOKUP_UPDATE in V;now injection V|].
split;[exact Fr|split;[unfold u,Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;reflexivity|split;[exact Target|]]].
split;[unfold Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact Mu|split;[rewrite Exit1;change(Yl last=Yl last3);rewrite Exit2;exact Exit3|]].
eapply Yd6A;[|exact End];intros w V;unfold Yd2E in V;cbn[eval set_var set_locals locals]in V;rewrite FLOOKUP_UPDATE in V;now injection V.
Qed.
End Q7l.
Module QVV.
Import Qat QbC Qaay QaC Qai.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ Qaf QaN Qag Qc4 ProtectedGlobal.
Open Scope N_scope.
Import Parameters.
Import QQ QY Qgj QaX QG Qae Qaq.
Import SourceSemantics.
Import Qah QaT QG.
Local Opaque guestAst Yi.
Import lemmas.
Import Qaw QgU Qan Qcr Qag QbX Qab Qau Qfq Qa7.
Import alignment.
Import QbC Qho QlI QgF Qaq Qci Qd6 Qcr Qg5 Qhu QcQ QlB.
Import alignment.
Import Qdi.
Theorem Yd6f input ctxt s0 k sys en last lower bs pl rows n bo arr tx log builder msg fence first(owns:word 64->N->Prop)(Cover:forall b l,YS bs pl rows n bo arr tx log builder fence first b l ->owns b l)rv:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in reached QG.entry_call start(Yh guestFn_process_unchecked_system_transaction)sys ->reached(Yh guestFn_process_unchecked_system_transaction)sys after_block_read en ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->YaV en bs tx msg fence first owns ->w2n YG<=w2n bs ->evaluate(after_block_read,en)=(Some(panSem.Return rv),last) ->lower<=clock last ->YaV last bs tx msg fence first owns.
Proof.
intros D start Sys Site U P G Floor Run Time;pose proof(reached_trans _ _ _ _ _ _ Sys Site)as At.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YQ guestAst _ s0 D)]).
pose proof(Yab _ _ _ D)as Base;pose proof(YJ _ _(proj1 M)_ _ At)as C.
pose proof G as(hp&old&fresh&warm&Hp&Al&Hi&BsFit&TxFit&F0&F1&F2&Bs&Ts&Block&Tx&Warm&Gr&Unique&Bounds).
destruct(Ycv6 input ctxt s0 k sys after_block_read en D Sys Site)as(owner&nib&B&Nib&Nlo);rewrite Bs in B;injection B as<-.
assert(Old:forall x,w2n bs<=w2n x ->w2n x+8<=w2n hp ->memory last x=memory en x).
{ intros x L H;apply(YkD en last x rv C);[|exact Run].
apply(initialized_witness_word input ctxt s0 k en last hp nib x lower rv D At Hp Hi H Nib);try assumption;lia. }
destruct(YhV after_block_read en last(w2n hp)rv C eq_refl eq_refl eq_refl(ex_intro _ hp(conj Hp(conj(N.le_refl _)Hi)))Run)as(next&H&Span).
assert(Range:YgD en).
{ exists hp;split;[exact Hp|unfold Yuj;change(w2n hp<=scratchStart)in Hi;assert(sourceBase<=w2n YG)by(vm_compute;discriminate);split;[lia|exact(conj Hi Al)]]. }
destruct(YwY QG.entry_call start 0(proj1 M)Base(Ywd start M Base)(after_block_read,en)At eq_refl _ _ Run Logic.I(N.le_0_l _)Range)as(other&Ptr&_&_&Align).
unfold Yn in H;rewrite H in Ptr;injection Ptr as<-.
destruct(evaluate_invariants _ _ _ _ Run)as(Dom&_&Byte&_).
assert(Gl:Y4E en last).
{ intros g In;pose proof witness_withdrawal_globals as All;rewrite forallb_forall in All;specialize(All g In);apply andb_true_iff in All as(OK&Check);exact(Yap _ _ OK(_,en)C Check _ _ Run). }
assert(BaseBs:88<=w2n bs)by(exact(proj1(Bounds bs 80(Cover _ _(or_introl(or_introl(or_introl(conj eq_refl eq_refl)))))))).
apply(Yd3U en last bs pl rows n bo arr tx log builder msg fence first owns Cover hp next(n2w 88) (w2n bs-88) (n2w 88) (w2n bs+80-88)G Hp H Align Span);try assumption.
- apply Gl;unfold Yxu;cbn[List.map List.In];tauto.
- apply Gl;unfold Yxu;cbn[List.map List.In];tauto.
- apply Cover;left;left;unfold Ybz;right;right;right;right;right;auto.
- apply N.le_refl.
- change(w2n(n2w 88:word 64))with 88;lia.
- left;change(w2n(n2w 88:word 64))with 88;lia.
- left;change(w2n(n2w 88:word 64))with 88;lia.
- left;change(w2n(n2w 88:word 64))with 88;lia.
- intros a Low End Away;change(w2n(n2w 88:word 64))with 88 in Away;apply Old;lia.
Qed.
End QVV.
Module Q5z.
Import QP2 QVV QaC QaW Qai.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ QaN Qc4 QU ProtectedGlobal.
Open Scope N_scope.
Import Parameters.
Import QQ QY Qgj QgK QaX QG.
Import SourceSemantics.
Import Qac Qah QaT QG.
Local Opaque guestAst Yi.
Import lemmas.
Import QU Qac QgU Qan QbX Qab Qau Qfq Qa7 Qct Qar.
Import alignment.
Import QcQ.
Import alignment.
Import QjH Qdi.
Theorem Yd6g input ctxt s0 k sys st last lower bs pl rows n bo arr tx log builder msg fence first(owns:word 64->N->Prop)(Cover:forall b l,YS bs pl rows n bo arr tx log builder fence first b l ->owns b l)target rv:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in reached QG.entry_call start(Yh guestFn_process_unchecked_system_transaction)sys ->reached(Yh guestFn_process_unchecked_system_transaction)sys block_lookup_tail st ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->YaV st bs tx msg fence first owns ->w2n YG<=w2n bs ->Ya st(strlit "addr")target ->w2n target+20<=dimword 64 -> (forall a,YcJ target 20 a ->exists b len,owns b len/\YA b len a) ->evaluate(block_lookup_tail,st)=(Some(panSem.Return rv),last) ->lower<=clock(snd(evaluate(Yh guestFn_process_unchecked_system_transaction,sys))) ->YaV last bs tx msg fence first owns.
Proof.
intros D start Sys Site U P G Floor Addr Fit Query Run Time.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YQ guestAst _ s0 D)]).
pose proof(path_mapped _ _ _ _ M(reached_trans _ _ _ _ _ _ Sys Site))as Ms.
destruct(Yqj _ _ st last target rv Site(proj1 Ms)Addr Run)as[Eq|(en&fin&before&done_&v&AtMark&Entry&Key&Mark&Next&_&AtW&Read&Exit)].
- change(YaV(Yl last)bs tx msg fence first owns);rewrite Eq;exact G.
- assert(MarkG:YaV en bs tx msg fence first owns)by(change(YaV(Yl en)bs tx msg fence first owns);rewrite Entry;exact G).
assert(Me:mapped en)by(change(mapped(Yl en));rewrite Entry;exact Ms).
destruct(Yd3T en fin bs pl rows n bo arr tx log builder msg fence first owns Cover target v Me MarkG Fit Query Key Mark)as(Fin&Kept).
assert(Gw:YaV before bs tx msg fence first owns)by(change(YaV(Yl before)bs tx msg fence first owns);rewrite Next;exact Fin).
pose proof(YaP _ _ _ _ AtW)as End;rewrite Read in End;cbn[snd]in End.
pose proof(Yd6f input ctxt s0 k sys before done_ lower bs pl rows n bo arr tx log builder msg fence first owns Cover rv D Sys AtW U P Gw Floor Read ltac:(lia))as Gt.
change(YaV(Yl last)bs tx msg fence first owns);rewrite Exit;exact Gt.
Qed.
End Q5z.
Module QUq.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import QN QT QJ QQ Qez QaT Qad Qab QU Qar.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import Qh8 Qhl.
Import lemmas.
Import QaD Qax.
Import panLang.
Import Parameters.
Import alignment.
Import QaX.
Local Abbreviation code_row:=(Build_record_table 40 52 56 8).
Import Qfl Qar Qbc Qak Q6h QPP Qbf Qaj Qac Qd8 QcW QbJ.
Local Abbreviation getcode:=(Yh guestFn_get_code).
Import QQv Qmc Qbb QaYY QTy Q9J Qay QaC Qa9 Qdi QP2 Qar.
Definition message_external_word(msg a:word 64):=YA msg 176 a \/w2n Yy<=w2n a.
Lemma message_external_region {F}(s:state 64 F)bs tx msg fence first owns a:YaV s bs tx msg fence first owns ->owns fence(w2n first-w2n fence) ->message_external_word msg a ->YIp owns a/\w2n tx<=w2n a.
Proof.
intros(hp&old&fresh&warm&H&Al&Hi&Bf&Tf&Mf&Top&First&_)Reg[Cell|High].
- destruct Cell as(L&E);split;[left;exists fence,(w2n first-w2n fence);split;[exact Reg|split;lia]|lia].
- split;[now right|lia].
Qed.
Theorem Yd6h {F}(s t:state 64 F)bs pl rows n bo arr tx log builder msg fence first(owns:word 64->N->Prop)(Cover:forall b l,YS bs pl rows n bo arr tx log builder fence first b l ->owns b l)ret:let buf:=YD bs in mapped s ->YaV s bs tx msg fence first owns ->FLOOKUP(globals s)(strlit "sk_buf")=Some(ValWord buf) ->w2n bs+80<=w2n buf ->w2n buf+64<=w2n tx ->evaluate(getcode,s)=(Some(panSem.Return ret),t) ->YaV t bs tx msg fence first owns/\forall a,message_external_word msg a ->memory t a=memory s a.
Proof.
intros buf M G Buf Lo Floor Run.
pose proof(proj1(evaluate_invariants _ _ _ _ Run))as Dom.
pose proof(proj1(proj2(proj2(evaluate_invariants _ _ _ _ Run))))as Byte.
destruct(YPE _(Yb2 8)_ _ _(proj1 get_code_read_prefix)s t ret(proj1 M)Run)as[Data|(en&last&At&Body&Before&Final)].
- split;[|intros;now rewrite(f_equal fst Data:memory t=memory s)].
exact(Yd3W s t bs pl rows n bo arr tx log builder msg fence first owns Cover G Data Dom Byte).
- pose proof(path_mapped _ _ _ _ M At)as Me.
assert(De:memaddrs en=memaddrs s)by(rewrite(proj2 Me);exact(eq_sym(proj2 M))).
assert(Be:be en=be s).
{ clear -At;induction At;[reflexivity|];rewrite<-IHAt;destruct H;try reflexivity;try match goal with E:evaluate(_,_) = (_,_) |- _=>exact(proj1(proj2(proj2(evaluate_invariants _ _ _ _ E))))end. }
pose proof(Yd3W s en bs pl rows n bo arr tx log builder msg fence first owns Cover G Before De Be)as Ge0.
rewrite(proj1 code_insert_suffix)in Body.
destruct(Ybd _ _ _ _ _ _ _ _ Body)as(vs&b&ls&rt&val&z&last' &A&L&Make&Tail&Close).
destruct(YfC val(Ypw _ _ _ _ _ _ _ _ _ _ _ _ _ Body A L Make))as[key ->].
assert(Fn:FLOOKUP Yi(strlit "sk_make")=Some([(strlit "addr",One);(strlit "key",One)],(Yh guestFn_sk_make,One)))by(vm_compute;reflexivity).
pose proof(Yak _ _ _ _ _ _ _ _ _(proj1 Me)Fn L)as ->.
pose proof(f_equal snd Before:globals en=globals s)as Ge.
lazymatch type of Make with evaluate(_,?entry)=_=>assert(Sk:FLOOKUP(globals entry)(strlit "sk_buf")=Some(ValWord buf))by(change(FLOOKUP(globals en)(strlit "sk_buf")=Some(ValWord buf));rewrite Ge;exact Buf);pose proof(YQV entry z buf(ValWord key)(proj1 Me)Sk ltac:(pose proof(w2n_lt tx);lia)Make)as Id;assert(EqualKey:key=buf)by(now injection Id);destruct(YjL entry z buf(ValWord key)(proj1 Me)Sk ltac:(pose proof(w2n_lt tx);lia)Make)as(Gz&Around);pose proof(Yd3V entry z bs pl rows n bo arr tx log builder msg fence first owns Cover Ge0(conj Lo Floor)Gz(proj1(evaluate_invariants _ _ _ _ Make)) (proj1(proj2(proj2(evaluate_invariants _ _ _ _ Make))))Around)as Gz0 end.
lazymatch type of Tail with evaluate(_,?bound)=_=>set(u:=bound)in*end.
destruct(YaE(Yd5 40 "k")_ _ _ _ eq_refl Tail)as(mid&Write&Last).
assert(Mu:mapped u)by exact(YI _ _ _ _ Make Me).
assert(Key:Ya u(strlit "k")buf)by(rewrite<-EqualKey;unfold u;apply YaT).
destruct(Yd3X u mid bs pl rows n bo arr tx log builder msg fence first owns Cover Mu Gz0 ltac:(change(w2n buf+64<=dimword 64);pose proof(w2n_lt tx);lia)Key Write)as(Gm&Wm).
pose proof(YI _ _ _ _ Write Mu)as Mm;pose proof(YI _ _ _ _ Run M)as Mt.
pose proof(YdA _(Yb2 8)YIR(proj2 code_insert_suffix)_ _ _(proj1 Mm)Last)as LastData.
assert(All:Yx t=Yx mid)by(rewrite Final,Close;exact LastData).
pose proof(f_equal fst All:memory t=memory mid)as Mem;pose proof(f_equal snd All:globals t=globals mid)as Gl.
split.
2:{ intros a Cell;destruct(message_external_region s bs tx msg fence first owns a G(Cover _ _(or_intror(conj eq_refl eq_refl)))Cell)as(Obs&Bound).
rewrite Mem,(Wm a Obs);change(memory z a=memory s a);rewrite(Around a)by(right;lia);exact(f_equal(fun p=>fst p a)Before). }
apply(Yd3W mid t bs pl rows n bo arr tx log builder msg fence first owns Cover Gm All);[now rewrite(proj2 Mt),(proj2 Mm)|].
pose proof(proj1(proj2(proj2(evaluate_invariants _ _ _ _ Write))))as Bm;pose proof(proj1(proj2(proj2(evaluate_invariants _ _ _ _ Make))))as Bz.
rewrite Byte,Bm;change(be s=be z);rewrite Bz;exact(eq_sym Be).
Qed.
Theorem Yd6i {F}(s t:state 64 F)bs pl rows n bo arr tx log builder msg fence first(owns:word 64->N->Prop)(Cover:forall b l,YS bs pl rows n bo arr tx log builder fence first b l ->owns b l)ret:let buf:=YD bs in mapped s ->YaV s bs tx msg fence first owns ->FLOOKUP(globals s)(strlit "sk_buf")=Some(ValWord buf) ->w2n bs+80<=w2n buf ->w2n buf+64<=w2n tx ->evaluate(getcode,s)=(Some(panSem.Return ret),t) ->YaV t bs tx msg fence first owns.
Proof. intros buf M G K L H R;exact(proj1(Yd6h s t bs pl rows n bo arr tx log builder msg fence first owns Cover ret M G K L H R)). Qed.
End QUq.
Module QQb.
Import Qak.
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
Import QN QT QU QaP QhS Qeg.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QhD QJ QaN QwM Qez QaD Qab.
Local Abbreviation optional_tail:=(YnA(Yh guestFn_get_account_optional)).
Local Abbreviation pre:=(Yh guestFn_get_pre_state_account_optional).
Lemma YyX {F} root(start s t:state 64 F)target ret:reached root start optional_tail s ->code s=Yi ->Ya s(strlit "addr")target ->evaluate(optional_tail,s)=(Some(panSem.Return ret),t) ->Yl t=Yl s \/exists m z f v,Ya m(strlit "addr")target/\Yl m=Yl s/\evaluate(Yd5 8 "addr",m)=(None,z) /\reached root start(YnA pre)z/\evaluate(YnA pre,z)=(Some(panSem.Return v),f) /\Yl t=Yl f.
Proof.
intros At C K Run.
destruct(YLm _ _ _ _ _ _ _ _ _ _ At Run)as(vs&p&ls&rt&val&mid&last&A&L&_&Get&Post&Tail&Final).
assert(D:FLOOKUP Yi(strlit "htab_get")=Some([(strlit "t",One);(strlit "key",One)],(Yh guestFn_htab_get,Comb[One;One])))by(vm_compute;reflexivity).
pose proof(Yak _ _ _ _ _ _ _ _ _ C D L)as ->.
lazymatch type of Get with evaluate(_,?st)=_=>pose proof(YwX st mid val C Get)as Frame end.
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
destruct(YcUe root start after last _ _ _ _ _ target _ ret Cont ltac:(rewrite Ca;exact Db)Addr Tail)as(m&f&v&Pre&Key&E&Body&Forward).
rewrite(proj2 installed_account_marks)in Body,Pre.
destruct(YaE(Yd5 8 "addr")_ _ _ _ eq_refl Body)as(z&Mark&Rest).
exists m,z,f,v;split;[exact Key|split;[rewrite E;exact Frame|split;[exact Mark|split;[eapply reached_child;[exact Pre|apply seq_right_run;exact Mark]|split;[exact Rest|now rewrite Final,Forward]]]]].
Qed.
End QQb.
Module QacF.
Import QP2 QaC Qai.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ QaN Qag Qc4 QU ProtectedGlobal.
Open Scope N_scope.
Import Parameters.
Import QQ QY Qgj QgK QaX QG.
Import SourceSemantics.
Import Qac Qah QaT QG.
Local Opaque guestAst Yi.
Import lemmas.
Import Qaw QU Qdh Qac QgU Qan Qgb Qag QbX Qab Qau Qce Qfq Qa7 Qct Qar.
Import alignment.
Import alignment.
Import Q5z QUq QC7 Qa9 QQb QD5 Qce QA5 Qbl Qdi.
Theorem Yd6j input ctxt s0 k sys ex ef target value lower bs pl rows n bo arr tx log builder msg fence first(owns:word 64->N->Prop)(Cover:forall b l,YS bs pl rows n bo arr tx log builder fence first b l ->owns b l):evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in reached QG.entry_call start(Yh guestFn_process_unchecked_system_transaction)sys ->reached(Yh guestFn_process_unchecked_system_transaction)sys(Yh guestFn_ext_code_of)ex ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->lower<=clock(snd(evaluate(Yh guestFn_process_unchecked_system_transaction,sys))) ->YaV ex bs tx msg fence first owns ->Yal bs tx ->w2n YG<=w2n bs ->Ya ex(strlit "addr")target ->w2n target+20<=dimword 64 -> (forall a,YcJ target 20 a ->exists b len,owns b len/\YA b len a) ->evaluate(Yh guestFn_ext_code_of,ex)=(Some(panSem.Return value),ef) ->YaV ef bs tx msg fence first owns.
Proof.
intros D start Sys Site U P Time G Order Floor Key Fit Query Run.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YQ guestAst _ s0 D)]).
pose proof(path_mapped _ _ _ _ M(reached_trans _ _ _ _ _ _ Sys Site))as Me.
destruct(YctP _ _ ex ef target value(reached_root _ _) (proj1 Me)Key Run)as(mark&after&result&rv&lookup&codefin&cv&Addr&Entry&Mark&After&Tail&Visit&Code&CodeAddr&Exit&_&_&Memory&_).
assert(Gm:YaV mark bs tx msg fence first owns)by(change(YaV(Yl mark)bs tx msg fence first owns);rewrite Entry;exact G).
assert(Mm:mapped mark)by(change(mapped(Yl mark));rewrite Entry;exact Me).
set(row:=Build_record_table 8 20 24 32).
destruct(Yd3R mark after bs pl rows n bo arr tx log builder msg fence first owns Cover row target "addr" Mm Gm(or_introl eq_refl)Addr Fit Query Mark)as(Ga&_).
assert(Ka:Ya after(strlit "addr")target)by(destruct(Ydi mark after None _ _ Mark)as(pc&l&sh&v&fin&En&Ev&Eq&Names);unfold Ya;rewrite Names;exact Addr).
pose proof(path_mapped _ _ _ _ Me After)as Ma.
assert(Gr:YaV result bs tx msg fence first owns).
{ destruct(YyX _ _ after result target rv After(proj1 Ma)Ka Tail)as[Hit|(m&z&last&v&A&Fm&W&Where&Read&Final)].
- change(YaV(Yl result)bs tx msg fence first owns);rewrite Hit;exact Ga.
- assert(G2:YaV m bs tx msg fence first owns)by(change(YaV(Yl m)bs tx msg fence first owns);rewrite Fm;exact Ga).
assert(M2:mapped m)by(change(mapped(Yl m));rewrite Fm;exact Ma).
destruct(Yd3R m z bs pl rows n bo arr tx log builder msg fence first owns Cover row target "addr" M2 G2(or_introl eq_refl)A Fit Query W)as(G3&_).
assert(K3:Ya z(strlit "addr")target)by(destruct(Ydi m z None _ _ W)as(pc&l&sh&w&fin&En&Ev&Eq&Names);unfold Ya;rewrite Names;exact A).
pose proof(Yd6g input ctxt s0 k sys z last lower bs pl rows n bo arr tx log builder msg fence first owns Cover target v D Sys(reached_trans _ _ _ _ _ _ Site Where)U P G3 Floor K3 Fit Query Read Time)as End.
change(YaV(Yl result)bs tx msg fence first owns);rewrite Final;exact End. }
pose proof Gr as(hp&old&fresh&warm&H&Al&Hi&_&_&_&_&_&BG&_).
destruct(Memory hp Me H Hi)as(next&Hn&Span&Ts&Dom&Byte&Old).
pose proof(reached_trans _ _ _ _ _ _ Site Visit)as Lookup;pose proof(reached_trans _ _ _ _ _ _ Sys Lookup)as Root.
pose proof(YZX start lookup next M(Yab _ _ _ D)Root Hn)as An.
destruct(YmX input ctxt s0 k sys _ lookup D Sys Lookup)as(owner&BsL&Buf).
pose proof G as(h&o&f&warm0&_&_&_&_&_&_&_&_&B0&_).
assert(B:FLOOKUP(globals lookup)(strlit "bs")=FLOOKUP(globals ex)(strlit "bs"))by(exact(proj2(Yaj _ _(proj1 Qdh.block_pointer_after_init) (Yh guestFn_ext_code_of)ex _ lookup(proj1 Me)eq_refl Visit))).
rewrite B,B0 in BsL;injection BsL as<-.
assert(Gl:YaV lookup bs tx msg fence first owns).
{ apply(YIw result lookup bs tx msg fence first owns hp next);try assumption;now rewrite B,B0,BG. }
pose proof(Yd6i lookup codefin bs pl rows n bo arr tx log builder msg fence first owns Cover cv(path_mapped _ _ _ _ M Root)Gl Buf(proj1 Order)(proj2 Order)Code)as End.
change(YaV(Yl ef)bs tx msg fence first owns);rewrite Exit;exact End.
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
Import QyQ.
Open Scope N_scope.
Import QT.
Import FrameIterationWork Qer.
Import Qvv Qa6 Qa3 Qa5 QJ.
Import ProtectedGlobal.
Import Qab.
Local Opaque evaluate.
Import QaI.
Import SourceSemantics.
Import QhK Qdu Qao.
Import asm.
Import panLang.
Import Parameters.
Import SourceSemantics Parameters.
Import QFK Qxe QWs QaP QaMx.
Import asm.
Import panLang.
Import QY5 Q12 QjD.
Definition Yo6:=local_tail YjM.
Example delegated_result_site:YjM=DecCall(strlit "dcode")(Comb[One;One])(strlit "ext_code_of")[Var Local(strlit "daddr")]Yo6.
Proof. reflexivity. Qed.
Example delegated_stores_checked:Ye9 Y25(fun _=>false)Yo6=true.
Proof. vm_compute;reflexivity. Qed.
End QacG.
Module QacH.
Import Base Classical.
Import words alignment.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import Parameters.
Import QT QN QJ QQ Qof QUp QZ QaP Qhi Qeg.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import finite_map.
Import panLang.
Import Qhl Qj0 Qaa Qae.
Import SourceSemantics.
Import QBb QaI Qab Qao Qfp.
Local Opaque guestAst.
Import FrameIterationWork Qfx Qab.
Import QaT QaK Qae Qaa.
Import alignment.
Import QTO Qf1.
Import lemmas.
Import asm.
Import panLang.
Import QbJ.
Local Opaque guestAst Yi evaluate.
Import QaN Qab Qbl Qae QqB Qbb QaK Qjo.
Import QY5 QaT QiN.
Definition warm_mark_args:list(exp 64):=[YgT 168;Var Local(strlit "addr");Const(n2w 1)].
Definition warm_mark:=Call(Some(None,None))(strlit "htab_set")warm_mark_args.
Import Qdi Qha Qa7 QC7 Q5V Qao.
Lemma returning_delegation_fee {F}(s t:state 64 F)child fee:mapped s ->FLOOKUP(globals s)(strlit "ev")=Some(ValWord child) ->evaluate(Yd6R fee,s)=(None,t) ->locals t=locals s/\globals t=globals s/\forall a,a<>(child+n2w 64)%w ->a<>(child+n2w 184)%w ->memory t a=memory s a.
Proof.
intros M Ev Charge;destruct(Ydi s t None _ _ Charge)as(pc&l&sh&rv&done_& (vals&_&L&_) &Call&Fr&Names).
assert(Fee:FLOOKUP Yi(strlit "charge_gas")=Some([(strlit "amount",One)],(Yh guestFn_charge_gas,One)))by(vm_compute;reflexivity).
unfold lookup_code in L;rewrite(proj1 M),Fee in L;destruct(_&&_)%bool in L;[injection L as<- _<-|discriminate L].
destruct(YIX(set_locals l(dec_clock s))done_ child rv Ev Call)as(G&Word).
split;[exact Names|split;[change(globals(Yl t)=globals s);now rewrite Fr|intros a A B;change(memory(Yl t)a=memory s a);rewrite Fr;exact(Word a A B)]].
Qed.
Lemma Yd6k {F}(s t:state 64 F)child fee bs tx msg fence first owns tab:mapped s ->YH child ->FLOOKUP(globals s)(strlit "ev")=Some(ValWord child) ->Yao s child 168 tab ->Yj s msg 152=Word tab ->YaV s bs tx msg fence first owns ->evaluate(Yd6R fee,s)=(None,t) ->YaV t bs tx msg fence first owns/\locals t=locals s/\globals t=globals s/\Yao t child 168 tab/\Yj t msg 152=Word tab.
Proof.
intros M Fr Ev(D&Cell)Slot G E;destruct(returning_delegation_fee s t child fee M Ev E)as(Names&Gl&W).
pose proof G as(hp&old&fresh&warm&H&Al&Hi&L1&L2&L3&L4&L5&_).
pose proof(evaluate_invariants _ _ _ _ E)as(Dom&_&Byte&_).
assert(Off:forall i,i<=200 ->w2n(child+n2w i)%w=w2n child+i)by(intros i I;rewrite Yo by(pose proof(proj1(proj2 Fr))as Cap;change(w2n child+280<=2965299200)in Cap;change(dimword 64)with 18446744073709551616;lia);reflexivity).
pose proof(proj1 Fr)as Floor;change(w2n hp<=scratchStart)in Hi.
assert(Prefix:forall a,w2n a+8<=w2n hp ->memory t a=memory s a)by(intros a Bound;apply W;intro Eq;apply(f_equal w2n)in Eq;rewrite Off in Eq by lia;lia).
split.
- refine(YIw s t bs tx msg fence first owns hp hp G H _ Al(conj(N.le_refl _)Hi) (f_equal(fun g=>FLOOKUP g(strlit "bs"))Gl) (f_equal(fun g=>FLOOKUP g(strlit "ts"))Gl)Dom Byte Prefix).
unfold Yn;rewrite Gl;exact H.
- split;[exact Names|split;[exact Gl|split]].
+split;[now rewrite Dom|unfold Yj;rewrite W;[exact Cell| |];intro Eq;apply(f_equal w2n)in Eq;rewrite !Off in Eq by lia;lia].
+unfold Yj;rewrite Prefix;[exact Slot|rewrite Yo by(pose proof(w2n_lt hp);lia);lia].
Qed.
End QacH.
Module QacI.
Import Base Classical.
Import words.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import Ast.
Import Qau Qa7 QU Qae Qad Qjj Qar QQ QN QT QJ.
Open Scope N_scope.
Local Opaque evaluate Yi.
Lemma Yd6l {F}(s t:state 64 F)hp item key value ret base len:YaC s hp item ->mapped s ->Yn s hp ->w2n hp<=w2n Yy ->Ya s(strlit "t")(Yq item) ->Ya s(strlit "key")key ->Ya s(strlit "value")value ->88<=w2n base ->24<=len ->w2n base+len<=w2n hp -> (forall b bytes,YV item b bytes ->YU base len b bytes) ->evaluate(Yh guestFn_htab_set,s)=(Some(panSem.Return ret),t) ->forall a,YA base len a ->memory t a=memory s a.
Proof.
intros(Floor&Width&Stride&Content)M H Limit T K V Lo Size Hi Apart Run.
pose proof(YhH _ _ _ _ _ _ Content Floor Stride(Yq item)88(or_introl(conj eq_refl eq_refl)))as(_&_&Table).
destruct Content as(Min&_&_&_&_&Shape).
assert(Cap:2<=Yc9(table_arrays_at item))by(unfold Yc9;nia).
assert(Outside:YoF base len(Yq item)(array_keys(table_arrays_at item)) (array_nodes(table_arrays_at item))(array_order(table_arrays_at item)) (Yc9(table_arrays_at item))(table_stride item)).
{ unfold YoF;repeat split;apply Apart;unfold YV,YIS,Yth;auto 8. }
destruct Shape as[(Layout&Header&Empty)|(pos&next&Route&Range&Twice)].
- refine(Yblh s t(Yq item)_ _ _(n2w 0) (Yav item)(table_stride item)_(n2w 1)hp key value ret base len M H Table Limit Cap T K V _ Lo Size Hi Outside Run).
left;split;[exact Empty|split;[exact Header|split;[|split;[|exact Layout]]]];change(w2n(n2w 0:word 64))with 0||change(w2n(n2w 1:word 64))with 1;lia.
- refine(Yblh s t(Yq item)_ _ _ pos(Yav item)(table_stride item)_ next hp key value ret base len M H Table Limit Cap T K V _ Lo Size Hi Outside Run).
right;split;[exact Width|split;[exact Route|lia]].
Qed.
End QacI.
Module QacJ.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem.
Import QacI Q5V Qdi Qau Qa0 QbA Qa7 Qjj QdG Qar Qae QaK QY5 Qab QU QZ QJ QQ.
Open Scope N_scope.
Local Opaque evaluate.
Theorem Yd6m {F}(s t:state 64 F)child tab key bs tx msg fence first owns hp base len:mapped s ->Ya s(strlit "daddr")key ->FLOOKUP(globals s)(strlit "ev")=Some(ValWord child) ->Yao s child 168 tab ->Yj s msg 152=Word tab ->YaV s bs tx msg fence first owns ->Yn s hp ->88<=w2n base ->24<=len ->w2n base+len<=w2n tab ->evaluate(delegated_warm,s)=(None,t) ->forall a,YA base len a ->memory t a=memory s a.
Proof.
intros M K Ev Frame Slot G H Low Length Below Run.
destruct(Yd6S s t child tab key M K Ev Frame Run)as(setter&last&rv&Input&Output&_&T&Key&V&SetRun).
destruct G as(h&old&fresh&warm&Ptr&A&Limit&Bs&Tx&Msg&Top&End&Bg&Tg&Block&Tr&Warm&Group&Unique&Bounds).
unfold Yn in Ptr,H;rewrite H in Ptr;injection Ptr as<-.
destruct(Ybo _ _ _ _ _ Warm(or_introl eq_refl))as(pre&item&post&Found&Row).
pose proof Row as((_&Field) &Width&Stride).
change(Yj s msg 152=Word(Yq item))in Field;rewrite Slot in Field;injection Field as Addr.
assert(InItem:List.In item((old++fresh)++warm)).
{ apply in_or_app;right;rewrite Found;apply in_or_app;right;left;reflexivity. }
pose proof(proj1(proj1 Group item InItem))as Ready.
assert(R:YaC setter hp item).
{ change(YaC(Yl setter)hp item);rewrite Input;exact Ready. }
assert(Ms:mapped setter).
{ change(mapped(Yl setter));rewrite Input;exact M. }
assert(P:Yn setter hp).
{ change(Yn(Yl setter)hp);rewrite Input;exact H. }
assert(LowTable:w2n tab+88<=w2n hp/\forall b len,YV item b len ->w2n tab<=w2n b).
{ pose proof Ready as(B&W&S&Content).
pose proof(YhH _ _ _ _ _ _ Content B S(Yq item)88(or_introl(conj eq_refl eq_refl)))as(_&_&EndTab).
rewrite Addr;split;[exact EndTab|].
destruct Content as(_&_&_&_&_&Shape).
assert(HasLayout:exists pos,YdT s(Yq item) (array_keys(table_arrays_at item))(array_nodes(table_arrays_at item))(array_order(table_arrays_at item))pos(Yav item)(table_stride item)(Yc9(table_arrays_at item))).
{ destruct Shape as[(Lay&_)|(pos&next& ((Lay&_) &_) &_)];eauto. }
destruct HasLayout as(pos& (B0&N0&O0) &K0&K1&_).
intros b width[(-> & ->)|[(-> & ->)|[(-> & ->)|(-> & ->)]]];lia. }
assert(Away:forall b bytes,YV item b bytes ->YU base len b bytes).
{ intros b bytes Seg;left;pose proof(proj2 LowTable b bytes Seg);lia. }
intros a Cell;change(memory(Yl t)a=memory(Yl s)a);rewrite Output,<-Input.
exact(Yd6l setter last hp item key(n2w 1)rv base len R Ms P Limit ltac:(now rewrite<-Addr)Key V Low Length ltac:(pose proof(proj1 LowTable);lia)Away SetRun a Cell).
Qed.
End QacJ.
Module QacK.
Import Base Classical.
Import words alignment.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import Parameters.
Import QT QN QJ QQ QU Qof QUp QZ QaP Qhi Qeg.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import finite_map.
Import panLang.
Import Qhl Qj0 Qaa Qae.
Import SourceSemantics.
Import QBb QaI Qab Qao Qfp.
Local Opaque guestAst.
Import Qac.
Import FrameIterationWork Qfx Qab.
Import QaT QaK Qae Qaa.
Import alignment.
Import QTO Qf1.
Import lemmas.
Import asm.
Import panLang.
Import QbJ.
Local Opaque guestAst Yi evaluate.
Import QaN Qab Qxi QEv Qbl QaZ Qae QqB Qbb Qac7 QaK.
Import QY5 QaT QiN.
Definition warm_mark_args:list(exp 64):=[YgT 168;Var Local(strlit "addr");Const(n2w 1)].
Definition warm_mark:=Call(Some(None,None))(strlit "htab_set")warm_mark_args.
Import Qdi Qha Qa7 Qct Qar QC7 Q5V Qao QacH Qac7 QY5 QacJ.
Theorem Yd6n {F}(copied last:state 64 F)child tab key bs tx msg fence first owns(before after:state 64 F->Prop):mapped copied ->YH child ->Ya copied(strlit "daddr")key ->FLOOKUP(globals copied)(strlit "ev")=Some(ValWord child) ->Yao copied child 168 tab ->Yj copied msg 152=Word tab ->YaV copied bs tx msg fence first owns ->owns bs 80 ->owns tx 72 ->owns fence(w2n first-w2n fence) ->w2n key+20<=dimword 64 -> (forall a,YcJ key 20 a ->exists b len,owns b len/\YA b len a) -> (forall s,memory s=memory copied ->globals s=globals copied ->memaddrs s=memaddrs copied ->be s=be copied ->before s) -> (forall s t fee,mapped s ->FLOOKUP(globals s)(strlit "ev")=Some(ValWord child) ->YaV s bs tx msg fence first owns ->evaluate(Yd6R fee,s)=(None,t) ->before s ->before t) -> (forall s t,mapped s ->Ya s(strlit "daddr")key ->FLOOKUP(globals s)(strlit "ev")=Some(ValWord child) ->Yao s child 168 tab ->Yj s msg 152=Word tab ->YaV s bs tx msg fence first owns ->evaluate(delegated_warm,s)=(None,t) ->before s ->after t) -> (forall s,before s ->after s) ->evaluate(Yla,copied)=(None,last) ->exists warmed fin,reached Yla copied YjM warmed/\evaluate(YjM,warmed)=(None,fin) /\Yl last=Yl fin/\ Ya warmed(strlit "daddr")key/\YaV warmed bs tx msg fence first owns/\ after warmed.
Proof.
intros M Fr K Ev Slot Msg G Bs Tx Reg Fit Query KeepRead KeepFee KeepWarm Done Run;pose proof(reached_root Yla copied)as At.
rewrite(proj1 cold_access_shape)in At,Run.
destruct(YBo _ _ _ _ _ _ _ _ _ At Run)as(vs&b&ls&rt&val&z&fin&Args&Look&_&Test&_&Site&Tail& ->).
cbn[extra.OPT_MMAP eval]in Args;rewrite K in Args;injection Args as<-.
assert(Fn:FLOOKUP Yi(strlit "is_warm_address")=Some([(strlit "addr",One)],(Yh guestFn_is_warm_address,One)))by(vm_compute;reflexivity).
unfold lookup_code in Look;rewrite(proj1 M),Fn in Look;destruct(_&&_)%bool in Look;[injection Look as<- <- <-|discriminate Look].
lazymatch type of Test with evaluate(_,?c)=_=>pose proof(Yd6P c z _(proj1 M)Test)as Data end.
lazymatch type of Tail with evaluate(_,?st)=_=>set(mid:=st)in*end.
pose proof(path_mapped _ _ _ _ M Site)as Mm.
pose proof(f_equal fst Data:memory mid=memory copied)as Mem;pose proof(f_equal snd Data:globals mid=globals copied)as Gl.
pose proof(evaluate_invariants _ _ _ _ Test)as(Dom&_&Byte&_).
assert(Km:Ya mid(strlit "daddr")key)by(unfold mid,YEY,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact K).
assert(Sm:Yao mid child 168 tab)by(split;[rewrite(Dom:memaddrs mid=memaddrs copied);exact(proj1 Slot)|unfold Yj;rewrite Mem;exact(proj2 Slot)]).
assert(Vm:Yj mid msg 152=Word tab)by(unfold Yj;rewrite Mem;exact Msg).
assert(Em:FLOOKUP(globals mid)(strlit "ev")=Some(ValWord child))by(now rewrite Gl).
pose proof G as(h&o&f&w&Ptr&Al&Hi&_).
assert(Gm:YaV mid bs tx msg fence first owns).
{ refine(YIw copied mid bs tx msg fence first owns h h G Ptr _ Al(conj(N.le_refl _)Hi) (f_equal(fun g=>FLOOKUP g(strlit "bs"))Gl) (f_equal(fun g=>FLOOKUP g(strlit "ts"))Gl)Dom Byte _).
- unfold Yn;now rewrite Gl.
- intros;now rewrite Mem. }
assert(Before:before mid)by(exact(KeepRead mid Mem Gl Dom Byte)).
rewrite(proj2 cold_access_shape)in Site,Tail;destruct(Ya1 _ _ _ _ Tail)as(warmed&Branch&End).
exists warmed,fin;split;[eapply reached_child;[exact Site|apply seq_right_run;exact Branch]|split;[exact End|split;[reflexivity|]]].
rewrite evaluate_eqn in Branch;cbn[evaluate_body]in Branch;destruct(eval mid warm_test)as[[[flag]| |]|]eqn:V;try discriminate Branch.
destruct(negb _)in Branch.
- destruct(Yd6k mid warmed child 100 bs tx msg fence first owns tab Mm Fr Em Sm Vm Gm Branch)as(Gw&Nm&_).
split;[unfold Ya;rewrite Nm;exact Km|split;[exact Gw|]].
exact(Done warmed(KeepFee mid warmed 100 Mm Em Gm Branch Before)).
- destruct(Ya1 _ _ _ _ Branch)as(paid&Fee&Warm).
destruct(Yd6k mid paid child 3000 bs tx msg fence first owns tab Mm Fr Em Sm Vm Gm Fee)as(Gp&Np&GpGl&Sp&Vp).
assert(Kp:Ya paid(strlit "daddr")key)by(unfold Ya;rewrite Np;exact Km).
destruct(Yd6T paid warmed child tab key bs tx msg fence first owns(YI _ _ _ _ Fee Mm)Kp ltac:(now rewrite GpGl)Sp Vp Gp Bs Tx Reg Fit Query Warm)as(Nw&Gw&_).
split;[unfold Ya;rewrite Nw;exact Kp|split;[exact Gw|]].
assert(Mp:mapped paid)by(exact(YI _ _ _ _ Fee Mm)).
assert(Ep:FLOOKUP(globals paid)(strlit "ev")=Some(ValWord child))by(now rewrite GpGl).
exact(KeepWarm paid warmed Mp Kp Ep Sp Vp Gp Warm(KeepFee mid paid 3000 Mm Em Gm Fee Before)).
Qed.
Theorem Yd6o {F}(copied last:state 64 F)child tab key bs tx msg fence first owns(observe:word 64->N->Prop):mapped copied ->YH child ->Ya copied(strlit "daddr")key ->FLOOKUP(globals copied)(strlit "ev")=Some(ValWord child) ->Yao copied child 168 tab ->Yj copied msg 152=Word tab ->YaV copied bs tx msg fence first owns ->owns bs 80 ->owns tx 72 ->owns fence(w2n first-w2n fence) ->w2n key+20<=dimword 64 -> (forall a,YcJ key 20 a ->exists b len,owns b len/\YA b len a) -> (forall b len,observe b len ->88<=w2n b/\24<=len/\w2n b+len<=w2n tab/\w2n b+len<=scratchStart) ->evaluate(Yla,copied)=(None,last) ->exists warmed fin,reached Yla copied YjM warmed/\evaluate(YjM,warmed)=(None,fin) /\Yl last=Yl fin/\ Ya warmed(strlit "daddr")key/\YaV warmed bs tx msg fence first owns/\ forall b len a,observe b len ->YA b len a ->memory warmed a=memory copied a.
Proof.
intros M Fr K Ev Slot Msg G Bs Tx Reg Fit Query Ranges Run.
set(P:=fun s:state 64 F=>forall b len a,observe b len ->YA b len a ->memory s a=memory copied a).
assert(FeeKeep:forall(u v:state 64 F)fee,mapped u ->FLOOKUP(globals u)(strlit "ev")=Some(ValWord child) ->evaluate(Yd6R fee,u)=(None,v) ->forall a,w2n a+8<=scratchStart ->memory v a=memory u a).
{ intros u v fee Mu Eu Fee a Low.
destruct(returning_delegation_fee u v child fee Mu Eu Fee)as(_&_&Keep).
pose proof(proj1 Fr)as Below.
pose proof(proj1(proj2 Fr))as Top;change scratchEnd with 2965299200 in Top.
apply Keep;intro Eq;apply(f_equal w2n)in Eq;rewrite Yo in Eq by(change(dimword 64)with 18446744073709551616;lia);lia. }
refine(Yd6n copied last child tab key bs tx msg fence first owns P P M Fr K Ev Slot Msg G Bs Tx Reg Fit Query _ _ _(fun _ H=>H)Run).
- intros s Mem _ _ _ b len a _ _;now rewrite Mem.
- intros u v n Mu Eu _ Charge Before b len a Seen Cell.
specialize(Ranges b len Seen)as(_&_&_&Limit).
rewrite(FeeKeep u v n Mu Eu Charge a ltac:(destruct Cell;lia));exact(Before b len a Seen Cell).
- intros u v Mu Ku Eu Su Vu Gu Heat Before b len a Seen Cell.
specialize(Ranges b len Seen)as(L&Size&Below&Limit).
pose proof Gu as(hp&os&fs&ws&Ptr&_).
rewrite(Yd6m u v child tab key bs tx msg fence first owns hp b len Mu Ku Eu Su Vu Gu Ptr L Size Below Heat a Cell);exact(Before b len a Seen Cell).
Qed.
Theorem Yd6p {F}(copied last:state 64 F)child tab key bs tx msg fence first owns:mapped copied ->YH child ->Ya copied(strlit "daddr")key ->FLOOKUP(globals copied)(strlit "ev")=Some(ValWord child) ->Yao copied child 168 tab ->Yj copied msg 152=Word tab ->YaV copied bs tx msg fence first owns ->owns bs 80 ->owns tx 72 ->owns fence(w2n first-w2n fence) ->w2n key+20<=dimword 64 -> (forall a,YcJ key 20 a ->exists b len,owns b len/\YA b len a) ->evaluate(Yla,copied)=(None,last) ->exists warmed fin,reached Yla copied YjM warmed/\evaluate(YjM,warmed)=(None,fin) /\Yl last=Yl fin/\ Ya warmed(strlit "daddr")key/\YaV warmed bs tx msg fence first owns.
Proof.
intros M Fr K Ev Slot Msg G Bs Tx Reg Fit Query Run.
destruct(Yd6o copied last child tab key bs tx msg fence first owns(fun _ _=>False)M Fr K Ev Slot Msg G Bs Tx Reg Fit Query ltac:(intros;contradiction)Run)as(warmed&fin&At&End&Frame&Name&Tables&_).
exists warmed,fin;exact(conj At(conj End(conj Frame(conj Name Tables)))).
Qed.
End QacK.
Module QacL.
Import Base Classical.
Import words alignment.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import Parameters.
Import QT QN QJ QQ QU Qof QUp QaP Qhi Qeg.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import finite_map.
Import panLang.
Import Qhl Qj0 QY.
Import SourceSemantics.
Import QBb QaI Qab Qao Qfp.
Local Opaque guestAst.
Import FrameIterationWork Qfx Qab.
Import QaT.
Import alignment.
Import QTO Qf1.
Import lemmas.
Import asm.
Import panLang.
Import QbJ.
Local Opaque guestAst Yi evaluate.
Import QaN Qab Q12 Qxi QqB Qbb QacA QbS Qdi QacB QkV QNC QaD QbB.
Definition Yd6q {F}(gate after end_arm:state 64 F)(raised:bool)(rv:v 64):Prop:=if raised then end_arm=after else reached YfI gate YfZ end_arm/\evaluate(YfZ,end_arm)=(Some(panSem.Return rv),after).
Lemma Yd6r {F}(gate after:state 64 F)raised rv:code gate=Yi ->evaluate(YfI,gate)=(YdK raised rv,after) -> (raised=false/\Yd6q gate after gate false rv) \/exists end_arm,reached YfI gate Yd6N gate/\evaluate(Yd6N,gate)=(delegation_outcome(if raised then Some rv else None),end_arm) /\Yd6q gate after end_arm raised rv.
Proof.
intros C Run;pose proof(reached_root YfI gate)as At.
destruct raised.
- destruct(Yd6Y _ _ _ _ rv At C Run)as(Site&E);right;exists after;exact(conj Site(conj E eq_refl)).
- rewrite delegation_tail_shape in Run,At.
destruct(YaE(If Yd6O Yd6N panLang.Skip)YfZ gate after rv eq_refl Run)as(u&Test&End).
assert(Next:reached YfI gate YfZ u)by(eapply reached_child;[exact At|apply seq_right_run;exact Test]).
destruct(Yq3 _ _ _ _ Test)as[(w&Val&Nz&Body)| ->];[right|left;exact(conj eq_refl(conj Next End))].
exists u;split;[|exact(conj Body(conj Next End))];eapply reached_child;[eapply reached_child;[exact At|apply seq_left_run]|].
pose proof(branch_run Yd6O Yd6N Skip gate w Val)as Edge;destruct(bool_decide(w=n2w 0))eqn:Z;[apply bool_decide_spec in Z;contradiction|exact Edge].
Qed.
Theorem YIm {F}(gate after:state 64 F)raised rv bs tx msg fence first owns:mapped gate ->YaV gate bs tx msg fence first owns ->evaluate(YfI,gate)=(YdK raised rv,after) -> (raised=false/\Yd6q gate after gate false rv) \/exists end_arm hp stop copied last,reached YfI gate Yla copied/\ evaluate(Yla,copied)=(delegation_outcome(if raised then Some rv else None),last) /\ Yl end_arm=Yl last/\Ya copied(strlit "daddr")hp/\(aligned 3 hp/\w2n hp+24<=w2n stop/\Yd6Z gate copied hp stop) /\ YaV copied bs tx msg fence first(Yai owns hp stop) /\Yd6q gate after end_arm raised rv.
Proof.
intros M G Run;destruct(Yd6r gate after raised rv(proj1 M)Run)as[Skip|(end_arm&At&Arm&Exit)];[now left|right].
destruct(Yd6a gate end_arm(if raised then Some rv else None)bs tx msg fence first owns M G Arm)as(hp&stop&copied&last&Site&Tail&Frames&Key&Fit&Group).
exists end_arm,hp,stop,copied,last;exact(conj(reached_trans _ _ _ _ _ _ At Site)(conj Tail(conj Frames(conj Key(conj Fit(conj Group Exit)))))).
Qed.
End QacL.
Module QacM.
Import Base Classical.
Import words alignment.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import Parameters.
Import QT QN QJ Qof QUp QaP Qhi Qeg.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import finite_map.
Import panLang.
Import Qhl Qj0.
Import SourceSemantics.
Import QBb QaI Qab Qao Qfp.
Local Opaque guestAst.
Import Qaj FrameIterationWork Qfx Qab.
Import QaT.
Import alignment.
Import QTO Qf1.
Import lemmas.
Import asm.
Import panLang.
Import QbJ Qak.
Local Opaque guestAst Yi evaluate.
Import QaN Qab Qxi QqB Qbb Qac7 Qaj.
Import QY5 Q1y Q9H QaMg Qoo Qac3 Qac9 QHU.
Lemma Yd6s {F}(s t:state 64 F)f name arg w body tag err:FLOOKUP(code s)f=Some([(name,One)],(body,One)) ->eval s arg=Some(ValWord w) ->evaluate(Y6B f arg,s)=(Some(Exception tag err),t) ->exists last,evaluate(body,unary_entry s name w)=(Some(Exception tag err),last) /\Yx t=Yx last.
Proof.
intros Fn A E;rewrite evaluate_eqn in E;cbn[Y6B evaluate_body extra.OPT_MMAP]in E;rewrite A in E;cbn[option.OPTION_BIND Basics.compose]in E.
unfold lookup_code in E;rewrite Fn in E;destruct(_&&_)%bool in E;[|discriminate].
destruct(clock s=?0)in E;[discriminate|];rewrite fix_clock_evaluate in E.
destruct(evaluate(body,_))as[[r|]last]eqn:B;[destruct r|];try discriminate E.
- destruct(negb _)in E;discriminate E.
- injection E as -> -> <-;exists last;split;reflexivity.
Qed.
Lemma Yd6t {F}(s t:state 64 F)n err:code s=Yi ->evaluate(Yd6R n,s)=(Some(Exception(strlit "EvmErr")err),t) ->Yx t=Yx s.
Proof.
intros C E;assert(Fn:FLOOKUP(code s)(strlit "charge_gas")=Some([(strlit "amount",One)],(Yh guestFn_charge_gas,One)))by(rewrite C;exact(gas_fee_lookup false)).
destruct(Yd6s s t(strlit "charge_gas")(strlit "amount")(Const(n2w n))(n2w n)(Yh guestFn_charge_gas)_ err Fn eq_refl E)as(z&Call& ->).
exact(YbND(unary_entry s(strlit "amount")(n2w n))z _ _ C Call).
Qed.
Lemma Yd6u {F}(copied last:state 64 F)err:code copied=Yi ->evaluate(Yla,copied)=(Some(Exception(strlit "EvmErr")err),last) ->Yx last=Yx copied.
Proof.
intros C Run;rewrite(proj1 cold_access_shape)in Run.
destruct(Yd67 _ _ _ _ _ _ _ _ _ _ C(Yin(strlit "is_warm_address")eq_refl) (reached_root _ copied)Run)as(vs&b&ls&rt&v&z&fin&Args&Look&_&Test&_&Tail&Exit).
assert(Fn:FLOOKUP Yi(strlit "is_warm_address")=Some([(strlit "addr",One)],(Yh guestFn_is_warm_address,One)))by(vm_compute;reflexivity).
pose proof(Yak _ _ _ _ _ _ _ _ _ C Fn Look)as ->.
lazymatch type of Test with evaluate(_,?c)=_=>pose proof(Yd6P c z _ C Test)as Data end.
lazymatch type of Tail with evaluate(_,?st)=_=>set(mid:=st)in*end.
assert(Cm:code mid=Yi)by(change(code z=Yi);rewrite(evaluate_code_invariant _ _ _ _ Test);exact C).
rewrite(proj2 cold_access_shape)in Tail.
pose proof(YcMx _ _ mid fin err Cm(Yd6V YjM eq_refl)Tail)as Branch.
rewrite evaluate_eqn in Branch;cbn[evaluate_body]in Branch;destruct(eval mid warm_test)as[[[w]| |]|]eqn:G;try discriminate Branch.
assert(Same:Yx fin=Yx mid).
{ destruct(negb _)in Branch;[apply(Yd6t mid fin 100 err Cm Branch)|].
apply(Yd6t mid fin 3000 err Cm);apply(YcMx _ _ mid fin err Cm(Yd6V delegated_warm eq_refl)Branch). }
change(Yx(Yl last)=Yx copied);rewrite Exit;change(Yx fin=Yx copied);rewrite Same;exact Data.
Qed.
End QacM.
Module Q67.
Import Base Classical.
Import words alignment.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import Parameters.
Import QT QN QJ QQ Qof QUp QaP Qhi Qeg.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import finite_map.
Import panLang.
Import Qhl Qj0 Qae.
Import SourceSemantics.
Import QBb QaI Qab Qao Qfp.
Local Opaque guestAst.
Import Qac.
Import FrameIterationWork Qfx Qab.
Import QaT Qae.
Import alignment.
Import QTO Qf1.
Import lemmas.
Import asm.
Import panLang.
Import QbJ.
Local Opaque guestAst Yi evaluate.
Import QaN Qab Qae QqB Qbb QbS Qdi QNC QacL QC7 QacM.
Lemma YBW {F}(s:state 64 F)bs tx msg fence first(big small:word 64->N->Prop): (forall b n,small b n ->big b n) ->YaV s bs tx msg fence first big ->YaV s bs tx msg fence first small.
Proof.
intros Sub(hp&old&fresh&warm&H&Al&Hi&L1&L2&L3&L4&L5&Bs&Ts&B&T&W& (G&Pair) &Unique&Bounds).
exists hp,old,fresh,warm;repeat first[split;[assumption|]|assumption].
split.
- split;[|exact Pair];intros r I;destruct(G r I)as(Ready&Apart);split;[exact Ready|intros b n c k Sg Seg;exact(Apart _ _ _ _(Sub _ _ Sg)Seg)].
- split;[exact Unique|intros b n O;exact(Bounds b n(Sub _ _ O))].
Qed.
Theorem Yd6v {F}(gate after:state 64 F)rv bs tx msg fence first owns:mapped gate ->YaV gate bs tx msg fence first owns ->evaluate(YfI,gate)=(Some(Exception(strlit "EvmErr")rv),after) ->YaV after bs tx msg fence first owns.
Proof.
intros M G Run.
destruct(YIm gate after true rv bs tx msg fence first owns M G Run)as[(Bad&_)|(end_arm&hp&stop&copied&last&Site&Tail&Exit&Key&Room&Group&Same)];[discriminate|].
change(end_arm=after)in Same;subst end_arm.
pose proof(Yd6u copied last rv(proj1(path_mapped _ _ _ _ M Site))Tail)as Data.
pose proof(f_equal snd Data:globals last=globals copied)as Gl.
pose proof(evaluate_invariants _ _ _ _ Tail)as(Dom&_&Byte&_).
pose proof Group as(h&old&fresh&warm&Ptr&Al&Hi&_).
assert(Fin:YaV last bs tx msg fence first(Yai owns hp stop)).
{ refine(YIw copied last bs tx msg fence first _ h h Group Ptr _ Al(conj(N.le_refl _)Hi) (f_equal(fun g=>FLOOKUP g(strlit "bs"))Gl) (f_equal(fun g=>FLOOKUP g(strlit "ts"))Gl)Dom Byte _).
- unfold Yn;rewrite Gl;exact Ptr.
- intros;now rewrite(f_equal fst Data:memory last=memory copied). }
change(YaV(Yl after)bs tx msg fence first owns);rewrite Exit.
exact(YBW last bs tx msg fence first _ owns(fun b n O=>or_introl O)Fin).
Qed.
End Q67.
Module QacN.
Import Qde Qbk.
Import alignment.
Import Qaa.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ QaN Qc4 ProtectedGlobal.
Open Scope N_scope.
Import Parameters.
Import QaX Qae Qad.
Import SourceSemantics.
Import Qbk QaT Qaa.
Local Opaque guestAst Yi.
Import lemmas.
Import QZ Qaa QgU QbX Qab Qbh Qau Qfq QbM Qa0 QdC Qd0 Qa7.
Lemma tx_row_compatible r:List.In r tx_rows ->YPK r.
Proof. cbn[tx_rows List.In];intros H;repeat destruct H as[<-|H];try contradiction;unfold YPK,Ylf;cbn[record_key_size record_stride];intuition(vm_compute;congruence). Qed.
Import QcJ QbA QbS Qbh QaC Qdi Qar.
Lemma Yd6w {F}(s t:state 64 F)bs tx msg fence first(owns:word 64->N->Prop)hp stop offsets: (forall i,List.In i offsets ->i<=168/\i<>152/\i<>160) ->owns fence(w2n first-w2n fence) ->YaV s bs tx msg fence first owns ->Yn s hp ->Yn t stop ->aligned 3 stop ->w2n hp<=w2n stop<=w2n Yy ->FLOOKUP(globals t)(strlit "bs")=FLOOKUP(globals s)(strlit "bs") ->FLOOKUP(globals t)(strlit "ts")=FLOOKUP(globals s)(strlit "ts") ->memaddrs t=memaddrs s ->be t=be s ->(forall a,w2n a+8<=w2n hp ->(forall off,List.In off offsets ->a<>(msg+n2w off)%w) ->memory t a=memory s a) ->YaV t bs tx msg fence first owns.
Proof.
intros Fields Region(h&old&fresh&warm&H&Ah&Hi&BsFit&TxFit&Floor&Top&First&Bs&Ts&Block&Tx&Warm&Gr&Unique&Bounds)Ptr Stop Al Span BG TG Dom Byte Keep.
unfold Yn in H;rewrite Ptr in H;injection H as<-.
assert(Off:forall i,i<=168 ->w2n(msg+n2w i)%w=w2n msg+i)by(intros;rewrite Yo by(pose proof(w2n_lt hp);lia);reflexivity).
assert(Range:forall i,List.In i offsets ->i<=168)by(intros i I;exact(proj1(Fields i I))).
assert(Before:forall a,w2n a+8<=w2n msg ->memory t a=memory s a).
{ intros a L;apply Keep;[lia|intros i J Eq;apply(f_equal w2n)in Eq;rewrite Off in Eq by exact(Range i J);lia]. }
exists stop,old,fresh,warm;split;[exact Stop|split;[exact Al|split;[lia|split;[exact BsFit|split;[exact TxFit|split;[exact Floor|split;[exact Top|split;[lia|]]]]]]]].
split;[rewrite BG;exact Bs|split;[rewrite TG;exact Ts|]].
split.
- apply(transfer_table_bindings s t bs _ _ 80 ltac:(pose proof(w2n_lt hp);lia));[|split;[exact Dom|intros x[L E];apply Before;lia]|exact Block].
intros row I;apply in_app_or in I as[I|[<-|[]]];[exact(Yi9 _ _ block_rows_checked _ I)|reflexivity].
- split.
+apply(transfer_table_bindings s t tx _ _ 72 ltac:(pose proof(w2n_lt hp);lia));[|split;[exact Dom|intros x[L E];apply Before;lia]|exact Tx].
intros row I;unfold tx_rows in I;cbn[List.In]in I;repeat destruct I as[<-|I];try contradiction;reflexivity|| (vm_compute;discriminate).
+split.
*assert(Move:forall row item,List.In row message_access_rows ->YaU s msg row item ->YaU t msg row item).
{ intros row item[<-|[<-|[]]] ((D&Word) &Len&Str);split;try exact(conj Len Str);split;try(now rewrite Dom);unfold Yj;rewrite Keep;try exact Word.
all:cbn[record_offset];try(rewrite Off by lia;lia);intros i J Eq;apply(f_equal w2n)in Eq;specialize(Fields i J);rewrite !Off in Eq by lia;lia. }
clear -Warm Move;induction Warm as[|row item more tail R Rs IH];[constructor|constructor;[apply Move;[now left|exact R]|apply IH;intros;apply Move;[now right|assumption]]].
*split;[|split;[exact Unique|intros b len O;specialize(Bounds b len O);lia]].
apply(YxZ s t hp stop _ _ Gr(proj1 Span)Dom Byte);intros r b len a I Seg[Low End].
destruct(proj1 Gr r I)as(Ready&Apart);pose proof(Ydn s hp r b len Ready Seg)as(_&Bound).
apply Keep;[lia|intros i J Eq;specialize(Apart fence(w2n first-w2n fence)b len Region Seg);unfold YU in Apart;apply(f_equal w2n)in Eq;rewrite Off in Eq by exact(Range i J);pose proof(Range i J);lia].
Qed.
Lemma Yd6x {F}(s t:state 64 F)bs tx msg fence first(owns:word 64->N->Prop)hp stop:owns fence(w2n first-w2n fence) ->YaV s bs tx msg fence first owns ->Yn s hp ->Yn t stop ->aligned 3 stop ->w2n hp<=w2n stop<=w2n Yy ->FLOOKUP(globals t)(strlit "bs")=FLOOKUP(globals s)(strlit "bs") ->FLOOKUP(globals t)(strlit "ts")=FLOOKUP(globals s)(strlit "ts") ->memaddrs t=memaddrs s ->be t=be s ->(forall a,w2n a+8<=w2n hp ->(forall off,List.In off[104;112;120;168] ->a<>(msg+n2w off)%w) ->memory t a=memory s a) ->YaV t bs tx msg fence first owns.
Proof. apply(Yd6w s t bs tx msg fence first owns hp stop[104;112;120;168]);intros i[<-|[<-|[<-|[<-|[]]]]];lia. Qed.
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
Import QyQ.
Open Scope N_scope.
Import QZ QT.
Import FrameIterationWork Qer.
Import Qvv Qa6 Qa3 Qa5 QJ.
Import Qa2 ProtectedGlobal.
Import QQ Qaa Qab.
Local Opaque evaluate.
Import QaI Qaf.
Import SourceSemantics.
Import QbD QhK Qdu Qbf QcY Qao Qcc Qaa.
Import asm.
Import panLang.
Import Qhk.
Import Parameters.
Import SourceSemantics Parameters.
Import QFK Qxe QWs QaP QaMx Qac6.
Import asm.
Import panLang.
Import Q12 QacG QacN Qae Qdi Qa2 Qao.
Lemma delegated_result_away {F}(en:state 64 F)ev msg addr initial:mapped en ->FLOOKUP(globals en)(strlit "ev")=Some(ValWord ev) ->Yd4 ev ->Yj en ev 112=panSem.Word msg ->(forall i,List.In i[104;112;120;168] ->addr<>(msg+n2w i)%w) ->(forall i,i<=192 ->addr<>(ev+n2w i)%w) ->Yea YaL en(Ynj addr initial)Yo6.
Proof.
intros M Ev Cells V Away Below.
refine(Yzj _ _ _(YxQ addr initial)Y25 _ _ _ _ delegated_stores_checked).
- intros p H s o z Visit Val E Good;unfold Y25 in H;apply Bool.orb_true_iff in H as[Pure|Direct].
+exact(YxQ _ _ _ _(YdA _(@YhD _)p Pure s z o(YJ _ _(proj1 M)_ _ Visit)E)Val).
+destruct p;try discriminate Direct;unfold Ynj in*;rewrite(Yd6M en s z ev msg addr _ _ o M Ev Cells V Away Below Visit Direct E);exact Val.
- intros p f args Bad;discriminate Bad.
Qed.
Example delegated_tail_keys:forallb(fun k=>call_global_check k(preserves_key k 0)Yo6)(map strlit["bs";"ts";"heap_ptr"])=true.
Proof. vm_compute;reflexivity. Qed.
Theorem Yd6y {F}(en s t:state 64 F)child bs tx msg fence first owns:mapped en ->FLOOKUP(globals en)(strlit "ev")=Some(ValWord child) ->Yd4 child ->YH child ->Yj en child 112=Word msg ->reached YaL en Yo6 s ->owns fence(w2n first-w2n fence) ->YaV s bs tx msg fence first owns ->evaluate(Yo6,s)=(None,t) ->YaV t bs tx msg fence first owns.
Proof.
intros M Ev Cells Fr Link At Reg G Run;pose proof G as(hp&old&fresh&warm&Ptr&Al&Hi&_).
assert(Keys:forall k,List.In k(map strlit["bs";"ts";"heap_ptr"]) ->FLOOKUP(globals t)k=FLOOKUP(globals s)k).
{ intros k In;pose proof delegated_tail_keys as Checks;rewrite forallb_forall in Checks;specialize(Checks k In).
exact(YbP k _(YbL k 0)Yo6 Checks s t _(YJ _ _(proj1 M)_ _ At)Run). }
pose proof(evaluate_invariants _ _ _ _ Run)as(Dom&_&Byte&_).
refine(Yd6x s t bs tx msg fence first owns hp hp Reg G Ptr _ Al(conj(N.le_refl _)Hi) (Keys _ ltac:(now left)) (Keys _ ltac:(right;now left))Dom Byte _).
- unfold Yn;rewrite Keys by(cbn;tauto);exact Ptr.
- intros a Fit Away.
assert(Below:forall i,i<=192 ->a<>(child+n2w i)%w).
{ intros i I Eq;apply(f_equal w2n)in Eq;rewrite Yo in Eq by(pose proof(proj1 Cells);lia);pose proof(proj1 Fr);change(w2n hp<=scratchStart)in Hi;lia. }
exact(delegated_result_away en child msg a(memory s a)M Ev Cells Link Away Below s _ t At eq_refl Run Logic.I).
Qed.
End QacO.
Module QacP.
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
Import ProtectedGlobal.
Import QaN Qas Qva Qav QG Qke Qaq QiY QBE Qsu Qy8 QfT.
Import FrameIterationWork Qa5.
Import QBf Qai Qcj.
Definition Yd6z(p:prog 64):=match p with panLang.Call _ f _|DecCall _ _ f _ _=>bool_decide(f=strlit "compute_jumpdests")|_=>false end.
Example bitmap_no_arena_writer:forallb(YaG Yd6z YmP)(functions guestAst)=true.
Proof. vm_compute;reflexivity. Qed.
Example bitmap_no_initializer:forallb(YaG Yd6z YjP)(functions guestAst)=true.
Proof. vm_compute;reflexivity. Qed.
Theorem Yd70 {F}(start s:state 64 F)p args lower:mapped start ->base_addr start=n2w sourceBase ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->YN p(strlit "compute_jumpdests")args ->reached QG.entry_call start p s ->lower<=clock s ->Y7 s.
Proof.
intros M B U P Site At Time;apply(Yld Yd6z start s p lower bitmap_no_arena_writer bitmap_no_initializer);try assumption.
- reflexivity.
- reflexivity.
- vm_compute;reflexivity.
- destruct tag;reflexivity.
- intros;reflexivity.
- destruct p;cbn[YN]in Site;try contradiction;destruct Site as[->_];reflexivity.
Qed.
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
Import QyQ.
Open Scope N_scope.
Import QZ QT.
Import FrameIterationWork Qer.
Import Qvv Qa6 Qa3 Qa5 QJ.
Import Qa2 ProtectedGlobal.
Import QQ Qaa Qab.
Local Opaque evaluate.
Import QaI Qaf QG.
Import SourceSemantics.
Import QbD Qaq QhK Qac Qdu Qbf QcY Qao Qcc Qaa.
Import asm.
Import panLang.
Import Qhk.
Import Parameters.
Import QY.
Import SourceSemantics Parameters.
Import QFK Qxe QWs QaP QaMx Qac6.
Import asm.
Import panLang.
Import Q12 QacN Qae Qdi Qa2 Qac Qao QacP QaEo QaAL QlN Qai QQ Qa5s QaW.
Lemma bitmap_keeps_heap_word {F}(start s:state 64 F)lower addr:mapped start ->base_addr start=n2w sourceBase ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->reached QG.entry_call start YfZ s ->lower<=clock(snd(evaluate(YfZ,s))) ->w2n addr<scratchStart ->forall initial site args,YN site(strlit "compute_jumpdests")args ->YcQ YfZ s(Ynj addr initial)site(strlit "compute_jumpdests")args.
Proof.
intros M B U P Root Time Low initial site args Here u b ls rt r t At Prior Enter Run Flow.
pose proof(reached_trans _ _ _ _ _ _ Root At)as Site;pose proof(path_mapped _ _ _ _ M Site)as Mu.
pose proof(YaP _ _ _ _ At)as Cut;destruct(evaluate(site,u))as[res final]eqn:E in Cut;cbn[snd]in Cut;pose proof(evaluate_clock _ _ _ _ E)as Clock.
destruct(Yd70 start u site args lower M B U P Here Site ltac:(lia))as(hp&fp&sp& (_&Fp&Sp) &_&_&Floor&Order&_).
destruct r as[[| | | |v|tag x|evt]|];try contradiction.
2:{ change(tag=strlit "EvmErr")in Flow;subst tag;destruct Enter as(vs&_&Look&_);rewrite(proj1 Mu)in Look.
exfalso;exact(YnQ 6 _ bitmap_no_error _ _ _ _ Look(set_locals ls(dec_clock u))t x(proj1 Mu)Run). }
destruct(YbUx u t args b ls rt v Mu Enter Run)as(len& -> &Len&Fit).
destruct(Y2Y(set_locals ls(dec_clock u))t len fp sp v(proj1 Mu)Len Fit Fp Sp Order Run)as(bm&_&Lo&_&_&Keep);unfold Ynj in*;rewrite Keep;[exact Prior|left;lia].
Qed.
Example dispatch_tail_keys:forallb(fun k=>call_global_check k(preserves_key k 6)YfZ)(map strlit["bs";"ts";"heap_ptr"])=true.
Proof. vm_compute;reflexivity. Qed.
Theorem Yd71 {F}(start en s t:state 64 F)lower child bs tx msg fence first owns rv:mapped start ->base_addr start=n2w sourceBase ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->reached QG.entry_call start YaL en ->FLOOKUP(globals en)(strlit "ev")=Some(ValWord child) ->Yd4 child ->YH child ->Yj en child 112=Word msg ->reached YaL en YfZ s ->owns fence(w2n first-w2n fence) ->YaV s bs tx msg fence first owns ->evaluate(YfZ,s)=(Some(panSem.Return rv),t) ->lower<=clock t ->YaV t bs tx msg fence first owns.
Proof.
intros M B U P Root Ev Cells Fr Link At Reg G Run Time.
pose proof(path_mapped _ _ _ _ M Root)as Me;pose proof G as(hp&old&fresh&warm&Ptr&Al&Hi&_).
assert(Keys:forall k,List.In k(map strlit["bs";"ts";"heap_ptr"]) ->FLOOKUP(globals t)k=FLOOKUP(globals s)k).
{ intros k In;pose proof dispatch_tail_keys as Checks;rewrite forallb_forall in Checks;specialize(Checks k In).
exact(YbP k _(YbL k 6)YfZ Checks s t _(YJ _ _(proj1 Me)_ _ At)Run). }
pose proof(evaluate_invariants _ _ _ _ Run)as(Dom&_&Byte&_).
refine(Yd6x s t bs tx msg fence first owns hp hp Reg G Ptr _ Al(conj(N.le_refl _)Hi) (Keys _ ltac:(now left)) (Keys _ ltac:(right;now left))Dom Byte _).
- unfold Yn;rewrite Keys by(cbn;tauto);exact Ptr.
- intros a Fit Away.
assert(Below:forall i,i<=192 ->a<>(child+n2w i)%w)by(intros i I Eq;apply(f_equal w2n)in Eq;rewrite Yo in Eq by(pose proof(proj1 Cells);lia);pose proof(proj1 Fr);change(w2n hp<=scratchStart)in Hi;lia).
assert(Kept:Yea YfZ s(Ynj a(memory s a))YfZ).
{ refine(Yzj _ _ _(YxQ a(memory s a))Y25 _ _ _ _ dispatch_final_check).
- intros p H u o z Visit Val E Good;unfold Y25 in H;apply Bool.orb_true_iff in H as[Pure|Direct].
+exact(YxQ _ _ _ _(YdA _(@YhD _)p Pure u z o(YJ _ _(proj1 Me)_ _(reached_trans _ _ _ _ _ _ At Visit))E)Val).
+destruct p;try discriminate Direct;unfold Ynj in*;rewrite(Yd6M en u z child msg a _ _ o Me Ev Cells Link Away Below(reached_trans _ _ _ _ _ _ At Visit)Direct E);exact Val.
- intros site f args Name Here;apply bool_decide_spec in Name;subst f;apply(bitmap_keeps_heap_word start s lower a M B U P(reached_trans _ _ _ _ _ _ Root At));[now rewrite Run|change(w2n hp<=scratchStart)in Hi;lia|exact Here]. }
exact(Kept s _ t(reached_root _ _)eq_refl Run Logic.I).
Qed.
End QacQ.
Module QacR.
Import QaC Qai.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ QaN Qc4 QU ProtectedGlobal.
Open Scope N_scope.
Import Parameters.
Import QQ QY Qgj QaX QG.
Import SourceSemantics.
Import Qac Qah QaT QG.
Local Opaque guestAst Yi.
Import lemmas.
Import QU Qac QgU Qan QbX Qab Qau Qfq Qa7 Qct Qar.
Import alignment.
Import alignment.
Import Qa9 Qdi QbS QacF QY5 QacG QEv Qha.
Lemma YsO(key stop:word 64)(owns:word 64->N->Prop):aligned 3 key ->w2n key+24<=w2n stop ->forall a,YcJ key 20 a ->exists b len,Yai owns key stop b len/\YA b len a.
Proof.
intros Al Fit a(j&J& ->);exists key,(w2n stop-w2n key);split;[right;auto|].
unfold YA;rewrite(Yov key 20 j ltac:(pose proof(w2n_lt stop);lia)J).
apply aligned_w2n in Al;change(w2n key mod 8=0)in Al;pose proof(N.div_mod(w2n key)8 ltac:(discriminate));lia.
Qed.
Theorem Yd72 input ctxt s0 k sys warmed fin key stop lower bs pl rows n bo arr tx log builder msg fence first:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in reached QG.entry_call start(Yh guestFn_process_unchecked_system_transaction)sys ->reached(Yh guestFn_process_unchecked_system_transaction)sys YjM warmed ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->lower<=clock(snd(evaluate(Yh guestFn_process_unchecked_system_transaction,sys))) ->let base:=YS bs pl rows n bo arr tx log builder fence first in let owns:=Yai base key stop in YaV warmed bs tx msg fence first owns ->Yal bs tx ->w2n YG<=w2n bs ->Ya warmed(strlit "daddr")key ->aligned 3 key ->w2n key+24<=w2n stop ->evaluate(YjM,warmed)=(None,fin) ->exists post last,reached YjM warmed Yo6 post/\evaluate(Yo6,post)=(None,last) /\Yl fin=Yl last/\YaV post bs tx msg fence first owns.
Proof.
intros D start Sys At U P Time base owns G Order Floor K Al Gap Run.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YQ guestAst _ s0 D)]).
pose proof(path_mapped _ _ _ _ M(reached_trans _ _ _ _ _ _ Sys At))as Mw.
pose proof(reached_root YjM warmed)as Self;rewrite delegated_result_site in Run,Self.
destruct(YBo _ _ _ _ _ _ _ _ _ Self Run)as(vs&b&ls&sh&val&ef&last&Args&Look&Entry&Call&Shape&Resume&Tail& ->).
cbn[extra.OPT_MMAP eval]in Args;rewrite K in Args;injection Args as<-.
assert(Fn:FLOOKUP Yi(strlit "ext_code_of")=Some([(strlit "addr",One)],(Yh guestFn_ext_code_of,Comb[One;One])))by(vm_compute;reflexivity).
unfold lookup_code in Look;rewrite(proj1 Mw),Fn in Look;destruct(_&&_)%bool in Look;[injection Look as<- <- <-|discriminate Look].
lazymatch type of Call with evaluate(_,?ex)=_=>pose proof(Yd6j input ctxt s0 k sys ex ef key val lower bs pl rows n bo arr tx log builder msg fence first owns(fun b n O=>or_introl O)D Sys(reached_trans _ _ _ _ _ _ At Entry)U P Time G Order Floor eq_refl ltac:(pose proof(w2n_lt stop);lia) (YsO key stop base Al Gap)Call)as End end.
eexists;exists last;split;[exact Resume|split;[exact Tail|split;[reflexivity|exact End]]].
Qed.
End QacR.
Module QacS.
Import QaC QaW Qai.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ QaN Qc4 ProtectedGlobal.
Open Scope N_scope.
Import Parameters.
Import QQ QY Qgj QaX QG.
Import SourceSemantics.
Import Qac Qah QaT QaK QG.
Local Opaque guestAst Yi.
Import lemmas.
Import Qaw QZ Qac QgU Qan QbX Qab Qau Qfq Qa7.
Import alignment.
Import alignment.
Import Qa9 Qdi QbS Qha Qhk Qbn QlZ QacL Q67 QacO QacQ QacK QacR Qcc Qao QkV Q12 QNC.
Theorem Yd73 input ctxt s0 k sys en gate ended raised rv lower child bs pl rows n bo arr tx log builder msg fence first:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in reached QG.entry_call start(Yh guestFn_process_unchecked_system_transaction)sys ->reached(Yh guestFn_process_unchecked_system_transaction)sys YaL en ->reached YaL en YfI gate ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->lower<=clock(snd(evaluate(Yh guestFn_process_unchecked_system_transaction,sys))) ->FLOOKUP(globals en)(strlit "ev")=Some(ValWord child) ->Yd4 child ->YH child ->Yj en child 112=Word msg ->Yc7 gate bs pl rows n bo arr tx log builder msg fence first ->Yal bs tx ->w2n YG<=w2n bs -> (raised=false ->Ydq gate child msg) ->evaluate(YfI,gate)=(YdK raised rv,ended) ->Yc7 ended bs pl rows n bo arr tx log builder msg fence first.
Proof.
intros D start Sys Entry At U P Time Ev Cells Fr Link G Order Floor Handle Run.
set(base:=YS bs pl rows n bo arr tx log builder fence first).
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YQ guestAst _ s0 D)]).
pose proof(reached_trans _ _ _ _ _ _ Sys Entry)as Root;pose proof(path_mapped _ _ _ _ M Root)as Me;pose proof(path_mapped _ _ _ _ Me At)as Mg.
destruct raised;[exact(Yd6v gate ended rv bs tx msg fence first base Mg G Run)|].
assert(Tm:lower<=clock ended)by(pose proof(YaP _ _ _ _(reached_trans _ _ _ _ _ _ Entry At))as C;rewrite Run in C;cbn[snd]in C;lia).
assert(Reg:base fence(w2n first-w2n fence))by(right;auto).
assert(Finish:forall u,reached YaL en YfZ u ->evaluate(YfZ,u)=(Some(panSem.Return rv),ended) ->YaV u bs tx msg fence first base ->YaV ended bs tx msg fence first base).
{ intros u Visit End Gu;exact(Yd71 start en u ended lower child bs tx msg fence first base rv M(Yab _ _ _ D)U P Root Ev Cells Fr Link Visit Reg Gu End Tm). }
destruct(YIm gate ended false rv bs tx msg fence first base Mg G Run)as[(_&Visit&End)|(end_arm&key&stop&copied&last&Where&Rest&Frame&K& (Al&Gap&Obs) &Gc&Exit)].
- apply(Finish gate(reached_trans _ _ _ _ _ _ At Visit)End G).
- change(reached YfI gate YfZ end_arm/\evaluate(YfZ,end_arm)=(Some(panSem.Return rv),ended))in Exit;destruct Exit as(Next&End).
apply(Finish end_arm(reached_trans _ _ _ _ _ _ At Next)End).
set(owns:=Yai base key stop);pose proof(path_mapped _ _ _ _ Mg Where)as Mc.
destruct(YMg gate copied child bs tx msg fence first base key stop Fr G(Handle eq_refl)Obs)as(tab&Ec&Wc&Field).
assert(Slot:Yao copied child 168 tab)by(split;[exact(Ycm copied child 168 Mc Fr ltac:(lia)eq_refl)|exact Wc]).
destruct(Yd6p copied last child tab key bs tx msg fence first owns Mc Fr K Ec Slot Field Gc ltac:(left;left;left;left;auto)ltac:(left;left;right;auto) (or_introl Reg)ltac:(pose proof(w2n_lt stop);lia) (YsO key stop base Al Gap)Rest)as(warmed&fin&Warm&Tail&Eq&Kw&Gw).
pose proof(reached_trans _ _ _ _ _ _ At(reached_trans _ _ _ _ _ _ Where Warm))as Site.
destruct(Yd72 input ctxt s0 k sys warmed fin key stop lower bs pl rows n bo arr tx log builder msg fence first D Sys(reached_trans _ _ _ _ _ _ Entry Site)U P Time Gw Order Floor Kw Al Gap Tail)as(post&z&Stores&Done&Back&Gz).
pose proof(Yd6y en post z child bs tx msg fence first owns Me Ev Cells Fr Link(reached_trans _ _ _ _ _ _ Site Stores) (or_introl Reg)Gz Done)as Good.
change(YaV(Yl end_arm)bs tx msg fence first base);rewrite Frame,Eq,Back.
exact(YBW z bs tx msg fence first owns base(fun b l O=>or_introl O)Good).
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
Import QyQ.
Open Scope N_scope.
Import QN QT.
Import FrameIterationWork Qer.
Import Qvv Qa6 Qa3 Qa5 QJ.
Import ProtectedGlobal.
Import QQ Qab.
Local Opaque evaluate.
Import QaI Qaf QG.
Import SourceSemantics.
Import Qah Qak Qag QhK Qdu Qao.
Import asm.
Import panLang.
Import Qhk.
Import Parameters.
Import QY Qah Qaw.
Import SourceSemantics Parameters.
Import QFK Qxe QWs Qhl QaMp Qyp QaMw Qkk QaMq QcR Qhu Qg5 QcQ QaEl QaP.
Theorem Yd74 input ctxt s0 k en st last rv nib addr:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in reached QG.entry_call start YaL en ->reached YaL en after_block_read st ->scratchStart<=w2n addr ->YgA en addr ->FLOOKUP(globals st)YaF=Some(ValWord nib) ->w2n nib+64<=w2n addr ->evaluate(after_block_read,st)=(Some(panSem.Return rv),last) ->memory last addr=memory st addr.
Proof.
intros D start Root Sub Floor Order Nib Below Run.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YQ guestAst _ s0 D)]).
pose proof(Yab _ _ _ D)as Base.
pose proof(YJ _ _(proj1 M)_ _(reached_trans _ _ _ _ _ _ Root Sub))as C.
apply(YkD st last addr rv C);[|exact Run];split.
- intros site f xs Sem Here;unfold Ycuc in Sem;apply Bool.orb_true_iff in Sem as[H|H];apply bool_decide_spec in H;subst f;intros u b ls rt r t At Prior Enter E Flow;pose proof(reached_trans _ _ _ _ _ _ Sub At)as Visit.
+refine(YbpQ start en u t site xs b ls rt r M Base Root Visit Here Enter E Flow(Yi6 addr(memory st addr))_ Prior);intros a Eq;change(a=addr)in Eq;subst;exact Floor.
+pose proof(reached_trans _ _ _ _ _ _ Root Visit)as All;assert(Lane:=YcP3 start u site xs _ ls rt M Base All Here Enter).
destruct(Order _ _ Visit(YbqP _ _ _ Here(or_intror eq_refl)))as[(lo&hi&_&Sp&Bound)(hp&fp&sp&Ptr&Ordered)].
assert(Arenas:YcOQ(set_locals ls(dec_clock u))addr).
{ destruct(proj2 Ptr)as(_&S);change(FLOOKUP(globals u)(strlit "scratch_ptr")=Some(ValWord sp))in S.
rewrite S in Sp;injection Sp as<-;exists hp,fp,sp;exact(conj Ptr(conj Ordered(proj2 Bound))). }
assert(Fields:YcOP(set_locals ls(dec_clock u))).
{ split;[|exact Lane];intros i e field_state val In Seen Read.
assert(Cs:code u=Yi)by exact(YJ _ _(proj1 M)_ _ All).
pose proof Enter as(vs&Args&Look&Tick);pose proof(Yak _ _ _ _ _ _ _ _ _ Cs decoder_code Look)as Eq;subst b.
exact(YcOa start u field_state site xs _ ls rt i e val(proj1 M) (YZA input ctxt s0 k D)All Here Enter Seen Read). }
unfold Ynj in*;rewrite(YcOS start u t site xs b ls rt r addr M Base All Here Enter Floor Arenas Fields E Flow);exact Prior.
- intros site u f xs b ls rt At Here Fixed Enter;apply bool_decide_spec in Fixed;subst f.
pose proof(proj2(Yaj YaF Yrs(proj1 witness_nibble_key)_ _ _ _ C(proj2 witness_nibble_key)At))as G.
apply(Ycv8 st u site xs b ls rt nib addr C At Here Enter);[rewrite G;exact Nib|exact Below].
Qed.
End QacT.
Module Q2o.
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
Import QdV QaKq Qfm Qan Qj3 QoF Qke Qaq Qab Qag Qav Qbo QJ QG Qak QlJ QN QT Qlq Qbq Qas QxO Qae QQ QaS QcR QiT Qaz.
Open Scope N_scope.
Local Opaque evaluate Yi.
Local Example cache_init_workspace_checks:forallb(YaG YXo YHG)(functions guestAst)=true/\ forallb(YaG YXo writer_family)(functions guestAst)=true.
Proof. vm_compute;split;reflexivity. Qed.
Local Lemma Yd75 {F} a b(s u:state 64 F)p:code s=Yi ->YXo(Seq a b)=false ->excludes_site YXo YHG a=true ->YXo p=true ->reached(Seq a b)s p u ->exists t,evaluate(a,s)=(None,t) /\reached b t p u.
Proof.
intros C Off A Mark Path.
destruct(Ya4 _ _ _ _ Path)as[(<- & <-)|(q&t&Edge&Rest)];[congruence|].
inversion Edge;subst;[pose proof(YaS _ _(proj1 cache_init_workspace_checks)_ _ _ _ C A Rest);congruence|eauto].
Qed.
Theorem Yd76 {F}(start u:state 64 F):mapped start ->base_addr start=n2w sourceBase ->reached QG.entry_call start(Yh guestFn_state_init)u ->exists ws,Yn u ws/\w2n YG<=w2n ws/\ (forall key,FLOOKUP(globals(YcG start))(strlit "mpt_key_scratch")=Some(ValWord key) ->w2n key+16<=w2n ws) /\ (exists nib,FLOOKUP(globals(YcG start))YaF=Some(ValWord nib) /\ FLOOKUP(globals u)YaF=Some(ValWord nib) /\w2n nib+64<=w2n ws/\ (forall digits,Yn(YcG start)digits ->w2n nib+64<=w2n digits)).
Proof.
intros M Base Visit;pose proof state_init_signature as Mark.
destruct(Ya4 _ _ _ _ Visit)as[(Bad&_)|(q&t&Edge&Tail)];[discriminate Bad|].
inversion Edge;subst.
match goal with E:QJ.entry_call _ _ _ _ _ _|- _=>destruct E as(vs&Args&Look&Fuel)end.
cbn[extra.OPT_MMAP]in Args;injection Args as<-.
unfold lookup_code in Look;rewrite(proj1 M),entry_declaration in Look.
destruct(_&&_)%bool in Look;[|discriminate Look];injection Look as PC LS RT;subst.
set(entry:=set_locals FEMPTY(dec_clock start)).
change(reached(Seq Ygu(Seq Yne(Seq YnI(Seq mpt_ssz_start(Seq YDX YFO)))))entry(Yh guestFn_state_init)u)in Tail.
assert(M0:mapped entry)by exact M.
destruct(Yd75 Ygu _ entry u _(proj1 M0)eq_refl eq_refl Mark Tail)as(a&Mem&T1).
pose proof(YI _ _ _ _ Mem M0)as Ma.
pose proof(YyQ entry a M0 Base Mem)as Aa.
destruct(Yd75 Yne _ a u _(proj1 Ma)eq_refl eq_refl Mark T1)as(b&Sha&T2).
pose proof(YI _ _ _ _ Sha Ma)as Mb.
destruct(Yd75 YnI _ b u _(proj1 Mb)eq_refl eq_refl Mark T2)as(c&Sponge&T3).
pose proof(YI _ _ _ _ Sponge Mb)as Mc.
assert(SpongeTail:reached YE8 c(Yh guestFn_state_init)u)by exact T3.
pose proof(Ybwq entry a b c M Base Mem Sha Sponge)as Floor.
destruct permanent_sponge_checks as(Closed&Early&Marks&Pure).
assert(NoInit:forall p s args,reached YE8 c p s ->YN p(strlit "mem_init")args ->False).
{ intros p s args Site Here;pose proof(YaS _ _ Closed _ _ _ _(proj1 Mc)Early Site)as No.
destruct p;cbn[YN]in Here;try contradiction;destruct Here as[->_];discriminate No. }
destruct(YnV YE8 c(w2n YG)(proj1 Mc)NoInit YXo(proj2 cache_init_workspace_checks)Marks Pure Floor _ u SpongeTail Mark)as(ws&W&WLo&Wh).
destruct(Yd75 mpt_ssz_start _ c u _(proj1 Mc)eq_refl eq_refl Mark T3)as(d&Ssz&T4).
pose proof(YI _ _ _ _ Ssz Mc)as Md.
destruct(Yd75 YDX _ d u _(proj1 Md)eq_refl eq_refl Mark T4)as(e&Mpt&T5).
assert(Arenas:forall p(x y:state 64 F),arena_check YzW p=true ->mapped x ->Y7 x ->evaluate(p,x)=(None,y) ->Y7 y).
{ intros p x y Safe Map A Run;exact(YvQ _ YJD p Safe x y None Map A Run Logic.I). }
pose proof(Arenas Yne a b ltac:(vm_compute;reflexivity)Ma Aa Sha)as Ab.
pose proof(Arenas YnI b c ltac:(vm_compute;reflexivity)Mb Ab Sponge)as Ac.
destruct(Arenas mpt_ssz_start c d ltac:(vm_compute;reflexivity)Mc Ac Ssz)as(hp&fp&sp& (Ptr&_) &_&Hi&_).
destruct(YcHY d e hp(proj1 Md)Ptr Hi Mpt)as(out&_&Stable).
destruct(Stable YXo(proj2 cache_init_workspace_checks)_ u T5 Mark)as(Val&q&Q&Bound&Max).
change(Yn u q)in Q;unfold Yn in Q,W;rewrite W in Q;injection Q as<-.
assert(Startup:YcG start=e).
{ unfold YcG;cbn[List.fold_left];fold entry;rewrite Mem;cbn[snd];rewrite Sha;cbn[snd];rewrite Sponge;cbn[snd];rewrite Ssz;cbn[snd];rewrite Mpt;reflexivity. }
pose proof(YI _ _ _ _ Mpt Md)as Me.
assert(Nibble:exists nib,FLOOKUP(globals e)YaF=Some(ValWord nib) /\YaK(w2n nib+64)(globals e)).
{ destruct(YbM _ _ _ _ _ Mpt Logic.I)as(vs&pc&ls&sh&val&z&Args&Look&Run&_& ->).
assert(Fn:FLOOKUP Yi(strlit "mpt_init")=Some([],(Yh guestFn_mpt_init,One)))by(vm_compute;reflexivity).
pose proof(Yak _ _ _ _ _ _ _ _ _(proj1 Md)Fn Look)as ->.
exact(YcT3(set_locals ls(dec_clock d))z hp val(proj1 Md)Ptr Hi Run). }
destruct mpt_scratch_checks as(_&_&Excluded&Clean&Checked&NoHeapWrites).
exists ws;split;[exact W|split;[exact WLo|split]].
- intros key Name;rewrite Startup in Name.
destruct mpt_index_checks as(Keep&Safe&_).
pose proof(proj2(Yaj _ _ Keep _ _ _ _(proj1 Me)Safe T5))as Same.
rewrite Same,Name in Val;injection Val as<-;exact Bound.
- destruct Nibble as(nib&Binding&NibFloor).
destruct nibble_key_checked as(NibClosed&After&_).
exists nib;split;[now rewrite Startup|split].
{ rewrite(proj2(Yaj _ _ NibClosed _ _ _ _(proj1 Me)After T5));exact Binding. }
split.
+assert(NoMemInit:forall p s args,reached YFO e p s ->YN p(strlit "mem_init")args ->False).
{ intros p s args At Call.
pose proof(YaS _ _ Excluded _ _ _ _(proj1 Me)Clean At)as No.
destruct p;cbn[YN]in Call;try contradiction;destruct Call as[->_];discriminate No. }
destruct(YnV YFO e(w2n nib+64)(proj1 Me)NoMemInit YXo(proj2 cache_init_workspace_checks)Checked NoHeapWrites NibFloor _ u T5 Mark)as(last&Here&Lo&_).
change(Yn u last)in Here;unfold Yn in Here;rewrite W in Here;injection Here as<-;exact Lo.
+intros digits H.
rewrite Startup in H;unfold Yn in H.
destruct NibFloor as(front&NibHeap&NibSpace&_).
rewrite H in NibHeap;injection NibHeap as<-;exact NibSpace.
Qed.
Theorem Yd77 {F}(start u:state 64 F):mapped start ->base_addr start=n2w sourceBase ->reached QG.entry_call start(Yh guestFn_state_init)u ->exists ws,Yn u ws/\w2n YG<=w2n ws/\ (forall key,FLOOKUP(globals(YcG start))(strlit "mpt_key_scratch")=Some(ValWord key) ->w2n key+16<=w2n ws) /\ (exists nib,FLOOKUP(globals(YcG start))YaF=Some(ValWord nib) /\ FLOOKUP(globals u)YaF=Some(ValWord nib) /\w2n nib+64<=w2n ws).
Proof.
intros M Base Visit;destruct(Yd76 start u M Base Visit)as(ws&Heap&Sponge&Key&nib&Nib&Local&Space&Earlier).
exists ws;split;[exact Heap|split;[exact Sponge|split;[exact Key|]]].
exists nib;exact(conj Nib(conj Local Space)).
Qed.
End Q2o.
Module Qm0.
Import Base.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics.
Import Q2o QcR QiT Qj3 QdV Qbg Qa8 Qff Qgu QbG QQ QG Qaf QJ QN QT Qah Qaw Qag Qdk Qaz Qak Qab QY QaV QbN QaY.
Open Scope N_scope.
Local Opaque evaluate.
Local Transparent Yi.
Local Example state_init_keeps_nibble_pointer:keeps_key YaF Ytk(Yh guestFn_state_init)=true.
Proof. vm_compute;reflexivity. Qed.
Theorem Y5q input ctxt s0 k st:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in reached QG.entry_call start YeB st ->FLOOKUP(globals st)YaF=FLOOKUP(globals(YcG start))YaF.
Proof.
intros D start Site.
assert(M:mapped start).
{ split;[change(code s0=Yi);unfold Yi;exact(evaluate_decls_functions _ guestAst s0 D)|change(memaddrs s0=ordinaryDomain);exact(YQ guestAst _ s0 D)]. }
destruct(YkQ _ _ _ _ _ initialized_tail_parent(proj1 M)Site eq_refl)as(pre&P&Edge).
rewrite initialize_then_tail_shape in Edge;destruct(seq_child_cases _ _ _ _ _ Edge)as[[Bad _]|[_ Returned]].
{ assert(N:YeB<>discard "state_init" YFD)by(vm_compute;discriminate);exfalso;apply N;exact Bad. }
destruct(YbM _ _ _ _ _ Returned Logic.I)as(vs&body&ls&sh&v&last&Args&Look&Run&_& ->).
assert(C:code pre=Yi)by exact(YJ _ _(proj1 M)_ _ P).
assert(Fn:FLOOKUP Yi(strlit "state_init")=Some( [(strlit "nodedb",One);(strlit "state_root",One);(strlit "codedb",One)],(Yh guestFn_state_init,One)))by(vm_compute;reflexivity).
pose proof(Yak _ _ _ _ _ _ _ _ _ C Fn Look)as ->.
assert(At:reached QG.entry_call start(Yh guestFn_state_init)(set_locals ls(dec_clock pre))).
{ eapply reached_child;[eapply reached_child;[exact P|rewrite initialize_then_tail_shape;apply seq_left_run]|].
apply called_run with(rt:=sh);exists vs;split;[exact Args|split;[exact Look|]].
exact(Ykw _ _ _ _ Returned). }
destruct(Yd77 start _ M(Yab _ _ _ D)At)as(_&_&_&_& (nib&Startup&Binding&_)).
change(FLOOKUP(globals last)YaF=FLOOKUP(globals(YcG start))YaF).
pose proof(Yap _ _(proj1 nibble_key_checked) (Yh guestFn_state_init,set_locals ls(dec_clock pre))C state_init_keeps_nibble_pointer _ _ Run)as Keep.
exact(eq_trans Keep(eq_trans Binding(eq_sym Startup))).
Qed.
Theorem Yj3 input ctxt s0 k sys p u:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in reached QG.entry_call start(Yh guestFn_process_unchecked_system_transaction)sys ->reached(Yh guestFn_process_unchecked_system_transaction)sys p u ->FLOOKUP(globals u)YaF=FLOOKUP(globals(YcG start))YaF.
Proof.
intros D start Root Later.
assert(C:code start=Yi).
{ change(code s0=Yi);unfold Yi;exact(evaluate_decls_functions _ guestAst s0 D). }
destruct system_entry_after_state_init as(Closed&Safe&Bad).
destruct(Yfz _ _ _ Closed _ _ _ _ C Safe Bad Root)as(q&st&K&Visit&From).
pose proof(Yc3 Yd7 _ _ _ _ C Visit K)as In;rewrite unique_initialized_tail in In;destruct In as[<-|[]].
pose proof(reached_trans _ _ _ _ _ _ From Later)as Route.
assert(Stable:keeps_key YaF Ytk YeB=true)by(vm_compute;reflexivity).
rewrite(proj2(Yaj _ _(proj1 nibble_key_checked)_ _ _ _(YJ _ _ C _ _ Visit)Stable Route)).
exact(Y5q input ctxt s0 k st D Visit).
Qed.
End Qm0.
Module Qw3.
Import Base.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem.
Import QaX8 QdV Qan Qcx Qau QbM Qae QcR.
Open Scope N_scope.
Definition Yn1 {F}(start s:state 64 F)ws lo hi:Prop:=w2n YG<=hi/\ (forall key,FLOOKUP(globals(YcG start))(strlit "mpt_key_scratch")=Some(ValWord key) ->w2n key+16<=hi) /\ (forall digits,Yn(YcG start)digits ->w2n digits+640<=hi) /\ (forall nib,FLOOKUP(globals(YcG start))YaF=Some(ValWord nib) ->w2n nib+64<=hi) /\ (forall hash,FLOOKUP(globals(YcG start))(strlit "mpt_hash_scratch")=Some(ValWord hash) ->w2n hash+40<=hi) /\ exists tab arr count,memory s ws=panSem.Word tab/\w2n arr+16*count<=w2n ws/\ Ycns s ws tab arr hi count lo hi.
Theorem YH6 {F}(start s t:state 64 F)ws lo hi:Yn1 start s ws lo hi ->memaddrs t=memaddrs s ->be t=be s ->memory t ws=memory s ws -> (forall a,hi<=w2n a ->w2n a+8<=w2n ws ->memory t a=memory s a) ->Yn1 start t ws lo hi.
Proof.
intros(Sp&Key&Digits&Nibbles&Hash&tab&arr&count&Pointer&Extent&Registry)Dom Byte Saved Words.
split;[exact Sp|split;[exact Key|split;[exact Digits|split;[exact Nibbles|split;[exact Hash|]]]]].
exists tab,arr,count;split;[now rewrite Saved|split;[exact Extent|]].
exact(Ycnu s t ws tab arr hi count lo hi Registry Dom Byte Words).
Qed.
Lemma YUM {F}(s:state 64 F)hp ws item:YbY s hp ws item ->w2n ws+8<=w2n hp.
Proof.
intros(_&_&_&Earlier&Ready).
assert(Header:YV item(Yq item)88)by(left;auto).
pose proof(proj2(Ydn s hp item _ _ Ready Header));lia.
Qed.
End Qw3.
Module QFo.
Import Base.
Import words.
Import finite_map.
Import panSem panProps.
Import Ast.
Import SourceSemantics.
Import Qm0 QdV QcR QcQ Qg5 Qhu Qai QG Qaf QJ QN QT Qae Qad Qan QY.
Open Scope N_scope.
Local Opaque evaluate.
Local Transparent Yi.
Definition YOp {F}(start:state 64 F) (ceiling a:word 64):=w2n YG<=w2n a/\ w2n a+8<=w2n ceiling/\ exists nib,FLOOKUP(globals(YcG start))YaF=Some(ValWord nib) /\w2n nib+64<=w2n a.
Lemma Yd78 {F}(start:state 64 F)ceiling a:YOp start ceiling a ->88<=w2n a.
Proof.
intros(Sponge&_);assert(88<=w2n YG)by(vm_compute;discriminate);lia.
Qed.
Theorem Yd79 input ctxt s0 k sys en last lower base ceiling a ret:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in reached QG.entry_call start(Yh guestFn_process_unchecked_system_transaction)sys ->reached(Yh guestFn_process_unchecked_system_transaction)sys after_block_read en ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->Yn en base ->w2n base<=w2n Yy ->w2n ceiling<=w2n base ->YOp start ceiling a ->evaluate(after_block_read,en)=(Some(panSem.Return ret),last) ->lower<=clock last ->memory last a=memory en a.
Proof.
intros D start Sys Visit Prior Saved H Max Fit(Sponge&Low& (nib&Startup&Room))Run Cut.
assert(C:code start=Yi).
{ change(code s0=Yi);unfold Yi;exact(evaluate_decls_functions _ guestAst s0 D). }
pose proof(reached_trans _ _ _ _ _ _ Sys Visit)as At.
pose proof(YJ _ _ C _ _ At)as Ce.
assert(Ptr:FLOOKUP(globals en)YaF=Some(ValWord nib)).
{ rewrite(Yj3 input ctxt s0 k sys after_block_read en D Sys Visit);exact Startup. }
apply(YkD en last a ret Ce);[|exact Run].
exact(initialized_witness_word input ctxt s0 k en last base nib a lower ret D At H Max ltac:(lia)Ptr Room Sponge Prior Saved Run Cut).
Qed.
Import Qab Qw3.
Definition YXz {F}(start s t:state 64 F)ceiling:Prop:=memaddrs t=memaddrs s/\be t=be s/\ forall a,YOp start ceiling a ->memory t a=memory s a.
Lemma Yd7A {F}(start s t u:state 64 F)ceiling:YXz start s t ceiling ->YXz start t u ceiling ->YXz start s u ceiling.
Proof.
intros(D1&B1&W1)(D2&B2&W2);split;[now rewrite D2|split;[now rewrite B2|]].
intros a Guard;now rewrite W2,W1 by exact Guard.
Qed.
Lemma Yd7B {F}(start s t:state 64 F)ceiling:Yl t=Yl s ->YXz start s t ceiling.
Proof.
intros E;split;[exact(f_equal(@memaddrs _ _)E)|split;[exact(f_equal(@be _ _)E)|]].
intros a _;exact(f_equal(fun x=>memory x a)E).
Qed.
Lemma Yd7C {F}(start s t:state 64 F)ceiling:memaddrs t=memaddrs s ->be t=be s -> (forall a,88<=w2n a ->w2n a+8<=w2n ceiling ->memory t a=memory s a) ->YXz start s t ceiling.
Proof.
intros Dom Byte Words;split;[exact Dom|split;[exact Byte|]].
intros a Guard;exact(Words a(Yd78 start ceiling a Guard)(proj1(proj2 Guard))).
Qed.
Theorem Yd7D {F}(start s t:state 64 F)ceiling ws lo hi:YXz start s t ceiling ->Yn1 start s ws lo hi ->w2n ws+8<=w2n ceiling ->hi<=w2n ws -> (exists nib,FLOOKUP(globals(YcG start))YaF=Some(ValWord nib)) ->Yn1 start t ws lo hi.
Proof.
intros(Dom&Byte&Words)Layout Space Upper(nib&Binding).
pose proof Layout as(Sponge&_&_&Nibble&_).
pose proof(Nibble nib Binding)as Room.
refine(YH6 start s t ws lo hi Layout Dom Byte _ _).
- apply Words;split;[lia|split;[exact Space|exists nib;split;[exact Binding|lia]]].
- intros a Above Below;apply Words;split;[lia|split;[lia|exists nib;split;[exact Binding|lia]]].
Qed.
End QFo.
Module QZf.
Import Qat QP2 QVV QaC QaW Qai.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ Qaf QaN Qc4 QU ProtectedGlobal.
Open Scope N_scope.
Import Parameters.
Import QQ QY Qgj QgK QaX QG.
Import SourceSemantics.
Import Qac Qah QaT QG.
Local Opaque guestAst Yi.
Import lemmas.
Import QU Qac QgU Qan QbX Qab Qau Qfq Qa7 Qct Qar.
Import alignment.
Import QbC Qg5 Qhu QcQ QlB.
Import alignment.
Import QjH Qdi QUq QP2 Qg5 Qhu QacT Qkk Qhk Qar.
Definition Ylg {F}(en:state 64 F)(msg a:word 64):=YA msg 176 a \/(scratchStart<=w2n a/\YgA en a).
Lemma YTV {F}(en:state 64 F)msg a:Ylg en msg a ->message_external_word msg a.
Proof. intros[O|(H&_)];[now left|now right]. Qed.
Lemma Yd7E input ctxt s0 k sys dispatch en last lower bs tx msg fence first owns rv a:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in reached QG.entry_call start(Yh guestFn_process_unchecked_system_transaction)sys ->reached(Yh guestFn_process_unchecked_system_transaction)sys YaL dispatch ->reached YaL dispatch after_block_read en ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->YaV en bs tx msg fence first owns ->w2n YG<=w2n bs ->Ylg dispatch msg a ->evaluate(after_block_read,en)=(Some(panSem.Return rv),last) ->lower<=clock last ->memory last a=memory en a.
Proof.
intros D start Sys Active Site U P(hp&old&fresh&warm&Hp&Al&Hi&BsFit&TxFit&F0&F1&F2&Bs&_)Floor Obs Run Time.
pose proof(reached_trans _ _ _ _ _ _ Active Site)as W;pose proof(reached_trans _ _ _ _ _ _ Sys W)as Root.
destruct(Ycv6 input ctxt s0 k sys after_block_read en D Sys W)as(owner&nib&B&Nib&Nlo);rewrite Bs in B;injection B as<-.
assert(C:code start=Yi)by exact(evaluate_decls_functions _ guestAst s0 D).
destruct Obs as[(L&End)|(High&Order)].
- apply(YkD en last a rv(YJ _ _ C _ _ Root));[|exact Run].
apply(initialized_witness_word input ctxt s0 k en last hp nib a lower rv D Root Hp Hi ltac:(lia)Nib);try assumption;lia.
- apply(Yd74 input ctxt s0 k dispatch en last rv nib a D(reached_trans _ _ _ _ _ _ Sys Active)Site High Order Nib);[change(w2n hp<=scratchStart)in Hi;lia|exact Run].
Qed.
Import QFo QbC.
Theorem Yd7F input ctxt s0 k sys dispatch st last lower bs pl rows n bo arr tx log builder msg fence first(owns:word 64->N->Prop)(Cover:forall b l,YS bs pl rows n bo arr tx log builder fence first b l ->owns b l)target rv:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in reached QG.entry_call start(Yh guestFn_process_unchecked_system_transaction)sys ->reached(Yh guestFn_process_unchecked_system_transaction)sys YaL dispatch ->reached YaL dispatch block_lookup_tail st ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->YaV st bs tx msg fence first owns ->w2n YG<=w2n bs ->Ya st(strlit "addr")target ->w2n target+20<=dimword 64 -> (forall a,YcJ target 20 a ->exists b len,owns b len/\YA b len a) ->evaluate(block_lookup_tail,st)=(Some(panSem.Return rv),last) ->lower<=clock(snd(evaluate(Yh guestFn_process_unchecked_system_transaction,sys))) ->YaV last bs tx msg fence first owns/\ (forall a,Ylg dispatch msg a ->memory last a=memory st a) /\ (forall a,YOp start bs a ->memory last a=memory st a).
Proof.
intros D start Sys EntryD LocalSite U P G Floor Addr Fit Query Run Time.
pose proof(reached_trans _ _ _ _ _ _ EntryD LocalSite)as Site.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YQ guestAst _ s0 D)]).
pose proof(path_mapped _ _ _ _ M(reached_trans _ _ _ _ _ _ Sys Site))as Ms.
destruct(Yqj _ _ st last target rv LocalSite(proj1 Ms)Addr Run)as[Eq|(en&fin&before&done_&v&AtMark&Entry&Key&Mark&Next&_&AtW&Read&Exit)].
- split;[|split;intros a _;change(memory(Yl last)a=memory st a);now rewrite Eq].
change(YaV(Yl last)bs tx msg fence first owns);rewrite Eq;exact G.
- assert(MarkG:YaV en bs tx msg fence first owns)by(change(YaV(Yl en)bs tx msg fence first owns);rewrite Entry;exact G).
assert(Me:mapped en)by(change(mapped(Yl en));rewrite Entry;exact Ms).
destruct(Yd3S en fin bs pl rows n bo arr tx log builder msg fence first owns Cover target v Me MarkG Fit Query Key Mark)as(Fin&Kept).
assert(Gw:YaV before bs tx msg fence first owns)by(change(YaV(Yl before)bs tx msg fence first owns);rewrite Next;exact Fin).
pose proof(reached_trans _ _ _ _ _ _ EntryD AtW)as SysW;pose proof(YaP _ _ _ _ SysW)as End;rewrite Read in End;cbn[snd]in End.
pose proof(Yd6f input ctxt s0 k sys before done_ lower bs pl rows n bo arr tx log builder msg fence first owns Cover rv D Sys SysW U P Gw Floor Read ltac:(lia))as Gt.
split;[change(YaV(Yl last)bs tx msg fence first owns);rewrite Exit;exact Gt|].
assert(Chain:forall a,YIp owns a ->memory done_ a=memory before a ->memory last a=memory st a).
{ intros a Owned W.
change(memory(Yl last)a=memory st a);rewrite Exit;change(memory done_ a=memory st a);rewrite W.
change(memory(Yl before)a=memory st a);rewrite Next;change(memory fin a=memory st a).
rewrite(Kept a Owned);change(memory(Yl en)a=memory st a);now rewrite Entry. }
split.
+intros a Obs;apply Chain.
*exact(proj1(message_external_region en bs tx msg fence first owns a MarkG(Cover _ _(or_intror(conj eq_refl eq_refl))) (YTV _ _ _ Obs))).
*exact(Yd7E input ctxt s0 k sys dispatch before done_ lower bs tx msg fence first owns rv a D Sys EntryD AtW U P Gw Floor Obs Read ltac:(lia)).
+intros a Older;apply Chain.
*left;exists(n2w 88),(w2n bs+80-88);split.
-- apply Cover;left;left;unfold Ybz;right;right;right;right;right;auto.
-- unfold YA;change(w2n(n2w 88:word 64))with 88.
pose proof(Yd78 _ _ _ Older);pose proof(proj1(proj2 Older));lia.
*pose proof Gw as(hp&old&fresh&warm&Hp&_&Max&BsFit&TxFit&Fence&Message&Header&_).
exact(Yd79 input ctxt s0 k sys before done_ lower hp bs a rv D Sys SysW U P Hp Max ltac:(lia)Older Read ltac:(lia)).
Qed.
Theorem Yd7G input ctxt s0 k sys dispatch st last lower bs pl rows n bo arr tx log builder msg fence first(owns:word 64->N->Prop)(Cover:forall b l,YS bs pl rows n bo arr tx log builder fence first b l ->owns b l)target rv:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in reached QG.entry_call start(Yh guestFn_process_unchecked_system_transaction)sys ->reached(Yh guestFn_process_unchecked_system_transaction)sys YaL dispatch ->reached YaL dispatch block_lookup_tail st ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->YaV st bs tx msg fence first owns ->w2n YG<=w2n bs ->Ya st(strlit "addr")target ->w2n target+20<=dimword 64 -> (forall a,YcJ target 20 a ->exists b len,owns b len/\YA b len a) ->evaluate(block_lookup_tail,st)=(Some(panSem.Return rv),last) ->lower<=clock(snd(evaluate(Yh guestFn_process_unchecked_system_transaction,sys))) ->YaV last bs tx msg fence first owns/\forall a,Ylg dispatch msg a ->memory last a=memory st a.
Proof.
intros D start Sys At Visit U P Group Floor Addr Fit Query Run Time.
destruct(Yd7F input ctxt s0 k sys dispatch st last lower bs pl rows n bo arr tx log builder msg fence first owns Cover target rv D Sys At Visit U P Group Floor Addr Fit Query Run Time)as(Post&Keep&_).
exact(conj Post Keep).
Qed.
End QZf.
Module QacU.
Import Base Classical.
Import words.
Import finite_map.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QT QU Qab QaN QJ QN Qez QaD Qo4 QjD QQ.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import asm.
Import QaRO Qfl QhD Qad QDe QaS Qae.
Local Abbreviation ext:=(Yh guestFn_ext_code_of).
Local Abbreviation opt:=(Yh guestFn_get_account_optional).
Local Abbreviation codebody:=(Yh guestFn_get_code).
Local Abbreviation opttail:=(YnA opt).
Import QaYD QaYE QMd.
Local Opaque guestAst Yi YbVk.
Import QaYF.
Definition Yd7H {F} root(start result lookup:state 64 F):=exists get final acc args ls value,reached root start(Yh guestFn_get_account)get/\evaluate(Yh guestFn_get_account,get)=(Some(panSem.Return acc),final) /\ extra.OPT_MMAP(eval get)[Var Local(strlit "addr")]=Some args/\lookup_code Yi(strlit "get_account_optional")args=Some(Yh guestFn_get_account_optional,(ls,One)) /\ evaluate(Yh guestFn_get_account_optional,set_locals ls(dec_clock get))=(Some(panSem.Return value),result) /\Yl lookup=Yl final.
Lemma Yd7I {F} root(start ex ef:state 64 F)target ev:reached root start ext ex ->code ex=Yi ->Ya ex(strlit "addr")target ->evaluate(ext,ex)=(Some(panSem.Return ev),ef) ->exists mark after result val lookup codefin cv,Ya mark(strlit "addr")target/\Yl mark=Yl ex/\ evaluate(Yd5 8 "addr",mark)=(None,after) /\reached root start opttail after/\ evaluate(opttail,after)=(Some(panSem.Return val),result) /\ reached root start codebody lookup/\evaluate(codebody,lookup)=(Some(panSem.Return cv),codefin) /\ Ya lookup(strlit "addr")target/\Yl ef=Yl codefin/\Yd7H root start result lookup/\ (forall low,mapped ex ->YaK low(globals ex) ->YaK low(globals lookup)) /\ (forall hp limit bs tab,mapped ex ->Yn result hp ->w2n hp<=w2n Yy ->w2n limit<=w2n hp ->YFP result limit bs tab ->exists next,Yn lookup next/\w2n hp<=w2n next<=w2n Yy/\YFP lookup limit bs tab) /\ (forall hp,mapped ex ->Yn result hp ->w2n hp<=w2n Yy ->exists next,Yn lookup next/\w2n hp<=w2n next<=w2n Yy/\FLOOKUP(globals lookup)(strlit "ts")=FLOOKUP(globals result)(strlit "ts") /\memaddrs lookup=memaddrs result/\be lookup=be result/\(forall a,w2n a+8<=w2n hp ->memory lookup a=memory result a)) /\ forall hp owner tab stop,mapped ex ->Yn ex hp ->w2n hp<=w2n Yy ->w2n owner+48<=w2n hp ->w2n tab+88<=w2n hp ->Yto result owner tab stop ->Yto lookup owner tab stop.
Proof.
intros At C Addr Run.
change(evaluate(DecCall(strlit "a")One(strlit "get_account")[Var Local(strlit "addr")](local_tail ext),ex)=(Some(panSem.Return ev),ef))in Run.
destruct(YLm _ _ _ _ _ _ _ _ _ _ At Run)as(vs&pc&ls&rt&acc&endget&endext&A&L&GetAt&Get&Post&Tail&ExtExit).
cbn[extra.OPT_MMAP eval]in A;rewrite Addr in A;injection A as<-.
assert(Fn:FLOOKUP Yi(strlit "get_account")=Some([(strlit "addr",One)],(Yh guestFn_get_account,One)))by(vm_compute;reflexivity).
pose proof L as FirstLookup;rewrite C in FirstLookup.
unfold lookup_code in L;rewrite C,Fn in L;destruct(_&&_)%bool in L;[injection L as<- <- <-|discriminate L].
lazymatch type of Get with evaluate(_,?st)=_=>set(get:=st)in*end.
assert(B:Ya get(strlit "addr")target)by reflexivity.
change(evaluate(DecCall(strlit "a")One(strlit "get_account_optional")[Var Local(strlit "addr")](local_tail(Yh guestFn_get_account)),get)=(Some(panSem.Return acc),endget))in Get.
destruct(YLm _ _ _ _ _ _ _ _ _ _ GetAt Get)as(args&pc&ls&rt&v&z&last&Args&Lk&OptAt&Body&_).
assert(Original:extra.OPT_MMAP(eval get)[Var Local(strlit "addr")]=Some args)by exact Args.
change(lookup_code(code ex)(strlit "get_account_optional")args=Some(pc,(ls,rt)))in Lk;rewrite C in Lk;pose proof Lk as Lookup.
cbn[extra.OPT_MMAP eval]in Args;rewrite B in Args;injection Args as<-.
assert(Decl:FLOOKUP Yi(strlit "get_account_optional")=Some([(strlit "addr",One)],(opt,One)))by(vm_compute;reflexivity).
unfold lookup_code in Lk;rewrite Decl in Lk;destruct(_&&_)%bool in Lk;[injection Lk as<- <- <-|discriminate Lk].
lazymatch type of Body with evaluate(_,?st)=_=>set(mark:=st)in*end.
change(evaluate(opt,mark)=(Some(panSem.Return v),z))in Body;change(reached root start opt mark)in OptAt.
pose proof Body as OptBody;rewrite(proj1 installed_account_marks)in Body,OptAt.
destruct(YaE(Yd5 8 "addr")_ _ _ _ eq_refl Body)as(after&Mark&OptTail).
lazymatch type of Tail with evaluate(_,?st)=_=>set(caller:=st)in*end.
assert(Ac:Ya caller(strlit "addr")target)by(unfold caller,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact Addr).
destruct(YLm _ _ _ _ _ _ _ _ _ _ Post Tail)as(actual&f&locs&sh&cv&fin&lastc&Ar&Look&CodeAt&Code&TailAt&TailEnd&TailExit).
assert(Cc:code caller=Yi)by(change(code endget=Yi);rewrite(evaluate_code_invariant _ _ _ _ Get);exact C).
assert(Fc:FLOOKUP Yi(strlit "get_code")=Some([(strlit "code_hash",One);(strlit "addr",One)],(codebody,Comb[One;One])))by(vm_compute;reflexivity).
lazymatch type of Ar with extra.OPT_MMAP _ ?es=_=>change(extra.OPT_MMAP(eval caller)es=Some actual)in Ar end.
cbn[extra.OPT_MMAP]in Ar;destruct(eval caller(panLang.Load One(panLang.Op asm.Add[Var Local(strlit "a");panLang.Const(n2w 48)])))as[h|]eqn:Hash in Ar;[|discriminate Ar].
change(eval caller(Var Local(strlit "addr")))with(FLOOKUP(locals caller)(strlit "addr"))in Ar;rewrite Ac in Ar;injection Ar as<-.
unfold lookup_code in Look;rewrite Cc,Fc in Look;destruct(_&&_)%bool in Look;[injection Look as<- <- <-|discriminate Look].
lazymatch type of Code with evaluate(_,?en)=_=>exists mark,after,z,v,en,fin,cv end.
split;[reflexivity|split;[reflexivity|split;[exact Mark|split;[eapply reached_child;[exact OptAt|apply seq_right_run;exact Mark]|split;[exact OptTail|split;[exact CodeAt|split;[exact Code|split;[reflexivity|]]]]]]]].
split.
{ rewrite ExtExit,TailExit,(Yj6 _ _ _ _ TailEnd);reflexivity. }
split.
{ exists get,endget,acc,[ValWord target];eexists;exists v;split;[exact GetAt|split;[exact Get|split;[exact Original|split;[exact Lookup|split;[exact OptBody|reflexivity]]]]]. }
split.
{ intros low M Floor;exact(YbVl low(strlit "get_account")account_heap_checked _ _ _ _ FirstLookup(dec_clock ex)endget acc M Floor Get). }
split.
{ intros hp limit bs tab M H Hi Bound Layout.
destruct(YctN get endget acc M Get)as(ys&lx&vx&zx&Ay&Ly&Gy&Carry).
change(extra.OPT_MMAP(eval get)[Var Local(strlit "addr")]=Some ys)in Ay;rewrite Original in Ay;injection Ay as<-;rewrite Lookup in Ly;injection Ly as<-;change(evaluate(opt,mark)=(Some(panSem.Return vx),zx))in Gy;rewrite OptBody in Gy;injection Gy as<- <-.
exact(Carry hp limit bs tab H Hi Bound Layout). }
split.
{ intros hp M H Hi.
destruct(YctO get endget acc M Get)as(ys&lx&vx&zx&Ay&Ly&Gy&Carry).
change(extra.OPT_MMAP(eval get)[Var Local(strlit "addr")]=Some ys)in Ay;rewrite Original in Ay;injection Ay as<-;rewrite Lookup in Ly;injection Ly as<-;change(evaluate(opt,mark)=(Some(panSem.Return vx),zx))in Gy;rewrite OptBody in Gy;injection Gy as<- <-.
exact(Carry hp H Hi). }
intros hp owner tab stop M H Fit O T Row.
destruct(Ycab get endget hp acc M H Fit Get)as(ys&lx&vx&zx&Ay&Ly&Gy&Carry).
rewrite Original in Ay;injection Ay as<-;rewrite Lookup in Ly;injection Ly as<-;change(evaluate(opt,mark)=(Some(panSem.Return vx),zx))in Gy;rewrite OptBody in Gy;injection Gy as<- <-.
exact(Carry owner tab stop O T Row).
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
Import QyQ.
Open Scope N_scope.
Import QZ QN QT.
Import FrameIterationWork Qer.
Import Qvv Qa6 Qa3 Qa5 QJ.
Import ProtectedGlobal.
Import QQ Qaj Qab.
Local Opaque evaluate.
Import QaI Qaf.
Import SourceSemantics.
Import Qak Qag Qcl QbD Qaq QaU QhK Qgk Qdu Qbf QcY Qao Qdj Qcc.
Import asm.
Import panLang.
Import Qhk.
Import Parameters.
Import SourceSemantics Parameters.
Import QOl QuA QWs QBT.
Definition Yd7J(p:prog 64):=match p with|If _(Seq(Call _ f _)_)Skip=>bool_decide(f=strlit "set_delegation")|_=>false end.
Example empty_depth_plan:Ye9(fun p=>Yl5 p||Yd7J p) (fun f=>bool_decide(f=strlit "prepare_dispatch"))Ya0=true.
Proof. vm_compute;reflexivity. Qed.
Lemma Yd7K {F}(en:state 64 F) (P:state 64 F->Prop)p: (forall s site,reached Ya0 en site s ->Yd1h site=false) ->Yd7J p=true ->Yea Ya0 en P p.
Proof.
intros Never Checked;unfold Yd7J in Checked;solve_mark_match Checked;apply bool_decide_spec in Checked;subst.
intros s r t At Prior Run Flow;rewrite evaluate_eqn in Run;cbn[evaluate_body]in Run.
match type of Run with context[eval s ?guard]=>destruct(eval s guard)as[[[w]| |]|]eqn:G end;try solve[injection Run as _<-;exact Prior].
destruct(negb(bool_decide(w=n2w 0)))eqn:Choice in Run.
- exfalso;lazymatch type of At with reached _ _(If ?g ?yes ?no)_=>pose proof(branch_run g yes no s w G)as Step end;rewrite Choice in Step;cbn in Step.
pose proof(reached_child _ _ _ _ _ _ At Step)as Arm.
lazymatch type of Arm with reached _ _(Seq ?a ?b) ?u=>pose proof(reached_child _ _ _ _ _ _ Arm(seq_left_run a b u))as Call end.
pose proof(Never _ _ Call)as Bad;discriminate Bad.
- rewrite evaluate_eqn in Run;injection Run as _<-;exact Prior.
Qed.
Theorem Yd7L {F}(en:state 64 F)ev msg te(P:state 64 F->Prop)r t: (forall s t,Yx t=Yx s ->P s ->P t) ->mapped en ->FLOOKUP(globals en)(strlit "ev")=Some(ValWord ev) ->YH ev ->Yd4 ev ->Yj en ev 112=panSem.Word msg ->w2n msg+176<=scratchStart ->Yj en msg 8=panSem.Word te ->Yj en te 152=panSem.Word(n2w 0) -> (forall entry,reached Ya0 en YaL entry ->FLOOKUP(globals entry)(strlit "ev")=Some(ValWord ev) ->Yj entry ev 112=panSem.Word msg ->P entry ->forall out fin,evaluate(YaL,entry)=(out,fin) ->Yah out ->P fin) ->evaluate(Ya0,en)=(r,t) ->Yah r ->P en ->P t.
Proof.
intros Same M Ev Fr Cells V Ext Link Zero Data Run Flow Init.
assert(De:memaddrs en(ev+n2w 112)%w)by(rewrite(proj2 M);apply(proj2 Cells);[lia|reflexivity]).
pose proof(fun s site=>Yd1n en s ev msg te site(proj1 M)Ev De V Link Zero)as Never.
assert(Auth:Ybob en(ev+n2w 112)%w depth_authorizations).
{ apply(Yboh en ev msg M Ev Cells V Ext(proj1 Fr)).
intros p s args b ls rt At Here;pose proof(Never _ _ At)as N.
destruct p;cbn[YN]in Here;try contradiction;destruct Here as[->_];discriminate N. }
assert(Keep:Yea Ya0 en P Ya0).
{ refine(Yzj _ _ P Same _ _ _ _ _ empty_depth_plan).
- intros p Q;apply orb_true_iff in Q as[Pure|Arm];[|exact(Yd7K en P p Never Arm)].
intros s out z At Prior E _;exact(Same _ _(YdA _(@YhD _)p Pure s z out(YJ _ _(proj1 M)_ _ At)E)Prior).
- intros site f args Q Here;apply bool_decide_spec in Q;subst f.
intros s b ls rt o z At Prior Enter E Good;pose proof Enter as(vs&Args&L&_).
assert(Fn:FLOOKUP Yi(strlit "prepare_dispatch")=Some([],(YaL,One)))by(vm_compute;reflexivity).
pose proof(Yak _ _ _ _ _ _ _ _ _(YJ _ _(proj1 M)_ _ At)Fn L)as ->.
assert(Root:reached Ya0 en YaL(set_locals ls(dec_clock s))).
{ eapply reached_child;[exact At|];destruct site;cbn[YN]in Here;try contradiction;destruct Here as[-> ->];first[apply(called_run _ _ _ _ _ _ _ Enter)|apply(bound_run _ _ _ _ _ _ _ _ _ Enter)]. }
pose proof(proj2(Yaj _ _(proj1 active_writer_table)_ en _ _(proj1 M)depth_keeps_active At))as G.
exact(Data _ Root(eq_trans G Ev) (Ybof en s ev msg site args(proj1 M)V Auth At Here)(Same s(set_locals ls(dec_clock s))eq_refl Prior)o z E Good). }
apply(Keep _ r _(reached_root _ _)Init Run);destruct r as[[| | | |v|tag ex|event]|];exact Flow||contradiction.
Qed.
End QacV.
Module QSk.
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
Import QG QT QN QJ Qaf Qac QQ Qah Qaw QbK QfQ Qai QBb Qfp Qjm QZ QbN QCX QU QaI QbJ.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import Qao QgE QaYd QaG Qab QaEq Qak Qdc QhK.
Lemma Yd7M {F}(start s:state 64 F):code start=Yi ->reached QG.entry_call start preparation s ->exists en z msg ret,reached QG.entry_call start YfJ en/\ Ya en(strlit "msg")msg/\Ya en(strlit "kind")(n2w 0) /\Ya s(strlit "msg")msg/\ evaluate(YfJ,en)=(Some(panSem.Return ret),z) /\Yl s=Yl z/\clock s=clock z.
Proof.
intros C R.
destruct preparation_origins as(_&B&D).
destruct checked_child_restore_parents as(_&_&_&_&_&_&_&_&A).
destruct(YkQ _ _ _ _ _ A C R eq_refl)as(u&Ready&Step).
unfold QbN.after_open_site in Step;inversion Step;subst.
destruct(YkQ _ _ _ _ _ B C Ready eq_refl)as(v&Skip&Next);unfold YPI in Next;inversion Next;subst.
match goal with E:evaluate(panLang.Skip,_)=(None,_) |- _=>rewrite evaluate_eqn in E;injection E as<- end.
destruct(YkQ _ _ _ _ _ D C Skip eq_refl)as(x&Open&Call).
pose proof(YJ _ _ C _ _ Open)as Cx;unfold root_open in Call;inversion Call;subst.
- exfalso;match goal with E:QJ.entry_call _ _ _ _ _ _|- _=>destruct E as(vs&_&L&_);assert(Fn:FLOOKUP Yi(strlit "frame_open")=Some([(strlit "msg",One);(strlit "kind",One)],(Yh guestFn_frame_open,One)))by(vm_compute;reflexivity);pose proof(Yak _ _ _ _ _ _ _ _ _ Cx Fn L)as Bad;discriminate Bad end.
- match goal with E:QJ.entry_call _ _ _ _ _ _|- _=>pose proof E as(vs&Args&L&_)end.
cbn[extra.OPT_MMAP eval loc]in Args;destruct(FLOOKUP(locals x)(strlit "msg"))as[msg|]eqn:Vmsg in Args;[injection Args as<-|discriminate Args].
assert(Fn:FLOOKUP Yi(strlit "frame_open")=Some([(strlit "msg",One);(strlit "kind",One)],(Yh guestFn_frame_open,One)))by(vm_compute;reflexivity).
unfold lookup_code in L;rewrite Cx,Fn in L;destruct(_&&_)%bool eqn:Shape in L;[injection L as EQ1 EQ2 EQ3;try subst|discriminate L].
apply andb_true_iff in Shape as(_&Rel);apply bool_decide_spec in Rel;inversion Rel as[|a v aa vv Sh Rest];subst;destruct(YfC msg(eq_sym Sh))as[m ->].
match goal with Run:evaluate(_,?en)=(Some(panSem.Return ?rv),?z) |- _=>exists en,z,m,rv end.
split;[eapply reached_child;[exact Open|eapply bound_run;eassumption]|].
split;[vm_compute;reflexivity|split;[vm_compute;reflexivity|split;[unfold Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact Vmsg|auto]]].
Qed.
Import Qjq Qcq Qbv.
Theorem Yd7N input ctxt s0 k s child lower:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in YC QG.entry_call start(lower+1) ->YB QG.entry_call start(lower+1) ->reached QG.entry_call start preparation s ->lower<=clock s ->YE s child ->exists en msg,reached QG.entry_call start YfJ en/\Ya en(strlit "msg")msg/\ Yj s child 112=panSem.Word msg/\w2n msg+176<=scratchStart/\ (forall a,w2n a<scratchStart ->memory s a=memory en a).
Proof.
intros D start U P At Time Active.
assert(C:code start=Yi)by exact(evaluate_decls_functions _ guestAst s0 D).
assert(M:mapped start)by(split;[exact C|exact(YQ guestAst _ s0 D)]).
assert(B:base_addr start=n2w sourceBase)by exact(Yab _ _ _ D).
destruct(Yd7M start s C At)as(en&z&msg&ret&Open&Msg&Kind&Arg&Run&End&Clock).
destruct(Ycuw start s lower M B U P At Time)as(m&Arg' &Ext);unfold Ya in Arg,Arg';rewrite Arg in Arg';injection Arg' as<-.
pose proof(path_mapped _ _ _ _ M Open)as Me;pose proof(YWU en z _ Run)as Tick.
destruct(Y5L start en(lower+1)M B U P Open ltac:(lia))as(hp&fp&sp& (Hp&Fp&Sp) &Lo&Hi&Floor&Order&Top&Ah&Af&As_).
pose proof(YeQ input ctxt s0 k QG.entry_call YfJ en(strlit "cur_cont")D Open ltac:(cbn;auto))as Cur.
destruct(YeQ input ctxt s0 k QG.entry_call YfJ en(strlit "ev")D Open ltac:(cbn;auto))as(parent&Ev).
assert(Gap:w2n msg+176<=w2n fp)by lia;assert(Room:w2n msg+176<=dimword 64)by(pose proof(w2n_lt fp);lia).
set(len:=Y8(memory en)msg 120);pose proof(Ybs en msg 120)as L;destruct(Yj en msg 40)as[g]eqn:G;destruct(Yj en msg 48)as[bank]eqn:Bank.
pose proof(YHr en z parent msg fp sp len _ Me Ev Msg Fp Sp Order(or_introl Gap)Room L Run)as Len.
destruct(YVa en z parent(n2w 0)msg fp sp len g bank _ Me Ev Cur Kind Msg Fp Sp Order(or_introl Gap)Room L Len G Bank Run)as(f&_&_&Ef&_&Field&_).
pose proof(YeQ input ctxt s0 k QG.entry_call YfJ en(strlit "evm_empty")D Open ltac:(cbn;auto))as Empty.
destruct(YWT en z parent(n2w 0)msg hp fp sp ret Me Empty(conj Hp(conj Fp Sp)) (conj Lo(conj Hi(conj Floor(conj Order(conj Top(conj Ah(conj Af As_))))))) (or_introl Gap)Room Len Ev Cur Kind Msg Run)as(_&Keep&_).
unfold YE in Active;rewrite(f_equal(@globals _ _)End:globals s=globals z),Ef in Active;injection Active as<-.
exists en,msg;split;[exact Open|split;[exact Msg|]].
rewrite(f_equal(@memory _ _)End:memory s=memory z);split;[unfold Yj;now rewrite(f_equal(@memory _ _)End:memory s=memory z)|auto].
Qed.
Theorem Yd7O input ctxt s0 k s child lower:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in YC QG.entry_call start(lower+1) ->YB QG.entry_call start(lower+1) ->reached QG.entry_call start preparation s ->lower<=clock s ->YE s child ->exists msg,Yj s child 112=panSem.Word msg/\w2n msg+176<=scratchStart.
Proof.
intros D start U P At Time Active.
destruct(Yd7N input ctxt s0 k s child lower D U P At Time Active)as(en&msg&_&_&V&Ext&_).
exists msg;auto.
Qed.
End QSk.
Module QacW.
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
Import QT QN QU QQ QdP.
Import asm.
Import panLang.
Open Scope N_scope.
Import Qp5 Qa1 Qax Qa6 QlW.
Local Opaque evaluate.
Import QZ Qaa Qas QjF QfC.
Import alignment.
Local Opaque Yi.
Import Qao.
Import Qc1 QQ QGW Qcc Qax QaZi Qa9u.
Theorem Yd7P {F} (s t:state 64 F)parent kind msg ret:mapped s ->Y7 s ->w2n msg+176<=scratchStart ->FLOOKUP(globals s) (strlit "ev")=Some(ValWord parent) ->Yq0 s ->Ya s(strlit "kind")kind ->Ya s(strlit "msg")msg ->evaluate(Yh guestFn_frame_open,s)=(Some(panSem.Return ret),t) ->exists child rec,ret=ValWord child/\ FLOOKUP(globals t)(strlit "ev")=Some(ValWord child) /\ FLOOKUP(globals t)(strlit "cur_cont")=Some(ValWord rec) /\ w2n rec+104<=w2n child/\ Yd4 child/\Yj t child 112=panSem.Word msg/\scratchStart<=w2n rec/\(rec+n2w 16)%w<>(msg+n2w 48)%w.
Proof.
intros Map Arenas Range Ev Cont K Msg E.
destruct(YaXc s t parent kind msg ret Ev Cont K Msg E)as(active&rec&prev&Ret&Global&_).
destruct(returned_decl _ _ _ _ _ _ _ E)as(pv&last&Read&Body& ->).
change(FLOOKUP(globals s) (strlit "ev")=Some pv)in Read;rewrite Ev in Read;injection Read as<-.
destruct(Ybd _ _ _ _ _ _ _ _ Body)as(vs&pc&ls&sh&val&u&z&Args&Lookup&New&Tail& ->).
assert(Arg:vs=[ValWord msg]).
{ cbn[extra.OPT_MMAP eval set_var set_locals locals]in Args;rewrite FLOOKUP_UPDATE in Args;cbn in Args;rewrite Msg in Args;injection Args as<-;reflexivity. }
subst vs.
assert(Fn:FLOOKUP Yi(strlit "frame_new")=Some([(strlit "msg",One)],(Yh guestFn_frame_new,One)))by(vm_compute;reflexivity).
unfold lookup_code in Lookup;cbn[set_var set_locals code]in Lookup;rewrite(proj1 Map),Fn in Lookup;destruct(_&&_)%bool in Lookup;[injection Lookup as<- <- <-|discriminate Lookup].
lazymatch type of New with evaluate(_,?st)=_=>set(entry:=st)in New end.
destruct(Ycyo entry u msg val Map eq_refl New)as(child& -> &Arena&Cells&Field).
lazymatch type of Tail with evaluate(_,?st)=_=>set(v:=st)in Tail end.
assert(Ch:Ya v(strlit "child")child)by(unfold v,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity).
pose proof(Y0h _ _ checked_open_return v z child ret Ch Tail)as Result.
rewrite Result in Ret;injection Ret as<-.
assert(Cv:code v=Yi)by exact(eq_trans(evaluate_code_invariant _ _ _ _ New) (proj1 Map)).
assert(Av:Y7 v)by exact(YbQq entry u _ Map Arenas New Logic.I).
destruct(YbQr v z child parent kind msg ret Cv Av Arena(YaXa _ _ _ _(Cont:Yq0 entry)New))as(ptr&Cur&Floor);try exact Ch;try exact Tail;try solve[unfold v,Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;assumption||reflexivity].
destruct(Ycyp s _ parent kind msg ret Map Ev Cont K Msg E)as(actual&record&Eq&Act&Active&Gap&Geom&Stored).
rewrite Result in Eq;injection Eq as<-;change(FLOOKUP(globals z)(strlit "cur_cont")=Some(ValWord record))in Active;rewrite Cur in Active;injection Active as<-.
exists child,ptr;split;[exact Result|split;[exact Act|split;[exact Cur|split;[exact Gap|split;[exact Geom|split;[exact Stored|]]]]]].
split;[exact Floor|].
intro Eq;apply(f_equal w2n)in Eq;rewrite !Yo in Eq by(unfold scratchStart in Range,Floor;pose proof(proj1 Geom);change(dimword 64)with 18446744073709551616 in*;lia);lia.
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
Import QyQ.
Open Scope N_scope.
Import QT QU.
Import FrameIterationWork Qer.
Import Qvv Qa6 Qa3 Qa5 QJ.
Import ProtectedGlobal.
Import QQ Qab QbK.
Local Opaque evaluate.
Import QaI QG.
Import SourceSemantics.
Import Qah QbK QhK Qac Qdu Qao.
Import asm.
Import panLang.
Import Parameters.
Import QbK Qah Qaw.
Import SourceSemantics Parameters.
Import QaMx.
Import QyQ Qvv Qa6 Qa3 Qa5 QJ.
Import ProtectedGlobal.
Import QQ Qah QbK QhK Qac QFK Qxe QZE QWs Qai Qfx QaP QaN QCX QBb QSk QaYd QacW.
Theorem Yd7Q input ctxt s0 k lower s:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in YC QG.entry_call start(lower+1) ->YB QG.entry_call start(lower+1) ->reached QG.entry_call start preparation s ->lower<=clock s ->exists rec,FLOOKUP(globals s)(strlit "cur_cont")=Some(ValWord rec) /\scratchStart<=w2n rec.
Proof.
intros D start U P Site Time.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YQ guestAst _ s0 D)]).
pose proof(Yab _ _ _ D)as B.
destruct(Yd7M start s(proj1 M)Site)as(op&z&msg&ret&Open&Arg&K&Msg&Run&End&Clock).
destruct(Ycuw start s lower M B U P Site Time)as(m&W&Ext);unfold Ya in W,Msg;rewrite Msg in W;injection W as<-.
pose proof(YWU op z ret Run)as Tick;pose proof(Y5L start op(lower+1)M B U P Open ltac:(lia))as Arena.
pose proof(YeQ input ctxt s0 k QG.entry_call YfJ op(strlit "cur_cont")D Open ltac:(cbn;auto))as Cur.
destruct(YeQ input ctxt s0 k QG.entry_call YfJ op(strlit "ev")D Open ltac:(cbn;auto))as(parent&Ev).
destruct(Yd7P op z parent(n2w 0)msg ret(path_mapped _ _ _ _ M Open)Arena Ext Ev Cur K Arg Run)as(ch&rec&_&_&R&_&_&_&Low&_).
exists rec;rewrite(f_equal(@globals _ _)End:globals s=globals z);auto.
Qed.
End QacX.
Module QacY.
Import Base.
Import panLang.
Import panSem panProps.
Import Qbo QdM QJ QbD Qaj.
Open Scope N_scope.
Theorem Yd7R {F}(root:prog 64)(start:state 64 F) (P:state 64 F->Prop)g b: (forall s t,Yx t=Yx s ->P s ->P t) ->ordinary_with_bytes b=true ->Yea root start P b ->forall s q t,reached root start(While g b)s ->P s ->reached(While g b)s q t ->exists head,reached root start(While g b)head/\P head/\ ((q=While g b/\t=head) \/ (reached root start b(dec_clock head) /\P(dec_clock head) /\reached b(dec_clock head)q t)).
Proof.
intros Same Ordinary Body s;remember(clock s)as fuel;revert s Heqfuel.
induction fuel as[fuel IH]using(well_founded_induction N.lt_wf_0).
intros s ->q t Head Live At.
destruct(Ya4 _ _ _ _ At)as[(<- & <-)|(body&u&Edge&Within)].
- exists s;repeat first[assumption|reflexivity|left|split].
- inversion Edge;subst.
+exists s;split;[exact Head|split;[exact Live|right]].
exact(conj(reached_child _ _ _ _ _ _ Head Edge) (conj(Same s(dec_clock s)eq_refl Live)Within)).
+assert(StepBody:reached root start b(dec_clock s)).
{ eapply reached_child;[exact Head|eapply while_body_run;eassumption]. }
assert(Initial:P(dec_clock s))by exact(Same s(dec_clock s)eq_refl Live).
assert(Iteration:evaluate(b,dec_clock s)=(None,u)).
{ match goal with Run:evaluate(b,dec_clock s)=(?result,u),Next:?result=None \/?result=Some Continue|-_=>pose proof(YfQ b Ordinary _ _ _ Run)as Outcome;destruct Next as[-> | ->];[exact Run|contradiction]end. }
assert(Decrease:clock u<clock s).
{ pose proof(evaluate_clock _ _ _ _ Iteration)as Le;change(clock u<=clock s-1)in Le;lia. }
exact(IH(clock u)Decrease u eq_refl q t(reached_child _ _ _ _ _ _ Head Edge) (Body _ _ _ StepBody Initial Iteration Logic.I)Within).
Qed.
End QacY.
Module QacZ.
Import Base Classical.
Import words.
Import string.
Import finite_map.
Import mlstring.
Import panLang.
Import panSem.
Import Ast.
Import QN QJ Qaf Qav Qbo QbE QdM QbD QacY Qdu Qaj Qaq Qa4.
Section Prefix.
Variables(mark:prog 64->bool)(allow:funname->bool)(leaf:prog 64->bool)(callee:funname->bool).
Fixpoint reached_prefix_check(p:prog 64):bool:=if excludes_site mark allow p then true else match p with|Dec _ _ _ b=>reached_prefix_check b|Seq a b=>reached_prefix_check a&&reached_prefix_check b&&(excludes_site mark allow b||Ye9 leaf callee a) |If _ a b=>reached_prefix_check a&&reached_prefix_check b|While _ b=>reached_prefix_check b&&ordinary_with_bytes b&&Ye9 leaf callee b|DecCall _ _ f _ b=>allow f&&(excludes_site mark allow b||callee f) &&reached_prefix_check b|Call(Some(_,None))f _=>allow f|_=>false end.
Context {F:Type}(root:prog 64)(start:state 64 F)(P:state 64 F->Prop).
Hypothesis same:forall s t,Yx t=Yx s ->P s ->P t.
Hypothesis leaves:forall p,leaf p=true ->Yea root start P p.
Hypothesis calls:forall p f args,callee f=true ->YN p f args ->YcQ root start P p f args.
Hypothesis closed:forallb(YaG mark allow)(functions guestAst)=true.
Theorem reached_prefix_sound p:reached_prefix_check p=true ->forall s q t,code s=Yi ->reached root start p s ->P s ->reached p s q t ->mark q=true ->P t.
Proof.
induction p;intros Check st site fin C Root Init At Mark;cbn[reached_prefix_check]in Check;match type of Check with context[if ?test then _ else _]=>destruct test eqn:Safe end;try solve[pose proof(YaS mark allow closed _ _ _ _ C Safe At);congruence];try discriminate Check;destruct(Ya4 _ _ _ _ At)as[(_& ->)|(x&u&Edge&Tail)];try exact Init;pose proof(YfB _ _ _ _ C Edge)as Cu;pose proof(reached_child _ _ _ _ _ _ Root Edge)as Next;repeat rewrite andb_true_iff in Check.
- inversion Edge;subst;eapply IHp;[exact Check|exact Cu|exact Next|exact(same st(set_var m val st)eq_refl Init)|exact Tail|exact Mark].
- destruct Check as((L&R) &Prefix);inversion Edge;subst.
+eapply IHp1;eassumption.
+eapply IHp2;[exact R|exact Cu|exact Next| |exact Tail|exact Mark].
apply orb_true_iff in Prefix as[Bad|Good];[pose proof(YaS mark allow closed _ _ _ _ Cu Bad Tail);congruence|].
eapply(Yzj root start P same leaf callee leaves calls _ Good);[eapply reached_child;[exact Root|apply seq_left_run]|exact Init|eassumption|exact Logic.I].
- destruct Check as(L&R);inversion Edge;subst;match type of Tail with reached(if ?g then _ else _)_ _ _=>destruct g end;[eapply IHp1|eapply IHp2];eassumption.
- destruct Check as((Prefix&Ordinary) &Body).
destruct(Yd7R root start P e p same Ordinary(Yzj root start P same leaf callee leaves calls _ Body)st site fin Root Init At)as(head&AtHead&Live& [(_& ->)|(BodyAt&BodyLive&InBody)]).
+exact Live.
+assert(StartCode:code start=Yi)by(rewrite<-(Ymf _ _ _ _ Root);exact C).
exact(IHp Prefix _ _ _(YJ _ _ StartCode _ _ BodyAt)BodyAt BodyLive InBody Mark).
- destruct o as[[dst[handler|]]|];try discriminate Check;inversion Edge;subst.
match goal with E:QJ.entry_call _ _ _ _ _ _|- _=>pose proof(YeL mark allow closed _ _ _ _ _ _ C E Check)as Off end.
pose proof(YaS mark allow closed _ _ _ _ Cu Off Tail);congruence.
- destruct Check as((Allowed&Effect) &Rest);inversion Edge;subst.
+match goal with E:QJ.entry_call _ _ _ _ _ _|- _=>pose proof(YeL mark allow closed _ _ _ _ _ _ C E Allowed)as Off end.
pose proof(YaS mark allow closed _ _ _ _ Cu Off Tail);congruence.
+apply orb_true_iff in Effect as[Excluded|Paid].
{ pose proof(YaS mark allow closed _ _ _ _ Cu Excluded Tail);congruence. }
eapply IHp;[exact Rest|exact Cu|exact Next| |exact Tail|exact Mark].
lazymatch goal with E:QJ.entry_call _ _ _ _ _ _,B:evaluate(_,_)=(Some(panSem.Return _),?z) |- _=>lazymatch goal with|-P ?endp=>apply(same z endp eq_refl)end;eapply(calls(DecCall m(shape_of val)m0 l x)m0 l Paid(conj eq_refl eq_refl));[exact Root|exact Init|exact E|exact B|exact Logic.I]end.
Qed.
End Prefix.
End QacZ.
Module Qaca.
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
Import QyQ.
Open Scope N_scope.
Import QT.
Import FrameIterationWork Qer.
Import Qvv Qa6 Qa3 Qa5 QJ.
Import ProtectedGlobal.
Import Qab.
Local Opaque evaluate.
Import QaI.
Import SourceSemantics.
Import QhK Qdu Qao.
Import asm.
Import panLang.
Import Parameters.
Import SourceSemantics Parameters.
Import QFK Qxe QWs QaP QacZ.
Definition Yd7S:=List.map strlit["get_pre_state_account";"is_account_alive";"ext_code_of"].
End Qaca.
Module Qacb.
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
Import QyQ.
Open Scope N_scope.
Import QN QT.
Import FrameIterationWork Qer.
Import Qvv Qa6 Qa3 Qa5 QJ.
Import ProtectedGlobal.
Import Qab.
Local Opaque evaluate.
Import QaI.
Import SourceSemantics.
Import QhK Qgk Qdu Qao Qk5 Qav.
Import asm.
Import panLang.
Import Parameters.
Import SourceSemantics Parameters.
Import QaMx.
Import QyQ Qvv Qa6 Qa3 Qa5 QJ.
Import ProtectedGlobal.
Import QhK Qav QFK Qxe QZE QWs Qfx QaP QaN QBb QaYa Qhl Qaca Qk5.
Definition Yd7T(p:prog 64):=match p with|Call _ f xs|DecCall _ _ f xs _=>bool_decide(f=strlit "htab_set")&&YcNc warm_addresses xs|_=>false end.
Definition Yd7U:=Eval vm_compute in grow_preparation 16 Yd7S.
Definition Yd7V(f:funname):=existsb(fun g=>bool_decide(f=g))Yd7U.
Definition Yd7W f:=Yd7V f&&match FLOOKUP Yi f with|Some(_,(p,_))=>Ye9 Yl5(call_frame_check Ycub Ycua 16 15)p|None=>false end.
Example prior_query_writers:forallb Yd7W Yd7S=true/\ forallb(YaG Yd7T Yd7V)(functions guestAst)=true.
Proof. vm_compute;split;reflexivity. Qed.
End Qacb.
Module Qacc.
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
Import QyQ.
Open Scope N_scope.
Import QN QT.
Import FrameIterationWork Qer.
Import Qvv Qa6 Qa3 Qa5 QJ.
Import ProtectedGlobal.
Import Qab.
Local Opaque evaluate.
Import QaI QG.
Import SourceSemantics.
Import Qco QbD Qaq QhK Qdu Qao.
Import asm.
Import panLang.
Import Qhk.
Import Parameters.
Import SourceSemantics Parameters.
Import QaMx.
Import QyQ Qvv Qa6 Qa3 Qa5 QJ.
Import ProtectedGlobal.
Import QhK Qhk QFK Qxe QZE QWs Qfx QaP QaN QBb QaYa Qhl Qacb.
Section Prewarm.
Context {F:Type}(en:state 64 F)(a:word 64)(initial:word_lab 64).
Hypothesis C:code en=Yi.
Hypothesis Spatial:forall site st leaf ys b l sh,reached YaL en site st ->YN site leaf ys ->Ycua leaf=true ->QJ.entry_call st leaf ys b l sh ->Yfs b(set_locals l(dec_clock st))a.
Hypothesis Semantic:forall site name ys,Ycub name=true ->YN site name ys ->Yd7T site=false ->YcQ YaL en(Ynj a initial)site name ys.
End Prewarm.
End Qacc.
Module Qacd.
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
Import QyQ.
Open Scope N_scope.
Import Qam QN QT.
Import FrameIterationWork Qer.
Import Qvv Qa6 Qa3 Qa5 QJ.
Import ProtectedGlobal.
Import Qab.
Local Opaque evaluate.
Import QaI QG.
Import SourceSemantics.
Import Qag Qcl Qco QhK Qdu Qao Qcc Qav.
Import asm.
Import panLang.
Import Parameters.
Import Qrd Qvy.
Import SourceSemantics Parameters.
Import QFK Qxe QWs QaP QacZ.
Lemma Yd7X {F}(s:state 64 F)f args b ls rt ev addr:code s=Yi ->FLOOKUP(globals s)(strlit "ev")=Some(ValWord ev) ->Yd4 ev ->(forall i,List.In i[64;72;184;192] ->addr<>(ev+n2w i)%w) ->YpT f=true ->QJ.entry_call s f args b ls rt ->Yfs b(set_locals ls(dec_clock s))addr.
Proof.
intros C Ev Cells Below Fee Enter;assert(Member:fee_member f=true)by(unfold fee_member;rewrite Fee;reflexivity).
pose proof(YeL YbRO fee_member fee_store_table s f args b ls rt C Enter Member)as Region.
assert(NoChange:keeps_key(strlit "ev")Ynd b=true).
{ apply(YBk _ _(proj1 active_writer_table)_ _ _ _ _ _ C Enter).
unfold YpT in Fee;apply Bool.orb_true_iff in Fee as[F1|F2];[apply bool_decide_spec in F1;subst f|apply bool_decide_spec in F2;subst f];vm_compute;reflexivity. }
set(en:=set_locals ls(dec_clock s))in*;split.
- intros a e q dst v At D V;pose proof(YaS _ _ fee_store_table _ en _ q C Region At)as Check.
change(negb(YbRN a e)=false)in Check;apply Bool.negb_false_iff in Check.
destruct(YbRP a e Check)as(i&I& -> &Sc);destruct(YaeD _ _ _ Sc V)as(w& ->).
pose proof(proj2(Yaj _ _(proj1 active_writer_table)_ en _ _ C NoChange At))as G.
rewrite(YdJ q _ ev i(eq_trans G Ev))in D;injection D as<-;split;[|exact Logic.I].
exact(Below i I).
- intros a e q dst At;pose proof(YaS _ _ fee_store_table _ en _ q C Region At)as Bad;discriminate Bad.
Qed.
End Qacd.
Module Qace.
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
Import QyQ.
Open Scope N_scope.
Import QN QT.
Import FrameIterationWork Qer.
Import Qvv Qa6 Qa3 Qa5 QJ.
Import ProtectedGlobal.
Import QQ Qab QbK.
Local Opaque evaluate.
Import QaI Qaf QG.
Import SourceSemantics.
Import Qah Qak Qbz Qaq QbK QhK Qdu Qao.
Import asm.
Import panLang.
Import Parameters.
Import QCS QbK Qah Qaw.
Import SourceSemantics Parameters.
Import QFK Qxe QWs QaP Qhl QaMp QeC Qte Qbl QhD.
Theorem Yd7Y input ctxt s0 k s t addr:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in reached QG.entry_call start YgK s ->scratchStart<=w2n addr ->evaluate(YgK,s)=(None,t) ->memory t addr=memory s addr.
Proof.
intros D start Root Floor Run.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YQ guestAst _ s0 D)]).
pose proof(YJ _ _(proj1 M)_ _ Root)as C.
destruct(Ydi s t(Some(strlit "a"))_ _ Run)as(p&l&sh&v&z&Enter&Body&Exit&_).
pose proof Enter as(args&Args&Look&Tick).
assert(Fn:FLOOKUP Yi(strlit "acct_empty")=Some([],(Yh guestFn_acct_empty,One)))by(vm_compute;reflexivity).
pose proof(Yak _ _ _ _ _ _ _ _ _ C Fn Look)as ->.
set(en:=set_locals l(dec_clock s))in*.
assert(At:reached QG.entry_call start(Yh guestFn_acct_empty)en)by(eapply reached_child;[exact Root|eapply called_run;exact Enter]).
destruct(YLm _ _ _ _ _ _ _ _ _ _ At Body)as(vs&b&ls&rt&val&mid&last&A&L&Re&Make&_&Tail&Close).
lazymatch type of A with extra.OPT_MMAP _ ?xs=_=>assert(Site:YN(Yh guestFn_acct_empty)(strlit "acct_new")xs)by(split;reflexivity)end.
lazymatch type of Site with YN _ _ ?xs=>assert(Entry:QJ.entry_call en(strlit "acct_new")xs b ls rt)end.
{ exists vs;split;[exact A|split;[exact L|eapply Yao7;exact Body]]. }
assert(G:Yil start(strlit "empty_trie_root"))by(change(Yil s0(strlit "empty_trie_root"));eapply(Y3t _ guestAst _ s0 false);[discriminate|exact D|vm_compute;reflexivity]).
pose proof(YboA start en _ _ b ls rt addr M(Yab _ _ _ D)G At Site Entry Floor)as Foot.
assert(Ce:code en=Yi)by exact C.
pose proof(YhB _(set_locals ls(dec_clock en))addr Ce Foot(_,_) (reached_root _ _) (Qbz.checked_callee _ _ _ _ _ _ Ce Entry)_ _ Make)as Keep.
change(memory(Yl t)addr=memory s addr);rewrite Exit,Close,(Yj6 _ _ _ _ Tail);exact Keep.
Qed.
End Qace.
Module QRe.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT.
Open Scope N_scope.
Local Opaque Yi guestAst evaluate.
Import Qdc QbB QaD Qte.
Import SourceSemantics Parameters.
Import Qaf QG QJ Qab Qace QhD.
Theorem Yd7Z input ctxt s0 k s t ret:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in reached QG.entry_call start(Yh guestFn_get_account)s ->evaluate(Yh guestFn_get_account,s)=(Some(panSem.Return ret),t) ->exists args ls result z,extra.OPT_MMAP(eval s)[loc "addr"]=Some args/\lookup_code Yi(strlit "get_account_optional")args=Some(Yh guestFn_get_account_optional,(ls,One)) /\ evaluate(Yh guestFn_get_account_optional,set_locals ls(dec_clock s))=(Some(panSem.Return result),z) /\ forall a,scratchStart<=w2n a ->memory t a=memory z a.
Proof.
intros D start Site Run.
assert(C:code start=Yi)by exact(evaluate_decls_functions _ guestAst s0 D).
pose proof(YJ _ _ C _ _ Site)as Cs;rewrite YwG in Site,Run.
destruct(YLm _ _ _ _ _ _ _ _ _ _ Site Run)as(args&pc&ls&rt&val&z&last&A&L&_&Get&Post&Tail&Final).
assert(Fn:FLOOKUP Yi(strlit "get_account_optional")=Some([(strlit "addr",One)],(Yh guestFn_get_account_optional,One)))by(vm_compute;reflexivity).
rewrite Cs in L;pose proof L as LL;unfold lookup_code in LL;rewrite Fn in LL;destruct(_&&_)%bool in LL;[injection LL as<- _<-|discriminate LL].
exists args,ls,val,z;split;[exact A|split;[exact L|split;[exact Get|]]];intros a High.
lazymatch type of Tail with evaluate(_,?st)=_=>set(b:=st)in*end.
destruct(YaE(If Yri YgK panLang.Skip)_ _ _ _ eq_refl Tail)as(u&Test&End).
change(memory(Yl t)a=memory z a);rewrite Final,(Yj6 _ _ _ _ End).
destruct(Yq3 _ _ _ _ Test)as[(flag&V&Nonzero&Call)| ->];[|reflexivity].
assert(Guard:reached QG.entry_call start(If Yri YgK panLang.Skip)b)by(eapply reached_child;[exact Post|apply seq_left_run]).
assert(Active:reached QG.entry_call start YgK b).
{ eapply reached_child;[exact Guard|];pose proof(branch_run Yri YgK panLang.Skip b flag V)as Choice.
destruct(bool_decide(flag=n2w 0))eqn:Z;[apply bool_decide_spec in Z;contradiction|exact Choice]. }
exact(Yd7Y input ctxt s0 k b u a D Active High Call).
Qed.
End QRe.
Module Qacf.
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
Import Qao Qbb Qa6 Qf1.
Import Parameters.
Local Opaque Yi.
Local Opaque Yi.
Import QaN Qva QG Qke.
Import QN QJ ProtectedGlobal.
Import string.
Open Scope N_scope.
Import Parameters.
Import QY.
Import alignment.
Import panLang.
Import QaCl QhK QbJ.
Import SourceSemantics.
Import Qc4 QaI.
Local Opaque guestAst Yi.
Import Qab QacU QRe.
Lemma Yd7a input ctxt s0 k root rootst result lookup addr:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in reached QG.entry_call start root rootst ->Yd7H root rootst result lookup ->scratchStart<=w2n addr ->memory lookup addr=memory result addr.
Proof.
intros D start Root(get&final&acc&args&ls&value&Visit&Get&Args&Lookup&Body&Frame)Floor.
destruct(Yd7Z input ctxt s0 k get final acc D(reached_trans _ _ _ _ _ _ Root Visit)Get)as(ys&ls' &v&z&A&L&E&High).
change(extra.OPT_MMAP(eval get)[Var Local(strlit "addr")]=Some ys)in A;rewrite Args in A;injection A as<-.
rewrite Lookup in L;injection L as<-;rewrite Body in E;injection E as<- <-.
change(memory(Yl lookup)addr=memory result addr);rewrite Frame;exact(High addr Floor).
Qed.
End Qacf.
Module Qacg.
Import Qat.
Import alignment.
Import QbC.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ QaN Qc4 ProtectedGlobal.
Open Scope N_scope.
Import Parameters.
Import QaX.
Import SourceSemantics.
Import QaT.
Local Opaque guestAst Yi.
Import lemmas.
Import QgU QbX Qab Qbh Qau Qfq Qa0 QdC Qd0 Qa7.
Lemma tx_row_compatible r:List.In r tx_rows ->YPK r.
Proof. cbn[tx_rows List.In];intros H;repeat destruct H as[<-|H];try contradiction;unfold YPK,Ylf;cbn[record_key_size record_stride];intuition(vm_compute;congruence). Qed.
Import QcJ QbS Qbh Qck.
Definition message_access_rows:=[Build_record_table 152 20 24 4;Build_record_table 160 52 56 4].
Import QaC Qdi.
Lemma Yo9 {F}(s:state 64 F)bs pl rows n bo arr tx log builder msg fence first owns: (forall b len,YS bs pl rows n bo arr tx log builder fence first b len ->owns b len) ->YaV s bs tx msg fence first owns ->Ya2 s bs pl rows n bo arr tx log builder.
Proof.
intros Cover(hp&old&fresh&warm&Hp&Al&Hi&BG&TG&MG&Top&End&Bs&Ts&Block&Tx&Warm&Group&Names&Bounds).
exists hp,old,fresh;split;[exact Hp|split;[exact Al|split;[exact Hi|split;[exact BG|split;[lia|split;[exact Bs|split;[exact Ts|split;[exact Block|split;[exact Tx|]]]]]]]]].
assert(RowIncluded:forall b len,YdC(Ybz bs pl rows n log bo arr builder tx)tx b len ->owns b len)by(intros b l O;apply Cover;now left).
split.
- rewrite map_app in Names;revert Names;generalize(map Yq warm);generalize(map Yq(old++fresh));intros xs ys;induction xs as[|a xs IH];intros Clean;[constructor|inversion Clean as[|? ? No Tail];subst;constructor;[intro I;apply No;apply in_or_app;now left|exact(IH Tail)]].
- split;[|intros b len O;exact(Bounds _ _(RowIncluded _ _ O))].
destruct(YcxM s hp owns((old++fresh)++warm) (old++fresh)ltac:(intros;apply in_or_app;now left)Group)as(Has&Separated).
split;[|exact Separated];intros r R;destruct(Has r R)as(Ready&Apart);split;[exact Ready|];intros b len c k O Seg;exact(Apart _ _ _ _(RowIncluded _ _ O)Seg).
Qed.
End Qacg.
Module Q5R.
Import Qat QP2 QaC Qai.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ QaN Qag Qc4 QU ProtectedGlobal.
Open Scope N_scope.
Import Parameters.
Import QQ QY Qgj QgK QaX QG.
Import SourceSemantics.
Import Qac Qah QaT QG.
Local Opaque guestAst Yi.
Import lemmas.
Import Qaw QU Qdh Qac QgU Qan Qgb Qag QbX Qab Qau Qce Qfq Qa7 Qct Qar.
Import alignment.
Import QbC.
Import alignment.
Import QUq QC7 Qa9 QQb Qce QA5 Qbl Qdi QZf QP2 QacU Qacf Qhk QFo QbC QDg Qacg.
Theorem Yd7b input ctxt s0 k sys dispatch ex ef target value lower bs pl rows n bo arr tx log builder msg fence first(owns:word 64->N->Prop)(Cover:forall b l,YS bs pl rows n bo arr tx log builder fence first b l ->owns b l):evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in reached QG.entry_call start(Yh guestFn_process_unchecked_system_transaction)sys ->reached(Yh guestFn_process_unchecked_system_transaction)sys YaL dispatch ->reached YaL dispatch(Yh guestFn_ext_code_of)ex ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->lower<=clock(snd(evaluate(Yh guestFn_process_unchecked_system_transaction,sys))) ->YaV ex bs tx msg fence first owns ->Yal bs tx ->w2n YG<=w2n bs ->Ya ex(strlit "addr")target ->w2n target+20<=dimword 64 -> (forall a,YcJ target 20 a ->exists b len,owns b len/\YA b len a) ->evaluate(Yh guestFn_ext_code_of,ex)=(Some(panSem.Return value),ef) ->YaV ef bs tx msg fence first owns/\ (forall a,Ylg dispatch msg a ->memory ef a=memory ex a) /\ (forall a,YOp start bs a ->memory ef a=memory ex a).
Proof.
intros D start Sys Active LocalSite U P Time G Order Floor Key Fit Query Run.
pose proof(reached_trans _ _ _ _ _ _ Active LocalSite)as Site.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YQ guestAst _ s0 D)]).
pose proof(path_mapped _ _ _ _ M(reached_trans _ _ _ _ _ _ Sys Site))as Me.
destruct(Yd7I _ _ ex ef target value(reached_root _ _) (proj1 Me)Key Run)as(mark&after&result&rv&lookup&codefin&cv&Addr&Entry&Mark&After&Tail&Visit&Code&CodeAddr&Exit&Matched&_&_&Memory&_).
assert(Gm:YaV mark bs tx msg fence first owns)by(change(YaV(Yl mark)bs tx msg fence first owns);rewrite Entry;exact G).
assert(Mm:mapped mark)by(change(mapped(Yl mark));rewrite Entry;exact Me).
set(row:=Build_record_table 8 20 24 32).
destruct(Yd3Q mark after bs pl rows n bo arr tx log builder msg fence first owns Cover row target "addr" Mm Gm(or_introl eq_refl)Addr Fit Query Mark)as(Ga&Wa).
assert(Ka:Ya after(strlit "addr")target)by(destruct(Ydi mark after None _ _ Mark)as(pc&l&sh&v&fin&En&Ev&Eq&Names);unfold Ya;rewrite Names;exact Addr).
pose proof(path_mapped _ _ _ _ Me After)as Ma.
set(protected:=fun a=>Ylg dispatch msg a \/YOp start bs a).
assert(Obs:forall a,protected a ->YIp owns a).
{ intros a[Dispatch|Older].
- exact(proj1(message_external_region ex bs tx msg fence first owns a G(Cover _ _(or_intror(conj eq_refl eq_refl))) (YTV _ _ _ Dispatch))).
- left;exists(n2w 88),(w2n bs+80-88);split.
+apply Cover;left;left;unfold Ybz;right;right;right;right;right;auto.
+unfold YA;change(w2n(n2w 88:word 64))with 88.
pose proof(Yd78 _ _ _ Older);pose proof(proj1(proj2 Older));lia. }
assert(Rpair:YaV result bs tx msg fence first owns/\forall a,protected a ->memory result a=memory after a).
{ destruct(YyX _ _ after result target rv After(proj1 Ma)Ka Tail)as[Hit|(m&z&last&v&A&Fm&W&Where&Read&Final)].
- split;[|intros a _;change(memory(Yl result)a=memory after a);now rewrite Hit].
change(YaV(Yl result)bs tx msg fence first owns);rewrite Hit;exact Ga.
- assert(G2:YaV m bs tx msg fence first owns)by(change(YaV(Yl m)bs tx msg fence first owns);rewrite Fm;exact Ga).
assert(M2:mapped m)by(change(mapped(Yl m));rewrite Fm;exact Ma).
destruct(Yd3Q m z bs pl rows n bo arr tx log builder msg fence first owns Cover row target "addr" M2 G2(or_introl eq_refl)A Fit Query W)as(G3&Wz).
assert(K3:Ya z(strlit "addr")target)by(destruct(Ydi m z None _ _ W)as(pc&l&sh&w&fin&En&Ev&Eq&Names);unfold Ya;rewrite Names;exact A).
destruct(Yd7F input ctxt s0 k sys dispatch z last lower bs pl rows n bo arr tx log builder msg fence first owns Cover target v D Sys Active(reached_trans _ _ _ _ _ _ LocalSite Where)U P G3 Floor K3 Fit Query Read Time)as(End&Wb&Earlier).
split;[change(YaV(Yl result)bs tx msg fence first owns);rewrite Final;exact End|].
intros a O;change(memory(Yl result)a=memory after a);rewrite Final;change(memory last a=memory after a).
assert(Preserved:memory last a=memory z a)by(destruct O as[Legacy|Old];[exact(Wb a Legacy)|exact(Earlier a Old)]).
rewrite Preserved,(Wz a(Obs a O)).
change(memory(Yl m)a=memory after a);now rewrite Fm. }
destruct Rpair as(Gr&Wr).
pose proof Gr as(hp&old&fresh&warm&H&Al&Hi&BsFit&TxFit&MsgBase&MsgTop&FirstBound&BG&_).
destruct(Memory hp Me H Hi)as(next&Hn&Span&Ts&Dom&Byte&Old).
pose proof(reached_trans _ _ _ _ _ _ Site Visit)as Lookup;pose proof(reached_trans _ _ _ _ _ _ Sys Lookup)as Root.
pose proof(YZX start lookup next M(Yab _ _ _ D)Root Hn)as An.
destruct(YmX input ctxt s0 k sys _ lookup D Sys Lookup)as(owner&BsL&Buf).
pose proof G as(h&o&f&warm0&_&_&_&_&_&_&_&_&B0&_).
assert(B:FLOOKUP(globals lookup)(strlit "bs")=FLOOKUP(globals ex)(strlit "bs"))by(exact(proj2(Yaj _ _(proj1 Qdh.block_pointer_after_init) (Yh guestFn_ext_code_of)ex _ lookup(proj1 Me)eq_refl Visit))).
rewrite B,B0 in BsL;injection BsL as<-.
assert(Gl:YaV lookup bs tx msg fence first owns).
{ apply(YIw result lookup bs tx msg fence first owns hp next);try assumption;now rewrite B,B0,BG. }
destruct(Yd6h lookup codefin bs pl rows n bo arr tx log builder msg fence first owns Cover cv(path_mapped _ _ _ _ M Root)Gl Buf(proj1 Order)(proj2 Order)Code)as(End&Wc).
pose proof(proj2(Yd5y lookup codefin bs pl rows n bo arr tx log builder cv(path_mapped _ _ _ _ M Root) (Yo9 lookup bs pl rows n bo arr tx log builder msg fence first owns Cover Gl)Buf(proj1 Order)(proj2 Order)Code))as CodeOlder.
split;[change(YaV(Yl ef)bs tx msg fence first owns);rewrite Exit;exact End|].
assert(Chain:forall a,protected a ->memory codefin a=memory lookup a ->memory lookup a=memory result a ->memory ef a=memory ex a).
{ intros a KeptWord CodeKeep Keep;change(memory(Yl ef)a=memory ex a);rewrite Exit;change(memory codefin a=memory ex a).
rewrite CodeKeep,Keep,(Wr a KeptWord),(Wa a(Obs a KeptWord));change(memory(Yl mark)a=memory ex a);now rewrite Entry. }
split.
- intros a O;apply Chain;[now left|exact(Wc a(YTV _ _ _ O))|].
destruct O as[(_&Limit)|(High&_)];[apply Old;lia|].
exact(Yd7a input ctxt s0 k(Yh guestFn_ext_code_of)ex result lookup a D(reached_trans _ _ _ _ _ _ Sys Site)Matched High).
- intros a Earlier;apply Chain;[now right| |].
+exact(CodeOlder a(Yd78 _ _ _ Earlier) (proj1(proj2 Earlier))).
+apply Old;pose proof(proj1(proj2 Earlier));lia.
Qed.
Theorem Yd7c input ctxt s0 k sys dispatch ex ef target value lower bs pl rows n bo arr tx log builder msg fence first(owns:word 64->N->Prop)(Cover:forall b l,YS bs pl rows n bo arr tx log builder fence first b l ->owns b l):evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in reached QG.entry_call start(Yh guestFn_process_unchecked_system_transaction)sys ->reached(Yh guestFn_process_unchecked_system_transaction)sys YaL dispatch ->reached YaL dispatch(Yh guestFn_ext_code_of)ex ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->lower<=clock(snd(evaluate(Yh guestFn_process_unchecked_system_transaction,sys))) ->YaV ex bs tx msg fence first owns ->Yal bs tx ->w2n YG<=w2n bs ->Ya ex(strlit "addr")target ->w2n target+20<=dimword 64 -> (forall a,YcJ target 20 a ->exists b len,owns b len/\YA b len a) ->evaluate(Yh guestFn_ext_code_of,ex)=(Some(panSem.Return value),ef) ->YaV ef bs tx msg fence first owns/\forall a,Ylg dispatch msg a ->memory ef a=memory ex a.
Proof.
intros D start Sys At Site U P Time Group Order Floor Key Fit Query Run.
destruct(Yd7b input ctxt s0 k sys dispatch ex ef target value lower bs pl rows n bo arr tx log builder msg fence first owns Cover D Sys At Site U P Time Group Order Floor Key Fit Query Run)as(Final&Keep&_).
exact(conj Final Keep).
Qed.
End Q5R.
Module Qach.
Import QaC Qai Qaa.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ Qaf QaN Qag Qc4 QU ProtectedGlobal.
Open Scope N_scope.
Import Parameters.
Import QQ QY Qgj QgK QaX QG.
Import SourceSemantics.
Import Qac Qah QaT QaK Qaa QG.
Local Opaque guestAst Yi.
Import lemmas.
Import QZ QU Qaa Qac QgU Qan Qag QbX Qab Qau Qfq Qa7 Qct Qar.
Import alignment.
Import QbA QcQ.
Import alignment.
Import Qa9 Qha Qhk Qaa QlZ Qcc Qao QkV QacS Q5R QZf Q7l QNP QDf QNC Q9A Qcl QEj Qoo Qkk.
Theorem Yd7d input ctxt s0 k sys en ended raised rv lower child bs pl rows n bo arr tx log builder msg fence first:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in reached QG.entry_call start(Yh guestFn_process_unchecked_system_transaction)sys ->reached(Yh guestFn_process_unchecked_system_transaction)sys YaL en ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->lower<=clock(snd(evaluate(Yh guestFn_process_unchecked_system_transaction,sys))) ->Yd4 child ->YH child ->Yao en child 112 msg ->Ydq en child msg ->Ygk en msg bs ->Yc7 en bs pl rows n bo arr tx log builder msg fence first ->Yal bs tx ->w2n YG<=w2n bs ->YgA en(child+n2w 168)%w ->evaluate(YaL,en)=(YdK raised rv,ended) ->Yc7 ended bs pl rows n bo arr tx log builder msg fence first.
Proof.
intros D start Sys Entry U P Time Cells Fr Link(tab&Ev&ChildSlot&MsgSlot)Inputs G Order Floor Ord Run.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YQ guestAst _ s0 D)]).
pose proof(path_mapped _ _ _ _ M(reached_trans _ _ _ _ _ _ Sys Entry))as Me.
destruct(YFg raised _ _ en ended child msg rv(reached_root _ _) (proj1 Me)Ev Link(YFI en msg bs Inputs)Run)as(site&last&target&Visit&Eq&Key&Target&Name&Final&Eval).
pose proof Inputs as(ptr&Low&High&Field&_);rewrite Field in Target;injection Target as<-.
pose proof(path_mapped _ _ _ _ Me Visit)as Ms.
assert(Fn:FLOOKUP(code site)(strlit "ext_code_of")=Some([(strlit "addr",One)],(Yh guestFn_ext_code_of,Comb[One;One])))by(rewrite(proj1 Ms);vm_compute;reflexivity).
change(evaluate(DecCall(strlit "rcode")(Comb[One;One])(strlit "ext_code_of")[Var Local(strlit "recipient")](local_tail YHn),site)=(YdK raised rv,last))in Eval.
destruct(YFJ raised YaL en site last _ _ _ _ _ _ _ ptr rv(proj1 Ms) (Yin(strlit "ext_code_of")eq_refl)Visit Fn Key Eval)as(ex&ef&val&post&end_post&AtEx&Arg&Frame&Call&Post&Tail&FramePost&Exit&Slot&Names).
assert(Gx:Yc7 ex bs pl rows n bo arr tx log builder msg fence first)by(change(Yc7(Yl ex)bs pl rows n bo arr tx log builder msg fence first);rewrite Frame,Eq;exact G).
pose proof G as(hp&old&fresh&warm&_&_&_&Bf&Tf&Mf&Top&Hfirst&_).
set(base:=YS bs pl rows n bo arr tx log builder fence first).
assert(Fit:w2n bs+80<=dimword 64)by(pose proof(w2n_lt tx);lia).
assert(Q:forall a,YcJ ptr 20 a ->exists b len,base b len/\YA b len a).
{ intros a Owned;destruct(Yyk bs pl rows n log bo arr builder tx ptr 20 ltac:(unfold sourceBase in Low;lia)ltac:(lia)Fit a Owned)as(b&len&Cover&Cell);exists b,len;exact(conj(or_introl Cover)Cell). }
destruct(Yd7c input ctxt s0 k sys en ex ef ptr val lower bs pl rows n bo arr tx log builder msg fence first base(fun _ _ O=>O)D Sys Entry AtEx U P Time Gx Order Floor Arg ltac:(lia)Q Call)as(Ge&Word).
assert(Mp:Ya post(strlit "msg")msg)by(unfold Ya;rewrite Names;[exact Name|discriminate]).
assert(Guard:exists gate z,reached YaL en YfI gate/\Yl gate=Yl post/\evaluate(YfI,gate)=(YdK raised rv,z) /\Yl end_post=Yl z).
{ assert(Both:exists gate z,reached YaL en YfI gate/\Ya gate(strlit "msg")msg/\Yl gate=Yl post/\evaluate(YfI,gate)=(YdK raised rv,z) /\Yl end_post=Yl z).
{ destruct raised;[exact(Yd6K _ _ _ _ msg rv(YJ _ _(proj1 Me)_ _ Post)Post Mp Tail)|exact(YK1 _ _ _ _ msg rv(YJ _ _(proj1 Me)_ _ Post)Post Mp Tail)]. }
destruct Both as(gate&z&A&_&B&R&Z);exists gate,z;exact(conj A(conj B(conj R Z))). }
destruct Guard as(gate&z&Site&Gp&R&Z).
assert(Gg:Yc7 gate bs pl rows n bo arr tx log builder msg fence first)by(change(Yc7(Yl gate)bs pl rows n bo arr tx log builder msg fence first);rewrite Gp,FramePost;exact Ge).
assert(Obs:forall a,Ylg en msg a ->memory gate a=memory en a).
{ intros a Where;change(memory(Yl gate)a=memory en a);rewrite Gp,FramePost;change(memory ef a=memory en a);rewrite(Word a Where);change(memory(Yl ex)a=memory en a);now rewrite Frame,Eq. }
assert(Handle:Ydq gate child msg).
{ exists tab;split;[rewrite(proj2(Yaj _ _(proj1 active_writer_table)_ en _ _(proj1 Me)dispatch_keeps_ev Site));exact Ev|split];unfold Yj;rewrite Obs;try assumption.
- right;split;[rewrite Yo by(pose proof(proj1 Cells);lia);pose proof(proj1 Fr);lia|exact Ord].
- left;unfold YA;rewrite Yo by(pose proof(w2n_lt hp);lia);lia. }
pose proof(Yd73 input ctxt s0 k sys en gate z raised rv lower child bs pl rows n bo arr tx log builder msg fence first D Sys Entry Site U P Time Ev Cells Fr(proj2 Link)Gg Order Floor(fun _=>Handle)R)as End.
change(Yc7(Yl ended)bs pl rows n bo arr tx log builder msg fence first);now rewrite Final,Exit,Z.
Qed.
End Qach.
Module Qk6.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Parameters.
Import QT Qa9u Qbq.
Open Scope N_scope.
Example open_preserves_arenas_check:arena_check(YqS YbQo(strlit "frame_new"))(Yh guestFn_frame_open)=true.
Proof. vm_compute;reflexivity. Qed.
Theorem YHW {F}:@YaD3 F(Yh guestFn_frame_open).
Proof. apply(YvQ _(YaD9 _ _ YbQp)_ open_preserves_arenas_check). Qed.
End Qk6.
Module QAL.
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
Import QG QT QN QJ Qaf Qac QQ Qai Qas QBb Qfp QaI QbJ.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import Qao Qab QhK QSk QY Qk6 QaEx QYK QaEu Qkk Qhk Qfx Qaj Qdj.
Theorem YuR {F}(start x en entry:state 64 F)lower child a:mapped start ->base_addr start=n2w sourceBase ->YC QG.entry_call start(lower+1) ->YB QG.entry_call start(lower+1) ->reached QG.entry_call start preparation x ->lower<=clock x ->opened_child_layout x child ->reached preparation x Ya0 en ->Yx en=Yx x ->reached Ya0 en YaL entry ->w2n child<=w2n a ->YgA entry a.
Proof.
intros M B U P Rx T(Fr&Ev&rec&Cur&Gap)Re Eq Visit Above;pose proof(proj1 M)as C.
destruct(Yd7M start x C Rx)as(op&z&msg&ret&Open&_&_&_&Run&End&Clock).
pose proof(YWU op z ret Run)as Tick.
pose proof(Y5L start op(lower+1)M B U P Open ltac:(lia))as Arena.
destruct(YHW op z _(path_mapped _ _ _ _ M Open)Arena Run Logic.I)as(hp&fp&sp&Ptr&Ordered).
assert(G:globals en=globals x)by exact(f_equal snd Eq).
assert(A:Y7 en).
{ exists hp,fp,sp;split;[unfold YaH;rewrite G,(f_equal(@globals _ _)End:globals x=globals z);exact Ptr|exact Ordered]. }
pose proof(reached_trans _ _ _ _ _ _ Rx Re)as Depth;pose proof(YJ _ _ C _ _ Depth)as Ce.
destruct(YF6 start en C Depth)as(_&other&R&Init);rewrite G,Cur in R;injection R as<-.
intros q u Seen Observer;pose proof(reached_trans _ _ _ _ _ _ Visit Seen)as Path.
split;[|exact(YbqO start en u q M B Depth A Path Observer)].
destruct(YbqI en u(w2n rec)q Ce Init Path Observer)as(lo&hi&Lo&Hi&Bound).
exists lo,hi;split;[exact Lo|split;[exact Hi|lia]].
Qed.
End QAL.
Module QEK.
Import QY QaA Qap.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Qab QJ QaN QN QT Qdj QaI Qfx Qaj Qaf.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import Qac4 QkV Qdj Qfp Qaaz QFg QZ2.
Definition YCV {F}(raised:bool)(s finish t:state 64 F)(ret:v 64):Prop:=if raised then exists h last,reached YaA s YkN h/\Yl h=Yl finish/\evaluate(YkN,h)=(Some(panSem.Return ret),last) /\Yl t=Yl last/\ FLOOKUP(locals h)(strlit "msg")=FLOOKUP(locals s)(strlit "msg") /\(FLOOKUP(globals finish)(strlit "journal_n")=FLOOKUP(globals s)(strlit "journal_n") ->YBb h)else Yd6H false s finish t ret.
Lemma Yd7e {F}(s t:state 64 F)ret:code s=Yi ->evaluate(YaA,s)=(Some(panSem.Return ret),t) ->YCV false s s t ret \/exists raised depth finish val,reached YaA s preparation s/\reached preparation s Ya0 depth/\Yx depth=Yx s/\ evaluate(Ya0,depth)=(YdK raised val,finish) /\YCV raised s finish t ret/\ (raised=true ->evaluate(preparation,s)=(Some(panSem.Return ret),t)).
Proof.
intros C Run.
assert(Site:reached YaA s(Seq preparation prepared)s).
{ eapply reached_child;[apply reached_root|apply seq_right_run;rewrite evaluate_eqn;reflexivity]. }
pose proof(reached_child _ _ _ _ _ _ Site(seq_left_run _ _ _))as Prep.
change(evaluate(Seq Skip(Seq preparation prepared),s)=(Some(panSem.Return ret),t))in Run.
rewrite Y4r,evaluate_eqn in Run;cbn[evaluate_body]in Run;rewrite fix_clock_evaluate in Run.
destruct(evaluate(preparation,s))as[[r|]mid]eqn:E;[destruct r;try discriminate Run|].
- injection Run as -> ->;destruct(Yd3c s t ret C E)as(caller&last&At&Frame&Snap&Msg&Catch&Mem).
destruct(Yd3d caller last ret(YJ _ _ C _ _ At)Catch)as(d&fail&exn&h&Entry&In&Throw&H&J&MsgH&Handler&Back).
right;exists true,d,fail,exn;split;[exact Prep|split;[exact(reached_trans _ _ _ _ _ _ At In)|]].
assert(Fr:Yl d=Yl s)by congruence;split;[change(Yx(Yl d)=Yx s);rewrite Fr;reflexivity|].
split;[exact Throw|split;[|intros _;reflexivity]].
exists h,last;split;[exact(reached_trans _ _ _ _ _ _ Prep(reached_trans _ _ _ _ _ _ At Handler))|split;[exact H|split;[exact Back|split;[exact Mem|split;[congruence|]]]]].
intros Kept;unfold YBb in*;rewrite J,Snap,(f_equal(@globals _ _)H:globals h=globals fail),Kept,(f_equal(@globals _ _)Frame:globals caller=globals s);reflexivity.
- pose proof(reached_child _ _ _ _ _ _ Site(seq_right_run _ _ _ _ E))as Post.
destruct(YaD YF preparation s)as(work&W).
destruct(YCs s mid work C E W)as[(Data&_)|(d&finish&v&j&_&Entry&Call&_&Data&_&_&At)].
+left;exists mid;auto.
+right;exists false,d,finish,v;split;[exact Prep|split;[exact At|split;[exact Entry|split;[exact Call|]]]].
split;[exists mid;exact(conj Post(conj Data Run))|intros Impossible;discriminate Impossible].
Qed.
Lemma Yd7f {F}(s t:state 64 F)ret:code s=Yi ->evaluate(YaA,s)=(Some(panSem.Return ret),t) ->YCV false s s t ret \/exists raised depth finish val,reached YaA s preparation s/\reached preparation s Ya0 depth/\Yx depth=Yx s/\ evaluate(Ya0,depth)=(YdK raised val,finish) /\YCV raised s finish t ret.
Proof.
intros C Run;destruct(Yd7e s t ret C Run)as[Skip|(raised&depth&finish&val&Prep&Path&Frame&Call&Exit&Outcome)].
- now left.
- right;exists raised,depth,finish,val;exact(conj Prep(conj Path(conj Frame(conj Call Exit)))).
Qed.
End QEK.
Module Qwi.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Parameters.
Import QacV Qdj QZ Qhk Qcc Qao QQ Qa2 QhF QN QJ Qaf QaU.
Open Scope N_scope.
Definition journal_key:=strlit "journal_n".
Example dispatch_journal_check:call_global_check journal_key(enabled(YGl journal_key))YaL=true.
Proof. vm_compute;reflexivity. Qed.
Local Opaque evaluate Yi.
Theorem Yd7g {F}(en t:state 64 F)ev msg te r:mapped en ->FLOOKUP(globals en)(strlit "ev")=Some(ValWord ev) ->YH ev ->Yd4 ev ->Yj en ev 112=panSem.Word msg ->w2n msg+176<=scratchStart ->Yj en msg 8=panSem.Word te ->Yj en te 152=panSem.Word(n2w 0) ->evaluate(Ya0,en)=(r,t) ->Yah r ->FLOOKUP(globals t)journal_key=FLOOKUP(globals en)journal_key.
Proof.
intros M Ev Fr Cells V Ext L Zero Run Flow.
set(P:=fun s:state 64 F=>FLOOKUP(globals s)journal_key=FLOOKUP(globals en)journal_key).
apply(Yd7L en ev msg te P r t);[|exact M|exact Ev|exact Fr|exact Cells|exact V|exact Ext|exact L|exact Zero| |exact Run|exact Flow|reflexivity].
- intros x y Eq Px;unfold P in*;now rewrite(f_equal snd Eq:globals y=globals x).
- intros entry Visit Active Value Prior o z E Good;unfold P in*.
rewrite(YbP _ _(@YnB F _)_ dispatch_journal_check entry z _(YJ _ _(proj1 M)_ _ Visit)E);exact Prior.
Qed.
End Qwi.
Module Qaci.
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
Import QyQ.
Open Scope N_scope.
Import Qam QZ QN QT QU.
Import FrameIterationWork Qer.
Import Qvv Qa6 Qa3 Qa5 QJ.
Import ProtectedGlobal.
Import QQ Qaa Qab.
Local Opaque evaluate.
Import QaI Qaf QG.
Import SourceSemantics.
Import Qag Qcl Qco QbD QhK Qac Qgk Qdu Qbf QcY Qao Qcc Qaa.
Import asm.
Import panLang.
Import Qhk Q1z.
Import Parameters.
Import QEj QY.
Import SourceSemantics Parameters.
Import QFK Qxe QWs QaP QaMx.
Import asm.
Import panLang.
Import Q12 Qac Qao Qai QQ QacQ Qhk Q1z QEj.
Theorem Yd7h {F}(en s:state 64 F)ev msg addr a e dst value:code en=Yi ->FLOOKUP(globals en)(strlit "ev")=Some(ValWord ev) ->memaddrs en(ev+n2w 112)%w ->Yj en ev 112=panSem.Word msg -> (forall i,List.In i[104;112;120;168] ->a=increment(strlit "msg")(n2w i) ->addr<>(msg+n2w i)%w) ->reached YaL en(Store a e)s ->YX0(Store a e)=true ->eval s a=Some(ValWord dst) ->eval s e=Some value ->misses_words addr dst(flatten value).
Proof.
intros C Ev D Cell Away At Mark Dest Value.
pose proof(YbRB en s ev msg(Store a e)C Ev D Cell At Mark)as M.
destruct(YL0 YX0 Yo7 dispatch_writer_exclusion YaL FEMPTY dispatch_message_shapes en s a e C ltac:(intros k sh Bad;discriminate Bad)At Mark value Value)as(w& ->).
destruct(YbRC a e Mark)as(i&In& ->).
rewrite(Ybh s _ msg _ M)in Dest;injection Dest as<-;split;[|exact Logic.I].
exact(Away i In eq_refl).
Qed.
Lemma Yd7i {F}(en s t:state 64 F)ev msg addr a e r:mapped en ->FLOOKUP(globals en)(strlit "ev")=Some(ValWord ev) ->Yd4 ev ->Yj en ev 112=panSem.Word msg ->(forall i,List.In i[104;112;120;168] ->a=increment(strlit "msg")(n2w i) ->addr<>(msg+n2w i)%w) ->(forall i,i<=192 ->addr<>(ev+n2w i)%w) ->reached YaL en(Store a e)s ->YbRM a e=true ->evaluate(Store a e,s)=(r,t) ->memory t addr=memory s addr.
Proof.
intros M Ev Cells V Away Below At Q E;pose proof(proj1 M)as C.
assert(Sep:forall dst v,eval s a=Some(ValWord dst) ->eval s e=Some v ->misses_words addr dst(flatten v)).
{ intros dst v Dest Val;unfold YbRM in Q;apply Bool.orb_true_iff in Q as[Message|Frame].
+apply(Yd7h en s ev msg addr a e dst v C Ev);try assumption.
rewrite(proj2 M);apply(proj2 Cells);try lia;reflexivity.
+destruct(YL0 Y5b Yo7 dispatch_frame_nested YaL FEMPTY dispatch_frame_shapes en s a e C ltac:(intros k sh Bad;discriminate Bad)At Frame v Val)as(w& ->).
destruct(YbRI a e Frame)as(i&Inside& ->).
pose proof(proj2(Yaj _ _(proj1 active_writer_table)_ en _ _ C dispatch_keeps_ev At))as G.
change(eval s(YfK(strlit "ev")i)=Some(ValWord dst))in Dest;rewrite(YdJ s _ ev i(eq_trans G Ev))in Dest;injection Dest as<-;split;[|exact Logic.I].
assert(B:i<=80)by(destruct Inside as[<-|[<-|[<-|[]]]];lia).
apply Below;lia. }
rewrite evaluate_eqn in E;cbn[evaluate_body]in E.
destruct(eval s a)as[[[dst]| | ]|]eqn:A in E;try solve[injection E as<- <-;reflexivity].
destruct(eval s e)as[v|]eqn:Val in E;[|injection E as<- <-;reflexivity].
destruct(mem_stores _ _ _ _)as[m|]eqn:Put in E;injection E as<- <-;[|reflexivity].
exact(YDs _ _ _ _ _ _(Sep dst v A Val)Put).
Qed.
Definition Yd7j(a:exp 64):=match a with Op Add[Var Local m;Const i]=>bool_decide(m=strlit "msg") &&(bool_decide(i=n2w 112)||bool_decide(i=n2w 120))|_=>false end.
Definition Yd7k(p:prog 64):=Yl5 p||match p with Store a e=>YbRM a e&&(Y5b p||Yd7j a)|_=>false end.
Example final_store_check:Ye9 Yd7k(fun f=>bool_decide(f=strlit "compute_jumpdests"))YfZ=true.
Proof. vm_compute;reflexivity. Qed.
Theorem YTS {F}(start en s t:state 64 F)lower child msg rv a:mapped start ->base_addr start=n2w sourceBase ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->reached QG.entry_call start YaL en ->FLOOKUP(globals en)(strlit "ev")=Some(ValWord child) ->Yd4 child ->YH child ->Yj en child 112=Word msg ->reached YaL en YfZ s ->w2n a<scratchStart ->a<>(msg+n2w 112)%w ->a<>(msg+n2w 120)%w ->evaluate(YfZ,s)=(Some(panSem.Return rv),t) ->lower<=clock t ->memory t a=memory s a.
Proof.
intros M B U P Root Ev Cells Fr Link At Low First Second Run Time.
pose proof(path_mapped _ _ _ _ M Root)as Me.
assert(Below:forall i,i<=192 ->a<>(child+n2w i)%w)by(intros i I Eq;subst a;rewrite Yo in Low by(pose proof(proj1 Cells);lia);pose proof(proj1 Fr);lia).
assert(Kept:Yea YfZ s(Ynj a(memory s a))YfZ).
{ refine(Yzj _ _ _(YxQ a(memory s a))Yd7k _ _ _ _ final_store_check).
- intros p H u o z Visit Val E Good;unfold Yd7k in H;apply Bool.orb_true_iff in H as[Pure|Direct].
+exact(YxQ _ _ _ _(YdA _(@YhD _)p Pure u z o(YJ _ _(proj1 Me)_ _(reached_trans _ _ _ _ _ _ At Visit))E)Val).
+destruct p;try discriminate Direct;apply Bool.andb_true_iff in Direct as[Q Offset].
match type of Q with YbRM ?dst ?val=true=>assert(Away:forall i,List.In i[104;112;120;168] ->dst=increment(strlit "msg")(n2w i) ->a<>(msg+n2w i)%w)end.
{ intros i Member ->;destruct Member as[<-|[<-|[<-|[<-|[]]]]];first[assumption|discriminate Offset]. }
unfold Ynj in*;rewrite(Yd7i en u z child msg a _ _ o Me Ev Cells Link Away Below(reached_trans _ _ _ _ _ _ At Visit)Q E);exact Val.
- intros site f args Name Here;apply bool_decide_spec in Name;subst f;apply(bitmap_keeps_heap_word start s lower a M B U P(reached_trans _ _ _ _ _ _ Root At));[now rewrite Run|exact Low|exact Here]. }
exact(Kept s _ t(reached_root _ _)eq_refl Run Logic.I).
Qed.
End Qaci.
Module Qacj.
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
Import QyQ.
Open Scope N_scope.
Import QZ QT QU.
Import FrameIterationWork Qer.
Import Qvv Qa6 Qa3 Qa5 QJ.
Import ProtectedGlobal.
Import QQ Qab.
Local Opaque evaluate.
Import QaI.
Import SourceSemantics.
Import QhK Qdu Qao QaH Qcc.
Import asm.
Import panLang.
Import Qhk Q1z.
Import Parameters.
Import SourceSemantics Parameters.
Import QFK Qxe QWs QaP QaMx.
Import asm.
Import panLang.
Import QacG Qao QQ Q1z QW7 Qhk QaH.
Definition Yd7l:prog 64:=Store(increment(strlit "msg")(n2w 168))(Const(n2w 1)).
Definition Yd7m:prog 64:=Store(increment(strlit "msg")(n2w 104))(Var Local(strlit "daddr")).
Example delegated_result_store_shape:Yo6=Seq(Assign Local(strlit "code")(RField 0(Var Local(strlit "dcode")))) (Seq(Assign Local(strlit "code_n")(RField 1(Var Local(strlit "dcode"))))(Seq Yd7l Yd7m)).
Proof. reflexivity. Qed.
Theorem Yd7n {F}(en s t:state 64 F)child msg:mapped en ->FLOOKUP(globals en)(strlit "ev")=Some(ValWord child) ->Yd4 child ->Yj en child 112=Word msg ->reached YaL en Yo6 s ->evaluate(Yo6,s)=(None,t) ->Yj t msg 168=Word(n2w 1).
Proof.
intros M Ev Cells Link At Run;rewrite delegated_result_store_shape in At,Run.
destruct(YMR _ _ _ _ Run)as(u&A&B);destruct(YMR _ _ _ _ B)as(v&X&Y);destruct(YMR _ _ _ _ Y)as(z&Flag&Target).
pose proof(reached_child _ _ _ _ _ _ At(seq_right_run _ _ _ _ A))as Next.
pose proof(reached_child _ _ _ _ _ _ Next(seq_right_run _ _ _ _ X))as Both.
pose proof(reached_child _ _ _ _ _ _ Both(seq_left_run _ _ _))as One.
pose proof(reached_child _ _ _ _ _ _ Both(seq_right_run _ _ _ _ Flag))as Two.
assert(Dom:memaddrs en(child+n2w 112)%w)by(rewrite(proj2 M);apply(proj2 Cells);try lia;reflexivity).
pose proof(YbRB en v child msg Yd7l(proj1 M)Ev Dom Link One eq_refl)as Mv.
pose proof(YbRB en z child msg Yd7m(proj1 M)Ev Dom Link Two eq_refl)as Mz.
destruct(YbS v z(increment(strlit "msg")(n2w 168))(Const(n2w 1))_(n2w 1) (Ybh v _ msg _ Mv)eq_refl Flag)as(_&Written&_).
set(e:=(Var Local(strlit "daddr"):exp 64)).
assert(Value:exists w,eval z e=Some(ValWord w)).
{ destruct(eval z e)as[val|]eqn:V.
- destruct(YL0 YX0 Yo7 dispatch_writer_exclusion YaL FEMPTY dispatch_message_shapes en z _ _(proj1 M)ltac:(intros k sh Bad;discriminate Bad)Two eq_refl val V)as(w& ->);eauto.
- exfalso;unfold Yd7m in Target;rewrite evaluate_eqn in Target;cbn[evaluate_body]in Target;rewrite(Ybh z _ msg _ Mz)in Target;change(eval z e=None)in V;unfold e in V;rewrite V in Target;discriminate. }
destruct Value as(w&V).
destruct(YbS z t(increment(strlit "msg")(n2w 104))e _ w(Ybh z _ msg _ Mz)V Target)as(_&_&Keep).
unfold Yj;rewrite Keep;[exact Written|intro Eq;apply WORD_EQ_ADD_LCANCEL in Eq;discriminate Eq].
Qed.
End Qacj.
