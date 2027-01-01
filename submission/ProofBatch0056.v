From Candidate Require Import ProofBatch0000 ProofBatch0003 ProofBatch0004 ProofBatch0011 ProofBatch0008 ProofBatch0010 ProofBatch0006 ProofBatch0002 ProofBatch0001 ProofBatch0007 ProofBatch0005 ProofBatch0012 ProofBatch0037 ProofBatch0047 ProofBatch0054 ProofBatch0055 ProofBatch0038 ProofBatch0051 ProofBatch0025 ProofBatch0009 ProofBatch0043 ProofBatch0021 ProofBatch0030 ProofBatch0029 ProofBatch0040 ProofBatch0039 ProofBatch0049 ProofBatch0023 ProofBatch0036 ProofBatch0032 ProofBatch0018 ProofBatch0046 ProofBatch0035 ProofBatch0013 ProofBatch0024 ProofBatch0034 ProofBatch0042 ProofBatch0028 ProofBatch0050 ProofBatch0052 ProofBatch0053 ProofBatch0022 ProofBatch0014 ProofBatch0020 ProofBatch0044 ProofBatch0026 ProofBatch0041 ProofBatch0031 ProofBatch0033 ProofBatch0045.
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
Module Q1P.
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
Import QiF QN QT Qa7 Qap Qbe QgI QAI Qab QDu.
Import Parameters.
Import Qa9.
Import alignment.
Import Qat QYL Qhl QND Q4a Q30 QRn Q55 QAI QaCI QabM Qhg QnW QnD Qabc Qabd.
Definition Yd5N(frontier:word 64)(slots:list(word 64)):=hd frontier slots.
Definition Yd5O(frontier:word 64)(slots:list(word 64)):=match slots with[]=>(frontier+n2w 1)%w|_::rest=>YUU frontier rest end.
Definition Yd5P(frontier:word 64)(slots:list(word 64)):=match slots with[]=>((frontier+n2w 1)+n2w 1)%w|_::rest=>YVd frontier rest end.
Definition Yd5Q(frontier:word 64)(slots:list(word 64))cap:=slots=[] ->w2n frontier+2<=cap.
Theorem Yd5R {F}(s t:state 64 F)r pos frontier live tag slots root n p d value key witness side ret:let a:=table_arrays_at r in let ns:=array_nodes a in let tab:=Yo r in let size:=Yaw r in let ord:=array_order a in let cap:=Yde a in let i:=Yd5N frontier slots in let ni:=Yd5O frontier slots in let bits:=(n2w size*n2w 8)%w in let stored:=fun j=>QnD.slot_address(array_keys a)j(table_stride r)in sourceBase<=w2n tab ->aligned 3 ns ->0<w2n pos ->YsP s r pos frontier live tag slots root ->Yd5Q frontier slots cap ->live n ->insertion_parent live tag(Ymz s ns)root d p n ->w2n d<w2n(tag n) ->YEQ s ns bits live tag stored n witness d side ->Ydj s key d=Some side -> (forall q,w2n q<w2n d ->Ydj s key q=Ydj s(stored witness)q) ->YBZ tab ord cap key size ->w2n key+size<=dimword 64 ->Ya s(strlit "key")key ->mapped s ->Ya s(strlit "t")tab ->Ya s(strlit "d")d ->FLOOKUP(locals s)(strlit "value")=Some(Val value) ->Ya s(strlit "n")n ->Ya s(strlit "p")p ->evaluate(YjD,s)=(Some(panSem.Return ret),t) ->YsP t r(pos+n2w 1)%w(Yd5P frontier slots)(Ylh live ni i)(YmI tag ni i d bits)(tl(tl slots))(Yrn p ni root).
Proof.
intros a ns tab size ord cap i ni bits stored Low Al Pos Row Room Sub Path Cut Facts Query Earlier Apart Fit Key M T D V N P Run.
destruct slots as[|idx tail].
- exact(Yd5L s t r pos frontier live tag root n p d value key witness side ret Low Al Pos Row(Room eq_refl)Sub Path Cut Facts Query Earlier Apart Fit Key M T D V N P Run).
- exact(Yd5M s t r pos frontier live tag idx tail root n p d value key witness side ret Low Al Pos Row Sub Path Cut Facts Query Earlier Apart Fit Key M T D V N P Run).
Qed.
End Q1P.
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
Import QT QU QN QQ Qhg.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QiF QN QT Qt2 Qa7 Qap Qbe QgI QAI QdH.
Import Q6R QRn Q55 Q4a Q30.
Import alignment.
Import Parameters.
Import QaBk Q8B QnW QaBh QBn Qab QaCI QaBo QnD.
Import alignment.
Import Parameters.
Import Q1P QND QEe Qat Qa9.
Theorem Yd5S {F}(s t:state 64 F)r pos frontier live tag slots root d value key side leaf ret:let a:=table_arrays_at r in let ns:=array_nodes a in let tab:=Yo r in let size:=Yaw r in let ord:=array_order a in let cap:=Yde a in let i:=Yd5N frontier slots in let ni:=Yd5O frontier slots in let bits:=(n2w size*n2w 8)%w in let stored:=fun j=>slot_address(array_keys a)j(table_stride r)in sourceBase<=w2n tab ->aligned 3 ns ->0<w2n pos ->YsP s r pos frontier live tag slots root ->Yd5Q frontier slots cap ->YBZ tab ord cap key size ->w2n key+size<=dimword 64 ->mapped s ->Ya s(strlit "t")tab ->Ya s(strlit "d")d ->FLOOKUP(locals s)(strlit "value")=Some(Val value) ->Ya s(strlit "key")key ->w2n d<w2n bits ->tag leaf=bits ->Ydj s key d=Some side ->Ydj s(stored leaf)d=Some(negb side) ->(forall q,w2n q<w2n d ->Ydj s key q=Ydj s(stored leaf)q) ->lookup_path(Yvz s ns key tag)(fun j=>j=n2w 0 \/tag j=bits)root leaf ->evaluate(YE7 YjD,s)=(Some(panSem.Return ret),t) ->exists p,YsP t r(pos+n2w 1)%w(Yd5P frontier slots)(Ylh live ni i)(YmI tag ni i d bits)(tl(tl slots))(Yrn p ni root).
Proof.
intros a ns tab size ord cap i ni bits stored Low Al Pos Row Room Above SR M T D V Key Cut Leaf Query Opp Earlier Path Run.
pose proof Row as(Lay&Head&Pool&Bal&Nx&Before& (Index&_) &Parts&Prefix).
change(YNi s ns live tag stored(n2w(size*8)))in Parts;change(YSk s ns live tag stored(n2w(size*8)))in Prefix;rewrite<-word_mul_n2w in Parts,Prefix;fold bits in Parts,Prefix.
pose proof Index as((Lo&NR&OR) &_&_&_& [ND NV] &_& [RD RV] & (Tree&Top&_) &_).
assert(NZ:forall j,live j ->j<>n2w 0)by(intros j L Eq;specialize(Before j L);rewrite Eq in Before;change(0<0<w2n frontier)in Before;lia).
destruct(YbbE s t YjD ns root bits live tag d key stored leaf ret NZ Tree Top D Cut Key Leaf Parts ltac:(rewrite Query,Opp;destruct side;discriminate)Path(YdB s tab 40 ns T ND NV)(YdB s tab 56 root T RD RV)Run)as(u&fin& (n&p&I&L&P&Par&Strict&Located) &Fr&Loc&Tail&Final).
assert(Tu:Ya u(strlit "t")tab)by(unfold Ya;rewrite(Loc(strlit "t")eq_refl ltac:(discriminate)ltac:(discriminate)ltac:(discriminate));exact T).
assert(Du:Ya u(strlit "d")d)by(unfold Ya;rewrite(Loc(strlit "d")eq_refl ltac:(discriminate)ltac:(discriminate)ltac:(discriminate));exact D).
assert(Vu:FLOOKUP(locals u)(strlit "value")=Some(Val value))by(rewrite(Loc(strlit "value")eq_refl ltac:(discriminate)ltac:(discriminate)ltac:(discriminate));exact V).
assert(Ku:Ya u(strlit "key")key)by(unfold Ya;rewrite(Loc(strlit "key")eq_refl ltac:(discriminate)ltac:(discriminate)ltac:(discriminate));exact Key).
assert(Facts:YEQ s ns bits live tag stored n leaf d side).
{ split;[exact Located|split;[exact Leaf|split;[exact Parts|split;[exact Prefix|]]]].
intros x X Desc;rewrite(Prefix n x leaf L X Leaf Desc Located d Strict);exact Opp. }
assert(Ru:YsP u r pos frontier live tag slots root).
{ apply(YMe s u);[exact(f_equal(@memory 64 F)Fr)|exact(f_equal(@memaddrs 64 F)Fr)|exact(f_equal(@be 64 F)Fr)|exact Row]. }
assert(Fu:YEQ u ns bits live tag stored n leaf d side)by(change(YEQ(Yj u)ns bits live tag stored n leaf d side);rewrite Fr;exact Facts).
assert(Ju:insertion_parent live tag(Ymz u ns)root d p n)by(change(insertion_parent live tag(Ymz(Yj u)ns)root d p n);rewrite Fr;exact Par).
assert(Qu:Ydj u key d=Some side)by(change(Ydj(Yj u)key d=Some side);rewrite Fr;exact Query).
assert(Eu:forall q,w2n q<w2n d ->Ydj u key q=Ydj u(stored leaf)q)by(change(forall q,w2n q<w2n d ->Ydj(Yj u)key q=Ydj(Yj u)(stored leaf)q);rewrite Fr;exact Earlier).
assert(Mu:mapped u)by(change(mapped(Yj u));rewrite Fr;exact M).
pose proof(Yd5R u fin r pos frontier live tag slots root n p d value key leaf side ret Low Al Pos Ru Room L Ju Strict Fu Qu Eu Above SR Ku Mu Tu Du Vu I P Tail)as Post.
exists p;apply(YMe fin t);[exact(eq_sym(f_equal(@memory 64 F)Final))|exact(eq_sym(f_equal(@memaddrs 64 F)Final))|exact(eq_sym(f_equal(@be 64 F)Final))|exact Post].
Qed.
End Qabe.
Module Qabf.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QT QN QU Qap Qab.
Open Scope N_scope.
Local Opaque Yi evaluate.
Import QdH QZ.
Import asm.
Import QmZ Qfg QaP Qf0 QpE QJ QaL Qt2 QVu QaQ Qa9 Qat Qau QDj QdQ QZ.
Import alignment.
Import Q8B QwX Qaa1 QND QQO Qm5 QaC4 QaBz QaaA QYo.
Theorem Yd5T {F}(s t:state 64 F)r pos next live tag slots root idx value ret:let size:=Yaw r in let tab:=Yo r in let a:=table_arrays_at r in let nodes:=array_nodes a in let cap:=Yde a in YsP s r pos next live tag slots root ->live idx ->tag idx=n2w(size*8) ->Ya s(strlit "t")tab ->Ya s(strlit "leaf")idx ->eval s(Var Local(strlit "value"))=Some(Val value) ->evaluate(YQf,s)=(Some(panSem.Return ret),t) ->YsP t r pos next live tag slots root/\Ywz(YE8 r)(memory s)(memory t).
Proof.
intros size tab a nodes cap(Layout&Head&Pool&Bal&Nx&Bound&Linked&Part&Pref)Li Leaf T I V Run.
set(ks:=array_keys a);set(ord:=array_order a);set(stride:=table_stride r).
change(YdN s tab ks nodes ord pos size stride cap)in Layout.
pose proof Layout as(Ranges&Low&Room&P&W&Len&Str&Keys&Ns&Count&Order).
assert(B:w2n idx<=cap)by(pose proof(Bound idx Li);change(0<w2n next<=cap)in Nx;lia).
pose proof(YdB _ _ _ _ T(proj1 Ns)(proj2 Ns))as Read.
destruct(Ybbk _ _ _ _ _ _ Read I V Run)as(Dom&Mem).
assert(Sep:=Ycyo _ _ _ _ Ranges).
assert(Keep:forall off v,off<88 ->Yan s tab off v ->Yan t tab off v).
{ intros off v Fit(D&Cell);split;[now rewrite Dom|unfold Yl;rewrite Mem;[exact Cell|exact(YBb tab nodes cap idx(n2w 8)off Sep B ltac:(reflexivity)Fit)]]. }
pose proof(Ybbu s t tab ks nodes ord root size stride pos cap live tag idx value ret(conj(proj1 Linked)(conj Part Pref))Low Room W Li Leaf T I V Run)as(_&Part' &Pref').
pose proof(Yd0n s t tab nodes ord root(n2w size)pos cap live tag idx value ret Linked Li ltac:(rewrite word_mul_n2w;exact Leaf)T I V Run)as Tree.
split.
- split.
+change(YdN t tab ks nodes ord pos size stride cap);unfold YdN;repeat first[assumption|solve[eapply Keep;[lia|assumption]]|split;[apply Keep;[lia|assumption]|]|split;[assumption|]].
+split.
*intros off v Cases;apply Keep;[destruct Cases as[[= -> ->]|[[= -> ->]|[[= -> ->]|[= -> ->]]]];lia|exact(Head _ _ Cases)].
*split.
-- destruct Pool as(H&U&A&Links);split;[apply Keep;[lia|exact H]|split;[exact U|split;[exact A|apply(YcUP s t nodes slots Links)]]].
intros j J;rewrite Forall_forall in A;pose proof(proj1(A j J))as Valid;apply Mem;apply(Yd4O nodes cap j idx 8(proj1(proj2 Sep)));[change(0<w2n next<=cap)in Nx;lia|exact B|left;reflexivity].
-- exact(conj Bal(conj Nx(conj Bound(conj Tree(conj Part' Pref'))))).
- intros addr Out;apply Mem;intros ->;apply Out;exists nodes,((cap+1)*32);split;[right;right;left;auto|].
unfold YD;rewrite(YsI nodes idx(n2w 8)cap(proj1(proj2 Sep))B ltac:(reflexivity));change(w2n(n2w 8:word 64))with 8;lia.
Qed.
End Qabf.
Module Q2m.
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
Import QT QU QN QQ Qhg.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QiF QN QT Qa7 Qbg Qap Qbe QgI QdH.
Import Q6R QRn Q55.
Import alignment.
Import Parameters.
Import Q8B QaBh QnD QOC QQO Qab Qabe Q1P Qeg QND Qabf QEe Qat Qa9.
Definition Yd5U {F}(s:state 64 F)r pos frontier live tag slots root:=YsP s r pos frontier live tag slots root \/let i:=Yd5N frontier slots in let ni:=Yd5O frontier slots in exists p d,YsP s r(pos+n2w 1)%w(Yd5P frontier slots)(Ylh live ni i)(YmI tag ni i d(n2w(Yaw r)*n2w 8)%w)(tl(tl slots))(Yrn p ni root).
Theorem Yd5V {F}(s t:state 64 F)r pos frontier live tag slots root value key leaf ret:let a:=table_arrays_at r in let nodes:=array_nodes a in let tab:=Yo r in let size:=Yaw r in let order:=array_order a in let cap:=Yde a in let stored:=fun j=>slot_address(array_keys a)j(table_stride r)in let bits:=(n2w size*n2w 8)%w in sourceBase<=w2n tab ->aligned 3 nodes ->0<w2n pos ->YsP s r pos frontier live tag slots root ->Yd5Q frontier slots cap ->YBZ tab order cap key size ->w2n key+size<=dimword 64 ->mapped s ->Ya s(strlit "t")tab ->FLOOKUP(locals s)(strlit "value")=Some(Val value) ->Ya s(strlit "key")key ->Ya s(strlit "klen")(n2w size) ->YlI size ->Ya s(strlit "leaf")leaf ->live leaf ->tag leaf=bits ->eval s Yps=Some(ValWord(stored leaf)) ->lookup_path(Yvz s nodes key tag)(fun j=>j=n2w 0 \/tag j=bits)root leaf ->evaluate(Yq4,s)=(Some(panSem.Return ret),t) ->Yd5U t r pos frontier live tag slots root.
Proof.
intros a nodes tab size order cap stored bits Low Al Pos Row Room Above SR M T V Key Len Width Leaf Live Tag A Path Run.
destruct(YbcA s t(stored leaf)key size ret M Key A Len Width Run)as[(f&w&fin&Ne&Up&Frame)|(f&g&d&fin&side&Small&Side&Opp&Earlier&New&Frame)].
- left;lazymatch type of Up with evaluate(_,?st)=_=>set(pre:=st)in Up end.
assert(Ru:YsP pre r pos frontier live tag slots root)by(exact(YMe s pre _ _ _ _ _ _ _ eq_refl eq_refl eq_refl Row)).
assert(Tu:Ya pre(strlit "t")tab)by(unfold pre,Ya;cbn[set_clock set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact T).
assert(Iu:Ya pre(strlit "leaf")leaf)by(unfold pre,Ya;cbn[set_clock set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact Leaf).
assert(Vu:eval pre(Var Local(strlit "value"))=Some(Val value))by(unfold pre;cbn[eval set_clock set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact V).
pose proof(proj1(Yd5T pre fin r pos frontier live tag slots root leaf value ret Ru Live ltac:(rewrite<-word_mul_n2w;exact Tag)Tu Iu Vu Up))as Post.
apply(YMe fin t);[exact(f_equal(@memory 64 F)Frame)|exact(f_equal(@memaddrs 64 F)Frame)|exact(f_equal(@be 64 F)Frame)|exact Post].
- right;lazymatch type of New with evaluate(_,?st)=_=>set(pre:=st)in New end.
assert(Ru:YsP pre r pos frontier live tag slots root)by(exact(YMe s pre _ _ _ _ _ _ _ eq_refl eq_refl eq_refl Row)).
assert(Cut:w2n d<w2n bits)by(unfold bits;rewrite word_mul_n2w,w2n_n2w,N.mod_small;[exact Small|destruct Width as[[->|[->|[->| ->]]]| ->];reflexivity]).
assert(Tu:Ya pre(strlit "t")tab)by(unfold pre,Ya;cbn[set_clock set_var set_locals locals];rewrite !FLOOKUP_UPDATE;exact T).
assert(Ku:Ya pre(strlit "key")key)by(unfold pre,Ya;cbn[set_clock set_var set_locals locals];rewrite !FLOOKUP_UPDATE;exact Key).
assert(Vu:FLOOKUP(locals pre)(strlit "value")=Some(Val value))by(unfold pre;cbn[set_clock set_var set_locals locals];rewrite !FLOOKUP_UPDATE;exact V).
assert(Du:Ya pre(strlit "d")d)by apply YaS.
destruct(Yd5S pre fin r pos frontier live tag slots root d value key side leaf ret Low Al Pos Ru Room Above SR M Tu Du Vu Ku Cut Tag Side Opp Earlier Path New)as(p&Post).
exists p,d;apply(YMe fin t);[exact(f_equal(@memory 64 F)Frame)|exact(f_equal(@memaddrs 64 F)Frame)|exact(f_equal(@be 64 F)Frame)|exact Post].
Qed.
End Q2m.
Module Q2u.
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
Import QT QU QN Qax QQ Qjj Qhg.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QiF Qa1 QN QT Qt2 Qa7 Qbg Qap Qbe QgI Qe6 QaL QdH.
Import Q6R.
Import alignment.
Import Parameters.
Import Q8B QaBh QnD QOC QQO Qab QaCH QVX QsX Qy1 Qe6 Q7T Q2m Q1P Qeg QND QEe Qat Qa9.
Lemma Yd5W {F}(s t:state 64 F)r pos frontier live tag slots root:Yj t=Yj s ->Yd5U s r pos frontier live tag slots root ->Yd5U t r pos frontier live tag slots root.
Proof.
intros Fr[Old|(p&d&New)].
- left;exact(YMe s t _ _ _ _ _ _ _(f_equal(@memory 64 F)Fr)(f_equal(@memaddrs 64 F)Fr)(f_equal(@be 64 F)Fr)Old).
- right;exists p,d;exact(YMe s t _ _ _ _ _ _ _(f_equal(@memory 64 F)Fr)(f_equal(@memaddrs 64 F)Fr)(f_equal(@be 64 F)Fr)New).
Qed.
Theorem Yd5X {F}(s t:state 64 F)r pos frontier live tag slots root value key ret:let a:=table_arrays_at r in let nodes:=array_nodes a in let tab:=Yo r in let size:=Yaw r in let order:=array_order a in let cap:=Yde a in let keys:=array_keys a in let stride:=table_stride r in let stored:=fun j=>slot_address keys j stride in sourceBase<=w2n tab ->aligned 3 nodes ->0<w2n pos ->YsP s r pos frontier live tag slots root ->Yd5Q frontier slots cap ->YBZ tab order cap key size ->w2n key+size<=dimword 64 ->mapped s ->Ya s(strlit "t")tab ->FLOOKUP(locals s)(strlit "value")=Some(Val value) ->Ya s(strlit "key")key ->YlI size ->evaluate(Yh guestFn_htab_set,s)=(Some(panSem.Return ret),t) ->Yd5U t r pos frontier live tag slots root.
Proof.
intros a nodes tab size order cap keys stride stored Low Al Pos Row Room Above SR M T V K Width Run.
pose proof Row as(Lay&Head&Pool&Bal&Nx&Before& (Index&_) &Parts&Prefix).
pose proof Index as(R&_&Len&_&Ns&_&Root& (Tree&Top&_) &_).
pose proof Lay as(_&_&_&_&_&_&Str&Ks&_).
destruct(returned_decl _ _ _ _ _ _ _ Run)as(len&last1&Read&R1& ->).
change(eval s(Ye9 0)=Some len)in Read;rewrite(YdB _ _ _ _ T(proj1 Len) (proj2 Len))in Read;injection Read as<-.
destruct(returned_decl _ _ _ _ _ _ _ R1)as(str&last2&ReadS&R2& ->).
assert(T1:Ya(set_var(strlit "klen")(ValWord(n2w size))s)(strlit "t")tab)by(apply Yat;[discriminate|exact T]).
change(eval(set_var(strlit "klen")(ValWord(n2w size))s)(Ye9 8)=Some str)in ReadS.
rewrite(YdB _ _ _ _ T1(proj1 Str)(proj2 Str))in ReadS;injection ReadS as<-.
lazymatch type of R2 with evaluate(_,?st)=_=>set(before:=st)in*end.
assert(Tb:Ya before(strlit "t")tab)by(unfold before,Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;exact T).
destruct(Ybd _ _ _ _ _ _ _ _ R2)as(vs&b&ls&rt&val&z&u&A&L&Call&Tail& ->);clear Run R1 R2.
assert(Kb:Ya before(strlit "key")key)by(unfold before,Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;exact K).
cbn[extra.OPT_MMAP eval]in A;rewrite Tb,Kb in A;injection A as<-.
assert(Fn:FLOOKUP Yi(strlit "htab_find_leaf")=Some([(strlit "t",One);(strlit "key",One)],(Yh guestFn_htab_find_leaf,One)))by(vm_compute;reflexivity).
unfold lookup_code in L;change(code before)with(code s)in L;rewrite(proj1 M),Fn in L;destruct(_&&_)%bool in L;[|discriminate L].
injection L as B LS RT;subst b ls rt.
lazymatch type of Call with evaluate(_,?st)=_=>set(entry:=st)in*end.
destruct(YbcI entry z tab(n2w size)nodes root live tag key val eq_refl eq_refl Len Ns Root Tree Top Call)as(leaf& -> &Valid&Path).
destruct(YbY2 entry z tab(n2w size)nodes root live tag _ eq_refl Len Ns Root Tree Top Call)as(other&Eq&_&Terminal);injection Eq as<-.
assert(NZ:leaf<>n2w 0)by(intro Eq;pose proof(Before leaf Valid)as B;rewrite Eq in B;change(0<0<w2n frontier)in B;lia).
destruct Terminal as[Zero|Tag];[contradiction|].
pose proof(Yzz entry z _(proj1 M)Call)as Frame.
destruct(returned_decl _ _ _ _ _ _ _ Tail)as(keyptr&last&KR&End& ->).
lazymatch type of KR with eval ?q _=_=>set(lookup_end:=q)in*end.
assert(Tl:Ya lookup_end(strlit "t")tab)by(unfold lookup_end,before,Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;exact T).
assert(KSlot:Yan lookup_end tab 32 keys)by(change(Yan(Yj z)tab 32 keys);rewrite Frame;exact Ks).
change(eval lookup_end(Ye9 32)=Some keyptr)in KR;rewrite(YdB _ _ _ _ Tl(proj1 KSlot)(proj2 KSlot))in KR;injection KR as<-.
lazymatch type of End with evaluate(_,?st)=_=>set(st0:=st)in*end.
assert(F0:Yj st0=Yj s)by exact Frame.
assert(L:Ya st0(strlit "leaf")leaf)by(unfold st0,lookup_end,Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;reflexivity).
change(evaluate(Seq(If YmZ Yqr panLang.Skip)Yq4,st0)=(Some(panSem.Return ret),last))in End.
rewrite evaluate_eqn in End;cbn[evaluate_body]in End;rewrite fix_clock_evaluate,(evaluate_eqn(If _ _ _))in End;cbn[evaluate_body]in End.
assert(Z:eval st0 YmZ=Some(ValWord(n2w 0))).
{ cbn[YmZ eval];rewrite L;cbn[ValWord word_cmp];destruct(bool_decide(leaf=n2w 0))eqn:Q;[apply bool_decide_spec in Q;contradiction|reflexivity]. }
rewrite Z in End;change(negb(bool_decide((n2w 0:word 64)=n2w 0)))with false in End.
rewrite(evaluate_eqn panLang.Skip)in End;cbn[evaluate_body]in End.
assert(Adr:eval st0 Yps=Some(ValWord(stored leaf))).
{ unfold Yps,st0,lookup_end,before;cbn[eval extra.OPT_MMAP set_var set_locals locals];rewrite !FLOOKUP_UPDATE.
change(Some(ValWord(keys+(leaf*n2w stride+n2w 0))%w)=Some(ValWord(slot_address keys leaf stride))).
unfold slot_address,byte_offset;rewrite(proj1 WORD_ADD_0),<-(n2w_w2n leaf)at 1;rewrite word_mul_n2w;reflexivity. }
apply(Yd5W last);[reflexivity|].
apply(Yd5V st0 last r pos frontier live tag slots root value key leaf ret).
- exact Low.
- exact Al.
- exact Pos.
- apply(YMe s st0);[exact(f_equal(@memory 64 F)F0)|exact(f_equal(@memaddrs 64 F)F0)|exact(f_equal(@be 64 F)F0)|exact Row].
- exact Room.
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
- change(lookup_path(Yvz(Yj st0)nodes key tag)(fun j=>j=n2w 0 \/tag j=(n2w size*n2w 8)%w)root leaf);rewrite F0;exact Path.
- exact End.
Qed.
End Q2u.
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
Import QT QU QN QQ.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QiF Qaa QN QT Qa7 QaZ Qap Qbe QgI QeE QdQ Qab.
Import Parameters.
Import Qa9.
Import alignment.
Import Qat QYL Qhl Qm8 QabW QHF Qau.
Theorem Yd5Y {F}(s t:state 64 F)tab i next size stride ks ns ord pos cap value ret:mapped s ->Ya s(strlit "t")tab ->FLOOKUP(locals s)(strlit "value")=Some(Val value) ->Ydd s tab i next cap stride ->i<>n2w 0 ->w2n i<=cap ->w2n pos<cap ->YdN s tab ks ns ord pos size stride cap ->evaluate(Yh guestFn_htab_new_leaf,s)=(Some(panSem.Return ret),t) ->forall base bytes cell,YoY base bytes tab ks ns ord cap stride ->YD base bytes cell ->memory t cell=memory s cell.
Proof.
intros M T V Head Nz Ix P Layout Call base bytes cell(HT&KS&NS&OS) (Lo&Hi).
unfold YU in HT,KS,NS,OS;pose proof Layout as((HR&NR&OR) &KL&KR&Pos&Width&_).
assert(Header:forall off,off<88 ->cell<>(tab+n2w off)%w).
{ intros off Small Eq;apply(f_equal w2n)in Eq;rewrite Yq in Eq by(pose proof(w2n_lt ns);lia);lia. }
apply(Yd5C s t tab i next size stride ks ns ord pos cap value ret M T V Head Nz Ix P Layout Call cell).
- destruct KS as[K|K];[left;lia|right];assert(Bd:w2n i*stride<=cap*stride)by(apply N.mul_le_mono_r;lia).
rewrite N.mul_add_distr_r,N.mul_1_l in K;lia.
- apply(YbkX tab ns ord cap i cell(proj1 Layout)Ix);unfold Yxq;lia.
- intro Eq;apply(f_equal w2n)in Eq;rewrite(YPT ord pos cap OR ltac:(lia))in Eq;lia.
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
Import QT QU QN QBQ QQ.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QiF Qaa Qad QN QT Qa7 QaZ Qap Qbe QgI QeE QdQ Qab QDu.
Import Parameters.
Import Qiy QwX Qa9.
Import alignment.
Import Qat QYL Qhl QwX QEB QabM QaaG QaaF Qau QaAc QHF.
Lemma Yd5Z {F}(s t:state 64 F)r pos next bit ret:let a:=table_arrays_at r in let tab:=Yo r in let ks:=array_keys a in let ns:=array_nodes a in let ord:=array_order a in let size:=Yaw r in let stride:=table_stride r in let cap:=Yde a in YdN s tab ks ns ord pos size stride cap ->Ydd s tab(n2w 0)next cap stride ->w2n next<=cap ->mapped s ->Ya s(strlit "t")tab ->Ya s(strlit "bit")bit ->evaluate(Yh guestFn_htab_new_internal,s)=(Some(panSem.Return ret),t) ->forall base bytes cell,YoY base bytes tab ks ns ord cap stride ->YD base bytes cell ->memory t cell=memory s cell.
Proof.
intros a tab ks ns ord size stride cap Layout Head B M T Bit Run.
pose proof Layout as(R&KF&KN&P&W&Len&Str&Key&Ns&Count&Ord).
assert(U:YEg s tab next(n2w cap))by(intros off v Cases;apply Head;destruct Cases as[Eq|[Eq|Eq]];auto).
assert(C:w2n(n2w cap:word 64)=cap)by(rewrite w2n_n2w,N.mod_small;[reflexivity|destruct R as(_&N&End);change(w2n Yy)with 2952790016 in End;change(dimword 64)with 18446744073709551616;lia]).
destruct(YbXG s t tab ns next(n2w cap)bit ret(proj1 M)T Bit U ltac:(now rewrite C)Ns Run)as(Id&Mem).
intros base bytes cell(HT&KS&NS&OS) (Lo&Hi);unfold YU in HT,NS.
rewrite Mem,YXg.
- destruct(decide _)as[Eq|Diff];[apply(f_equal w2n)in Eq;rewrite Yq in Eq by(destruct R as(H&_);pose proof(w2n_lt ns);lia);destruct R as(H&_);lia|reflexivity].
- apply(YbkX tab ns ord cap next cell R B);unfold Yxq;lia.
Qed.
Theorem Yd5a {F}(s t:state 64 F)r pos next i rest live bit ret:let a:=table_arrays_at r in let tab:=Yo r in let ks:=array_keys a in let ns:=array_nodes a in let ord:=array_order a in let size:=Yaw r in let stride:=table_stride r in let cap:=Yde a in sourceBase<=w2n tab ->aligned 3 ns ->YdN s tab ks ns ord pos size stride cap ->Ydd s tab i next cap stride ->Yw2 s tab ns next live(i::rest) ->w2n next<=cap ->mapped s ->Ya s(strlit "t")tab ->Ya s(strlit "bit")bit ->evaluate(Yh guestFn_htab_new_internal,s)=(Some(panSem.Return ret),t) ->forall base bytes cell,YoY base bytes tab ks ns ord cap stride ->YD base bytes cell ->memory t cell=memory s cell.
Proof.
intros a tab ks ns ord size stride cap Low Al Layout Head(Free&ND&All&Link&Tail)Max M T Bit Run.
inversion All as[|? ? [Ix Dead]Others];subst;inversion ND as[|? ? Fresh Unique];subst.
assert(Nz:i<>n2w 0)by(intro E;rewrite E in Ix;change(0<0<w2n next)in Ix;lia).
assert(B:w2n i<=cap)by lia.
assert(L:YkV s ns i 0(YrD rest))by(split;[exact Link|exact(Yd50 s r i M Low Al(proj1 Layout)B)]).
pose proof Layout as(R&KF&KN&P&W&Len&Str&Key&Ns&Count&Ord).
destruct(Yd0u s t tab ns ord i(YrD rest)cap bit ret R B(proj1 M)T Bit Free Nz L Ns Run)as(Id&Mark&Fields&Old&Orders).
destruct(Yd0t s t tab ns i(YrD rest)bit ret(proj1 M)T Bit Free Nz L Ns Run)as(_&_&Mem).
intros base bytes cell(HT&KS&NS&OS) (Lo&Hi);unfold YU in HT,NS.
rewrite Mem,YXg.
- destruct(decide _)as[Eq|Diff];[apply(f_equal w2n)in Eq;rewrite Yq in Eq by(destruct R as(H&_);pose proof(w2n_lt ns);lia);destruct R as(H&_);lia|reflexivity].
- apply(YbkX tab ns ord cap i cell R B);unfold Yxq;lia.
Qed.
End Qabh.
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
Import QT QU QN Qax QQ Qjj.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import Qae QiF Qaa QN QT Qt2 Qa7 Qbg Qap Qbe QgI QeE QAI QdQ Qab QDu.
Import Parameters.
Import QwX Qa9.
Import alignment.
Import Qat QYL Qhl QwX QRn QAI QabM QZh QabQ Qau QaDs Qabh.
Theorem Yd5b {F}(s t:state 64 F)r count frontier live nl rest n p d ret:let a:=table_arrays_at r in let tab:=Yo r in let ks:=array_keys a in let ns:=array_nodes a in let ord:=array_order a in let size:=Yaw r in let stride:=table_stride r in let cap:=Yde a in let ni:=YUU frontier rest in let next:=YVd frontier rest in sourceBase<=w2n tab ->aligned 3 ns ->YdN s tab ks ns ord count size stride cap ->Ydd s tab(YrD rest)frontier cap stride ->Yw2 s tab ns frontier(fun j=>live j \/j=nl)rest ->w2n frontier<=cap ->w2n next<=cap+1 ->live n ->w2n ni<=cap ->w2n nl<=cap ->w2n n<=cap ->w2n p<=cap ->mapped s ->Ya s(strlit "t")tab ->Ya s(strlit "d")d ->Ya s(strlit "nl")nl ->Ya s(strlit "n")n ->Ya s(strlit "p")p ->evaluate(Ypc,s)=(Some(panSem.Return ret),t) ->forall base bytes cell,YoY base bytes tab ks ns ord cap stride ->YD base bytes cell ->memory t cell=memory s cell.
Proof.
intros a tab ks ns ord size stride cap ni next Low Al Layout Head Pool Max Max' Ln BI BL BN BP M T Bit L N P Run;pose proof(proj1 M)as Code.
change Ypc with(DecCall(strlit "ni")One(strlit "htab_new_internal")[Var Local(strlit "t");Var Local(strlit "d")]Yvo)in Run.
destruct(Ybd _ _ _ _ _ _ _ _ Run)as(vs&pc&ls&sh&id&z&fin&Args&Look&Call&Tail& ->).
cbn[extra.OPT_MMAP eval]in Args;rewrite T,Bit in Args;injection Args as<-.
assert(Fn:FLOOKUP Yi(strlit "htab_new_internal")=Some([(strlit "t",One);(strlit "bit",One)],(Yh guestFn_htab_new_internal,One)))by(vm_compute;reflexivity).
unfold lookup_code in Look;rewrite Code,Fn in Look;destruct(_&&_)%bool in Look;[injection Look as<- <- <-|discriminate Look].
lazymatch type of Call with evaluate(_,?st)=_=>set(entry:=st)in*end.
destruct(Yd56 entry z r count frontier live nl rest d id Low Al Layout Head(Yd4Q s entry _ _ _ _ _ eq_refl eq_refl Pool)Max M eq_refl eq_refl Call)as(-> &Lay&H&New).
lazymatch type of Tail with evaluate(_,?st)=_=>set(pre:=st)in*end.
assert(PoolPre:Yw2 pre tab ns next(Ylh live ni nl)(tl rest))by(exact(Yd4Q z pre _ _ _ _ _ eq_refl eq_refl New)).
assert(Tp:Ya pre(strlit "t")tab)by(apply Yat;[discriminate|exact T]).
assert(Ip:Ya pre(strlit "ni")ni)by(apply YaS).
assert(Lp:Ya pre(strlit "nl")nl)by(apply Yat;[discriminate|exact L]).
assert(Np:Ya pre(strlit "n")n)by(apply Yat;[discriminate|exact N]).
assert(Pp:Ya pre(strlit "p")p)by(apply Yat;[discriminate|exact P]).
intros base bytes cell Apart Own.
transitivity(memory pre cell).
- pose proof Lay as(R&_&_&_&_&_&_&_&Ns&_).
assert(Read:eval pre(Ye9 40)=Some(ValWord ns))by(exact(YdB pre tab 40 ns Tp(proj1 Ns)(proj2 Ns))).
destruct Apart as(HT&_&NS&_);destruct Own as(Lo&Hi);unfold YU in HT,NS.
assert(Root:cell<>(tab+n2w 56)%w).
{ intro Eq;apply(f_equal w2n)in Eq;change(Ynf tab ns ord cap)in R;destruct R as(HR&_);rewrite Yq in Eq by(pose proof(w2n_lt ns);lia);lia. }
assert(Area:QHF.Yxq cell ns((cap+1)*32))by(unfold QHF.Yxq;lia).
exact(YbkZ pre fin tab ns ord cap ni nl n p ret cell R Root Area BI BL BN BP Tp Read Ip Lp Np Pp Tail).
- change(memory z cell=memory entry cell);destruct rest as[|j tail].
+exact(Yd5Z entry z r count frontier d _ Layout Head Max M eq_refl eq_refl Call base bytes cell Apart Own).
+exact(Yd5a entry z r count frontier j tail(fun j=>live j \/j=nl)d _ Low Al Layout Head(Yd4Q s entry _ _ _ _ _ eq_refl eq_refl Pool)Max M eq_refl eq_refl Call base bytes cell Apart Own).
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
Import QT QU QN Qax QQ.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QiF QN QT Qa7 Qbg Qap Qbe QgI QAI Qab QDu.
Import Parameters.
Import QwX Qa9.
Import alignment.
Import Qat QYL Qhl QwX QND Q4a Q30 QAI QZh QabS QabM Qau Qabg Qabi.
Theorem Yd5c {F}(s t:state 64 F)r pos frontier live tag i rest root n p d value ret:let a:=table_arrays_at r in let ns:=array_nodes a in let tab:=Yo r in let size:=Yaw r in let ord:=array_order a in let cap:=Yde a in let ni:=YUU frontier rest in sourceBase<=w2n tab ->aligned 3 ns ->0<w2n pos ->YsP s r pos frontier live tag(i::rest)root ->live n ->insertion_parent live tag(Ymz s ns)root d p n ->w2n d<w2n(tag n) ->mapped s ->Ya s(strlit "t")tab ->Ya s(strlit "d")d ->FLOOKUP(locals s)(strlit "value")=Some(Val value) ->Ya s(strlit "n")n ->Ya s(strlit "p")p ->evaluate(YjD,s)=(Some(panSem.Return ret),t) ->forall base bytes cell,YoY base bytes tab(array_keys a)ns ord cap(table_stride r) ->YD base bytes cell ->memory t cell=memory s cell.
Proof.
intros a ns tab size ord cap ni Low Al Pos Row Sub Path Cut M T D V N P Run.
destruct(Yd51 s t r pos frontier live tag i rest root n p d value ret Low Al Pos Row Sub Path Cut M T D V N P Run)as(Journal&Balance&NewMax).
destruct Row as(Lay&Head&Pool&Bal&Nx&Bound&Linked&_).
pose proof Pool as(_&_&All&_);inversion All as[|? ? [Ix _]Others];subst.
change(0<w2n frontier<=cap)in Nx.
assert(Room:w2n pos<cap)by(unfold YuK in Bal;assert(E:(w2n pos=?0)=false)by(apply N.eqb_neq;lia);rewrite E in Bal;lia).
assert(BI:w2n ni<=cap)by(destruct rest as[|j tail];[exact(proj2 Nx)|inversion Others as[|? ? [J _]_];subst;unfold ni,YUU;lia]).
assert(BN:w2n n<=cap)by(pose proof(Bound _ Sub);lia).
assert(BP:w2n p<=cap)by(destruct Path as[(-> &_)|(Alive&_)];[apply N.le_0_l|pose proof(Bound _ Alive);lia]).
change YjD with(DecCall(strlit "nl")One(strlit "htab_new_leaf")[Var Local(strlit "t");Var Local(strlit "key");Var Local(strlit "value")]Ypc)in Run.
destruct(Ybd _ _ _ _ _ _ _ _ Run)as(vs&pc&ls&sh&id&z&fin&Args&Look&Call&Tail& ->).
cbn[extra.OPT_MMAP eval]in Args;rewrite T,V in Args;destruct(FLOOKUP(locals s)(strlit "key"));[injection Args as<-|discriminate Args].
assert(Fn:FLOOKUP Yi(strlit "htab_new_leaf")=Some([(strlit "t",One);(strlit "key",One);(strlit "value",One)],(Yh guestFn_htab_new_leaf,One)))by(vm_compute;reflexivity).
unfold lookup_code in Look;rewrite(proj1 M),Fn in Look;destruct(_&&_)%bool in Look;[injection Look as<- <- <-|discriminate Look].
lazymatch type of Call with evaluate(_,?st)=_=>set(entry:=st)in*end.
destruct(Yd58 entry z r pos frontier i rest live value id Low Al Lay Head(Yd4Q s entry _ _ _ _ _ eq_refl eq_refl Pool)(proj2 Nx)Room M eq_refl eq_refl Call)as(-> &G&Lz&Hz&Pz).
lazymatch type of Tail with evaluate(_,?st)=_=>set(pre:=st)in*end.
assert(PoolPre:Yw2 pre tab ns frontier(fun j=>live j \/j=i)rest)by(exact(Yd4Q z pre _ _ _ _ _ eq_refl eq_refl Pz)).
assert(Mp:mapped pre)by(exact(YI _ entry _ _ Call M)).
assert(Tp:Ya pre(strlit "t")tab)by(apply Yat;[discriminate|exact T]).
assert(Dp:Ya pre(strlit "d")d)by(apply Yat;[discriminate|exact D]).
assert(Ip:Ya pre(strlit "nl")i)by(apply YaS).
assert(Np:Ya pre(strlit "n")n)by(apply Yat;[discriminate|exact N]).
assert(Pp:Ya pre(strlit "p")p)by(apply Yat;[discriminate|exact P]).
change(w2n(YVd frontier rest)<=cap)in NewMax.
assert(Fit:w2n(YVd frontier rest)<=cap+1)by lia.
assert(IL:w2n i<=cap)by lia.
intros base bytes cell Apart Own;transitivity(memory pre cell).
- exact(Yd5b pre fin r(pos+n2w 1)%w frontier live i rest n p d ret Low Al Lz Hz PoolPre(proj2 Nx)Fit Sub BI IL BN BP Mp Tp Dp Ip Np Pp Tail base bytes cell Apart Own).
- change(memory z cell=memory entry cell).
assert(Nz:i<>n2w 0)by(intro E;rewrite E in Ix;change(0<0<w2n frontier)in Ix;lia).
exact(Yd5Y entry z tab i frontier size(table_stride r)(array_keys a)ns ord pos cap value _ M eq_refl eq_refl Head Nz IL Room Lay Call base bytes cell Apart Own).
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
Import QT QU QN QQ Qhg.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QiF QN QT Qt2 Qa7 Qap Qbe QgI QAI QdH.
Import Q6R Q4a Q30.
Import alignment.
Import Parameters.
Import QaBk Q8B QnW QaBh QBn Qab QaCI QaBo QnD.
Import alignment.
Import Parameters.
Import QND QabM QEe Qat Qa9 Qabj Qau.
Theorem Yd5d {F}(s t:state 64 F)r pos frontier live tag i rest root d value key side leaf ret:let a:=table_arrays_at r in let ns:=array_nodes a in let tab:=Yo r in let size:=Yaw r in let ord:=array_order a in let cap:=Yde a in let ni:=YUU frontier rest in let bits:=(n2w size*n2w 8)%w in let stored:=fun j=>slot_address(array_keys a)j(table_stride r)in sourceBase<=w2n tab ->aligned 3 ns ->0<w2n pos ->YsP s r pos frontier live tag(i::rest)root ->YBZ tab ord cap key size ->w2n key+size<=dimword 64 ->mapped s ->Ya s(strlit "t")tab ->Ya s(strlit "d")d ->FLOOKUP(locals s)(strlit "value")=Some(Val value) ->Ya s(strlit "key")key ->w2n d<w2n bits ->tag leaf=bits ->Ydj s key d=Some side ->Ydj s(stored leaf)d=Some(negb side) ->(forall q,w2n q<w2n d ->Ydj s key q=Ydj s(stored leaf)q) ->lookup_path(Yvz s ns key tag)(fun j=>j=n2w 0 \/tag j=bits)root leaf ->evaluate(YE7 YjD,s)=(Some(panSem.Return ret),t) ->forall base bytes cell,YoY base bytes tab(array_keys a)ns ord cap(table_stride r) ->YD base bytes cell ->memory t cell=memory s cell.
Proof.
intros a ns tab size ord cap ni bits stored Low Al Pos Row Above SR M T D V Key Cut Leaf Query Opp Earlier Path Run.
pose proof Row as(Lay&Head&Pool&Bal&Nx&Before& (Index&_) &Parts&Prefix).
change(YNi s ns live tag stored(n2w(size*8)))in Parts;change(YSk s ns live tag stored(n2w(size*8)))in Prefix;rewrite<-word_mul_n2w in Parts,Prefix;fold bits in Parts,Prefix.
pose proof Index as((Lo&NR&OR) &_&_&_& [ND NV] &_& [RD RV] & (Tree&Top&_) &_).
assert(NZ:forall j,live j ->j<>n2w 0)by(intros j L Eq;specialize(Before j L);rewrite Eq in Before;change(0<0<w2n frontier)in Before;lia).
destruct(YbbE s t YjD ns root bits live tag d key stored leaf ret NZ Tree Top D Cut Key Leaf Parts ltac:(rewrite Query,Opp;destruct side;discriminate)Path(YdB s tab 40 ns T ND NV)(YdB s tab 56 root T RD RV)Run)as(u&fin& (n&p&I&L&P&Par&Strict&Located) &Fr&Loc&Tail&Final).
assert(Tu:Ya u(strlit "t")tab)by(unfold Ya;rewrite(Loc(strlit "t")eq_refl ltac:(discriminate)ltac:(discriminate)ltac:(discriminate));exact T).
assert(Du:Ya u(strlit "d")d)by(unfold Ya;rewrite(Loc(strlit "d")eq_refl ltac:(discriminate)ltac:(discriminate)ltac:(discriminate));exact D).
assert(Vu:FLOOKUP(locals u)(strlit "value")=Some(Val value))by(rewrite(Loc(strlit "value")eq_refl ltac:(discriminate)ltac:(discriminate)ltac:(discriminate));exact V).
assert(Ku:Ya u(strlit "key")key)by(unfold Ya;rewrite(Loc(strlit "key")eq_refl ltac:(discriminate)ltac:(discriminate)ltac:(discriminate));exact Key).
assert(Facts:YEQ s ns bits live tag stored n leaf d side).
{ split;[exact Located|split;[exact Leaf|split;[exact Parts|split;[exact Prefix|]]]].
intros x X Desc;rewrite(Prefix n x leaf L X Leaf Desc Located d Strict);exact Opp. }
assert(Ru:YsP u r pos frontier live tag(i::rest)root).
{ apply(YMe s u);[exact(f_equal(@memory 64 F)Fr)|exact(f_equal(@memaddrs 64 F)Fr)|exact(f_equal(@be 64 F)Fr)|exact Row]. }
assert(Fu:YEQ u ns bits live tag stored n leaf d side)by(change(YEQ(Yj u)ns bits live tag stored n leaf d side);rewrite Fr;exact Facts).
assert(Ju:insertion_parent live tag(Ymz u ns)root d p n)by(change(insertion_parent live tag(Ymz(Yj u)ns)root d p n);rewrite Fr;exact Par).
assert(Qu:Ydj u key d=Some side)by(change(Ydj(Yj u)key d=Some side);rewrite Fr;exact Query).
assert(Eu:forall q,w2n q<w2n d ->Ydj u key q=Ydj u(stored leaf)q)by(change(forall q,w2n q<w2n d ->Ydj(Yj u)key q=Ydj(Yj u)(stored leaf)q);rewrite Fr;exact Earlier).
assert(Mu:mapped u)by(change(mapped(Yj u));rewrite Fr;exact M).
intros base bytes cell Apart Own.
rewrite<-(f_equal(@memory 64 F)Final:memory fin=memory t).
transitivity(memory u cell);[exact(Yd5c u fin r pos frontier live tag i rest root n p d value ret Low Al Pos Ru L Ju Strict Mu Tu Du Vu I P Tail base bytes cell Apart Own)|].
now rewrite(f_equal(@memory 64 F)Fr:memory u=memory s).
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
Import QT QU QN QQ Qhg.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QiF QN QT Qa7 Qbg Qap Qbe QgI QdH.
Import Q6R.
Import alignment.
Import Parameters.
Import Q8B QaBh QnD QOC QQO Qab Qeg QND Qabf QEe Qat Qa9 Qabk Qau.
Theorem Yd5e {F}(s t:state 64 F)r pos frontier live tag i rest root value key leaf ret:let a:=table_arrays_at r in let nodes:=array_nodes a in let tab:=Yo r in let size:=Yaw r in let order:=array_order a in let cap:=Yde a in let stored:=fun j=>slot_address(array_keys a)j(table_stride r)in let bits:=(n2w size*n2w 8)%w in sourceBase<=w2n tab ->aligned 3 nodes ->0<w2n pos ->YsP s r pos frontier live tag(i::rest)root ->YBZ tab order cap key size ->w2n key+size<=dimword 64 ->mapped s ->Ya s(strlit "t")tab ->FLOOKUP(locals s)(strlit "value")=Some(Val value) ->Ya s(strlit "key")key ->Ya s(strlit "klen")(n2w size) ->YlI size ->Ya s(strlit "leaf")leaf ->live leaf ->tag leaf=bits ->eval s Yps=Some(ValWord(stored leaf)) ->lookup_path(Yvz s nodes key tag)(fun j=>j=n2w 0 \/tag j=bits)root leaf ->evaluate(Yq4,s)=(Some(panSem.Return ret),t) ->forall base bytes cell,YoY base bytes tab(array_keys a)nodes order cap(table_stride r) ->YD base bytes cell ->memory t cell=memory s cell.
Proof.
intros a nodes tab size order cap stored bits Low Al Pos Row Above SR M T V Key Len Width Leaf Live Tag A Path Run.
destruct(YbcA s t(stored leaf)key size ret M Key A Len Width Run)as[(f&w&fin&Ne&Up&Frame)|(f&g&d&fin&side&Small&Side&Opp&Earlier&New&Frame)].
- lazymatch type of Up with evaluate(_,?st)=_=>set(pre:=st)in Up end.
assert(Ru:YsP pre r pos frontier live tag(i::rest)root)by(exact(YMe s pre _ _ _ _ _ _ _ eq_refl eq_refl eq_refl Row)).
assert(Tu:Ya pre(strlit "t")tab)by(unfold pre,Ya;cbn[set_clock set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact T).
assert(Iu:Ya pre(strlit "leaf")leaf)by(unfold pre,Ya;cbn[set_clock set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact Leaf).
assert(Vu:eval pre(Var Local(strlit "value"))=Some(Val value))by(unfold pre;cbn[eval set_clock set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact V).
pose proof(proj2(Yd5T pre fin r pos frontier live tag(i::rest)root leaf value ret Ru Live ltac:(rewrite<-word_mul_n2w;exact Tag)Tu Iu Vu Up))as Writes.
intros base bytes cell(HT&KS&NS&OS)Own.
rewrite(f_equal(@memory 64 F)Frame:memory t=memory fin);apply Writes.
intros(b&len&Seg&At);unfold YD in At,Own;unfold YU in HT,KS,NS,OS.
destruct Seg as[(-> & ->)|[(-> & ->)|[(-> & ->)|(-> & ->)]]];unfold tab,nodes,order,cap,a in*;lia.
- lazymatch type of New with evaluate(_,?st)=_=>set(pre:=st)in New end.
assert(Ru:YsP pre r pos frontier live tag(i::rest)root)by(exact(YMe s pre _ _ _ _ _ _ _ eq_refl eq_refl eq_refl Row)).
assert(Cut:w2n d<w2n bits)by(unfold bits;rewrite word_mul_n2w,w2n_n2w,N.mod_small;[exact Small|destruct Width as[[->|[->|[->| ->]]]| ->];reflexivity]).
assert(Tu:Ya pre(strlit "t")tab)by(unfold pre,Ya;cbn[set_clock set_var set_locals locals];rewrite !FLOOKUP_UPDATE;exact T).
assert(Ku:Ya pre(strlit "key")key)by(unfold pre,Ya;cbn[set_clock set_var set_locals locals];rewrite !FLOOKUP_UPDATE;exact Key).
assert(Vu:FLOOKUP(locals pre)(strlit "value")=Some(Val value))by(unfold pre;cbn[set_clock set_var set_locals locals];rewrite !FLOOKUP_UPDATE;exact V).
assert(Du:Ya pre(strlit "d")d)by apply YaS.
intros base bytes cell Apart Own;rewrite(f_equal(@memory 64 F)Frame:memory t=memory fin).
exact(Yd5d pre fin r pos frontier live tag i rest root d value key side leaf ret Low Al Pos Ru Above SR M Tu Du Vu Ku Cut Tag Side Opp Earlier Path New base bytes cell Apart Own).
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
Import QT QU QN Qax QQ Qjj Qhg.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QiF Qa1 QN QT Qt2 Qa7 Qbg Qap Qbe QgI Qe6 QaL QdH.
Import Q6R.
Import alignment.
Import Parameters.
Import Q8B QaBh QnD QOC QQO Qab QaCH QVX QsX Qy1 Qe6 Q7T Qeg QND QEe Qat Qa9 Qabl Qau.
Theorem Yd5f {F}(s t:state 64 F)r pos frontier live tag i rest root value key ret:let a:=table_arrays_at r in let nodes:=array_nodes a in let tab:=Yo r in let size:=Yaw r in let order:=array_order a in let cap:=Yde a in let keys:=array_keys a in let stride:=table_stride r in let stored:=fun j=>slot_address keys j stride in sourceBase<=w2n tab ->aligned 3 nodes ->0<w2n pos ->YsP s r pos frontier live tag(i::rest)root ->YBZ tab order cap key size ->w2n key+size<=dimword 64 ->mapped s ->Ya s(strlit "t")tab ->FLOOKUP(locals s)(strlit "value")=Some(Val value) ->Ya s(strlit "key")key ->YlI size ->evaluate(Yh guestFn_htab_set,s)=(Some(panSem.Return ret),t) ->forall base bytes cell,YoY base bytes tab keys nodes order cap stride ->YD base bytes cell ->memory t cell=memory s cell.
Proof.
intros a nodes tab size order cap keys stride stored Low Al Pos Row Above SR M T V K Width Run.
pose proof Row as(Lay&Head&Pool&Bal&Nx&Before& (Index&_) &Parts&Prefix).
pose proof Index as(R&_&Len&_&Ns&_&Root& (Tree&Top&_) &_).
pose proof Lay as(_&_&_&_&_&_&Str&Ks&_).
destruct(returned_decl _ _ _ _ _ _ _ Run)as(len&last1&Read&R1& ->).
change(eval s(Ye9 0)=Some len)in Read;rewrite(YdB _ _ _ _ T(proj1 Len) (proj2 Len))in Read;injection Read as<-.
destruct(returned_decl _ _ _ _ _ _ _ R1)as(str&last2&ReadS&R2& ->).
assert(T1:Ya(set_var(strlit "klen")(ValWord(n2w size))s)(strlit "t")tab)by(apply Yat;[discriminate|exact T]).
change(eval(set_var(strlit "klen")(ValWord(n2w size))s)(Ye9 8)=Some str)in ReadS.
rewrite(YdB _ _ _ _ T1(proj1 Str)(proj2 Str))in ReadS;injection ReadS as<-.
lazymatch type of R2 with evaluate(_,?st)=_=>set(before:=st)in*end.
assert(Tb:Ya before(strlit "t")tab)by(unfold before,Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;exact T).
destruct(Ybd _ _ _ _ _ _ _ _ R2)as(vs&b&ls&rt&val&z&u&A&L&Call&Tail& ->);clear Run R1 R2.
assert(Kb:Ya before(strlit "key")key)by(unfold before,Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;exact K).
cbn[extra.OPT_MMAP eval]in A;rewrite Tb,Kb in A;injection A as<-.
assert(Fn:FLOOKUP Yi(strlit "htab_find_leaf")=Some([(strlit "t",One);(strlit "key",One)],(Yh guestFn_htab_find_leaf,One)))by(vm_compute;reflexivity).
unfold lookup_code in L;change(code before)with(code s)in L;rewrite(proj1 M),Fn in L;destruct(_&&_)%bool in L;[|discriminate L].
injection L as B LS RT;subst b ls rt.
lazymatch type of Call with evaluate(_,?st)=_=>set(entry:=st)in*end.
destruct(YbcI entry z tab(n2w size)nodes root live tag key val eq_refl eq_refl Len Ns Root Tree Top Call)as(leaf& -> &Valid&Path).
destruct(YbY2 entry z tab(n2w size)nodes root live tag _ eq_refl Len Ns Root Tree Top Call)as(other&Eq&_&Terminal);injection Eq as<-.
assert(NZ:leaf<>n2w 0)by(intro Eq;pose proof(Before leaf Valid)as B;rewrite Eq in B;change(0<0<w2n frontier)in B;lia).
destruct Terminal as[Zero|Tag];[contradiction|].
pose proof(Yzz entry z _(proj1 M)Call)as Frame.
destruct(returned_decl _ _ _ _ _ _ _ Tail)as(keyptr&last&KR&End& ->).
lazymatch type of KR with eval ?q _=_=>set(lookup_end:=q)in*end.
assert(Tl:Ya lookup_end(strlit "t")tab)by(unfold lookup_end,before,Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;exact T).
assert(KSlot:Yan lookup_end tab 32 keys)by(change(Yan(Yj z)tab 32 keys);rewrite Frame;exact Ks).
change(eval lookup_end(Ye9 32)=Some keyptr)in KR;rewrite(YdB _ _ _ _ Tl(proj1 KSlot)(proj2 KSlot))in KR;injection KR as<-.
lazymatch type of End with evaluate(_,?st)=_=>set(st0:=st)in*end.
assert(F0:Yj st0=Yj s)by exact Frame.
assert(L:Ya st0(strlit "leaf")leaf)by(unfold st0,lookup_end,Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;reflexivity).
change(evaluate(Seq(If YmZ Yqr panLang.Skip)Yq4,st0)=(Some(panSem.Return ret),last))in End.
rewrite evaluate_eqn in End;cbn[evaluate_body]in End;rewrite fix_clock_evaluate,(evaluate_eqn(If _ _ _))in End;cbn[evaluate_body]in End.
assert(Z:eval st0 YmZ=Some(ValWord(n2w 0))).
{ cbn[YmZ eval];rewrite L;cbn[ValWord word_cmp];destruct(bool_decide(leaf=n2w 0))eqn:Q;[apply bool_decide_spec in Q;contradiction|reflexivity]. }
rewrite Z in End;change(negb(bool_decide((n2w 0:word 64)=n2w 0)))with false in End.
rewrite(evaluate_eqn panLang.Skip)in End;cbn[evaluate_body]in End.
assert(Adr:eval st0 Yps=Some(ValWord(stored leaf))).
{ unfold Yps,st0,lookup_end,before;cbn[eval extra.OPT_MMAP set_var set_locals locals];rewrite !FLOOKUP_UPDATE.
change(Some(ValWord(keys+(leaf*n2w stride+n2w 0))%w)=Some(ValWord(slot_address keys leaf stride))).
unfold slot_address,byte_offset;rewrite(proj1 WORD_ADD_0),<-(n2w_w2n leaf)at 1;rewrite word_mul_n2w;reflexivity. }
intros base bytes cell Apart Own;change(memory last cell=memory s cell);rewrite<-(f_equal(@memory 64 F)F0:memory st0=memory s).
refine(Yd5e st0 last r pos frontier live tag i rest root value key leaf ret _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ base bytes cell Apart Own).
- exact Low.
- exact Al.
- exact Pos.
- apply(YMe s st0);[exact(f_equal(@memory 64 F)F0)|exact(f_equal(@memaddrs 64 F)F0)|exact(f_equal(@be 64 F)F0)|exact Row].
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
- change(lookup_path(Yvz(Yj st0)nodes key tag)(fun j=>j=n2w 0 \/tag j=(n2w size*n2w 8)%w)root leaf);rewrite F0;exact Path.
- exact End.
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
Import QT QU QN Qax QQ QZ Qam.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QiF Qaa QaK Qa1 Qam QN QT Qa7 Qbg QaZ Qap Qbe QgI QeE Qe6 QaL QdQ Qy1 Qdr QsX Qab QCx Qm8 Qau QaDi QHF.
Lemma Yd5g {F} (s t:state 64 F)tab idx size stride keys nodes order pos cap value ret:mapped s ->Ya s(strlit "t")tab ->FLOOKUP(locals s)(strlit "value")=Some(Val value) ->Ydd s tab(n2w 0)idx cap stride ->w2n idx<=cap ->w2n pos<cap ->YdN s tab keys nodes order pos size stride cap ->evaluate(Yqr,s)=(Some(panSem.Return ret),t) ->forall base bytes cell,YoY base bytes tab keys nodes order cap stride ->YD base bytes cell ->memory t cell=memory s cell.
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
destruct(Y7P entry z tab idx size stride keys nodes order pos cap value val M eq_refl eq_refl Head Ix Bound Layout Call)as(Id&G&H&Lay).
subst val;lazymatch type of Tail with evaluate(_,?st)=_=>set(pre:=st)in*end.
assert(Tp:Ya pre(strlit "t")tab)by(apply Yat;[discriminate|exact T]).
destruct(Yc4 _ _ _ _ _ _ Tail)as(post&Put&End).
destruct(YbT pre post _(Var Local(strlit "nl"))_ _(Ybj pre _ _(n2w 56)Tp) (YaS _ _ _)Put)as(_&_&Else).
rewrite evaluate_eqn in End;cbn[evaluate_body eval]in End;destruct(_<=?_)in End;[injection End as<- <-|discriminate].
intros base bytes cell(HT&KS&NS&OS) (Lo&Hi).
unfold YU in HT,KS,NS,OS;pose proof Layout as((HR&NR&OR) &KL&KR&Pos&Width&_).
assert(Header:forall off,off<88 ->cell<>(tab+n2w off)%w).
{ intros off Small Eq;apply(f_equal w2n)in Eq;rewrite Yq in Eq by(pose proof(w2n_lt nodes);lia);lia. }
change(memory post cell=memory s cell);rewrite Else by(apply Header;lia).
apply(YbkF entry z tab idx size stride keys nodes order pos cap value _ M eq_refl eq_refl Head Ix Bound Layout Call cell).
- destruct KS as[K|K];[left;lia|right];pose proof(N.mul_le_mono_r _ _ stride Ix);rewrite N.mul_add_distr_r,N.mul_1_l in K;lia.
- apply(YbkX tab nodes order cap idx cell(proj1 Layout)Ix);unfold Yxq;lia.
- intro Eq;apply(f_equal w2n)in Eq;rewrite(YPT order pos cap OR Pos)in Eq;lia.
- apply Header;lia.
- apply Header;lia.
Qed.
Theorem Yd5h {F} (s t:state 64 F)tab idx size stride keys nodes order pos cap value ret:mapped s ->Ya s(strlit "t")tab ->FLOOKUP(locals s)(strlit "value")=Some(Val value) ->YeB s tab ->Ydd s tab(n2w 0)idx cap stride ->w2n idx<=cap ->w2n pos<cap ->YdN s tab keys nodes order pos size stride cap ->evaluate(Yh guestFn_htab_set,s)=(Some(panSem.Return ret),t) ->forall base bytes cell,YoY base bytes tab keys nodes order cap stride ->YD base bytes cell ->memory t cell=memory s cell.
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
pose proof(YaZC entry z tab val eq_refl Empty Call)as ->.
pose proof(Yzz entry z _(proj1 M)Call)as Frame.
assert(Mem:memory z=memory s)by exact(f_equal(@memory 64 F)Frame).
assert(Gl:globals z=globals s)by exact(f_equal(@globals 64 F)Frame).
pose proof(proj1(evaluate_invariants _ _ _ _ Call))as Dom;change(memaddrs z=memaddrs s)in Dom.
destruct(returned_decl _ _ _ _ _ _ _ Tail)as(kptr&fin&_&Branch& ->).
lazymatch type of Branch with evaluate(_,?st)=_=>set(st0:=st)in*end.
assert(T0:Ya st0(strlit "t")tab)by(unfold st0,Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;exact Tb).
assert(V0:FLOOKUP(locals st0)(strlit "value")=Some(Val value))by(unfold st0,before;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;exact V).
assert(Zero:Ya st0(strlit "leaf") (n2w 0))by(unfold st0,Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;reflexivity).
assert(G:eval st0 YmZ=Some(ValWord(n2w 1)))by(cbn[YmZ eval];rewrite Zero;reflexivity).
lazymatch type of Branch with evaluate(Seq _ ?other,_) =_=>change(evaluate(Seq(If YmZ Yqr panLang.Skip)other,st0)=(Some(panSem.Return ret),fin))in Branch end.
rewrite evaluate_eqn in Branch;cbn[evaluate_body]in Branch;rewrite fix_clock_evaluate,(evaluate_eqn(If _ _ _))in Branch;cbn[evaluate_body]in Branch;rewrite G in Branch.
change(negb(bool_decide((n2w 1:word 64)=n2w 0)))with true in Branch.
destruct(evaluate(Yqr,st0))as[[r|]finish]eqn:R;[injection Branch as -> ->|exact(False_ind _(YaaI st0 finish R))].
assert(Head0:Ydd st0 tab(n2w 0)idx cap stride)by(unfold Ydd,Yl;change(memaddrs st0)with(memaddrs z);change(memory st0)with(memory z);rewrite Dom,Mem;exact Head).
assert(Layout0:YdN st0 tab keys nodes order pos size stride cap)by(change(YdN z tab keys nodes order pos size stride cap);unfold YdN,Yan,Yl;rewrite Dom,Mem;exact Layout).
intros base bytes cell Apart Within;change(memory fin cell=memory s cell);rewrite<-Mem.
exact(Yd5g st0 fin tab idx size stride keys nodes order pos cap value ret(YI _ entry _ _ Call M)T0 V0 Head0 Ix Bound Layout0 R base bytes cell Apart Within).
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
Import QT QU QN Qax QQ Qam.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QiF Qaa QaK Qam QN QT Qa7 Qbg QaZ Qap Qbe QgI QeE Qe6 QdQ Qab QDu.
Import Parameters.
Import QwX Qa9.
Import alignment.
Import Qat QYL Qhl Qm8 QwX Q1y QZh QabW QHF Qau.
Theorem Yd5i {F}(s t:state 64 F)r next i rest value ret:let a:=table_arrays_at r in let tab:=Yo r in let ks:=array_keys a in let ns:=array_nodes a in let ord:=array_order a in let size:=Yaw r in let stride:=table_stride r in let cap:=Yde a in sourceBase<=w2n tab ->aligned 3 ns ->YdN s tab ks ns ord(n2w 0)size stride cap ->Ydd s tab i next cap stride ->Yw2 s tab ns next(fun _=>False)(i::rest) ->YuK(n2w 0)next(i::rest) ->w2n next<=cap ->mapped s ->Ya s(strlit "t")tab ->FLOOKUP(locals s)(strlit "value")=Some(Val value) ->evaluate(Yqr,s)=(Some(panSem.Return ret),t) ->forall base bytes cell,YoY base bytes tab ks ns ord cap stride ->YD base bytes cell ->memory t cell=memory s cell.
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
assert(PoolEn:Yw2 entry tab ns next(fun _=>False)(i::rest))by(exact(Yd4Q s entry _ _ _ _ _ eq_refl eq_refl Pool)).
destruct(Yd4a entry z r next i rest value val Low Align Layout Head PoolEn Bal Max M eq_refl eq_refl Call)as(Id&G&Lay&H&New&B&Tag&Cell&Back&Parent).
subst val;lazymatch type of Tail with evaluate(_,?st)=_=>set(pre:=st)in*end.
assert(Tp:Ya pre(strlit "t")tab)by(apply Yat;[discriminate|exact T]).
destruct(Yc4 _ _ _ _ _ _ Tail)as(post&Put&End).
destruct(YbT pre post _(Var Local(strlit "nl"))_ _(Ybj pre _ _(n2w 56)Tp) (YaS _ _ _)Put)as(_&_&Else).
rewrite evaluate_eqn in End;cbn[evaluate_body eval]in End;destruct(_<=?_)in End;[injection End as<- <-|discriminate].
intros base bytes cell(HT&KS&NS&OS) (Lo&Hi).
unfold YU in HT,KS,NS,OS;pose proof Layout as((HR&NR&OR) &KL&KR&Pos&Width&_).
assert(Header:forall off,off<88 ->cell<>(tab+n2w off)%w).
{ intros off Small Eq;apply(f_equal w2n)in Eq;rewrite Yq in Eq by(pose proof(w2n_lt ns);lia);lia. }
change(memory post cell=memory s cell);rewrite Else by(apply Header;lia).
assert(Nz:i<>n2w 0)by(intro E;rewrite E in Inside;change(0<0<w2n next)in Inside;lia).
apply(Yd5C entry z tab i next size stride ks ns ord(n2w 0)cap value _ M eq_refl eq_refl Head Nz ltac:(lia)ltac:(change(0<cap);lia)Layout Call cell).
- destruct KS as[K|K];[left;lia|right];assert(Bd:w2n i*stride<=cap*stride)by(apply N.mul_le_mono_r;lia).
rewrite N.mul_add_distr_r,N.mul_1_l in K;lia.
- apply(YbkX tab ns ord cap i cell(proj1 Layout)ltac:(lia));unfold Yxq;lia.
- intro Eq;apply(f_equal w2n)in Eq;rewrite(YPT ord(n2w 0)cap OR(N.le_0_l _))in Eq;change(w2n(n2w 0:word 64))with 0 in Eq;lia.
- apply Header;lia.
- apply Header;lia.
Qed.
End Qabo.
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
Import QT QU QN Qax QQ QZ.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QiF Qa1 QN QT Qa7 Qap Qbe QgI QeE Qe6 QaL QdQ Qy1 Qdr QsX Qab QDu.
Import Parameters.
Import QwX Qa9.
Import alignment.
Import Qat QYL Qhl QwX QZh Qdr Qabo Qau.
Theorem Yd5j {F}(s t:state 64 F)r next i rest value ret:let a:=table_arrays_at r in let tab:=Yo r in let ks:=array_keys a in let ns:=array_nodes a in let ord:=array_order a in let size:=Yaw r in let stride:=table_stride r in let cap:=Yde a in sourceBase<=w2n tab ->aligned 3 ns ->YdN s tab ks ns ord(n2w 0)size stride cap ->Ydd s tab i next cap stride ->Yw2 s tab ns next(fun _=>False)(i::rest) ->YuK(n2w 0)next(i::rest) ->w2n next<=cap ->mapped s ->Ya s(strlit "t")tab ->FLOOKUP(locals s)(strlit "value")=Some(Val value) ->YeB s tab ->evaluate(Yh guestFn_htab_set,s)=(Some(panSem.Return ret),t) ->forall base bytes cell,YoY base bytes tab ks ns ord cap stride ->YD base bytes cell ->memory t cell=memory s cell.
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
pose proof(YaZC entry z tab val eq_refl Empty Call)as ->.
pose proof(Yzz entry z _(proj1 M)Call)as Frame.
assert(Mem:memory z=memory s)by exact(f_equal(@memory 64 F)Frame).
assert(Gl:globals z=globals s)by exact(f_equal(@globals 64 F)Frame).
pose proof(proj1(evaluate_invariants _ _ _ _ Call))as Dom;change(memaddrs z=memaddrs s)in Dom.
destruct(returned_decl _ _ _ _ _ _ _ Tail)as(kptr&fin&_&Branch& ->).
lazymatch type of Branch with evaluate(_,?st)=_=>set(st0:=st)in*end.
assert(T0:Ya st0(strlit "t")tab)by(unfold st0,Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;exact Tb).
assert(V0:FLOOKUP(locals st0)(strlit "value")=Some(Val value))by(unfold st0,before;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;exact V).
assert(Zero:Ya st0(strlit "leaf") (n2w 0))by(unfold st0,Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;reflexivity).
assert(G:eval st0 YmZ=Some(ValWord(n2w 1)))by(cbn[YmZ eval];rewrite Zero;reflexivity).
lazymatch type of Branch with evaluate(Seq _ ?other,_) =_=>change(evaluate(Seq(If YmZ Yqr panLang.Skip)other,st0)=(Some(panSem.Return ret),fin))in Branch end.
rewrite evaluate_eqn in Branch;cbn[evaluate_body]in Branch;rewrite fix_clock_evaluate,(evaluate_eqn(If _ _ _))in Branch;cbn[evaluate_body]in Branch;rewrite G in Branch.
change(negb(bool_decide((n2w 1:word 64)=n2w 0)))with true in Branch.
destruct(evaluate(Yqr,st0))as[[res|]finish]eqn:R;[injection Branch as -> ->|exact(False_ind _(YaaI st0 finish R))].
assert(Head0:Ydd st0 tab i next cap stride)by(unfold Ydd,Yl;change(memaddrs st0)with(memaddrs z);change(memory st0)with(memory z);rewrite Dom,Mem;exact Head).
assert(Layout0:YdN st0 tab ks ns ord(n2w 0)size stride cap)by(change(YdN z tab ks ns ord(n2w 0)size stride cap);unfold YdN,Yan,Yl;rewrite Dom,Mem;exact Layout).
assert(Pool0:Yw2 st0 tab ns next(fun _=>False)(i::rest))by(exact(Yd4Q s st0 _ _ _ _ _ Mem Dom Pool)).
intros base bytes cell Away In;change(memory fin cell=memory s cell);rewrite<-Mem.
exact(Yd5i st0 fin r next i rest value ret Low Align Layout0 Head0 Pool0 Bal Max(YI _ entry _ _ Call M)T0 V0 R base bytes cell Away In).
Qed.
End Qabp.
Module QYY.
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
Import QiF QN QT Qa7 Qap Qbe QgI Qdr Qab QDu.
Import Parameters.
Import QwX Qa9.
Import alignment.
Import Qat QaJ QYL Qhl QwX Qdr Qabn Qabp Qau.
Theorem Yd5k {F}(s t:state 64 F)hp r value ret:Ybl s hp r ->YeB s(Yo r) ->mapped s ->Ya s(strlit "t")(Yo r) ->FLOOKUP(locals s)(strlit "value")=Some(Val value) ->evaluate(Yh guestFn_htab_set,s)=(Some(panSem.Return ret),t) ->forall base bytes cell,let a:=table_arrays_at r in YoY base bytes(Yo r)(array_keys a)(array_nodes a)(array_order a)(Yde a)(table_stride r) ->YD base bytes cell ->memory t cell=memory s cell.
Proof.
intros(Base&Width&Wide&Min&Ak&An&Ao&End&pos&next&live&slots&Lay&Head&Pool&Bal&Nx&Bound&Shape)Empty M T V Run.
assert(Zero:pos=n2w 0).
{ destruct Shape as[(Z&_)|(_&root&tag&Index&_)];[exact Z|].
destruct Index as(_&_&_&_&_&_& (_&Root) & (_&Top&_) &_);unfold YeB in Empty;rewrite Empty in Root;injection Root as Eq;pose proof(Bound _ Top)as B;rewrite<-Eq in B;change(0<0<w2n next)in B;lia. }
subst pos.
intros base bytes cell a Apart Within;destruct slots as[|i rest].
- assert(E:next=n2w 1)by(unfold YuK in Bal;change(w2n next=1)in Bal;rewrite<-(n2w_w2n next),Bal;reflexivity);subst next.
exact(Yd5h s t(Yo r)(n2w 1)(Yaw r)(table_stride r)(array_keys a)(array_nodes a)(array_order a)(n2w 0)(Yde a)value ret M T V Empty Head(proj2 Nx)ltac:(change(0<Yde a);unfold a;lia)Lay Run base bytes cell Apart Within).
- assert(Pool':Yw2 s(Yo r)(array_nodes(table_arrays_at r))next(fun _=>False)(i::rest)).
{ destruct Pool as(H&U&A&Links);split;[exact H|split;[exact U|split;[|exact Links]]].
eapply Forall_impl;[|exact A];intros j[B _];split;[exact B|tauto]. }
exact(Yd5j s t r next i rest value ret Base An Lay Head Pool' Bal(proj2 Nx)M T V Empty Run base bytes cell Apart Within).
Qed.
End QYY.
Module Q2n.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ QaM Qdc ProtectedGlobal.
Open Scope N_scope.
Import Parameters.
Import QaX.
Import SourceSemantics.
Import QaT.
Local Opaque guestAst Yi.
Import lemmas.
Import QhI QbY Qab Qat QfS Qa9 Qau.
Import alignment.
Import QaJ Qpl QgR QaQ.
Theorem Yd5l {F}(s t:state 64 F)hp owns prefix r suffix:let members:=prefix++r::suffix in Ydn s hp owns members ->List.NoDup(map Yo members) ->memaddrs t=memaddrs s ->be t=be s ->(forall b n a,YoY b n(Yo r)(array_keys(table_arrays_at r))(array_nodes(table_arrays_at r))(array_order(table_arrays_at r))(Yde(table_arrays_at r))(table_stride r) ->YD b n a ->memory t a=memory s a) ->Y0I t hp(Yo r)(Yaw r)(table_stride r)(table_arrays_at r) ->Ydn t hp owns members/\ forall b n a,owns b n ->YD b n a ->memory t a=memory s a.
Proof.
intros members(Items&Pairs)Unique Dom Byte Writes New.
assert(R:List.In r members)by(unfold members;apply in_or_app;right;left;reflexivity).
split.
- split;[|exact Pairs];intros q Q;destruct(Items q Q)as((Base&Width&Wide&Rep) &Apart);split;[|exact Apart].
split;[exact Base|split;[exact Width|split;[exact Wide|]]].
destruct(classical_dec(q=r))as[->|Other];[exact New|].
assert(InRest:List.In q(prefix++suffix)).
{ unfold members in Q;apply in_app_or in Q as[Left|[Eq|Right]];apply in_or_app;auto;congruence. }
assert(Diff:Yo r<>Yo q).
{ intro Eq;unfold members in Unique;rewrite map_app in Unique;cbn[map]in Unique.
apply(List.NoDup_remove_2(map Yo prefix)(map Yo suffix)(Yo r)Unique);rewrite<-map_app,Eq;apply in_map;exact InRest. }
apply(Ymt s t hp hp _ _ _(table_lanes q)_ Rep(N.le_refl _)Width eq_refl Dom Byte).
intros b n a Seg Cell;apply(Writes b n a);[exact(proj1(YfV _ _)(Pairs r q R Q Diff)b n Seg)|exact Cell].
- intros b n a O Cell;apply(Writes b n a);[exact(proj1(YfV _ _)(proj2(Items r R))b n O)|exact Cell].
Qed.
End Q2n.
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
Import QiF QN QT Qt2 Qa7 Qap Qbe QgI QAI QdH.
Import Q6R Q4a Q30.
Import alignment.
Import Parameters.
Import QaBk Q8B QnW QaBh QBn Qab QaBo QnD.
Import alignment.
Import Parameters.
Import QND QabM QEe Qat Qa9 Qabj Qau.
Theorem Yd5m {F}(s t:state 64 F)r pos frontier live tag i rest root d value key side leaf ret:let a:=table_arrays_at r in let ns:=array_nodes a in let tab:=Yo r in let size:=Yaw r in let ord:=array_order a in let cap:=Yde a in let ni:=YUU frontier rest in let bits:=(n2w size*n2w 8)%w in let stored:=fun j=>slot_address(array_keys a)j(table_stride r)in sourceBase<=w2n tab ->aligned 3 ns ->0<w2n pos ->YsP s r pos frontier live tag(i::rest)root ->mapped s ->Ya s(strlit "t")tab ->Ya s(strlit "d")d ->FLOOKUP(locals s)(strlit "value")=Some(Val value) ->Ya s(strlit "key")key ->w2n d<w2n bits ->tag leaf=bits ->Ydj s key d=Some side ->Ydj s(stored leaf)d=Some(negb side) ->(forall q,w2n q<w2n d ->Ydj s key q=Ydj s(stored leaf)q) ->lookup_path(Yvz s ns key tag)(fun j=>j=n2w 0 \/tag j=bits)root leaf ->evaluate(YE7 YjD,s)=(Some(panSem.Return ret),t) ->forall base bytes cell,YoY base bytes tab(array_keys a)ns ord cap(table_stride r) ->YD base bytes cell ->memory t cell=memory s cell.
Proof.
intros a ns tab size ord cap ni bits stored Low Al Pos Row M T D V Key Cut Leaf Query Opp Earlier Path Run.
pose proof Row as(Lay&Head&Pool&Bal&Nx&Before& (Index&_) &Parts&Prefix).
change(YNi s ns live tag stored(n2w(size*8)))in Parts;change(YSk s ns live tag stored(n2w(size*8)))in Prefix;rewrite<-word_mul_n2w in Parts,Prefix;fold bits in Parts,Prefix.
pose proof Index as((Lo&NR&OR) &_&_&_& [ND NV] &_& [RD RV] & (Tree&Top&_) &_).
assert(NZ:forall j,live j ->j<>n2w 0)by(intros j L Eq;specialize(Before j L);rewrite Eq in Before;change(0<0<w2n frontier)in Before;lia).
destruct(YbbE s t YjD ns root bits live tag d key stored leaf ret NZ Tree Top D Cut Key Leaf Parts ltac:(rewrite Query,Opp;destruct side;discriminate)Path(YdB s tab 40 ns T ND NV)(YdB s tab 56 root T RD RV)Run)as(u&fin& (n&p&I&L&P&Par&Strict&Located) &Fr&Loc&Tail&Final).
assert(Tu:Ya u(strlit "t")tab)by(unfold Ya;rewrite(Loc(strlit "t")eq_refl ltac:(discriminate)ltac:(discriminate)ltac:(discriminate));exact T).
assert(Du:Ya u(strlit "d")d)by(unfold Ya;rewrite(Loc(strlit "d")eq_refl ltac:(discriminate)ltac:(discriminate)ltac:(discriminate));exact D).
assert(Vu:FLOOKUP(locals u)(strlit "value")=Some(Val value))by(rewrite(Loc(strlit "value")eq_refl ltac:(discriminate)ltac:(discriminate)ltac:(discriminate));exact V).
assert(Ru:YsP u r pos frontier live tag(i::rest)root).
{ apply(YMe s u);[exact(f_equal(@memory 64 F)Fr)|exact(f_equal(@memaddrs 64 F)Fr)|exact(f_equal(@be 64 F)Fr)|exact Row]. }
assert(Ju:insertion_parent live tag(Ymz u ns)root d p n)by(change(insertion_parent live tag(Ymz(Yj u)ns)root d p n);rewrite Fr;exact Par).
assert(Mu:mapped u)by(change(mapped(Yj u));rewrite Fr;exact M).
intros base bytes cell Apart Own.
rewrite<-(f_equal(@memory 64 F)Final:memory fin=memory t).
transitivity(memory u cell);[exact(Yd5c u fin r pos frontier live tag i rest root n p d value ret Low Al Pos Ru L Ju Strict Mu Tu Du Vu I P Tail base bytes cell Apart Own)|].
now rewrite(f_equal(@memory 64 F)Fr:memory u=memory s).
Qed.
End Qabq.
Module Qabr.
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
Import QiF QN QT Qa7 Qbg Qap Qbe QgI QdH.
Import Q6R.
Import alignment.
Import Parameters.
Import Q8B QaBh QnD QOC QQO Qab Qeg QND Qabf QEe Qat Qa9 Qabq Qau.
Theorem Yd5n {F}(s t:state 64 F)r pos frontier live tag i rest root value key leaf ret:let a:=table_arrays_at r in let nodes:=array_nodes a in let tab:=Yo r in let size:=Yaw r in let order:=array_order a in let cap:=Yde a in let stored:=fun j=>slot_address(array_keys a)j(table_stride r)in let bits:=(n2w size*n2w 8)%w in sourceBase<=w2n tab ->aligned 3 nodes ->0<w2n pos ->YsP s r pos frontier live tag(i::rest)root ->mapped s ->Ya s(strlit "t")tab ->FLOOKUP(locals s)(strlit "value")=Some(Val value) ->Ya s(strlit "key")key ->Ya s(strlit "klen")(n2w size) ->YlI size ->Ya s(strlit "leaf")leaf ->live leaf ->tag leaf=bits ->eval s Yps=Some(ValWord(stored leaf)) ->lookup_path(Yvz s nodes key tag)(fun j=>j=n2w 0 \/tag j=bits)root leaf ->evaluate(Yq4,s)=(Some(panSem.Return ret),t) ->forall base bytes cell,YoY base bytes tab(array_keys a)nodes order cap(table_stride r) ->YD base bytes cell ->memory t cell=memory s cell.
Proof.
intros a nodes tab size order cap stored bits Low Al Pos Row M T V Key Len Width Leaf Live Tag A Path Run.
destruct(YbcA s t(stored leaf)key size ret M Key A Len Width Run)as[(f&w&fin&Ne&Up&Frame)|(f&g&d&fin&side&Small&Side&Opp&Earlier&New&Frame)].
- lazymatch type of Up with evaluate(_,?st)=_=>set(pre:=st)in Up end.
assert(Ru:YsP pre r pos frontier live tag(i::rest)root)by(exact(YMe s pre _ _ _ _ _ _ _ eq_refl eq_refl eq_refl Row)).
assert(Tu:Ya pre(strlit "t")tab)by(unfold pre,Ya;cbn[set_clock set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact T).
assert(Iu:Ya pre(strlit "leaf")leaf)by(unfold pre,Ya;cbn[set_clock set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact Leaf).
assert(Vu:eval pre(Var Local(strlit "value"))=Some(Val value))by(unfold pre;cbn[eval set_clock set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact V).
pose proof(proj2(Yd5T pre fin r pos frontier live tag(i::rest)root leaf value ret Ru Live ltac:(rewrite<-word_mul_n2w;exact Tag)Tu Iu Vu Up))as Writes.
intros base bytes cell(HT&KS&NS&OS)Own.
rewrite(f_equal(@memory 64 F)Frame:memory t=memory fin);apply Writes.
intros(b&len&Seg&At);unfold YD in At,Own;unfold YU in HT,KS,NS,OS.
destruct Seg as[(-> & ->)|[(-> & ->)|[(-> & ->)|(-> & ->)]]];unfold tab,nodes,order,cap,a in*;lia.
- lazymatch type of New with evaluate(_,?st)=_=>set(pre:=st)in New end.
assert(Ru:YsP pre r pos frontier live tag(i::rest)root)by(exact(YMe s pre _ _ _ _ _ _ _ eq_refl eq_refl eq_refl Row)).
assert(Cut:w2n d<w2n bits)by(unfold bits;rewrite word_mul_n2w,w2n_n2w,N.mod_small;[exact Small|destruct Width as[[->|[->|[->| ->]]]| ->];reflexivity]).
assert(Tu:Ya pre(strlit "t")tab)by(unfold pre,Ya;cbn[set_clock set_var set_locals locals];rewrite !FLOOKUP_UPDATE;exact T).
assert(Ku:Ya pre(strlit "key")key)by(unfold pre,Ya;cbn[set_clock set_var set_locals locals];rewrite !FLOOKUP_UPDATE;exact Key).
assert(Vu:FLOOKUP(locals pre)(strlit "value")=Some(Val value))by(unfold pre;cbn[set_clock set_var set_locals locals];rewrite !FLOOKUP_UPDATE;exact V).
assert(Du:Ya pre(strlit "d")d)by apply YaS.
intros base bytes cell Apart Own;rewrite(f_equal(@memory 64 F)Frame:memory t=memory fin).
exact(Yd5m pre fin r pos frontier live tag i rest root d value key side leaf ret Low Al Pos Ru M Tu Du Vu Ku Cut Tag Side Opp Earlier Path New base bytes cell Apart Own).
Qed.
End Qabr.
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
Import QT QU QN Qax QQ Qjj.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QiF Qa1 QN QT Qt2 Qa7 Qbg Qap Qbe QgI Qe6 QaL QdH.
Import Q6R.
Import alignment.
Import Parameters.
Import Q8B QaBh QnD QOC QQO Qab QaCH QVX QsX Qy1 Qe6 Q7T Qeg QND QEe Qat Qa9 Qabr Qau.
Theorem Yd5o {F}(s t:state 64 F)r pos frontier live tag i rest root value key ret:let a:=table_arrays_at r in let nodes:=array_nodes a in let tab:=Yo r in let size:=Yaw r in let order:=array_order a in let cap:=Yde a in let keys:=array_keys a in let stride:=table_stride r in let stored:=fun j=>slot_address keys j stride in sourceBase<=w2n tab ->aligned 3 nodes ->0<w2n pos ->YsP s r pos frontier live tag(i::rest)root ->mapped s ->Ya s(strlit "t")tab ->FLOOKUP(locals s)(strlit "value")=Some(Val value) ->Ya s(strlit "key")key ->YlI size ->evaluate(Yh guestFn_htab_set,s)=(Some(panSem.Return ret),t) ->forall base bytes cell,YoY base bytes tab keys nodes order cap stride ->YD base bytes cell ->memory t cell=memory s cell.
Proof.
intros a nodes tab size order cap keys stride stored Low Al Pos Row M T V K Width Run.
pose proof Row as(Lay&Head&Pool&Bal&Nx&Before& (Index&_) &Parts&Prefix).
pose proof Index as(R&_&Len&_&Ns&_&Root& (Tree&Top&_) &_).
pose proof Lay as(_&_&_&_&_&_&Str&Ks&_).
destruct(returned_decl _ _ _ _ _ _ _ Run)as(len&last1&Read&R1& ->).
change(eval s(Ye9 0)=Some len)in Read;rewrite(YdB _ _ _ _ T(proj1 Len) (proj2 Len))in Read;injection Read as<-.
destruct(returned_decl _ _ _ _ _ _ _ R1)as(str&last2&ReadS&R2& ->).
assert(T1:Ya(set_var(strlit "klen")(ValWord(n2w size))s)(strlit "t")tab)by(apply Yat;[discriminate|exact T]).
change(eval(set_var(strlit "klen")(ValWord(n2w size))s)(Ye9 8)=Some str)in ReadS.
rewrite(YdB _ _ _ _ T1(proj1 Str)(proj2 Str))in ReadS;injection ReadS as<-.
lazymatch type of R2 with evaluate(_,?st)=_=>set(before:=st)in*end.
assert(Tb:Ya before(strlit "t")tab)by(unfold before,Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;exact T).
destruct(Ybd _ _ _ _ _ _ _ _ R2)as(vs&b&ls&rt&val&z&u&A&L&Call&Tail& ->);clear Run R1 R2.
assert(Kb:Ya before(strlit "key")key)by(unfold before,Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;exact K).
cbn[extra.OPT_MMAP eval]in A;rewrite Tb,Kb in A;injection A as<-.
assert(Fn:FLOOKUP Yi(strlit "htab_find_leaf")=Some([(strlit "t",One);(strlit "key",One)],(Yh guestFn_htab_find_leaf,One)))by(vm_compute;reflexivity).
unfold lookup_code in L;change(code before)with(code s)in L;rewrite(proj1 M),Fn in L;destruct(_&&_)%bool in L;[|discriminate L].
injection L as B LS RT;subst b ls rt.
lazymatch type of Call with evaluate(_,?st)=_=>set(entry:=st)in*end.
destruct(YbcI entry z tab(n2w size)nodes root live tag key val eq_refl eq_refl Len Ns Root Tree Top Call)as(leaf& -> &Valid&Path).
destruct(YbY2 entry z tab(n2w size)nodes root live tag _ eq_refl Len Ns Root Tree Top Call)as(other&Eq&_&Terminal);injection Eq as<-.
assert(NZ:leaf<>n2w 0)by(intro Eq;pose proof(Before leaf Valid)as B;rewrite Eq in B;change(0<0<w2n frontier)in B;lia).
destruct Terminal as[Zero|Tag];[contradiction|].
pose proof(Yzz entry z _(proj1 M)Call)as Frame.
destruct(returned_decl _ _ _ _ _ _ _ Tail)as(keyptr&last&KR&End& ->).
lazymatch type of KR with eval ?q _=_=>set(lookup_end:=q)in*end.
assert(Tl:Ya lookup_end(strlit "t")tab)by(unfold lookup_end,before,Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;exact T).
assert(KSlot:Yan lookup_end tab 32 keys)by(change(Yan(Yj z)tab 32 keys);rewrite Frame;exact Ks).
change(eval lookup_end(Ye9 32)=Some keyptr)in KR;rewrite(YdB _ _ _ _ Tl(proj1 KSlot)(proj2 KSlot))in KR;injection KR as<-.
lazymatch type of End with evaluate(_,?st)=_=>set(st0:=st)in*end.
assert(F0:Yj st0=Yj s)by exact Frame.
assert(L:Ya st0(strlit "leaf")leaf)by(unfold st0,lookup_end,Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;reflexivity).
change(evaluate(Seq(If YmZ Yqr panLang.Skip)Yq4,st0)=(Some(panSem.Return ret),last))in End.
rewrite evaluate_eqn in End;cbn[evaluate_body]in End;rewrite fix_clock_evaluate,(evaluate_eqn(If _ _ _))in End;cbn[evaluate_body]in End.
assert(Z:eval st0 YmZ=Some(ValWord(n2w 0))).
{ cbn[YmZ eval];rewrite L;cbn[ValWord word_cmp];destruct(bool_decide(leaf=n2w 0))eqn:Q;[apply bool_decide_spec in Q;contradiction|reflexivity]. }
rewrite Z in End;change(negb(bool_decide((n2w 0:word 64)=n2w 0)))with false in End.
rewrite(evaluate_eqn panLang.Skip)in End;cbn[evaluate_body]in End.
assert(Adr:eval st0 Yps=Some(ValWord(stored leaf))).
{ unfold Yps,st0,lookup_end,before;cbn[eval extra.OPT_MMAP set_var set_locals locals];rewrite !FLOOKUP_UPDATE.
change(Some(ValWord(keys+(leaf*n2w stride+n2w 0))%w)=Some(ValWord(slot_address keys leaf stride))).
unfold slot_address,byte_offset;rewrite(proj1 WORD_ADD_0),<-(n2w_w2n leaf)at 1;rewrite word_mul_n2w;reflexivity. }
intros base bytes cell Apart Own;change(memory last cell=memory s cell);rewrite<-(f_equal(@memory 64 F)F0:memory st0=memory s).
refine(Yd5n st0 last r pos frontier live tag i rest root value key leaf ret _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ base bytes cell Apart Own).
- exact Low.
- exact Al.
- exact Pos.
- apply(YMe s st0);[exact(f_equal(@memory 64 F)F0)|exact(f_equal(@memaddrs 64 F)F0)|exact(f_equal(@be 64 F)F0)|exact Row].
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
- change(lookup_path(Yvz(Yj st0)nodes key tag)(fun j=>j=n2w 0 \/tag j=(n2w size*n2w 8)%w)root leaf);rewrite F0;exact Path.
- exact End.
Qed.
End Qabs.
Module Qabt.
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
Import QiF Qaa Qad QN QT Qa7 Qbg Qap Qbe QgI QeE QAI QdQ Qab QDu.
Import Parameters.
Import QwX Qa9.
Import alignment.
Import Qat QYL Qhl QwX Q4a Q30 QAI QQl QZh QabS QabM Qau Qabg Qabi.
Definition Yd5p {F}(s:state 64 F)r pos next live tag slots root:=let a:=table_arrays_at r in let tab:=Yo r in let ks:=array_keys a in let ns:=array_nodes a in let ord:=array_order a in let size:=Yaw r in let stride:=table_stride r in let cap:=Yde a in YdN s tab ks ns ord pos size stride cap/\Ydd s tab(YrD slots)next cap stride/\ Yw2 s tab ns next live slots/\YuK pos next slots/\0<w2n next<=cap/\(forall i,live i ->0<w2n i<w2n next) /\ Ywt s tab ns ord root size pos cap live tag(fun i=>QnD.slot_address ks i stride).
Theorem Yd5q {F}(s t:state 64 F)r pos frontier live tag i rest root n p d value ret:let a:=table_arrays_at r in let ns:=array_nodes a in let tab:=Yo r in let size:=Yaw r in let ord:=array_order a in let cap:=Yde a in let ni:=YUU frontier rest in sourceBase<=w2n tab ->aligned 3 ns ->0<w2n pos ->Yd5p s r pos frontier live tag(i::rest)root ->live n ->insertion_parent live tag(Ymz s ns)root d p n ->w2n d<w2n(tag n) ->mapped s ->Ya s(strlit "t")tab ->Ya s(strlit "d")d ->FLOOKUP(locals s)(strlit "value")=Some(Val value) ->Ya s(strlit "n")n ->Ya s(strlit "p")p ->evaluate(YjD,s)=(Some(panSem.Return ret),t) ->forall base bytes cell,YoY base bytes tab(array_keys a)ns ord cap(table_stride r) ->YD base bytes cell ->memory t cell=memory s cell.
Proof.
intros a ns tab size ord cap ni Low Al Pos Row Sub Path Cut M T D V N P Run.
destruct Row as(Lay&Head&Pool&Bal&Nx&Bound&Routed).
pose proof Pool as(_&_&All&_);inversion All as[|? ? [Ix _]Others];subst.
change(0<w2n frontier<=cap)in Nx.
assert(Room:w2n pos<cap)by(unfold YuK in Bal;assert(E:(w2n pos=?0)=false)by(apply N.eqb_neq;lia);rewrite E in Bal;lia).
assert(BI:w2n ni<=cap)by(destruct rest as[|j tail];[exact(proj2 Nx)|inversion Others as[|? ? [J _]_];subst;unfold ni,YUU;lia]).
assert(BN:w2n n<=cap)by(pose proof(Bound _ Sub);lia).
assert(BP:w2n p<=cap)by(destruct Path as[(-> &_)|(Alive&_)];[apply N.le_0_l|pose proof(Bound _ Alive);lia]).
change YjD with(DecCall(strlit "nl")One(strlit "htab_new_leaf")[Var Local(strlit "t");Var Local(strlit "key");Var Local(strlit "value")]Ypc)in Run.
destruct(Ybd _ _ _ _ _ _ _ _ Run)as(vs&pc&ls&sh&id&z&fin&Args&Look&Call&Tail& ->).
cbn[extra.OPT_MMAP eval]in Args;rewrite T,V in Args;destruct(FLOOKUP(locals s)(strlit "key"));[injection Args as<-|discriminate Args].
assert(Fn:FLOOKUP Yi(strlit "htab_new_leaf")=Some([(strlit "t",One);(strlit "key",One);(strlit "value",One)],(Yh guestFn_htab_new_leaf,One)))by(vm_compute;reflexivity).
unfold lookup_code in Look;rewrite(proj1 M),Fn in Look;destruct(_&&_)%bool in Look;[injection Look as<- <- <-|discriminate Look].
lazymatch type of Call with evaluate(_,?st)=_=>set(entry:=st)in*end.
destruct(Yd58 entry z r pos frontier i rest live value id Low Al Lay Head(Yd4Q s entry _ _ _ _ _ eq_refl eq_refl Pool)(proj2 Nx)Room M eq_refl eq_refl Call)as(-> &G&Lz&Hz&Pz).
lazymatch type of Tail with evaluate(_,?st)=_=>set(pre:=st)in*end.
assert(PoolPre:Yw2 pre tab ns frontier(fun j=>live j \/j=i)rest)by(exact(Yd4Q z pre _ _ _ _ _ eq_refl eq_refl Pz)).
assert(Mp:mapped pre)by(exact(YI _ entry _ _ Call M)).
assert(Tp:Ya pre(strlit "t")tab)by(apply Yat;[discriminate|exact T]).
assert(Dp:Ya pre(strlit "d")d)by(apply Yat;[discriminate|exact D]).
assert(Ip:Ya pre(strlit "nl")i)by(apply YaS).
assert(Np:Ya pre(strlit "n")n)by(apply Yat;[discriminate|exact N]).
assert(Pp:Ya pre(strlit "p")p)by(apply Yat;[discriminate|exact P]).
assert(Fit:w2n(YVd frontier rest)<=cap+1).
{ destruct rest;cbn[YVd];[rewrite Yq;[lia|pose proof Lay as((_&_&OR) &_);change(w2n Yy)with 2952790016 in OR;change(dimword 64)with 18446744073709551616;change(w2n ord+(cap+1)*8<=2952790016)in OR;lia]|lia]. }
assert(IL:w2n i<=cap)by lia.
intros base bytes cell Apart Own;transitivity(memory pre cell).
- exact(Yd5b pre fin r(pos+n2w 1)%w frontier live i rest n p d ret Low Al Lz Hz PoolPre(proj2 Nx)Fit Sub BI IL BN BP Mp Tp Dp Ip Np Pp Tail base bytes cell Apart Own).
- change(memory z cell=memory entry cell).
assert(Nz:i<>n2w 0)by(intro E;rewrite E in Ix;change(0<0<w2n frontier)in Ix;lia).
exact(Yd5Y entry z tab i frontier size(table_stride r)(array_keys a)ns ord pos cap value _ M eq_refl eq_refl Head Nz IL Room Lay Call base bytes cell Apart Own).
Qed.
End Qabt.
Module Qabu.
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
Import QiF QN QT Qt2 Qa7 Qap Qbe QgI QAI QdH.
Import Q6R Q4a Q30.
Import alignment.
Import Parameters.
Import QaBk Q8B QnW QaBh QBn Qab QaBo QnD.
Import alignment.
Import Parameters.
Import QabM Qat Qa9 Qau QZh Qabt.
Lemma Yd5r {F}(s t:state 64 F)r pos next live tag slots root:memory t=memory s ->memaddrs t=memaddrs s ->be t=be s ->Yd5p s r pos next live tag slots root ->Yd5p t r pos next live tag slots root.
Proof.
intros M D B(Layout&Head&Pool&Balance&Nx&Bound&Tree).
pose proof(Yd4Q s t _ _ _ _ _ M D Pool)as Freed.
destruct s,t;cbn[panSem.memory panSem.memaddrs panSem.be]in M,D,B;subst.
split;[exact Layout|split;[exact Head|split;[exact Freed|split;[exact Balance|split;[exact Nx|split;[exact Bound|exact Tree]]]]]].
Qed.
Theorem Yd5s {F}(s t:state 64 F)r pos frontier live tag i rest root d value key side leaf ret:let a:=table_arrays_at r in let ns:=array_nodes a in let tab:=Yo r in let size:=Yaw r in let ord:=array_order a in let cap:=Yde a in let ni:=YUU frontier rest in let bits:=(n2w size*n2w 8)%w in let stored:=fun j=>slot_address(array_keys a)j(table_stride r)in sourceBase<=w2n tab ->aligned 3 ns ->0<w2n pos ->Yd5p s r pos frontier live tag(i::rest)root ->mapped s ->Ya s(strlit "t")tab ->Ya s(strlit "d")d ->FLOOKUP(locals s)(strlit "value")=Some(Val value) ->Ya s(strlit "key")key ->w2n d<w2n bits ->tag leaf=bits ->Ydj s key d=Some side ->Ydj s(stored leaf)d=Some(negb side) ->(forall q,w2n q<w2n d ->Ydj s key q=Ydj s(stored leaf)q) ->lookup_path(Yvz s ns key tag)(fun j=>j=n2w 0 \/tag j=bits)root leaf ->evaluate(YE7 YjD,s)=(Some(panSem.Return ret),t) ->forall base bytes cell,YoY base bytes tab(array_keys a)ns ord cap(table_stride r) ->YD base bytes cell ->memory t cell=memory s cell.
Proof.
intros a ns tab size ord cap ni bits stored Low Al Pos Row M T D V Key Cut Leaf Query Opp Earlier Path Run.
pose proof Row as(Lay&Head&Pool&Bal&Nx&Before&Index&Parts&Prefix).
change(YNi s ns live tag stored(n2w(size*8)))in Parts;change(YSk s ns live tag stored(n2w(size*8)))in Prefix;rewrite<-word_mul_n2w in Parts,Prefix;fold bits in Parts,Prefix.
pose proof Index as((Lo&NR&OR) &_&_&_& [ND NV] &_& [RD RV] & (Tree&Top&_) &_).
assert(NZ:forall j,live j ->j<>n2w 0)by(intros j L Eq;specialize(Before j L);rewrite Eq in Before;change(0<0<w2n frontier)in Before;lia).
destruct(YbbE s t YjD ns root bits live tag d key stored leaf ret NZ Tree Top D Cut Key Leaf Parts ltac:(rewrite Query,Opp;destruct side;discriminate)Path(YdB s tab 40 ns T ND NV)(YdB s tab 56 root T RD RV)Run)as(u&fin& (n&p&I&L&P&Par&Strict&Located) &Fr&Loc&Tail&Final).
assert(Tu:Ya u(strlit "t")tab)by(unfold Ya;rewrite(Loc(strlit "t")eq_refl ltac:(discriminate)ltac:(discriminate)ltac:(discriminate));exact T).
assert(Du:Ya u(strlit "d")d)by(unfold Ya;rewrite(Loc(strlit "d")eq_refl ltac:(discriminate)ltac:(discriminate)ltac:(discriminate));exact D).
assert(Vu:FLOOKUP(locals u)(strlit "value")=Some(Val value))by(rewrite(Loc(strlit "value")eq_refl ltac:(discriminate)ltac:(discriminate)ltac:(discriminate));exact V).
assert(Ru:Yd5p u r pos frontier live tag(i::rest)root).
{ apply(Yd5r s u);[exact(f_equal(@memory 64 F)Fr)|exact(f_equal(@memaddrs 64 F)Fr)|exact(f_equal(@be 64 F)Fr)|exact Row]. }
assert(Ju:insertion_parent live tag(Ymz u ns)root d p n)by(change(insertion_parent live tag(Ymz(Yj u)ns)root d p n);rewrite Fr;exact Par).
assert(Mu:mapped u)by(change(mapped(Yj u));rewrite Fr;exact M).
intros base bytes cell Apart Own.
rewrite<-(f_equal(@memory 64 F)Final:memory fin=memory t).
transitivity(memory u cell);[exact(Yd5q u fin r pos frontier live tag i rest root n p d value ret Low Al Pos Ru L Ju Strict Mu Tu Du Vu I P Tail base bytes cell Apart Own)|].
now rewrite(f_equal(@memory 64 F)Fr:memory u=memory s).
Qed.
End Qabu.
Module Qabv.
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
Import QiF QN QT Qt2 Qa7 Qbg Qap Qbe QgI QdH.
Import Q6R.
Import alignment.
Import Parameters.
Import Q8B QaBh QnD QOC QQO Qab Qeg Qat Qa9 Qau Qabt Qabu QaBz QHF.
Theorem Yd5t {F}(s t:state 64 F)r pos frontier live tag i rest root value key leaf ret:let a:=table_arrays_at r in let nodes:=array_nodes a in let tab:=Yo r in let size:=Yaw r in let order:=array_order a in let cap:=Yde a in let stored:=fun j=>slot_address(array_keys a)j(table_stride r)in let bits:=(n2w size*n2w 8)%w in sourceBase<=w2n tab ->aligned 3 nodes ->0<w2n pos ->Yd5p s r pos frontier live tag(i::rest)root ->mapped s ->Ya s(strlit "t")tab ->FLOOKUP(locals s)(strlit "value")=Some(Val value) ->Ya s(strlit "key")key ->Ya s(strlit "klen")(n2w size) ->YlI size ->Ya s(strlit "leaf")leaf ->live leaf ->tag leaf=bits ->eval s Yps=Some(ValWord(stored leaf)) ->lookup_path(Yvz s nodes key tag)(fun j=>j=n2w 0 \/tag j=bits)root leaf ->evaluate(Yq4,s)=(Some(panSem.Return ret),t) ->forall base bytes cell,YoY base bytes tab(array_keys a)nodes order cap(table_stride r) ->YD base bytes cell ->memory t cell=memory s cell.
Proof.
intros a nodes tab size order cap stored bits Low Al Pos Row M T V Key Len Width Leaf Live Tag A Path Run.
destruct(YbcA s t(stored leaf)key size ret M Key A Len Width Run)as[(f&w&fin&Ne&Up&Frame)|(f&g&d&fin&side&Small&Side&Opp&Earlier&New&Frame)].
- lazymatch type of Up with evaluate(_,?st)=_=>set(pre:=st)in Up end.
assert(Ru:Yd5p pre r pos frontier live tag(i::rest)root)by(exact(Yd5r s pre _ _ _ _ _ _ _ eq_refl eq_refl eq_refl Row)).
assert(Tu:Ya pre(strlit "t")tab)by(unfold pre,Ya;cbn[set_clock set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact T).
assert(Iu:Ya pre(strlit "leaf")leaf)by(unfold pre,Ya;cbn[set_clock set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact Leaf).
assert(Vu:eval pre(Var Local(strlit "value"))=Some(Val value))by(unfold pre;cbn[eval set_clock set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact V).
destruct Ru as(Lay&Head&Pool&Bal&Nx&Bound&Tree).
pose proof Lay as(Ranges&_&_&_&_&_&_&_&Ns&_).
destruct(Ybbk _ _ _ _ _ _(YdB pre tab 40 nodes Tu(proj1 Ns)(proj2 Ns))Iu Vu Up)as(Dom&Writes).
intros base bytes cell(_&_&NS&_) (Lo&Hi).
rewrite(f_equal(@memory 64 F)Frame:memory t=memory fin);apply Writes.
intros Eq;apply(YbkX tab nodes order cap leaf cell Ranges ltac:(change(0<w2n frontier<=cap)in Nx;pose proof(Bound _ Live);lia)ltac:(unfold Yxq,YU in*;lia)).
exists 8;split;[cbn;auto|exact Eq].
- lazymatch type of New with evaluate(_,?st)=_=>set(pre:=st)in New end.
assert(Ru:Yd5p pre r pos frontier live tag(i::rest)root)by(exact(Yd5r s pre _ _ _ _ _ _ _ eq_refl eq_refl eq_refl Row)).
assert(Cut:w2n d<w2n bits)by(unfold bits;rewrite word_mul_n2w,w2n_n2w,N.mod_small;[exact Small|destruct Width as[[->|[->|[->| ->]]]| ->];reflexivity]).
assert(Tu:Ya pre(strlit "t")tab)by(unfold pre,Ya;cbn[set_clock set_var set_locals locals];rewrite !FLOOKUP_UPDATE;exact T).
assert(Ku:Ya pre(strlit "key")key)by(unfold pre,Ya;cbn[set_clock set_var set_locals locals];rewrite !FLOOKUP_UPDATE;exact Key).
assert(Vu:FLOOKUP(locals pre)(strlit "value")=Some(Val value))by(unfold pre;cbn[set_clock set_var set_locals locals];rewrite !FLOOKUP_UPDATE;exact V).
assert(Du:Ya pre(strlit "d")d)by apply YaS.
intros base bytes cell Apart Own;rewrite(f_equal(@memory 64 F)Frame:memory t=memory fin).
exact(Yd5s pre fin r pos frontier live tag i rest root d value key side leaf ret Low Al Pos Ru M Tu Du Vu Ku Cut Tag Side Opp Earlier Path New base bytes cell Apart Own).
Qed.
End Qabv.
Module Qabw.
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
Import QT QU QN Qax QQ Qjj.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QiF Qa1 QN QT Qt2 Qa7 Qbg Qap Qbe QgI Qe6 QaL QdH.
Import Q6R.
Import alignment.
Import Parameters.
Import Q8B QaBh QnD QOC QQO Qab QaCH QVX QsX Qy1 Qe6 Q7T Qeg Qat Qa9 Qau Qabt Qabu Qabv.
Theorem Yd5u {F}(s t:state 64 F)r pos frontier live tag i rest root value key ret:let a:=table_arrays_at r in let nodes:=array_nodes a in let tab:=Yo r in let size:=Yaw r in let order:=array_order a in let cap:=Yde a in let keys:=array_keys a in let stride:=table_stride r in let stored:=fun j=>slot_address keys j stride in sourceBase<=w2n tab ->aligned 3 nodes ->0<w2n pos ->Yd5p s r pos frontier live tag(i::rest)root ->mapped s ->Ya s(strlit "t")tab ->FLOOKUP(locals s)(strlit "value")=Some(Val value) ->Ya s(strlit "key")key ->YlI size ->evaluate(Yh guestFn_htab_set,s)=(Some(panSem.Return ret),t) ->forall base bytes cell,YoY base bytes tab keys nodes order cap stride ->YD base bytes cell ->memory t cell=memory s cell.
Proof.
intros a nodes tab size order cap keys stride stored Low Al Pos Row M T V K Width Run.
pose proof Row as(Lay&Head&Pool&Bal&Nx&Before&Index&Parts&Prefix).
pose proof Index as(R&_&Len&_&Ns&_&Root& (Tree&Top&_) &_).
pose proof Lay as(_&_&_&_&_&_&Str&Ks&_).
destruct(returned_decl _ _ _ _ _ _ _ Run)as(len&last1&Read&R1& ->).
change(eval s(Ye9 0)=Some len)in Read;rewrite(YdB _ _ _ _ T(proj1 Len) (proj2 Len))in Read;injection Read as<-.
destruct(returned_decl _ _ _ _ _ _ _ R1)as(str&last2&ReadS&R2& ->).
assert(T1:Ya(set_var(strlit "klen")(ValWord(n2w size))s)(strlit "t")tab)by(apply Yat;[discriminate|exact T]).
change(eval(set_var(strlit "klen")(ValWord(n2w size))s)(Ye9 8)=Some str)in ReadS.
rewrite(YdB _ _ _ _ T1(proj1 Str)(proj2 Str))in ReadS;injection ReadS as<-.
lazymatch type of R2 with evaluate(_,?st)=_=>set(before:=st)in*end.
assert(Tb:Ya before(strlit "t")tab)by(unfold before,Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;exact T).
destruct(Ybd _ _ _ _ _ _ _ _ R2)as(vs&b&ls&rt&val&z&u&A&L&Call&Tail& ->);clear Run R1 R2.
assert(Kb:Ya before(strlit "key")key)by(unfold before,Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;exact K).
cbn[extra.OPT_MMAP eval]in A;rewrite Tb,Kb in A;injection A as<-.
assert(Fn:FLOOKUP Yi(strlit "htab_find_leaf")=Some([(strlit "t",One);(strlit "key",One)],(Yh guestFn_htab_find_leaf,One)))by(vm_compute;reflexivity).
unfold lookup_code in L;change(code before)with(code s)in L;rewrite(proj1 M),Fn in L;destruct(_&&_)%bool in L;[|discriminate L].
injection L as B LS RT;subst b ls rt.
lazymatch type of Call with evaluate(_,?st)=_=>set(entry:=st)in*end.
destruct(YbcI entry z tab(n2w size)nodes root live tag key val eq_refl eq_refl Len Ns Root Tree Top Call)as(leaf& -> &Valid&Path).
destruct(YbY2 entry z tab(n2w size)nodes root live tag _ eq_refl Len Ns Root Tree Top Call)as(other&Eq&_&Terminal);injection Eq as<-.
assert(NZ:leaf<>n2w 0)by(intro Eq;pose proof(Before leaf Valid)as B;rewrite Eq in B;change(0<0<w2n frontier)in B;lia).
destruct Terminal as[Zero|Tag];[contradiction|].
pose proof(Yzz entry z _(proj1 M)Call)as Frame.
destruct(returned_decl _ _ _ _ _ _ _ Tail)as(keyptr&last&KR&End& ->).
lazymatch type of KR with eval ?q _=_=>set(lookup_end:=q)in*end.
assert(Tl:Ya lookup_end(strlit "t")tab)by(unfold lookup_end,before,Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;exact T).
assert(KSlot:Yan lookup_end tab 32 keys)by(change(Yan(Yj z)tab 32 keys);rewrite Frame;exact Ks).
change(eval lookup_end(Ye9 32)=Some keyptr)in KR;rewrite(YdB _ _ _ _ Tl(proj1 KSlot)(proj2 KSlot))in KR;injection KR as<-.
lazymatch type of End with evaluate(_,?st)=_=>set(st0:=st)in*end.
assert(F0:Yj st0=Yj s)by exact Frame.
assert(L:Ya st0(strlit "leaf")leaf)by(unfold st0,lookup_end,Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;reflexivity).
change(evaluate(Seq(If YmZ Yqr panLang.Skip)Yq4,st0)=(Some(panSem.Return ret),last))in End.
rewrite evaluate_eqn in End;cbn[evaluate_body]in End;rewrite fix_clock_evaluate,(evaluate_eqn(If _ _ _))in End;cbn[evaluate_body]in End.
assert(Z:eval st0 YmZ=Some(ValWord(n2w 0))).
{ cbn[YmZ eval];rewrite L;cbn[ValWord word_cmp];destruct(bool_decide(leaf=n2w 0))eqn:Q;[apply bool_decide_spec in Q;contradiction|reflexivity]. }
rewrite Z in End;change(negb(bool_decide((n2w 0:word 64)=n2w 0)))with false in End.
rewrite(evaluate_eqn panLang.Skip)in End;cbn[evaluate_body]in End.
assert(Adr:eval st0 Yps=Some(ValWord(stored leaf))).
{ unfold Yps,st0,lookup_end,before;cbn[eval extra.OPT_MMAP set_var set_locals locals];rewrite !FLOOKUP_UPDATE.
change(Some(ValWord(keys+(leaf*n2w stride+n2w 0))%w)=Some(ValWord(slot_address keys leaf stride))).
unfold slot_address,byte_offset;rewrite(proj1 WORD_ADD_0),<-(n2w_w2n leaf)at 1;rewrite word_mul_n2w;reflexivity. }
intros base bytes cell Apart Own;change(memory last cell=memory s cell);rewrite<-(f_equal(@memory 64 F)F0:memory st0=memory s).
refine(Yd5t st0 last r pos frontier live tag i rest root value key leaf ret _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ base bytes cell Apart Own).
- exact Low.
- exact Al.
- exact Pos.
- apply(Yd5r s st0);[exact(f_equal(@memory 64 F)F0)|exact(f_equal(@memaddrs 64 F)F0)|exact(f_equal(@be 64 F)F0)|exact Row].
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
- change(lookup_path(Yvz(Yj st0)nodes key tag)(fun j=>j=n2w 0 \/tag j=(n2w size*n2w 8)%w)root leaf);rewrite F0;exact Path.
- exact End.
Qed.
End Qabw.
Module QDU.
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
Import Qae QiF Qad QN QT Qa7 Qap Qbe QgI Qab QDu.
Import Parameters.
Import QwX Qa9.
Import alignment.
Import Qat QaJ QYL Qhl QwX QYY Qau Q9T Qbh Qabw.
Theorem YOh {F}(s t:state 64 F)hp r key value ret:let a:=table_arrays_at r in let tab:=Yo r in let size:=Yaw r in let cap:=Yde a in Ybl s hp r ->Yn s hp ->w2n hp<=w2n Yy ->mapped s ->Ya s(strlit "t")tab ->Ya s(strlit "key")key ->Ya s(strlit "value")value ->evaluate(Yh guestFn_htab_set,s)=(Some(panSem.Return ret),t) ->forall cell,w2n Yy<=w2n cell ->memory t cell=memory s cell.
Proof.
intros a tab size cap Ready Heap Limit M T K V Run cell High.
assert(Apart:YoY cell 8 tab(array_keys a)(array_nodes a)(array_order a)cap(Qat.table_stride r)).
{ apply(proj1(YfV(fun b n=>b=cell/\n=8)r));[|exact(conj eq_refl eq_refl)].
intros b n c w[-> ->]Seg;right;destruct Ready as(Base&Width&Wide&Contents);pose proof(YcE s hp _ _ _ _ Contents Base Wide c w Seg)as(_&_&End);lia. }
assert(Own:YD cell 8 cell)by(unfold YD;lia).
pose proof Ready as(Low&Width&Wide&Min&Ak&An&Ao&End&pos&frontier&live&slots&Lay&Head&Pool&Bal&Nx&Bound&Shape).
destruct Shape as[(_&Empty&_)|(Pos&root&tag&Routed)].
- exact(Yd5k s t hp r _ ret Ready Empty M T V Run cell 8 cell Apart Own).
- change(0<w2n frontier<=cap)in Nx;destruct slots as[|i rest].
+assert(Room:w2n pos<cap)by(unfold YuK in Bal;assert(E:(w2n pos=?0)=false)by(apply N.eqb_neq;lia);rewrite E in Bal;cbn[length]in Bal;lia).
pose proof Lay as((HR&NR&OR) &KL&KN&_);change(w2n(array_order a)+(cap+1)*8<=w2n hp)in End.
refine(YcQM s t tab hp(array_keys a)(array_nodes a)(array_order a)pos size(Qat.table_stride r)cap frontier(Word value)key ret _(proj1 Nx)ltac:(lia)ltac:(lia)_ Heap _ Limit M T V K Width Run cell High).
*split;[exact(conj Lay Head)|exists root,live,tag;auto].
*change(1<=array_half a)in Min;unfold cap,Yde;lia.
*change(w2n tab+88<=w2n hp);change(w2n tab+88<=w2n(array_nodes a))in HR;change(w2n(array_nodes a)+(cap+1)*32<=w2n(array_order a))in NR;lia.
+refine(Yd5u s t r pos frontier live tag i rest root(Word value)key ret Low An Pos _ M T V K Width Run cell 8 cell Apart Own).
exact(conj Lay(conj Head(conj Pool(conj Bal(conj Nx(conj Bound Routed)))))).
Qed.
End QDU.
Module Qabx.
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
Import Qae QiF Qad QN QT Qa7 Qap Qbe QgI Qab QDu.
Import Parameters.
Import QwX Qa9.
Import alignment.
Import Qat QYL Qhl QwX QcU Qabm QYY Qau Q2S.
Theorem Yd5v {F}(s t:state 64 F)hp r key value ret:let a:=table_arrays_at r in let tab:=Yo r in let size:=Yaw r in let cap:=Yde a in YaT s hp r ->Yn s hp ->w2n hp<=w2n Yy ->w2n key+size+7<=w2n tab ->mapped s ->Ya s(strlit "t")tab ->Ya s(strlit "key")key ->Ya s(strlit "value")value ->evaluate(Yh guestFn_htab_set,s)=(Some(panSem.Return ret),t) ->forall base bytes cell,88<=w2n base ->24<=bytes ->w2n base+bytes<=w2n hp ->YoY base bytes tab(array_keys a)(array_nodes a)(array_order a)cap(Qat.table_stride r) ->YD base bytes cell ->memory t cell=memory s cell.
Proof.
intros a tab size cap(Ready&Shape)Heap Limit Older M T K V Run base bytes cell Base Len Top Apart Own.
destruct Shape as[Empty|(pos&frontier&live&tag&slots&root&Pos&Row)].
- exact(Yd5k s t hp r _ ret Ready Empty M T V Run base bytes cell Apart Own).
- destruct Ready as(Low&Width&Wide&Min&Ak&An&Ao&End&Rep).
destruct slots as[|i rest].
+destruct(Yd4v s r pos frontier live tag root Row)as(Fresh&rt&l&g& (Routed&Journal) &Bound).
destruct Row as(Lay&Head&Pool&Bal&Nx&_);change(0<w2n frontier<=cap)in Nx.
assert(Room:w2n pos<cap)by(unfold YuK in Bal;assert(E:(w2n pos=?0)=false)by(apply N.eqb_neq;lia);rewrite E in Bal;cbn[length]in Bal;lia).
pose proof Lay as((HR&NR&OR) &KL&KN&_);change(w2n(array_order a)+(cap+1)*8<=w2n hp)in End.
refine(YbmY s t tab(array_keys a)(array_nodes a)(array_order a)pos size(Qat.table_stride r)cap frontier hp key value ret base bytes M Heap _ Limit _ T K V _ Base Len Top Apart Run cell Own).
*change(w2n tab+88<=w2n hp);change(w2n tab+88<=w2n(array_nodes a))in HR;change(w2n(array_nodes a)+(cap+1)*32<=w2n(array_order a))in NR;lia.
*change(1<=array_half a)in Min;unfold cap,Yde;lia.
*right;split;[exact Width|split;[split;[exact Fresh|exists rt,l,g;auto]|lia|| (repeat split;lia)]].
+exact(Yd5f s t r pos frontier live tag i rest root(Word value)key ret Low An Pos Row(or_intror Older)ltac:(pose proof(w2n_lt tab);lia)M T V K Width Run base bytes cell Apart Own).
Qed.
End Qabx.
Module Qaby.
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
Import Qae QiF Qaa Qad QN QT Qa7 Qap Qbe QgI Qab QDu.
Import Parameters.
Import QwX Qa9.
Import alignment.
Import Qat QYL Qhl QwX QEe QcU QIc QuP Q2u Q1P QhM QcH QpN.
Theorem Yd5w {F}(s t:state 64 F)hp r key value ret:let a:=table_arrays_at r in let tab:=Yo r in let size:=Yaw r in YaT s hp r ->Yn s hp ->aligned 3 hp ->w2n hp<=w2n Yy ->w2n key+size+7<=w2n tab ->mapped s ->Ya s(strlit "t")tab ->Ya s(strlit "key")key ->FLOOKUP(locals s)(strlit "value")=Some(Val value) ->evaluate(Yh guestFn_htab_set,s)=(Some(panSem.Return ret),t) ->YaT t hp r \/exists nodes order stop,Yn t stop/\aligned 3 stop/\YaT t stop(relocated_row r hp nodes order).
Proof.
intros a tab size(Ready&Shape)Heap Al Lim Older M T K V Run.
destruct Shape as[Empty|(pos&frontier&live&tag&slots&root&Pos&Row)].
{ left;exact(proj2(Yd4u s t hp r value ret Ready Empty M T V Run)). }
set(cap:=Yde a).
destruct(classical_dec(slots=[] /\w2n frontier=cap))as[(-> &Full)|Spare].
- assert(Q:YpU tab hp(array_keys a)(array_nodes a)(array_order a)cap(Qat.table_stride r)key size).
{ pose proof(proj1 Row)as Lay;pose proof Lay as((_&NR&_) &KL&_).
destruct Ready as(_&_&_&_&_&_&_&End&_).
change(w2n tab+88<=w2n(array_keys a))in KL;change(w2n(array_nodes a)+(cap+1)*32<=w2n(array_order a))in NR.
pose proof(proj1(proj1 Lay))as Lo;change(w2n tab+88<=w2n(array_nodes a))in Lo.
change(w2n(array_order a)+(cap+1)*8<=w2n hp)in End.
split;[apply Yblr;lia|split;[lia|apply(Yblt s tab(array_keys a)(array_nodes a)(array_order a)pos size(Qat.table_stride r)cap key Lay);[apply Yblr;lia|lia]]]. }
exact(Yd4x s t hp r pos frontier live tag root key value ret Ready Pos Row Full Heap Al Lim Q M T K V Run).
- left;pose proof Row as(Lay&Head&Pool&Bal&Nx&Rest);change(0<w2n frontier<=cap)in Nx.
assert(Room:Yd5Q frontier slots cap).
{ intro E;subst slots;assert(Ne:w2n frontier<>cap)by tauto.
unfold YuK in Bal;assert(Z:(w2n pos=?0)=false)by(apply N.eqb_neq;lia);rewrite Z in Bal;change(w2n frontier=2*w2n pos+0)in Bal.
unfold cap,Yde in*;lia. }
destruct Ready as(Base&Width&Step&Min&Ak&An&Ao&End&Rep).
assert(Fit:w2n key+size<=dimword 64)by(pose proof(w2n_lt tab);lia).
destruct(Yd5X s t r pos frontier live tag slots root value key ret Base An Pos Row Room(or_intror Older)Fit M T V K Width Run)as[Old|(p&d&New)].
+split;[exact(conj Base(conj Width(conj Step(Yd4h t r hp _ _ _ _ _ _ Min Ak An Ao End Pos Old))))|right;do 6 eexists;exact(conj Pos Old)].
+pose proof Lay as((_&_&Limit) &_&_&Bound&_);change(w2n Yy)with 2952790016 in Limit.
assert(P:0<w2n(pos+n2w 1)%w)by(rewrite Yq;[lia|change(dimword 64)with 18446744073709551616;lia]).
split;[exact(conj Base(conj Width(conj Step(Yd4h t r hp _ _ _ _ _ _ Min Ak An Ao End P New))))|right;do 6 eexists;exact(conj P New)].
Qed.
End Qaby.
Module Qabz.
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
Import QN QT QaQ Qaa QiF Qef.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QJ Qnj.
Import Qha QgV Qeg QdQ Qkl Qkb Qab.
Import alignment.
Import Qox QiP.
Import QmI Qok.
Import Qpi Qpj.
Local Abbreviation union_body:= (Yh guestFn_htab_union_into).
Local Abbreviation setter:= (Yh guestFn_htab_set).
Import QoC Qau Qek Qe6 QaL Qp4 Qfg Qm8 Qiy QoS QpY QnW QlV QnD QlA QZ QQl Qkk Qa9 QwX QaaB QND Qat Qpl QaK1.
Theorem Yd5x {F}(s t:state 64 F)r pos next live tag slots root:let a:=table_arrays_at r in let tab:=Yo r in let size:=Yaw r in let stride:=table_stride r in let lanes:=table_lanes r in let ks:=array_keys a in let ns:=array_nodes a in let ord:=array_order a in let cap:=Yde a in aligned 3 ks ->YlI size ->memaddrs t=memaddrs s ->be t=be s -> (forall b len cell,YV r b len ->YD b len cell ->memory t cell=memory s cell) ->YsP s r pos next live tag slots root ->YsP t r pos next live tag slots root.
Proof.
intros a tab size stride lanes ks ns ord cap Al Width Dom Endian Same(Layout&Head&Pool&Balance&Nx&Bound& (Idx&Parents&Entries) &Part&Prefix).
change(YdN s tab ks ns ord pos size stride cap)in Layout;change(0<w2n next<=cap)in Nx.
assert(Step:stride=8*lanes)by reflexivity.
change(forall b n cell,Yr5 tab ks ns ord cap stride b n ->YD b n cell ->memory t cell=memory s cell)in Same.
pose proof Layout as((Floor&NR&OR) &KF&KN&Pc&Small&Len&Str&Ks&Ns&Count&Ord).
assert(Slot:forall off v,off<=80 ->Yan s tab off v ->Yan t tab off v).
{ intros off v O[D V];split;[rewrite Dom;exact D|unfold Yl;rewrite(Same tab 88 _(or_introl(conj eq_refl eq_refl)));[exact V|]].
unfold YD;rewrite Yq by(pose proof(w2n_lt ns);lia);lia. }
assert(AnyNode:forall i off,0<w2n i<w2n next ->off<32 ->memory t(Yb6 ns i(n2w off))=memory s(Yb6 ns i(n2w off))).
{ intros i off Valid O;apply(Same ns((cap+1)*32));[right;right;left;auto|].
assert(Of:w2n(n2w off:word 64)=off)by(rewrite w2n_n2w,N.mod_small;[reflexivity|change(off<18446744073709551616);lia]).
unfold YD;rewrite(YsI ns i(n2w off)cap ltac:(pose proof(w2n_lt ord);lia)ltac:(lia)ltac:(lia)),Of;lia. }
assert(Node:forall i off,live i ->off<32 ->memory t(Yb6 ns i(n2w off))=memory s(Yb6 ns i(n2w off)))by(intros;eapply AnyNode;auto).
assert(Routed:Ywt t tab ns ord root size pos cap live tag(fun i=>QnD.slot_address ks i stride)).
{ pose proof Idx as(_&_&_&_&_&_&Root&Tree&Rows).
split.
+split;[exact(proj1 Layout)|split;[exact Pc|]].
repeat first[split;[apply Slot;[lia|assumption]|]|split;[apply(Y4g s t ns ns root _ cap live tag Tree);intros i off Alive O;split;[apply Node;assumption|rewrite Dom;auto]|]].
intros j In;destruct(Rows j In)as(i&Read&Alive);exists i;split;[|exact Alive].
rewrite(Same ord((cap+1)*8));[exact Read|right;right;right;auto|].
unfold YD;rewrite(YPT ord j cap OR ltac:(lia));lia.
+set(bits:=n2w(size*8):word 64)in*.
assert(Tree0:YpQ s ns bits live tag)by(unfold bits;rewrite<-word_mul_n2w;exact(proj1 Tree)).
apply(Ybbo s t ns ns bits live tag Tree0(fun i=>QnD.slot_address ks i stride)(fun i=>QnD.slot_address ks i stride));[| |exact Part|exact Prefix].
*intros i side Alive _;unfold Ylv;destruct side;rewrite Node by(assumption||lia);reflexivity.
*intros i q Alive Tag Cut;pose proof(Bound i Alive)as Valid.
assert(Fit:w2n ks+(cap+1)*stride<dimword 64)by(pose proof(w2n_lt ns);lia).
destruct(Ybme ks i size stride lanes cap Al Step Small ltac:(lia)Fit)as(_&Cells).
assert(A:QnD.slot_address ks i stride=(ks+i*n2w stride)%w).
{ unfold QnD.slot_address,byte_offset;rewrite<-(n2w_w2n i)at 2;rewrite word_mul_n2w;reflexivity. }
assert(J:w2n q/8<size).
{ unfold bits in Cut;rewrite w2n_n2w in Cut;apply N.Div0.div_lt_upper_bound;pose proof(N.mod_le(size*8)(dimword 64)ltac:(discriminate));lia. }
unfold Ydj,Yio,mem_load_byte;rewrite Dom,Endian,A.
rewrite(Same ks((cap+1)*stride));[reflexivity|right;left;auto|apply Cells;exists(w2n q/8);auto]. }
split.
- change(YdN t tab ks ns ord pos size stride cap);pose proof(proj1 Layout)as Range;unfold YdN;repeat first[assumption|solve[eapply Slot;[lia|assumption]]|split;[apply Slot;[lia|assumption]|]|split;[assumption|]].
- split;[|].
+intros off v Cases;apply Slot;[destruct Cases as[[= -> ->]|[[= -> ->]|[[= -> ->]|[= -> ->]]]];lia|apply Head;exact Cases].
+split.
*destruct Pool as(H&U&All&Links);split;[apply Slot;[lia|exact H]|split;[exact U|split;[exact All|]]].
apply(YcUP s t ns slots Links);intros i I;apply AnyNode;[rewrite Forall_forall in All;exact(proj1(All i I))|lia].
*split;[exact Balance|split;[exact Nx|split;[exact Bound|]]].
split;[|exact(proj2 Routed)];split;[exact(proj1 Routed)|split].
-- pose proof Idx as(_&_&_&_&_&_&_& (Tree&Top&_) &_).
exact(Yd0o s(memory t)ns ns root(n2w size*n2w 8)%w live tag Parents Tree Top Node).
-- intros j J;destruct(Entries j J)as(i&E&I&Tag&Back);exists i;split.
++change(memory t(Yf8 ord j)=Word i);rewrite(Same ord((cap+1)*8));[exact E|right;right;right;auto|].
unfold YD;rewrite(YPT ord j cap OR ltac:(lia));lia.
++split;[exact I|split;[exact Tag|change(YgE(memory t)ns i 16=j);unfold YgE;rewrite Node by(exact I||lia);exact Back]].
Qed.
End Qabz.
Module Qfu.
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
Import QN QT QaQ Qaa QiF Qef.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QJ Qnj.
Import Qha QgV Qdr Qkl Qkb Qab.
Import alignment.
Import QiP.
Import QmI Qok.
Import Qpi Qpj.
Local Abbreviation union_body:= (Yh guestFn_htab_union_into).
Local Abbreviation setter:= (Yh guestFn_htab_set).
Import QoC Qau Qek Qp4 QZ Qkk Qa9 QwX QcU Qat Qpl QaQ Qabz QJw Qm5.
Lemma Yfc {F}(s t:state 64 F)hp r:YaT s hp r ->memaddrs t=memaddrs s ->be t=be s -> (forall b len cell,YV r b len ->YD b len cell ->memory t cell=memory s cell) ->YaT t hp r.
Proof.
intros((Base&Width&Wide&Rep) &Shape)Dom Byte Same;pose proof Rep as(Min&Al&An&Ao&End&pos&next&live&slots&Layout&_).
split.
- split;[exact Base|split;[exact Width|split;[exact Wide|exact(Ymt s t hp hp _ _ _(table_lanes r)_ Rep(N.le_refl _)Width eq_refl Dom Byte Same)]]].
- destruct Shape as[Empty|(p&q&vl&tag&free&root&Pos&Linked)].
+left;unfold YeB,Yl in*.
rewrite(Same(Yo r)88 _(or_introl(conj eq_refl eq_refl)));[exact Empty|].
destruct Layout as((Floor&NR&OR) &_);unfold YD;rewrite Yq by(pose proof(w2n_lt(array_nodes(table_arrays_at r)));lia);lia.
+right;exists p,q,vl,tag,free,root;split;[exact Pos|exact(Yd5x s t r p q vl tag free root Al Width Dom Byte Same Linked)].
Qed.
Lemma Yd5y {F}(s t:state 64 F)hp changed other:YaT s hp other ->Yau(YV other)changed ->memaddrs t=memaddrs s ->be t=be s ->Ywz(YE8 changed)(memory s)(memory t) ->YaT t hp other.
Proof.
intros Row Sep D B W;apply(Yfc s t hp other Row D B).
intros b len addr Seg Cell;apply W;apply(Yd3h changed b len addr);[intros c k e n[-> ->]S;exact(Sep b len e n Seg S)|exact Cell].
Qed.
End Qfu.
Module Qac0.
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
Import Qae QiF Qad QN QT Qa7 Qap Qbe QgI Qab.
Import Parameters.
Import Qa9.
Import alignment.
Import Qat QaJ QYL Qhl QcU Qabx Qaby QuP Qfu Qbh.
Lemma Yd5z {F}(s t:state 64 F)hp stop row peer ns ord:Ybl s hp peer ->Ybl t stop(relocated_row row hp ns ord) ->Yau(YV peer)row ->Yau(YV peer)(relocated_row row hp ns ord).
Proof.
intros(Base&Width&Wide&Rep)(_&_&_&Min&Ak&An&Ao&End&pos&next&live&slots&Layout&_)Old.
pose proof Layout as((H&NR&OR) &KL&KN&_).
intros b len c n Seg Target;pose proof(YcE s hp _ _ _ _ Rep Base Wide b len Seg)as(_&_&Below).
destruct Target as[(-> & ->)|[(-> & ->)|[(-> & ->)|(-> & ->)]]].
- apply(Old b len(Yo row)88 Seg);left;auto.
- left;exact Below.
- left;cbn[relocated_row table_arrays_at array_keys array_nodes]in KN|-*;lia.
- left;cbn[relocated_row table_arrays_at array_keys array_nodes array_order]in KN,NR|-*;lia.
Qed.
Theorem Yd60 {F}(s t:state 64 F)hp r peer key value ret:YaT s hp r ->YaT s hp peer ->Yau(YV peer)r ->Yn s hp ->aligned 3 hp ->w2n hp<=w2n Yy ->w2n key+Yaw r+7<=w2n(Yo r) ->mapped s ->Ya s(strlit "t")(Yo r) ->Ya s(strlit "key")key ->Ya s(strlit "value")value ->evaluate(Yh guestFn_htab_set,s)=(Some(panSem.Return ret),t) ->YaT t hp peer/\(YaT t hp r \/exists ns ord stop,Yn t stop/\aligned 3 stop/\ YaT t stop(relocated_row r hp ns ord) /\Yau(YV peer)(relocated_row r hp ns ord)).
Proof.
intros Row Peer Apart Ptr Al Limit Older M T K V Run.
pose proof(Yd5v s t hp r key value ret Row Ptr Limit Older M T K V Run)as W.
pose proof Peer as((Base&Width&Wide&Contents) &_).
split.
- apply(Yfc s t hp peer Peer(proj1(evaluate_invariants _ _ _ _ Run))(proj1(proj2(proj2(evaluate_invariants _ _ _ _ Run))))).
intros b len c Seg Own;destruct(YcE s hp _ _ _ _ Contents Base Wide b len Seg)as(Low&Len&Top).
exact(W b len c Low Len Top(proj1(YfV _ _)Apart b len Seg)Own).
- destruct(Yd5w s t hp r key(Word value)ret Row Ptr Al Limit Older M T K V Run)as[Same|(ns&ord&stop&Hp&Align&New)].
+left;exact Same.
+right;exists ns,ord,stop;exact(conj Hp(conj Align(conj New(Yd5z s t hp stop r peer ns ord(proj1 Peer)(proj1 New)Apart)))).
Qed.
End Qac0.
Module Q3R.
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
Import QiF Qaa QN QT Qa7 Qap Qbe QgI Qab.
Import Parameters.
Import Qa9.
Import alignment.
Import Qat QaJ QYL Qhl Qm5 Qau QuP QJw.
Lemma Yd61 {F}(t:state 64 F)r hp ns ord stop base bytes:Ybl t stop(relocated_row r hp ns ord) ->w2n base+bytes<=w2n hp ->YU base bytes(Yo r)88 ->Yau(fun b n=>b=base/\n=bytes)(relocated_row r hp ns ord).
Proof.
intros(_&_&_&Min&Ak&An&Ao&End&pos&next&live&slots&Layout&_)Below Header.
pose proof Layout as((H&NR&OR) &KL&KN&_).
intros b len c n[-> ->]Target;destruct Target as[(-> & ->)|[(-> & ->)|[(-> & ->)|(-> & ->)]]].
- exact Header.
- left;exact Below.
- left;cbn[relocated_row table_arrays_at array_keys array_nodes]in KN|-*;lia.
- left;cbn[relocated_row table_arrays_at array_keys array_nodes array_order]in KN,NR|-*;lia.
Qed.
Lemma Yd62 r child:w2n child+280<=dimword 64 ->Yau(fun b n=>b=child/\n=280)r -> ~YE8 r(child+n2w 176)%w/\ ~YE8 r(child+n2w 272)%w.
Proof.
intros Room Apart;split;apply(Yd3h r child 280);try exact Apart;unfold YD;rewrite Yq by lia;lia.
Qed.
End Q3R.
Module QlN.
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
Import QiF QN QT Qa7 Qap Qbe QgI Qab.
Import Parameters.
Import Qa9.
Import alignment.
Import Qat QYL Qhl QcU.
Lemma YrR {F}(s:state 64 F)hp stop r:w2n hp<=w2n stop ->YaT s hp r ->YaT s stop r.
Proof.
intros H((Base&W&S&Min&Ak&An&Ao&End&Rest) &Link).
exact(conj(conj Base(conj W(conj S(conj Min(conj Ak(conj An(conj Ao(conj(N.le_trans _ _ _ End H)Rest))))))))Link).
Qed.
End QlN.
Module Q1W.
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
Import QAw.
Open Scope N_scope.
Import QN QT.
Import FrameIterationWork QeG.
Import Qww Qa7 Qa2 Qa3 QJ.
Import ProtectedGlobal.
Import QQ Qab.
Local Opaque evaluate.
Import QaH Qbb Qaf QG.
Import SourceSemantics.
Import Qah Qak QbI QcI Qaq QaV QiB Qdx Qap.
Import asm.
Import panLang.
Import Qig.
Import Parameters.
Import QY Qah Qaw.
Import SourceSemantics Parameters.
Import QHK QyN QZJ QaQ Qdt QhA Qy4 QaN0 Qa5 Qbb QaMx QAl QaN4 Qln QaMy QaN5 QaNE QDU QaJ Qae Qat Qad.
Definition Yd63 {F}(s:state 64 F)tab:=exists hp r,Yn s hp/\w2n hp<=w2n Yy/\Yo r=tab/\Ybl s hp r.
Lemma Yd64 {F}(s t:state 64 F)field holder tab key addr r:mapped s ->YF7 s field holder tab key ->Yd63 s tab ->w2n Yy<=w2n addr ->evaluate(Yh guestFn_htab_set,s)=(r,t) ->Yah r ->memory t addr=memory s addr.
Proof.
intros M Fields(hp&row&Ptr&Limit& <- &Row)High Run Flow.
destruct(YcOd s t r(proj1 M)Run Flow)as(rv& ->).
unfold YF7 in Fields;destruct(YX8 field)as[[g off]name];destruct Fields as(_&_&_&T&K&V).
exact(YOh s t hp row key(n2w 1)rv Row Ptr Limit M T K V Run addr High).
Qed.
Definition Yd65 {F}(en:state 64 F)addr:=forall site s xs b ls rt,reached YaN en site s ->YJ site(strlit "htab_set")xs ->QJ.entry_call s(strlit "htab_set")xs b ls rt ->forall field h tab key,YF7(set_locals ls(dec_clock s))field h tab key -> (YcQN(set_locals ls(dec_clock s))tab \/Yd63(set_locals ls(dec_clock s))tab) \/YfJ b(set_locals ls(dec_clock s))addr.
Theorem Yd66 input ctxt s0 k en addr initial:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in reached QG.entry_call start YaN en ->scratchStart<=w2n addr ->YgY en addr ->Yd65 en addr ->YcPU en addr initial.
Proof.
intros D start Root Floor Order Htab.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YQ guestAst _ s0 D)]).
assert(Base:base_addr start=n2w sourceBase)by exact(Yaa _ _ _ D).
refine(YcPy input ctxt s0 k en addr initial D Root Floor _ _).
- intros site xs Here u b ls rt r t Visit Prior Enter E Flow.
assert(Cu:code u=Yi)by(rewrite(YlT _ _ _ _ Visit),(YlT _ _ _ _ Root);exact(proj1 M)).
destruct(YcOZ en u site xs(YN _ _(proj1 M)_ _ Root)Visit Here)as(field& ->).
destruct(YCt u field b ls rt Cu Enter)as(-> &h&tab&key&Fields&_).
destruct(Htab _ _ _ _ _ _ Visit Here Enter field h tab key Fields)as[Layout|Writes].
+assert(Mu:mapped(set_locals ls(dec_clock u)))by(split;[exact Cu|change(memaddrs u=ordinaryDomain);rewrite(YbH _ _ _ _ Visit),(YbH _ _ _ _ Root);exact(proj2 M)]).
destruct Layout as[Fresh|Linked];unfold YnW in*;[rewrite(YcQO _ t field h tab key addr r Mu Fields Fresh Floor E Flow)|rewrite(Yd64 _ t field h tab key addr r Mu Fields Linked Floor E Flow)];exact Prior.
+unfold YnW in*;rewrite(Yh0 _(set_locals ls(dec_clock u))addr Cu Writes(_,_) (reached_root _ _) (QbI.checked_callee _ _ _ _ _ _ Cu Enter)r t E);exact Prior.
- intros site xs Here u b ls rt r t Visit Prior Enter E Flow.
pose proof(reached_trans _ _ _ _ _ _ Root Visit)as All;assert(Lane:=YcPv start u site xs _ ls rt M Base All Here Enter).
destruct(Order _ _ Visit(YbrH _ _ _ Here(or_intror eq_refl)))as[(lo&hi&_&Sp&Bound)(hp&fp&sp&Ptr&Ordered)].
assert(Arenas:YcPI(set_locals ls(dec_clock u))addr).
{ destruct(proj2 Ptr)as(_&S);change(FLOOKUP(globals u)(strlit "scratch_ptr")=Some(ValWord sp))in S.
rewrite S in Sp;injection Sp as<-;exists hp,fp,sp;exact(conj Ptr(conj Ordered(proj2 Bound))). }
assert(Fields:YcPH(set_locals ls(dec_clock u))).
{ split;[|exact Lane];intros i e st val In Seen Read.
assert(Cs:code u=Yi)by exact(YN _ _(proj1 M)_ _ All).
pose proof Enter as(vs&Args&Look&Tick);pose proof(Yal _ _ _ _ _ _ _ _ _ Cs decoder_code Look)as Eq;subst b.
exact(YcPS start u st site xs _ ls rt i e val(proj1 M) (YXh input ctxt s0 k D)All Here Enter Seen Read). }
unfold YnW in*;rewrite(YcPK start u t site xs b ls rt r addr M Base All Here Enter Floor Arenas Fields E Flow);exact Prior.
Qed.
End Q1W.
Module Qac1.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QT QN QU Qap Qab Qjj.
Open Scope N_scope.
Local Opaque Yi evaluate.
Import QsX QdH QZ.
Import asm.
Import QmZ QaP Qf0 QpE QJ QaL QaAr.
Lemma Yd67 {F} (s u t:state 64 F)tab current r:code s=Yi ->Ya s(strlit "t")tab ->Yan s tab 24 current ->YbY4 s tab current ->Yam YIV s=true ->evaluate(truncate_body,dec_clock s)=(None,u) ->evaluate(YKU,s)=(r,t) ->r<>Some TimeOut ->Ya u(strlit "t")tab/\Yan u tab 24(current-n2w 1)%w.
Proof.
intros Code T Count Layout On Body Loop Good.
destruct(YaXr s u t r Code On Body Loop Good)as(args&ls&sh&entry&fin&_&Fr&_&Delete&Out&Arg).
pose proof(f_equal(@memory 64 F)Fr:memory entry=memory s)as Mem.
pose proof(f_equal(@memaddrs 64 F)Fr:memaddrs entry=memaddrs s)as Dom.
assert(CodeE:code entry=Yi)by(rewrite(f_equal(@code 64 F)Fr:code entry=code s);exact Code).
assert(CountE:Yan entry tab 24 current)by(unfold Yan,Yl;rewrite Dom,Mem;exact Count).
pose proof(YbY6 entry fin tab current CodeE(Arg tab T)CountE(YbY5 s entry _ _ Mem Dom Layout)Delete)as New.
split;[unfold Ya;rewrite(proj1(YaXq(dec_clock s)u Code Body));exact T|].
unfold Yan,Yl;rewrite(f_equal(@memory 64 F)Out:memory u=memory fin),(f_equal(@memaddrs 64 F)Out:memaddrs u=memaddrs fin);exact New.
Qed.
End Qac1.
Module Qac2.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QT QN QU Qap Qab Qjj.
Open Scope N_scope.
Local Opaque Yi evaluate.
Import QsX QdH QZ.
Import asm.
Import QmZ Qbg QQ Qbn QaP Qao Qay Qf0 QpE QJ QX9 QaL Qt2 QaAr Qac1 Qa2y QcU QaJ Qat QlW Qbv Qa9 QTE.
Lemma Yd68 {F}(s:state 64 F)hp r:Ybl s hp r ->Yan s(Yo r)24(load_table(memory s)(Yo r)24).
Proof.
intros(_&_&_&_&_&_&_&_&pos&next&live&slots&Layout&_).
destruct Layout as(_&_&_&_&_&_&_&_&_& (D&Cell) &_);unfold load_table,Yl in*;rewrite Cell;exact(conj D Cell).
Qed.
Lemma Yd69 {F}(s:state 64 F)hp r current:Ybl s hp r ->Yl s(Yo r)24=Word current ->0<w2n current ->YbY4 s(Yo r)current/\YaaA s(Yo r)(Yaw r).
Proof.
intros(_&_&_&_&_&_&_&_&pos&next&live&slots&Layout&_&_&_&_&_&Shape)Cell Positive.
destruct Layout as(_&_&_&_&_&Len&_&_&Ns& (_&Count) &_);rewrite Cell in Count;injection Count as Eq;subst pos.
destruct Shape as[(Zero&_)|(Pos&root&tag&Index&_)].
{ rewrite Zero in Positive;change(0<0)in Positive;lia. }
split;[exact(YbY8 _ _ _ _ _ _ _ _ _ _ Positive Index)|].
destruct Index as(_&_&_&_&_&_&Root& (Tree&Top&_) &_).
do 2 eexists;exists live,tag;split;[intros off w[E|[E|E]];injection E as -> ->;first[exact Len|exact Ns|exact Root]|auto].
Qed.
Theorem Yd6A {F}(start finish:state 64 F)hp row saved n price r k:YaT start hp row ->Yaa4 start(Yo row)saved n ->Yaw row+32<dimword 64 ->YaZu(YMj(n2w 1)(Yaw row*8))(Yaw row)=Some price ->evaluate(YKU,start)=(r,finish) ->r<>Some TimeOut ->source_work YA YKU start=Some k ->k<=7+(7+(27+price))*n.
Proof.
intros Live Header Fit Calc Run Good Work;set(tab:=Yo row)in*.
pose proof Header as(M0&T0&N0&_).
eapply(Yos YA YIV truncate_body(fun s j=>truncate_reached start s/\ evaluate(YKU,s)=(r,finish) /\ Yaa4 s tab saved j) (27+price)); [|exact(conj(truncate_first start) (conj Run Header))|exact Run|exact Good|exact Work].
intros s j v res u(Reach&Loop&Mapped&T&N&D&current&Cell& ->)Guard NZ Clock Body Ok.
pose proof(Yaa1 _ _ _ _ _ T N D Cell Guard NZ)as Above.
destruct(Yd4t start s hp row saved M0 T0 N0 Live Reach)as(_&_&_&Ready&Shape).
destruct(Yd69 s hp row current Ready Cell ltac:(lia))as(Layout&Ordered).
split;[intros h W;exact(YaaB(dec_clock s)tab(Yaw row)price Mapped T Fit Ordered Calc res u h Body Ok W)|].
destruct res as[res|];[destruct res;try lia;exfalso;eapply Yaa2;exact Body|].
assert(On:Yam YIV s=true).
{ unfold Yam;rewrite Guard;cbn[ValWord];destruct(bool_decide(v=n2w 0))eqn:Z;[apply bool_decide_spec in Z;contradiction|].
destruct(clock s=?0)eqn:C;[apply N.eqb_eq in C;lia|reflexivity]. }
destruct(Yd67 s u finish tab current r(proj1 Mapped)T(conj D Cell)Layout On Body Loop Good)as(Tu&Du&New).
set(next:=(current-n2w 1)%w)in*.
assert(Rank:w2n next+1=w2n current)by(unfold next;rewrite word_sub_w2n by(apply WORD_LS;change(1<=w2n current);lia);change(w2n current-1+1=w2n current);lia).
destruct(YaXq(dec_clock s)u(proj1 Mapped)Body)as(Loc&_).
exists(w2n next-w2n saved);split;[lia|split;[eapply truncate_next;eassumption|]].
split.
{ change(evaluate(While YIV truncate_body,s)=(r,finish))in Loop;rewrite evaluate_eqn in Loop;cbn[evaluate_body]in Loop;rewrite Guard in Loop;cbn[ValWord]in Loop.
destruct(bool_decide(v=n2w 0))eqn:Z;[apply bool_decide_spec in Z;contradiction|];destruct(clock s=?0)eqn:X;[apply N.eqb_eq in X;lia|].
cbn[negb]in Loop;rewrite fix_clock_evaluate,Body in Loop;exact Loop. }
split;[exact(YI truncate_body(dec_clock s)u None Body Mapped)|split;[unfold Ya;rewrite Loc;exact T|split;[unfold Ya;rewrite Loc;exact N|]]].
split;[rewrite(proj1(evaluate_invariants _ _ _ _ Body));exact D|exists next;split;[exact New|reflexivity]].
Qed.
Theorem Yd6B {F}(s:state 64 F)hp row saved price:mapped s ->Ya s(strlit "t")(Yo row) ->Ya s(strlit "n")saved ->YaT s hp row ->Yaw row+32<dimword 64 ->YaZu(YMj(n2w 1)(Yaw row*8))(Yaw row)=Some price ->QbT.Ybq s(Yh guestFn_htab_truncate) (15+(7+(27+price))*(w2n(load_table(memory s)(Yo row)24)-w2n saved)).
Proof.
intros M T N Live Fit Calc.
set(excess:=w2n(load_table(memory s)(Yo row)24)-w2n saved).
replace(15+(7+(27+price))*excess)with(5+(1+((7+(7+(27+price))*excess)+2)))by lia.
apply Yaa5;intros v Read t u k Run Good Work.
set(en:=set_var(strlit "stride")v s)in*.
apply(Yd6A en u hp row saved excess price t k);try assumption.
- apply(YiZ s en hp row);[unfold en,Yj,set_var;destruct s;reflexivity|exact Live].
- destruct(Yd68 s hp row(proj1 Live))as(D&Cell).
split;[exact M|split;[apply Yat;[discriminate|exact T]|split;[apply Yat;[discriminate|exact N]|split;[exact D|eexists;split;[exact Cell|reflexivity]]]]].
Qed.
Definition Y2E size excess:=option_map(fun price=>15+(7+(27+price))*excess)(YaZu(YMj(n2w 1)(size*8))size).
Theorem Yd6C {F}(s:state 64 F)hp row saved bound:mapped s ->Ya s(strlit "t")(Yo row) ->Ya s(strlit "n")saved ->YaT s hp row ->Yaw row+32<dimword 64 ->Y2E(Yaw row)(w2n(load_table(memory s)(Yo row)24)-w2n saved)=Some bound ->QbT.Ybq s(Yh guestFn_htab_truncate)bound.
Proof.
intros M T N Live Fit Quote;unfold Y2E in Quote;destruct(YaZu _ _)as[price|]eqn:Q;[injection Quote as<-|discriminate].
exact(Yd6B s hp row saved price M T N Live Fit Q).
Qed.
End Qac2.
Module Qac3.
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
Import QU QQ Qjj Qaaf Qaag QsX QaQ Qa1 QT QN QpE QaP QaA Qbg.
Open Scope N_scope.
Local Opaque evaluate.
Import Qab QcU Qm5 Qat QaQ.
Lemma Yd6D {F}(s t:state 64 F)hp row:mapped s ->Ya s(strlit "t")(Yo row) ->YaT s hp row ->evaluate(truncate_body,s)=(None,t) ->Ywz(YE8 row)(memory s)(memory t).
Proof.
intros M T Row Run;destruct(YaXq s t(proj1 M)Run)as(_&ret& (args&ls&sh&en&last&Lookup&At&Vars&Del&End&Tab) &_).
destruct(YiZ s en hp row At Row)as(Ready&_).
assert(Code:code en=Yi)by(rewrite(f_equal(@code 64 F)At:code en=code s);exact(proj1 M)).
intros addr Out;rewrite(f_equal(@memory 64 F)End:memory t=memory last),(Ywu en last row hp ret Ready Code(Tab _ T)Del addr Out),(f_equal(@memory 64 F)At:memory en=memory s);reflexivity.
Qed.
Theorem Yd6E {F}(s t:state 64 F)hp row:mapped s ->Ya s(strlit "t")(Yo row) ->YaT s hp row ->evaluate(YKU,s)=(None,t) ->YaT t hp row/\Ywz(YE8 row)(memory s)(memory t).
Proof.
remember(clock s)as fuel;revert s Heqfuel;induction fuel as[fuel IH]using(well_founded_induction N.lt_wf_0).
intros s ->Map T Row Run.
change(evaluate(While YIV truncate_body,s)=(None,t))in Run;rewrite evaluate_eqn in Run;cbn[evaluate_body]in Run.
destruct(eval s YIV)as[[[v]| | ]|]eqn:G;try discriminate Run.
destruct(negb(bool_decide(v=n2w 0)))eqn:Take in Run;[|injection Run as<-;split;[exact Row|intros a _;reflexivity]].
destruct(clock s=?0)eqn:C in Run;[discriminate Run|];rewrite fix_clock_evaluate in Run.
destruct(evaluate(truncate_body,dec_clock s))as[[exit|]u]eqn:Body in Run.
{ destruct exit;try discriminate Run;exfalso;first[exact(Yd1j _ _ Body)|exact(Yaa2 _ _ Body)]. }
assert(Dec:YaT(dec_clock s)hp row)by(apply(YiZ s _ hp row);[unfold Yj,dec_clock;destruct s;reflexivity|exact Row]).
destruct(Yd4s(dec_clock s)u hp row Map T Dec Body)as(Loc&Next).
pose proof(Yd6D(dec_clock s)u hp row Map T Dec Body)as First.
pose proof(evaluate_clock _ _ _ _ Body)as Clock;change(clock u<=clock s-1)in Clock;apply N.eqb_neq in C.
destruct(IH(clock u)ltac:(lia)u eq_refl(YI _ _ _ _ Body Map)ltac:(unfold Ya;rewrite Loc;exact T)Next Run)as(Final&More).
split;[exact Final|intros addr Out;rewrite(More addr Out);exact(First addr Out)].
Qed.
Theorem Yd6F {F}(s t:state 64 F)hp row ret:mapped s ->Ya s(strlit "t")(Yo row) ->YaT s hp row ->evaluate(Yh guestFn_htab_truncate,s)=(Some(panSem.Return ret),t) ->YaT t hp row/\Ywz(YE8 row)(memory s)(memory t).
Proof.
intros M T Row Run.
destruct(returned_decl _ _ _ _ _ _ _ Run)as(v&fin&_&Tail& ->).
set(entry:=set_var(strlit "stride")v s)in*.
destruct(YdO YKU(panLang.Return(panLang.Const(n2w 0)))entry fin ret(fun a b w=>Yd1o YIV truncate_body a b w eq_refl)Tail)as(u&Loop&End).
rewrite evaluate_eqn in End;cbn[evaluate_body eval]in End;destruct(_<=?_)in End;[injection End as _<-|discriminate End].
assert(RowEn:YaT entry hp row)by(apply(YiZ s entry hp row);[unfold entry,Yj,set_var;destruct s;reflexivity|exact Row]).
destruct(Yd6E entry u hp row M(Yat s(strlit "stride")v(strlit "t")_ ltac:(discriminate)T)RowEn Loop)as(L&W).
split;[apply(YiZ u _ hp row);[unfold Yj,empty_locals;destruct u;reflexivity|exact L]|exact W].
Qed.
End Qac3.
Module Qac4.
Import Base Classical.
Import words.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import Ast.
Import QN QT QU QQ QJ QaN6 Qjj Qbv QaQ.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QbM Que QkZ Qap Qao Qay QpE QabI QcU Qac3 Qac2 Qm5 Qat Qa2y Qt2 Qab.
Theorem Yd6G {F}(s t:state 64 F)child ti ni hp row price k:mapped s ->Ya s(strlit "child")child ->Yo row=load_table(memory s)child ti ->YaT s hp row ->Yaw row+32<dimword 64 ->YaZu(YMj(n2w 1)(Yaw row*8))(Yaw row)=Some price ->evaluate(YQd ti ni,s)=(None,t) ->source_work YA(YQd ti ni)s=Some k ->locals t=locals s/\YaT t hp row/\Ywz(YE8 row)(memory s)(memory t) /\ k<=24+(7+(27+price))*Yd4p(memory s)child ti ni.
Proof.
intros Map Child Addr Live Fit Calc Run Work.
set(tab:=load_table(memory s)child ti)in*;set(saved:=load_table(memory s)child ni).
destruct(YCb _ _ _ _ _ Run Work)as(vs&b&ls&sh&rv&z&j&Args&L&Call&J& -> & ->).
change(extra.OPT_MMAP(eval s)[YlN ti;YlN ni]=Some vs)in Args;cbn[extra.OPT_MMAP]in Args.
destruct(eval s(YlN ti))as[x|]eqn:A;try discriminate Args.
destruct(eval s(YlN ni))as[y|]eqn:B;try discriminate Args;injection Args as<-.
destruct(YcQ8 s child ti x Child A)as(_& ->);destruct(YcQ8 s child ni y Child B)as(_& ->).
unfold lookup_code in L;rewrite(proj1 Map),truncate_decl in L;destruct(_&&_)%bool in L;[injection L as<- <- <-|discriminate L].
lazymatch type of Call with evaluate(_,?st)=_=>set(en:=st)in*end.
assert(Row:YaT en hp row)by(apply(Yh6 s en hp row);[reflexivity|reflexivity|reflexivity|exact Live]).
assert(Tab:Ya en(strlit "t")(Yo row))by(rewrite Addr;reflexivity).
pose proof(Yd6B en hp row saved price Map Tab eq_refl Row Fit Calc(Some(panSem.Return rv))z j Call ltac:(discriminate)J)as Bound.
destruct(Yd6F en z hp row rv Map Tab Row Call)as(Kept&Frame).
split;[reflexivity|split;[apply(Yh6 z _ hp row);[reflexivity|reflexivity|reflexivity|exact Kept]|split;[exact Frame|]]].
unfold Yd4p;fold tab saved;change(9+j<=24+(7+(27+price))*(w2n(load_table(memory s)tab 24)-w2n saved)).
change(j<=15+(7+(27+price))*(w2n(load_table(memory s)(Yo row)24)-w2n saved))in Bound;rewrite Addr in Bound;lia.
Qed.
End Qac4.
Module QEl.
Import Base Classical.
Import words.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QG QN QT QU QQ QJ Qac QaY Qjj Qaaj Qbv QaQ.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QbM Qap Qao Qay QpE QaAY QabI QcU Qfu Qm5 Qat Qab Qac4 Qa9 QabJ QaN7.
Definition Yd6H {F}(start:state 64 F):=forall s child,reached QG.entry_call start(Yh guestFn_rollback_child_access)s ->Ya s(strlit "child")child ->exists hp account storage,~YE8 account(child+n2w 176)%w/\ Yo account=load_table(memory s)child 168/\Yo storage=load_table(memory s)child 176/\ Yaw account=20/\Yaw storage=52/\YaT s hp account/\YaT s hp storage/\ Yau(YV storage)account.
Theorem Yd6I {F}(start:state 64 F):mapped start ->Yd6H start ->YcQA start.
Proof.
intros Map Rows caller child ti ni entry Prefix Ch Reach Mem m tab saved T N Paid Live.
assert(J:exists bytes,@Yd1t F tab bytes m).
{ unfold tab,m;destruct Prefix as[(-> & -> &Here)|(-> & -> &s&Here&A)].
- destruct(Rows caller child Here Ch)as(hp&account&storage&Outside&Ac&St&A20&S52&AR&SR&Away).
rewrite<-Ac;eexists;apply Yd4r;exact(proj2 AR).
- assert(C:Ya s(strlit "child")child)by(unfold Ya in*;rewrite(Yil _ _ _ _ A)in Ch;exact Ch).
destruct(Rows s child Here C)as(hp&account&storage&Outside&Ac&St&A20&S52&AR&SR&Away).
pose proof(path_mapped _ _ _ _ Map Here)as M.
destruct(Yaz YA(YQd 168 264)s)as(j&J).
destruct(Yd6G s caller child 168 264 hp account 8234 j M C Ac AR ltac:(rewrite A20;reflexivity)ltac:(rewrite A20;vm_compute;reflexivity)A J)as(Loc&AM&Write&AC).
pose proof(Yd5y s caller hp account storage SR Away(proj1(evaluate_invariants _ _ _ _ A))(proj1(proj2(proj2(evaluate_invariants _ _ _ _ A))))Write)as SM.
assert(Slot:load_table(memory caller)child 176=load_table(memory s)child 176).
{ unfold load_table;f_equal;exact(Write _ Outside). }
rewrite Slot,<-St;eexists;apply Yd4r;exact(proj2 SM). }
destruct J as(bytes&Journal).
destruct(Yd4q tab bytes saved m Journal)as(fuel&n&Calc&Cap&Delta).
left;eexists _,_,n;split;[exact Calc|rewrite reflected_heap_node_limit in Cap;change(N.of_nat n<=18446744073709551616);lia].
Qed.
End QEl.
Module Qdu.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QT QN Qcf Qbc QaQ Qap QeG QaH FrameIterationWork QJ Qab.
Open Scope N_scope.
Import Parameters.
Import QnO Qby Qag ProtectedGlobal.
Definition Ynv:=List.map strlit["heap_ptr";"bs";"ts"].
Example table_helper_keys:forallb(fun k=>forallb(entry_ok k(Ydz Yd3m))(functions guestAst))Ynv=true.
Proof. vm_compute;reflexivity. Qed.
Local Opaque dispatcher evaluate Yi.
End Qdu.
Module QNt.
Import Qas.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ QaM Qdc QU ProtectedGlobal.
Open Scope N_scope.
Import Parameters.
Import QQ QaX.
Import SourceSemantics.
Import QaT.
Local Opaque guestAst Yi.
Import lemmas.
Import QZ QU QhI QbY Qab Qat QfS Qa0 Qa9 Qau.
Import alignment.
Import Qc2 QbO QeO QbE Qcx QkW.
Lemma Yd6J {F}(s t:state 64 F)bs pl rows n bo arr tx log builder addr:mapped s ->Ya6 s bs pl rows n bo arr tx log builder ->96<=w2n addr ->w2n addr+20<=w2n bs ->Ya s(strlit "addr")addr ->evaluate(Yep 8 "addr",s)=(None,t) ->Ya6 t bs pl rows n bo arr tx log builder/\ forall b len a,YdP(YbE bs pl rows n log bo arr builder tx)tx b len ->YD b len a ->memory t a=memory s a.
Proof.
intros M G Low High Addr Run;pose proof G as(hp&old&fresh&H&Al&End&BsFit&TxFit&Bs&Ts&Block&Tx&Unique&Gr&Bounds).
set(row:=Build_record_table 8 20 24 32).
assert(Member:List.In row tx_rows)by(left;reflexivity).
destruct(Ybv s tx tx_rows fresh row Tx Member)as(pre&item&post&_& (Slot&_)).
destruct(Ymj s t 8 "addr" tx(Yo item)addr(proj1 M)Ts Slot Addr Run)as(en&fin&rv&T&K&V&Entry&Body&Exit).
assert(Ge:Ya6 en bs pl rows n bo arr tx log builder)by(change(Ya6(Yj en)bs pl rows n bo arr tx log builder);rewrite Entry;exact G).
assert(Se:Yl en tx(record_offset row)=Word(Yo item))by(change(Yl(Yj en)tx(record_offset row)=Word(Yo item));rewrite Entry;exact(proj2 Slot)).
assert(Me:mapped en)by(change(mapped(Yj en));rewrite Entry;exact M).
assert(Fit:w2n bs+80<=dimword 64)by(pose proof(w2n_lt tx);lia).
destruct(Ycz9 en fin bs pl rows n bo arr tx log builder row(Yo item)addr(n2w 1)rv Ge Member Se Me T K V ltac:(change(w2n addr+20<=dimword 64);lia) (Yzg bs pl rows n log bo arr builder tx addr 20 Low High Fit)Body)as(Done&Words).
split;[change(Ya6(Yj t)bs pl rows n bo arr tx log builder);rewrite Exit;exact Done|].
intros b len a O C;change(memory(Yj t)a=memory(Yj s)a);rewrite Exit,<-Entry;exact(Words b len a O C).
Qed.
End QNt.
Module QAo.
Import Qas QjP Qc2 Qaz Qai.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ QaM Qdc QU ProtectedGlobal.
Open Scope N_scope.
Import Parameters.
Import QQ QgW Qhy QaX QG Qae Qad.
Import SourceSemantics.
Import Qac Qah QaT QG.
Local Opaque guestAst Yi.
Import lemmas.
Import Qaw QU Qax Qac QhI QaB QbY Qab Qaz Qat QfS Qa9 Qau.
Import alignment.
Import Qc2 QbO QeO Qcx Qic QbX QNt Qq9 QkI QtT QtV QJh Qbj.
Lemma returning_ext_target {F}(s t:state 64 F)ret:code s=Yi ->evaluate(Y80,s)=(Some(panSem.Return ret),t) ->exists target,Ya s(strlit "target")target.
Proof.
intros C Run;change(evaluate(DecCall(strlit "code")(Comb[One;One])(strlit "ext_code_of")[Var Local(strlit "target")](local_tail Y80),s)=(Some(panSem.Return ret),t))in Run.
destruct(Ybd _ _ _ _ _ _ _ _ Run)as(vs&pc&ls&rt&v&z&u&Args&Look&_).
cbn[extra.OPT_MMAP eval]in Args;destruct(FLOOKUP(locals s)(strlit "target"))as[arg|]eqn:Arg;[injection Args as<-|discriminate Args].
assert(Fn:FLOOKUP Yi(strlit "ext_code_of")=Some([(strlit "addr",One)],(Yh guestFn_ext_code_of,Comb[One;One])))by(vm_compute;reflexivity).
unfold lookup_code in Look;rewrite C,Fn in Look;destruct(_&&_)%bool eqn:Check;[|discriminate Look].
apply andb_true_iff in Check as(_&Sh);apply bool_decide_spec in Sh;inversion Sh as[|a a' l l' Shape Nil];subst.
destruct(YfI arg(eq_sym Shape))as[target ->];exists target;exact Arg.
Qed.
Import QFe.
Definition Yd6K {F}(sys codefin fin:state 64 F)(ret:v 64):Prop:=exists ready last,reached(Yh guestFn_process_unchecked_system_transaction)sys Yml ready/\Yj ready=Yj codefin/\evaluate(Yml,ready)=(Some(panSem.Return ret),last) /\Yj fin=Yj last/\clock fin=clock last.
Definition Yd6L {F}(sys result fin:state 64 F)(target:word 64)(ret:v 64):Prop:=exists lookup codefin cv,reached(Yh guestFn_process_unchecked_system_transaction)sys(Yh guestFn_get_code)lookup/\ evaluate(Yh guestFn_get_code,lookup)=(Some(panSem.Return cv),codefin) /\Ya lookup(strlit "addr")target/\Yd6K sys codefin fin ret/\ forall hp,Yn result hp ->w2n hp<=w2n Yy ->exists next,Yn lookup next/\w2n hp<=w2n next<=w2n Yy/\FLOOKUP(globals lookup)(strlit "ts")=FLOOKUP(globals result)(strlit "ts") /\memaddrs lookup=memaddrs result/\be lookup=be result/\(forall a,w2n a+8<=w2n hp ->memory lookup a=memory result a).
Theorem Yd6M input ctxt s0 k sys fin lower bs pl rows n bo arr ret:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in reached QG.entry_call start(Yh guestFn_process_unchecked_system_transaction)sys ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->lower<=clock sys ->evaluate(Yh guestFn_process_unchecked_system_transaction,sys)=(Some(panSem.Return ret),fin) ->sourceBase<=w2n bs ->FLOOKUP(globals sys)(strlit "bs")=Some(ValWord bs) ->YHZ sys bs pl rows n bo arr ->exists mid mark after target tx log builder,evaluate(Qc4.fresh_tx_call,sys)=(None,mid) /\ Ya sys(strlit "target")target/\Yj mark=Yj mid/\Ya mark(strlit "addr")target/\ evaluate(Yep 8 "addr",mark)=(None,after) /\Ya6 after bs pl rows n bo arr tx log builder/\ (forall b len a,YdP(YbE bs pl rows n log bo arr builder tx)tx b len ->YD b len a ->memory after a=memory mid a) /\ w2n(YE bs)+64<=w2n tx/\96<=w2n target/\w2n target+24<=w2n bs/\reached(Yh guestFn_process_unchecked_system_transaction)sys(Yoe(Yh guestFn_get_account_optional))after/\exists result value,evaluate(Yoe(Yh guestFn_get_account_optional),after)=(Some(panSem.Return value),result) /\Yd6L sys result fin target ret.
Proof.
intros D start At U P Cut Run Base Bs Init;assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YQ guestAst _ s0 D)]).
pose proof(path_mapped _ _ _ _ M At)as Ms;pose proof(Yaa _ _ _ D)as Bs0.
change(evaluate(Seq Qc4.fresh_tx_call Y80,sys)=(Some(panSem.Return ret),fin))in Run.
destruct(YaG Qc4.fresh_tx_call _ _ _ _ eq_refl Run)as(mid&Fresh&Tail).
assert(R:reached QG.entry_call start Qc4.fresh_tx_call sys)by(eapply reached_child;[exact At|apply seq_left_run]).
destruct(YcyE start sys mid lower bs pl rows n bo arr M Bs0 R U P Cut Fresh Base Bs Init)as(tx&log&builder&Ready).
assert(EndKey:w2n(YE bs)+64<=w2n tx).
{ pose proof Init as(h&lo&b&buf&olds&Ptr&_&_&_&_&_&_&_&_&Bounds).
pose proof Ready as(stop&old&new&_&_&_&_&_&_&Ts&_).
destruct(Ys3 start sys mid lower M Bs0 R U P Cut Fresh)as(v&H&T&_).
unfold Yn in H;rewrite Ptr in H;injection H as<-;rewrite Ts in T;injection T as<-.
apply(proj2(proj2(Bounds(YE bs)64 ltac:(right;right;right;left;left;left;split;reflexivity)))).
}
pose proof(YI _ _ _ _ Fresh Ms)as Mm.
destruct(returning_ext_target mid fin ret(proj1 Mm)Tail)as(target&Key).
assert(KeyS:Ya sys(strlit "target")target).
{ destruct(Ydh sys mid None _ _ Fresh)as(sub&lk&rk&vk&fk&En&Body&Fr&Names).
unfold Ya in Key|-*;rewrite Names in Key;exact Key. }
destruct(YcSL start sys target(proj1 M)At KeyS)as(g&Member&Actual).
destruct(YcSO start sys g M Bs0 At Member)as(ptr&G&Lo&_);rewrite Actual in G;injection G as<-.
destruct(Ycv4 input ctxt s0 k sys target D At KeyS)as(owner&B&Hi);rewrite Bs in B;injection B as<-.
assert(Fn:FLOOKUP(code mid)(strlit "ext_code_of")=Some([(strlit "addr",One)],(Yh guestFn_ext_code_of,Comb[One;One])))by(rewrite(proj1 Mm);vm_compute;reflexivity).
change(evaluate(DecCall(strlit "code")(Comb[One;One])(strlit "ext_code_of")[Var Local(strlit "target")](local_tail Y80),mid)=(Some(panSem.Return ret),fin))in Tail.
assert(Mid:reached(Yh guestFn_process_unchecked_system_transaction)sys Y80 mid)by(eapply reached_child;[apply reached_root|exact(seq_right_run _ _ _ _ Fresh)]).
destruct(YMU _ _ _ _ _ _ _ _ _ _ Mid Tail)as(vs&pc&ls&rt&ev&ef&last&Args&Look&SiteEx&Call&Post&Running&Exit).
cbn[extra.OPT_MMAP eval]in Args;rewrite Key in Args;injection Args as<-.
unfold lookup_code in Look;rewrite Fn in Look;destruct(_&&_)%bool in Look;[injection Look as<- <- <-|discriminate Look].
destruct(Ycu2 _ _ _ _ target ev SiteEx(proj1 Mm)eq_refl Call)as(mark&after&result&value&lookup&codefin&cv&Addr&Frame&Mark&AfterAt&After&Site&Code&CodeKey&Ef&Credit&Slice&Memory&Carry).
assert(Done:Yd6K sys codefin fin ret).
{ lazymatch type of Running with evaluate(_,?ready)=_=>exists ready,last end;split;[exact Post|split;[exact Ef|split;[exact Running|split;[exact Exit|]]]].
destruct(Ybd _ _ _ _ _ _ _ _ Tail)as(vs1&b1&ls1&rt1&val1&end1&last1&A1&L1&E1&T1&Close).
cbn[extra.OPT_MMAP eval]in A1;rewrite Key in A1;injection A1 as<-.
unfold lookup_code in L1;rewrite Fn in L1;destruct(_&&_)%bool in L1;[injection L1 as<- <- <-|discriminate L1].
rewrite Call in E1;injection E1 as<- <-;change(evaluate(Yml,set_var(strlit "code")ev(set_locals(locals mid)ef))=(Some(panSem.Return ret),last1))in T1;change(evaluate(Yml,set_var(strlit "code")ev(set_locals(locals mid)ef))=(Some(panSem.Return ret),last))in Running;rewrite Running in T1;injection T1 as<-;now rewrite Close.
}
assert(Cont:Yd6L sys result fin target ret)by(exists lookup,codefin,cv;split;[exact Site|split;[exact Code|split;[exact CodeKey|split;[exact Done|intros hp;exact(Memory hp Mm)]]]]).
assert(Gm:Ya6 mark bs pl rows n bo arr tx log builder)by(change(Ya6(Yj mark)bs pl rows n bo arr tx log builder);rewrite Frame;exact Ready).
assert(Map:mapped mark)by(change(mapped(Yj mark));rewrite Frame;exact Mm).
destruct(Yd6J mark after bs pl rows n bo arr tx log builder target Map Gm ltac:(unfold sourceBase in Lo;lia)ltac:(lia)Addr Mark)as(Result&Kept).
exists mid,mark,after,target,tx,log,builder;split;[exact Fresh|split;[exact KeyS|split;[exact Frame|split;[exact Addr|split;[exact Mark|split;[exact Result|]]]]]].
split;[|split;[exact EndKey|split;[unfold sourceBase in Lo;lia|split;[exact Hi|split;[exact AfterAt|exists result,value;auto]]]]].
intros b len a O Cell;rewrite(Kept b len a O Cell);change(memory(Yj mark)a=memory mid a);rewrite Frame;reflexivity.
Qed.
End QAo.
Module Q7d.
Import Qaz QaU Qai.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ QaM Qdc QU ProtectedGlobal.
Open Scope N_scope.
Import Parameters.
Import QQ QgW Qhy QaX QG Qae.
Import SourceSemantics.
Import Qah QaT QG.
Local Opaque guestAst.
Local Transparent Yi.
Import lemmas.
Import Qaw QU QhI QbY Qab Qaz Qat QfS Qa0 Qa9.
Import alignment.
Import QbO Qcx QbX QNt QtT QtV Qbj QAo QyI QBM Qc7 Q6s QjP.
Theorem Yd6N input ctxt s0 k sys fin lower bs pl rows n bo arr ret:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in reached QG.entry_call start(Yh guestFn_process_unchecked_system_transaction)sys ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->lower<=clock fin ->evaluate(Yh guestFn_process_unchecked_system_transaction,sys)=(Some(panSem.Return ret),fin) ->sourceBase<=w2n bs ->FLOOKUP(globals sys)(strlit "bs")=Some(ValWord bs) ->YHZ sys bs pl rows n bo arr ->exists st last rv target tx log builder,reached(Yh guestFn_process_unchecked_system_transaction)sys block_lookup_tail st/\ evaluate(block_lookup_tail,st)=(Some(panSem.Return rv),last) /\lower<=clock last/\ Ya st(strlit "addr")target/\w2n(YE bs)+64<=w2n tx/\96<=w2n target/\w2n target+24<=w2n bs/\Ya6 st bs pl rows n bo arr tx log builder/\ (exists owner,Yn sys owner/\ (112<=w2n owner ->block_prefix_frame sys st owner)) /\ exists result,Yj result=Yj last/\Yd6L sys result fin target ret.
Proof.
intros D start At U P Cut Run Base Bs Init;assert(M:mapped start).
{ split;[change(code s0=Yi);unfold Yi;exact(evaluate_decls_functions _ guestAst s0 D)|exact(YQ guestAst _ s0 D)]. }
destruct(Yd6M input ctxt s0 k sys fin lower bs pl rows n bo arr ret D At U P ltac:(pose proof(evaluate_clock _ _ _ _ Run);lia)Run Base Bs Init)as(mid&mark&after&target&tx&log&builder&Fresh&Target&Frame&Addr&Mark&Group&_&KeyEnd&Low&High&AfterAt&result&value&Tail&Cont).
destruct(ProofBatch0049.QyI.YcbH start sys mid mark after target M(Yaa _ _ _ D)At Fresh Frame Addr Mark)as(owner&hp&src&frontier&Ma&OwnerLo&Span&Span' &Hi&Ts&H&Src&Live&Later).
set(wr:=Build_record_table 16 20 24 32).
destruct(Later wr ltac:(unfold wr;cbn[tx_rows List.tl List.In];tauto)ltac:(reflexivity|| (vm_compute;discriminate)))as(tab&stop& (Field&Fit&ks&ns&ord&half&Lay&Head&Empty&_) &_).
assert(AddrA:Ya after(strlit "addr")target).
{ destruct(Ydh mark after None _ _ Mark)as(pc&l&sh&v&m&Ent&Ev&Eq&Names);unfold Ya;rewrite Names;exact Addr. }
destruct(Ycuf _ _ after result owner tab target value AfterAt(proj1 Ma)Ts Field Empty AddrA Tail)as(second&st&last&rv&SecondAddr&Entry&Second&St&Read&Final).
assert(Ms:mapped second)by(change(mapped(Yj second));rewrite Entry;exact Ma).
assert(Gs:Ya6 second bs pl rows n bo arr tx log builder)by(change(Ya6(Yj second)bs pl rows n bo arr tx log builder);rewrite Entry;exact Group).
destruct(Yd6J second st bs pl rows n bo arr tx log builder target Ms Gs Low ltac:(lia)SecondAddr Second)as(Post&Keep).
assert(AddrS:Ya st(strlit "addr")target).
{ destruct(Ydh second st None _ _ Second)as(pc&l&sh&v&m&Ent&Ev&Eq&Names);unfold Ya;rewrite Names;exact SecondAddr. }
pose proof(YaP _ _ _ _ St)as End;rewrite Run,Read in End;cbn[snd]in End.
assert(Enough:lower<=clock last)by lia.
assert(SecondOwner:FLOOKUP(globals second)(strlit "ts")=Some(ValWord owner)).
{ change(FLOOKUP(globals(Yj second))(strlit "ts")=Some(ValWord owner));now rewrite Entry. }
assert(SecondHeap:Yn second hp).
{ change(Yn(Yj second)hp);now rewrite Entry. }
pose proof(Ycuq start sys mid mark after second st target lower owner hp M(Yaa _ _ _ D)At Fresh Frame Addr Mark Entry SecondAddr Second SecondOwner SecondHeap U P ltac:(pose proof(evaluate_clock _ _ _ _ Run);lia))as Old.
exists st,last,rv,target,tx,log,builder;split;[exact St|split;[exact Read|split;[exact Enough|]]].
split;[exact AddrS|split;[exact KeyEnd|split;[exact Low|split;[exact High|split;[exact Post|]]]]].
split;[exists owner;exact Old|exists result;exact(conj Final Cont)].
Qed.
Theorem Yd6O input ctxt s0 k sys fin lower bs pl rows n bo arr ret:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in reached QG.entry_call start(Yh guestFn_process_unchecked_system_transaction)sys ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->lower<=clock fin ->evaluate(Yh guestFn_process_unchecked_system_transaction,sys)=(Some(panSem.Return ret),fin) ->sourceBase<=w2n bs ->FLOOKUP(globals sys)(strlit "bs")=Some(ValWord bs) ->YHZ sys bs pl rows n bo arr ->exists st last rv target tx log builder,reached(Yh guestFn_process_unchecked_system_transaction)sys block_lookup_tail st/\ evaluate(block_lookup_tail,st)=(Some(panSem.Return rv),last) /\lower<=clock last/\ Ya st(strlit "addr")target/\w2n(YE bs)+64<=w2n tx/\96<=w2n target/\w2n target+24<=w2n bs/\Ya6 st bs pl rows n bo arr tx log builder/\exists result,Yj result=Yj last/\Yd6L sys result fin target ret.
Proof.
intros D start At U P Cut Run Base Bs Init.
destruct(Yd6N input ctxt s0 k sys fin lower bs pl rows n bo arr ret D At U P Cut Run Base Bs Init)as(st&last&rv&target&tx&log&builder&Site&Read&Enough&Addr&Order&Lo&Hi&Post&_&Continuation).
exists st,last,rv,target,tx,log,builder;exact(conj Site(conj Read(conj Enough(conj Addr(conj Order(conj Lo(conj Hi(conj Post Continuation)))))))).
Qed.
End Q7d.
Module Qrq.
Import Qai.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ Qaf QaM Qag Qdc ProtectedGlobal.
Open Scope N_scope.
Import Parameters.
Import QQ QaX QG Qae Qaq.
Import SourceSemantics.
Import Qah QaT QG.
Local Opaque guestAst Yi.
Import lemmas.
Import Qaw QhI Qan Qcw Qag QbY Qab Qat QfS Qa9.
Import alignment.
Import Qcx QhX QmK QhB Qaq Qci Qex Qcw QhW Qh9 Qc1 Qc7.
Import alignment.
Import QiI.
Theorem Yd6P input ctxt s0 k en last lower bs pl rows n bo arr tx log builder nib rv:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in reached QG.entry_call start after_block_read en ->FLOOKUP(globals en)YaF=Some(ValWord nib) ->w2n nib+64<=w2n bs ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->Ya6 en bs pl rows n bo arr tx log builder ->w2n YG<=w2n bs ->evaluate(after_block_read,en)=(Some(panSem.Return rv),last) ->lower<=clock last ->Ya6 last bs pl rows n bo arr tx log builder.
Proof.
intros D start At Nib Nlo U P G Floor Run Time.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YQ guestAst _ s0 D)]).
pose proof(Yaa _ _ _ D)as Base;pose proof(YN _ _(proj1 M)_ _ At)as C.
pose proof G as(hp&old&fresh&Hp&Al&Hi&BsFit&TxFit&Bs&Ts&Block&Tx&Unique&Gr&Bounds).
assert(Old:forall x,w2n bs<=w2n x ->w2n x+8<=w2n hp ->memory last x=memory en x).
{ intros x L H;apply(YkW en last x rv C);[|exact Run].
apply(initialized_witness_word input ctxt s0 k en last hp nib x lower rv D At Hp Hi H Nib);try assumption;lia. }
destruct(Yie after_block_read en last(w2n hp)rv C eq_refl eq_refl eq_refl(ex_intro _ hp(conj Hp(conj(N.le_refl _)Hi)))Run)as(next&H&Span).
assert(Range:YgZ en).
{ exists hp;split;[exact Hp|unfold Yt2;change(w2n hp<=scratchStart)in Hi;assert(sourceBase<=w2n YG)by(vm_compute;discriminate);split;[lia|exact(conj Hi Al)]]. }
destruct(YxZ QG.entry_call start 0(proj1 M)Base(Yxd start M Base)(after_block_read,en)At eq_refl _ _ Run Logic.I(N.le_0_l _)Range)as(other&Ptr&_&_&Align).
unfold Yn in H;rewrite H in Ptr;injection Ptr as<-.
destruct(evaluate_invariants _ _ _ _ Run)as(Dom&_&Byte&_).
assert(Gl:Y6N en last).
{ intros g In;pose proof witness_withdrawal_globals as All;rewrite forallb_forall in All;specialize(All g In);apply andb_true_iff in All as(OK&Check);exact(Yao _ _ OK(_,en)C Check _ _ Run). }
apply(Yd3c en last bs pl rows n bo arr tx log builder hp next G Hp H Align Span);try assumption;apply Gl;unfold Yys;cbn[List.map List.In];tauto.
Qed.
End Qrq.
Module QLb.
Import Qai.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ QaM Qdc ProtectedGlobal.
Open Scope N_scope.
Import Parameters.
Import QY QgW QaX QG.
Import SourceSemantics.
Import QaT QG.
Local Opaque guestAst Yi.
Import lemmas.
Import QhI Qan QbY Qab Qat QfS Qa9.
Import alignment.
Import Qcx Qc7 QmA.
Import alignment.
Import Qrq.
Theorem Yd6Q input ctxt s0 k sys en last lower bs pl rows n bo arr tx log builder rv:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in reached QG.entry_call start(Yh guestFn_process_unchecked_system_transaction)sys ->reached(Yh guestFn_process_unchecked_system_transaction)sys after_block_read en ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->Ya6 en bs pl rows n bo arr tx log builder ->w2n YG<=w2n bs ->evaluate(after_block_read,en)=(Some(panSem.Return rv),last) ->lower<=clock last ->Ya6 last bs pl rows n bo arr tx log builder.
Proof.
intros D start Sys Site U P G Floor Run Time.
pose proof G as(hp&old&fresh&_&_&_&_&_&Bs&_).
destruct(Ycvk input ctxt s0 k sys after_block_read en D Sys Site)as(owner&nib&B&Nib&Nlo).
rewrite Bs in B;injection B as<-.
exact(Yd6P input ctxt s0 k en last lower bs pl rows n bo arr tx log builder nib rv D(reached_trans _ _ _ _ _ _ Sys Site)Nib Nlo U P G Floor Run Time).
Qed.
End QLb.
Module Q62.
Import QaU Qai.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ QaM Qdc QU ProtectedGlobal.
Open Scope N_scope.
Import Parameters.
Import QQ QY QgW Qhy QaX QG.
Import SourceSemantics.
Import Qac Qah QaT QG.
Local Opaque guestAst Yi.
Import lemmas.
Import QU Qac QhI Qan QbY Qab Qat QfS Qa9.
Import alignment.
Import Qcx Qc7.
Import alignment.
Import QLb Qwo Qkt.
Theorem Yd6R input ctxt s0 k sys st last lower bs pl rows n bo arr tx log builder target rv:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in reached QG.entry_call start(Yh guestFn_process_unchecked_system_transaction)sys ->reached(Yh guestFn_process_unchecked_system_transaction)sys block_lookup_tail st ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->Ya6 st bs pl rows n bo arr tx log builder ->w2n YG<=w2n bs ->Ya st(strlit "addr")target ->96<=w2n target ->w2n target+20<=w2n bs ->evaluate(block_lookup_tail,st)=(Some(panSem.Return rv),last) ->lower<=clock(snd(evaluate(Yh guestFn_process_unchecked_system_transaction,sys))) ->Ya6 last bs pl rows n bo arr tx log builder.
Proof.
intros D start Sys Site U P G Floor Addr Low High Run Time.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YQ guestAst _ s0 D)]).
pose proof(path_mapped _ _ _ _ M(reached_trans _ _ _ _ _ _ Sys Site))as Ms.
destruct(YqK _ _ st last target rv Site(proj1 Ms)Addr Run)as[Eq|(en&fin&before&done_&v&AtMark&Entry&Key&Mark&Next&_&AtW&Read&Exit)].
- change(Ya6(Yj last)bs pl rows n bo arr tx log builder);rewrite Eq;exact G.
- assert(MarkG:Ya6 en bs pl rows n bo arr tx log builder)by(change(Ya6(Yj en)bs pl rows n bo arr tx log builder);rewrite Entry;exact G).
assert(Me:mapped en)by(change(mapped(Yj en));rewrite Entry;exact Ms).
destruct(Yd40 en fin bs pl rows n bo arr tx log builder target v Me MarkG Low High Key Mark)as(Fin&Kept).
assert(Gw:Ya6 before bs pl rows n bo arr tx log builder)by(change(Ya6(Yj before)bs pl rows n bo arr tx log builder);rewrite Next;exact Fin).
pose proof(YaP _ _ _ _ AtW)as End;rewrite Read in End;cbn[snd]in End.
pose proof(Yd6Q input ctxt s0 k sys before done_ lower bs pl rows n bo arr tx log builder rv D Sys AtW U P Gw Floor Read ltac:(lia))as Gt.
change(Ya6(Yj last)bs pl rows n bo arr tx log builder);rewrite Exit;exact Gt.
Qed.
End Q62.
Module QCh.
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
Import QaM Qwt Qav QG Qlc Qf7.
Import QN QJ ProtectedGlobal.
Import string.
Open Scope N_scope.
Import Parameters.
Import Qav Qae.
Import alignment.
Import QxW.
Import panLang.
Definition Yd6S(p:prog 64):=match p with DecCall _ _ f[Var Local h;Var Global g;_]_=>bool_decide(f=strlit "memeq")&&bool_decide(h=strlit "code_hash")&&bool_decide(g=strlit "empty_code_hash")|_=>false end.
Example code_lookup_observer:forallb(YaD Yd6S writer_family)(functions guestAst)=true/\ forallb(YaD Yd6S Ykd)(functions guestAst)=true.
Proof. vm_compute;split;reflexivity. Qed.
Theorem Y1Z {F}(start s:state 64 F)hp:mapped start ->base_addr start=n2w sourceBase ->reached QG.entry_call start(Yh guestFn_get_code)s ->Yn s hp ->aligned 3 hp.
Proof.
intros M Base At H;destruct(YCP Yd6S(proj1 code_lookup_observer)(proj2 code_lookup_observer)eq_refl eq_refl eq_refl start s(Yh guestFn_get_code)M Base eq_refl At)as(p&Ptr&_&_&Al).
unfold Yn in H;rewrite H in Ptr;injection Ptr as<-;exact Al.
Qed.
End QCh.
Module Q7w.
Import Qaz Qai.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ QaM Qag Qdc QU ProtectedGlobal.
Open Scope N_scope.
Import Parameters.
Import QQ QY QgW Qhy QaX QG.
Import SourceSemantics.
Import Qac Qah QaT QG.
Local Opaque guestAst Yi.
Import lemmas.
Import Qaw QU Qdf Qac QhI Qan QgP Qag QbY Qab Qaz Qat QfS Qa9.
Import alignment.
Import QbO Qcx QbX QtT QtV QAo Q7d Q62 QiI QCh.
Theorem Yd6T input ctxt s0 k sys fin lower bs pl rows n bo arr ret:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in reached QG.entry_call start(Yh guestFn_process_unchecked_system_transaction)sys ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->lower<=clock fin ->evaluate(Yh guestFn_process_unchecked_system_transaction,sys)=(Some(panSem.Return ret),fin) ->sourceBase<=w2n bs ->FLOOKUP(globals sys)(strlit "bs")=Some(ValWord bs) ->YHZ sys bs pl rows n bo arr ->w2n YG<=w2n bs ->exists lookup codefin cv target tx log builder,reached(Yh guestFn_process_unchecked_system_transaction)sys(Yh guestFn_get_code)lookup/\ evaluate(Yh guestFn_get_code,lookup)=(Some(panSem.Return cv),codefin) /\Ya lookup(strlit "addr")target/\ w2n(YE bs)+64<=w2n tx/\96<=w2n target/\w2n target+24<=w2n bs/\Ya6 lookup bs pl rows n bo arr tx log builder/\Yd6K sys codefin fin ret.
Proof.
intros D start At U P Cut Run Base Bs Init Floor.
destruct(Yd6O input ctxt s0 k sys fin lower bs pl rows n bo arr ret D At U P Cut Run Base Bs Init)as(st&last&rv&target&tx&log&builder&Site&Read&Enough&Addr&KeyEnd&Low&High&G&result&Final&lookup&codefin&cv&CodeAt&Code&Key&Done&Memory).
assert(End:lower<=clock(snd(evaluate(Yh guestFn_process_unchecked_system_transaction,sys))))by(rewrite Run;exact Cut).
pose proof(Yd6R input ctxt s0 k sys st last lower bs pl rows n bo arr tx log builder target rv D At Site U P G Floor Addr Low ltac:(lia)Read End)as After.
assert(Gr:Ya6 result bs pl rows n bo arr tx log builder)by(change(Ya6(Yj result)bs pl rows n bo arr tx log builder);rewrite Final;exact After).
pose proof Gr as(hp&old&fresh&Ptr&Al&Hi&Fit&TFit&B&_).
destruct(Memory hp Ptr Hi)as(next&Hn&Span&Ts&Dom&Byte&Keep).
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YQ guestAst _ s0 D)]).
assert(Aln:aligned 3 next)by(exact(Y1Z start lookup next M(Yaa _ _ _ D) (reached_trans _ _ _ _ _ _ At CodeAt)Hn)).
assert(Bn:FLOOKUP(globals lookup)(strlit "bs")=FLOOKUP(globals result)(strlit "bs")).
{ rewrite B,<-Bs;exact(proj2(Yaf _ _(proj1 Qdf.block_pointer_after_init) (Yh guestFn_process_unchecked_system_transaction)sys _ lookup(proj1(path_mapped _ _ _ _ M At))eq_refl CodeAt)). }
exists lookup,codefin,cv,target,tx,log,builder;split;[exact CodeAt|split;[exact Code|split;[exact Key|split;[exact KeyEnd|split;[exact Low|split;[exact High|]]]]]].
split;[|exact Done].
apply(Yd3c result lookup bs pl rows n bo arr tx log builder hp next);try assumption.
intros a _ Bound;exact(Keep a Bound).
Qed.
End Q7w.
Module QSn.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ QaM Qdc ProtectedGlobal.
Open Scope N_scope.
Import Parameters.
Import QaX.
Import SourceSemantics.
Import QaT.
Local Opaque guestAst Yi.
Import lemmas.
Import QhI QaB QbY Qab Qat QfS Qa9.
Import alignment.
Import QbX QcL QZr QaB QkI Qd7.
Fixpoint returning_tail_at(ds:list lexical_edge)(p:prog 64):option(prog 64):=match ds with|[]=>Some p|d::more=>match d,p with|seq_second,Seq a q=>if falls_through a then returning_tail_at more q else None|binding_tail,DecCall _ _ _ _ q=>returning_tail_at more q|_,_=>None end end.
Lemma Yd6U {F} ds p goal(s t:state 64 F)ret:returning_tail_at ds p=Some goal ->evaluate(p,s)=(Some(panSem.Return ret),t) ->exists en last,follows_route ds p s goal en/\evaluate(goal,en)=(Some(panSem.Return ret),last) /\Yj t=Yj last/\clock t=clock last.
Proof.
revert p s t;induction ds as[|d ds IH];intros p s t Path Run.
- injection Path as<-;exists s,t;repeat split;auto.
- destruct d,p;cbn[returning_tail_at]in Path;try discriminate Path.
+lazymatch type of Path with context[falls_through ?q]=>destruct(falls_through q)eqn:Fall;[|discriminate Path]end.
destruct(YaG _ _ _ _ _ Fall Run)as(mid&Pre&Tail).
destruct(IH _ _ _ Path Tail)as(en&last&Route&E&Frame&Time).
exists en,last;split;[do 2 eexists;split;[reflexivity|split;[apply seq_right_run;exact Pre|exact Route]]|auto].
+destruct(YcIr _ _ _ _ _ _ _ _ Run)as(mid&done_&Edge&Tail& ->).
destruct(IH _ _ _ Path Tail)as(en&last&Route&E&Frame&Time).
exists en,last;split;[do 2 eexists;split;[reflexivity|exact(conj Edge Route)]|exact(conj E(conj Frame Time))].
Qed.
Example returning_system_constructor_path:returning_tail_at YIB Yml=Some Yh5.
Proof. reflexivity. Qed.
End QSn.
Module QMq.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ QaM Qdc ProtectedGlobal.
Open Scope N_scope.
Import Parameters.
Import QbN QaX QG.
Import SourceSemantics.
Import QaT QG.
Local Opaque guestAst Yi.
Import lemmas.
Import QhI QbY Qab Qat QfS Qa9.
Import alignment.
Import QbX QkI Qa4.
Fixpoint tail_key_check key depth(ds:list lexical_edge)(p:prog 64):bool:=match ds with|[]=>true|d::rest=>match d,p with|seq_second,Seq a q=>call_global_check key(preserves_key key depth)a&&tail_key_check key depth rest q|declaration_tail,Dec _ _ _ q=>true&&tail_key_check key depth rest q|binding_tail,DecCall _ _ f _ q=>preserves_key key depth f&&tail_key_check key depth rest q|_,_=>false end end.
Lemma YKc {F} key depth ds p(s:state 64 F)goal t:code s=Yi ->tail_key_check key depth ds p=true ->follows_route ds p s goal t ->FLOOKUP(globals t)key=FLOOKUP(globals s)key.
Proof.
revert p s;induction ds as[|d ds IH];intros p s C Check Route;[destruct Route as[_<-];reflexivity|].
destruct Route as(b&u&Below&Edge&Tail).
destruct d,p;cbn[tail_key_check]in Check;try discriminate Check;injection Below as<-;apply Bool.andb_true_iff in Check as[First More];rewrite(IH _ u(YfE _ _ _ _ C Edge)More Tail).
- inversion Edge;subst;try reflexivity.
eapply(YbU key _(YbM key depth));eassumption.
- inversion Edge;reflexivity.
- inversion Edge;subst;try reflexivity.
lazymatch goal with En:QJ.entry_call s ?f _ ?body ?ls ?rt,R:evaluate(?body,_)=(Some(panSem.Return _),?z) |- _=>destruct En as(vs&_&Look&_);rewrite C in Look;exact(YbM key depth f First vs body ls rt Look(set_locals ls(dec_clock s))z _ C R)end.
Qed.
Example system_constructor_keys:tail_key_check(strlit "bs")6 YIB Yml=true/\ tail_key_check(strlit "ts")6 YIB Yml=true.
Proof. vm_compute;split;reflexivity. Qed.
End QMq.
Module Qac5.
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
Import QY QkI Qd7 QaX.
Import QaNg QbN Qdy Qak.
Import QaRn QXy QaRo QP1 QaS QaRs QaRt QaRX QAU.
Local Abbreviation sysbody:=(Yh guestFn_process_unchecked_system_transaction).
Local Definition ctor(env:bool):=if env then Yh guestFn_te_new else Yh guestFn_msg_new.
Lemma Yd6V {F} env(s t:state 64 F)hp ret:code s=Yi ->Yn s hp ->w2n hp<=w2n Yy ->evaluate(ctor env,s)=(Some(panSem.Return ret),t) ->forall a,w2n a+8<=w2n hp ->memory t a=memory s a.
Proof.
intros C Hp Hi Run.
destruct env.
- destruct(new_environment_heap_prefix s t ret C Run)as(base&Hb&_&Keep).
unfold Yn in Hb,Hp;rewrite Hp in Hb;injection Hb as<-;apply Keep;change(w2n hp+200<=18446744073709551616);change(w2n hp<=2952790016)in Hi;lia.
- destruct(Ybwl s t ret C Run)as(base&Hb&_&Keep).
unfold Yn in Hb,Hp;rewrite Hp in Hb;injection Hb as<-;apply Keep;change(w2n hp+176<=18446744073709551616);change(w2n hp<=2952790016)in Hi;lia.
Qed.
Lemma Yd6W {F}(sys ready wrapper:state 64 F)hp:mapped ready ->Yn ready hp ->w2n hp<=w2n Yy ->reached sysbody sys YbSx ready ->follows_route YbSy YbSx ready Yh5 wrapper ->exists warm,reached sysbody sys YccI warm/\ follows_route Ycch YccI warm Yh5 wrapper/\ (exists msg,Ya warm(strlit "m")msg/\w2n hp<=w2n msg/\w2n msg<=w2n Yy/\YaJ(w2n msg)(globals warm)) /\ forall a,w2n a+8<=w2n hp ->memory warm a=memory ready a.
Proof.
intros M Hp Hi At Path.
change(follows_route(binding_tail::QXy.system_field_steps)YbSx ready Yh5 wrapper)in Path.
destruct Path as(q&en& [= <-] &Edge&Rest);pose proof(reached_child _ _ _ _ _ _ At Edge)as Entry.
destruct(Ymq _ _ _ _ _ _ _ _ ready en system_constructor_route(proj1 M)Edge)as(pc&ls&rt&ret&z& (vs&Args&Look&_) &Run& ->).
assert(Fn:FLOOKUP Yi(strlit "msg_new")=Some([],(Yh guestFn_msg_new,One)))by(vm_compute;reflexivity).
pose proof(Yal _ _ _ _ _ _ _ _ _(proj1 M)Fn Look)as ->.
lazymatch type of Run with evaluate(_,?s)=_=>pose proof(Yccg s z hp ret(proj1 M)Hp Hi Run)as FitMsg;destruct(Ycce s z ret(proj1 M)Run)as(base&Old& -> &EndHp&_)end.
change(Yn ready base)in Old;unfold Yn in Old;rewrite Hp in Old;injection Old as<-.
lazymatch type of Rest with follows_route _ _ ?st _ _=>set(en:=st)in*end.
assert(K:Ya en(strlit "m")hp)by(unfold en,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity).
assert(Me:mapped en)by(exact(YI _ _ _ _ Run M)).
destruct(YccH _ _ _ _ _ system_message_store_check en wrapper hp Ycch Yh5 Me K ltac:(change(w2n hp+176<=18446744073709551616);change(w2n hp<=2952790016)in Hi;lia)Rest)as(warm&Site&Tail&Loc&Glob&_&Keep).
exists warm;split;[exact(reached_trans _ _ _ _ _ _ Entry Site)|split;[exact Tail|split]].
{ exists hp;split;[unfold Ya;rewrite Loc;exact K|split;[lia|split;[exact Hi|]]].
rewrite Glob;change(YaJ(w2n hp)(globals z)).
exists(Yac hp(n2w 176));split;[exact EndHp|change(w2n hp+176<=w2n(Yac hp(n2w 176))<=w2n Yy)in FitMsg;lia]. }
intros a Fit;rewrite Keep by lia;exact(Yd6V false(set_locals ls(dec_clock ready))z hp _(proj1 M)Hp Hi Run a Fit).
Qed.
Lemma Yd6X {F}(sys ready wrapper:state 64 F)hp:mapped ready ->Yn ready hp ->w2n hp<=w2n Yy ->reached sysbody sys Yml ready ->follows_route YIB Yml ready Yh5 wrapper ->exists warm,reached sysbody sys YccI warm/\ follows_route Ycch YccI warm Yh5 wrapper/\ (exists msg,Ya warm(strlit "m")msg/\w2n hp<=w2n msg/\w2n msg<=w2n Yy/\YaJ(w2n msg)(globals warm)) /\ forall a,w2n a+8<=w2n hp ->memory warm a=memory ready a.
Proof.
intros M Hp Hi At Path;change(follows_route(binding_tail::YccJ)YcSd ready Yh5 wrapper)in Path.
destruct Path as(q&env& [= <-] &Edge&Rest);pose proof(reached_child _ _ _ _ _ _ At Edge)as Entry.
destruct(Ymq _ _ _ _ _ _ _ _ ready env environment_route_to_output(proj1 M)Edge)as(pc&ls&rt&ret&z& (vs&Args&Look&_) &Run& ->).
assert(Fn:FLOOKUP Yi(strlit "te_new")=Some([],(Yh guestFn_te_new,One)))by(vm_compute;reflexivity).
pose proof(Yal _ _ _ _ _ _ _ _ _(proj1 M)Fn Look)as ->.
lazymatch type of Run with evaluate(_,?s)=_=>destruct(Yby8 s z ret(proj1 M)Run)as(base&Old& -> &Next&_);pose proof(YcSg s z hp _(proj1 M)Hp Hi Run)as Bounds end.
change(Yn ready base)in Old;unfold Yn in Old;rewrite Hp in Old;injection Old as<-.
lazymatch type of Rest with follows_route _ _ ?st _ _=>set(en:=st)in*end.
assert(K:Ya en(strlit "te")hp)by(unfold en,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity).
assert(Me:mapped en)by(exact(YI _ _ _ _ Run M)).
destruct(YccH _ _ _ _ _ system_environment_store_check en wrapper hp YbSy Yh5 Me K ltac:(change(w2n hp+200<=18446744073709551616);change(w2n hp<=2952790016)in Hi;lia)Rest)as(msg&Site&Tail&_&Globals&_&Keep).
assert(Heap:Yn msg(Yac hp(n2w 200)))by(unfold Yn;rewrite Globals;exact Next).
destruct(Yd6W sys msg wrapper _(path_mapped _ _ _ _ Me Site)Heap(proj2 Bounds) (reached_trans _ _ _ _ _ _ Entry Site)Tail)as(warm&WarmAt&Final& (m&Msg&Gap&HiMsg&Credit) &FinalKeep).
exists warm;split;[exact WarmAt|split;[exact Final|split]].
{ exists m;split;[exact Msg|split;[lia|auto]]. }
intros a Fit;rewrite FinalKeep by lia;rewrite Keep by lia;exact(Yd6V true(set_locals ls(dec_clock ready))z hp _(proj1 M)Hp Hi Run a Fit).
Qed.
End Qac5.
Module QQx.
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
Import QN QT QJ QQ Qac Qad Qae Qcq QaT Qab QU.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QkI Qd7 QaX.
Import QbN Qdy Qak.
Import QaRn.
Import Qha QaS QaHT Qs5 Qo8 QaRt QaO Qac5.
Section MemoryWarm.
Context {F:Type}(msg limit:word 64)(orig:state 64 F).
Hypothesis Fits:w2n msg+176<=dimword 64.
Hypothesis Cut:w2n limit<=w2n msg.
Definition warm_inputs(s:state 64 F):=mapped s/\Ya s(strlit "m")msg/\YaJ(w2n msg)(globals s) /\(forall a,w2n a+8<=w2n limit ->memory s a=memory orig a).
Definition warm_route_frame ds p:=forall(s last:state 64 F),warm_inputs s ->follows_route ds p s Yh5 last ->warm_inputs last.
Lemma warm_frame_store ds p addr e off:YAp(strlit "m")addr=Some off ->off<176 ->p<>Store addr e ->warm_route_frame ds p ->warm_route_frame(seq_second::ds)(Seq(Store addr e)p).
Proof.
intros A O Ne More s last(M&Msg&Hp&R)(q&u& [= <-] &Edge&Tail);inversion Edge;subst;[congruence|].
lazymatch goal with E:evaluate(Store _ _,s)=(None,u) |- _=>pose proof(Ybr _ _ _ _ E)as(L&G);destruct(evaluate_invariants _ _ _ _ E)as(D&_&Byte&_);apply(More u last);[|exact Tail];split;[exact(YI _ _ _ _ E M)|split;[unfold Ya;rewrite L;exact Msg|split;[rewrite G;exact Hp|]]];intros a Below;rewrite<-(R a Below);exact(proj1(record_store _ _ _ _ _ A O F s u None msg a M Msg Fits ltac:(lia)E))end.
Qed.
Lemma warm_frame_binding ds bind sh args tail:bind<>strlit "m" ->unique_route(binding_tail::ds)YPe(DecCall bind sh(strlit "htab_new")args tail)Yh5 ->warm_route_frame ds tail ->warm_route_frame(binding_tail::ds)(DecCall bind sh(strlit "htab_new")args tail).
Proof.
intros Ne Unique More s last(M&Msg&Hp&R)(q&u& [= <-] &Edge&Tail).
destruct(Ymq _ _ _ _ _ _ _ _ s u Unique(proj1 M)Edge)as(pc&ls&rt&ret&z& (vs&Args&Look&_) &Run& ->).
assert(Fn:FLOOKUP Yi(strlit "htab_new")=Some([(strlit "key_len",One);(strlit "cap",One)],(Yh guestFn_htab_new,One)))by(vm_compute;reflexivity).
pose proof(Yal _ _ _ _ _ _ _ _ _(proj1 M)Fn Look)as ->.
apply(More(set_var bind ret(set_locals(locals s)z))last);[|exact Tail];split;[exact(YI _ _ _ _ Run M)|split].
- unfold Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide _);[congruence|exact Msg].
- rewrite(proj1 M)in Look;split.
+eapply(Y4D(set_locals ls(dec_clock s))z(Yh guestFn_htab_new) (Some(panSem.Return ret))_ ltac:(vm_compute;reflexivity)M Hp Run);eauto.
+destruct Hp as(hp&P&Floor&Hi);destruct(evaluate_invariants _ _ _ _ Run)as(D&_&Byte&_).
intros a Below;rewrite<-(R a Below);exact(YbkA(set_locals ls(dec_clock s))z hp _ a M P Hi ltac:(lia)Run).
Qed.
Lemma warm_to_wrapper:warm_route_frame Ycch YccI.
Proof.
change(warm_route_frame[binding_tail;seq_second;binding_tail;seq_second;seq_second] (DecCall(strlit "aa")One(strlit "htab_new")(YI6 20 4) (Seq(Store(increment(strlit "m")(n2w 152))(Var Local(strlit "aa"))) (DecCall(strlit "ak")One(strlit "htab_new")(YI6 52 4) (Seq(Store(increment(strlit "m")(n2w 160))(Var Local(strlit "ak")))(Seq Skip Yh5)))))).
repeat first[apply warm_frame_binding;[discriminate|vm_compute;repeat split;reflexivity|]|eapply warm_frame_store;[reflexivity|vm_compute;reflexivity|discriminate|]].
intros s last Row(q&u& [= <-] &Edge&_& <-);inversion Edge;subst;try discriminate.
match goal with E:evaluate(Skip,_)=(None,_) |- _=>rewrite evaluate_eqn in E;injection E as<-;exact Row end.
Qed.
End MemoryWarm.
Theorem Y28 {F}(sys ready wrapper:state 64 F)hp:mapped sys ->mapped ready ->Yn ready hp ->w2n hp<=w2n Yy ->reached(Yh guestFn_process_unchecked_system_transaction)sys Yml ready ->follows_route YIB Yml ready Yh5 wrapper ->exists msg,Ya wrapper(strlit "m")msg/\w2n hp<=w2n msg/\YaJ(w2n msg)(globals wrapper) /\(forall a,w2n a+8<=w2n hp ->memory wrapper a=memory ready a).
Proof.
intros Msys M Hp Hi At Path.
destruct(Yd6X sys ready wrapper hp M Hp Hi At Path)as(warm&Warm&Tail& (msg&Msg&Low&Limit&Credit) &Keep).
assert(W:warm_inputs msg hp ready warm)by(exact(conj(path_mapped _ _ _ _ Msys Warm)(conj Msg(conj Credit Keep)))).
destruct(warm_to_wrapper msg hp ready ltac:(change(w2n msg+176<=18446744073709551616);change(w2n msg<=2952790016)in Limit;lia)ltac:(lia)warm wrapper W Tail)as(_&Name&Floor&End).
exists msg;auto.
Qed.
End QQx.
Module QRc.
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
Import QaM Qwt Qav QG Qlc Qf7.
Import QN QJ ProtectedGlobal.
Import string.
Open Scope N_scope.
Import Parameters.
Import Qav Qae.
Import alignment.
Import QxW.
Import panLang.
Import Qdy Qd7.
Example system_wrapper_heap_observer:forallb(YaD YPe writer_family)(functions guestAst)=true/\ forallb(YaD YPe Ykd)(functions guestAst)=true.
Proof. vm_compute;split;reflexivity. Qed.
Theorem Yd6Y {F}(start s:state 64 F)hp:mapped start ->base_addr start=n2w sourceBase ->reached QG.entry_call start Yh5 s ->Yn s hp ->aligned 3 hp.
Proof.
intros M Base At H;destruct(YCP YPe(proj1 system_wrapper_heap_observer)(proj2 system_wrapper_heap_observer)eq_refl eq_refl eq_refl start s Yh5 M Base eq_refl At)as(p&Ptr&_&_&Al).
unfold Yn in H;rewrite H in Ptr;injection Ptr as<-;exact Al.
Qed.
End QRc.
Module QJa.
Import Base Classical.
Import words.
Import finite_map alist.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ QaH.
Open Scope N_scope.
Import asm.
Import panLang.
Import QU QiB QaM QaX Qa2 Qax Qa7 Qad Qbe QbX.
Import Parameters.
Import lemmas.
Import Qlg QeM Qae Qa9z QdS Qad.
Local Opaque evaluate Yi.
Import QaT QU.
Theorem new_environment_heap_prefix {F}(s t:state 64 F)ret:code s=Yi ->evaluate(Yh guestFn_te_new,s)=(Some(panSem.Return ret),t) ->exists m,Yn s m/\ret=ValWord m/\ (w2n m+200<=dimword 64 ->forall cell,w2n cell+8<=w2n m ->memory t cell=memory s cell).
Proof.
intros C E;destruct(Ybd _ _ _ _ _ _ _ _ E)as(vs&pc&ls&rt&val&u&last&A&L&B&Body& ->).
injection A as<-;unfold lookup_code in L;rewrite C,Yey in L;destruct(_&&_)%bool in L;[injection L as BP LS RT;subst pc ls rt|discriminate].
lazymatch type of B with evaluate(_,?st)=_=>destruct(Yd8 st u(n2w 200)val C eq_refl B)as(m&Hp&Space&Lim& -> &Mem&G)end.
lazymatch type of Body with evaluate(_,?st)=_=>set(entry:=st)in Body end.
assert(M:Ya entry(strlit "te")m)by(unfold entry,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity).
destruct(YrT _ _ _ _ _ _ Body)as(args&p&ls2&rt2&val&z&A&L2&Clear&End).
cbn[extra.OPT_MMAP eval]in A;rewrite M in A;injection A as<-.
pose proof(Yvs _ _ _ _ End)as V;change(FLOOKUP(locals entry)(strlit "te")=Some ret)in V;rewrite M in V;injection V as<-.
apply YOg in End;subst last;exists m;split;[exact Hp|split;[reflexivity|]].
assert(Ce:code entry=Yi)by exact(eq_trans(evaluate_code_invariant _ _ _ _ B)C).
unfold lookup_code in L2;rewrite Ce,Y0m in L2;destruct(_&&_)%bool in L2;[injection L2 as BP LS RT;subst p ls2 rt2|discriminate L2].
intros Room cell Low;lazymatch type of Clear with evaluate(_,?st)=_=>pose proof(YbSc st z m 200 _ eq_refl eq_refl ltac:(reflexivity)Room Clear)as Keep end.
change(memory z cell=memory s cell);rewrite Keep by(left;exact Low);change(memory u cell=memory s cell);rewrite Mem;reflexivity.
Qed.
Local Definition ctor(env:bool):=(if env then Yh guestFn_te_new else Yh guestFn_msg_new).
End QJa.
Module Qac6.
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
Import QiF QaA QN QT Qa7 Qap Qeu Ql3 Qbe QgI QdH.
Import Q6R.
Import alignment.
Import Q8B Q6R Qbe.
Lemma YQ6 {F} (s t:state 64 F)buf ret:code s=Yi ->FLOOKUP(globals s)(strlit "sk_buf")=Some(ValWord buf) ->w2n buf+52<=dimword 64 ->evaluate(Yh guestFn_sk_make,s)=(Some(panSem.Return ret),t) ->ret=ValWord buf.
Proof.
intros C Buf Fit E.
pose proof(globals_check_sound _ YC2(Yh guestFn_sk_make)eq_refl s t _ C E)as G.
change(evaluate(Seq Yabn(Seq Yabo Yabp),s)=(Some(panSem.Return ret),t))in E.
destruct(YdO _ _ _ _ _(YnG Yabn eq_refl)E)as(u&One&Tail).
destruct(YdO _ _ _ _ _(YnG Yabo eq_refl)Tail)as(v&Two&End).
assert(Cu:code u=Yi)by exact(eq_trans(evaluate_code_invariant _ _ _ _ One)C).
assert(Gu:globals u=globals s)by exact(globals_check_sound _ YC2 Yabn eq_refl _ _ _ C One).
assert(Gv:globals v=globals u)by exact(globals_check_sound _ YC2 Yabo eq_refl _ _ _ Cu Two).
unfold Yabp in End;rewrite evaluate_eqn in End;cbn[evaluate_body eval]in End;rewrite Gv,Gu,Buf in End;destruct(_<=?_)in End;[injection End as<- _;reflexivity|discriminate End].
Qed.
End Qac6.
Module Qac7.
Import Qas.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ QaM Qdc QU ProtectedGlobal.
Open Scope N_scope.
Import Parameters.
Import QQ QaX.
Import SourceSemantics.
Import QaT.
Local Opaque guestAst Yi.
Import lemmas.
Import QZ QU QhI QbY Qab Qaz Qat QfS Qa0 Qa9 QcH Qau.
Import alignment.
Import Qc2 QbO QeO QbE Qcx QkW Qio Qaz.
Import alignment.
Lemma Yd6Z {F}(s t:state 64 F)bs pl rows n bo arr tx log builder:mapped s ->Ya6 s bs pl rows n bo arr tx log builder ->let addr:=YE bs in w2n addr+64<=dimword 64 ->Ya s(strlit "k")addr ->evaluate(Yep 40 "k",s)=(None,t) ->Ya6 t bs pl rows n bo arr tx log builder/\ forall b len a,YdP(YbE bs pl rows n log bo arr builder tx)tx b len ->YD b len a ->memory t a=memory s a.
Proof.
intros M G addr FitKey Addr Run;pose proof G as(hp&old&fresh&H&Al&End&BsFit&TxFit&Bs&Ts&Block&Tx&Unique&Gr&Bounds).
set(row:=Build_record_table 40 52 56 8).
assert(Member:List.In row tx_rows)by(unfold row,tx_rows;cbn[List.In];tauto).
destruct(Ybv s tx tx_rows fresh row Tx Member)as(pre&item&post&_& (Slot&_)).
destruct(Ymj s t 40 "k" tx(Yo item)addr(proj1 M)Ts Slot Addr Run)as(en&fin&rv&T&K&V&Entry&Body&Exit).
assert(Ge:Ya6 en bs pl rows n bo arr tx log builder)by(change(Ya6(Yj en)bs pl rows n bo arr tx log builder);rewrite Entry;exact G).
assert(Se:Yl en tx(record_offset row)=Word(Yo item))by(change(Yl(Yj en)tx(record_offset row)=Word(Yo item));rewrite Entry;exact(proj2 Slot)).
assert(Me:mapped en)by(change(mapped(Yj en));rewrite Entry;exact M).
assert(Fit:w2n bs+80<=dimword 64)by(pose proof(w2n_lt tx);lia).
assert(Covered:forall a,YcI addr(record_key_size row)a ->exists b len,YdP(YbE bs pl rows n log bo arr builder tx)tx b len/\YD b len a).
{ intros cell(j&J& ->);change(j<52)in J;exists addr,64;split;[apply active_key_region|].
unfold YD;rewrite(YoW addr 52 j ltac:(lia)J).
assert(A:aligned 3 addr)by(apply aligned_align);apply aligned_w2n in A;change(w2n addr mod 8=0)in A.
pose proof(N.div_mod(w2n addr)8 ltac:(discriminate));lia. }
destruct(Ycz9 en fin bs pl rows n bo arr tx log builder row(Yo item)addr(n2w 1)rv Ge Member Se Me T K V ltac:(change(w2n addr+52<=dimword 64);lia)Covered Body)as(Done&Words).
split;[change(Ya6(Yj t)bs pl rows n bo arr tx log builder);rewrite Exit;exact Done|].
intros b len a O C;change(memory(Yj t)a=memory(Yj s)a);rewrite Exit,<-Entry;exact(Words b len a O C).
Qed.
End Qac7.
Module QD1.
Import Qas.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import QN QT QJ QQ QeO QaT Qae Qab QU Qau.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QiP QhA.
Import lemmas.
Import QaB Qax.
Import panLang.
Import Parameters.
Import alignment.
Import QaX.
Local Abbreviation code_row:=(Build_record_table 40 52 56 8).
Import QfM Qau Qbg Qak Q7M QP8 Qbf Qaj Qac Qeu QcZ QbX.
Local Abbreviation getcode:=(Yh guestFn_get_code).
Import QQJ Qnb Qbe QaYg QT0 Qac6 QiI Qio Qac7 Qcx Qaz.
Lemma active_same_data {F}(s t:state 64 F)bs pl rows n bo arr tx log builder:Ya6 s bs pl rows n bo arr tx log builder ->Yx t=Yx s ->memaddrs t=memaddrs s ->be t=be s ->Ya6 t bs pl rows n bo arr tx log builder.
Proof.
intros G Data Dom Byte;pose proof G as(hp&old&fresh&Ptr&Al&Hi&_).
pose proof(f_equal snd Data:globals t=globals s)as Gl.
apply(Yd3c s t bs pl rows n bo arr tx log builder hp hp);try assumption;try lia;try now rewrite Gl.
- unfold Yn;rewrite Gl;exact Ptr.
- intros;now rewrite(f_equal fst Data:memory t=memory s).
Qed.
Import Qe7 Qau QbO.
Theorem Yd6a {F}(s t:state 64 F)bs pl rows n bo arr tx log builder ret:let buf:=YE bs in mapped s ->Ya6 s bs pl rows n bo arr tx log builder ->FLOOKUP(globals s)(strlit "sk_buf")=Some(ValWord buf) ->w2n bs+80<=w2n buf ->w2n buf+64<=w2n tx ->evaluate(getcode,s)=(Some(panSem.Return ret),t) ->Ya6 t bs pl rows n bo arr tx log builder/\ Qe7.older_words s t bs.
Proof.
intros buf M G Buf Lo Floor Run.
pose proof(proj1(evaluate_invariants _ _ _ _ Run))as Dom.
pose proof(proj1(proj2(proj2(evaluate_invariants _ _ _ _ Run))))as Byte.
destruct(YP0 _(Yb3 8)_ _ _(proj1 get_code_read_prefix)s t ret(proj1 M)Run)as[Data|(en&last&At&Body&Before&Final)].
- split;[exact(active_same_data s t bs pl rows n bo arr tx log builder G Data Dom Byte)|].
intros addr _ _;now rewrite(f_equal fst Data:memory t=memory s).
- pose proof(path_mapped _ _ _ _ M At)as Me.
assert(De:memaddrs en=memaddrs s)by(rewrite(proj2 Me);exact(eq_sym(proj2 M))).
assert(Be:be en=be s).
{ clear -At;induction At;[reflexivity|];rewrite<-IHAt;destruct H;try reflexivity;try match goal with E:evaluate(_,_) = (_,_) |- _=>exact(proj1(proj2(proj2(evaluate_invariants _ _ _ _ E))))end. }
pose proof(active_same_data s en bs pl rows n bo arr tx log builder G Before De Be)as Ge0.
rewrite(proj1 code_insert_suffix)in Body.
destruct(Ybd _ _ _ _ _ _ _ _ Body)as(vs&b&ls&rt&val&z&last' &A&L&Make&Tail&Close).
destruct(YfI val(Yp1 _ _ _ _ _ _ _ _ _ _ _ _ _ Body A L Make))as[key ->].
assert(Fn:FLOOKUP Yi(strlit "sk_make")=Some([(strlit "addr",One);(strlit "key",One)],(Yh guestFn_sk_make,One)))by(vm_compute;reflexivity).
pose proof(Yal _ _ _ _ _ _ _ _ _(proj1 Me)Fn L)as ->.
pose proof(f_equal snd Before:globals en=globals s)as Ge.
lazymatch type of Make with evaluate(_,?entry)=_=>assert(Sk:FLOOKUP(globals entry)(strlit "sk_buf")=Some(ValWord buf))by(change(FLOOKUP(globals en)(strlit "sk_buf")=Some(ValWord buf));rewrite Ge;exact Buf);pose proof(YQ6 entry z buf(ValWord key)(proj1 Me)Sk ltac:(pose proof(w2n_lt tx);lia)Make)as Id;assert(EqualKey:key=buf)by(now injection Id);destruct(YjU entry z buf(ValWord key)(proj1 Me)Sk ltac:(pose proof(w2n_lt tx);lia)Make)as(Gz&Around);pose proof(Y9m entry z bs pl rows n bo arr tx log builder Ge0 Lo Floor Gz(proj1(evaluate_invariants _ _ _ _ Make)) (proj1(proj2(proj2(evaluate_invariants _ _ _ _ Make))))Around)as Gz0 end.
lazymatch type of Tail with evaluate(_,?bound)=_=>set(u:=bound)in*end.
destruct(YaG(Yep 40 "k")_ _ _ _ eq_refl Tail)as(mid&Write&Last).
assert(Mu:mapped u)by exact(YI _ _ _ _ Make Me).
assert(Key:Ya u(strlit "k")buf)by(rewrite<-EqualKey;unfold u;apply YaS).
destruct(Yd6Z u mid bs pl rows n bo arr tx log builder Mu Gz0 ltac:(change(w2n buf+64<=dimword 64);pose proof(w2n_lt tx);lia)Key Write)as(Gm&KeepMark).
pose proof(YI _ _ _ _ Write Mu)as Mm;pose proof(YI _ _ _ _ Run M)as Mt.
pose proof(YdJ _(Yb3 8)YJD(proj2 code_insert_suffix)_ _ _(proj1 Mm)Last)as LastData.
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
*left;unfold YbE;right;right;right;right;right;auto.
*unfold YD;change(w2n(n2w 88:word 64))with 88;lia.
Qed.
Theorem Yd6b {F}(s t:state 64 F)bs pl rows n bo arr tx log builder ret:let buf:=YE bs in mapped s ->Ya6 s bs pl rows n bo arr tx log builder ->FLOOKUP(globals s)(strlit "sk_buf")=Some(ValWord buf) ->w2n bs+80<=w2n buf ->w2n buf+64<=w2n tx ->evaluate(getcode,s)=(Some(panSem.Return ret),t) ->Ya6 t bs pl rows n bo arr tx log builder.
Proof.
intros buf M G Buf Lo Floor Run.
exact(proj1(Yd6a s t bs pl rows n bo arr tx log builder ret M G Buf Lo Floor Run)).
Qed.
End QD1.
Module Qac8.
Import QaD QFb Qby Qaz QaU Qai.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ QaM Qdc QU ProtectedGlobal.
Open Scope N_scope.
Import Parameters.
Import QQ QY Qbw QgW Qhy QaX QG Qae.
Import SourceSemantics.
Import Qac Qah QaT QG.
Local Opaque guestAst Yi.
Import lemmas.
Import Qaw QU Qac QhI Qan Qbw QbY Qab Qaz Qat Qcd QfS Qa9.
Import alignment.
Import QbO Qcx QbX QkI QtT QtV Q7w QSn QMq QQx QRc QD1 Qcd Qd7 Qba.
Theorem Yd6c input ctxt s0 k sys fin lower bs pl rows n bo arr ret:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in reached QG.entry_call start(Yh guestFn_process_unchecked_system_transaction)sys ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->lower<=clock fin ->evaluate(Yh guestFn_process_unchecked_system_transaction,sys)=(Some(panSem.Return ret),fin) ->sourceBase<=w2n bs ->FLOOKUP(globals sys)(strlit "bs")=Some(ValWord bs) ->YHZ sys bs pl rows n bo arr ->w2n YG<=w2n bs ->w2n bs+80<=w2n(YE bs) ->exists wrapper last msg tx log builder,reached(Yh guestFn_process_unchecked_system_transaction)sys Yh5 wrapper/\ evaluate(Yh5,wrapper)=(Some(panSem.Return ret),last) /\Yj fin=Yj last/\clock fin=clock last/\ Ya wrapper(strlit "m")msg/\(Yaj bs tx/\w2n YG<=w2n bs) /\Ya6 wrapper bs pl rows n bo arr tx log builder/\exists fence first,Ydg wrapper bs pl rows n bo arr tx log builder msg fence first.
Proof.
intros D start At U P Cut Run Base Bs Init Floor Lo.
destruct(Yd6T input ctxt s0 k sys fin lower bs pl rows n bo arr ret D At U P Cut Run Base Bs Init Floor)as(lookup&codefin&cv&target&tx&log&builder&CodeAt&Code&Key&End&Low&High&Group&ready&extlast&Ready&Frame&Ext&Exit&Time).
destruct(Ym5 input ctxt s0 k sys _ lookup D At CodeAt)as(owner&B&Buf).
pose proof Group as(h&old&fresh&_&_&_&_&_&BG&_);rewrite BG in B;injection B as<-.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YQ guestAst _ s0 D)]).
pose proof(path_mapped _ _ _ _ M At)as Ms;pose proof(path_mapped _ _ _ _ Ms Ready)as Mr.
pose proof(Yd6b lookup codefin bs pl rows n bo arr tx log builder cv(path_mapped _ _ _ _ Ms CodeAt)Group Buf Lo End Code)as Fin.
assert(Gr:Ya6 ready bs pl rows n bo arr tx log builder)by(change(Ya6(Yj ready)bs pl rows n bo arr tx log builder);rewrite Frame;exact Fin).
destruct(Yd6U YIB Yml Yh5 ready extlast ret returning_system_constructor_path Ext)as(wrapper&last&Route&Wrap&Frames&Times).
pose proof(YdD _ _ _ _ _ Route)as From.
pose proof(reached_trans _ _ _ _ _ _ Ready From)as W;pose proof(path_mapped _ _ _ _ Ms W)as Mw.
pose proof Gr as(hp&o&f&Ptr&Al&Hi&_).
destruct(Y28 sys ready wrapper hp Ms Mr Ptr Hi Ready Route)as(msg&Name&LowMsg& (next&Hn&Span) &Keep).
pose proof(Yd6Y start wrapper next M(Yaa _ _ _ D) (reached_trans _ _ _ _ _ _ At W)Hn)as Aln.
pose proof(YaP _ _ _ _ W)as T;rewrite Run,Wrap in T;cbn[snd]in T.
pose proof(evaluate_clock _ _ _ _ Wrap)as Tw.
destruct(YcyA input ctxt s0 k wrapper msg lower D(reached_trans _ _ _ _ _ _ At W)U P ltac:(lia)Name)as(first&ak&stop&P1&P2&BaseF&BeforeF&GapF&Cold&Storage).
pose proof(proj1 Storage)as Hs;unfold Yn in Hs;rewrite Hn in Hs;injection Hs as<-.
assert(Fr:table_heap_frame ready wrapper hp next).
{ constructor;try assumption;try lia.
- exact(YKc _ _ _ _ _ _ _(proj1 Mr)(proj1 system_constructor_keys)Route).
- exact(YKc _ _ _ _ _ _ _(proj1 Mr)(proj2 system_constructor_keys)Route).
- now rewrite(proj2 Mw),(proj2 Mr).
- clear -From;induction From;[reflexivity|];rewrite<-IHFrom;destruct H;try reflexivity;try match goal with E:evaluate(_,_) = (_,_) |- _=>exact(proj1(proj2(proj2(evaluate_invariants _ _ _ _ E))))end.
}
exists wrapper,last,msg,tx,log,builder;split;[exact W|split;[exact Wrap|split;[now rewrite Exit|split;[lia|split;[exact Name|]]]]].
split;[exact(conj(conj Lo End)Floor)|].
split;[exact(Y92 ready wrapper bs pl rows n bo arr tx log builder hp next Gr Fr)|].
exists hp,first;destruct Fr as[_ _ _ _ Bsg Tsg Dom Byte _].
exact(YcyF ready wrapper bs pl rows n bo arr tx log builder msg hp first ak next Gr Ptr LowMsg Dom Byte Keep Bsg Tsg P1 P2 BaseF BeforeF GapF Cold Storage).
Qed.
End Qac8.
Module Q3v.
Import Base Classical.
Import words.
Import finite_map alist.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ QaH QG.
Open Scope N_scope.
Import asm.
Import panLang.
Import QiB Qda QaM QaX Qa2 Qax Qa7 Qg6 Qad Qiw Qre Qbe QbB QbX.
Import Parameters.
Import lemmas.
Import QqE Qkf.
Local Opaque Yd9 evaluate guestAst Yi.
Lemma Yd6d {F}(s t:state 64 F)q msg:code s=Yi ->Yqk s msg ->follows_route YpR YhO s q t ->forall a,w2n a+8<=w2n msg+176 ->memory t a=memory s a.
Proof.
intros C(hp&fp&sp&P&O&End)H cell Below;rewrite YbSj in H.
destruct H as(p&a& [= <-] &Skip&b&v& [= <-] &Alloc&c&z& [= <-] &Clear&f&last& [= <-] &Decl&Q&T);subst q t.
inversion Skip;subst;match goal with E:evaluate(panLang.Skip,_)=(None,_) |- _=>rewrite evaluate_eqn in E;injection E as<- end.
unfold YbSi in Alloc;inversion Alloc;subst.
- match goal with E:QJ.entry_call _ _ _ _ _ _|- _=>destruct E as(vs&Args&L&_);injection Args as<-;unfold lookup_code in L;rewrite C,Yey in L;destruct(_&&_)%bool in L;discriminate L end.
- match goal with Enter:QJ.entry_call _ _ _ _ _ _,Body:evaluate(_,_)=(Some(panSem.Return _),_) |- _=>destruct Enter as(vs&A&L&_);injection A as<-;rewrite C in L;destruct(YAE _ _ _ _(dec_clock s)_ hp fp sp _ C P O L Body)as(-> &Room&New&Order&Mem)end.
change(w2n hp+96<=w2n(Yac hp(n2w 96)))in Room.
unfold YbSh in Clear;inversion Clear;subst.
assert(Cu:code u=Yi)by exact(eq_trans(evaluate_code_invariant _ _ _ _ H7)C).
lazymatch goal with E:evaluate(YbSf,?st)=(None,?u) |- _=>assert(AtOut:eval st(loc "out")=Some(ValWord hp))by(unfold loc;cbn[eval set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity);pose proof(YRw st u(loc "out")(Const(n2w 96))hp 96 Cu AtOut eq_refl ltac:(vm_compute;reflexivity)ltac:(pose proof(w2n_lt(Yac hp(n2w 96)));lia)E)as(Loc&Glob&Clean)end.
unfold YbSg in Decl;inversion Decl;subst;cbn[set_var set_locals memory];rewrite Clean.
+cbn[set_var set_locals memory];rewrite Mem;reflexivity.
+left;lia.
Qed.
End Q3v.
Module Qac9.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import asm.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QU Qf0 QgI Qa7.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QnL Qak QbB QaM QaH QJ QgM.
Local Opaque Ybk Yd9 Ylp evaluate Yi guestAst.
Import QC3 QcL QHu.
Local Opaque create_branch YDO Yt7 evaluate Yi.
Import QaQ Qha QgV.
Import SourceSemantics Parameters.
Import alignment.
Import Qab QaQ.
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
Import QN QT QU Qf0 QgI Qa7.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QnL Qak QbB QaM QaH QJ QgM.
Local Opaque Ybk Yd9 Ylp evaluate Yi guestAst.
Import QT.
Local Lemma Yd6e {F} (s t:state 64 F)rv msg:Ya s(strlit "msg")msg ->code s=Yi ->eval s YOi=Some(ValWord(n2w 0)) ->evaluate(Yd9,s)=(Some(panSem.Return rv),t) ->exists entry mid out frame,Ya s(strlit "out")out/\reached Yd9 s Ycq entry/\ evaluate(Ycq,entry)=(Some(panSem.Return(ValWord frame)),mid) /\ Yj entry=Yj s/\Ya entry(strlit "msg")msg.
Proof.
intros Msg C Guard E;rewrite(proj2 Ysu)in E.
set(sel:=If YOi create_branch YMs).
assert(Route:evaluate(sel,s)=evaluate(YMs,s))by(unfold sel;rewrite(evaluate_eqn(If _ _ _));cbn[evaluate_body];rewrite Guard;reflexivity).
rewrite evaluate_eqn in E;cbn[evaluate_body]in E;rewrite fix_clock_evaluate in E;fold sel in E;rewrite Route in E.
destruct(evaluate(YMs,s))as[[r|]u]eqn:Call.
{ injection E as -> ->;exfalso;exact(QcL.YiM YMs eq_refl _ _ _ Call). }
destruct(YqI _ _ _ _ _ Call)as(vs&p&ls&rt&ret&mid&Args&Look&Exec& ->).
assert(D:FLOOKUP Yi(strlit "process_message")=Some([(strlit "msg",One)],(Ycq,One)))by(vm_compute;reflexivity).
pose proof(Yal _ _ _ _ _ _ _ _ _ C D Look)as ->.
assert(Clock:clock s<>0)by(intro Z;unfold YMs in Call;rewrite evaluate_eqn in Call;cbn[evaluate_body]in Call;rewrite Args,Look,Z in Call;discriminate Call).
set(entry:=set_locals ls(dec_clock s))in*;set(post:=set_var(strlit "frame")ret(set_locals(locals s)mid))in*.
destruct(YbDS post t rv E)as(out&frame&Out&Frame).
assert(Ret:ret=ValWord frame)by(unfold post,Ya in Frame;cbn[set_var set_locals locals]in Frame;rewrite FLOOKUP_UPDATE in Frame;injection Frame as Eq;exact Eq).
subst ret.
assert(Reach:reached Yd9 s Ycq entry).
{ rewrite(proj2 Ysu);eapply reached_child;[eapply reached_child;[eapply reached_child;[apply reached_root|apply seq_left_run]|exact(branch_run _ _ _ _ _ Guard)]|].
eapply(called_run _ _ _ _ Ycq ls rt);exists vs;auto. }
exists entry,mid,out,frame;split;[exact Out|split;[exact Reach|split;[exact Exec|]]].
split;[reflexivity|].
cbn[extra.OPT_MMAP eval]in Args;rewrite Msg in Args;injection Args as<-.
unfold lookup_code in Look;rewrite C,D in Look;destruct(_&&_)%bool in Look;[injection Look as Ls _;unfold entry;rewrite<-Ls;reflexivity|discriminate Look].
Qed.
Import QaT.
End Qac9.
Module Q73.
Import Qby Qof.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import asm.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QU Qf0 QgI Qa7 QZ.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QnL QbB QY QaM QQ QaH QJ QgM.
Local Opaque Ybk Yd9 Ylp evaluate Yi guestAst.
Import QC3 QHu.
Local Opaque create_branch YDO Yt7 evaluate Yi.
Import Qad QaQ Qha QgV.
Import SourceSemantics Parameters.
Import alignment.
Import Qab Qaf Qae QaQ.
Import ffi.
Import Qg6 QaX QyH Qkf QqE Qaa QBI.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import asm.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QU Qf0 QgI Qa7 QZ.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QnL QbB QY QaM QQ QaH QJ QgM.
Local Opaque Ybk Yd9 Ylp evaluate Yi guestAst.
Import QT Qcx QMq.
Example wrapper_allocation_keys:tail_key_check(strlit "bs")5 YpR YhO=true/\tail_key_check(strlit "ts")5 YpR YhO=true.
Proof. vm_compute;split;reflexivity. Qed.
Import Qac9 Qvl Qac.
Lemma Yd6f {F}(s t:state 64 F)msg ptr te bs pl rows n bo arr tx log builder out:mapped s ->Ya s(strlit "msg")msg ->Yqk s msg ->Yl s msg 24=panSem.Word ptr ->sourceBase<=w2n ptr ->YhR s msg te ->Ya6 s bs pl rows n bo arr tx log builder ->evaluate(Ybk,s)=(Some(panSem.Return(ValWord out)),t) ->exists en mid frame,reached Ybk s Ycq en/\evaluate(Ycq,en)=(Some(panSem.Return(ValWord frame)),mid) /\ Ya en(strlit "msg")msg/\YhR en msg te/\Ya6 en bs pl rows n bo arr tx log builder/\exists hp stop,table_heap_frame s en hp stop.
Proof.
intros M Msg Region Cell Bound Empty G Run;pose proof(proj1 M)as C.
destruct(Yhh _ _ _ _(proj1 Ysu)_ _ _ _ _(reached_root Ybk s)Run)as(route&last&Path&Visit&_&R).
pose proof(Y9w _ _ _ _ _ Path)as Steps;change(follows_route YpR YhO s Yd9 route)in Steps.
destruct(YTc s route Yd9 msg ptr C Msg Region Cell Steps)as(_&Arg&Read&base&Out&Fit).
destruct(Qac9.Yd6e route last _ msg Arg(YN _ _ C _ _ Visit) (YczF route last msg ptr _ Arg Read Bound R)R)as(en&mid&base' &frame&Out' &Sub&Call&Frame&In).
pose proof(reached_trans _ _ _ _ _ _ Visit Sub)as RR.
destruct Region as(hp&fp&sp&P&O&End).
pose proof G as(h&old&fresh&H&Al&Hi&_);pose proof(proj1 P)as Hp;unfold Yn in H;rewrite Hp in H;injection H as<-.
destruct(YN5 s route Yd9 hp fp sp C P O Steps)as(Ptrs&Order&Span&Keep).
set(stop:=Yac hp(n2w 96))in*.
pose proof(path_mapped _ _ _ _ M Visit)as Mr.
assert(Gr:table_heap_frame s route hp stop).
{ constructor;[exact(proj1 P)|exact(proj1 Ptrs)|..].
- destruct Order as(_&_&_&_&_&Aln&_);exact Aln.
- change(w2n hp<=w2n stop<=scratchStart);destruct Order as(_&HiStop&_);lia.
- exact(YKc _ _ _ _ _ _ _ C(proj1 wrapper_allocation_keys)Steps).
- exact(YKc _ _ _ _ _ _ _ C(proj2 wrapper_allocation_keys)Steps).
- now rewrite(proj2 Mr),(proj2 M).
- clear -Visit;induction Visit;[reflexivity|];rewrite<-IHVisit;destruct H;try reflexivity;try match goal with E:evaluate(_,_) = (_,_) |- _=>exact(proj1(proj2(proj2(evaluate_invariants _ _ _ _ E))))end.
- exact Keep. }
exists en,mid,frame;split;[exact RR|split;[exact Call|split;[exact In|]]].
split.
- destruct Empty as(Sz&Gap&Link&Zero);split;[exact Sz|split;[exact Gap|]].
assert(W:forall a,w2n a+8<=w2n hp ->memory en a=memory s a)by(intros a B;change(memory(Yj en)a=memory s a);rewrite Frame;exact(Keep a B)).
split;unfold Yl in*;rewrite W;first[assumption|rewrite Yq by(pose proof(w2n_lt hp);lia);lia].
- assert(Ge:table_heap_frame s en hp stop)by(exact(Yd3e s route en hp stop Frame Gr)).
split;[exact(Y92 s en bs pl rows n bo arr tx log builder hp stop G Ge)|exists hp,stop;exact Ge].
Qed.
End Q73.
Module QBu.
Import Base Classical.
Import string.
Import words.
Import finite_map.
Import mlstring.
Import panLang.
Import panSem panProps.
Import QN QJ Qow QOD QbU.
Import Parameters.
Import QN QJ Qow QbU.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import Qab Qd7 QbX.
Import extra.
Example actual_system_out_bind:YbgA=Yh5/\YbgA=DecCall(strlit "out")One(strlit "process_message_call")[Var Local(strlit "m")]Ybg9.
Proof. split;reflexivity. Qed.
End QBu.
Module QacA.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ Qaf QaM Qag Qdc QU ProtectedGlobal.
Open Scope N_scope.
Import Parameters.
Import Qa6 QQ Qbw QgW Qhy QbN QaX QG.
Import SourceSemantics.
Import Qah QaT QG.
Local Opaque guestAst Yi.
Import lemmas.
Import Qaw QZ QU Qdf QtV QvK QgW QnI.
Local Opaque functions keeps_key Qag.entry_ok YF1 forallb.
Import QJh QvW QaNe QbN QkI Qd7 QnI Qai.
Theorem Yd6g input ctxt s0 k call msg lower:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in reached QG.entry_call start Yh5 call ->Ya call(strlit "m")msg ->lower<=clock call ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->exists target bs,Yl call msg 24=panSem.Word target/\FLOOKUP(globals call)(strlit "bs")=Some(ValWord bs) /\w2n target+24<=w2n bs.
Proof.
intros D start Site Msg Cut U P.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YQ guestAst _ s0 D)]).
destruct(YcRu start call(proj1 M)Site)as(sys&mid&ex&ef&target&ev&mark&after&Root&Route&_&_&_&Target&_).
destruct(Ycv4 input ctxt s0 k sys target D Root Target)as(bs&B&Old).
destruct(YcSS start call msg lower M(Yaa _ _ _ D)Site U P Cut Msg)as(p&Name&_&_&Cell&_).
assert(T:Ya call(strlit "target")target)by(unfold Ya;rewrite(YnB _ _ _ _(strlit "target")_ _ system_prefix_to_out ltac:(vm_compute;reflexivity) (YN _ _(proj1 M)_ _ Root)Route);exact Target).
unfold Ya in Name,T;rewrite T in Name;injection Name as<-.
exists target,bs;split;[exact Cell|split;[|exact Old]].
rewrite(proj2(Yaf _ _(proj1 QnI.block_pointer_after_init)_ _ _ _(YN _ _(proj1 M)_ _ Root) (eq_refl:keeps_key(strlit "bs")YdE(Yh guestFn_process_unchecked_system_transaction)=true) (YdD _ _ _ _ _ Route)));exact B.
Qed.
End QacA.
Module QDF.
Import QaD Qby QaH Qai Qaa.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ QaM Qdc QU ProtectedGlobal.
Open Scope N_scope.
Import Parameters.
Import QQ QaX QG Qae.
Import SourceSemantics.
Import Qah QaT Qaa QG.
Local Opaque guestAst Yi.
Import lemmas.
Import Qaw QZ QU Qaa QhI QbY Qab Qat QfS Qa9.
Import alignment.
Import QbX Qd7 QacA QaNe QUk QUr QXy Q5q.
Definition YgJ {F}(s:state 64 F)(msg bs:word 64):=exists ptr,sourceBase<=w2n ptr/\w2n ptr+24<=w2n bs/\Yl s msg 24=Word ptr/\Yl s msg 32=Word ptr/\ Yl s msg 104=Word ptr/\Yl s msg 136=Word(n2w 0) /\forall j,7<=j<=10 ->Yl s msg(8*j)=Word(n2w 0).
Lemma YGV {F}(s:state 64 F)msg bs:YgJ s msg bs ->Yd2b s msg.
Proof. intros(ptr&L&_&V&R&_&_&Z);split;[exists ptr;auto|exact Z]. Qed.
Lemma Y4C {F}(s t:state 64 F)msg bs hp stop:YgJ s msg bs ->table_heap_frame s t hp stop ->w2n msg+176<=w2n hp ->YgJ t msg bs.
Proof.
intros(ptr&L&End&V&R&Code&Flag&Z)[_ _ _ _ _ _ _ _ Keep]Fit.
exists ptr;split;[exact L|split;[exact End|]];unfold Yl in*.
assert(K:forall off,off+8<=176 ->memory t(msg+n2w off)%w=memory s(msg+n2w off)%w).
{ intros off Small;apply Keep;rewrite Yq by(pose proof(w2n_lt hp);lia);lia. }
split;[rewrite K by lia;exact V|split;[rewrite K by lia;exact R|split;[rewrite K by lia;exact Code|split;[rewrite K by lia;exact Flag|intros j J;rewrite K by lia;exact(Z j J)]]]].
Qed.
Lemma YRW {F}(s t:state 64 F)bs pl rows n bo arr tx log builder msg fence first hp stop:Ydg s bs pl rows n bo arr tx log builder msg fence first ->table_heap_frame s t hp stop ->w2n msg+176<=w2n hp.
Proof.
intros(h&old&fresh&warm&H&_&_&_&_&_&Top&Limit&_) [P _ _ _ _ _ _ _ _].
unfold Yn in H;rewrite P in H;injection H as<-;lia.
Qed.
Theorem Yd6h input ctxt s0 k wrapper msg lower bs:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in reached QG.entry_call start Yh5 wrapper ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->lower<=clock wrapper ->Ya wrapper(strlit "m")msg ->FLOOKUP(globals wrapper)(strlit "bs")=Some(ValWord bs) ->YgJ wrapper msg bs.
Proof.
intros D start At U P Time Msg Bs;assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YQ guestAst _ s0 D)]).
destruct(YcSS start wrapper msg lower M(Yaa _ _ _ D)At U P Time Msg)as(ptr&Target&L&_&V&Rec).
destruct(Yd6g input ctxt s0 k wrapper msg lower D At Msg Time U P)as(v&base&Q&B&End).
rewrite V in Q;injection Q as<-;rewrite Bs in B;injection B as<-.
exists ptr;split;[exact L|split;[exact End|split;[exact V|split;[exact Rec|split;[exact(YccG start wrapper msg ptr lower M(Yaa _ _ _ D)At U P Time Msg Target)|split;[exact(YcTF input ctxt s0 k wrapper msg lower D At U P Time Msg)|]]]]]].
intros j J;exact(Yd2a input ctxt s0 k wrapper msg lower j J D At U P Time Msg).
Qed.
End QDF.
Module QacB.
Import Qai.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ QaM Qdc ProtectedGlobal.
Open Scope N_scope.
Import Parameters.
Import QY QgW QaX QG.
Import SourceSemantics.
Import QaT QG.
Local Opaque guestAst Yi.
Import lemmas.
Import QhI QbY Qb8 QfU QcM Qd5 QdK Qab Qaz Qgg Qat Qcd QfS QbO.
Theorem Yd6i input ctxt s0 k sys lower:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in reached QG.entry_call start(Yh guestFn_process_unchecked_system_transaction)sys ->lower<=clock sys ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->exists b first bo arr pl rows n bs,reached QG.entry_call start YaM b/\ reached YaM b(Yh guestFn_process_unchecked_system_transaction)first/\ Yj first=Yj b/\(first=sys \/Y09 Yk2 b Yof first sys) /\ YE9 first bo arr(n2w 0) /\withdrawal_inputs b pl rows n bs/\w2n bs+80<=w2n(YE bs) /\YHZ first bs pl rows n bo arr.
Proof.
intros D start Sys Cut U P.
destruct(Ycxw input ctxt s0 k sys lower D Sys Cut U P)as(b&first&hdr&bo&arr&pl&rows&n&bs&Visit&At&Frame&Which&J&W&KeyEnd&Low&Group&Builder).
pose proof(Ym5 input ctxt s0 k first _ first D(reached_trans _ _ _ _ _ _ Visit At)(reached_root _ _))as Key.
exists b,first,bo,arr,pl,rows,n,bs;exact(conj Visit(conj At(conj Frame(conj Which(conj J(conj W(conj(proj1(proj2 Group))(Ycy5 b first hdr bs pl rows n bo arr Frame W Group KeyEnd Low Key J Builder)))))))).
Qed.
End QacB.
Module QacC.
Import Base Classical.
Import words.
Import finite_map.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import QJ QaM Qab.
Open Scope N_scope.
Local Opaque evaluate.
Import QN QT QBF.
Lemma Yd6j {F} root(start s t:state 64 F)key sh f args q ret:code s=Yi ->@YbOI F f ->reached root start(DecCall key sh f args q)s ->evaluate(DecCall key sh f args q,s)=(Some(Exception(strlit "EvmErr")ret),t) ->exists vs b ls rt v mid last,extra.OPT_MMAP(eval s)args=Some vs/\lookup_code(code s)f vs=Some(b,(ls,rt)) /\ reached root start b(set_locals ls(dec_clock s)) /\evaluate(b,set_locals ls(dec_clock s))=(Some(panSem.Return v),mid) /\ reached root start q(set_var key v(set_locals(locals s)mid)) /\ evaluate(q,set_var key v(set_locals(locals s)mid))=(Some(Exception(strlit "EvmErr")ret),last) /\Yj t=Yj last.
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
End QacC.
Module Ql4.
Import Base Classical.
Import words.
Import finite_map.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import QJ QaM Qab.
Open Scope N_scope.
Local Opaque evaluate.
Import QN QT QBF QacC Qic Qa1.
Definition YdZ(raised:bool)(v:panSem.v 64):option(result 64):=Some(if raised then Exception(strlit "EvmErr")v else panSem.Return v).
Lemma Yd6k {F} raised root(start s t:state 64 F)key sh f args q ret:code s=Yi ->@YbOI F f ->reached root start(DecCall key sh f args q)s ->evaluate(DecCall key sh f args q,s)=(YdZ raised ret,t) ->exists vs b ls rt v mid last,extra.OPT_MMAP(eval s)args=Some vs/\lookup_code(code s)f vs=Some(b,(ls,rt)) /\ reached root start b(set_locals ls(dec_clock s)) /\evaluate(b,set_locals ls(dec_clock s))=(Some(panSem.Return v),mid) /\ reached root start q(set_var key v(set_locals(locals s)mid)) /\ evaluate(q,set_var key v(set_locals(locals s)mid))=(YdZ raised ret,last) /\Yj t=Yj last.
Proof. intros C Safe;destruct raised;[apply Yd6j;assumption|apply YMU]. Qed.
Lemma Yd6l {F} raised name sh e p(s t:state 64 F)value:evaluate(Dec name sh e p,s)=(YdZ raised value,t) ->exists v u,eval s e=Some v/\ evaluate(p,set_var name v s)=(YdZ raised value,u) /\ t=set_locals(res_var(locals u) (name,FLOOKUP(locals s)name))u.
Proof.
destruct raised;[|apply returned_decl]. cbn[YdZ];rewrite evaluate_eqn;cbn[evaluate_body]. destruct(eval s e)as[v|];[|discriminate];destruct(bool_decide _);[|discriminate]. destruct(evaluate(p,_))as[r u]eqn:B;intros[= -> <-];exists v,u;auto.
Qed.
Lemma Yd6m {F} raised(s t:state 64 F)g arm q ret: (forall w,eval s g=Some(ValWord w) ->w=n2w 0) ->evaluate(Seq(If g arm Skip)q,s)=(YdZ raised ret,t) ->evaluate(q,s)=(YdZ raised ret,t).
Proof.
all:destruct raised;cbn[YdZ];intros Zero Run;rewrite evaluate_eqn in Run;cbn[evaluate_body]in Run;rewrite fix_clock_evaluate,(evaluate_eqn(If _ _ _))in Run;cbn[evaluate_body]in Run.
all:destruct(eval s g)as[[[w]| |]|]eqn:V;try discriminate Run;specialize(Zero w eq_refl);subst w.
all:change(negb(bool_decide((n2w 0:word 64)=n2w 0)))with false in Run;rewrite(evaluate_eqn Skip)in Run;exact Run.
Qed.
Lemma Yd6n {F} raised root(start s t:state 64 F)g arm q ret:reached root start(Seq(If g arm Skip)q)s ->(forall w,eval s g=Some(ValWord w) ->w=n2w 0) ->evaluate(Seq(If g arm Skip)q,s)=(YdZ raised ret,t) ->reached root start q s.
Proof.
all:destruct raised;cbn[YdZ];intros At Zero Run;apply(reached_child _ _ _ _ _ _ At);apply seq_right_run.
all:rewrite evaluate_eqn in Run;cbn[evaluate_body]in Run;rewrite fix_clock_evaluate,(evaluate_eqn(If _ _ _))in Run;cbn[evaluate_body]in Run.
all:rewrite evaluate_eqn;cbn[evaluate_body];destruct(eval s g)as[[[w]| |]|]eqn:V;try discriminate Run.
all:specialize(Zero w eq_refl);subst;reflexivity.
Qed.
End Ql4.
Module QacD.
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
Import QAw.
Open Scope N_scope.
Import QN QT.
Import FrameIterationWork QeG.
Import Qww Qa7 Qa2 Qa3 QJ.
Import ProtectedGlobal.
Import Qab.
Local Opaque evaluate.
Import QaH.
Import SourceSemantics.
Import QiB Qdx Qap.
Import asm.
Import panLang.
Import Qig.
Import Parameters.
Import SourceSemantics Parameters.
Import Ql4.
Definition Yd6o:prog 64:=Call(Some(None,None))(strlit "prepare_dispatch")[].
Definition Yd6p:prog 64:=Seq Skip(panLang.Return(Const(n2w 0))).
Lemma Y6D {F}(s:state 64 F)q:evaluate(Seq Skip q,s)=evaluate(q,s).
Proof. rewrite evaluate_eqn;cbn[evaluate_body];rewrite fix_clock_evaluate,(evaluate_eqn Skip);reflexivity. Qed.
Lemma Yd6q {F}(s:state 64 F):evaluate(Yd6p,s)=(Some(panSem.Return(ValWord(n2w 0))),empty_locals s).
Proof. unfold Yd6p;rewrite Y6D,evaluate_eqn;reflexivity. Qed.
Lemma Yd6r {F} raised(s t:state 64 F)rv:code s=Yi ->evaluate(Seq Yd6o Yd6p,s)=(YdZ raised rv,t) ->exists en fin v,reached(Seq Yd6o Yd6p)s YaN en/\Yj en=Yj s/\ evaluate(YaN,en)=(YdZ raised v,fin) /\Yj t=Yj fin.
Proof.
intros C Run;rewrite evaluate_eqn in Run;cbn[evaluate_body]in Run;rewrite fix_clock_evaluate in Run.
assert(Fn:FLOOKUP Yi(strlit "prepare_dispatch")=Some([],(YaN,One)))by(vm_compute;reflexivity).
unfold Yd6o in Run;rewrite(evaluate_eqn(Call _ _ _))in Run;cbn[evaluate_body extra.OPT_MMAP]in Run.
assert(L:lookup_code(code s)(strlit "prepare_dispatch")([]:list(panSem.v 64))=Some(YaN,(FEMPTY,One))).
{ unfold lookup_code;rewrite C,Fn;cbn[list.LENGTH list.ZIP List.map fst snd].
assert(Distinct:list.LIST_REL(fun(arg:varname*shape)(v:panSem.v 64)=>snd arg=shape_of v)[][])by constructor.
now rewrite((proj2(bool_decide_spec _))Distinct). }
rewrite L in Run.
destruct(clock s=?0)eqn:Tick;[destruct raised;discriminate Run|];apply N.eqb_neq in Tick;rewrite fix_clock_evaluate in Run.
set(en:=set_locals FEMPTY(dec_clock s)).
assert(At:reached(Seq Yd6o Yd6p)s YaN en).
{ eapply reached_child;[eapply reached_child;[apply reached_root|apply seq_left_run]|];unfold Yd6o;apply called_run with(rt:=One);exists[];split;[reflexivity|split;[exact L|exact Tick]]. }
lazymatch type of Run with context[evaluate(YaN,?st)]=>change st with en in Run end.
destruct(evaluate(YaN,en))as[[r|]fin]eqn:R;[destruct r|];try(destruct raised;discriminate Run).
all:try match type of Run with context[negb ?test]=>destruct(negb test)eqn:Check;[destruct raised;discriminate Run|]end.
all:try rewrite Yd6q in Run.
all:destruct raised;cbn[YdZ]in Run;try discriminate Run;injection Run as Eq End;subst;do 3 eexists;split;[exact At|split;[reflexivity|split;[exact R|reflexivity]]].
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
Import Qab QJ QaM QN QT Qdg QaH Qgk QG Qak.
Open Scope N_scope.
Local Opaque evaluate Yi.
Lemma Yd6s {F}(s t:state 64 F)ret:code s=Yi ->evaluate(YLZ,s)=(Some(panSem.Return ret),t) ->exists en failed exn handler,Yj en=Yj s/\ reached YLZ s Ya4 en/\ evaluate(Ya4,en)=(Some(Exception(strlit "EvmErr")exn),failed) /\ Yj handler=Yj failed/\ reached YLZ s Yle handler/\ evaluate(Yle,handler)=(Some(panSem.Return ret),t).
Proof.
intros C Run;unfold YLZ in Run;rewrite evaluate_eqn in Run;cbn[evaluate_body extra.OPT_MMAP]in Run.
destruct(lookup_code _ _ _)as[[b[ls rt]]|]eqn:L;[|discriminate Run].
assert(Fn:FLOOKUP Yi(strlit "depth0_prepare")=Some([],(Ya4,One)))by(vm_compute;reflexivity).
pose proof(Yal _ _ _ _ _ _ _ _ _ C Fn L)as ->.
destruct(clock s=?0)eqn:Cl;[discriminate Run|apply N.eqb_neq in Cl];rewrite fix_clock_evaluate in Run.
assert(Enter:QJ.entry_call s(strlit "depth0_prepare")[]Ya4 ls rt)by(exists[];auto).
set(en:=set_locals ls(dec_clock s))in*;destruct(evaluate(Ya4,en))as[[res|]failed]eqn:E;[destruct res|];try discriminate Run.
all:try solve[destruct(negb _)in Run;discriminate Run].
destruct(bool_decide _)eqn:Tag in Run;[apply bool_decide_spec in Tag;subst|discriminate Run].
destruct(FLOOKUP _ _)as[sh|]eqn:Shape in Run;[|discriminate Run];destruct(_&&_)%bool eqn:Good in Run;[|discriminate Run].
apply andb_true_iff in Good as(S&V);apply bool_decide_spec in S.
lazymatch type of Run with evaluate(_,?h)=_=>exists en,failed,v,h end.
split;[reflexivity|split;[eapply reached_child;[apply reached_root|eapply called_run;exact Enter]|]].
split;[exact E|split;[reflexivity|split;[eapply reached_child;[apply reached_root|eapply handler_run;eassumption]|exact Run]]].
Qed.
Import QaQ.
End QacE.
Module Q0L.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Qab QJ QaM QN QT Qdg QaH Qgk Qaj.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import Qdg QfF.
Definition Yd6t {F} (raised:bool) (s finish t:state 64 F)(ret:panSem.v 64):Prop:=if raised then exists h last,reached YaA s Yle h/\Yj h=Yj finish/\evaluate(Yle,h)=(Some(panSem.Return ret),last) /\memory t=memory last else exists post,reached YaA s prepared post/\Yx post=Yx finish/\evaluate(prepared,post)=(Some(panSem.Return ret),t).
End Q0L.
Module QoG.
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
Import Q8O QBF QJ.
Definition Yd6u:=map strlit[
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
Definition YpA(f:funname):=existsb(fun n=>bool_decide(f=n))Yd6u.
Definition YcMz(p:prog 64):=match p with Raise tag _=>bool_decide(tag=strlit "EvmErr")|_=>false end.
Example dispatch_nonfee_closed:forallb(YaD YcMz YpA)(functions guestAst)=true.
Proof. vm_compute;reflexivity. Qed.
Local Opaque Yi guestAst evaluate.
Lemma Yip {F} f:YpA f=true ->@YbOI F f.
Proof.
intros Name args p ls rt L s t err C E.
unfold lookup_code in L;destruct(FLOOKUP Yi f)as[[ps[b sh]]|]eqn:Decl;[|discriminate L].
destruct(_&&_)%bool in L;[injection L as<- _<-|discriminate L].
pose proof(YazR YcMz YpA dispatch_nonfee_closed f ps b sh Decl Name)as Check.
destruct(YcDn(strlit "EvmErr")err(b,s)t E)as(label&e&u&At& -> &_).
pose proof(YaR YcMz YpA dispatch_nonfee_closed b s(Raise(strlit "EvmErr")e)u C Check At)as Abs;discriminate Abs.
Qed.
End QoG.
Module Q9p.
Import Base Classical.
Import words alignment.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import Parameters.
Import QT QN QJ QU Qow QOD QaQ Qha Qef.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import finite_map.
Import panLang.
Import QhA Qkb.
Import SourceSemantics.
Import QzZ QaH Qab Qap QfF.
Local Opaque guestAst.
Import FrameIterationWork Qgk Qab.
Import QaT.
Import alignment.
Import QUk QgM.
Import lemmas.
Import asm.
Import panLang.
Import QbX Qak.
Local Opaque guestAst Yi evaluate.
Import QaM Qab QMR QacC QoG.
Lemma Yd6v {F} root(start s t:state 64 F)key sh e q err:reached root start(Dec key sh e q)s ->evaluate(Dec key sh e q,s)=(Some(Exception(strlit "EvmErr")err),t) ->exists v u,reached root start q(set_var key v s) /\ evaluate(q,set_var key v s)=(Some(Exception(strlit "EvmErr")err),u) /\Yj t=Yj u.
Proof.
intros At E;rewrite evaluate_eqn in E;cbn[evaluate_body]in E;destruct(eval s e)as[v|]eqn:V;[|discriminate].
destruct(bool_decide _)eqn:S;[apply bool_decide_spec in S|discriminate].
destruct(evaluate(q,_))as[r u]eqn:R;injection E as -> <-;exists v,u;split;[eapply reached_child;[exact At|apply dec_run;assumption]|split;[exact R|reflexivity]].
Qed.
Theorem Yd6w {F} root(start s t:state 64 F)msg ret:code s=Yi ->reached root start Yd2t s ->Ya s(strlit "msg")msg ->evaluate(Yd2t,s)=(Some(Exception(strlit "EvmErr")ret),t) ->exists u z,reached root start Yf1 u/\Ya u(strlit "msg")msg/\Yj u=Yj s/\evaluate(Yf1,u)=(Some(Exception(strlit "EvmErr")ret),z) /\Yj t=Yj z.
Proof.
intros C At Msg Run;rewrite code_resume_shape in At,Run.
destruct(Yd6v _ _ _ _ _ _ _ _ _ At Run)as(v&l&A&Body&Exit).
destruct(Yd6v _ _ _ _ _ _ _ _ _ A Body)as(n&l' &A' &Next&Exit').
destruct(Yd6j _ _ _ _ _ _ _ _ _ _(C:code(set_var(strlit "code_n")n(set_var(strlit "code")v s))=Yi) (Yip(strlit "get_delegated_code_address")eq_refl)A' Next)as(vs&pc&ls&rt&val&z&last&Args&Look&_&Test&Post&Tail&Final).
assert(Fn:FLOOKUP Yi(strlit "get_delegated_code_address")=Some([(strlit "code",One);(strlit "n",One)],(Yh guestFn_get_delegated_code_address,One)))by(vm_compute;reflexivity).
change(lookup_code(code s)(strlit "get_delegated_code_address")vs=Some(pc,(ls,rt)))in Look;pose proof(Yal _ _ _ _ _ _ _ _ _ C Fn Look)as ->.
lazymatch type of Tail with evaluate(_,?post)=_=>exists post,last end;split;[exact Post|split].
- unfold Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;exact Msg.
- split;[lazymatch type of Test with evaluate(_,?callee)=_=>exact(Yd2w callee _ _ C Test)end|split;[exact Tail|now rewrite Exit,Exit',Final]].
Qed.
End Q9p.
Module QacF.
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
Import QAw.
Open Scope N_scope.
Import Qam QZ QN QT QU.
Import FrameIterationWork QeG.
Import Qww Qa7 Qa2 Qa3 QJ.
Import ProtectedGlobal.
Import QQ Qab.
Local Opaque evaluate.
Import QaH.
Import SourceSemantics.
Import Qag Qcu QcI QiB Qdx Qap Qch.
Import asm.
Import panLang.
Import Qig Q4m.
Import Parameters.
Import QFM.
Import SourceSemantics Parameters.
Import QHK QyN QZJ QaQ QaN5.
Theorem Yd6x {F}(en s:state 64 F)ev msg addr a e dst value:code en=Yi ->FLOOKUP(globals en)(strlit "ev")=Some(ValWord ev) ->memaddrs en(ev+n2w 112)%w ->Yl en ev 112=panSem.Word msg -> (forall i,List.In i[104;112;120;168] ->addr<>(msg+n2w i)%w) ->reached YaN en(Store a e)s ->YZW(Store a e)=true ->eval s a=Some(ValWord dst) ->eval s e=Some value ->misses_words addr dst(flatten value).
Proof.
intros C Ev D Cell Away At Mark Dest Value.
pose proof(YbRm en s ev msg(Store a e)C Ev D Cell At Mark)as M.
destruct(YNs YZW YpK dispatch_writer_exclusion YaN FEMPTY dispatch_message_shapes en s a e C ltac:(intros k sh Bad;discriminate Bad)At Mark value Value)as(w& ->).
destruct(YbRn a e Mark)as(i&In& ->).
rewrite(Ybj s _ msg _ M)in Dest;injection Dest as<-;split;[|exact Logic.I].
exact(Away i In).
Qed.
Lemma Yd6y {F}(en s t:state 64 F)ev msg addr a e r:mapped en ->FLOOKUP(globals en)(strlit "ev")=Some(ValWord ev) ->Yer ev ->Yl en ev 112=panSem.Word msg ->(forall i,List.In i[104;112;120;168] ->addr<>(msg+n2w i)%w) ->(forall i,i<=192 ->addr<>(ev+n2w i)%w) ->reached YaN en(Store a e)s ->YbRx a e=true ->evaluate(Store a e,s)=(r,t) ->memory t addr=memory s addr.
Proof.
intros M Ev Cells V Away Below At Q E;pose proof(proj1 M)as C.
assert(Sep:forall dst v,eval s a=Some(ValWord dst) ->eval s e=Some v ->misses_words addr dst(flatten v)).
{ intros dst v Dest Val;unfold YbRx in Q;apply Bool.orb_true_iff in Q as[Message|Frame].
+apply(Yd6x en s ev msg addr a e dst v C Ev);try assumption.
rewrite(proj2 M);apply(proj2 Cells);try lia;reflexivity.
+destruct(YNs Y7u YpK dispatch_frame_nested YaN FEMPTY dispatch_frame_shapes en s a e C ltac:(intros k sh Bad;discriminate Bad)At Frame v Val)as(w& ->).
destruct(YbRt a e Frame)as(i&Inside& ->).
pose proof(proj2(Yaf _ _(proj1 active_writer_table)_ en _ _ C dispatch_keeps_ev At))as G.
change(eval s(YfP(strlit "ev")i)=Some(ValWord dst))in Dest;rewrite(YdQ s _ ev i(eq_trans G Ev))in Dest;injection Dest as<-;split;[|exact Logic.I].
assert(B:i<=80)by(destruct Inside as[<-|[<-|[<-|[]]]];lia).
apply Below;lia. }
rewrite evaluate_eqn in E;cbn[evaluate_body]in E.
destruct(eval s a)as[[[dst]| | ]|]eqn:A in E;try solve[injection E as<- <-;reflexivity].
destruct(eval s e)as[v|]eqn:Val in E;[|injection E as<- <-;reflexivity].
destruct(mem_stores _ _ _ _)as[m|]eqn:Put in E;injection E as<- <-;[|reflexivity].
exact(YEB _ _ _ _ _ _(Sep dst v A Val)Put).
Qed.
End QacF.
Module Q2D.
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
Import QAw.
Open Scope N_scope.
Import QT.
Import FrameIterationWork QeG.
Import Qww Qa7 Qa2 Qa3 QJ.
Import ProtectedGlobal.
Import Qab.
Local Opaque evaluate.
Import QaH.
Import SourceSemantics.
Import QiB Qf5 Qdx Qap.
Import asm.
Import panLang.
Import Parameters.
Import QFM.
Import SourceSemantics Parameters.
Import QHK QyN QZJ QaQ QaN5.
Import asm.
Import QMR.
Import panLang.
Definition Yd6z:=match Yf1 with Seq(If _ p _)_=>p|_=>panLang.Skip end.
Definition Ygq:=match Yf1 with Seq _ p=>p|_=>panLang.Skip end.
Definition Yd70:exp 64:=Cmp asm.NotEqual(Var Local(strlit "da"))(Const(n2w 0)).
Example delegation_tail_shape:Yf1=Seq(If Yd70 Yd6z panLang.Skip)Ygq.
Proof. reflexivity. Qed.
Definition Y5b(p:prog 64):=YmL p||match p with Store a e=>YbRx a e|_=>false end.
Example dispatch_final_check:Yfm Y5b(fun f=>bool_decide(f=strlit "compute_jumpdests"))Ygq=true.
Proof. vm_compute;reflexivity. Qed.
End Q2D.
Module QacG.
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
Import Qef QaX.
Import asm.
Import Qab Qaj Qef QaBh.
Import lemmas.
Import Qbf.
Local Abbreviation has_body:= (Yh guestFn_htab_has).
Local Abbreviation Ybn4:= (Yh guestFn_htab_find_leaf).
Local Opaque evaluate Yi.
Lemma Yd71 {F}:@Y59 F(Yh guestFn_is_warm_address).
Proof. apply(YdJ _(Yb3 3));vm_compute;reflexivity. Qed.
End QacG.
Module Q0d.
Import Base Classical.
Import words alignment.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import Parameters.
Import QT QN QJ Qow QOD QaQ Qha Qef.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import finite_map.
Import panLang.
Import QhA Qkb.
Import SourceSemantics.
Import QzZ QaH Qab Qap QfF.
Local Opaque guestAst.
Import FrameIterationWork Qgk Qab.
Import QaT.
Import alignment.
Import QUk QgM.
Import lemmas.
Import asm.
Import panLang.
Import QbX Qq9 QkI.
Local Opaque guestAst Yi evaluate.
Import QaM Qab QyU Qr7 Qbe.
Definition Yd72:=local_tail YlD.
Definition Yki:=match Yd72 with Seq _ p=>p|_=>Skip end.
Definition Yd73(n:N):prog 64:=Call(Some(None,None))(strlit "charge_gas")[Const(n2w n)].
Definition delegated_warm:=Call(Some(None,None))(strlit "warm_address")[Var Local(strlit "daddr")]:prog 64.
Definition warm_test:exp 64:=Cmp asm.NotEqual(Var Local(strlit "warm"))(Const(n2w 0)).
Example cold_access_shape:YlD=DecCall(strlit "warm")One(strlit "is_warm_address")[Var Local(strlit "daddr")]Yd72/\ Yd72=Seq(If warm_test(Yd73 100)(Seq(Yd73 3000)delegated_warm))Yki.
Proof. split;reflexivity. Qed.
End Q0d.
Module Q3n.
Import Base Classical.
Import words alignment.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import Parameters.
Import QT QN QJ QQ QU Qow QOD QZ QaQ Qha Qef.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import finite_map.
Import panLang.
Import QhA Qkb.
Import SourceSemantics.
Import QzZ QaH Qab Qap QfF.
Local Opaque guestAst.
Import FrameIterationWork Qgk Qab.
Import QaT QaL.
Import alignment.
Import QUk QgM.
Import lemmas.
Import asm.
Import panLang.
Import QbX Qc9.
Local Opaque guestAst Yi evaluate.
Import QaM Qab Qbj Qr7 Qbe QaL.
Import Q0d QaT QaB Qjf Qc9.
Definition warm_mark_args:list(exp 64):=[Yhb 168;Var Local(strlit "addr");Const(n2w 1)].
Definition warm_mark:=Call(Some(None,None))(strlit "htab_set")warm_mark_args.
Import Qdw Qhl Qa9 QcH Qau.
Lemma Yd74 {F}(s t:state 64 F)child tab key:mapped s ->Ya s(strlit "daddr")key ->FLOOKUP(globals s)(strlit "ev")=Some(ValWord child) ->Yan s child 168 tab ->evaluate(delegated_warm,s)=(None,t) ->exists YOk fin rv,Yj YOk=Yj s/\Yj t=Yj fin/\locals t=locals s/\ Ya YOk(strlit "t")tab/\Ya YOk(strlit "key")key/\ Ya YOk(strlit "value")(n2w 1) /\ evaluate(Yh guestFn_htab_set,YOk)=(Some(panSem.Return rv),fin).
Proof.
intros M K Ev(D&Slot)Run.
destruct(Ydh s t None _ _ Run)as(b&ls&sh&ret&z& (vs&Args&Look&_) &Call&Outer&Names).
cbn[extra.OPT_MMAP eval]in Args;rewrite K in Args;injection Args as<-.
assert(Fn:FLOOKUP Yi(strlit "warm_address")=Some([(strlit "addr",One)],(Yh guestFn_warm_address,One)))by(vm_compute;reflexivity).
unfold lookup_code in Look;rewrite(proj1 M),Fn in Look;destruct(_&&_)%bool in Look;[injection Look as<- <- <-|discriminate Look].
lazymatch type of Call with evaluate(_,?st)=_=>set(entry:=st)in*end.
change(evaluate(Seq warm_mark(panLang.Return(Const(n2w 0))),entry)=(Some(panSem.Return ret),z))in Call;destruct(YaG warm_mark _ entry z ret eq_refl Call)as(mid&Write&End).
assert(EndFrame:Yj z=Yj mid).
{ rewrite evaluate_eqn in End;cbn[evaluate_body eval]in End;destruct(_<=?_)in End;injection End as _<-;reflexivity. }
destruct(Ydh entry mid None _ _ Write)as(pc&l&rt&rv&fin& (vals&Read&L&_) &SetCall&Inner&_).
change(extra.OPT_MMAP(eval entry)[Yhb 168;Var Local(strlit "addr");Const(n2w 1)]=Some vals)in Read.
cbn[extra.OPT_MMAP]in Read;rewrite(Yfl entry child 168 tab Ev D Slot)in Read.
change(eval entry(Var Local(strlit "addr")))with(Some(ValWord key))in Read;injection Read as<-.
assert(Fs:FLOOKUP Yi(strlit "htab_set")=Some([(strlit "t",One);(strlit "key",One);(strlit "value",One)],(Yh guestFn_htab_set,One)))by(vm_compute;reflexivity).
unfold lookup_code in L;change(code entry)with(code s)in L;rewrite(proj1 M),Fs in L;destruct(_&&_)%bool in L;[injection L as<- <- <-|discriminate L].
lazymatch type of SetCall with evaluate(_,?st)=_=>set(YOk:=st)in*end.
exists YOk,fin,rv.
split;[reflexivity|split;[now rewrite Outer,EndFrame,Inner|split;[exact Names|]]].
exact(conj eq_refl(conj eq_refl(conj eq_refl SetCall))).
Qed.
Theorem Yd75 {F}(s t:state 64 F)child tab key bs tx msg fence first owns:mapped s ->Ya s(strlit "daddr")key ->FLOOKUP(globals s)(strlit "ev")=Some(ValWord child) ->Yan s child 168 tab ->Yl s msg 152=Word tab ->YaV s bs tx msg fence first owns ->owns bs 80 ->owns tx 72 ->owns fence(w2n first-w2n fence) ->w2n key+20<=dimword 64 -> (forall a,YcI key 20 a ->exists b len,owns b len/\YD b len a) ->evaluate(delegated_warm,s)=(None,t) ->locals t=locals s/\YaV t bs tx msg fence first owns/\ forall b len a,owns b len ->YD b len a ->memory t a=memory s a.
Proof.
intros M K Ev Slot MsgSlot G Bs Tx Fam Fit Q Run.
destruct(Yd74 s t child tab key M K Ev Slot Run)as(YOk&fin&rv&Input&Output&Names&Table&Key&Value&SetCall).
assert(Gs:YaV YOk bs tx msg fence first owns).
{ change(YaV(Yj YOk)bs tx msg fence first owns);rewrite Input;exact G. }
assert(Ms:mapped YOk).
{ change(mapped(Yj YOk));rewrite Input;exact M. }
assert(SlotS:Yl YOk msg 152=Word tab).
{ change(Yl(Yj YOk)msg 152=Word tab);rewrite Input;exact MsgSlot. }
set(row:=Build_record_table 152 20 24 4).
destruct(Yd3j YOk fin bs tx msg fence first owns warm_fields row tab key(n2w 1)rv Bs Tx Fam Gs(or_introl eq_refl)SlotS Ms Table Key Value Fit Q SetCall)as(Group&Keep).
split;[exact Names|split].
- change(YaV(Yj t)bs tx msg fence first owns);rewrite Output;exact Group.
- intros b len a O C;change(memory(Yj t)a=memory(Yj s)a).
rewrite Output,<-Input;exact(Keep b len a O C).
Qed.
End Q3n.
Module QacH.
Import Base Classical.
Import words alignment.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import Parameters.
Import QT QN QJ QQ QU Qow QOD QaQ Qha Qef.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import finite_map.
Import panLang.
Import QhA Qkb.
Import SourceSemantics.
Import QzZ QaH Qab Qap QfF.
Local Opaque guestAst.
Import FrameIterationWork Qgk Qab.
Import QaT.
Import alignment.
Import QUk QgM.
Import lemmas.
Import asm.
Import panLang.
Import QbX.
Local Opaque guestAst Yi evaluate.
Import QaM Qab Q2D QyU Qbj Qr7 Qbe Qeu.
Example delegation_alloc_shape:Yd6z=YBa. Proof. reflexivity. Qed.
Lemma Yd76 {F}(s t:state 64 F)dst:mapped s ->Ya s(strlit "daddr")dst ->w2n dst+20<=dimword 64 ->evaluate(YbfG,s)=(None,t) ->locals t=locals s/\globals t=globals s/\Yeh s t(w2n dst)20.
Proof.
intros M Key Room Run;destruct(Ydh s t None _ _ Run)as(b&ls&rt&ret&z& (vs&Args&Look&_) &Body&Frame&Loc).
cbn[YbfF extra.OPT_MMAP eval]in Args;rewrite Key in Args;destruct(FLOOKUP(locals s)(strlit "da"))as[v|]in Args;[injection Args as<-|discriminate Args].
unfold lookup_code in Look;rewrite(proj1 M),(proj2 scan_code_lookup)in Look;destruct(_&&_)%bool in Look;[injection Look as<- <- <-|discriminate Look].
lazymatch type of Body with evaluate(_,?en)=_=>pose proof(YYC en z dst 20 ret eq_refl eq_refl ltac:(reflexivity)Room Body)as Cells;pose proof(YOW en z _(proj1 M)Body)as Globals end.
split;[exact Loc|split;[change(globals(Yj t)=globals s);rewrite Frame;exact Globals|]].
intros a Away;change(memory(Yj t)a=memory s a);rewrite Frame;exact(Cells a Away).
Qed.
End QacH.
Module QacI.
Import Base Classical.
Import words alignment.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import Parameters.
Import QT QN QJ Qow QOD QaQ Qha Qef.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import finite_map.
Import panLang.
Import QhA Qkb.
Import SourceSemantics.
Import QzZ QaH Qab Qap QfF.
Local Opaque guestAst.
Import FrameIterationWork Qgk Qab.
Import QaT.
Import alignment.
Import QUk QgM.
Import lemmas.
Import asm.
Import panLang.
Import QbX.
Local Opaque guestAst Yi evaluate.
Import QaM Qab Qr7 Qbe.
Import Qmx QoG QvE.
Lemma Yd77 {F} p:evm_error_free YpA p=true ->@YEX F p.
Proof. exact(YBJ YpA(@Yip F)p). Qed.
Import QJn.
Lemma Yd78 {F}(s t:state 64 F)f name arg w body tag err:FLOOKUP(code s)f=Some([(name,One)],(body,One)) ->eval s arg=Some(ValWord w) ->evaluate(Y85 f arg,s)=(Some(Exception tag err),t) ->exists last,evaluate(body,unary_entry s name w)=(Some(Exception tag err),last) /\memory t=memory last.
Proof.
intros Fn A E;rewrite evaluate_eqn in E;cbn[Y85 evaluate_body extra.OPT_MMAP]in E;rewrite A in E;cbn[option.OPTION_BIND Basics.compose]in E.
unfold lookup_code in E;rewrite Fn in E;destruct(_&&_)%bool in E;[|discriminate].
destruct(clock s=?0)in E;[discriminate|];rewrite fix_clock_evaluate in E.
destruct(evaluate(body,_))as[[r|]last]eqn:B;[destruct r|];try discriminate E.
- destruct(negb _)in E;discriminate E.
- injection E as -> -> <-;exists last;split;reflexivity.
Qed.
End QacI.
Module QacJ.
Import Base Classical.
Import words alignment.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import Parameters.
Import QT QN QJ Qow QOD QaQ Qha Qef.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import finite_map.
Import panLang.
Import QhA Qkb.
Import SourceSemantics.
Import QzZ QaH Qab Qap QfF.
Local Opaque guestAst.
Import FrameIterationWork Qgk Qab.
Import QaT.
Import alignment.
Import QUk QgM.
Import lemmas.
Import asm.
Import panLang.
Import QbX.
Local Opaque guestAst Yi evaluate.
Import QaM Qab Q2D Qr7 Qbe.
Import QMR QacI QvE QaMo.
Lemma Yd79 {F} p q(s t:state 64 F)err:code s=Yi ->@YEX F p ->evaluate(Seq p q,s)=(Some(Exception(strlit "EvmErr")err),t) ->exists mid,evaluate(p,s)=(None,mid) /\evaluate(q,mid)=(Some(Exception(strlit "EvmErr")err),t).
Proof.
intros C Safe E;rewrite evaluate_eqn in E;cbn[evaluate_body]in E;rewrite fix_clock_evaluate in E.
destruct(evaluate(p,s))as[[r|]mid]eqn:Run;[injection E as -> <-;exfalso;exact(Safe _ _ _ C Run)|exists mid;auto].
Qed.
Lemma Yd7A {F} root(start s t:state 64 F)err:reached root start Yf1 s ->code s=Yi ->evaluate(Yf1,s)=(Some(Exception(strlit "EvmErr")err),t) ->reached root start Yd6z s/\ evaluate(Yd6z,s)=(Some(Exception(strlit "EvmErr")err),t).
Proof.
intros Site C Run;rewrite delegation_tail_shape in Site,Run.
pose proof(YcNo _ _ s t err C(Yd77 Ygq eq_refl)Run)as Branch.
rewrite evaluate_eqn in Branch;cbn[evaluate_body]in Branch;destruct(eval s Yd70)as[[[w]| |]|]eqn:G;try discriminate Branch.
pose proof(branch_run Yd70 Yd6z panLang.Skip s w G)as B.
destruct(negb _)eqn:Which in Branch,B;[split;[eapply reached_child;[eapply reached_child;[exact Site|apply seq_left_run]|exact B]|exact Branch]|rewrite evaluate_eqn in Branch;discriminate].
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
Import QT QN QJ QQ QU Qow QOD QaQ Qha Qef.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import finite_map.
Import panLang.
Import QhA Qkb Qad Qae.
Import SourceSemantics.
Import QzZ QaH Qab Qap QfF.
Local Opaque guestAst.
Import FrameIterationWork Qgk Qab.
Import QaT Qae.
Import alignment.
Import QUk QgM.
Import lemmas.
Import asm.
Import panLang.
Import QbX Qax.
Local Opaque guestAst Yi evaluate.
Import QaM Qab Q2D QyU QF0 QaZ Qad Qae Qr7 Qbe QacH QacJ QacC QoG QBF QacI Qb3 Qdw.
Definition delegation_outcome(err:option(v 64)):=match err with Some e=>Some(Exception(strlit "EvmErr")e)|None=>None end.
Lemma finished_delegation_bind {F} root(start s t:state 64 F)k sh f args q err:code s=Yi ->@YbOI F f ->reached root start(DecCall k sh f args q)s ->evaluate(DecCall k sh f args q,s)=(delegation_outcome err,t) ->exists vs b ls rt val z last,extra.OPT_MMAP(eval s)args=Some vs/\lookup_code(code s)f vs=Some(b,(ls,rt)) /\ evaluate(b,set_locals ls(dec_clock s))=(Some(panSem.Return val),z) /\reached root start q(set_var k val(set_locals(locals s)z)) /\ evaluate(q,set_var k val(set_locals(locals s)z))=(delegation_outcome err,last) /\Yj t=Yj last.
Proof.
intros C Safe R E;destruct err as[e|].
- destruct(Yd6j _ _ _ _ _ _ _ _ _ _ C Safe R E)as(vs&b&ls&rt&v0&z&last&Args&Look&_&Run&Site&End&Exit).
exists vs,b,ls,rt,v0,z,last;auto 7.
- destruct(YCz _ _ _ _ _ _ _ _ _ R E)as(vs&b&ls&rt&v0&z&last&Args&Look&_&Run&_&Site&End& ->).
exists vs,b,ls,rt,v0,z,last;repeat first[split;[assumption|]|assumption|reflexivity].
Qed.
Definition Yd7B {F}(gate copied:state 64 F)hp stop:=Yn gate hp/\globals copied=globals gate|+(strlit "heap_ptr",ValWord stop) /\Yeh gate copied(w2n hp)20.
Theorem Yd7C {F} (gate after:state 64 F)err bs tx msg fence first owns:mapped gate ->YaV gate bs tx msg fence first owns ->evaluate(Yd6z,gate)=(delegation_outcome err,after) ->exists hp stop copied last,reached Yd6z gate YlD copied/\evaluate(YlD,copied)=(delegation_outcome err,last) /\ Yj after=Yj last/\Ya copied(strlit "daddr")hp/\(aligned 3 hp/\w2n hp+24<=w2n stop/\Yd7B gate copied hp stop) /\ YaV copied bs tx msg fence first(Yai owns hp stop).
Proof.
intros Mg G Run;pose proof(reached_root Yd6z gate)as Visit;rewrite delegation_alloc_shape in Visit,Run;unfold YBa in Visit,Run.
pose proof G as(hp&old&fresh&warm&Ptr&Al&Bound&_).
destruct(finished_delegation_bind _ _ _ _ _ _ _ _ _ err(proj1 Mg)(Yip(strlit "alloc")eq_refl)Visit Run)as(vs&b&ls&rt&val&z&last&Args&Look&Alloc&Site&Body&Exit).
injection Args as<-;unfold lookup_code in Look;rewrite(proj1 Mg),Yey in Look;destruct(_&&_)%bool in Look;[injection Look as<- <- <-|discriminate Look].
lazymatch type of Alloc with evaluate(_,?en)=_=>destruct(Yd8 en z(n2w 24)val(proj1 Mg)eq_refl Alloc)as(p&H&Room&Limit& -> &Mem&Gl)end.
change(Yn gate p)in H;unfold Yn in H;rewrite Ptr in H;injection H as<-.
specialize(Room Bound);change(w2n hp+24<=w2n(Yac hp(n2w 24)))in Room.
lazymatch type of Body with evaluate(_,?st)=_=>set(before:=st)in*end.
assert(Mb:mapped before)by(exact(YI _ _ _ _ Alloc Mg)).
assert(CopyTail:exists copied,evaluate(YbfG,before)=(None,copied) /\evaluate(YlD,copied)=(delegation_outcome err,last)).
{ destruct err as[e|];[exact(Yd79 _ _ _ _ e(proj1 Mb)(Yd77 YbfG eq_refl)Body)|exact(Ya5 _ _ _ _ Body)]. }
destruct CopyTail as(copied&Copy&Tail).
assert(Key:Ya before(strlit "daddr")hp)by(unfold before,Ya;cbn[set_var locals set_locals];rewrite FLOOKUP_UPDATE;reflexivity).
destruct(Yd76 before copied hp Mb Key ltac:(pose proof(w2n_lt(Yac hp(n2w 24)));lia)Copy)as(Names&Globals&Kept).
set(stop:=Yac hp(n2w 24))in*.
assert(BG:globals copied=globals gate|+(strlit "heap_ptr",ValWord stop))by(exact(eq_trans Globals Gl)).
pose proof(evaluate_invariants _ _ _ _ Alloc)as(D1&_&B1&_);pose proof(evaluate_invariants _ _ _ _ Copy)as(D2&_&B2&_).
assert(Obs:Yd7B gate copied hp stop).
{ split;[exact Ptr|split;[exact BG|intros a Away;rewrite(Kept a Away);exact(f_equal(fun m=>m a)Mem)]]. }
exists hp,stop,copied,last;split;[eapply reached_child;[exact Site|apply seq_right_run;exact Copy]|split;[exact Tail|split;[exact Exit|split;[unfold Ya;rewrite Names;exact Key|split;[exact(conj Al(conj Room Obs))|]]]]].
apply(Ycyh gate copied bs tx msg fence first hp stop owns G Ptr).
- unfold Yn;rewrite BG,FLOOKUP_UPDATE;reflexivity.
- unfold stop,Yac;apply aligned_align.
- exact(conj Room Limit).
- rewrite BG,FLOOKUP_UPDATE;reflexivity.
- rewrite BG,FLOOKUP_UPDATE;reflexivity.
- exact(eq_trans D2 D1).
- exact(eq_trans B2 B1).
- intros a Fit;rewrite(Kept a)by(left;exact Fit);exact(f_equal(fun m=>m a)Mem).
Qed.
End QacK.
Module Qm6.
Import Base Classical.
Import words alignment.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import Parameters.
Import QT QN QJ Qow QOD QZ QaQ Qha Qef.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import finite_map.
Import panLang.
Import QhA Qkb Qaa Qae.
Import SourceSemantics.
Import QzZ QaH Qab Qap QfF.
Local Opaque guestAst.
Import FrameIterationWork Qgk Qab.
Import QaT Qae Qaa.
Import alignment.
Import QUk QgM.
Import lemmas.
Import asm.
Import panLang.
Import QbX.
Local Opaque guestAst Yi evaluate.
Import QaM Qab Qae Qr7 Qbe.
Import QaT Qjf.
Definition warm_mark_args:list(exp 64):=[Yhb 168;Var Local(strlit "addr");Const(n2w 1)].
Definition warm_mark:=Call(Some(None,None))(strlit "htab_set")warm_mark_args.
Import Qdw Qhl Qa9 Q3n Qap QacK.
Definition YdH {F}(s:state 64 F)child msg:=exists tab,FLOOKUP(globals s)(strlit "ev")=Some(ValWord child) /\ Yl s child 168=Word tab/\Yl s msg 152=Word tab.
Lemma YNJ {F}(s t:state 64 F)child bs tx msg fence first owns hp stop:YH child ->YaV s bs tx msg fence first owns ->YdH s child msg ->Yd7B s t hp stop ->YdH t child msg.
Proof.
intros Fr(h&old&fresh&warm&H&_&Hi&_&_&_&MsgLo&Top&_) (tab&Ev&Slot&Field) (Ptr&Gl&Copy).
unfold Yn in H;rewrite Ptr in H;injection H as<-.
exists tab;split;[rewrite Gl,FLOOKUP_UPDATE;exact Ev|split];unfold Yl;rewrite Copy;try assumption.
- right;rewrite Yq by(pose proof(proj1(proj2 Fr))as Cap;change(w2n child+280<=2965299200)in Cap;change(dimword 64)with 18446744073709551616;lia);pose proof(proj1 Fr);change(w2n hp<=scratchStart)in Hi;lia.
- left;rewrite Yq by(pose proof(w2n_lt hp);lia);lia.
Qed.
End Qm6.
Module QacL.
Import QDF QaD Qby Qbg QaH QcZ Qaz Qai.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ QaM Qdc Qgi QbU QbB QU ProtectedGlobal.
Open Scope N_scope.
Import Parameters.
Import QQ QY QgW QaX QG.
Import SourceSemantics.
Import Qac Qah QaT QG.
Local Opaque guestAst Yi.
Import lemmas.
Import Qaw QU Qac QhI Qan QaI QaB QbY Qab Qaz Qat QfS Qa9.
Import alignment.
Import QbO Qcx Qic QbX QtT Qd7 Qof QLa Qac8 Q73 QBu QbU Qqs QbB Qgi Qba Qby.
Theorem Yd7D input ctxt s0 k sys fin lower bs pl rows n bo arr ret:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in reached QG.entry_call start(Yh guestFn_process_unchecked_system_transaction)sys ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->lower<=clock fin ->evaluate(Yh guestFn_process_unchecked_system_transaction,sys)=(Some(panSem.Return ret),fin) ->sourceBase<=w2n bs ->FLOOKUP(globals sys)(strlit "bs")=Some(ValWord bs) ->YHZ sys bs pl rows n bo arr ->w2n YG<=w2n bs ->w2n bs+80<=w2n(YE bs) ->exists en mid frame msg te before returned out tx log builder,reached(Yh guestFn_process_unchecked_system_transaction)sys Ycq en/\ evaluate(Ycq,en)=(Some(panSem.Return(ValWord frame)),mid) /\Ya en(strlit "msg")msg/\YhR en msg te/\ (Yaj bs tx/\w2n YG<=w2n bs) /\Ya6 en bs pl rows n bo arr tx log builder/\(exists fence first,Ydg en bs pl rows n bo arr tx log builder msg fence first) /\YgJ en msg bs/\ reached(Yh guestFn_process_unchecked_system_transaction)sys Yec before/\ Ya before(strlit "out")out/\Yj before=Yj returned/\ exists wrapper entry hp stop,reached(Yh guestFn_process_unchecked_system_transaction)sys Yh5 wrapper/\ Yj entry=Yj wrapper/\reached(Yh guestFn_process_unchecked_system_transaction)sys Ybk entry/\ reached Ybk entry Ycq en/\evaluate(Ybk,entry)=(Some(panSem.Return(ValWord out)),returned) /\ Ya6 entry bs pl rows n bo arr tx log builder/\table_heap_frame entry en hp stop.
Proof.
intros D start At U P Cut Run Base Bs Init Floor Lo.
destruct(Yd6c input ctxt s0 k sys fin lower bs pl rows n bo arr ret D At U P Cut Run Base Bs Init Floor Lo)as(wrapper&last&msg&tx&log&builder&Site&Wrap&Exit&Time&Msg&Order&G&fence&first&Warm).
pose proof(Yas _ _ _ _ Site)as Upper;pose proof(evaluate_clock _ _ _ _ Wrap)as End.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YQ guestAst _ s0 D)]).
pose proof(reached_trans _ _ _ _ _ _ At Site)as Root;pose proof(path_mapped _ _ _ _ M Root)as Mw.
destruct(YKb start wrapper msg lower M(Yaa _ _ _ D)Root U P ltac:(lia)Msg)as(ptr&Low&Region&Cell).
destruct(Yd2J input ctxt s0 k wrapper msg lower D Root U P ltac:(lia)Msg)as(te&_&Gap&Sized&Link&Zero).
assert(Empty:YhR wrapper msg te)by(exact(conj Sized(conj Gap(conj Link Zero)))).
pose proof G as(h0&o0&f0&_&_&_&_&_&B0&_).
pose proof(Yd6h input ctxt s0 k wrapper msg lower bs D Root U P ltac:(lia)Msg B0)as Inputs.
pose proof Site as WrapperSite.
rewrite<-(proj1 actual_system_out_bind),(proj2 actual_system_out_bind)in Site,Wrap.
destruct(YMU _ _ _ _ _ _ _ _ _ _ Site Wrap)as(vs&pc&ls&rt&val&returned&post&Args&Look&In&R&Post&Tail&EqF).
cbn[extra.OPT_MMAP eval]in Args;rewrite Msg in Args;injection Args as<-.
pose proof Look as L;unfold lookup_code in Look;rewrite(proj1 Mw),output_wrapper_decl in Look;destruct(_&&_)%bool in Look;[injection Look as<- <- <-|discriminate Look].
destruct(YfI val(Yp1 _ _ _ _ _ _ _ _ _ _ _ _ _ Wrap ltac:(cbn[extra.OPT_MMAP eval];rewrite Msg;reflexivity)L R))as(out& ->).
lazymatch type of R with evaluate(_,?e)=_=>set(entry:=e)in*end.
assert(G0:Ya6 entry bs pl rows n bo arr tx log builder)by exact G.
destruct(Yd6f entry returned msg ptr te bs pl rows n bo arr tx log builder out Mw eq_refl Region Cell Low Empty G0 R)as(en&mid&frame&E&Body&Name&InitMsg&Good&h&stop&Prefix).
assert(WarmE:Ydg en bs pl rows n bo arr tx log builder msg fence first)by(exact(YEs entry en bs pl rows n bo arr tx log builder msg fence first h stop Warm Prefix)).
assert(ArgsEn:YgJ en msg bs)by(exact(Y4C entry en msg bs h stop Inputs Prefix(YRW entry en bs pl rows n bo arr tx log builder msg fence first h stop Warm Prefix))).
rewrite system_tail_shape in Post,Tail.
destruct(YaG panLang.Skip _ _ _ _ eq_refl Tail)as(before&Skip&Rest).
pose proof(reached_child _ _ _ _ _ _ Post(seq_right_run _ _ _ _ Skip))as I.
rewrite evaluate_eqn in Skip;injection Skip as<-.
exists en,mid,frame,msg,te,(set_var(strlit "out")(ValWord out)(set_locals(locals wrapper)returned)),returned,out,tx,log,builder.
split;[exact(reached_trans _ _ _ _ _ _ In E)|split;[exact Body|split;[exact Name|split;[exact InitMsg|split;[exact Order|]]]]].
split;[exact Good|split;[exists fence,first;exact WarmE|split;[exact ArgsEn|split;[exact I|split;[apply YaS|split;[reflexivity|]]]]]].
exists wrapper,entry,h,stop;split;[exact WrapperSite|split;[reflexivity|]].
exact(conj In(conj E(conj R(conj G0 Prefix)))).
Qed.
End QacL.
Module QacM.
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
Import QG QT QN QJ Qaf Qac QQ Qah Qaw QbP QgE Qai QzZ QfF QjY QZ QBz QU Qaa QaH QbX.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import Qap Qgk Qbv Qm6 Qab4 Qj1 Qco.
Theorem Yd7E input ctxt s0 k x ls rt t child lower:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in YC QG.entry_call start(lower+1) ->YB QG.entry_call start(lower+1) ->reached QG.entry_call start root_open x ->QJ.entry_call x(strlit "frame_open")[Var Local(strlit "msg");Const(n2w 0)]Yf3 ls rt ->evaluate(Yf3,set_locals ls(dec_clock x))=(Some(panSem.Return(ValWord child)),t) ->lower<=clock t ->forall msg tab,w2n msg+176<=scratchStart ->Ya x(strlit "msg")msg ->Yl x msg 152=Word tab -> (forall i,i=152 \/i=160 ->w2n(load_table(memory x)msg i)+32<=scratchStart) ->YdH t child msg.
Proof.
intros D start U P Site Enter Run Time msg tab Sized Mx Slot Tabs.
assert(C:code start=Yi)by exact(evaluate_decls_functions _ guestAst s0 D).
assert(M:mapped start)by(split;[exact C|exact(YQ guestAst _ s0 D)]).
assert(B:base_addr start=n2w sourceBase)by exact(Yaa _ _ _ D).
set(en:=set_locals ls(dec_clock x))in*.
assert(Visit:reached QG.entry_call start Yf3 en).
{ eapply reached_child;[exact Site|unfold root_open;apply bound_run with(rt:=rt);exact Enter]. }
assert(Me:=path_mapped _ _ _ _ M Visit).
pose proof(YY6 en t _ Run)as Strict.
pose proof(Y8d start en(lower+1)M B U P Visit ltac:(lia))as Arena.
assert(Binds:Ya en(strlit "kind")(n2w 0) /\exists msg,Ya x(strlit "msg")msg/\Ya en(strlit "msg")msg).
{ destruct Enter as(vs&Args&Lookup&Tick).
cbn[extra.OPT_MMAP eval]in Args;destruct(FLOOKUP(locals x)(strlit "msg"))as[v|]eqn:V in Args;[injection Args as<-|discriminate Args].
unfold lookup_code in Lookup;rewrite(YN _ _ C _ _ Site),Ybqp in Lookup.
destruct(_&&_)%bool eqn:Sh in Lookup;[injection Lookup as L _|discriminate Lookup].
apply andb_true_iff in Sh as(_&S);apply bool_decide_spec in S;inversion S as[|a a' b b' Shape Rest];subst.
destruct(YfI v(eq_sym Shape))as[other ->].
unfold en,Ya;cbn[set_locals locals];split;[vm_compute;reflexivity|exists other;split;[exact V|vm_compute;reflexivity]]. }
destruct Binds as(Kind&m&Arg&Msg);unfold Ya in Arg,Mx;rewrite Mx in Arg;injection Arg as<-.
destruct(Arena)as(hp&fp&sp& (Hp&Fp&Sp) &Lo&Hi&Floor&Order&Top&Ah&Af&As_).
pose proof(Ye8 input ctxt s0 k QG.entry_call Yf3 en(strlit "evm_empty")D Visit ltac:(cbn;auto))as Empty.
pose proof(Ye8 input ctxt s0 k QG.entry_call Yf3 en(strlit "cur_cont")D Visit ltac:(cbn;auto))as Cur.
destruct(Ye8 input ctxt s0 k QG.entry_call Yf3 en(strlit "ev")D Visit ltac:(cbn;auto))as(parent&Ev).
assert(Gap:w2n msg+176<=w2n fp)by lia.
assert(Room:w2n msg+176<=dimword 64)by(pose proof(w2n_lt fp);lia).
set(len:=load_table(memory en)msg 120);pose proof(Ybx en msg 120)as L.
pose proof(YH7 en t parent msg fp sp len _ Me Ev Msg Fp Sp Order(or_introl Gap)Room L Run)as Fit.
destruct(Yd3z input ctxt s0 k en t msg(n2w 0) (ValWord child)hp fp sp D Visit Kind Msg(conj Hp(conj Fp Sp)) (conj Lo(conj Hi(conj Floor(conj Order(conj Top(conj Ah(conj Af As_)))))))Sized Room Fit Tabs Run)as(ch& [= <-] &Global& (Addr&_) &_).
destruct(YXu en t parent(n2w 0)msg hp fp sp _ Me Empty(conj Hp(conj Fp Sp)) (conj Lo(conj Hi(conj Floor(conj Order(conj Top(conj Ah(conj Af As_))))))) (or_introl Gap)Room Fit Ev Cur Kind Msg Run)as(_&Keep&_).
exists tab;split;[exact Global|split].
- pose proof(Ybx t child 168)as Word;rewrite Addr in Word;unfold load_table in Word;change(Yl en msg 152=panSem.Word tab)in Slot;unfold Yl in Slot;rewrite Slot in Word;exact Word.
- unfold Yl;rewrite Keep;[exact Slot|rewrite Yq by lia;lia].
Qed.
End QacM.
Module QacN.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ QaM Qdc ProtectedGlobal.
Open Scope N_scope.
Import Parameters.
Import QaX.
Import SourceSemantics.
Import QaT.
Local Opaque guestAst Yi.
Import lemmas.
Import QZ QhI QbY Qab Qat QfS QbV Qa9.
Import alignment.
Import QbE Qat Qa9 Qdw Qhl QaD.
Lemma Yd7F {F}(s:state 64 F)bs tx msg fence first owns:YaV s bs tx msg fence first owns ->forall i,i=152 \/i=160 ->exists tab,Yl s msg i=Word tab/\w2n tab+88<=scratchStart.
Proof.
intros(hp&old&fresh&warm&H&Al&Hi&_&_&_&_&_&_&_&_&_&Warm&Group&_)i I.
assert(Row:exists row,List.In row message_access_rows/\record_offset row=i)by(destruct I as[->| ->];[exists(Build_record_table 152 20 24 4);split;[now left|reflexivity]|exists(Build_record_table 160 52 56 4);split;[right;now left|reflexivity]]).
destruct Row as(row&R& <-);destruct(Ybv _ _ _ _ _ Warm R)as(pre&item&post&Eq& ((Dom&Field) &_)).
assert(Member:List.In item((old++fresh)++warm))by(apply in_or_app;right;rewrite Eq;apply in_elt).
pose proof(Ydw s hp item(Yo item)88(proj1(proj1 Group item Member))ltac:(left;auto))as(_&Fit).
exists(Yo item);split;[exact Field|change(w2n hp<=scratchStart)in Hi;lia].
Qed.
End QacN.
Module Q7e.
Import Qby Qae QPY.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import asm.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QU Qf0 QgI Qa7 QZ.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QnL Qak QbB QfX QY QaM QQ QaH QJ QgM.
Local Opaque Ybk Yd9 Ylp evaluate Yi guestAst.
Import QbX Qap QcZ QBz QdR Qkd Qaf Qgk Qez QY Qah Qai QaH QgE QfF Qab.
Import Parameters SourceSemantics.
Local Opaque Yi guestAst evaluate.
Import Qof QyH QaX QZ Qcx QMq Qa4 Qac.
Definition opening_group_key(k:mlstring):=tail_key_check k 4[seq_second;seq_second;declaration_tail;declaration_tail]Ycq&&call_global_check k(preserves_key k 10)Yf3.
Example opening_group_keys:forallb opening_group_key(map strlit["bs";"ts";"heap_ptr"])=true.
Proof. vm_compute;reflexivity. Qed.
Import Qbv QacM Qm6 QacN QaD.
Lemma Yd7G input ctxt s0 k lower s t frame msg te bs pl rows n bo arr tx log builder:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in YC QG.entry_call start(lower+1) ->YB QG.entry_call start(lower+1) ->reached QG.entry_call start Ycq s ->Ya s(strlit "msg")msg ->YhR s msg te ->Ya6 s bs pl rows n bo arr tx log builder ->evaluate(Ycq,s)=(Some(panSem.Return(ValWord frame)),t) ->lower<=clock t ->exists after last,reached Ycq s YaA after/\evaluate(YaA,after)=(Some(panSem.Return(ValWord frame)),last) /\ (Ya after(strlit "child")frame/\Ya after(strlit "msg")msg) /\opened_child_layout after frame/\Ynz after frame/\ Yl after frame 112=panSem.Word msg/\YhR after msg te/\Ya6 after bs pl rows n bo arr tx log builder/\exists hp,table_heap_frame s after hp hp/\forall fence first,Ydg s bs pl rows n bo arr tx log builder msg fence first ->YdH after frame msg.
Proof.
intros D start Prior Saved Site Msg Fields G Run Time;rename frame into child.
assert(C:code start=Yi)by exact(evaluate_decls_functions _ guestAst s0 D).
destruct(Yhh _ _ _ _ process_open_site _ _ _ _ _(reached_root Ycq s)Run)as(b&z&Path&At&_&E).
destruct(YsJ _ _ _ _ _ Path _ _ E)as(post&Same&Data);rewrite Run in Same;injection Same as<-.
destruct(Yz3 _ _ _ _ _ _ _ _ _ _ At E)as(vs&pc&ls&sh&v&mid&last&A&L&Reach&Body&TailSite&Exec).
pose proof(reached_trans _ _ _ _ _ _ Site At)as Root;pose proof(YN _ _ C _ _ Root)as Cb;pose proof(Yal _ _ _ _ _ _ _ _ _ Cb Ybqp L)as ->.
destruct(YfI v(Yp1 _ _ _ _ _ _ _ _ _ _ _ _ _ E A L Body))as(rv& ->).
lazymatch type of Exec with evaluate(_,?st)=_=>set(after:=st)in*end.
assert(Ptr:Ya after(strlit "child")rv)by(unfold after,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity).
pose proof(YbQs 12(strlit "child")_(proj2 child_return_checks)after last _ rv Ptr Exec)as Value;injection Value as<-.
assert(Tick:clock b<>0)by(pose proof(Y2h _ _ _ _ _ _ _ _ E);lia).
assert(Enter:QJ.entry_call b(strlit "frame_open")[Var Local(strlit "msg");Const(n2w 0)]Yf3 ls sh)by(exists vs;auto).
pose proof(f_equal fst Data:memory t=memory z)as Exit;rewrite(YbSM _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ E A L Body Exec)in Exit.
pose proof(evaluate_clock _ _ _ _ Exec)as Tm.
pose proof(YDr _ _ _ _ TailSite)as Clock;rewrite Run,Exec in Clock;cbn[snd]in Clock;assert(Tl:lower<=clock last)by lia.
destruct(Y3K input ctxt s0 k b ls sh mid child lower D Prior Saved Root Enter Body ltac:(unfold after in Tm;exact(N.le_trans _ _ _ Tl Tm)))as(Packet&Layout).
destruct(Yd2I s b msg Path Msg)as(Bm&Mem).
assert(Fb:YhR b msg te)by(unfold YhR,Yl in*;now rewrite Mem).
destruct(Yd2G input ctxt s0 k b ls sh mid child lower D Prior Saved Root Enter Body ltac:(unfold after in Tm;exact(N.le_trans _ _ _ Tl Tm))msg te Bm Fb)as(Link&Env&Heap).
assert(M:mapped start)by(split;[exact C|exact(YQ guestAst _ s0 D)]).
pose proof(Y9w _ _ _ _ _ Path)as Steps;change(follows_route[seq_second;seq_second;declaration_tail;declaration_tail]Ycq s root_open b)in Steps.
assert(Keys:forall key,List.In key(map strlit["bs";"ts";"heap_ptr"]) ->FLOOKUP(globals after)key=FLOOKUP(globals s)key).
{ intros key I;pose proof opening_group_keys as Checks;rewrite forallb_forall in Checks;specialize(Checks key I);unfold opening_group_key in Checks;apply Bool.andb_true_iff in Checks as[Prefix Open].
change(FLOOKUP(globals mid)key=FLOOKUP(globals s)key);rewrite(YbU key _(YbM key 10)Yf3 Open(set_locals ls(dec_clock b))mid _ Cb Body).
exact(YKc _ _ _ _ _ _ _(YN _ _ C _ _ Site)Prefix Steps). }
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
split;[exact(Y92 s after bs pl rows n bo arr tx log builder hp hp G Fr)|exists hp;split;[exact Fr|]].
intros fence first Warm;set(owns:=YS bs pl rows n bo arr tx log builder fence first).
pose proof(Yd7F s bs tx msg fence first owns Warm)as Handles.
destruct(Handles 152(or_introl eq_refl))as(tab&Addr&FitTab).
assert(Tabs:forall i,i=152 \/i=160 ->w2n(load_table(memory b)msg i)+32<=scratchStart).
{ intros i I;destruct(Handles i I)as(q&Slot&Fit);unfold load_table;rewrite Mem;unfold Yl in Slot;rewrite Slot;change(w2n q+32<=scratchStart);lia. }
assert(Slot:Yl b msg 152=Word tab)by(unfold Yl;rewrite Mem;exact Addr).
exact(Yd7E input ctxt s0 k b ls sh mid child lower D Prior Saved Root Enter Body ltac:(unfold after in Tm;exact(N.le_trans _ _ _ Tl Tm))msg tab(proj1 Fb)Bm Slot Tabs).
Qed.
End Q7e.
Module QyW.
Import Qbg.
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
Import QAw.
Open Scope N_scope.
Import QZ QN QT QU.
Import FrameIterationWork QeG.
Import Qww Qc9 Qa7 Qa2 Qa3 QJ.
Import ProtectedGlobal.
Import Qab.
Local Opaque evaluate.
Import QaH.
Import SourceSemantics.
Import QiB Qdx Qap Qdg.
Import asm.
Import panLang.
Import Qig.
Import Parameters.
Import QY.
Import SourceSemantics Parameters.
Import QPj QTP.
Import QCX QaEp QacD Ql4.
Lemma YSN {F} raised(en t:state 64 F)ev msg te rv:code en=Yi ->FLOOKUP(globals en)(strlit "ev")=Some(ValWord ev) ->memaddrs en(ev+n2w 112)%w ->Yl en ev 112=panSem.Word msg ->Yl en msg 8=panSem.Word te ->Yl en te 152=panSem.Word(n2w 0) ->evaluate(Ya4,en)=(YdZ raised rv,t) ->exists st fin v,reached Ya4 en YaN st/\Yj st=Yj en/\ evaluate(YaN,st)=(YdZ raised v,fin) /\Yj t=Yj fin.
Proof.
intros C Ev Dom Msg Env Zero Run;rewrite depth_message_origin,Y6D in Run.
assert(Site:reached Ya4 en YbpP en).
{ rewrite depth_message_origin;eapply reached_child;[apply reached_root|apply seq_right_run;rewrite evaluate_eqn;reflexivity]. }
unfold YbpP in Run.
destruct(Yd6l _ _ _ _ _ _ _ _ Run)as(v&u&Read&Tail& ->).
rewrite(Yfl en ev 112 msg Ev Dom Msg)in Read;injection Read as<-.
set(ms:=set_var(strlit "msg")(ValWord msg)en)in*.
assert(M:Ya ms(strlit "msg")msg)by(unfold ms;apply YaS).
assert(Here:reached Ya4 en YbpO ms).
{ eapply reached_child;[exact Site|unfold YbpP;apply dec_run;[apply(Yfl en ev 112 msg Ev Dom Msg)|reflexivity]]. }
rewrite depth_environment_shape in Tail,Here.
destruct(Yd6l _ _ _ _ _ _ _ _ Tail)as(v&z&Rd&R& ->).
pose proof Rd as Raw;unfold YjY in Rd;cbn[eval]in Rd;rewrite(Ybj ms _ _(n2w 8)M)in Rd;cbn[ValWord mem_load mem_load_f is_wf_shape]in Rd;destruct(classical_dec _)in Rd;[|discriminate Rd].
change(memory ms(msg+n2w 8)%w)with(Yl en msg 8)in Rd;rewrite Env in Rd;injection Rd as<-.
set(ts:=set_var(strlit "te")(ValWord te)ms)in*.
assert(A:reached Ya4 en(Seq depth_authorizations Yd2P)ts).
{ eapply reached_child;[exact Here|apply dec_run;[exact Raw|reflexivity]]. }
rewrite authorization_shape in A,R.
assert(Z:forall w,eval ts Yd2L=Some(ValWord w) ->w=n2w 0)by(intros w Test;apply(Yd2N ts te w);[unfold ts;apply YaS|exact Zero|exact Test]).
pose proof(Yd6n raised _ _ _ _ _ _ _ _ A Z R)as S.
pose proof(Yd6m raised _ _ _ _ _ _ Z R)as Y.
change(evaluate(Seq Skip(Seq Yd6o Yd6p),ts)=(YdZ raised rv,z))in Y;rewrite Y6D in Y.
assert(B:reached Ya4 en(Seq Yd6o Yd6p)ts).
{ eapply reached_child;[exact S|apply seq_right_run;rewrite evaluate_eqn;reflexivity]. }
destruct(Yd6r raised ts z rv C Y)as(entry&fin&val&Visit&Frame&Exec&Exit).
exists entry,fin,val;split;[exact(reached_trans _ _ _ _ _ _ B Visit)|exact(conj Frame(conj Exec Exit))].
Qed.
End QyW.
Module Q7f.
Import Base Classical.
Import words alignment.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import Parameters.
Import QT QN QJ QbB QU Qow QOD QZ QaQ Qha Qef.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import finite_map.
Import panLang.
Import QhA Qkb.
Import SourceSemantics.
Import QzZ QaH Qab Qap QfF.
Local Opaque guestAst.
Import FrameIterationWork Qgk Qab Qig.
Import QaT QaL.
Import alignment.
Import QUk QUr Qig QgM.
Import lemmas.
Import asm.
Import panLang.
Import Qaau QbX Qak Qc9 QOm.
Local Opaque guestAst Yi evaluate.
Import QoG Ql4 QBF.
Lemma YGW {F} raised root(start s t:state 64 F)bind sh fn key tail callee psh val ret:code s=Yi ->@YbOI F fn ->reached root start(DecCall bind sh fn[Var Local key]tail)s ->FLOOKUP(code s)fn=Some([(strlit "addr",One)],(callee,psh)) ->Ya s key val ->evaluate(DecCall bind sh fn[Var Local key]tail,s)=(YdZ raised ret,t) ->exists en fin v post last,reached root start callee en/\Ya en(strlit "addr")val/\Yj en=Yj s/\evaluate(callee,en)=(Some(panSem.Return v),fin) /\reached root start tail post/\evaluate(tail,post)=(YdZ raised ret,last) /\Yj post=Yj fin/\Yj t=Yj last/\FLOOKUP(locals post)bind=Some v/\forall other,other<>bind ->FLOOKUP(locals post)other=FLOOKUP(locals s)other.
Proof.
intros Cs Safe At Decl K Run;destruct(Yd6k raised _ _ _ _ _ _ _ _ _ _ Cs Safe At Run)as(vs&p&ls&rt&v&z&u&Args&Lookup&Enter&Body&Post&Tail&Final).
cbn[extra.OPT_MMAP eval]in Args;unfold Ya in K;rewrite K in Args;injection Args as<-.
unfold lookup_code in Lookup;rewrite Decl in Lookup;destruct(_&&_)%bool in Lookup;[injection Lookup as<- <- <-|discriminate Lookup].
lazymatch type of Body with evaluate(_,?st)=_=>lazymatch type of Tail with evaluate(_,?post)=_=>exists st,z,v,post,u end end;split;[exact Enter|split;[reflexivity|split;[reflexivity|split;[exact Body|split;[exact Post|split;[exact Tail|split;[reflexivity|split;[exact Final|split;[cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide _);congruence|intros other Diff;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide _);congruence]]]]]]]]].
Qed.
Theorem YGA {F} raised root(start en t:state 64 F)child msg ret:reached root start YaN en ->code en=Yi ->FLOOKUP(globals en)(strlit "ev")=Some(ValWord child) ->Yan en child 112 msg ->Yd2b en msg ->evaluate(YaN,en)=(YdZ raised ret,t) ->exists st last recipient,reached root start YIF st/\Yj st=Yj en/\Ya st(strlit "recipient")recipient/\ Yl en msg 24=panSem.Word recipient/\Ya st(strlit "msg")msg/\Yj t=Yj last/\evaluate(YIF,st)=(YdZ raised ret,last).
Proof.
intros At C Ev(D&Cell)Inputs Run.
rewrite dispatch_reads_message in Run,At;destruct(Yd6l raised _ _ _ _ _ _ _ Run)as(val&last&Read&Tail&Exit1).
pose proof Read as Rmsg.
rewrite(Yfl en child 112 msg Ev D Cell)in Read;injection Read as<-.
set(s:=set_var(strlit "msg")(ValWord msg)en)in*.
assert(M:Ya s(strlit "msg")msg)by(unfold s,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity).
assert(Hit:reached root start YbRk s)by(eapply reached_child;[exact At|apply dec_run;[exact Rmsg|reflexivity]]).
rewrite recipient_prefix in Tail,Hit.
pose proof(Yd6n raised root start s last _ _ _ ret Hit(fun w=>Yd2m s msg w M Inputs)Tail)as Decl.
pose proof(Yd6m raised s last YOi create_arm _ ret(fun w=>Yd2m s msg w M Inputs)Tail)as Past.
destruct(Yd6l raised _ _ _ _ _ _ _ Past)as(v&last2&Read2&Next&Exit2).
destruct(proj1 Inputs)as(ptr&_&Target&Rec).
assert(Value:v=ValWord ptr).
{ unfold Yd2p in Read2;cbn[eval]in Read2;rewrite(Ybj s _ _ _ M)in Read2.
cbn[ValWord mem_load mem_load_f is_wf_shape]in Read2;lazymatch type of Read2 with context[classical_dec ?X]=>destruct(classical_dec X)in Read2 end;[|discriminate Read2].
change(memory s(msg+n2w 32)%w=panSem.Word ptr)in Rec;rewrite Rec in Read2;now injection Read2. }
subst v.
set(u:=set_var(strlit "recipient")(ValWord ptr)s)in*.
assert(Mu:Ya u(strlit "msg")msg)by(unfold u,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact M).
assert(Bind:reached root start(DecCall(strlit "vz")One(strlit "u256_is_zero")[Yd2l](Seq(If Yd2r Yd2q Skip)YIF))u)by(eapply reached_child;[exact Decl|apply dec_run;[exact Read2|reflexivity]]).
destruct(Yd6k raised _ _ _ _ _ _ _ _ _ _(C:code u=Yi) (Yip(strlit "u256_is_zero")eq_refl)Bind Next)as(vs&pc&ls&rt&vz&z&last3&Args&Look&_&Call&Post&End&Exit3).
assert(Cu:code u=Yi)by exact C.
pose proof(Yd2o u z msg pc ls rt vs vz Cu Mu Inputs Args ltac:(rewrite<-Cu;exact Look)Call)as ->.
pose proof(Yal _ _ _ _ _ _ _ _ _ Cu YaJX Look)as ->.
pose proof(YCM(fun x:state 64 F=>x)(fun _=>false)ltac:(intros f H;discriminate H) (Yh guestFn_u256_is_zero)eq_refl(set_locals ls(dec_clock u))z _ Cu Call)as Fr.
lazymatch type of End with evaluate(_,?post)=_=>exists post,last3,ptr end.
split;[eapply Yd6n;[exact Post| |exact End];intros w V;unfold Yd2r in V;cbn[eval set_var set_locals locals]in V;rewrite FLOOKUP_UPDATE in V;now injection V|].
split;[exact Fr|split;[unfold u,Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;reflexivity|split;[exact Target|]]].
split;[unfold Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact Mu|split;[rewrite Exit1;change(Yj last=Yj last3);rewrite Exit2;exact Exit3|]].
eapply Yd6m;[|exact End];intros w V;unfold Yd2r in V;cbn[eval set_var set_locals locals]in V;rewrite FLOOKUP_UPDATE in V;now injection V.
Qed.
End Q7f.
Module QZi.
Import Qas QbO Qab6 QaD Qai.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ Qaf QaM Qag Qdc ProtectedGlobal.
Open Scope N_scope.
Import Parameters.
Import QQ QY QgW QaX QG Qae Qaq.
Import SourceSemantics.
Import Qah QaT QG.
Local Opaque guestAst Yi.
Import lemmas.
Import Qaw QhI Qan Qcw Qag QbY Qab Qat QfS Qa9.
Import alignment.
Import QbO QhX QmK QhB Qaq Qci Qex Qcw QhW Qh9 Qc7 QmA.
Import alignment.
Import Qdw.
Theorem Yd7H input ctxt s0 k sys en last lower bs pl rows n bo arr tx log builder msg fence first(owns:word 64->N->Prop)(Cover:forall b l,YS bs pl rows n bo arr tx log builder fence first b l ->owns b l)rv:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in reached QG.entry_call start(Yh guestFn_process_unchecked_system_transaction)sys ->reached(Yh guestFn_process_unchecked_system_transaction)sys after_block_read en ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->YaV en bs tx msg fence first owns ->w2n YG<=w2n bs ->evaluate(after_block_read,en)=(Some(panSem.Return rv),last) ->lower<=clock last ->YaV last bs tx msg fence first owns.
Proof.
intros D start Sys Site U P G Floor Run Time;pose proof(reached_trans _ _ _ _ _ _ Sys Site)as At.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YQ guestAst _ s0 D)]).
pose proof(Yaa _ _ _ D)as Base;pose proof(YN _ _(proj1 M)_ _ At)as C.
pose proof G as(hp&old&fresh&warm&Hp&Al&Hi&BsFit&TxFit&F0&F1&F2&Bs&Ts&Block&Tx&Warm&Gr&Unique&Bounds).
destruct(Ycvk input ctxt s0 k sys after_block_read en D Sys Site)as(owner&nib&B&Nib&Nlo);rewrite Bs in B;injection B as<-.
assert(Old:forall x,w2n bs<=w2n x ->w2n x+8<=w2n hp ->memory last x=memory en x).
{ intros x L H;apply(YkW en last x rv C);[|exact Run].
apply(initialized_witness_word input ctxt s0 k en last hp nib x lower rv D At Hp Hi H Nib);try assumption;lia. }
destruct(Yie after_block_read en last(w2n hp)rv C eq_refl eq_refl eq_refl(ex_intro _ hp(conj Hp(conj(N.le_refl _)Hi)))Run)as(next&H&Span).
assert(Range:YgZ en).
{ exists hp;split;[exact Hp|unfold Yt2;change(w2n hp<=scratchStart)in Hi;assert(sourceBase<=w2n YG)by(vm_compute;discriminate);split;[lia|exact(conj Hi Al)]]. }
destruct(YxZ QG.entry_call start 0(proj1 M)Base(Yxd start M Base)(after_block_read,en)At eq_refl _ _ Run Logic.I(N.le_0_l _)Range)as(other&Ptr&_&_&Align).
unfold Yn in H;rewrite H in Ptr;injection Ptr as<-.
destruct(evaluate_invariants _ _ _ _ Run)as(Dom&_&Byte&_).
assert(Gl:Y6N en last).
{ intros g In;pose proof witness_withdrawal_globals as All;rewrite forallb_forall in All;specialize(All g In);apply andb_true_iff in All as(OK&Check);exact(Yao _ _ OK(_,en)C Check _ _ Run). }
assert(BaseBs:88<=w2n bs)by(exact(proj1(Bounds bs 80(Cover _ _(or_introl(or_introl(or_introl(conj eq_refl eq_refl)))))))).
apply(Yd48 en last bs pl rows n bo arr tx log builder msg fence first owns Cover hp next(n2w 88) (w2n bs-88) (n2w 88) (w2n bs+80-88)G Hp H Align Span);try assumption.
- apply Gl;unfold Yys;cbn[List.map List.In];tauto.
- apply Gl;unfold Yys;cbn[List.map List.In];tauto.
- apply Cover;left;left;unfold YbE;right;right;right;right;right;auto.
- apply N.le_refl.
- change(w2n(n2w 88:word 64))with 88;lia.
- left;change(w2n(n2w 88:word 64))with 88;lia.
- left;change(w2n(n2w 88:word 64))with 88;lia.
- left;change(w2n(n2w 88:word 64))with 88;lia.
- intros a Low End Away;change(w2n(n2w 88:word 64))with 88 in Away;apply Old;lia.
Qed.
End QZi.
Module Q7N.
Import QR2 QZi QaD QaU Qai.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ QaM Qdc QU ProtectedGlobal.
Open Scope N_scope.
Import Parameters.
Import QQ QY QgW Qhy QaX QG.
Import SourceSemantics.
Import Qac Qah QaT QG.
Local Opaque guestAst Yi.
Import lemmas.
Import QU Qac QhI Qan QbY Qab Qat QfS Qa9 QcH Qau.
Import alignment.
Import Qc7.
Import alignment.
Import Qkt Qdw.
Theorem Yd7I input ctxt s0 k sys st last lower bs pl rows n bo arr tx log builder msg fence first(owns:word 64->N->Prop)(Cover:forall b l,YS bs pl rows n bo arr tx log builder fence first b l ->owns b l)target rv:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in reached QG.entry_call start(Yh guestFn_process_unchecked_system_transaction)sys ->reached(Yh guestFn_process_unchecked_system_transaction)sys block_lookup_tail st ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->YaV st bs tx msg fence first owns ->w2n YG<=w2n bs ->Ya st(strlit "addr")target ->w2n target+20<=dimword 64 -> (forall a,YcI target 20 a ->exists b len,owns b len/\YD b len a) ->evaluate(block_lookup_tail,st)=(Some(panSem.Return rv),last) ->lower<=clock(snd(evaluate(Yh guestFn_process_unchecked_system_transaction,sys))) ->YaV last bs tx msg fence first owns.
Proof.
intros D start Sys Site U P G Floor Addr Fit Query Run Time.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YQ guestAst _ s0 D)]).
pose proof(path_mapped _ _ _ _ M(reached_trans _ _ _ _ _ _ Sys Site))as Ms.
destruct(YqK _ _ st last target rv Site(proj1 Ms)Addr Run)as[Eq|(en&fin&before&done_&v&AtMark&Entry&Key&Mark&Next&_&AtW&Read&Exit)].
- change(YaV(Yj last)bs tx msg fence first owns);rewrite Eq;exact G.
- assert(MarkG:YaV en bs tx msg fence first owns)by(change(YaV(Yj en)bs tx msg fence first owns);rewrite Entry;exact G).
assert(Me:mapped en)by(change(mapped(Yj en));rewrite Entry;exact Ms).
destruct(Yd47 en fin bs pl rows n bo arr tx log builder msg fence first owns Cover target v Me MarkG Fit Query Key Mark)as(Fin&Kept).
assert(Gw:YaV before bs tx msg fence first owns)by(change(YaV(Yj before)bs tx msg fence first owns);rewrite Next;exact Fin).
pose proof(YaP _ _ _ _ AtW)as End;rewrite Read in End;cbn[snd]in End.
pose proof(Yd7H input ctxt s0 k sys before done_ lower bs pl rows n bo arr tx log builder msg fence first owns Cover rv D Sys AtW U P Gw Floor Read ltac:(lia))as Gt.
change(YaV(Yj last)bs tx msg fence first owns);rewrite Exit;exact Gt.
Qed.
End Q7N.
Module QW5.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import QN QT QJ QQ QeO QaT Qad Qab QU Qau.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QiP QhA.
Import lemmas.
Import QaB Qax.
Import panLang.
Import Parameters.
Import alignment.
Import QaX.
Local Abbreviation code_row:=(Build_record_table 40 52 56 8).
Import QfM Qau Qbg Qak Q7M QP8 Qbf Qaj Qac Qeu QcZ QbX.
Local Abbreviation getcode:=(Yh guestFn_get_code).
Import QQJ Qnb Qbe QaYg QT0 Qac6 Qaz QaD Qba Qdw QR2 Qau.
Definition message_external_word(msg a:word 64):=YD msg 176 a \/w2n Yy<=w2n a.
Lemma message_external_region {F}(s:state 64 F)bs tx msg fence first owns a:YaV s bs tx msg fence first owns ->owns fence(w2n first-w2n fence) ->message_external_word msg a ->YJQ owns a/\w2n tx<=w2n a.
Proof.
intros(hp&old&fresh&warm&H&Al&Hi&Bf&Tf&Mf&Top&First&_)Reg[Cell|High].
- destruct Cell as(L&E);split;[left;exists fence,(w2n first-w2n fence);split;[exact Reg|split;lia]|lia].
- split;[now right|lia].
Qed.
Theorem Yd7J {F}(s t:state 64 F)bs pl rows n bo arr tx log builder msg fence first(owns:word 64->N->Prop)(Cover:forall b l,YS bs pl rows n bo arr tx log builder fence first b l ->owns b l)ret:let buf:=YE bs in mapped s ->YaV s bs tx msg fence first owns ->FLOOKUP(globals s)(strlit "sk_buf")=Some(ValWord buf) ->w2n bs+80<=w2n buf ->w2n buf+64<=w2n tx ->evaluate(getcode,s)=(Some(panSem.Return ret),t) ->YaV t bs tx msg fence first owns/\forall a,message_external_word msg a ->memory t a=memory s a.
Proof.
intros buf M G Buf Lo Floor Run.
pose proof(proj1(evaluate_invariants _ _ _ _ Run))as Dom.
pose proof(proj1(proj2(proj2(evaluate_invariants _ _ _ _ Run))))as Byte.
destruct(YP0 _(Yb3 8)_ _ _(proj1 get_code_read_prefix)s t ret(proj1 M)Run)as[Data|(en&last&At&Body&Before&Final)].
- split;[|intros;now rewrite(f_equal fst Data:memory t=memory s)].
exact(Yd4A s t bs pl rows n bo arr tx log builder msg fence first owns Cover G Data Dom Byte).
- pose proof(path_mapped _ _ _ _ M At)as Me.
assert(De:memaddrs en=memaddrs s)by(rewrite(proj2 Me);exact(eq_sym(proj2 M))).
assert(Be:be en=be s).
{ clear -At;induction At;[reflexivity|];rewrite<-IHAt;destruct H;try reflexivity;try match goal with E:evaluate(_,_) = (_,_) |- _=>exact(proj1(proj2(proj2(evaluate_invariants _ _ _ _ E))))end. }
pose proof(Yd4A s en bs pl rows n bo arr tx log builder msg fence first owns Cover G Before De Be)as Ge0.
rewrite(proj1 code_insert_suffix)in Body.
destruct(Ybd _ _ _ _ _ _ _ _ Body)as(vs&b&ls&rt&val&z&last' &A&L&Make&Tail&Close).
destruct(YfI val(Yp1 _ _ _ _ _ _ _ _ _ _ _ _ _ Body A L Make))as[key ->].
assert(Fn:FLOOKUP Yi(strlit "sk_make")=Some([(strlit "addr",One);(strlit "key",One)],(Yh guestFn_sk_make,One)))by(vm_compute;reflexivity).
pose proof(Yal _ _ _ _ _ _ _ _ _(proj1 Me)Fn L)as ->.
pose proof(f_equal snd Before:globals en=globals s)as Ge.
lazymatch type of Make with evaluate(_,?entry)=_=>assert(Sk:FLOOKUP(globals entry)(strlit "sk_buf")=Some(ValWord buf))by(change(FLOOKUP(globals en)(strlit "sk_buf")=Some(ValWord buf));rewrite Ge;exact Buf);pose proof(YQ6 entry z buf(ValWord key)(proj1 Me)Sk ltac:(pose proof(w2n_lt tx);lia)Make)as Id;assert(EqualKey:key=buf)by(now injection Id);destruct(YjU entry z buf(ValWord key)(proj1 Me)Sk ltac:(pose proof(w2n_lt tx);lia)Make)as(Gz&Around);pose proof(Yd49 entry z bs pl rows n bo arr tx log builder msg fence first owns Cover Ge0(conj Lo Floor)Gz(proj1(evaluate_invariants _ _ _ _ Make)) (proj1(proj2(proj2(evaluate_invariants _ _ _ _ Make))))Around)as Gz0 end.
lazymatch type of Tail with evaluate(_,?bound)=_=>set(u:=bound)in*end.
destruct(YaG(Yep 40 "k")_ _ _ _ eq_refl Tail)as(mid&Write&Last).
assert(Mu:mapped u)by exact(YI _ _ _ _ Make Me).
assert(Key:Ya u(strlit "k")buf)by(rewrite<-EqualKey;unfold u;apply YaS).
destruct(Yd4B u mid bs pl rows n bo arr tx log builder msg fence first owns Cover Mu Gz0 ltac:(change(w2n buf+64<=dimword 64);pose proof(w2n_lt tx);lia)Key Write)as(Gm&Wm).
pose proof(YI _ _ _ _ Write Mu)as Mm;pose proof(YI _ _ _ _ Run M)as Mt.
pose proof(YdJ _(Yb3 8)YJD(proj2 code_insert_suffix)_ _ _(proj1 Mm)Last)as LastData.
assert(All:Yx t=Yx mid)by(rewrite Final,Close;exact LastData).
pose proof(f_equal fst All:memory t=memory mid)as Mem;pose proof(f_equal snd All:globals t=globals mid)as Gl.
split.
2:{ intros a Cell;destruct(message_external_region s bs tx msg fence first owns a G(Cover _ _(or_intror(conj eq_refl eq_refl)))Cell)as(Obs&Bound).
rewrite Mem,(Wm a Obs);change(memory z a=memory s a);rewrite(Around a)by(right;lia);exact(f_equal(fun p=>fst p a)Before). }
apply(Yd4A mid t bs pl rows n bo arr tx log builder msg fence first owns Cover Gm All);[now rewrite(proj2 Mt),(proj2 Mm)|].
pose proof(proj1(proj2(proj2(evaluate_invariants _ _ _ _ Write))))as Bm;pose proof(proj1(proj2(proj2(evaluate_invariants _ _ _ _ Make))))as Bz.
rewrite Byte,Bm;change(be s=be z);rewrite Bz;exact(eq_sym Be).
Qed.
Theorem Yd7K {F}(s t:state 64 F)bs pl rows n bo arr tx log builder msg fence first(owns:word 64->N->Prop)(Cover:forall b l,YS bs pl rows n bo arr tx log builder fence first b l ->owns b l)ret:let buf:=YE bs in mapped s ->YaV s bs tx msg fence first owns ->FLOOKUP(globals s)(strlit "sk_buf")=Some(ValWord buf) ->w2n bs+80<=w2n buf ->w2n buf+64<=w2n tx ->evaluate(getcode,s)=(Some(panSem.Return ret),t) ->YaV t bs tx msg fence first owns.
Proof. intros buf M G K L H R;exact(proj1(Yd7J s t bs pl rows n bo arr tx log builder msg fence first owns Cover ret M G K L H R)). Qed.
End QW5.
Module QO5.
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
Import QN QT QU QaQ QiF Qef.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import Qic QJ QaM Qvg QeO QaB Qab.
Local Abbreviation optional_tail:=(Yoe(Yh guestFn_get_account_optional)).
Local Abbreviation pre:=(Yh guestFn_get_pre_state_account_optional).
Lemma YzX {F} root(start s t:state 64 F)target ret:reached root start optional_tail s ->code s=Yi ->Ya s(strlit "addr")target ->evaluate(optional_tail,s)=(Some(panSem.Return ret),t) ->Yj t=Yj s \/exists m z f v,Ya m(strlit "addr")target/\Yj m=Yj s/\evaluate(Yep 8 "addr",m)=(None,z) /\reached root start(Yoe pre)z/\evaluate(Yoe pre,z)=(Some(panSem.Return v),f) /\Yj t=Yj f.
Proof.
intros At C K Run.
destruct(YMU _ _ _ _ _ _ _ _ _ _ At Run)as(vs&p&ls&rt&val&mid&last&A&L&_&Get&Post&Tail&Final).
assert(D:FLOOKUP Yi(strlit "htab_get")=Some([(strlit "t",One);(strlit "key",One)],(Yh guestFn_htab_get,Comb[One;One])))by(vm_compute;reflexivity).
pose proof(Yal _ _ _ _ _ _ _ _ _ C D L)as ->.
lazymatch type of Get with evaluate(_,?st)=_=>pose proof(Ysl st mid val C Get)as Frame end.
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
destruct(YcVV root start after last _ _ _ _ _ target _ ret Cont ltac:(rewrite Ca;exact Db)Addr Tail)as(m&f&v&Pre&Key&E&Body&Forward).
rewrite(proj2 installed_account_marks)in Body,Pre.
destruct(YaG(Yep 8 "addr")_ _ _ _ eq_refl Body)as(z&Mark&Rest).
exists m,z,f,v;split;[exact Key|split;[rewrite E;exact Frame|split;[exact Mark|split;[eapply reached_child;[exact Pre|apply seq_right_run;exact Mark]|split;[exact Rest|now rewrite Final,Forward]]]]].
Qed.
End QO5.
Module QacO.
Import QR2 QaD Qai.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ QaM Qag Qdc QU ProtectedGlobal.
Open Scope N_scope.
Import Parameters.
Import QQ QY QgW Qhy QaX QG.
Import SourceSemantics.
Import Qac Qah QaT QG.
Local Opaque guestAst Yi.
Import lemmas.
Import Qaw QU Qdf Qac QhI Qan QgP Qag QbY Qab Qat Qcd QfS Qa9 QcH Qau.
Import alignment.
Import alignment.
Import Q7N QW5 QDS Qba QO5 QFe Qcd QCh Qbj Qdw.
Theorem Yd7L input ctxt s0 k sys ex ef target value lower bs pl rows n bo arr tx log builder msg fence first(owns:word 64->N->Prop)(Cover:forall b l,YS bs pl rows n bo arr tx log builder fence first b l ->owns b l):evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in reached QG.entry_call start(Yh guestFn_process_unchecked_system_transaction)sys ->reached(Yh guestFn_process_unchecked_system_transaction)sys(Yh guestFn_ext_code_of)ex ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->lower<=clock(snd(evaluate(Yh guestFn_process_unchecked_system_transaction,sys))) ->YaV ex bs tx msg fence first owns ->Yaj bs tx ->w2n YG<=w2n bs ->Ya ex(strlit "addr")target ->w2n target+20<=dimword 64 -> (forall a,YcI target 20 a ->exists b len,owns b len/\YD b len a) ->evaluate(Yh guestFn_ext_code_of,ex)=(Some(panSem.Return value),ef) ->YaV ef bs tx msg fence first owns.
Proof.
intros D start Sys Site U P Time G Order Floor Key Fit Query Run.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YQ guestAst _ s0 D)]).
pose proof(path_mapped _ _ _ _ M(reached_trans _ _ _ _ _ _ Sys Site))as Me.
destruct(Ycu2 _ _ ex ef target value(reached_root _ _) (proj1 Me)Key Run)as(mark&after&result&rv&lookup&codefin&cv&Addr&Entry&Mark&After&Tail&Visit&Code&CodeAddr&Exit&_&_&Memory&_).
assert(Gm:YaV mark bs tx msg fence first owns)by(change(YaV(Yj mark)bs tx msg fence first owns);rewrite Entry;exact G).
assert(Mm:mapped mark)by(change(mapped(Yj mark));rewrite Entry;exact Me).
set(row:=Build_record_table 8 20 24 32).
destruct(Yd45 mark after bs pl rows n bo arr tx log builder msg fence first owns Cover row target "addr" Mm Gm(or_introl eq_refl)Addr Fit Query Mark)as(Ga&_).
assert(Ka:Ya after(strlit "addr")target)by(destruct(Ydh mark after None _ _ Mark)as(pc&l&sh&v&fin&En&Ev&Eq&Names);unfold Ya;rewrite Names;exact Addr).
pose proof(path_mapped _ _ _ _ Me After)as Ma.
assert(Gr:YaV result bs tx msg fence first owns).
{ destruct(YzX _ _ after result target rv After(proj1 Ma)Ka Tail)as[Hit|(m&z&last&v&A&Fm&W&Where&Read&Final)].
- change(YaV(Yj result)bs tx msg fence first owns);rewrite Hit;exact Ga.
- assert(G2:YaV m bs tx msg fence first owns)by(change(YaV(Yj m)bs tx msg fence first owns);rewrite Fm;exact Ga).
assert(M2:mapped m)by(change(mapped(Yj m));rewrite Fm;exact Ma).
destruct(Yd45 m z bs pl rows n bo arr tx log builder msg fence first owns Cover row target "addr" M2 G2(or_introl eq_refl)A Fit Query W)as(G3&_).
assert(K3:Ya z(strlit "addr")target)by(destruct(Ydh m z None _ _ W)as(pc&l&sh&w&fin&En&Ev&Eq&Names);unfold Ya;rewrite Names;exact A).
pose proof(Yd7I input ctxt s0 k sys z last lower bs pl rows n bo arr tx log builder msg fence first owns Cover target v D Sys(reached_trans _ _ _ _ _ _ Site Where)U P G3 Floor K3 Fit Query Read Time)as End.
change(YaV(Yj result)bs tx msg fence first owns);rewrite Final;exact End. }
pose proof Gr as(hp&old&fresh&warm&H&Al&Hi&_&_&_&_&_&BG&_).
destruct(Memory hp Me H Hi)as(next&Hn&Span&Ts&Dom&Byte&Old).
pose proof(reached_trans _ _ _ _ _ _ Site Visit)as Lookup;pose proof(reached_trans _ _ _ _ _ _ Sys Lookup)as Root.
pose proof(Y1Z start lookup next M(Yaa _ _ _ D)Root Hn)as An.
destruct(Ym5 input ctxt s0 k sys _ lookup D Sys Lookup)as(owner&BsL&Buf).
pose proof G as(h&o&f&warm0&_&_&_&_&_&_&_&_&B0&_).
assert(B:FLOOKUP(globals lookup)(strlit "bs")=FLOOKUP(globals ex)(strlit "bs"))by(exact(proj2(Yaf _ _(proj1 Qdf.block_pointer_after_init) (Yh guestFn_ext_code_of)ex _ lookup(proj1 Me)eq_refl Visit))).
rewrite B,B0 in BsL;injection BsL as<-.
assert(Gl:YaV lookup bs tx msg fence first owns).
{ apply(YJ2 result lookup bs tx msg fence first owns hp next);try assumption;now rewrite B,B0,BG. }
pose proof(Yd7K lookup codefin bs pl rows n bo arr tx log builder msg fence first owns Cover cv(path_mapped _ _ _ _ M Root)Gl Buf(proj1 Order)(proj2 Order)Code)as End.
change(YaV(Yj ef)bs tx msg fence first owns);rewrite Exit;exact End.
Qed.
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
Import QAw.
Open Scope N_scope.
Import QT.
Import FrameIterationWork QeG.
Import Qww Qa7 Qa2 Qa3 QJ.
Import ProtectedGlobal.
Import Qab.
Local Opaque evaluate.
Import QaH.
Import SourceSemantics.
Import QiB Qdx Qap.
Import asm.
Import panLang.
Import Parameters.
Import SourceSemantics Parameters.
Import QHK QyN QZJ QaQ QaN5.
Import asm.
Import panLang.
Import Q0d Q2D QkI.
Definition YpI:=local_tail Yki.
Example delegated_result_site:Yki=DecCall(strlit "dcode")(Comb[One;One])(strlit "ext_code_of")[Var Local(strlit "daddr")]YpI.
Proof. reflexivity. Qed.
Example delegated_stores_checked:Yfm Y5b(fun _=>false)YpI=true.
Proof. vm_compute;reflexivity. Qed.
End QacP.
Module QacQ.
Import Base Classical.
Import words alignment.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import Parameters.
Import QT QN QJ QQ Qow QOD QZ QaQ Qha Qef.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import finite_map.
Import panLang.
Import QhA Qkb Qaa Qae.
Import SourceSemantics.
Import QzZ QaH Qab Qap QfF.
Local Opaque guestAst.
Import FrameIterationWork Qgk Qab.
Import QaT QaL Qae Qaa.
Import alignment.
Import QUk QgM.
Import lemmas.
Import asm.
Import panLang.
Import QbX.
Local Opaque guestAst Yi evaluate.
Import QaM Qab Qbj Qae Qr7 Qbe QaL Qkr.
Import Q0d QaT Qjf.
Definition warm_mark_args:list(exp 64):=[Yhb 168;Var Local(strlit "addr");Const(n2w 1)].
Definition warm_mark:=Call(Some(None,None))(strlit "htab_set")warm_mark_args.
Import Qdw Qhl Qa9 QDS Q3n Qap.
Lemma returning_delegation_fee {F}(s t:state 64 F)child fee:mapped s ->FLOOKUP(globals s)(strlit "ev")=Some(ValWord child) ->evaluate(Yd73 fee,s)=(None,t) ->locals t=locals s/\globals t=globals s/\forall a,a<>(child+n2w 64)%w ->a<>(child+n2w 184)%w ->memory t a=memory s a.
Proof.
intros M Ev Charge;destruct(Ydh s t None _ _ Charge)as(pc&l&sh&rv&done_& (vals&_&L&_) &Call&Fr&Names).
assert(Fee:FLOOKUP Yi(strlit "charge_gas")=Some([(strlit "amount",One)],(Yh guestFn_charge_gas,One)))by(vm_compute;reflexivity).
unfold lookup_code in L;rewrite(proj1 M),Fee in L;destruct(_&&_)%bool in L;[injection L as<- _<-|discriminate L].
destruct(YKq(set_locals l(dec_clock s))done_ child rv Ev Call)as(G&Word).
split;[exact Names|split;[change(globals(Yj t)=globals s);now rewrite Fr|intros a A B;change(memory(Yj t)a=memory s a);rewrite Fr;exact(Word a A B)]].
Qed.
Lemma Yd7M {F}(s t:state 64 F)child fee bs tx msg fence first owns tab:mapped s ->YH child ->FLOOKUP(globals s)(strlit "ev")=Some(ValWord child) ->Yan s child 168 tab ->Yl s msg 152=Word tab ->YaV s bs tx msg fence first owns ->evaluate(Yd73 fee,s)=(None,t) ->YaV t bs tx msg fence first owns/\locals t=locals s/\globals t=globals s/\Yan t child 168 tab/\Yl t msg 152=Word tab.
Proof.
intros M Fr Ev(D&Cell)Slot G E;destruct(returning_delegation_fee s t child fee M Ev E)as(Names&Gl&W).
pose proof G as(hp&old&fresh&warm&H&Al&Hi&L1&L2&L3&L4&L5&_).
pose proof(evaluate_invariants _ _ _ _ E)as(Dom&_&Byte&_).
assert(Off:forall i,i<=200 ->w2n(child+n2w i)%w=w2n child+i)by(intros i I;rewrite Yq by(pose proof(proj1(proj2 Fr))as Cap;change(w2n child+280<=2965299200)in Cap;change(dimword 64)with 18446744073709551616;lia);reflexivity).
pose proof(proj1 Fr)as Floor;change(w2n hp<=scratchStart)in Hi.
assert(Prefix:forall a,w2n a+8<=w2n hp ->memory t a=memory s a)by(intros a Bound;apply W;intro Eq;apply(f_equal w2n)in Eq;rewrite Off in Eq by lia;lia).
split.
- refine(YJ2 s t bs tx msg fence first owns hp hp G H _ Al(conj(N.le_refl _)Hi) (f_equal(fun g=>FLOOKUP g(strlit "bs"))Gl) (f_equal(fun g=>FLOOKUP g(strlit "ts"))Gl)Dom Byte Prefix).
unfold Yn;rewrite Gl;exact H.
- split;[exact Names|split;[exact Gl|split]].
+split;[now rewrite Dom|unfold Yl;rewrite W;[exact Cell| |];intro Eq;apply(f_equal w2n)in Eq;rewrite !Off in Eq by lia;lia].
+unfold Yl;rewrite Prefix;[exact Slot|rewrite Yq by(pose proof(w2n_lt hp);lia);lia].
Qed.
End QacQ.
Module QacR.
Import Base Classical.
Import words.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import Ast.
Import Qat Qa9 QU Qae Qad Qkk Qau QQ QN QT QJ.
Open Scope N_scope.
Local Opaque evaluate Yi.
Lemma Yd7N {F}(s t:state 64 F)hp item key value ret base len:YaB s hp item ->mapped s ->Yn s hp ->w2n hp<=w2n Yy ->Ya s(strlit "t")(Yo item) ->Ya s(strlit "key")key ->Ya s(strlit "value")value ->88<=w2n base ->24<=len ->w2n base+len<=w2n hp -> (forall b bytes,YV item b bytes ->YU base len b bytes) ->evaluate(Yh guestFn_htab_set,s)=(Some(panSem.Return ret),t) ->forall a,YD base len a ->memory t a=memory s a.
Proof.
intros(Floor&Width&Stride&Content)M H Limit T K V Lo Size Hi Apart Run.
pose proof(Yh1 _ _ _ _ _ _ Content Floor Stride(Yo item)88(or_introl(conj eq_refl eq_refl)))as(_&_&Table).
destruct Content as(Min&_&_&_&_&Shape).
assert(Cap:2<=Yde(table_arrays_at item))by(unfold Yde;nia).
assert(Outside:YoY base len(Yo item)(array_keys(table_arrays_at item)) (array_nodes(table_arrays_at item))(array_order(table_arrays_at item)) (Yde(table_arrays_at item))(table_stride item)).
{ unfold YoY;repeat split;apply Apart;unfold YV,YIi,Yr5;auto 8. }
destruct Shape as[(Layout&Header&Empty)|(pos&next&Route&Range&Twice)].
- refine(YbmY s t(Yo item)_ _ _(n2w 0) (Yaw item)(table_stride item)_(n2w 1)hp key value ret base len M H Table Limit Cap T K V _ Lo Size Hi Outside Run).
left;split;[exact Empty|split;[exact Header|split;[|split;[|exact Layout]]]];change(w2n(n2w 0:word 64))with 0||change(w2n(n2w 1:word 64))with 1;lia.
- refine(YbmY s t(Yo item)_ _ _ pos(Yaw item)(table_stride item)_ next hp key value ret base len M H Table Limit Cap T K V _ Lo Size Hi Outside Run).
right;split;[exact Width|split;[exact Route|lia]].
Qed.
End QacR.
Module QacS.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem.
Import QacR Q3n Qdw Qat Qa0 QbE Qa9 Qkk QdQ Qau Qae QaL Q0d Qab QU QZ QJ QQ.
Open Scope N_scope.
Local Opaque evaluate.
Theorem Yd7O {F}(s t:state 64 F)child tab key bs tx msg fence first owns hp base len:mapped s ->Ya s(strlit "daddr")key ->FLOOKUP(globals s)(strlit "ev")=Some(ValWord child) ->Yan s child 168 tab ->Yl s msg 152=Word tab ->YaV s bs tx msg fence first owns ->Yn s hp ->88<=w2n base ->24<=len ->w2n base+len<=w2n tab ->evaluate(delegated_warm,s)=(None,t) ->forall a,YD base len a ->memory t a=memory s a.
Proof.
intros M K Ev Frame Slot G H Low Length Below Run.
destruct(Yd74 s t child tab key M K Ev Frame Run)as(setter&last&rv&Input&Output&_&T&Key&V&SetRun).
destruct G as(h&old&fresh&warm&Ptr&A&Limit&Bs&Tx&Msg&Top&End&Bg&Tg&Block&Tr&Warm&Group&Unique&Bounds).
unfold Yn in Ptr,H;rewrite H in Ptr;injection Ptr as<-.
destruct(Ybv _ _ _ _ _ Warm(or_introl eq_refl))as(pre&item&post&Found&Row).
pose proof Row as((_&Field) &Width&Stride).
change(Yl s msg 152=Word(Yo item))in Field;rewrite Slot in Field;injection Field as Addr.
assert(InItem:List.In item((old++fresh)++warm)).
{ apply in_or_app;right;rewrite Found;apply in_or_app;right;left;reflexivity. }
pose proof(proj1(proj1 Group item InItem))as Ready.
assert(R:YaB setter hp item).
{ change(YaB(Yj setter)hp item);rewrite Input;exact Ready. }
assert(Ms:mapped setter).
{ change(mapped(Yj setter));rewrite Input;exact M. }
assert(P:Yn setter hp).
{ change(Yn(Yj setter)hp);rewrite Input;exact H. }
assert(LowTable:w2n tab+88<=w2n hp/\forall b len,YV item b len ->w2n tab<=w2n b).
{ pose proof Ready as(B&W&S&Content).
pose proof(Yh1 _ _ _ _ _ _ Content B S(Yo item)88(or_introl(conj eq_refl eq_refl)))as(_&_&EndTab).
rewrite Addr;split;[exact EndTab|].
destruct Content as(_&_&_&_&_&Shape).
assert(HasLayout:exists pos,YdN s(Yo item) (array_keys(table_arrays_at item))(array_nodes(table_arrays_at item))(array_order(table_arrays_at item))pos(Yaw item)(table_stride item)(Yde(table_arrays_at item))).
{ destruct Shape as[(Lay&_)|(pos&next& ((Lay&_) &_) &_)];eauto. }
destruct HasLayout as(pos& (B0&N0&O0) &K0&K1&_).
intros b width[(-> & ->)|[(-> & ->)|[(-> & ->)|(-> & ->)]]];lia. }
assert(Away:forall b bytes,YV item b bytes ->YU base len b bytes).
{ intros b bytes Seg;left;pose proof(proj2 LowTable b bytes Seg);lia. }
intros a Cell;change(memory(Yj t)a=memory(Yj s)a);rewrite Output,<-Input.
exact(Yd7N setter last hp item key(n2w 1)rv base len R Ms P Limit ltac:(now rewrite<-Addr)Key V Low Length ltac:(pose proof(proj1 LowTable);lia)Away SetRun a Cell).
Qed.
End QacS.
Module QacT.
Import Base Classical.
Import words alignment.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import Parameters.
Import QT QN QJ QQ QU Qow QOD QZ QaQ Qha Qef.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import finite_map.
Import panLang.
Import QhA Qkb Qaa Qae.
Import SourceSemantics.
Import QzZ QaH Qab Qap QfF.
Local Opaque guestAst.
Import Qac.
Import FrameIterationWork Qgk Qab.
Import QaT QaL Qae Qaa.
Import alignment.
Import QUk QgM.
Import lemmas.
Import asm.
Import panLang.
Import QbX.
Local Opaque guestAst Yi evaluate.
Import QaM Qab QyU QF0 Qbj QaZ Qae Qr7 Qbe QacG QaL.
Import Q0d QaT Qjf.
Definition warm_mark_args:list(exp 64):=[Yhb 168;Var Local(strlit "addr");Const(n2w 1)].
Definition warm_mark:=Call(Some(None,None))(strlit "htab_set")warm_mark_args.
Import Qdw Qhl Qa9 QcH Qau QDS Q3n Qap QacQ QacG Q0d QacS.
Theorem Yd7P {F}(copied last:state 64 F)child tab key bs tx msg fence first owns(before after:state 64 F->Prop):mapped copied ->YH child ->Ya copied(strlit "daddr")key ->FLOOKUP(globals copied)(strlit "ev")=Some(ValWord child) ->Yan copied child 168 tab ->Yl copied msg 152=Word tab ->YaV copied bs tx msg fence first owns ->owns bs 80 ->owns tx 72 ->owns fence(w2n first-w2n fence) ->w2n key+20<=dimword 64 -> (forall a,YcI key 20 a ->exists b len,owns b len/\YD b len a) -> (forall s,memory s=memory copied ->globals s=globals copied ->memaddrs s=memaddrs copied ->be s=be copied ->before s) -> (forall s t fee,mapped s ->FLOOKUP(globals s)(strlit "ev")=Some(ValWord child) ->YaV s bs tx msg fence first owns ->evaluate(Yd73 fee,s)=(None,t) ->before s ->before t) -> (forall s t,mapped s ->Ya s(strlit "daddr")key ->FLOOKUP(globals s)(strlit "ev")=Some(ValWord child) ->Yan s child 168 tab ->Yl s msg 152=Word tab ->YaV s bs tx msg fence first owns ->evaluate(delegated_warm,s)=(None,t) ->before s ->after t) -> (forall s,before s ->after s) ->evaluate(YlD,copied)=(None,last) ->exists warmed fin,reached YlD copied Yki warmed/\evaluate(Yki,warmed)=(None,fin) /\Yj last=Yj fin/\ Ya warmed(strlit "daddr")key/\YaV warmed bs tx msg fence first owns/\ after warmed.
Proof.
intros M Fr K Ev Slot Msg G Bs Tx Reg Fit Query KeepRead KeepFee KeepWarm Done Run;pose proof(reached_root YlD copied)as At.
rewrite(proj1 cold_access_shape)in At,Run.
destruct(YCz _ _ _ _ _ _ _ _ _ At Run)as(vs&b&ls&rt&val&z&fin&Args&Look&_&Test&_&Site&Tail& ->).
cbn[extra.OPT_MMAP eval]in Args;rewrite K in Args;injection Args as<-.
assert(Fn:FLOOKUP Yi(strlit "is_warm_address")=Some([(strlit "addr",One)],(Yh guestFn_is_warm_address,One)))by(vm_compute;reflexivity).
unfold lookup_code in Look;rewrite(proj1 M),Fn in Look;destruct(_&&_)%bool in Look;[injection Look as<- <- <-|discriminate Look].
lazymatch type of Test with evaluate(_,?c)=_=>pose proof(Yd71 c z _(proj1 M)Test)as Data end.
lazymatch type of Tail with evaluate(_,?st)=_=>set(mid:=st)in*end.
pose proof(path_mapped _ _ _ _ M Site)as Mm.
pose proof(f_equal fst Data:memory mid=memory copied)as Mem;pose proof(f_equal snd Data:globals mid=globals copied)as Gl.
pose proof(evaluate_invariants _ _ _ _ Test)as(Dom&_&Byte&_).
assert(Km:Ya mid(strlit "daddr")key)by(unfold mid,YFM,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact K).
assert(Sm:Yan mid child 168 tab)by(split;[rewrite(Dom:memaddrs mid=memaddrs copied);exact(proj1 Slot)|unfold Yl;rewrite Mem;exact(proj2 Slot)]).
assert(Vm:Yl mid msg 152=Word tab)by(unfold Yl;rewrite Mem;exact Msg).
assert(Em:FLOOKUP(globals mid)(strlit "ev")=Some(ValWord child))by(now rewrite Gl).
pose proof G as(h&o&f&w&Ptr&Al&Hi&_).
assert(Gm:YaV mid bs tx msg fence first owns).
{ refine(YJ2 copied mid bs tx msg fence first owns h h G Ptr _ Al(conj(N.le_refl _)Hi) (f_equal(fun g=>FLOOKUP g(strlit "bs"))Gl) (f_equal(fun g=>FLOOKUP g(strlit "ts"))Gl)Dom Byte _).
- unfold Yn;now rewrite Gl.
- intros;now rewrite Mem. }
assert(Before:before mid)by(exact(KeepRead mid Mem Gl Dom Byte)).
rewrite(proj2 cold_access_shape)in Site,Tail;destruct(Ya5 _ _ _ _ Tail)as(warmed&Branch&End).
exists warmed,fin;split;[eapply reached_child;[exact Site|apply seq_right_run;exact Branch]|split;[exact End|split;[reflexivity|]]].
rewrite evaluate_eqn in Branch;cbn[evaluate_body]in Branch;destruct(eval mid warm_test)as[[[flag]| |]|]eqn:V;try discriminate Branch.
destruct(negb _)in Branch.
- destruct(Yd7M mid warmed child 100 bs tx msg fence first owns tab Mm Fr Em Sm Vm Gm Branch)as(Gw&Nm&_).
split;[unfold Ya;rewrite Nm;exact Km|split;[exact Gw|]].
exact(Done warmed(KeepFee mid warmed 100 Mm Em Gm Branch Before)).
- destruct(Ya5 _ _ _ _ Branch)as(paid&Fee&Warm).
destruct(Yd7M mid paid child 3000 bs tx msg fence first owns tab Mm Fr Em Sm Vm Gm Fee)as(Gp&Np&GpGl&Sp&Vp).
assert(Kp:Ya paid(strlit "daddr")key)by(unfold Ya;rewrite Np;exact Km).
destruct(Yd75 paid warmed child tab key bs tx msg fence first owns(YI _ _ _ _ Fee Mm)Kp ltac:(now rewrite GpGl)Sp Vp Gp Bs Tx Reg Fit Query Warm)as(Nw&Gw&_).
split;[unfold Ya;rewrite Nw;exact Kp|split;[exact Gw|]].
assert(Mp:mapped paid)by(exact(YI _ _ _ _ Fee Mm)).
assert(Ep:FLOOKUP(globals paid)(strlit "ev")=Some(ValWord child))by(now rewrite GpGl).
exact(KeepWarm paid warmed Mp Kp Ep Sp Vp Gp Warm(KeepFee mid paid 3000 Mm Em Gm Fee Before)).
Qed.
Theorem Yd7Q {F}(copied last:state 64 F)child tab key bs tx msg fence first owns(observe:word 64->N->Prop):mapped copied ->YH child ->Ya copied(strlit "daddr")key ->FLOOKUP(globals copied)(strlit "ev")=Some(ValWord child) ->Yan copied child 168 tab ->Yl copied msg 152=Word tab ->YaV copied bs tx msg fence first owns ->owns bs 80 ->owns tx 72 ->owns fence(w2n first-w2n fence) ->w2n key+20<=dimword 64 -> (forall a,YcI key 20 a ->exists b len,owns b len/\YD b len a) -> (forall b len,observe b len ->88<=w2n b/\24<=len/\w2n b+len<=w2n tab/\w2n b+len<=scratchStart) ->evaluate(YlD,copied)=(None,last) ->exists warmed fin,reached YlD copied Yki warmed/\evaluate(Yki,warmed)=(None,fin) /\Yj last=Yj fin/\ Ya warmed(strlit "daddr")key/\YaV warmed bs tx msg fence first owns/\ forall b len a,observe b len ->YD b len a ->memory warmed a=memory copied a.
Proof.
intros M Fr K Ev Slot Msg G Bs Tx Reg Fit Query Ranges Run.
set(P:=fun s:state 64 F=>forall b len a,observe b len ->YD b len a ->memory s a=memory copied a).
assert(FeeKeep:forall(u v:state 64 F)fee,mapped u ->FLOOKUP(globals u)(strlit "ev")=Some(ValWord child) ->evaluate(Yd73 fee,u)=(None,v) ->forall a,w2n a+8<=scratchStart ->memory v a=memory u a).
{ intros u v fee Mu Eu Fee a Low.
destruct(returning_delegation_fee u v child fee Mu Eu Fee)as(_&_&Keep).
pose proof(proj1 Fr)as Below.
pose proof(proj1(proj2 Fr))as Top;change scratchEnd with 2965299200 in Top.
apply Keep;intro Eq;apply(f_equal w2n)in Eq;rewrite Yq in Eq by(change(dimword 64)with 18446744073709551616;lia);lia. }
refine(Yd7P copied last child tab key bs tx msg fence first owns P P M Fr K Ev Slot Msg G Bs Tx Reg Fit Query _ _ _(fun _ H=>H)Run).
- intros s Mem _ _ _ b len a _ _;now rewrite Mem.
- intros u v n Mu Eu _ Charge Before b len a Seen Cell.
specialize(Ranges b len Seen)as(_&_&_&Limit).
rewrite(FeeKeep u v n Mu Eu Charge a ltac:(destruct Cell;lia));exact(Before b len a Seen Cell).
- intros u v Mu Ku Eu Su Vu Gu Heat Before b len a Seen Cell.
specialize(Ranges b len Seen)as(L&Size&Below&Limit).
pose proof Gu as(hp&os&fs&ws&Ptr&_).
rewrite(Yd7O u v child tab key bs tx msg fence first owns hp b len Mu Ku Eu Su Vu Gu Ptr L Size Below Heat a Cell);exact(Before b len a Seen Cell).
Qed.
Theorem Yd7R {F}(copied last:state 64 F)child tab key bs tx msg fence first owns:mapped copied ->YH child ->Ya copied(strlit "daddr")key ->FLOOKUP(globals copied)(strlit "ev")=Some(ValWord child) ->Yan copied child 168 tab ->Yl copied msg 152=Word tab ->YaV copied bs tx msg fence first owns ->owns bs 80 ->owns tx 72 ->owns fence(w2n first-w2n fence) ->w2n key+20<=dimword 64 -> (forall a,YcI key 20 a ->exists b len,owns b len/\YD b len a) ->evaluate(YlD,copied)=(None,last) ->exists warmed fin,reached YlD copied Yki warmed/\evaluate(Yki,warmed)=(None,fin) /\Yj last=Yj fin/\ Ya warmed(strlit "daddr")key/\YaV warmed bs tx msg fence first owns.
Proof.
intros M Fr K Ev Slot Msg G Bs Tx Reg Fit Query Run.
destruct(Yd7Q copied last child tab key bs tx msg fence first owns(fun _ _=>False)M Fr K Ev Slot Msg G Bs Tx Reg Fit Query ltac:(intros;contradiction)Run)as(warmed&fin&At&End&Frame&Name&Tables&_).
exists warmed,fin;exact(conj At(conj End(conj Frame(conj Name Tables)))).
Qed.
End QacT.
Module QacU.
Import Base Classical.
Import words alignment.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import Parameters.
Import QT QN QJ QQ QU Qow QOD QaQ Qha Qef.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import finite_map.
Import panLang.
Import QhA Qkb QY.
Import SourceSemantics.
Import QzZ QaH Qab Qap QfF.
Local Opaque guestAst.
Import FrameIterationWork Qgk Qab.
Import QaT.
Import alignment.
Import QUk QgM.
Import lemmas.
Import asm.
Import panLang.
Import QbX.
Local Opaque guestAst Yi evaluate.
Import QaM Qab Q2D QyU Qr7 Qbe QacJ Qb3 Qdw QacK Ql4 QMR QaB QbC.
Definition Yd7S {F}(gate after end_arm:state 64 F)(raised:bool)(rv:v 64):Prop:=if raised then end_arm=after else reached Yf1 gate Ygq end_arm/\evaluate(Ygq,end_arm)=(Some(panSem.Return rv),after).
Lemma Yd7T {F}(gate after:state 64 F)raised rv:code gate=Yi ->evaluate(Yf1,gate)=(YdZ raised rv,after) -> (raised=false/\Yd7S gate after gate false rv) \/exists end_arm,reached Yf1 gate Yd6z gate/\evaluate(Yd6z,gate)=(delegation_outcome(if raised then Some rv else None),end_arm) /\Yd7S gate after end_arm raised rv.
Proof.
intros C Run;pose proof(reached_root Yf1 gate)as At.
destruct raised.
- destruct(Yd7A _ _ _ _ rv At C Run)as(Site&E);right;exists after;exact(conj Site(conj E eq_refl)).
- rewrite delegation_tail_shape in Run,At.
destruct(YaG(If Yd70 Yd6z panLang.Skip)Ygq gate after rv eq_refl Run)as(u&Test&End).
assert(Next:reached Yf1 gate Ygq u)by(eapply reached_child;[exact At|apply seq_right_run;exact Test]).
destruct(YrC _ _ _ _ Test)as[(w&Val&Nz&Body)| ->];[right|left;exact(conj eq_refl(conj Next End))].
exists u;split;[|exact(conj Body(conj Next End))];eapply reached_child;[eapply reached_child;[exact At|apply seq_left_run]|].
pose proof(branch_run Yd70 Yd6z Skip gate w Val)as Edge;destruct(bool_decide(w=n2w 0))eqn:Z;[apply bool_decide_spec in Z;contradiction|exact Edge].
Qed.
Theorem YJM {F}(gate after:state 64 F)raised rv bs tx msg fence first owns:mapped gate ->YaV gate bs tx msg fence first owns ->evaluate(Yf1,gate)=(YdZ raised rv,after) -> (raised=false/\Yd7S gate after gate false rv) \/exists end_arm hp stop copied last,reached Yf1 gate YlD copied/\ evaluate(YlD,copied)=(delegation_outcome(if raised then Some rv else None),last) /\ Yj end_arm=Yj last/\Ya copied(strlit "daddr")hp/\(aligned 3 hp/\w2n hp+24<=w2n stop/\Yd7B gate copied hp stop) /\ YaV copied bs tx msg fence first(Yai owns hp stop) /\Yd7S gate after end_arm raised rv.
Proof.
intros M G Run;destruct(Yd7T gate after raised rv(proj1 M)Run)as[Skip|(end_arm&At&Arm&Exit)];[now left|right].
destruct(Yd7C gate end_arm(if raised then Some rv else None)bs tx msg fence first owns M G Arm)as(hp&stop&copied&last&Site&Tail&Frames&Key&Fit&Group).
exists end_arm,hp,stop,copied,last;exact(conj(reached_trans _ _ _ _ _ _ At Site)(conj Tail(conj Frames(conj Key(conj Fit(conj Group Exit)))))).
Qed.
End QacU.
Module QacV.
Import Base Classical.
Import words alignment.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import Parameters.
Import QT QN QJ Qow QOD QaQ Qha Qef.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import finite_map.
Import panLang.
Import QhA Qkb.
Import SourceSemantics.
Import QzZ QaH Qab Qap QfF.
Local Opaque guestAst.
Import Qaj FrameIterationWork Qgk Qab.
Import QaT.
Import alignment.
Import QUk QgM.
Import lemmas.
Import asm.
Import panLang.
Import QbX Qak.
Local Opaque guestAst Yi evaluate.
Import QaM Qab QyU Qr7 Qbe QacG Qaj.
Import Q0d Q4e Q9u QaMo QoG QacC QacI QJn.
Lemma Yd7U {F}(s t:state 64 F)f name arg w body tag err:FLOOKUP(code s)f=Some([(name,One)],(body,One)) ->eval s arg=Some(ValWord w) ->evaluate(Y85 f arg,s)=(Some(Exception tag err),t) ->exists last,evaluate(body,unary_entry s name w)=(Some(Exception tag err),last) /\Yx t=Yx last.
Proof.
intros Fn A E;rewrite evaluate_eqn in E;cbn[Y85 evaluate_body extra.OPT_MMAP]in E;rewrite A in E;cbn[option.OPTION_BIND Basics.compose]in E.
unfold lookup_code in E;rewrite Fn in E;destruct(_&&_)%bool in E;[|discriminate].
destruct(clock s=?0)in E;[discriminate|];rewrite fix_clock_evaluate in E.
destruct(evaluate(body,_))as[[r|]last]eqn:B;[destruct r|];try discriminate E.
- destruct(negb _)in E;discriminate E.
- injection E as -> -> <-;exists last;split;reflexivity.
Qed.
Lemma Yd7V {F}(s t:state 64 F)n err:code s=Yi ->evaluate(Yd73 n,s)=(Some(Exception(strlit "EvmErr")err),t) ->Yx t=Yx s.
Proof.
intros C E;assert(Fn:FLOOKUP(code s)(strlit "charge_gas")=Some([(strlit "amount",One)],(Yh guestFn_charge_gas,One)))by(rewrite C;exact(gas_fee_lookup false)).
destruct(Yd7U s t(strlit "charge_gas")(strlit "amount")(Const(n2w n))(n2w n)(Yh guestFn_charge_gas)_ err Fn eq_refl E)as(z&Call& ->).
exact(YbNo(unary_entry s(strlit "amount")(n2w n))z _ _ C Call).
Qed.
Lemma Yd7W {F}(copied last:state 64 F)err:code copied=Yi ->evaluate(YlD,copied)=(Some(Exception(strlit "EvmErr")err),last) ->Yx last=Yx copied.
Proof.
intros C Run;rewrite(proj1 cold_access_shape)in Run.
destruct(Yd6j _ _ _ _ _ _ _ _ _ _ C(Yip(strlit "is_warm_address")eq_refl) (reached_root _ copied)Run)as(vs&b&ls&rt&v&z&fin&Args&Look&_&Test&_&Tail&Exit).
assert(Fn:FLOOKUP Yi(strlit "is_warm_address")=Some([(strlit "addr",One)],(Yh guestFn_is_warm_address,One)))by(vm_compute;reflexivity).
pose proof(Yal _ _ _ _ _ _ _ _ _ C Fn Look)as ->.
lazymatch type of Test with evaluate(_,?c)=_=>pose proof(Yd71 c z _ C Test)as Data end.
lazymatch type of Tail with evaluate(_,?st)=_=>set(mid:=st)in*end.
assert(Cm:code mid=Yi)by(change(code z=Yi);rewrite(evaluate_code_invariant _ _ _ _ Test);exact C).
rewrite(proj2 cold_access_shape)in Tail.
pose proof(YcNo _ _ mid fin err Cm(Yd77 Yki eq_refl)Tail)as Branch.
rewrite evaluate_eqn in Branch;cbn[evaluate_body]in Branch;destruct(eval mid warm_test)as[[[w]| |]|]eqn:G;try discriminate Branch.
assert(Same:Yx fin=Yx mid).
{ destruct(negb _)in Branch;[apply(Yd7V mid fin 100 err Cm Branch)|].
apply(Yd7V mid fin 3000 err Cm);apply(YcNo _ _ mid fin err Cm(Yd77 delegated_warm eq_refl)Branch). }
change(Yx(Yj last)=Yx copied);rewrite Exit;change(Yx fin=Yx copied);rewrite Same;exact Data.
Qed.
End QacV.
Module Q6W.
Import Base Classical.
Import words alignment.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import Parameters.
Import QT QN QJ QQ Qow QOD QaQ Qha Qef.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import finite_map.
Import panLang.
Import QhA Qkb Qae.
Import SourceSemantics.
Import QzZ QaH Qab Qap QfF.
Local Opaque guestAst.
Import Qac.
Import FrameIterationWork Qgk Qab.
Import QaT Qae.
Import alignment.
Import QUk QgM.
Import lemmas.
Import asm.
Import panLang.
Import QbX.
Local Opaque guestAst Yi evaluate.
Import QaM Qab Qae Qr7 Qbe Qb3 Qdw QMR QacU QDS QacV.
Lemma YC8 {F}(s:state 64 F)bs tx msg fence first(big small:word 64->N->Prop): (forall b n,small b n ->big b n) ->YaV s bs tx msg fence first big ->YaV s bs tx msg fence first small.
Proof.
intros Sub(hp&old&fresh&warm&H&Al&Hi&L1&L2&L3&L4&L5&Bs&Ts&B&T&W& (G&Pair) &Unique&Bounds).
exists hp,old,fresh,warm;repeat first[split;[assumption|]|assumption].
split.
- split;[|exact Pair];intros r I;destruct(G r I)as(Ready&Apart);split;[exact Ready|intros b n c k Sg Seg;exact(Apart _ _ _ _(Sub _ _ Sg)Seg)].
- split;[exact Unique|intros b n O;exact(Bounds b n(Sub _ _ O))].
Qed.
Theorem Yd7X {F}(gate after:state 64 F)rv bs tx msg fence first owns:mapped gate ->YaV gate bs tx msg fence first owns ->evaluate(Yf1,gate)=(Some(Exception(strlit "EvmErr")rv),after) ->YaV after bs tx msg fence first owns.
Proof.
intros M G Run.
destruct(YJM gate after true rv bs tx msg fence first owns M G Run)as[(Bad&_)|(end_arm&hp&stop&copied&last&Site&Tail&Exit&Key&Room&Group&Same)];[discriminate|].
change(end_arm=after)in Same;subst end_arm.
pose proof(Yd7W copied last rv(proj1(path_mapped _ _ _ _ M Site))Tail)as Data.
pose proof(f_equal snd Data:globals last=globals copied)as Gl.
pose proof(evaluate_invariants _ _ _ _ Tail)as(Dom&_&Byte&_).
pose proof Group as(h&old&fresh&warm&Ptr&Al&Hi&_).
assert(Fin:YaV last bs tx msg fence first(Yai owns hp stop)).
{ refine(YJ2 copied last bs tx msg fence first _ h h Group Ptr _ Al(conj(N.le_refl _)Hi) (f_equal(fun g=>FLOOKUP g(strlit "bs"))Gl) (f_equal(fun g=>FLOOKUP g(strlit "ts"))Gl)Dom Byte _).
- unfold Yn;rewrite Gl;exact Ptr.
- intros;now rewrite(f_equal fst Data:memory last=memory copied). }
change(YaV(Yj after)bs tx msg fence first owns);rewrite Exit.
exact(YC8 last bs tx msg fence first _ owns(fun b n O=>or_introl O)Fin).
Qed.
End Q6W.
Module QacW.
Import Qdq Qbm.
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
Import QN QT QJ QaM Qdc ProtectedGlobal.
Open Scope N_scope.
Import Parameters.
Import QaX Qae Qad.
Import SourceSemantics.
Import Qbm QaT Qaa.
Local Opaque guestAst Yi.
Import lemmas.
Import QZ Qaa QhI QbY Qab Qbi Qat QfS QbV Qa0 QdY Qeg Qa9.
Lemma tx_row_compatible r:List.In r tx_rows ->YP3 r.
Proof. cbn[tx_rows List.In];intros H;repeat destruct H as[<-|H];try contradiction;unfold YP3,YlI;cbn[record_key_size record_stride];intuition(vm_compute;congruence). Qed.
Import Qc2 QbE Qb3 Qbi QaD Qdw Qau.
Lemma Yd7Y {F}(s t:state 64 F)bs tx msg fence first(owns:word 64->N->Prop)hp stop offsets: (forall i,List.In i offsets ->i<=168/\i<>152/\i<>160) ->owns fence(w2n first-w2n fence) ->YaV s bs tx msg fence first owns ->Yn s hp ->Yn t stop ->aligned 3 stop ->w2n hp<=w2n stop<=w2n Yy ->FLOOKUP(globals t)(strlit "bs")=FLOOKUP(globals s)(strlit "bs") ->FLOOKUP(globals t)(strlit "ts")=FLOOKUP(globals s)(strlit "ts") ->memaddrs t=memaddrs s ->be t=be s ->(forall a,w2n a+8<=w2n hp ->(forall off,List.In off offsets ->a<>(msg+n2w off)%w) ->memory t a=memory s a) ->YaV t bs tx msg fence first owns.
Proof.
intros Fields Region(h&old&fresh&warm&H&Ah&Hi&BsFit&TxFit&Floor&Top&First&Bs&Ts&Block&Tx&Warm&Gr&Unique&Bounds)Ptr Stop Al Span BG TG Dom Byte Keep.
unfold Yn in H;rewrite Ptr in H;injection H as<-.
assert(Off:forall i,i<=168 ->w2n(msg+n2w i)%w=w2n msg+i)by(intros;rewrite Yq by(pose proof(w2n_lt hp);lia);reflexivity).
assert(Range:forall i,List.In i offsets ->i<=168)by(intros i I;exact(proj1(Fields i I))).
assert(Before:forall a,w2n a+8<=w2n msg ->memory t a=memory s a).
{ intros a L;apply Keep;[lia|intros i J Eq;apply(f_equal w2n)in Eq;rewrite Off in Eq by exact(Range i J);lia]. }
exists stop,old,fresh,warm;split;[exact Stop|split;[exact Al|split;[lia|split;[exact BsFit|split;[exact TxFit|split;[exact Floor|split;[exact Top|split;[lia|]]]]]]]].
split;[rewrite BG;exact Bs|split;[rewrite TG;exact Ts|]].
split.
- apply(transfer_table_bindings s t bs _ _ 80 ltac:(pose proof(w2n_lt hp);lia));[|split;[exact Dom|intros x[L E];apply Before;lia]|exact Block].
intros row I;apply in_app_or in I as[I|[<-|[]]];[exact(YjB _ _ block_rows_checked _ I)|reflexivity].
- split.
+apply(transfer_table_bindings s t tx _ _ 72 ltac:(pose proof(w2n_lt hp);lia));[|split;[exact Dom|intros x[L E];apply Before;lia]|exact Tx].
intros row I;unfold tx_rows in I;cbn[List.In]in I;repeat destruct I as[<-|I];try contradiction;reflexivity|| (vm_compute;discriminate).
+split.
*assert(Move:forall row item,List.In row message_access_rows ->YaU s msg row item ->YaU t msg row item).
{ intros row item[<-|[<-|[]]] ((D&Word) &Len&Str);split;try exact(conj Len Str);split;try(now rewrite Dom);unfold Yl;rewrite Keep;try exact Word.
all:cbn[record_offset];try(rewrite Off by lia;lia);intros i J Eq;apply(f_equal w2n)in Eq;specialize(Fields i J);rewrite !Off in Eq by lia;lia. }
clear -Warm Move;induction Warm as[|row item more tail R Rs IH];[constructor|constructor;[apply Move;[now left|exact R]|apply IH;intros;apply Move;[now right|assumption]]].
*split;[|split;[exact Unique|intros b len O;specialize(Bounds b len O);lia]].
apply(YyO s t hp stop _ _ Gr(proj1 Span)Dom Byte);intros r b len a I Seg[Low End].
destruct(proj1 Gr r I)as(Ready&Apart);pose proof(Ydw s hp r b len Ready Seg)as(_&Bound).
apply Keep;[lia|intros i J Eq;specialize(Apart fence(w2n first-w2n fence)b len Region Seg);unfold YU in Apart;apply(f_equal w2n)in Eq;rewrite Off in Eq by exact(Range i J);pose proof(Range i J);lia].
Qed.
Lemma Yd7Z {F}(s t:state 64 F)bs tx msg fence first(owns:word 64->N->Prop)hp stop:owns fence(w2n first-w2n fence) ->YaV s bs tx msg fence first owns ->Yn s hp ->Yn t stop ->aligned 3 stop ->w2n hp<=w2n stop<=w2n Yy ->FLOOKUP(globals t)(strlit "bs")=FLOOKUP(globals s)(strlit "bs") ->FLOOKUP(globals t)(strlit "ts")=FLOOKUP(globals s)(strlit "ts") ->memaddrs t=memaddrs s ->be t=be s ->(forall a,w2n a+8<=w2n hp ->(forall off,List.In off[104;112;120;168] ->a<>(msg+n2w off)%w) ->memory t a=memory s a) ->YaV t bs tx msg fence first owns.
Proof. apply(Yd7Y s t bs tx msg fence first owns hp stop[104;112;120;168]);intros i[<-|[<-|[<-|[<-|[]]]]];lia. Qed.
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
Import QAw.
Open Scope N_scope.
Import QZ QT.
Import FrameIterationWork QeG.
Import Qww Qa7 Qa2 Qa3 QJ.
Import Qa4 ProtectedGlobal.
Import QQ Qaa Qab.
Local Opaque evaluate.
Import QaH Qaf.
Import SourceSemantics.
Import QbK QiB Qdx Qbf Qdb Qap Qch Qaa.
Import asm.
Import panLang.
Import Qig.
Import Parameters.
Import SourceSemantics Parameters.
Import QHK QyN QZJ QaQ QaN5 QacF.
Import asm.
Import panLang.
Import Q2D QacP QacW Qae Qdw Qa4 Qap.
Lemma delegated_result_away {F}(en:state 64 F)ev msg addr initial:mapped en ->FLOOKUP(globals en)(strlit "ev")=Some(ValWord ev) ->Yer ev ->Yl en ev 112=panSem.Word msg ->(forall i,List.In i[104;112;120;168] ->addr<>(msg+n2w i)%w) ->(forall i,i<=192 ->addr<>(ev+n2w i)%w) ->Yez YaN en(YnW addr initial)YpI.
Proof.
intros M Ev Cells V Away Below.
refine(YAr _ _ _(YyH addr initial)Y5b _ _ _ _ delegated_stores_checked).
- intros p H s o z Visit Val E Good;unfold Y5b in H;apply Bool.orb_true_iff in H as[Pure|Direct].
+exact(YyH _ _ _ _(YdJ _(@Yh3 _)p Pure s z o(YN _ _(proj1 M)_ _ Visit)E)Val).
+destruct p;try discriminate Direct;unfold YnW in*;rewrite(Yd6y en s z ev msg addr _ _ o M Ev Cells V Away Below Visit Direct E);exact Val.
- intros p f args Bad;discriminate Bad.
Qed.
Example delegated_tail_keys:forallb(fun k=>call_global_check k(preserves_key k 0)YpI)(map strlit["bs";"ts";"heap_ptr"])=true.
Proof. vm_compute;reflexivity. Qed.
Theorem Yd7a {F}(en s t:state 64 F)child bs tx msg fence first owns:mapped en ->FLOOKUP(globals en)(strlit "ev")=Some(ValWord child) ->Yer child ->YH child ->Yl en child 112=Word msg ->reached YaN en YpI s ->owns fence(w2n first-w2n fence) ->YaV s bs tx msg fence first owns ->evaluate(YpI,s)=(None,t) ->YaV t bs tx msg fence first owns.
Proof.
intros M Ev Cells Fr Link At Reg G Run;pose proof G as(hp&old&fresh&warm&Ptr&Al&Hi&_).
assert(Keys:forall k,List.In k(map strlit["bs";"ts";"heap_ptr"]) ->FLOOKUP(globals t)k=FLOOKUP(globals s)k).
{ intros k In;pose proof delegated_tail_keys as Checks;rewrite forallb_forall in Checks;specialize(Checks k In).
exact(YbU k _(YbM k 0)YpI Checks s t _(YN _ _(proj1 M)_ _ At)Run). }
pose proof(evaluate_invariants _ _ _ _ Run)as(Dom&_&Byte&_).
refine(Yd7Z s t bs tx msg fence first owns hp hp Reg G Ptr _ Al(conj(N.le_refl _)Hi) (Keys _ ltac:(now left)) (Keys _ ltac:(right;now left))Dom Byte _).
- unfold Yn;rewrite Keys by(cbn;tauto);exact Ptr.
- intros a Fit Away.
assert(Below:forall i,i<=192 ->a<>(child+n2w i)%w).
{ intros i I Eq;apply(f_equal w2n)in Eq;rewrite Yq in Eq by(pose proof(proj1 Cells);lia);pose proof(proj1 Fr);change(w2n hp<=scratchStart)in Hi;lia. }
exact(delegated_result_away en child msg a(memory s a)M Ev Cells Link Away Below s _ t At eq_refl Run Logic.I).
Qed.
End QacX.
Module QacY.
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
Import QaM Qar Qwt Qav QG Qlc Qaq QiZ QCF Quj QAR Qf7.
Import FrameIterationWork Qa3.
Import QCl Qai Qcc.
Definition Yd7b(p:prog 64):=match p with panLang.Call _ f _|DecCall _ _ f _ _=>bool_decide(f=strlit "compute_jumpdests")|_=>false end.
Example bitmap_no_arena_writer:forallb(YaD Yd7b Ynx)(functions guestAst)=true.
Proof. vm_compute;reflexivity. Qed.
Example bitmap_no_initializer:forallb(YaD Yd7b Ykd)(functions guestAst)=true.
Proof. vm_compute;reflexivity. Qed.
Theorem Yd7c {F}(start s:state 64 F)p args lower:mapped start ->base_addr start=n2w sourceBase ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->YJ p(strlit "compute_jumpdests")args ->reached QG.entry_call start p s ->lower<=clock s ->YZ s.
Proof.
intros M B U P Site At Time;apply(Yld Yd7b start s p lower bitmap_no_arena_writer bitmap_no_initializer);try assumption.
- reflexivity.
- reflexivity.
- vm_compute;reflexivity.
- destruct tag;reflexivity.
- intros;reflexivity.
- destruct p;cbn[YJ]in Site;try contradiction;destruct Site as[->_];reflexivity.
Qed.
End QacY.
Module QacZ.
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
Import QAw.
Open Scope N_scope.
Import QZ QT.
Import FrameIterationWork QeG.
Import Qww Qa7 Qa2 Qa3 QJ.
Import Qa4 ProtectedGlobal.
Import QQ Qaa Qab.
Local Opaque evaluate.
Import QaH Qaf QG.
Import SourceSemantics.
Import QbK Qaq QiB Qac Qdx Qbf Qdb Qap Qch Qaa.
Import asm.
Import panLang.
Import Qig.
Import Parameters.
Import QY.
Import SourceSemantics Parameters.
Import QHK QyN QZJ QaQ QaN5 QacF.
Import asm.
Import panLang.
Import Q2D QacW Qae Qdw Qa4 Qac Qap QacY QaEt QaAM Qmx Qai QQ Qa5r QaU.
Lemma bitmap_keeps_heap_word {F}(start s:state 64 F)lower addr:mapped start ->base_addr start=n2w sourceBase ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->reached QG.entry_call start Ygq s ->lower<=clock(snd(evaluate(Ygq,s))) ->w2n addr<scratchStart ->forall initial site args,YJ site(strlit "compute_jumpdests")args ->YcR Ygq s(YnW addr initial)site(strlit "compute_jumpdests")args.
Proof.
intros M B U P Root Time Low initial site args Here u b ls rt r t At Prior Enter Run Flow.
pose proof(reached_trans _ _ _ _ _ _ Root At)as Site;pose proof(path_mapped _ _ _ _ M Site)as Mu.
pose proof(YaP _ _ _ _ At)as Cut;destruct(evaluate(site,u))as[res final]eqn:E in Cut;cbn[snd]in Cut;pose proof(evaluate_clock _ _ _ _ E)as Clock.
destruct(Yd7c start u site args lower M B U P Here Site ltac:(lia))as(hp&fp&sp& (_&Fp&Sp) &_&_&Floor&Order&_).
destruct r as[[| | | |v|tag x|evt]|];try contradiction.
2:{ change(tag=strlit "EvmErr")in Flow;subst tag;destruct Enter as(vs&_&Look&_);rewrite(proj1 Mu)in Look.
exfalso;exact(Yn9 6 _ bitmap_no_error _ _ _ _ Look(set_locals ls(dec_clock u))t x(proj1 Mu)Run). }
destruct(YbVY u t args b ls rt v Mu Enter Run)as(len& -> &Len&Fit).
destruct(Y44(set_locals ls(dec_clock u))t len fp sp v(proj1 Mu)Len Fit Fp Sp Order Run)as(bm&_&Lo&_&_&Keep);unfold YnW in*;rewrite Keep;[exact Prior|left;lia].
Qed.
Example dispatch_tail_keys:forallb(fun k=>call_global_check k(preserves_key k 6)Ygq)(map strlit["bs";"ts";"heap_ptr"])=true.
Proof. vm_compute;reflexivity. Qed.
Theorem Yd7d {F}(start en s t:state 64 F)lower child bs tx msg fence first owns rv:mapped start ->base_addr start=n2w sourceBase ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->reached QG.entry_call start YaN en ->FLOOKUP(globals en)(strlit "ev")=Some(ValWord child) ->Yer child ->YH child ->Yl en child 112=Word msg ->reached YaN en Ygq s ->owns fence(w2n first-w2n fence) ->YaV s bs tx msg fence first owns ->evaluate(Ygq,s)=(Some(panSem.Return rv),t) ->lower<=clock t ->YaV t bs tx msg fence first owns.
Proof.
intros M B U P Root Ev Cells Fr Link At Reg G Run Time.
pose proof(path_mapped _ _ _ _ M Root)as Me;pose proof G as(hp&old&fresh&warm&Ptr&Al&Hi&_).
assert(Keys:forall k,List.In k(map strlit["bs";"ts";"heap_ptr"]) ->FLOOKUP(globals t)k=FLOOKUP(globals s)k).
{ intros k In;pose proof dispatch_tail_keys as Checks;rewrite forallb_forall in Checks;specialize(Checks k In).
exact(YbU k _(YbM k 6)Ygq Checks s t _(YN _ _(proj1 Me)_ _ At)Run). }
pose proof(evaluate_invariants _ _ _ _ Run)as(Dom&_&Byte&_).
refine(Yd7Z s t bs tx msg fence first owns hp hp Reg G Ptr _ Al(conj(N.le_refl _)Hi) (Keys _ ltac:(now left)) (Keys _ ltac:(right;now left))Dom Byte _).
- unfold Yn;rewrite Keys by(cbn;tauto);exact Ptr.
- intros a Fit Away.
assert(Below:forall i,i<=192 ->a<>(child+n2w i)%w)by(intros i I Eq;apply(f_equal w2n)in Eq;rewrite Yq in Eq by(pose proof(proj1 Cells);lia);pose proof(proj1 Fr);change(w2n hp<=scratchStart)in Hi;lia).
assert(Kept:Yez Ygq s(YnW a(memory s a))Ygq).
{ refine(YAr _ _ _(YyH a(memory s a))Y5b _ _ _ _ dispatch_final_check).
- intros p H u o z Visit Val E Good;unfold Y5b in H;apply Bool.orb_true_iff in H as[Pure|Direct].
+exact(YyH _ _ _ _(YdJ _(@Yh3 _)p Pure u z o(YN _ _(proj1 Me)_ _(reached_trans _ _ _ _ _ _ At Visit))E)Val).
+destruct p;try discriminate Direct;unfold YnW in*;rewrite(Yd6y en u z child msg a _ _ o Me Ev Cells Link Away Below(reached_trans _ _ _ _ _ _ At Visit)Direct E);exact Val.
- intros site f args Name Here;apply bool_decide_spec in Name;subst f;apply(bitmap_keeps_heap_word start s lower a M B U P(reached_trans _ _ _ _ _ _ Root At));[now rewrite Run|change(w2n hp<=scratchStart)in Hi;lia|exact Here]. }
exact(Kept s _ t(reached_root _ _)eq_refl Run Logic.I).
Qed.
End QacZ.
Module Qaca.
Import QaD Qai.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ QaM Qdc QU ProtectedGlobal.
Open Scope N_scope.
Import Parameters.
Import QQ QY QgW QaX QG.
Import SourceSemantics.
Import Qac Qah QaT QG.
Local Opaque guestAst Yi.
Import lemmas.
Import QU Qac QhI Qan QbY Qab Qat QfS Qa9 QcH Qau.
Import alignment.
Import alignment.
Import Qba Qdw Qb3 QacO Q0d QacP QF0 Qhl.
Lemma Ytv(key stop:word 64)(owns:word 64->N->Prop):aligned 3 key ->w2n key+24<=w2n stop ->forall a,YcI key 20 a ->exists b len,Yai owns key stop b len/\YD b len a.
Proof.
intros Al Fit a(j&J& ->);exists key,(w2n stop-w2n key);split;[right;auto|].
unfold YD;rewrite(YoW key 20 j ltac:(pose proof(w2n_lt stop);lia)J).
apply aligned_w2n in Al;change(w2n key mod 8=0)in Al;pose proof(N.div_mod(w2n key)8 ltac:(discriminate));lia.
Qed.
Theorem Yd7e input ctxt s0 k sys warmed fin key stop lower bs pl rows n bo arr tx log builder msg fence first:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in reached QG.entry_call start(Yh guestFn_process_unchecked_system_transaction)sys ->reached(Yh guestFn_process_unchecked_system_transaction)sys Yki warmed ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->lower<=clock(snd(evaluate(Yh guestFn_process_unchecked_system_transaction,sys))) ->let base:=YS bs pl rows n bo arr tx log builder fence first in let owns:=Yai base key stop in YaV warmed bs tx msg fence first owns ->Yaj bs tx ->w2n YG<=w2n bs ->Ya warmed(strlit "daddr")key ->aligned 3 key ->w2n key+24<=w2n stop ->evaluate(Yki,warmed)=(None,fin) ->exists post last,reached Yki warmed YpI post/\evaluate(YpI,post)=(None,last) /\Yj fin=Yj last/\YaV post bs tx msg fence first owns.
Proof.
intros D start Sys At U P Time base owns G Order Floor K Al Gap Run.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YQ guestAst _ s0 D)]).
pose proof(path_mapped _ _ _ _ M(reached_trans _ _ _ _ _ _ Sys At))as Mw.
pose proof(reached_root Yki warmed)as Self;rewrite delegated_result_site in Run,Self.
destruct(YCz _ _ _ _ _ _ _ _ _ Self Run)as(vs&b&ls&sh&val&ef&last&Args&Look&Entry&Call&Shape&Resume&Tail& ->).
cbn[extra.OPT_MMAP eval]in Args;rewrite K in Args;injection Args as<-.
assert(Fn:FLOOKUP Yi(strlit "ext_code_of")=Some([(strlit "addr",One)],(Yh guestFn_ext_code_of,Comb[One;One])))by(vm_compute;reflexivity).
unfold lookup_code in Look;rewrite(proj1 Mw),Fn in Look;destruct(_&&_)%bool in Look;[injection Look as<- <- <-|discriminate Look].
lazymatch type of Call with evaluate(_,?ex)=_=>pose proof(Yd7L input ctxt s0 k sys ex ef key val lower bs pl rows n bo arr tx log builder msg fence first owns(fun b n O=>or_introl O)D Sys(reached_trans _ _ _ _ _ _ At Entry)U P Time G Order Floor eq_refl ltac:(pose proof(w2n_lt stop);lia) (Ytv key stop base Al Gap)Call)as End end.
eexists;exists last;split;[exact Resume|split;[exact Tail|split;[reflexivity|exact End]]].
Qed.
End Qaca.
Module Qacb.
Import QaD QaU Qai.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ QaM Qdc ProtectedGlobal.
Open Scope N_scope.
Import Parameters.
Import QQ QY QgW QaX QG.
Import SourceSemantics.
Import Qac Qah QaT QaL QG.
Local Opaque guestAst Yi.
Import lemmas.
Import Qaw QZ Qac QhI Qan QbY Qab Qat QfS Qa9.
Import alignment.
Import alignment.
Import Qba Qdw Qb3 Qhl Qig Qbr Qm6 QacU Q6W QacX QacZ QacT Qaca Qch Qap Ql4 Q2D QMR.
Theorem Yd7f input ctxt s0 k sys en gate ended raised rv lower child bs pl rows n bo arr tx log builder msg fence first:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in reached QG.entry_call start(Yh guestFn_process_unchecked_system_transaction)sys ->reached(Yh guestFn_process_unchecked_system_transaction)sys YaN en ->reached YaN en Yf1 gate ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->lower<=clock(snd(evaluate(Yh guestFn_process_unchecked_system_transaction,sys))) ->FLOOKUP(globals en)(strlit "ev")=Some(ValWord child) ->Yer child ->YH child ->Yl en child 112=Word msg ->Ydg gate bs pl rows n bo arr tx log builder msg fence first ->Yaj bs tx ->w2n YG<=w2n bs -> (raised=false ->YdH gate child msg) ->evaluate(Yf1,gate)=(YdZ raised rv,ended) ->Ydg ended bs pl rows n bo arr tx log builder msg fence first.
Proof.
intros D start Sys Entry At U P Time Ev Cells Fr Link G Order Floor Handle Run.
set(base:=YS bs pl rows n bo arr tx log builder fence first).
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YQ guestAst _ s0 D)]).
pose proof(reached_trans _ _ _ _ _ _ Sys Entry)as Root;pose proof(path_mapped _ _ _ _ M Root)as Me;pose proof(path_mapped _ _ _ _ Me At)as Mg.
destruct raised;[exact(Yd7X gate ended rv bs tx msg fence first base Mg G Run)|].
assert(Tm:lower<=clock ended)by(pose proof(YaP _ _ _ _(reached_trans _ _ _ _ _ _ Entry At))as C;rewrite Run in C;cbn[snd]in C;lia).
assert(Reg:base fence(w2n first-w2n fence))by(right;auto).
assert(Finish:forall u,reached YaN en Ygq u ->evaluate(Ygq,u)=(Some(panSem.Return rv),ended) ->YaV u bs tx msg fence first base ->YaV ended bs tx msg fence first base).
{ intros u Visit End Gu;exact(Yd7d start en u ended lower child bs tx msg fence first base rv M(Yaa _ _ _ D)U P Root Ev Cells Fr Link Visit Reg Gu End Tm). }
destruct(YJM gate ended false rv bs tx msg fence first base Mg G Run)as[(_&Visit&End)|(end_arm&key&stop&copied&last&Where&Rest&Frame&K& (Al&Gap&Obs) &Gc&Exit)].
- apply(Finish gate(reached_trans _ _ _ _ _ _ At Visit)End G).
- change(reached Yf1 gate Ygq end_arm/\evaluate(Ygq,end_arm)=(Some(panSem.Return rv),ended))in Exit;destruct Exit as(Next&End).
apply(Finish end_arm(reached_trans _ _ _ _ _ _ At Next)End).
set(owns:=Yai base key stop);pose proof(path_mapped _ _ _ _ Mg Where)as Mc.
destruct(YNJ gate copied child bs tx msg fence first base key stop Fr G(Handle eq_refl)Obs)as(tab&Ec&Wc&Field).
assert(Slot:Yan copied child 168 tab)by(split;[exact(Ycr copied child 168 Mc Fr ltac:(lia)eq_refl)|exact Wc]).
destruct(Yd7R copied last child tab key bs tx msg fence first owns Mc Fr K Ec Slot Field Gc ltac:(left;left;left;left;auto)ltac:(left;left;right;auto) (or_introl Reg)ltac:(pose proof(w2n_lt stop);lia) (Ytv key stop base Al Gap)Rest)as(warmed&fin&Warm&Tail&Eq&Kw&Gw).
pose proof(reached_trans _ _ _ _ _ _ At(reached_trans _ _ _ _ _ _ Where Warm))as Site.
destruct(Yd7e input ctxt s0 k sys warmed fin key stop lower bs pl rows n bo arr tx log builder msg fence first D Sys(reached_trans _ _ _ _ _ _ Entry Site)U P Time Gw Order Floor Kw Al Gap Tail)as(post&z&Stores&Done&Back&Gz).
pose proof(Yd7a en post z child bs tx msg fence first owns Me Ev Cells Fr Link(reached_trans _ _ _ _ _ _ Site Stores) (or_introl Reg)Gz Done)as Good.
change(YaV(Yj end_arm)bs tx msg fence first base);rewrite Frame,Eq,Back.
exact(YC8 z bs tx msg fence first owns base(fun b l O=>or_introl O)Good).
Qed.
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
Import QAw.
Open Scope N_scope.
Import QN QT.
Import FrameIterationWork QeG.
Import Qww Qa7 Qa2 Qa3 QJ.
Import ProtectedGlobal.
Import QQ Qab.
Local Opaque evaluate.
Import QaH Qaf QG.
Import SourceSemantics.
Import Qah Qak Qag QiB Qdx Qap.
Import asm.
Import panLang.
Import Qig.
Import Parameters.
Import QY Qah Qaw.
Import SourceSemantics Parameters.
Import QHK QyN QZJ QhA QaMx QAl QaN4 Qln QaMy Qc1 Qh9 QhW Qc7 QaEq QaQ.
Theorem Yd7g input ctxt s0 k en st last rv nib addr:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in reached QG.entry_call start YaN en ->reached YaN en after_block_read st ->scratchStart<=w2n addr ->YgY en addr ->FLOOKUP(globals st)YaF=Some(ValWord nib) ->w2n nib+64<=w2n addr ->evaluate(after_block_read,st)=(Some(panSem.Return rv),last) ->memory last addr=memory st addr.
Proof.
intros D start Root Sub Floor Order Nib Below Run.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YQ guestAst _ s0 D)]).
pose proof(Yaa _ _ _ D)as Base.
pose proof(YN _ _(proj1 M)_ _(reached_trans _ _ _ _ _ _ Root Sub))as C.
apply(YkW st last addr rv C);[|exact Run];split.
- intros site f xs Sem Here;unfold YcvG in Sem;apply Bool.orb_true_iff in Sem as[H|H];apply bool_decide_spec in H;subst f;intros u b ls rt r t At Prior Enter E Flow;pose proof(reached_trans _ _ _ _ _ _ Sub At)as Visit.
+refine(YbqI start en u t site xs b ls rt r M Base Root Visit Here Enter E Flow(Yjx addr(memory st addr))_ Prior);intros a Eq;change(a=addr)in Eq;subst;exact Floor.
+pose proof(reached_trans _ _ _ _ _ _ Root Visit)as All;assert(Lane:=YcPv start u site xs _ ls rt M Base All Here Enter).
destruct(Order _ _ Visit(YbrH _ _ _ Here(or_intror eq_refl)))as[(lo&hi&_&Sp&Bound)(hp&fp&sp&Ptr&Ordered)].
assert(Arenas:YcPI(set_locals ls(dec_clock u))addr).
{ destruct(proj2 Ptr)as(_&S);change(FLOOKUP(globals u)(strlit "scratch_ptr")=Some(ValWord sp))in S.
rewrite S in Sp;injection Sp as<-;exists hp,fp,sp;exact(conj Ptr(conj Ordered(proj2 Bound))). }
assert(Fields:YcPH(set_locals ls(dec_clock u))).
{ split;[|exact Lane];intros i e field_state val In Seen Read.
assert(Cs:code u=Yi)by exact(YN _ _(proj1 M)_ _ All).
pose proof Enter as(vs&Args&Look&Tick);pose proof(Yal _ _ _ _ _ _ _ _ _ Cs decoder_code Look)as Eq;subst b.
exact(YcPS start u field_state site xs _ ls rt i e val(proj1 M) (YXh input ctxt s0 k D)All Here Enter Seen Read). }
unfold YnW in*;rewrite(YcPK start u t site xs b ls rt r addr M Base All Here Enter Floor Arenas Fields E Flow);exact Prior.
- intros site u f xs b ls rt At Here Fixed Enter;apply bool_decide_spec in Fixed;subst f.
pose proof(proj2(Yaf YaF Yr6(proj1 witness_nibble_key)_ _ _ _ C(proj2 witness_nibble_key)At))as G.
apply(Ycvm st u site xs b ls rt nib addr C At Here Enter);[rewrite G;exact Nib|exact Below].
Qed.
End Qacc.
Module Q21.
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
Import Qd4 QaKy Qfd Qan QkH Qqp Qlc Qaq Qab Qag Qav Qbs QJ QG Qak QmQ QN QT Qmo Qbq Qar QzR Qae QQ QaS Qc1 Qjp QaA.
Open Scope N_scope.
Local Opaque evaluate Yi.
Local Example cache_init_workspace_checks:forallb(YaD YAA YI1)(functions guestAst)=true/\ forallb(YaD YAA writer_family)(functions guestAst)=true.
Proof. vm_compute;split;reflexivity. Qed.
Local Lemma Yd7h {F} a b(s u:state 64 F)p:code s=Yi ->YAA(Seq a b)=false ->excludes_site YAA YI1 a=true ->YAA p=true ->reached(Seq a b)s p u ->exists t,evaluate(a,s)=(None,t) /\reached b t p u.
Proof.
intros C Off A Mark Path.
destruct(Ya3 _ _ _ _ Path)as[(<- & <-)|(q&t&Edge&Rest)];[congruence|].
inversion Edge;subst;[pose proof(YaR _ _(proj1 cache_init_workspace_checks)_ _ _ _ C A Rest);congruence|eauto].
Qed.
Theorem Yd7i {F}(start u:state 64 F):mapped start ->base_addr start=n2w sourceBase ->reached QG.entry_call start(Yh guestFn_state_init)u ->exists ws,Yn u ws/\w2n YG<=w2n ws/\ (forall key,FLOOKUP(globals(YcC start))(strlit "mpt_key_scratch")=Some(ValWord key) ->w2n key+16<=w2n ws) /\ (exists nib,FLOOKUP(globals(YcC start))YaF=Some(ValWord nib) /\ FLOOKUP(globals u)YaF=Some(ValWord nib) /\w2n nib+64<=w2n ws/\ (forall digits,Yn(YcC start)digits ->w2n nib+64<=w2n digits)).
Proof.
intros M Base Visit;pose proof state_init_signature as Mark.
destruct(Ya3 _ _ _ _ Visit)as[(Bad&_)|(q&t&Edge&Tail)];[discriminate Bad|].
inversion Edge;subst.
match goal with E:QJ.entry_call _ _ _ _ _ _|- _=>destruct E as(vs&Args&Look&Fuel)end.
cbn[extra.OPT_MMAP]in Args;injection Args as<-.
unfold lookup_code in Look;rewrite(proj1 M),entry_declaration in Look.
destruct(_&&_)%bool in Look;[|discriminate Look];injection Look as PC LS RT;subst.
set(entry:=set_locals FEMPTY(dec_clock start)).
change(reached(Seq YgO(Seq YnI(Seq Yn3(Seq mpt_ssz_start(Seq YD5 YGr)))))entry(Yh guestFn_state_init)u)in Tail.
assert(M0:mapped entry)by exact M.
destruct(Yd7h YgO _ entry u _(proj1 M0)eq_refl eq_refl Mark Tail)as(a&Mem&T1).
pose proof(YI _ _ _ _ Mem M0)as Ma.
pose proof(Yzy entry a M0 Base Mem)as Aa.
destruct(Yd7h YnI _ a u _(proj1 Ma)eq_refl eq_refl Mark T1)as(b&Sha&T2).
pose proof(YI _ _ _ _ Sha Ma)as Mb.
destruct(Yd7h Yn3 _ b u _(proj1 Mb)eq_refl eq_refl Mark T2)as(c&Sponge&T3).
pose proof(YI _ _ _ _ Sponge Mb)as Mc.
assert(SpongeTail:reached YGs c(Yh guestFn_state_init)u)by exact T3.
pose proof(Ybxj entry a b c M Base Mem Sha Sponge)as Floor.
destruct permanent_sponge_checks as(Closed&Early&Marks&Pure).
assert(NoInit:forall p s args,reached YGs c p s ->YJ p(strlit "mem_init")args ->False).
{ intros p s args Site Here;pose proof(YaR _ _ Closed _ _ _ _(proj1 Mc)Early Site)as No.
destruct p;cbn[YJ]in Here;try contradiction;destruct Here as[->_];discriminate No. }
destruct(Yom YGs c(w2n YG)(proj1 Mc)NoInit YAA(proj2 cache_init_workspace_checks)Marks Pure Floor _ u SpongeTail Mark)as(ws&W&WLo&Wh).
destruct(Yd7h mpt_ssz_start _ c u _(proj1 Mc)eq_refl eq_refl Mark T3)as(d&Ssz&T4).
pose proof(YI _ _ _ _ Ssz Mc)as Md.
destruct(Yd7h YD5 _ d u _(proj1 Md)eq_refl eq_refl Mark T4)as(e&Mpt&T5).
assert(Arenas:forall p(x y:state 64 F),arena_check YA8 p=true ->mapped x ->YZ x ->evaluate(p,x)=(None,y) ->YZ y).
{ intros p x y Safe Map A Run;exact(YwS _ YK5 p Safe x y None Map A Run Logic.I). }
pose proof(Arenas YnI a b ltac:(vm_compute;reflexivity)Ma Aa Sha)as Ab.
pose proof(Arenas Yn3 b c ltac:(vm_compute;reflexivity)Mb Ab Sponge)as Ac.
destruct(Arenas mpt_ssz_start c d ltac:(vm_compute;reflexivity)Mc Ac Ssz)as(hp&fp&sp& (Ptr&_) &_&Hi&_).
destruct(YcIP d e hp(proj1 Md)Ptr Hi Mpt)as(out&_&Stable).
destruct(Stable YAA(proj2 cache_init_workspace_checks)_ u T5 Mark)as(Val&q&Q&Bound&Max).
change(Yn u q)in Q;unfold Yn in Q,W;rewrite W in Q;injection Q as<-.
assert(Startup:YcC start=e).
{ unfold YcC;cbn[List.fold_left];fold entry;rewrite Mem;cbn[snd];rewrite Sha;cbn[snd];rewrite Sponge;cbn[snd];rewrite Ssz;cbn[snd];rewrite Mpt;reflexivity. }
pose proof(YI _ _ _ _ Mpt Md)as Me.
assert(Nibble:exists nib,FLOOKUP(globals e)YaF=Some(ValWord nib) /\YaJ(w2n nib+64)(globals e)).
{ destruct(YbP _ _ _ _ _ Mpt Logic.I)as(vs&pc&ls&sh&val&z&Args&Look&Run&_& ->).
assert(Fn:FLOOKUP Yi(strlit "mpt_init")=Some([],(Yh guestFn_mpt_init,One)))by(vm_compute;reflexivity).
pose proof(Yal _ _ _ _ _ _ _ _ _(proj1 Md)Fn Look)as ->.
exact(YcTu(set_locals ls(dec_clock d))z hp val(proj1 Md)Ptr Hi Run). }
destruct mpt_scratch_checks as(_&_&Excluded&Clean&Checked&NoHeapWrites).
exists ws;split;[exact W|split;[exact WLo|split]].
- intros key Name;rewrite Startup in Name.
destruct mpt_index_checks as(Keep&Safe&_).
pose proof(proj2(Yaf _ _ Keep _ _ _ _(proj1 Me)Safe T5))as Same.
rewrite Same,Name in Val;injection Val as<-;exact Bound.
- destruct Nibble as(nib&Binding&NibFloor).
destruct nibble_key_checked as(NibClosed&After&_).
exists nib;split;[now rewrite Startup|split].
{ rewrite(proj2(Yaf _ _ NibClosed _ _ _ _(proj1 Me)After T5));exact Binding. }
split.
+assert(NoMemInit:forall p s args,reached YGr e p s ->YJ p(strlit "mem_init")args ->False).
{ intros p s args At Call.
pose proof(YaR _ _ Excluded _ _ _ _(proj1 Me)Clean At)as No.
destruct p;cbn[YJ]in Call;try contradiction;destruct Call as[->_];discriminate No. }
destruct(Yom YGr e(w2n nib+64)(proj1 Me)NoMemInit YAA(proj2 cache_init_workspace_checks)Checked NoHeapWrites NibFloor _ u T5 Mark)as(last&Here&Lo&_).
change(Yn u last)in Here;unfold Yn in Here;rewrite W in Here;injection Here as<-;exact Lo.
+intros digits H.
rewrite Startup in H;unfold Yn in H.
destruct NibFloor as(front&NibHeap&NibSpace&_).
rewrite H in NibHeap;injection NibHeap as<-;exact NibSpace.
Qed.
Theorem Yd7j {F}(start u:state 64 F):mapped start ->base_addr start=n2w sourceBase ->reached QG.entry_call start(Yh guestFn_state_init)u ->exists ws,Yn u ws/\w2n YG<=w2n ws/\ (forall key,FLOOKUP(globals(YcC start))(strlit "mpt_key_scratch")=Some(ValWord key) ->w2n key+16<=w2n ws) /\ (exists nib,FLOOKUP(globals(YcC start))YaF=Some(ValWord nib) /\ FLOOKUP(globals u)YaF=Some(ValWord nib) /\w2n nib+64<=w2n ws).
Proof.
intros M Base Visit;destruct(Yd7i start u M Base Visit)as(ws&Heap&Sponge&Key&nib&Nib&Local&Space&Earlier).
exists ws;split;[exact Heap|split;[exact Sponge|split;[exact Key|]]].
exists nib;exact(conj Nib(conj Local Space)).
Qed.
End Q21.
Module QnM.
Import Base.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics.
Import Q21 Qc1 Qjp QkH Qd4 Qbd Qa6 QfE Qg8 QbG QQ QG Qaf QJ QN QT Qah Qaw Qag Qdi QaA Qak Qab QY QaW QbW QaY.
Open Scope N_scope.
Local Opaque evaluate.
Local Transparent Yi.
Local Example state_init_keeps_nibble_pointer:keeps_key YaF YsS(Yh guestFn_state_init)=true.
Proof. vm_compute;reflexivity. Qed.
Theorem Y3s input ctxt s0 k st:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in reached QG.entry_call start Yev st ->FLOOKUP(globals st)YaF=FLOOKUP(globals(YcC start))YaF.
Proof.
intros D start Site.
assert(M:mapped start).
{ split;[change(code s0=Yi);unfold Yi;exact(evaluate_decls_functions _ guestAst s0 D)|change(memaddrs s0=ordinaryDomain);exact(YQ guestAst _ s0 D)]. }
destruct(YkM _ _ _ _ _ initialized_tail_parent(proj1 M)Site eq_refl)as(pre&P&Edge).
rewrite initialize_then_tail_shape in Edge;destruct(seq_child_cases _ _ _ _ _ Edge)as[[Bad _]|[_ Returned]].
{ assert(N:Yev<>discard "state_init" YFS)by(vm_compute;discriminate);exfalso;apply N;exact Bad. }
destruct(YbP _ _ _ _ _ Returned Logic.I)as(vs&body&ls&sh&v&last&Args&Look&Run&_& ->).
assert(C:code pre=Yi)by exact(YN _ _(proj1 M)_ _ P).
assert(Fn:FLOOKUP Yi(strlit "state_init")=Some( [(strlit "nodedb",One);(strlit "state_root",One);(strlit "codedb",One)],(Yh guestFn_state_init,One)))by(vm_compute;reflexivity).
pose proof(Yal _ _ _ _ _ _ _ _ _ C Fn Look)as ->.
assert(At:reached QG.entry_call start(Yh guestFn_state_init)(set_locals ls(dec_clock pre))).
{ eapply reached_child;[eapply reached_child;[exact P|rewrite initialize_then_tail_shape;apply seq_left_run]|].
apply called_run with(rt:=sh);exists vs;split;[exact Args|split;[exact Look|]].
exact(YkD _ _ _ _ Returned). }
destruct(Yd7j start _ M(Yaa _ _ _ D)At)as(_&_&_&_& (nib&Startup&Binding&_)).
change(FLOOKUP(globals last)YaF=FLOOKUP(globals(YcC start))YaF).
pose proof(Yao _ _(proj1 nibble_key_checked) (Yh guestFn_state_init,set_locals ls(dec_clock pre))C state_init_keeps_nibble_pointer _ _ Run)as Keep.
exact(eq_trans Keep(eq_trans Binding(eq_sym Startup))).
Qed.
Theorem YjX input ctxt s0 k sys p u:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in reached QG.entry_call start(Yh guestFn_process_unchecked_system_transaction)sys ->reached(Yh guestFn_process_unchecked_system_transaction)sys p u ->FLOOKUP(globals u)YaF=FLOOKUP(globals(YcC start))YaF.
Proof.
intros D start Root Later.
assert(C:code start=Yi).
{ change(code s0=Yi);unfold Yi;exact(evaluate_decls_functions _ guestAst s0 D). }
destruct system_entry_after_state_init as(Closed&Safe&Bad).
destruct(Yfu _ _ _ Closed _ _ _ _ C Safe Bad Root)as(q&st&K&Visit&From).
pose proof(Yc7 Yeg _ _ _ _ C Visit K)as In;rewrite unique_initialized_tail in In;destruct In as[<-|[]].
pose proof(reached_trans _ _ _ _ _ _ From Later)as Route.
assert(Stable:keeps_key YaF YsS Yev=true)by(vm_compute;reflexivity).
rewrite(proj2(Yaf _ _(proj1 nibble_key_checked)_ _ _ _(YN _ _ C _ _ Visit)Stable Route)).
exact(Y3s input ctxt s0 k st D Visit).
Qed.
End QnM.
Module QxQ.
Import Base.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem.
Import QaXG Qd4 Qan Qcr Qat QbV Qae Qc1.
Open Scope N_scope.
Definition Yot {F}(start s:state 64 F)ws lo hi:Prop:=w2n YG<=hi/\ (forall key,FLOOKUP(globals(YcC start))(strlit "mpt_key_scratch")=Some(ValWord key) ->w2n key+16<=hi) /\ (forall digits,Yn(YcC start)digits ->w2n digits+640<=hi) /\ (forall nib,FLOOKUP(globals(YcC start))YaF=Some(ValWord nib) ->w2n nib+64<=hi) /\ (forall hash,FLOOKUP(globals(YcC start))(strlit "mpt_hash_scratch")=Some(ValWord hash) ->w2n hash+40<=hi) /\ exists tab arr count,memory s ws=panSem.Word tab/\w2n arr+16*count<=w2n ws/\ YcoV s ws tab arr hi count lo hi.
Theorem YGK {F}(start s t:state 64 F)ws lo hi:Yot start s ws lo hi ->memaddrs t=memaddrs s ->be t=be s ->memory t ws=memory s ws -> (forall a,hi<=w2n a ->w2n a+8<=w2n ws ->memory t a=memory s a) ->Yot start t ws lo hi.
Proof.
intros(Sp&Key&Digits&Nibbles&Hash&tab&arr&count&Pointer&Extent&Registry)Dom Byte Saved Words.
split;[exact Sp|split;[exact Key|split;[exact Digits|split;[exact Nibbles|split;[exact Hash|]]]]].
exists tab,arr,count;split;[now rewrite Saved|split;[exact Extent|]].
exact(YcoX s t ws tab arr hi count lo hi Registry Dom Byte Words).
Qed.
Lemma YWz {F}(s:state 64 F)hp ws item:YbY s hp ws item ->w2n ws+8<=w2n hp.
Proof.
intros(_&_&_&Earlier&Ready).
assert(Header:YV item(Yo item)88)by(left;auto).
pose proof(proj2(Ydw s hp item _ _ Ready Header));lia.
Qed.
End QxQ.
Module QGZ.
Import Base.
Import words.
Import finite_map.
Import panSem panProps.
Import Ast.
Import SourceSemantics.
Import QnM Qd4 Qc1 Qc7 QhW Qh9 Qai QG Qaf QJ QN QT Qae Qad Qan QY.
Open Scope N_scope.
Local Opaque evaluate.
Local Transparent Yi.
Definition YO1 {F}(start:state 64 F) (ceiling a:word 64):=w2n YG<=w2n a/\ w2n a+8<=w2n ceiling/\ exists nib,FLOOKUP(globals(YcC start))YaF=Some(ValWord nib) /\w2n nib+64<=w2n a.
Lemma Yd7k {F}(start:state 64 F)ceiling a:YO1 start ceiling a ->88<=w2n a.
Proof.
intros(Sponge&_);assert(88<=w2n YG)by(vm_compute;discriminate);lia.
Qed.
Theorem Yd7l input ctxt s0 k sys en last lower base ceiling a ret:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in reached QG.entry_call start(Yh guestFn_process_unchecked_system_transaction)sys ->reached(Yh guestFn_process_unchecked_system_transaction)sys after_block_read en ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->Yn en base ->w2n base<=w2n Yy ->w2n ceiling<=w2n base ->YO1 start ceiling a ->evaluate(after_block_read,en)=(Some(panSem.Return ret),last) ->lower<=clock last ->memory last a=memory en a.
Proof.
intros D start Sys Visit Prior Saved H Max Fit(Sponge&Low& (nib&Startup&Room))Run Cut.
assert(C:code start=Yi).
{ change(code s0=Yi);unfold Yi;exact(evaluate_decls_functions _ guestAst s0 D). }
pose proof(reached_trans _ _ _ _ _ _ Sys Visit)as At.
pose proof(YN _ _ C _ _ At)as Ce.
assert(Ptr:FLOOKUP(globals en)YaF=Some(ValWord nib)).
{ rewrite(YjX input ctxt s0 k sys after_block_read en D Sys Visit);exact Startup. }
apply(YkW en last a ret Ce);[|exact Run].
exact(initialized_witness_word input ctxt s0 k en last base nib a lower ret D At H Max ltac:(lia)Ptr Room Sponge Prior Saved Run Cut).
Qed.
Import Qab QxQ.
Definition YZH {F}(start s t:state 64 F)ceiling:Prop:=memaddrs t=memaddrs s/\be t=be s/\ forall a,YO1 start ceiling a ->memory t a=memory s a.
Lemma Yd7m {F}(start s t u:state 64 F)ceiling:YZH start s t ceiling ->YZH start t u ceiling ->YZH start s u ceiling.
Proof.
intros(D1&B1&W1)(D2&B2&W2);split;[now rewrite D2|split;[now rewrite B2|]].
intros a Guard;now rewrite W2,W1 by exact Guard.
Qed.
Lemma Yd7n {F}(start s t:state 64 F)ceiling:Yj t=Yj s ->YZH start s t ceiling.
Proof.
intros E;split;[exact(f_equal(@memaddrs _ _)E)|split;[exact(f_equal(@be _ _)E)|]].
intros a _;exact(f_equal(fun x=>memory x a)E).
Qed.
Lemma Yd7o {F}(start s t:state 64 F)ceiling:memaddrs t=memaddrs s ->be t=be s -> (forall a,88<=w2n a ->w2n a+8<=w2n ceiling ->memory t a=memory s a) ->YZH start s t ceiling.
Proof.
intros Dom Byte Words;split;[exact Dom|split;[exact Byte|]].
intros a Guard;exact(Words a(Yd7k start ceiling a Guard)(proj1(proj2 Guard))).
Qed.
Theorem Yd7p {F}(start s t:state 64 F)ceiling ws lo hi:YZH start s t ceiling ->Yot start s ws lo hi ->w2n ws+8<=w2n ceiling ->hi<=w2n ws -> (exists nib,FLOOKUP(globals(YcC start))YaF=Some(ValWord nib)) ->Yot start t ws lo hi.
Proof.
intros(Dom&Byte&Words)Layout Space Upper(nib&Binding).
pose proof Layout as(Sponge&_&_&Nibble&_).
pose proof(Nibble nib Binding)as Room.
refine(YGK start s t ws lo hi Layout Dom Byte _ _).
- apply Words;split;[lia|split;[exact Space|exists nib;split;[exact Binding|lia]]].
- intros a Above Below;apply Words;split;[lia|split;[lia|exists nib;split;[exact Binding|lia]]].
Qed.
End QGZ.
Module Q2i.
Import Qas QR2 QZi QaD QaU Qai.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ Qaf QaM Qdc QU ProtectedGlobal.
Open Scope N_scope.
Import Parameters.
Import QQ QY QgW Qhy QaX QG.
Import SourceSemantics.
Import Qac Qah QaT QG.
Local Opaque guestAst Yi.
Import lemmas.
Import QU Qac QhI Qan QbY Qab Qat QfS Qa9 QcH Qau.
Import alignment.
Import QbO QhW Qh9 Qc7 QmA.
Import alignment.
Import Qkt Qdw QW5 QR2 QhW Qh9 Qacc Qln Qig Qau.
Definition YlO {F}(en:state 64 F)(msg a:word 64):=YD msg 176 a \/(scratchStart<=w2n a/\YgY en a).
Lemma YVH {F}(en:state 64 F)msg a:YlO en msg a ->message_external_word msg a.
Proof. intros[O|(H&_)];[now left|now right]. Qed.
Lemma Yd7q input ctxt s0 k sys dispatch en last lower bs tx msg fence first owns rv a:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in reached QG.entry_call start(Yh guestFn_process_unchecked_system_transaction)sys ->reached(Yh guestFn_process_unchecked_system_transaction)sys YaN dispatch ->reached YaN dispatch after_block_read en ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->YaV en bs tx msg fence first owns ->w2n YG<=w2n bs ->YlO dispatch msg a ->evaluate(after_block_read,en)=(Some(panSem.Return rv),last) ->lower<=clock last ->memory last a=memory en a.
Proof.
intros D start Sys Active Site U P(hp&old&fresh&warm&Hp&Al&Hi&BsFit&TxFit&F0&F1&F2&Bs&_)Floor Obs Run Time.
pose proof(reached_trans _ _ _ _ _ _ Active Site)as W;pose proof(reached_trans _ _ _ _ _ _ Sys W)as Root.
destruct(Ycvk input ctxt s0 k sys after_block_read en D Sys W)as(owner&nib&B&Nib&Nlo);rewrite Bs in B;injection B as<-.
assert(C:code start=Yi)by exact(evaluate_decls_functions _ guestAst s0 D).
destruct Obs as[(L&End)|(High&Order)].
- apply(YkW en last a rv(YN _ _ C _ _ Root));[|exact Run].
apply(initialized_witness_word input ctxt s0 k en last hp nib a lower rv D Root Hp Hi ltac:(lia)Nib);try assumption;lia.
- apply(Yd7g input ctxt s0 k dispatch en last rv nib a D(reached_trans _ _ _ _ _ _ Sys Active)Site High Order Nib);[change(w2n hp<=scratchStart)in Hi;lia|exact Run].
Qed.
Import QGZ QbO.
Theorem Yd7r input ctxt s0 k sys dispatch st last lower bs pl rows n bo arr tx log builder msg fence first(owns:word 64->N->Prop)(Cover:forall b l,YS bs pl rows n bo arr tx log builder fence first b l ->owns b l)target rv:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in reached QG.entry_call start(Yh guestFn_process_unchecked_system_transaction)sys ->reached(Yh guestFn_process_unchecked_system_transaction)sys YaN dispatch ->reached YaN dispatch block_lookup_tail st ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->YaV st bs tx msg fence first owns ->w2n YG<=w2n bs ->Ya st(strlit "addr")target ->w2n target+20<=dimword 64 -> (forall a,YcI target 20 a ->exists b len,owns b len/\YD b len a) ->evaluate(block_lookup_tail,st)=(Some(panSem.Return rv),last) ->lower<=clock(snd(evaluate(Yh guestFn_process_unchecked_system_transaction,sys))) ->YaV last bs tx msg fence first owns/\ (forall a,YlO dispatch msg a ->memory last a=memory st a) /\ (forall a,YO1 start bs a ->memory last a=memory st a).
Proof.
intros D start Sys EntryD LocalSite U P G Floor Addr Fit Query Run Time.
pose proof(reached_trans _ _ _ _ _ _ EntryD LocalSite)as Site.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YQ guestAst _ s0 D)]).
pose proof(path_mapped _ _ _ _ M(reached_trans _ _ _ _ _ _ Sys Site))as Ms.
destruct(YqK _ _ st last target rv LocalSite(proj1 Ms)Addr Run)as[Eq|(en&fin&before&done_&v&AtMark&Entry&Key&Mark&Next&_&AtW&Read&Exit)].
- split;[|split;intros a _;change(memory(Yj last)a=memory st a);now rewrite Eq].
change(YaV(Yj last)bs tx msg fence first owns);rewrite Eq;exact G.
- assert(MarkG:YaV en bs tx msg fence first owns)by(change(YaV(Yj en)bs tx msg fence first owns);rewrite Entry;exact G).
assert(Me:mapped en)by(change(mapped(Yj en));rewrite Entry;exact Ms).
destruct(Yd46 en fin bs pl rows n bo arr tx log builder msg fence first owns Cover target v Me MarkG Fit Query Key Mark)as(Fin&Kept).
assert(Gw:YaV before bs tx msg fence first owns)by(change(YaV(Yj before)bs tx msg fence first owns);rewrite Next;exact Fin).
pose proof(reached_trans _ _ _ _ _ _ EntryD AtW)as SysW;pose proof(YaP _ _ _ _ SysW)as End;rewrite Read in End;cbn[snd]in End.
pose proof(Yd7H input ctxt s0 k sys before done_ lower bs pl rows n bo arr tx log builder msg fence first owns Cover rv D Sys SysW U P Gw Floor Read ltac:(lia))as Gt.
split;[change(YaV(Yj last)bs tx msg fence first owns);rewrite Exit;exact Gt|].
assert(Chain:forall a,YJQ owns a ->memory done_ a=memory before a ->memory last a=memory st a).
{ intros a Owned W.
change(memory(Yj last)a=memory st a);rewrite Exit;change(memory done_ a=memory st a);rewrite W.
change(memory(Yj before)a=memory st a);rewrite Next;change(memory fin a=memory st a).
rewrite(Kept a Owned);change(memory(Yj en)a=memory st a);now rewrite Entry. }
split.
+intros a Obs;apply Chain.
*exact(proj1(message_external_region en bs tx msg fence first owns a MarkG(Cover _ _(or_intror(conj eq_refl eq_refl))) (YVH _ _ _ Obs))).
*exact(Yd7q input ctxt s0 k sys dispatch before done_ lower bs tx msg fence first owns rv a D Sys EntryD AtW U P Gw Floor Obs Read ltac:(lia)).
+intros a Older;apply Chain.
*left;exists(n2w 88),(w2n bs+80-88);split.
-- apply Cover;left;left;unfold YbE;right;right;right;right;right;auto.
-- unfold YD;change(w2n(n2w 88:word 64))with 88.
pose proof(Yd7k _ _ _ Older);pose proof(proj1(proj2 Older));lia.
*pose proof Gw as(hp&old&fresh&warm&Hp&_&Max&BsFit&TxFit&Fence&Message&Header&_).
exact(Yd7l input ctxt s0 k sys before done_ lower hp bs a rv D Sys SysW U P Hp Max ltac:(lia)Older Read ltac:(lia)).
Qed.
Theorem Yd7s input ctxt s0 k sys dispatch st last lower bs pl rows n bo arr tx log builder msg fence first(owns:word 64->N->Prop)(Cover:forall b l,YS bs pl rows n bo arr tx log builder fence first b l ->owns b l)target rv:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in reached QG.entry_call start(Yh guestFn_process_unchecked_system_transaction)sys ->reached(Yh guestFn_process_unchecked_system_transaction)sys YaN dispatch ->reached YaN dispatch block_lookup_tail st ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->YaV st bs tx msg fence first owns ->w2n YG<=w2n bs ->Ya st(strlit "addr")target ->w2n target+20<=dimword 64 -> (forall a,YcI target 20 a ->exists b len,owns b len/\YD b len a) ->evaluate(block_lookup_tail,st)=(Some(panSem.Return rv),last) ->lower<=clock(snd(evaluate(Yh guestFn_process_unchecked_system_transaction,sys))) ->YaV last bs tx msg fence first owns/\forall a,YlO dispatch msg a ->memory last a=memory st a.
Proof.
intros D start Sys At Visit U P Group Floor Addr Fit Query Run Time.
destruct(Yd7r input ctxt s0 k sys dispatch st last lower bs pl rows n bo arr tx log builder msg fence first owns Cover target rv D Sys At Visit U P Group Floor Addr Fit Query Run Time)as(Post&Keep&_).
exact(conj Post Keep).
Qed.
End Q2i.
Module Qacd.
Import Base Classical.
Import words.
Import finite_map.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QT QU Qab QaM QJ QN QeO QaB Qq9 QkI QQ.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import asm.
Import QaRW QfM Qic Qad QDE QaS Qae.
Local Abbreviation ext:=(Yh guestFn_ext_code_of).
Local Abbreviation opt:=(Yh guestFn_get_account_optional).
Local Abbreviation codebody:=(Yh guestFn_get_code).
Local Abbreviation opttail:=(Yoe opt).
Import QaYL QaYM QNn.
Local Opaque guestAst Yi YbWL.
Import QaYN.
Definition Yd7t {F} root(start result lookup:state 64 F):=exists get final acc args ls value,reached root start(Yh guestFn_get_account)get/\evaluate(Yh guestFn_get_account,get)=(Some(panSem.Return acc),final) /\ extra.OPT_MMAP(eval get)[Var Local(strlit "addr")]=Some args/\lookup_code Yi(strlit "get_account_optional")args=Some(Yh guestFn_get_account_optional,(ls,One)) /\ evaluate(Yh guestFn_get_account_optional,set_locals ls(dec_clock get))=(Some(panSem.Return value),result) /\Yj lookup=Yj final.
Lemma Yd7u {F} root(start ex ef:state 64 F)target ev:reached root start ext ex ->code ex=Yi ->Ya ex(strlit "addr")target ->evaluate(ext,ex)=(Some(panSem.Return ev),ef) ->exists mark after result val lookup codefin cv,Ya mark(strlit "addr")target/\Yj mark=Yj ex/\ evaluate(Yep 8 "addr",mark)=(None,after) /\reached root start opttail after/\ evaluate(opttail,after)=(Some(panSem.Return val),result) /\ reached root start codebody lookup/\evaluate(codebody,lookup)=(Some(panSem.Return cv),codefin) /\ Ya lookup(strlit "addr")target/\Yj ef=Yj codefin/\Yd7t root start result lookup/\ (forall low,mapped ex ->YaJ low(globals ex) ->YaJ low(globals lookup)) /\ (forall hp limit bs tab,mapped ex ->Yn result hp ->w2n hp<=w2n Yy ->w2n limit<=w2n hp ->YG1 result limit bs tab ->exists next,Yn lookup next/\w2n hp<=w2n next<=w2n Yy/\YG1 lookup limit bs tab) /\ (forall hp,mapped ex ->Yn result hp ->w2n hp<=w2n Yy ->exists next,Yn lookup next/\w2n hp<=w2n next<=w2n Yy/\FLOOKUP(globals lookup)(strlit "ts")=FLOOKUP(globals result)(strlit "ts") /\memaddrs lookup=memaddrs result/\be lookup=be result/\(forall a,w2n a+8<=w2n hp ->memory lookup a=memory result a)) /\ forall hp owner tab stop,mapped ex ->Yn ex hp ->w2n hp<=w2n Yy ->w2n owner+48<=w2n hp ->w2n tab+88<=w2n hp ->Yt6 result owner tab stop ->Yt6 lookup owner tab stop.
Proof.
intros At C Addr Run.
change(evaluate(DecCall(strlit "a")One(strlit "get_account")[Var Local(strlit "addr")](local_tail ext),ex)=(Some(panSem.Return ev),ef))in Run.
destruct(YMU _ _ _ _ _ _ _ _ _ _ At Run)as(vs&pc&ls&rt&acc&endget&endext&A&L&GetAt&Get&Post&Tail&ExtExit).
cbn[extra.OPT_MMAP eval]in A;rewrite Addr in A;injection A as<-.
assert(Fn:FLOOKUP Yi(strlit "get_account")=Some([(strlit "addr",One)],(Yh guestFn_get_account,One)))by(vm_compute;reflexivity).
pose proof L as FirstLookup;rewrite C in FirstLookup.
unfold lookup_code in L;rewrite C,Fn in L;destruct(_&&_)%bool in L;[injection L as<- <- <-|discriminate L].
lazymatch type of Get with evaluate(_,?st)=_=>set(get:=st)in*end.
assert(B:Ya get(strlit "addr")target)by reflexivity.
change(evaluate(DecCall(strlit "a")One(strlit "get_account_optional")[Var Local(strlit "addr")](local_tail(Yh guestFn_get_account)),get)=(Some(panSem.Return acc),endget))in Get.
destruct(YMU _ _ _ _ _ _ _ _ _ _ GetAt Get)as(args&pc&ls&rt&v&z&last&Args&Lk&OptAt&Body&_).
assert(Original:extra.OPT_MMAP(eval get)[Var Local(strlit "addr")]=Some args)by exact Args.
change(lookup_code(code ex)(strlit "get_account_optional")args=Some(pc,(ls,rt)))in Lk;rewrite C in Lk;pose proof Lk as Lookup.
cbn[extra.OPT_MMAP eval]in Args;rewrite B in Args;injection Args as<-.
assert(Decl:FLOOKUP Yi(strlit "get_account_optional")=Some([(strlit "addr",One)],(opt,One)))by(vm_compute;reflexivity).
unfold lookup_code in Lk;rewrite Decl in Lk;destruct(_&&_)%bool in Lk;[injection Lk as<- <- <-|discriminate Lk].
lazymatch type of Body with evaluate(_,?st)=_=>set(mark:=st)in*end.
change(evaluate(opt,mark)=(Some(panSem.Return v),z))in Body;change(reached root start opt mark)in OptAt.
pose proof Body as OptBody;rewrite(proj1 installed_account_marks)in Body,OptAt.
destruct(YaG(Yep 8 "addr")_ _ _ _ eq_refl Body)as(after&Mark&OptTail).
lazymatch type of Tail with evaluate(_,?st)=_=>set(caller:=st)in*end.
assert(Ac:Ya caller(strlit "addr")target)by(unfold caller,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact Addr).
destruct(YMU _ _ _ _ _ _ _ _ _ _ Post Tail)as(actual&f&locs&sh&cv&fin&lastc&Ar&Look&CodeAt&Code&TailAt&TailEnd&TailExit).
assert(Cc:code caller=Yi)by(change(code endget=Yi);rewrite(evaluate_code_invariant _ _ _ _ Get);exact C).
assert(Fc:FLOOKUP Yi(strlit "get_code")=Some([(strlit "code_hash",One);(strlit "addr",One)],(codebody,Comb[One;One])))by(vm_compute;reflexivity).
lazymatch type of Ar with extra.OPT_MMAP _ ?es=_=>change(extra.OPT_MMAP(eval caller)es=Some actual)in Ar end.
cbn[extra.OPT_MMAP]in Ar;destruct(eval caller(panLang.Load One(panLang.Op asm.Add[Var Local(strlit "a");panLang.Const(n2w 48)])))as[h|]eqn:Hash in Ar;[|discriminate Ar].
change(eval caller(Var Local(strlit "addr")))with(FLOOKUP(locals caller)(strlit "addr"))in Ar;rewrite Ac in Ar;injection Ar as<-.
unfold lookup_code in Look;rewrite Cc,Fc in Look;destruct(_&&_)%bool in Look;[injection Look as<- <- <-|discriminate Look].
lazymatch type of Code with evaluate(_,?en)=_=>exists mark,after,z,v,en,fin,cv end.
split;[reflexivity|split;[reflexivity|split;[exact Mark|split;[eapply reached_child;[exact OptAt|apply seq_right_run;exact Mark]|split;[exact OptTail|split;[exact CodeAt|split;[exact Code|split;[reflexivity|]]]]]]]].
split.
{ rewrite ExtExit,TailExit,(Ykz _ _ _ _ TailEnd);reflexivity. }
split.
{ exists get,endget,acc,[ValWord target];eexists;exists v;split;[exact GetAt|split;[exact Get|split;[exact Original|split;[exact Lookup|split;[exact OptBody|reflexivity]]]]]. }
split.
{ intros low M Floor;exact(YbWM low(strlit "get_account")account_heap_checked _ _ _ _ FirstLookup(dec_clock ex)endget acc M Floor Get). }
split.
{ intros hp limit bs tab M H Hi Bound Layout.
destruct(Ycu0 get endget acc M Get)as(ys&lx&vx&zx&Ay&Ly&Gy&Carry).
change(extra.OPT_MMAP(eval get)[Var Local(strlit "addr")]=Some ys)in Ay;rewrite Original in Ay;injection Ay as<-;rewrite Lookup in Ly;injection Ly as<-;change(evaluate(opt,mark)=(Some(panSem.Return vx),zx))in Gy;rewrite OptBody in Gy;injection Gy as<- <-.
exact(Carry hp limit bs tab H Hi Bound Layout). }
split.
{ intros hp M H Hi.
destruct(Ycu1 get endget acc M Get)as(ys&lx&vx&zx&Ay&Ly&Gy&Carry).
change(extra.OPT_MMAP(eval get)[Var Local(strlit "addr")]=Some ys)in Ay;rewrite Original in Ay;injection Ay as<-;rewrite Lookup in Ly;injection Ly as<-;change(evaluate(opt,mark)=(Some(panSem.Return vx),zx))in Gy;rewrite OptBody in Gy;injection Gy as<- <-.
exact(Carry hp H Hi). }
intros hp owner tab stop M H Fit O T Row.
destruct(YcbS get endget hp acc M H Fit Get)as(ys&lx&vx&zx&Ay&Ly&Gy&Carry).
rewrite Original in Ay;injection Ay as<-;rewrite Lookup in Ly;injection Ly as<-;change(evaluate(opt,mark)=(Some(panSem.Return vx),zx))in Gy;rewrite OptBody in Gy;injection Gy as<- <-.
exact(Carry owner tab stop O T Row).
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
Import QAw.
Open Scope N_scope.
Import QZ QN QT.
Import FrameIterationWork QeG.
Import Qww Qa7 Qa2 Qa3 QJ.
Import ProtectedGlobal.
Import QQ Qaj Qab.
Local Opaque evaluate.
Import QaH Qaf.
Import SourceSemantics.
Import Qak Qag Qcu QbK Qaq QaV QiB Qf5 Qdx Qbf Qdb Qap Qdg Qch.
Import asm.
Import panLang.
Import Qig.
Import Parameters.
Import SourceSemantics Parameters.
Import QPj Qv7 QZJ QCX.
Definition Yd7v(p:prog 64):=match p with|If _(Seq(Call _ f _)_)Skip=>bool_decide(f=strlit "set_delegation")|_=>false end.
Example empty_depth_plan:Yfm(fun p=>YmL p||Yd7v p) (fun f=>bool_decide(f=strlit "prepare_dispatch"))Ya4=true.
Proof. vm_compute;reflexivity. Qed.
Lemma Yd7w {F}(en:state 64 F) (P:state 64 F->Prop)p: (forall s site,reached Ya4 en site s ->Yd2K site=false) ->Yd7v p=true ->Yez Ya4 en P p.
Proof.
intros Never Checked;unfold Yd7v in Checked;solve_mark_match Checked;apply bool_decide_spec in Checked;subst.
intros s r t At Prior Run Flow;rewrite evaluate_eqn in Run;cbn[evaluate_body]in Run.
match type of Run with context[eval s ?guard]=>destruct(eval s guard)as[[[w]| |]|]eqn:G end;try solve[injection Run as _<-;exact Prior].
destruct(negb(bool_decide(w=n2w 0)))eqn:Choice in Run.
- exfalso;lazymatch type of At with reached _ _(If ?g ?yes ?no)_=>pose proof(branch_run g yes no s w G)as Step end;rewrite Choice in Step;cbn in Step.
pose proof(reached_child _ _ _ _ _ _ At Step)as Arm.
lazymatch type of Arm with reached _ _(Seq ?a ?b) ?u=>pose proof(reached_child _ _ _ _ _ _ Arm(seq_left_run a b u))as Call end.
pose proof(Never _ _ Call)as Bad;discriminate Bad.
- rewrite evaluate_eqn in Run;injection Run as _<-;exact Prior.
Qed.
Theorem Yd7x {F}(en:state 64 F)ev msg te(P:state 64 F->Prop)r t: (forall s t,Yx t=Yx s ->P s ->P t) ->mapped en ->FLOOKUP(globals en)(strlit "ev")=Some(ValWord ev) ->YH ev ->Yer ev ->Yl en ev 112=panSem.Word msg ->w2n msg+176<=scratchStart ->Yl en msg 8=panSem.Word te ->Yl en te 152=panSem.Word(n2w 0) -> (forall entry,reached Ya4 en YaN entry ->FLOOKUP(globals entry)(strlit "ev")=Some(ValWord ev) ->Yl entry ev 112=panSem.Word msg ->P entry ->forall out fin,evaluate(YaN,entry)=(out,fin) ->Yah out ->P fin) ->evaluate(Ya4,en)=(r,t) ->Yah r ->P en ->P t.
Proof.
intros Same M Ev Fr Cells V Ext Link Zero Data Run Flow Init.
assert(De:memaddrs en(ev+n2w 112)%w)by(rewrite(proj2 M);apply(proj2 Cells);[lia|reflexivity]).
pose proof(fun s site=>Yd2Q en s ev msg te site(proj1 M)Ev De V Link Zero)as Never.
assert(Auth:YbpT en(ev+n2w 112)%w depth_authorizations).
{ apply(YbpZ en ev msg M Ev Cells V Ext(proj1 Fr)).
intros p s args b ls rt At Here;pose proof(Never _ _ At)as N.
destruct p;cbn[YJ]in Here;try contradiction;destruct Here as[->_];discriminate N. }
assert(Keep:Yez Ya4 en P Ya4).
{ refine(YAr _ _ P Same _ _ _ _ _ empty_depth_plan).
- intros p Q;apply orb_true_iff in Q as[Pure|Arm];[|exact(Yd7w en P p Never Arm)].
intros s out z At Prior E _;exact(Same _ _(YdJ _(@Yh3 _)p Pure s z out(YN _ _(proj1 M)_ _ At)E)Prior).
- intros site f args Q Here;apply bool_decide_spec in Q;subst f.
intros s b ls rt o z At Prior Enter E Good;pose proof Enter as(vs&Args&L&_).
assert(Fn:FLOOKUP Yi(strlit "prepare_dispatch")=Some([],(YaN,One)))by(vm_compute;reflexivity).
pose proof(Yal _ _ _ _ _ _ _ _ _(YN _ _(proj1 M)_ _ At)Fn L)as ->.
assert(Root:reached Ya4 en YaN(set_locals ls(dec_clock s))).
{ eapply reached_child;[exact At|];destruct site;cbn[YJ]in Here;try contradiction;destruct Here as[-> ->];first[apply(called_run _ _ _ _ _ _ _ Enter)|apply(bound_run _ _ _ _ _ _ _ _ _ Enter)]. }
pose proof(proj2(Yaf _ _(proj1 active_writer_table)_ en _ _(proj1 M)depth_keeps_active At))as G.
exact(Data _ Root(eq_trans G Ev) (YbpX en s ev msg site args(proj1 M)V Auth At Here)(Same s(set_locals ls(dec_clock s))eq_refl Prior)o z E Good). }
apply(Keep _ r _(reached_root _ _)Init Run);destruct r as[[| | | |v|tag ex|event]|];exact Flow||contradiction.
Qed.
End Qace.
Module QS8.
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
Import QG QT QN QJ Qaf Qac QQ Qah Qaw QbP QgE Qai QzZ QfF QjY QZ QbW QBz QU QaH QbX.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import Qap Qg5 QaYl QaG Qab QaEv Qak Qda QiB.
Lemma Yd7y {F}(start s:state 64 F):code start=Yi ->reached QG.entry_call start preparation s ->exists en z msg ret,reached QG.entry_call start Yf3 en/\ Ya en(strlit "msg")msg/\Ya en(strlit "kind")(n2w 0) /\Ya s(strlit "msg")msg/\ evaluate(Yf3,en)=(Some(panSem.Return ret),z) /\Yj s=Yj z/\clock s=clock z.
Proof.
intros C R.
destruct preparation_origins as(_&B&D).
destruct checked_child_restore_parents as(_&_&_&_&_&_&_&_&A).
destruct(YkM _ _ _ _ _ A C R eq_refl)as(u&Ready&Step).
unfold QbW.after_open_site in Step;inversion Step;subst.
destruct(YkM _ _ _ _ _ B C Ready eq_refl)as(v&Skip&Next);unfold YQY in Next;inversion Next;subst.
match goal with E:evaluate(panLang.Skip,_)=(None,_) |- _=>rewrite evaluate_eqn in E;injection E as<- end.
destruct(YkM _ _ _ _ _ D C Skip eq_refl)as(x&Open&Call).
pose proof(YN _ _ C _ _ Open)as Cx;unfold root_open in Call;inversion Call;subst.
- exfalso;match goal with E:QJ.entry_call _ _ _ _ _ _|- _=>destruct E as(vs&_&L&_);assert(Fn:FLOOKUP Yi(strlit "frame_open")=Some([(strlit "msg",One);(strlit "kind",One)],(Yh guestFn_frame_open,One)))by(vm_compute;reflexivity);pose proof(Yal _ _ _ _ _ _ _ _ _ Cx Fn L)as Bad;discriminate Bad end.
- match goal with E:QJ.entry_call _ _ _ _ _ _|- _=>pose proof E as(vs&Args&L&_)end.
cbn[extra.OPT_MMAP eval loc]in Args;destruct(FLOOKUP(locals x)(strlit "msg"))as[msg|]eqn:Vmsg in Args;[injection Args as<-|discriminate Args].
assert(Fn:FLOOKUP Yi(strlit "frame_open")=Some([(strlit "msg",One);(strlit "kind",One)],(Yh guestFn_frame_open,One)))by(vm_compute;reflexivity).
unfold lookup_code in L;rewrite Cx,Fn in L;destruct(_&&_)%bool eqn:Shape in L;[injection L as EQ1 EQ2 EQ3;try subst|discriminate L].
apply andb_true_iff in Shape as(_&Rel);apply bool_decide_spec in Rel;inversion Rel as[|a v aa vv Sh Rest];subst;destruct(YfI msg(eq_sym Sh))as[m ->].
match goal with Run:evaluate(_,?en)=(Some(panSem.Return ?rv),?z) |- _=>exists en,z,m,rv end.
split;[eapply reached_child;[exact Open|eapply bound_run;eassumption]|].
split;[vm_compute;reflexivity|split;[vm_compute;reflexivity|split;[unfold Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact Vmsg|auto]]].
Qed.
Import Qj1 Qco Qbv.
Theorem Yd7z input ctxt s0 k s child lower:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in YC QG.entry_call start(lower+1) ->YB QG.entry_call start(lower+1) ->reached QG.entry_call start preparation s ->lower<=clock s ->YF s child ->exists en msg,reached QG.entry_call start Yf3 en/\Ya en(strlit "msg")msg/\ Yl s child 112=panSem.Word msg/\w2n msg+176<=scratchStart/\ (forall a,w2n a<scratchStart ->memory s a=memory en a).
Proof.
intros D start U P At Time Active.
assert(C:code start=Yi)by exact(evaluate_decls_functions _ guestAst s0 D).
assert(M:mapped start)by(split;[exact C|exact(YQ guestAst _ s0 D)]).
assert(B:base_addr start=n2w sourceBase)by exact(Yaa _ _ _ D).
destruct(Yd7y start s C At)as(en&z&msg&ret&Open&Msg&Kind&Arg&Run&End&Clock).
destruct(Ycva start s lower M B U P At Time)as(m&Arg' &Ext);unfold Ya in Arg,Arg';rewrite Arg in Arg';injection Arg' as<-.
pose proof(path_mapped _ _ _ _ M Open)as Me;pose proof(YY6 en z _ Run)as Tick.
destruct(Y8d start en(lower+1)M B U P Open ltac:(lia))as(hp&fp&sp& (Hp&Fp&Sp) &Lo&Hi&Floor&Order&Top&Ah&Af&As_).
pose proof(Ye8 input ctxt s0 k QG.entry_call Yf3 en(strlit "cur_cont")D Open ltac:(cbn;auto))as Cur.
destruct(Ye8 input ctxt s0 k QG.entry_call Yf3 en(strlit "ev")D Open ltac:(cbn;auto))as(parent&Ev).
assert(Gap:w2n msg+176<=w2n fp)by lia;assert(Room:w2n msg+176<=dimword 64)by(pose proof(w2n_lt fp);lia).
set(len:=load_table(memory en)msg 120);pose proof(Ybx en msg 120)as L;destruct(Yl en msg 40)as[g]eqn:G;destruct(Yl en msg 48)as[bank]eqn:Bank.
pose proof(YH7 en z parent msg fp sp len _ Me Ev Msg Fp Sp Order(or_introl Gap)Room L Run)as Len.
destruct(YVJ en z parent(n2w 0)msg fp sp len g bank _ Me Ev Cur Kind Msg Fp Sp Order(or_introl Gap)Room L Len G Bank Run)as(f&_&_&Ef&_&Field&_).
pose proof(Ye8 input ctxt s0 k QG.entry_call Yf3 en(strlit "evm_empty")D Open ltac:(cbn;auto))as Empty.
destruct(YXu en z parent(n2w 0)msg hp fp sp ret Me Empty(conj Hp(conj Fp Sp)) (conj Lo(conj Hi(conj Floor(conj Order(conj Top(conj Ah(conj Af As_))))))) (or_introl Gap)Room Len Ev Cur Kind Msg Run)as(_&Keep&_).
unfold YF in Active;rewrite(f_equal(@globals _ _)End:globals s=globals z),Ef in Active;injection Active as<-.
exists en,msg;split;[exact Open|split;[exact Msg|]].
rewrite(f_equal(@memory _ _)End:memory s=memory z);split;[unfold Yl;now rewrite(f_equal(@memory _ _)End:memory s=memory z)|auto].
Qed.
Theorem Yd80 input ctxt s0 k s child lower:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in YC QG.entry_call start(lower+1) ->YB QG.entry_call start(lower+1) ->reached QG.entry_call start preparation s ->lower<=clock s ->YF s child ->exists msg,Yl s child 112=panSem.Word msg/\w2n msg+176<=scratchStart.
Proof.
intros D start U P At Time Active.
destruct(Yd7z input ctxt s0 k s child lower D U P At Time Active)as(en&msg&_&_&V&Ext&_).
exists msg;auto.
Qed.
End QS8.
Module Qacf.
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
Import QT QN QU QQ QdH.
Import asm.
Import panLang.
Open Scope N_scope.
Import QoT Qa1 Qax Qa7 QmZ.
Local Opaque evaluate.
Import QZ Qaa Qar QkO Qf0.
Import alignment.
Local Opaque Yi.
Import Qap.
Import Qc8 QQ QIY Qch Qax QaZq Qa9v.
Theorem Yd81 {F} (s t:state 64 F)parent kind msg ret:mapped s ->YZ s ->w2n msg+176<=scratchStart ->FLOOKUP(globals s) (strlit "ev")=Some(ValWord parent) ->Yrz s ->Ya s(strlit "kind")kind ->Ya s(strlit "msg")msg ->evaluate(Yh guestFn_frame_open,s)=(Some(panSem.Return ret),t) ->exists child rec,ret=ValWord child/\ FLOOKUP(globals t)(strlit "ev")=Some(ValWord child) /\ FLOOKUP(globals t)(strlit "cur_cont")=Some(ValWord rec) /\ w2n rec+104<=w2n child/\ Yer child/\Yl t child 112=panSem.Word msg/\scratchStart<=w2n rec/\(rec+n2w 16)%w<>(msg+n2w 48)%w.
Proof.
intros Map Arenas Range Ev Cont K Msg E.
destruct(YaXU s t parent kind msg ret Ev Cont K Msg E)as(active&rec&prev&Ret&Global&_).
destruct(returned_decl _ _ _ _ _ _ _ E)as(pv&last&Read&Body& ->).
change(FLOOKUP(globals s) (strlit "ev")=Some pv)in Read;rewrite Ev in Read;injection Read as<-.
destruct(Ybd _ _ _ _ _ _ _ _ Body)as(vs&pc&ls&sh&val&u&z&Args&Lookup&New&Tail& ->).
assert(Arg:vs=[ValWord msg]).
{ cbn[extra.OPT_MMAP eval set_var set_locals locals]in Args;rewrite FLOOKUP_UPDATE in Args;cbn in Args;rewrite Msg in Args;injection Args as<-;reflexivity. }
subst vs.
assert(Fn:FLOOKUP Yi(strlit "frame_new")=Some([(strlit "msg",One)],(Yh guestFn_frame_new,One)))by(vm_compute;reflexivity).
unfold lookup_code in Lookup;cbn[set_var set_locals code]in Lookup;rewrite(proj1 Map),Fn in Lookup;destruct(_&&_)%bool in Lookup;[injection Lookup as<- <- <-|discriminate Lookup].
lazymatch type of New with evaluate(_,?st)=_=>set(entry:=st)in New end.
destruct(YczR entry u msg val Map eq_refl New)as(child& -> &Arena&Cells&Field).
lazymatch type of Tail with evaluate(_,?st)=_=>set(v:=st)in Tail end.
assert(Ch:Ya v(strlit "child")child)by(unfold v,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity).
pose proof(Y2k _ _ checked_open_return v z child ret Ch Tail)as Result.
rewrite Result in Ret;injection Ret as<-.
assert(Cv:code v=Yi)by exact(eq_trans(evaluate_code_invariant _ _ _ _ New) (proj1 Map)).
assert(Av:YZ v)by exact(YbRR entry u _ Map Arenas New Logic.I).
destruct(YbRS v z child parent kind msg ret Cv Av Arena(YaXS _ _ _ _(Cont:Yrz entry)New))as(ptr&Cur&Floor);try exact Ch;try exact Tail;try solve[unfold v,Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;assumption||reflexivity].
destruct(YczS s _ parent kind msg ret Map Ev Cont K Msg E)as(actual&record&Eq&Act&Active&Gap&Geom&Stored).
rewrite Result in Eq;injection Eq as<-;change(FLOOKUP(globals z)(strlit "cur_cont")=Some(ValWord record))in Active;rewrite Cur in Active;injection Active as<-.
exists child,ptr;split;[exact Result|split;[exact Act|split;[exact Cur|split;[exact Gap|split;[exact Geom|split;[exact Stored|]]]]]].
split;[exact Floor|].
intro Eq;apply(f_equal w2n)in Eq;rewrite !Yq in Eq by(unfold scratchStart in Range,Floor;pose proof(proj1 Geom);change(dimword 64)with 18446744073709551616 in*;lia);lia.
Qed.
End Qacf.
Module Qacg.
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
Import QAw.
Open Scope N_scope.
Import QT QU.
Import FrameIterationWork QeG.
Import Qww Qa7 Qa2 Qa3 QJ.
Import ProtectedGlobal.
Import QQ Qab QbP.
Local Opaque evaluate.
Import QaH QG.
Import SourceSemantics.
Import Qah QbP QiB Qac Qdx Qap.
Import asm.
Import panLang.
Import Parameters.
Import QbP Qah Qaw.
Import SourceSemantics Parameters.
Import QaN5.
Import QAw Qww Qa7 Qa2 Qa3 QJ.
Import ProtectedGlobal.
Import QQ Qah QbP QiB Qac QHK QyN Q0u QZJ Qai Qgk QaQ QaM QBz QzZ QS8 QaYl Qacf.
Theorem Yd82 input ctxt s0 k lower s:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in YC QG.entry_call start(lower+1) ->YB QG.entry_call start(lower+1) ->reached QG.entry_call start preparation s ->lower<=clock s ->exists rec,FLOOKUP(globals s)(strlit "cur_cont")=Some(ValWord rec) /\scratchStart<=w2n rec.
Proof.
intros D start U P Site Time.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YQ guestAst _ s0 D)]).
pose proof(Yaa _ _ _ D)as B.
destruct(Yd7y start s(proj1 M)Site)as(op&z&msg&ret&Open&Arg&K&Msg&Run&End&Clock).
destruct(Ycva start s lower M B U P Site Time)as(m&W&Ext);unfold Ya in W,Msg;rewrite Msg in W;injection W as<-.
pose proof(YY6 op z ret Run)as Tick;pose proof(Y8d start op(lower+1)M B U P Open ltac:(lia))as Arena.
pose proof(Ye8 input ctxt s0 k QG.entry_call Yf3 op(strlit "cur_cont")D Open ltac:(cbn;auto))as Cur.
destruct(Ye8 input ctxt s0 k QG.entry_call Yf3 op(strlit "ev")D Open ltac:(cbn;auto))as(parent&Ev).
destruct(Yd81 op z parent(n2w 0)msg ret(path_mapped _ _ _ _ M Open)Arena Ext Ev Cur K Arg Run)as(ch&rec&_&_&R&_&_&_&Low&_).
exists rec;rewrite(f_equal(@globals _ _)End:globals s=globals z);auto.
Qed.
End Qacg.
Module Qach.
Import Base.
Import panLang.
Import panSem panProps.
Import Qbs Qd0 QJ QbK Qaj.
Open Scope N_scope.
Theorem Yd83 {F}(root:prog 64)(start:state 64 F) (P:state 64 F->Prop)g b: (forall s t,Yx t=Yx s ->P s ->P t) ->ordinary_with_bytes b=true ->Yez root start P b ->forall s q t,reached root start(While g b)s ->P s ->reached(While g b)s q t ->exists head,reached root start(While g b)head/\P head/\ ((q=While g b/\t=head) \/ (reached root start b(dec_clock head) /\P(dec_clock head) /\reached b(dec_clock head)q t)).
Proof.
intros Same Ordinary Body s;remember(clock s)as fuel;revert s Heqfuel.
induction fuel as[fuel IH]using(well_founded_induction N.lt_wf_0).
intros s ->q t Head Live At.
destruct(Ya3 _ _ _ _ At)as[(<- & <-)|(body&u&Edge&Within)].
- exists s;repeat first[assumption|reflexivity|left|split].
- inversion Edge;subst.
+exists s;split;[exact Head|split;[exact Live|right]].
exact(conj(reached_child _ _ _ _ _ _ Head Edge) (conj(Same s(dec_clock s)eq_refl Live)Within)).
+assert(StepBody:reached root start b(dec_clock s)).
{ eapply reached_child;[exact Head|eapply while_body_run;eassumption]. }
assert(Initial:P(dec_clock s))by exact(Same s(dec_clock s)eq_refl Live).
assert(Iteration:evaluate(b,dec_clock s)=(None,u)).
{ match goal with Run:evaluate(b,dec_clock s)=(?result,u),Next:?result=None \/?result=Some Continue|-_=>pose proof(YfU b Ordinary _ _ _ Run)as Outcome;destruct Next as[-> | ->];[exact Run|contradiction]end. }
assert(Decrease:clock u<clock s).
{ pose proof(evaluate_clock _ _ _ _ Iteration)as Le;change(clock u<=clock s-1)in Le;lia. }
exact(IH(clock u)Decrease u eq_refl q t(reached_child _ _ _ _ _ _ Head Edge) (Body _ _ _ StepBody Initial Iteration Logic.I)Within).
Qed.
End Qach.
Module Qaci.
Import Base Classical.
Import words.
Import string.
Import finite_map.
Import mlstring.
Import panLang.
Import panSem.
Import Ast.
Import QN QJ Qaf Qav Qbs QbN Qd0 QbK Qach Qdx Qaj Qaq Qa5.
Section Prefix.
Variables(mark:prog 64->bool)(allow:funname->bool)(leaf:prog 64->bool)(callee:funname->bool).
Fixpoint reached_prefix_check(p:prog 64):bool:=if excludes_site mark allow p then true else match p with|Dec _ _ _ b=>reached_prefix_check b|Seq a b=>reached_prefix_check a&&reached_prefix_check b&&(excludes_site mark allow b||Yfm leaf callee a) |If _ a b=>reached_prefix_check a&&reached_prefix_check b|While _ b=>reached_prefix_check b&&ordinary_with_bytes b&&Yfm leaf callee b|DecCall _ _ f _ b=>allow f&&(excludes_site mark allow b||callee f) &&reached_prefix_check b|Call(Some(_,None))f _=>allow f|_=>false end.
Context {F:Type}(root:prog 64)(start:state 64 F)(P:state 64 F->Prop).
Hypothesis same:forall s t,Yx t=Yx s ->P s ->P t.
Hypothesis leaves:forall p,leaf p=true ->Yez root start P p.
Hypothesis calls:forall p f args,callee f=true ->YJ p f args ->YcR root start P p f args.
Hypothesis closed:forallb(YaD mark allow)(functions guestAst)=true.
Theorem reached_prefix_sound p:reached_prefix_check p=true ->forall s q t,code s=Yi ->reached root start p s ->P s ->reached p s q t ->mark q=true ->P t.
Proof.
induction p;intros Check st site fin C Root Init At Mark;cbn[reached_prefix_check]in Check;match type of Check with context[if ?test then _ else _]=>destruct test eqn:Safe end;try solve[pose proof(YaR mark allow closed _ _ _ _ C Safe At);congruence];try discriminate Check;destruct(Ya3 _ _ _ _ At)as[(_& ->)|(x&u&Edge&Tail)];try exact Init;pose proof(YfE _ _ _ _ C Edge)as Cu;pose proof(reached_child _ _ _ _ _ _ Root Edge)as Next;repeat rewrite andb_true_iff in Check.
- inversion Edge;subst;eapply IHp;[exact Check|exact Cu|exact Next|exact(same st(set_var m val st)eq_refl Init)|exact Tail|exact Mark].
- destruct Check as((L&R) &Prefix);inversion Edge;subst.
+eapply IHp1;eassumption.
+eapply IHp2;[exact R|exact Cu|exact Next| |exact Tail|exact Mark].
apply orb_true_iff in Prefix as[Bad|Good];[pose proof(YaR mark allow closed _ _ _ _ Cu Bad Tail);congruence|].
eapply(YAr root start P same leaf callee leaves calls _ Good);[eapply reached_child;[exact Root|apply seq_left_run]|exact Init|eassumption|exact Logic.I].
- destruct Check as(L&R);inversion Edge;subst;match type of Tail with reached(if ?g then _ else _)_ _ _=>destruct g end;[eapply IHp1|eapply IHp2];eassumption.
- destruct Check as((Prefix&Ordinary) &Body).
destruct(Yd83 root start P e p same Ordinary(YAr root start P same leaf callee leaves calls _ Body)st site fin Root Init At)as(head&AtHead&Live& [(_& ->)|(BodyAt&BodyLive&InBody)]).
+exact Live.
+assert(StartCode:code start=Yi)by(rewrite<-(YlT _ _ _ _ Root);exact C).
exact(IHp Prefix _ _ _(YN _ _ StartCode _ _ BodyAt)BodyAt BodyLive InBody Mark).
- destruct o as[[dst[handler|]]|];try discriminate Check;inversion Edge;subst.
match goal with E:QJ.entry_call _ _ _ _ _ _|- _=>pose proof(YeI mark allow closed _ _ _ _ _ _ C E Check)as Off end.
pose proof(YaR mark allow closed _ _ _ _ Cu Off Tail);congruence.
- destruct Check as((Allowed&Effect) &Rest);inversion Edge;subst.
+match goal with E:QJ.entry_call _ _ _ _ _ _|- _=>pose proof(YeI mark allow closed _ _ _ _ _ _ C E Allowed)as Off end.
pose proof(YaR mark allow closed _ _ _ _ Cu Off Tail);congruence.
+apply orb_true_iff in Effect as[Excluded|Paid].
{ pose proof(YaR mark allow closed _ _ _ _ Cu Excluded Tail);congruence. }
eapply IHp;[exact Rest|exact Cu|exact Next| |exact Tail|exact Mark].
lazymatch goal with E:QJ.entry_call _ _ _ _ _ _,B:evaluate(_,_)=(Some(panSem.Return _),?z) |- _=>lazymatch goal with|-P ?endp=>apply(same z endp eq_refl)end;eapply(calls(DecCall m(shape_of val)m0 l x)m0 l Paid(conj eq_refl eq_refl));[exact Root|exact Init|exact E|exact B|exact Logic.I]end.
Qed.
End Prefix.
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
Import QAw.
Open Scope N_scope.
Import QT.
Import FrameIterationWork QeG.
Import Qww Qa7 Qa2 Qa3 QJ.
Import ProtectedGlobal.
Import Qab.
Local Opaque evaluate.
Import QaH.
Import SourceSemantics.
Import QiB Qdx Qap.
Import asm.
Import panLang.
Import Parameters.
Import SourceSemantics Parameters.
Import QHK QyN QZJ QaQ Qaci.
Definition Yd84:=List.map strlit["get_pre_state_account";"is_account_alive";"ext_code_of"].
End Qacj.
Module Qack.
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
Import QAw.
Open Scope N_scope.
Import QN QT.
Import FrameIterationWork QeG.
Import Qww Qa7 Qa2 Qa3 QJ.
Import ProtectedGlobal.
Import Qab.
Local Opaque evaluate.
Import QaH.
Import SourceSemantics.
Import QiB Qf5 Qdx Qap Ql1 Qav.
Import asm.
Import panLang.
Import Parameters.
Import SourceSemantics Parameters.
Import QaN5.
Import QAw Qww Qa7 Qa2 Qa3 QJ.
Import ProtectedGlobal.
Import QiB Qav QHK QyN Q0u QZJ Qgk QaQ QaM QzZ QaYi QhA Qacj Ql1.
Definition Yd85(p:prog 64):=match p with|Call _ f xs|DecCall _ _ f xs _=>bool_decide(f=strlit "htab_set")&&YcOU warm_addresses xs|_=>false end.
Definition Yd86:=Eval vm_compute in grow_preparation 16 Yd84.
Definition Yd87(f:funname):=existsb(fun g=>bool_decide(f=g))Yd86.
Definition Yd88 f:=Yd87 f&&match FLOOKUP Yi f with|Some(_,(p,_))=>Yfm YmL(call_frame_check YcvF YcvE 16 15)p|None=>false end.
Example prior_query_writers:forallb Yd88 Yd84=true/\ forallb(YaD Yd85 Yd87)(functions guestAst)=true.
Proof. vm_compute;split;reflexivity. Qed.
End Qack.
Module Qacl.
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
Import QAw.
Open Scope N_scope.
Import QN QT.
Import FrameIterationWork QeG.
Import Qww Qa7 Qa2 Qa3 QJ.
Import ProtectedGlobal.
Import Qab.
Local Opaque evaluate.
Import QaH QG.
Import SourceSemantics.
Import QcI QbK Qaq QiB Qdx Qap.
Import asm.
Import panLang.
Import Qig.
Import Parameters.
Import SourceSemantics Parameters.
Import QaN5.
Import QAw Qww Qa7 Qa2 Qa3 QJ.
Import ProtectedGlobal.
Import QiB Qig QHK QyN Q0u QZJ Qgk QaQ QaM QzZ QaYi QhA Qack.
Section Prewarm.
Context {F:Type}(en:state 64 F)(a:word 64)(initial:word_lab 64).
Hypothesis C:code en=Yi.
Hypothesis Spatial:forall site st leaf ys b l sh,reached YaN en site st ->YJ site leaf ys ->YcvE leaf=true ->QJ.entry_call st leaf ys b l sh ->YfJ b(set_locals l(dec_clock st))a.
Hypothesis Semantic:forall site name ys,YcvF name=true ->YJ site name ys ->Yd85 site=false ->YcR YaN en(YnW a initial)site name ys.
End Prewarm.
End Qacl.
Module Qacm.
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
Import QAw.
Open Scope N_scope.
Import Qam QN QT.
Import FrameIterationWork QeG.
Import Qww Qa7 Qa2 Qa3 QJ.
Import ProtectedGlobal.
Import Qab.
Local Opaque evaluate.
Import QaH QG.
Import SourceSemantics.
Import Qag Qcu QcI QiB Qdx Qap Qch Qav.
Import asm.
Import panLang.
Import Parameters.
Import Qs5 Qw3.
Import SourceSemantics Parameters.
Import QHK QyN QZJ QaQ Qaci.
Lemma Yd89 {F}(s:state 64 F)f args b ls rt ev addr:code s=Yi ->FLOOKUP(globals s)(strlit "ev")=Some(ValWord ev) ->Yer ev ->(forall i,List.In i[64;72;184;192] ->addr<>(ev+n2w i)%w) ->YqE f=true ->QJ.entry_call s f args b ls rt ->YfJ b(set_locals ls(dec_clock s))addr.
Proof.
intros C Ev Cells Below Fee Enter;assert(Member:fee_member f=true)by(unfold fee_member;rewrite Fee;reflexivity).
pose proof(YeI YbRz fee_member fee_store_table s f args b ls rt C Enter Member)as Region.
assert(NoChange:keeps_key(strlit "ev")YnL b=true).
{ apply(YCw _ _(proj1 active_writer_table)_ _ _ _ _ _ C Enter).
unfold YqE in Fee;apply Bool.orb_true_iff in Fee as[F1|F2];[apply bool_decide_spec in F1;subst f|apply bool_decide_spec in F2;subst f];vm_compute;reflexivity. }
set(en:=set_locals ls(dec_clock s))in*;split.
- intros a e q dst v At D V;pose proof(YaR _ _ fee_store_table _ en _ q C Region At)as Check.
change(negb(YbRy a e)=false)in Check;apply Bool.negb_false_iff in Check.
destruct(YbS0 a e Check)as(i&I& -> &Sc);destruct(Yaea _ _ _ Sc V)as(w& ->).
pose proof(proj2(Yaf _ _(proj1 active_writer_table)_ en _ _ C NoChange At))as G.
rewrite(YdQ q _ ev i(eq_trans G Ev))in D;injection D as<-;split;[|exact Logic.I].
exact(Below i I).
- intros a e q dst At;pose proof(YaR _ _ fee_store_table _ en _ q C Region At)as Bad;discriminate Bad.
Qed.
End Qacm.
Module Qacn.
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
Import QAw.
Open Scope N_scope.
Import QN QT.
Import FrameIterationWork QeG.
Import Qww Qa7 Qa2 Qa3 QJ.
Import ProtectedGlobal.
Import QQ Qab QbP.
Local Opaque evaluate.
Import QaH Qaf QG.
Import SourceSemantics.
Import Qah Qak QbI Qaq QbP QiB Qdx Qap.
Import asm.
Import panLang.
Import Parameters.
Import QDH QbP Qah Qaw.
Import SourceSemantics Parameters.
Import QHK QyN QZJ QaQ QhA QaMx Qer Qu2 Qbj Qic.
Theorem Yd8A input ctxt s0 k s t addr:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in reached QG.entry_call start Yg7 s ->scratchStart<=w2n addr ->evaluate(Yg7,s)=(None,t) ->memory t addr=memory s addr.
Proof.
intros D start Root Floor Run.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YQ guestAst _ s0 D)]).
pose proof(YN _ _(proj1 M)_ _ Root)as C.
destruct(Ydh s t(Some(strlit "a"))_ _ Run)as(p&l&sh&v&z&Enter&Body&Exit&_).
pose proof Enter as(args&Args&Look&Tick).
assert(Fn:FLOOKUP Yi(strlit "acct_empty")=Some([],(Yh guestFn_acct_empty,One)))by(vm_compute;reflexivity).
pose proof(Yal _ _ _ _ _ _ _ _ _ C Fn Look)as ->.
set(en:=set_locals l(dec_clock s))in*.
assert(At:reached QG.entry_call start(Yh guestFn_acct_empty)en)by(eapply reached_child;[exact Root|eapply called_run;exact Enter]).
destruct(YMU _ _ _ _ _ _ _ _ _ _ At Body)as(vs&b&ls&rt&val&mid&last&A&L&Re&Make&_&Tail&Close).
lazymatch type of A with extra.OPT_MMAP _ ?xs=_=>assert(Site:YJ(Yh guestFn_acct_empty)(strlit "acct_new")xs)by(split;reflexivity)end.
lazymatch type of Site with YJ _ _ ?xs=>assert(Entry:QJ.entry_call en(strlit "acct_new")xs b ls rt)end.
{ exists vs;split;[exact A|split;[exact L|eapply YaoZ;exact Body]]. }
assert(G:YiN start(strlit "empty_trie_root"))by(change(YiN s0(strlit "empty_trie_root"));eapply(Y5x _ guestAst _ s0 false);[discriminate|exact D|vm_compute;reflexivity]).
pose proof(Ybp1 start en _ _ b ls rt addr M(Yaa _ _ _ D)G At Site Entry Floor)as Foot.
assert(Ce:code en=Yi)by exact C.
pose proof(Yh0 _(set_locals ls(dec_clock en))addr Ce Foot(_,_) (reached_root _ _) (QbI.checked_callee _ _ _ _ _ _ Ce Entry)_ _ Make)as Keep.
change(memory(Yj t)addr=memory s addr);rewrite Exit,Close,(Ykz _ _ _ _ Tail);exact Keep.
Qed.
End Qacn.
Module QRS.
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
Import Qda QbC QaB Qu2.
Import SourceSemantics Parameters.
Import Qaf QG QJ Qab Qacn Qic.
Theorem Yd8B input ctxt s0 k s t ret:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in reached QG.entry_call start(Yh guestFn_get_account)s ->evaluate(Yh guestFn_get_account,s)=(Some(panSem.Return ret),t) ->exists args ls result z,extra.OPT_MMAP(eval s)[loc "addr"]=Some args/\lookup_code Yi(strlit "get_account_optional")args=Some(Yh guestFn_get_account_optional,(ls,One)) /\ evaluate(Yh guestFn_get_account_optional,set_locals ls(dec_clock s))=(Some(panSem.Return result),z) /\ forall a,scratchStart<=w2n a ->memory t a=memory z a.
Proof.
intros D start Site Run.
assert(C:code start=Yi)by exact(evaluate_decls_functions _ guestAst s0 D).
pose proof(YN _ _ C _ _ Site)as Cs;rewrite YxI in Site,Run.
destruct(YMU _ _ _ _ _ _ _ _ _ _ Site Run)as(args&pc&ls&rt&val&z&last&A&L&_&Get&Post&Tail&Final).
assert(Fn:FLOOKUP Yi(strlit "get_account_optional")=Some([(strlit "addr",One)],(Yh guestFn_get_account_optional,One)))by(vm_compute;reflexivity).
rewrite Cs in L;pose proof L as LL;unfold lookup_code in LL;rewrite Fn in LL;destruct(_&&_)%bool in LL;[injection LL as<- _<-|discriminate LL].
exists args,ls,val,z;split;[exact A|split;[exact L|split;[exact Get|]]];intros a High.
lazymatch type of Tail with evaluate(_,?st)=_=>set(b:=st)in*end.
destruct(YaG(If YrW Yg7 panLang.Skip)_ _ _ _ eq_refl Tail)as(u&Test&End).
change(memory(Yj t)a=memory z a);rewrite Final,(Ykz _ _ _ _ End).
destruct(YrC _ _ _ _ Test)as[(flag&V&Nonzero&Call)| ->];[|reflexivity].
assert(Guard:reached QG.entry_call start(If YrW Yg7 panLang.Skip)b)by(eapply reached_child;[exact Post|apply seq_left_run]).
assert(Active:reached QG.entry_call start Yg7 b).
{ eapply reached_child;[exact Guard|];pose proof(branch_run YrW Yg7 panLang.Skip b flag V)as Choice.
destruct(bool_decide(flag=n2w 0))eqn:Z;[apply bool_decide_spec in Z;contradiction|exact Choice]. }
exact(Yd8A input ctxt s0 k b u a D Active High Call).
Qed.
End QRS.
Module Qaco.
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
Import QaM Qwt QG Qlc.
Import QN QJ ProtectedGlobal.
Import string.
Open Scope N_scope.
Import Parameters.
Import QY.
Import alignment.
Import panLang.
Import QaCs QiB QbX.
Import SourceSemantics.
Import Qdc QaH.
Local Opaque guestAst Yi.
Import Qab Qacd QRS.
Lemma Yd8C input ctxt s0 k root rootst result lookup addr:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in reached QG.entry_call start root rootst ->Yd7t root rootst result lookup ->scratchStart<=w2n addr ->memory lookup addr=memory result addr.
Proof.
intros D start Root(get&final&acc&args&ls&value&Visit&Get&Args&Lookup&Body&Frame)Floor.
destruct(Yd8B input ctxt s0 k get final acc D(reached_trans _ _ _ _ _ _ Root Visit)Get)as(ys&ls' &v&z&A&L&E&High).
change(extra.OPT_MMAP(eval get)[Var Local(strlit "addr")]=Some ys)in A;rewrite Args in A;injection A as<-.
rewrite Lookup in L;injection L as<-;rewrite Body in E;injection E as<- <-.
change(memory(Yj lookup)addr=memory result addr);rewrite Frame;exact(High addr Floor).
Qed.
End Qaco.
Module Qacp.
Import Qas.
Import alignment.
Import QbO.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ QaM Qdc ProtectedGlobal.
Open Scope N_scope.
Import Parameters.
Import QaX.
Import SourceSemantics.
Import QaT.
Local Opaque guestAst Yi.
Import lemmas.
Import QhI QbY Qab Qbi Qat QfS Qa0 QdY Qeg Qa9.
Lemma tx_row_compatible r:List.In r tx_rows ->YP3 r.
Proof. cbn[tx_rows List.In];intros H;repeat destruct H as[<-|H];try contradiction;unfold YP3,YlI;cbn[record_key_size record_stride];intuition(vm_compute;congruence). Qed.
Import Qc2 Qb3 Qbi Qcx.
Definition message_access_rows:=[Build_record_table 152 20 24 4;Build_record_table 160 52 56 4].
Import QaD Qdw.
Lemma YpP {F}(s:state 64 F)bs pl rows n bo arr tx log builder msg fence first owns: (forall b len,YS bs pl rows n bo arr tx log builder fence first b len ->owns b len) ->YaV s bs tx msg fence first owns ->Ya6 s bs pl rows n bo arr tx log builder.
Proof.
intros Cover(hp&old&fresh&warm&Hp&Al&Hi&BG&TG&MG&Top&End&Bs&Ts&Block&Tx&Warm&Group&Names&Bounds).
exists hp,old,fresh;split;[exact Hp|split;[exact Al|split;[exact Hi|split;[exact BG|split;[lia|split;[exact Bs|split;[exact Ts|split;[exact Block|split;[exact Tx|]]]]]]]]].
assert(RowIncluded:forall b len,YdP(YbE bs pl rows n log bo arr builder tx)tx b len ->owns b len)by(intros b l O;apply Cover;now left).
split.
- rewrite map_app in Names;revert Names;generalize(map Yo warm);generalize(map Yo(old++fresh));intros xs ys;induction xs as[|a xs IH];intros Clean;[constructor|inversion Clean as[|? ? No Tail];subst;constructor;[intro I;apply No;apply in_or_app;now left|exact(IH Tail)]].
- split;[|intros b len O;exact(Bounds _ _(RowIncluded _ _ O))].
destruct(Ycxz s hp owns((old++fresh)++warm) (old++fresh)ltac:(intros;apply in_or_app;now left)Group)as(Has&Separated).
split;[|exact Separated];intros r R;destruct(Has r R)as(Ready&Apart);split;[exact Ready|];intros b len c k O Seg;exact(Apart _ _ _ _(RowIncluded _ _ O)Seg).
Qed.
End Qacp.
Module Q77.
Import Qas QR2 QaD Qai.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ QaM Qag Qdc QU ProtectedGlobal.
Open Scope N_scope.
Import Parameters.
Import QQ QY QgW Qhy QaX QG.
Import SourceSemantics.
Import Qac Qah QaT QG.
Local Opaque guestAst Yi.
Import lemmas.
Import Qaw QU Qdf Qac QhI Qan QgP Qag QbY Qab Qat Qcd QfS Qa9 QcH Qau.
Import alignment.
Import QbO.
Import alignment.
Import QW5 QDS Qba QO5 Qcd QCh Qbj Qdw Q2i QR2 Qacd Qaco Qig QGZ QbO QD1 Qacp.
Theorem Yd8D input ctxt s0 k sys dispatch ex ef target value lower bs pl rows n bo arr tx log builder msg fence first(owns:word 64->N->Prop)(Cover:forall b l,YS bs pl rows n bo arr tx log builder fence first b l ->owns b l):evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in reached QG.entry_call start(Yh guestFn_process_unchecked_system_transaction)sys ->reached(Yh guestFn_process_unchecked_system_transaction)sys YaN dispatch ->reached YaN dispatch(Yh guestFn_ext_code_of)ex ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->lower<=clock(snd(evaluate(Yh guestFn_process_unchecked_system_transaction,sys))) ->YaV ex bs tx msg fence first owns ->Yaj bs tx ->w2n YG<=w2n bs ->Ya ex(strlit "addr")target ->w2n target+20<=dimword 64 -> (forall a,YcI target 20 a ->exists b len,owns b len/\YD b len a) ->evaluate(Yh guestFn_ext_code_of,ex)=(Some(panSem.Return value),ef) ->YaV ef bs tx msg fence first owns/\ (forall a,YlO dispatch msg a ->memory ef a=memory ex a) /\ (forall a,YO1 start bs a ->memory ef a=memory ex a).
Proof.
intros D start Sys Active LocalSite U P Time G Order Floor Key Fit Query Run.
pose proof(reached_trans _ _ _ _ _ _ Active LocalSite)as Site.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YQ guestAst _ s0 D)]).
pose proof(path_mapped _ _ _ _ M(reached_trans _ _ _ _ _ _ Sys Site))as Me.
destruct(Yd7u _ _ ex ef target value(reached_root _ _) (proj1 Me)Key Run)as(mark&after&result&rv&lookup&codefin&cv&Addr&Entry&Mark&After&Tail&Visit&Code&CodeAddr&Exit&Matched&_&_&Memory&_).
assert(Gm:YaV mark bs tx msg fence first owns)by(change(YaV(Yj mark)bs tx msg fence first owns);rewrite Entry;exact G).
assert(Mm:mapped mark)by(change(mapped(Yj mark));rewrite Entry;exact Me).
set(row:=Build_record_table 8 20 24 32).
destruct(Yd44 mark after bs pl rows n bo arr tx log builder msg fence first owns Cover row target "addr" Mm Gm(or_introl eq_refl)Addr Fit Query Mark)as(Ga&Wa).
assert(Ka:Ya after(strlit "addr")target)by(destruct(Ydh mark after None _ _ Mark)as(pc&l&sh&v&fin&En&Ev&Eq&Names);unfold Ya;rewrite Names;exact Addr).
pose proof(path_mapped _ _ _ _ Me After)as Ma.
set(protected:=fun a=>YlO dispatch msg a \/YO1 start bs a).
assert(Obs:forall a,protected a ->YJQ owns a).
{ intros a[Dispatch|Older].
- exact(proj1(message_external_region ex bs tx msg fence first owns a G(Cover _ _(or_intror(conj eq_refl eq_refl))) (YVH _ _ _ Dispatch))).
- left;exists(n2w 88),(w2n bs+80-88);split.
+apply Cover;left;left;unfold YbE;right;right;right;right;right;auto.
+unfold YD;change(w2n(n2w 88:word 64))with 88.
pose proof(Yd7k _ _ _ Older);pose proof(proj1(proj2 Older));lia. }
assert(Rpair:YaV result bs tx msg fence first owns/\forall a,protected a ->memory result a=memory after a).
{ destruct(YzX _ _ after result target rv After(proj1 Ma)Ka Tail)as[Hit|(m&z&last&v&A&Fm&W&Where&Read&Final)].
- split;[|intros a _;change(memory(Yj result)a=memory after a);now rewrite Hit].
change(YaV(Yj result)bs tx msg fence first owns);rewrite Hit;exact Ga.
- assert(G2:YaV m bs tx msg fence first owns)by(change(YaV(Yj m)bs tx msg fence first owns);rewrite Fm;exact Ga).
assert(M2:mapped m)by(change(mapped(Yj m));rewrite Fm;exact Ma).
destruct(Yd44 m z bs pl rows n bo arr tx log builder msg fence first owns Cover row target "addr" M2 G2(or_introl eq_refl)A Fit Query W)as(G3&Wz).
assert(K3:Ya z(strlit "addr")target)by(destruct(Ydh m z None _ _ W)as(pc&l&sh&w&fin&En&Ev&Eq&Names);unfold Ya;rewrite Names;exact A).
destruct(Yd7r input ctxt s0 k sys dispatch z last lower bs pl rows n bo arr tx log builder msg fence first owns Cover target v D Sys Active(reached_trans _ _ _ _ _ _ LocalSite Where)U P G3 Floor K3 Fit Query Read Time)as(End&Wb&Earlier).
split;[change(YaV(Yj result)bs tx msg fence first owns);rewrite Final;exact End|].
intros a O;change(memory(Yj result)a=memory after a);rewrite Final;change(memory last a=memory after a).
assert(Preserved:memory last a=memory z a)by(destruct O as[Legacy|Old];[exact(Wb a Legacy)|exact(Earlier a Old)]).
rewrite Preserved,(Wz a(Obs a O)).
change(memory(Yj m)a=memory after a);now rewrite Fm. }
destruct Rpair as(Gr&Wr).
pose proof Gr as(hp&old&fresh&warm&H&Al&Hi&BsFit&TxFit&MsgBase&MsgTop&FirstBound&BG&_).
destruct(Memory hp Me H Hi)as(next&Hn&Span&Ts&Dom&Byte&Old).
pose proof(reached_trans _ _ _ _ _ _ Site Visit)as Lookup;pose proof(reached_trans _ _ _ _ _ _ Sys Lookup)as Root.
pose proof(Y1Z start lookup next M(Yaa _ _ _ D)Root Hn)as An.
destruct(Ym5 input ctxt s0 k sys _ lookup D Sys Lookup)as(owner&BsL&Buf).
pose proof G as(h&o&f&warm0&_&_&_&_&_&_&_&_&B0&_).
assert(B:FLOOKUP(globals lookup)(strlit "bs")=FLOOKUP(globals ex)(strlit "bs"))by(exact(proj2(Yaf _ _(proj1 Qdf.block_pointer_after_init) (Yh guestFn_ext_code_of)ex _ lookup(proj1 Me)eq_refl Visit))).
rewrite B,B0 in BsL;injection BsL as<-.
assert(Gl:YaV lookup bs tx msg fence first owns).
{ apply(YJ2 result lookup bs tx msg fence first owns hp next);try assumption;now rewrite B,B0,BG. }
destruct(Yd7J lookup codefin bs pl rows n bo arr tx log builder msg fence first owns Cover cv(path_mapped _ _ _ _ M Root)Gl Buf(proj1 Order)(proj2 Order)Code)as(End&Wc).
pose proof(proj2(Yd6a lookup codefin bs pl rows n bo arr tx log builder cv(path_mapped _ _ _ _ M Root) (YpP lookup bs pl rows n bo arr tx log builder msg fence first owns Cover Gl)Buf(proj1 Order)(proj2 Order)Code))as CodeOlder.
split;[change(YaV(Yj ef)bs tx msg fence first owns);rewrite Exit;exact End|].
assert(Chain:forall a,protected a ->memory codefin a=memory lookup a ->memory lookup a=memory result a ->memory ef a=memory ex a).
{ intros a KeptWord CodeKeep Keep;change(memory(Yj ef)a=memory ex a);rewrite Exit;change(memory codefin a=memory ex a).
rewrite CodeKeep,Keep,(Wr a KeptWord),(Wa a(Obs a KeptWord));change(memory(Yj mark)a=memory ex a);now rewrite Entry. }
split.
- intros a O;apply Chain;[now left|exact(Wc a(YVH _ _ _ O))|].
destruct O as[(_&Limit)|(High&_)];[apply Old;lia|].
exact(Yd8C input ctxt s0 k(Yh guestFn_ext_code_of)ex result lookup a D(reached_trans _ _ _ _ _ _ Sys Site)Matched High).
- intros a Earlier;apply Chain;[now right| |].
+exact(CodeOlder a(Yd7k _ _ _ Earlier) (proj1(proj2 Earlier))).
+apply Old;pose proof(proj1(proj2 Earlier));lia.
Qed.
Theorem Yd8E input ctxt s0 k sys dispatch ex ef target value lower bs pl rows n bo arr tx log builder msg fence first(owns:word 64->N->Prop)(Cover:forall b l,YS bs pl rows n bo arr tx log builder fence first b l ->owns b l):evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in reached QG.entry_call start(Yh guestFn_process_unchecked_system_transaction)sys ->reached(Yh guestFn_process_unchecked_system_transaction)sys YaN dispatch ->reached YaN dispatch(Yh guestFn_ext_code_of)ex ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->lower<=clock(snd(evaluate(Yh guestFn_process_unchecked_system_transaction,sys))) ->YaV ex bs tx msg fence first owns ->Yaj bs tx ->w2n YG<=w2n bs ->Ya ex(strlit "addr")target ->w2n target+20<=dimword 64 -> (forall a,YcI target 20 a ->exists b len,owns b len/\YD b len a) ->evaluate(Yh guestFn_ext_code_of,ex)=(Some(panSem.Return value),ef) ->YaV ef bs tx msg fence first owns/\forall a,YlO dispatch msg a ->memory ef a=memory ex a.
Proof.
intros D start Sys At Site U P Time Group Order Floor Key Fit Query Run.
destruct(Yd8D input ctxt s0 k sys dispatch ex ef target value lower bs pl rows n bo arr tx log builder msg fence first owns Cover D Sys At Site U P Time Group Order Floor Key Fit Query Run)as(Final&Keep&_).
exact(conj Final Keep).
Qed.
End Q77.
