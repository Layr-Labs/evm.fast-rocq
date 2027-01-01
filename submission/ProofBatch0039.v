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
Module Qj8.
Import Base Classical.
Import words.
Import finite_map alist.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ Qav Qaq QaH QG.
Open Scope N_scope.
Import asm.
Import panLang.
Import QU QhS QaM QaX Qa3 Qax Qa6 Qad Qbb QQ QbL.
Import Parameters.
Import lemmas.
Import Qda QaS Qbr Qhz QtJ QbH Qoa QY Qbx Qh7 Qae.
Import alignment.
Import QwS.
Local Opaque Yi guestAst evaluate.
Import Qvo QuP QaS ProtectedGlobal Qda.
Import Qfe Qpa Qc7 QkC Qav Qbw Qac QaCg QQq.
Local Opaque Yi guestAst evaluate.
Import Qy5 QCa Qpa Qc7 QbI Qch QaS.
Definition YbeY:=Seq panLang.Skip(Seq warm_sender Y6P).
Definition YbeZ(p:prog 64):=match p with|Call _ f[Var Local k;panLang.Load _ _;Const _]=>bool_decide(f=strlit "htab_set")&&bool_decide(k=strlit "aa") |_=>false end.
Import QnT.
Definition Ybea:=match Yh guestFn_htab_new with DecCall _ _ _ _ q=>q|_=>panLang.Skip end.
Example table_floor_checks:arena_check Ybd8 Ybea=true/\ Yh guestFn_htab_new=DecCall(strlit "t")One(strlit "alloc")[Const(n2w 88)]Ybea/\ check_marks[]YbeY=true/\Yg5 YbeY=true/\ excludes_site YmI YFh YbeY=true/\ forallb(YaF YbeZ writer_family)(functions guestAst)=true/\YbeZ(Y61 access_key)=true.
Proof. vm_compute;repeat split;reflexivity. Qed.
Definition Ybeb(p:prog 64):=match p with Seq(Assign Local _ _) (Seq(While _(Seq call _))_) =>YbeZ call|_=>false end.
Definition Ybec:=[seq_second;seq_second;seq_second;seq_second;seq_second].
Example access_entry_checks:unique_route(binding_tail::Ybec)Ybeb YbdD YSr/\ slot_route(strlit "aa")Ybec YbeY=true.
Proof. vm_compute;repeat split;reflexivity. Qed.
Lemma Ybed {F}(s t:state 64 F)tab ret:mapped s ->Yn s tab ->w2n tab<=w2n Yy ->evaluate(Yh guestFn_htab_new,s)=(Some(panSem.Return ret),t) ->YaK(w2n tab+88)(globals t).
Proof.
intros M Hp Lim Run;destruct table_floor_checks as(Checked&Shape&_);rewrite Shape in Run.
destruct(Ybc _ _ _ _ _ _ _ _ Run)as(vs&pc&ls&sh&val&z&fin&Args&Lookup&Body&Tail& ->).
cbn[extra.OPT_MMAP eval]in Args;injection Args as<-.
rewrite(proj1 M)in Lookup;destruct(Yeb _ _ _ _ _ _ _ _ YeA Lookup)as(n&Ns&Word& ->);injection Ns as Eq;subst n.
lazymatch type of Body with evaluate(_,?st)=_=>set(en:=st)in Body end.
destruct(YdX en z(n2w 88)val(proj1 M)Word Body)as(p&Ptr&Room&Fit&_&_&Gl).
change(Yn s p)in Ptr;unfold Yn in Hp,Ptr;rewrite Hp in Ptr;injection Ptr as<-.
specialize(Room Lim);change(w2n tab+88<=w2n(Yab tab(n2w 88)))in Room.
assert(Floor:YaK(w2n tab+88)(globals z)).
{ exists(Yab tab(n2w 88));split;[rewrite Gl,FLOOKUP_UPDATE;reflexivity|lia]. }
lazymatch type of Tail with evaluate(_,?st)=_=>exact(Yps _(YsV _)_(Ybd9 _)_ Checked st fin _(YI _ _ _ _ Body M)Floor Tail Logic.I)end.
Qed.
Theorem Ybee {F}(start s:state 64 F)tab:mapped start ->base_addr start=n2w sourceBase ->reached QG.entry_call start YSr s ->Ya s(strlit "aa")tab ->forall t,reached YSr s(Y61 access_key)t ->YaK(w2n tab+88)(globals t).
Proof.
intros M Base Site Aa t At;destruct access_entry_checks as(Route&Slot).
destruct(YeW _ _ _ _ start s Route(proj1 M)Site)as(u&Before&Steps).
pose proof(path_mapped _ _ _ _ M Before)as Mu;pose proof(proj1 Mu)as C.
destruct(Ybe2 start u M Base Before)as(base&Ptr&hp&Hp&Low&Fit).
rewrite(proj2 address_constructor_syntax)in Steps;destruct Steps as(q&v& [= <-] &Edge&Rest).
destruct(Yl0 _ _ _ _ _ _ _ _ u v Route C Edge)as(pc&ls&rt&val&z& (vs&A&L&Tick) &B& ->).
cbn[extra.OPT_MMAP eval]in A;injection A as<-.
assert(Fn:FLOOKUP Yi(strlit "htab_new")=Some([(strlit "key_len",One);(strlit "cap",One)],(Yh guestFn_htab_new,One)))by(vm_compute;reflexivity).
unfold lookup_code in L;rewrite C,Fn in L;destruct(_&&_)%bool in L;[|discriminate L].
injection L as BP LS RT;subst pc ls rt.
lazymatch type of B with evaluate(_,?st)=_=>set(en:=st)in B end.
destruct(YaaI en z hp(n2w 20)(n2w 64)val C Hp Fit eq_refl eq_refl ltac:(vm_compute;reflexivity)B)as(-> &_).
lazymatch type of Rest with follows_route _ _ ?st _ _=>set(installed:=st)in*end.
assert(Ci:code installed=Yi)by(exact(eq_trans(evaluate_code_invariant _ _ _ _ B)C)).
change(follows_route Ybec YbeY installed YSr s)in Rest.
pose proof(Ym5 Ybec Ybeb YbeY YSr(strlit "aa")installed s(proj2 Route)Slot Ci Rest)as Eq.
unfold Ya in Aa;rewrite Aa in Eq;change(Some(ValWord tab)=Some(ValWord hp))in Eq;injection Eq as<-.
pose proof(Ybed en z tab _ Mu Hp Fit B)as Floor.
destruct table_floor_checks as(_&_&Marks&Pure&NoMem&Table&Mark).
destruct output_floor_checks as(_&Closed&_).
assert(Next:reached YbeY installed(Y61 access_key)t)by(exact(reached_trans _ _ _ _ _ _(YdH _ _ _ _ _ Rest)At)).
refine(YnQ YbeY installed(w2n tab+88)Ci _ YbeZ Table Marks Pure Floor _ _ Next Mark).
intros p st args Path Here;pose proof(YaU _ _ Closed _ _ _ _ Ci NoMem Path)as Absent.
destruct p;cbn[YN]in Here;try contradiction;destruct Here as[->_];discriminate Absent.
Qed.
End Qj8.
Module QaCl.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem.
Import Qad QN.
Open Scope N_scope.
Import panLang.
Import QQ QT QJ.
Local Opaque evaluate.
Import Ast.
Import lemmas.
Import alist.
Import panProps.
Import asm.
Import Qao Qbb Qa6 Qaa Qgb.
Import Parameters.
Local Opaque Yi.
Local Opaque Yi.
Import ProtectedGlobal.
Import QaM QvB QqZ.
Import alignment.
Import QaP.
Import HostMemory.
Import SourceSemantics.
Import Qxs Qa8g Qa8f Qa8Y QGg.
Definition Ybef(p:word64)(size:N)(q:word64)(len:N):Prop:=w2n p+size<=w2n q \/w2n q+len<=w2n p.
Definition after_workspace(st pad p:word64):Prop:=w2n st+200<=w2n p/\w2n pad+136<=w2n p.
Theorem Ybeg {F} (s:state 64 F)node hp st pad:let child:=YkY(memory s)node in let len:=length_at(memory s)node in let value:=theWord(memory s(node+n2w 160)%w)in let vlen:=theWord(memory s(node+n2w 168)%w)in let ptr:=byte_align value in mapped s ->sourceBase<=w2n node ->aligned 3 node ->w2n node+176<=w2n hp ->w2n hp<=w2n Yy ->aligned 3 st ->aligned 3 pad ->after_workspace st pad node ->memory s node=panSem.Word(n2w 3) ->w2n vlen<=heapEnd -> ((n2w 0<+vlen)%w=true ->memaddrs s ptr/\w2n ptr+8<=w2n hp/\after_workspace st pad ptr/\Ybef ptr 8 node 176) -> (forall i,i<16 ->child i<>n2w 0 ->w2n(child i)+32<=w2n hp/\after_workspace st pad(child i) /\Ybef(child i)32 node 176) -> (forall i,i<16 ->YS8(child i)(tag_at(memory s)node i)(len i) ->ordinaryDomain(child i+n2w 16)%w/\w2n(len i)<=heapEnd/\ (forall j,j<16 ->child j<>n2w 0 ->child i=child j \/Ybef(child i)32(child j)32) /\ ((n2w 0<+vlen)%w=true ->Ybef ptr 8(child i)32)) ->YbKh s node hp st pad.
Proof.
intros child len value vlen ptr(_&D)Base Al Room Lim As Ap Ws Kind VL Value Children Digest.
pose proof(w2n_lt hp)as Bound;destruct Ws as(St&Pad).
assert(A:forall i,i<=168 ->w2n(node+n2w i)%w=w2n node+i)by(intros;apply Yo;lia).
assert(Addr:forall i,i<=168 ->i mod 8=0 ->ordinaryDomain(node+n2w i)%w).
{ intros i I Mod;apply Y5K;try(rewrite A by lia);try(change(w2n Yy)with scratchStart in Lim;lia).
apply aligned_iff;rewrite A by lia;apply aligned_iff in Al;change(w2n node mod 8=0)in Al;change((w2n node+i)mod 8=0);lia. }
set(tag:=tag_at(memory s)node).
set(frame:=YbK5(memory s)node child tag value vlen).
set(low:=fun a=>YbK3 node child tag a \/YbK1 node value vlen a).
assert(Cases:forall a,low a ->(w2n node+32<=w2n a<=w2n node+168) \/ (exists i,i<16/\child i<>n2w 0/\w2n(child i)<=w2n a<=w2n(child i)+16) \/ ((n2w 0<+vlen)%w=true/\a=ptr)).
{ intros a[(i&I& [->|[Non[->|[_ ->]]]])|[[<-|[<-|[]]]|[Pos ->]]].
- left;unfold slot_address;rewrite A by lia;lia.
- right;left;exists i;repeat split;auto;lia.
- right;left;exists i;destruct(Children i I Non)as(CS&_);rewrite Yo by lia;repeat split;auto;lia.
- left;rewrite A by lia;lia.
- left;rewrite A by lia;lia.
- auto. }
assert(Protected:forall a,low a ->w2n a+8<=w2n hp/\after_workspace st pad a/\ (w2n a<w2n node \/w2n node+32<=w2n a)).
{ intros a Live;destruct(Cases a Live)as[Within|[(i&I&Non&CR)|(Pos& ->)]].
- unfold after_workspace;repeat split;lia.
- destruct(Children i I Non)as(CS& (S&P) &Apart);unfold Ybef in Apart;unfold after_workspace;repeat split;lia.
- destruct(Value Pos)as(_&VS& (S&P) &Apart);unfold Ybef in Apart;unfold after_workspace;repeat split;lia. }
assert(Safe:forall a,cells frame a ->(w2n a<w2n node \/w2n node+32<=w2n a) /\after_workspace st pad a).
{ intros a[M|[V|High]];[specialize(Protected a(or_introl M))|specialize(Protected a(or_intror V))|];unfold after_workspace in*;intuition lia. }
unfold YbKh;fold child tag len value vlen frame.
split;[exact Kind|split;[rewrite D;apply Addr;lia|split;[rewrite D;apply Addr;lia|]]].
split;[intros Pos;exact(proj1(Value Pos))|split;[exact VL|split;[intros a R;exact(proj1(Protected a R))|]]].
split;[intro H;specialize(Safe _ H);rewrite A in Safe by lia;lia|].
split;[intro H;specialize(Safe _ H);rewrite A in Safe by lia;lia|].
split;[intros i I;unfold slot_address;apply Addr;lia|split;[exact As|split;[exact Ap|split;[lia|split;[lia|]]]]].
split;[intros a H[X Y];destruct(Safe _ H)as(_&S&P);lia|split;[intros a H[X Y];destruct(Safe _ H)as(_&S&P);lia|]].
intros i I Need;destruct(Digest i I Need)as(Dom&Size&Distinct&ValueApart).
destruct(Children i I(proj1 Need))as(CS&_&Apart);unfold Ybef in Apart.
split;[exact Dom|split;[change heapEnd with 33806089704 in Size;change(dimword 64)with 18446744073709551616;lia|]].
set(a:=(child i+n2w 24)%w);assert(Loc:w2n a=w2n(child i)+24)by(unfold a;apply Yo;lia).
intros[M|[V|High]];[pose proof(Cases a(or_introl M))as R|pose proof(Cases a(or_intror V))as R|lia];destruct R as[Own|[(j&J&Non&Site)|(Pos&Eq)]];try lia;first[destruct(Distinct j J Non)as[E|Disj];[rewrite E in Loc;lia|unfold Ybef in Disj;lia]|specialize(ValueApart Pos);unfold Ybef in ValueApart;subst a;rewrite<-Eq in ValueApart;lia].
Qed.
End QaCl.
Module QtW.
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
Import Qao Qbb Qa6 Qgb.
Import Parameters.
Local Opaque Yi.
Local Opaque Yi.
Import ProtectedGlobal.
Import QaM QvB Qav Qbp Qan QlY Qcr QlJ QG.
Definition YKO f:=List.existsb(fun k=>bool_decide(f=k))(map strlit["mem_init";"sha256_init";"keccak_init";"alloc";"trap_with"]).
Definition Ybeh(p:prog 64):=match p with|DecCall k _ f _ _=>bool_decide(k=strlit "mark") &&bool_decide(f=strlit "scratch_mark") ||bool_decide(k=strlit "nd") &&bool_decide(f=strlit "alloc") |Dec k _ _ _=>bool_decide(k=strlit "k") |If(Cmp _(Var Local k)_)_ _=>bool_decide(k=strlit "found") |_=>false end.
Example early_trie_exclusion:forallb(YaF Ybeh YKO)(functions guestAst)=true.
Proof. vm_compute;reflexivity. Qed.
Lemma Ybei {F} a b(s dest:state 64 F)p:code s=Yi ->excludes_site Ybeh YKO a=true ->Ybeh p=true ->reached(Seq a b)s p dest ->exists u,evaluate(a,s)=(None,u) /\reached b u p dest.
Proof.
intros C Early Mark Visit;destruct(Ya5 _ _ _ _ Visit)as[(<- & <-)|(q&t&Edge&Tail)];[discriminate|].
inversion Edge;subst.
- pose proof(YaU _ _ early_trie_exclusion _ _ _ _ C Early Tail);congruence.
- eauto.
Qed.
Theorem Ybej {F} (s u:state 64 F)p:mapped s ->base_addr s=n2w sourceBase ->Ybeh p=true ->reached QG.entry_call s p u ->Yb6 u Yc1 Yc0 YG.
Proof.
intros M Base Mark Path;destruct(Ya5 _ _ _ _ Path)as[(<- & <-)|(q&t&Edge&Tail)];[discriminate|].
inversion Edge;subst.
match goal with E:QJ.entry_call _ _ _ _ _ _|- _=>destruct E as(vs&Args&L&_);unfold lookup_code in L;rewrite(proj1 M),entry_declaration in L;destruct(_&&_)%bool in L;[injection L as<- _ _|discriminate]end.
lazymatch type of Tail with reached _ ?x _ _=>change(reached(Yh guestFn_main)x p u)in Tail end.
rewrite main_scratch_prefix in Tail.
lazymatch type of Tail with reached _ ?x _ _=>set(entry:=x)in Tail end.
assert(C:code entry=Yi)by exact(proj1 M).
destruct(Ybei YgB _ entry u p C eq_refl Mark Tail)as(a&Mem&T1).
pose proof(evaluate_code_invariant _ _ _ _ Mem)as Ca;rewrite C in Ca.
destruct(Ybei Ynl _ a u p Ca eq_refl Mark T1)as(b&Sha&T2).
pose proof(evaluate_code_invariant _ _ _ _ Sha)as Cb;rewrite Ca in Cb.
destruct(Ybei YnR _ b u p Cb eq_refl Mark T2)as(c&Sponge&T3).
exact(Y97 entry a b c M Base Mem Sha Sponge p u T3).
Qed.
Import SourceSemantics.
Local Transparent Yi.
Local Opaque guestAst.
End QtW.
Module Qw4.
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
Import Qao Qbb Qa6 Qgb.
Import Parameters.
Local Opaque Yi.
Local Opaque Yi.
Import QaM QvB Qav Qbp QlJ QG QcT QkC QaJ Qcj Qg0 QfT.
Import QN QJ ProtectedGlobal.
Import string.
Open Scope N_scope.
Import Qcj.
Import Parameters.
Import QaJ Qav QPZ.
Import alignment.
Import QcT.
Section InitializedHeap.
Variable observe:prog 64->bool.
Hypothesis writers:forallb(YaF observe writer_family)(functions guestAst)=true.
Hypothesis initializers:forallb(YaF observe YjX)(functions guestAst)=true.
Hypothesis first:excludes_site observe YjX YgB=true.
Hypothesis root_off:observe QG.entry_call=false.
Hypothesis body_off:observe(Seq YgB YoO)=false.
Theorem YCI {F} (s u:state 64 F)p:mapped s ->base_addr s=n2w sourceBase ->observe p=true ->reached QG.entry_call s p u ->YgH u.
Proof.
intros M Base Mark Path;destruct(Ya5 _ _ _ _ Path)as[(<- & <-)|(q&t&Edge&Tail)];[congruence|].
inversion Edge;subst.
match goal with E:QJ.entry_call _ _ _ _ _ _|- _=>destruct E as(vs&Args&L&_);unfold lookup_code in L;rewrite(proj1 M),entry_declaration in L;destruct(_&&_)%bool in L;[injection L as<- _ _|discriminate]end.
lazymatch type of Tail with reached _ ?x _ _=>change(reached(Seq YgB YoO)x p u)in Tail end.
destruct(Ya5 _ _ _ _ Tail)as[(<- & <-)|(q&t&Edge2&More)];[congruence|].
inversion Edge2;subst.
- pose proof(YaU observe YjX initializers YgB(set_locals ls(dec_clock s))p u(proj1 M)first More);congruence.
- lazymatch goal with Init:evaluate(YgB,?st)=(None,?a) |- _=>pose proof(Yy6 st a M Base Init)as(hp&fp&sp& (Ptr&_) &Lo&Hi&_&_&_&Align&_);pose proof(evaluate_invariants _ _ _ _ Init)as(_&_&_&_&BaseA&_);assert(InitRange:YgH a)by(exact(ex_intro _ hp(conj Ptr(conj Lo(conj Hi Align)))));assert(C:code a=Yi)by(exact(eq_trans(evaluate_code_invariant _ _ _ _ Init)(proj1 M)));assert(B:base_addr a=n2w sourceBase)by(exact(eq_trans BaseA Base));assert(Rel:YV5 YoO a 0)by(apply(Yb2o YoO a C post_init_marks);intros lower Sites k sh tail inner Visit Low;exact(YbLX YoO a lower C B Sites InitRange post_init_heap_frame _ inner Visit eq_refl Low));exact(YbdS YoO a 0 C B Rel observe writers InitRange post_init_heap_frame p u More Mark(N.le_0_l _))end.
Qed.
End InitializedHeap.
End Qw4.
Module QaCm.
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
Import QT QU QaN QN Qbb Qaa.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import alignment.
Import Qcs Qrl QJ Qbp.
Definition Ybek {F}(addr:word 64)(q:prog 64)(s:state 64 F):Prop:=match q with|Store a e=>forall dst v,eval s a=Some(ValWord dst) ->eval s e=Some v ->misses_words addr dst(flatten v) |StoreByte a _=>forall dst,eval s a=Some(ValWord dst) ->addr<>byte_align dst|_=>True end.
Definition YNk {F} addr p(s:state 64 F):=forall q t,reached p s q t ->Ybek addr q t.
Lemma Ybel {F} addr p(s:state 64 F):YNk addr p s ->Yft p s addr.
Proof. intro Safe;split;[intros a e st dst v At;exact(Safe _ _ At dst v)|intros a e st dst At;exact(Safe _ _ At dst)]. Qed.
Lemma Y8X {F} addr p q(s:state 64 F):YNk addr p s -> (forall u,evaluate(p,s)=(None,u) ->YNk addr q u) ->YNk addr(Seq p q)s.
Proof.
intros L R z t At;destruct(Ya5 _ _ _ _ At)as[(<- & <-)|(a&u&Step&More)];[exact Logic.I|].
inversion Step;subst;[exact(L _ _ More)|eapply R;eassumption].
Qed.
Lemma Ybem {F} addr g p q(s:state 64 F):YNk addr p s ->YNk addr q s ->YNk addr(If g p q)s.
Proof.
intros L R z t At;destruct(Ya5 _ _ _ _ At)as[(<- & <-)|(a&u&Step&More)];[exact Logic.I|].
inversion Step;subst;match type of More with reached(if ?g then _ else _)_ _ _=>destruct g end;[exact(L _ _ More)|exact(R _ _ More)].
Qed.
Lemma Y2F {F} addr p(s:state 64 F):Ybek addr p s -> (forall q t,~child_run p s q t) ->YNk addr p s.
Proof. intros Safe Stop q t At;destruct(Ya5 _ _ _ _ At)as[(<- & <-)|(a&u&Step&More)];[exact Safe|exfalso;exact(Stop _ _ Step)]. Qed.
Theorem Yben {F} d p:copy_block d p ->forall(s:state 64 F)dst x size addr,Ya s(strlit "dst")dst ->Ya s(strlit "i")(n2w x) ->x+d<=size ->w2n dst+size<=dimword 64 ->w2n dst+size<=w2n addr ->YNk addr p s.
Proof.
induction 1;intros s dst x size addr D X Bound Fit Beyond.
- apply Y2F;[exact Logic.I|intros q t Step;inversion Step].
- pose proof(YaXN s dst x k D X)as A.
assert(Inside:w2n dst<=w2n(dst+n2w(x+k))%w<w2n dst+size)by(rewrite Yo by lia;lia).
apply Y8X.
+apply Y2F;[|destruct byte;intros q t Step;inversion Step].
destruct byte;cbn[copy_store Ybek].
*intros v V;rewrite A in V;injection V as<-;intro Eq;apply(f_equal w2n)in Eq;unfold byte_align in Eq;rewrite w2n_align in Eq;change(w2n addr=w2n(dst+n2w(x+k))%w/8*8)in Eq;lia.
*intros v val V Read;rewrite A in V;injection V as<-.
cbn[eval]in Read;destruct(eval s src)as[[[from]|fs|ty fs]|];try discriminate Read.
unfold mem_load in Read;cbn[mem_load_f]in Read;destruct(classical_dec _)in Read;try discriminate Read.
destruct(is_wf_shape(structs s)One)in Read;try discriminate Read;injection Read as<-.
split;[intro Eq;apply(f_equal w2n)in Eq;lia|exact Logic.I].
+intros u Put;assert(L:locals u=locals s).
{ destruct byte;[exact(proj1(YF5 _ _ _ _ _ _ _ A Inside Put))|exact(proj1(Ybm _ _ _ _ Put))]. }
apply(IHcopy_block u dst x size addr);try assumption;unfold Ya;rewrite L;assumption.
Qed.
End QaCm.
Module QyT.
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
Import QT QU QN Qbb Qt7.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import alignment.
Import Qcs Qrl QJ Qbp QaCm.
Definition Ybeo {F} dst size addr p:= @copy_prefix F dst size p/\ forall s:state 64 F,Y7z s dst size ->YNk addr p s.
Lemma Ybep {F} dst size addr full d p:copy_block d p ->store_body p=true ->counter_effect(strlit "i")p=Some d ->counter_effect(strlit "dst")p=Some 0 ->counter_effect(strlit "n")p=Some 0 ->0<d ->(full=false ->d=1) ->size+d<dimword 64 ->w2n dst+size<=dimword 64 ->w2n dst+size<=w2n addr -> @Ybeo F dst size addr(While(chunk_guard(strlit "i")(strlit "n")d full)p).
Proof.
intros Shape Ordinary Step Out Len Pos Unit Fits Room Beyond;split.
{ split;[apply YaXS,Ordinary|exact(YaXQ dst size full d p Shape Ordinary Step Out Len Pos Unit Fits Room)]. }
intros s(x&Bound&Cur&D);remember(size-x)as rem;revert x Heqrem s Bound Cur D.
induction rem as[rem IH]using(well_founded_induction N.lt_wf_0);intros x ->s Bound Cur D q t At.
destruct(Ya5 _ _ _ _ At)as[(<- & <-)|(a&u&Edge&More)];[exact Logic.I|].
pose proof(Y1d s _ _ d full x size Cur Bound Fits Unit)as Guard.
assert(Go:forall w,eval s(chunk_guard(strlit "i")(strlit "n")d full)=Some(ValWord w) ->w<>n2w 0 ->x+d<=size).
{ intros w E NZ;rewrite Guard in E;destruct(N.leb_spec(x+d)size);[assumption|injection E as<-;contradiction]. }
inversion Edge;subst.
- eapply(Yben d _ Shape(dec_clock s)dst x size addr D(proj1 Cur));try eassumption;eapply Go;eassumption.
- match goal with B:evaluate(p,dec_clock s)=(?r,?mid),A:?r=None \/ ?r=Some Continue|- _=>assert(Done:evaluate(p,dec_clock s)=(None,mid))by(destruct A as[->| ->];[exact B|pose proof(Ya3c p(dec_clock s)Ordinary)as Bad;rewrite B in Bad;contradiction])end.
assert(Next:x+d<=size)by(eapply Go;eassumption).
destruct Cur as(I&Narg).
pose proof(Yp1 _ _ _ Step(dec_clock s)_ I)as NI;rewrite Done in NI;cbn[Yvy]in NI;rewrite word_add_n2w in NI.
pose proof(Yp1 _ _ _ Out(dec_clock s)_ D)as ND;rewrite Done in ND;cbn[Yvy]in ND;rewrite(proj1 WORD_ADD_0)in ND.
pose proof(Yp1 _ _ _ Len(dec_clock s)_ Narg)as NN;rewrite Done in NN;cbn[Yvy]in NN;rewrite(proj1 WORD_ADD_0)in NN.
exact(IH(size-(x+d))ltac:(lia) (x+d)eq_refl u Next(conj NI NN)ND _ _ More).
Qed.
Lemma Ybeq {F} dst size addr p q:@Ybeo F dst size addr p -> @Ybeo F dst size addr q -> @Ybeo F dst size addr(Seq p q).
Proof.
intros(P&L)(Q&R);split;[exact(YaXT _ _ _ _ P Q)|].
intros s Cur;apply Y8X;[exact(L s Cur)|intros u E;exact(R u(proj1(proj2 P s u Cur E)))].
Qed.
Lemma Yber {F} dst size addr g p:@Ybeo F dst size addr p -> @Ybeo F dst size addr(If g p Skip).
Proof.
intros(P&S);split;[exact(YaXU _ _ _ _ P)|].
intros s Cur;apply Ybem;[exact(S s Cur)|apply Y2F;[exact Logic.I|intros q t E;inversion E]].
Qed.
Lemma Ybes {F} dst size addr p q:@Ybeo F dst size addr p -> (forall s:state 64 F,Y7z s dst size ->YNk addr q s) ->forall s:state 64 F,Y7z s dst size ->YNk addr(Seq p q)s.
Proof. intros(P&L)R s Cur;apply Y8X;[exact(L s Cur)|intros u E;exact(R u(proj1(proj2 P s u Cur E)))]. Qed.
Theorem Ybet {F}(s:state 64 F)dst size addr:Ya s(strlit "dst")dst ->Ya s(strlit "n")(n2w size) ->size+32<dimword 64 ->w2n dst+size<=w2n addr ->Yft(Yh guestFn_memcpy)s addr.
Proof.
intros D Nw Fits Beyond;assert(Room:w2n dst+size<=dimword 64)by(pose proof(w2n_lt addr);lia).
apply Ybel;intros q t At;destruct(Ya5 _ _ _ _ At)as[(<- & <-)|(p&u&Edge&More)];[exact Logic.I|].
lazymatch type of Edge with child_run ?body _ _ _=>change body with(Y6I(strlit "i")(strlit "n")YCA)in Edge end.
unfold Y6I in Edge;inversion Edge;subst.
match goal with H:eval s(Const _)=Some _|- _=>injection H as<- end.
set(en:=set_var(strlit "i")(ValWord(n2w 0))s)in*.
assert(C:Y7z en dst size)by(exists 0;split;[lia|];unfold cursor,en,Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;auto).
lazymatch type of More with reached ?cmd en _ _=>enough(Safe:forall st:state 64 F,Y7z st dst size ->YNk addr cmd st)by exact(Safe en C q t More)end.
apply(Ybes dst size addr).
2:{ apply Ybes;[|apply Ybes;[|intros st _;apply Y2F;[exact Logic.I|intros q0 t0 E;inversion E]]].
all:first[apply(Ybep dst size addr true 8)|apply(Ybep dst size addr false 1)]; [cbv beta iota zeta delta[byte_block word_block wide_block last_byte YCA Y6x guestFn_memcpy body];check_copy_block|reflexivity|reflexivity|reflexivity|reflexivity|lia|discriminate||reflexivity|lia|exact Room|exact Beyond]. }
apply Yber,Ybeq.
all:first[apply(Ybep dst size addr true 32)|apply(Ybep dst size addr true 8)]; [cbv beta iota zeta delta[byte_block word_block wide_block last_byte YCA Y6x guestFn_memcpy body];check_copy_block|reflexivity|reflexivity|reflexivity|reflexivity|lia|discriminate|lia|exact Room|exact Beyond].
Qed.
End QyT.
Module QxD.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem.
Import Qad Qax QN QU.
Open Scope N_scope.
Import panLang.
Import QQ QT QJ.
Local Opaque evaluate.
Import Ast.
Import lemmas.
Import alist.
Import panProps.
Import asm.
Import Qao Qbb Qa6 Qgb.
Import Parameters.
Local Opaque Yi.
Local Opaque Yi.
Import QaM QvB Qav QG QkC QfT.
Import QN QJ Qcs Qaf ProtectedGlobal.
Import string.
Open Scope N_scope.
Import Parameters.
Import Qav Qad.
Import alignment.
Import Qw4 QhA QyT QbP QaW Qax.
Import panLang.
Definition YW0(p:prog 64):=match p with DecCall k One f[Const n]_=>bool_decide(k=strlit "daddr")&&bool_decide(f=strlit "alloc")&&bool_decide(n=n2w 24)|_=>false end.
Definition Ybeu:list(exp 64):=[Var Local(strlit "daddr");Var Local(strlit "da");Const(n2w 20)].
Definition Ybev:=Call(Some(None,None))(strlit "memcpy")Ybeu.
Definition Ybew(p:prog 64):=match p with Call(Some(None,None))f[Var Local k;Var Local src;Const n]=>bool_decide(f=strlit "memcpy")&&bool_decide(k=strlit "daddr")&&bool_decide(src=strlit "da")&&bool_decide(n=n2w 20)|_=>false end.
Definition Yld:=match List.hd Skip(collect_sites YW0 YaM)with DecCall _ _ _ _(Seq _ tail)=>tail|_=>Skip end.
Definition Ybex:=Seq Ybev Yld.
Definition YAg:=DecCall(strlit "daddr")One(strlit "alloc")[Const(n2w 24)]Ybex.
Definition Ybey(p:prog 64):=match p with Seq c _=>Ybew c|_=>false end.
Example dispatch_copy_parents:YqC Ybew Ybex/\YqC Ybey YAg.
Proof. vm_compute;repeat split;reflexivity. Qed.
Example dispatch_alloc_writer_excludes:forallb(YaF YW0 writer_family)(functions guestAst)=true.
Proof. vm_compute;reflexivity. Qed.
Example dispatch_alloc_init_excludes:forallb(YaF YW0 YjX)(functions guestAst)=true.
Proof. vm_compute;reflexivity. Qed.
Local Opaque Yld.
Lemma Ybez {F}(start s:state 64 F):mapped start ->base_addr start=n2w sourceBase ->reached QG.entry_call start Ybev s ->exists dst,Ya s(strlit "daddr")dst/\w2n dst+24<=scratchStart.
Proof.
intros M Base At;pose proof(proj1 M)as C.
destruct(YkT _ _ _ _ _(proj1 dispatch_copy_parents)C At eq_refl)as(mid&Visit&Edge).
change(child_run(Seq Ybev Yld)mid Ybev s)in Edge;inversion Edge;subst.
destruct(YkT _ _ _ _ _(proj2 dispatch_copy_parents)C Visit eq_refl)as(en&Alloc&Step).
pose proof(YCI YW0 dispatch_alloc_writer_excludes dispatch_alloc_init_excludes eq_refl eq_refl eq_refl start en YAg M Base eq_refl Alloc)as(hp&Pointer&Lo&Hi&Align).
unfold YAg in Step;inversion Step;subst;match goal with E:QJ.entry_call _ _ _ _ _ _|- _=>destruct E as(vs&A&L&_);injection A as<- end.
all:unfold lookup_code in L;rewrite(YJ _ _ C _ _ Alloc),YeA in L;destruct(_&&_)%bool in L;try discriminate L.
injection L as BodyEq LocEq ShEq;subst.
match goal with H:evaluate(_,?st)=(Some(panSem.Return ?v),?z) |- _=>destruct(YdX st z(n2w 24)v(YJ _ _ C _ _ Alloc)eq_refl H)as(dst&Old&Space&End& -> &_)end.
change(FLOOKUP(globals en)(strlit "heap_ptr")=Some(ValWord dst))in Old;rewrite Pointer in Old;injection Old as<-.
exists hp;split;[unfold Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity|].
specialize(Space Hi);change(w2n(n2w 24:word 64))with 24 in Space;change(w2n Yy)with scratchStart in End;lia.
Qed.
Theorem Ybf0 {F}(start s:state 64 F)b ls rt addr:mapped start ->base_addr start=n2w sourceBase ->reached QG.entry_call start Ybev s ->QJ.entry_call s(strlit "memcpy")Ybeu b ls rt ->scratchStart<=w2n addr ->Yft b(set_locals ls(dec_clock s))addr.
Proof.
intros M Base At(vs&A&L&Tick)Floor;destruct(Ybez start s M Base At)as(dst&D&Bound).
cbn[Ybeu extra.OPT_MMAP eval]in A;rewrite D in A;destruct(FLOOKUP(locals s)(strlit "da"))as[v|]in A;[injection A as<-|discriminate A].
assert(Fn:FLOOKUP Yi(strlit "memcpy")=Some([(strlit "dst",One);(strlit "src",One);(strlit "n",One)],(Yh guestFn_memcpy,One)))by(vm_compute;reflexivity).
unfold lookup_code in L;rewrite(YJ _ _(proj1 M)_ _ At),Fn in L;destruct(_&&_)%bool in L;[injection L as<- <- <-|discriminate L].
apply(Ybet _ dst 20 addr);try reflexivity;lia.
Qed.
End QxD.
Module QNJ.
Import Base Classical.
Import words.
Import string.
Import finite_map.
Import mlstring.
Import panLang.
Import panSem.
Import Ast.
Import QN QJ Qaf Qaq Qcs QT.
Import alignment.
Import Q7o QY Qak.
Import finite_map.
Section CallTree.
Variable boundary:funname->bool.
Fixpoint bounded_writers(n:nat)(f:funname):bool:=if boundary f then true else match n with|O=>false|S k=>match FLOOKUP Yi f with|Some(_,(body,_))=>YbRk(fun _ _=>false)(fun _ _=>false)(bounded_writers k)body|None=>false end end.
Context {F:Type}(root:prog 64)(start:state 64 F)(addr:word 64).
Hypothesis Code:code start=Yi.
Hypothesis Store:forall site s f args b ls rt,reached root start site s ->YN site f args ->boundary f=true ->QJ.entry_call s f args b ls rt ->Yft b(set_locals ls(dec_clock s))addr.
Local Opaque Yi guestAst.
Theorem Ybf1 n:forall site s f args b ls rt,reached root start site s ->YN site f args ->bounded_writers n f=true ->QJ.entry_call s f args b ls rt ->Yft b(set_locals ls(dec_clock s))addr.
Proof.
induction n as[|n IH];intros site s f args b ls rt At Here Check Enter;cbn[bounded_writers]in Check;destruct(boundary f)eqn:Bound.
- exact(Store _ _ _ _ _ _ _ At Here Bound Enter).
- discriminate Check.
- exact(Store _ _ _ _ _ _ _ At Here Bound Enter).
- destruct(FLOOKUP Yi f)as[[ps[body sh]]|]eqn:D in Check;[|discriminate].
pose proof(YJ _ _ Code _ _ At)as Cs.
pose proof Enter as(vs&A&Lookup&Tick).
pose proof(Yak _ _ _ _ _ _ _ _ _ Cs D Lookup)as ->.
assert(Inside:reached root start body(set_locals ls(dec_clock s))).
{ eapply reached_child;[exact At|];destruct site;cbn[YN]in Here;try contradiction;destruct Here as[-> ->];first[eapply(called_run _ _ _ _ _ ls rt)|eapply(bound_run _ _ _ _ _ _ _ ls rt)];exact Enter. }
apply(YbRl(fun _ _=>false)(fun _ _=>false)(bounded_writers n)body _ addr Check).
+intros p u g xs q loc shape Visit Call Good Entry;exact(IH p u g xs q loc shape(reached_trans _ _ _ _ _ _ Inside Visit)Call Good Entry).
+intros a e st dst v Visit Bad;discriminate Bad.
+intros a e st dst Visit Bad;discriminate Bad.
Qed.
End CallTree.
End QNJ.
Module QNQ.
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
Import Qzk.
Open Scope N_scope.
Import QT.
Import FrameIterationWork Qex.
Import QvO Qa6 Qa3 Qa4 QJ.
Import ProtectedGlobal.
Import Qab.
Local Opaque evaluate.
Import QaH.
Import SourceSemantics.
Import QhS Qdu Qao.
Import asm.
Import panLang.
Import Parameters.
Import Qv5 QxD.
Definition Ybf2 site f:=if decide(f=strlit "memcpy")then Ybew site else true.
Lemma Ybf3 site:Ybew site=true ->site=Ybev.
Proof.
intros Q;unfold Ybew in Q;solve_mark_match Q;repeat rewrite Bool.andb_true_iff in Q.
destruct Q as(((Fn&K) &S) &N);apply bool_decide_spec in Fn,K,S,N;subst;reflexivity.
Qed.
Definition Ybf4 f:=existsb(fun g=>bool_decide(f=g))(List.map strlit["compute_jumpdests";"ext_code_of";"get_pre_state_account";"is_account_alive";"warm_address"]).
Lemma Ybf5 f:YyJ f=true ->f<>strlit "memcpy" ->Ybf4 f=true.
Proof.
unfold YyJ,Ybf4;cbn[List.map existsb];repeat rewrite Bool.orb_true_iff.
intros H Diff;assert(bool_decide(f=strlit "memcpy")<>true)by(intro V;apply bool_decide_spec in V;exact(Diff V));tauto.
Qed.
End QNQ.
Module QTE.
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
Import Qzk.
Open Scope N_scope.
Import QT.
Import FrameIterationWork Qex.
Import QvO Qa6 Qa3 Qa4 QJ.
Import ProtectedGlobal.
Import Qab.
Local Opaque evaluate.
Import QaH.
Import SourceSemantics.
Import QhS Qdu Qao.
Import asm.
Import panLang.
Import Parameters.
Definition account_writer f:=existsb(fun g=>bool_decide(f=g))(List.map strlit["htab_set";"acct_new";"decode_account_from_leaf";"keccak256";"key_to_nibbles";"sk_make"]).
Definition Ybf6:=List.map strlit["ext_code_of";"get_pre_state_account";"is_account_alive";"warm_address"].
End QTE.
Module Qeq.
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
Import Qag Qcr Qad QT QaM QaD Qak QaY QaA QlY QfL QaP Qbb.
Local Opaque evaluate Yi.
Import QfL.
Definition Yib:=strlit "u256_ws".
Definition Ybf7:=discard "u256_ws_init" [].
Definition after_workspace:=match YFj with Seq _(Seq _(Seq _ q))=>q|_=>Skip end.
Example workspace_path:YFj=Seq(discard "ssz_init" [])(Seq(discard "mpt_init" [])(Seq Ybf7 after_workspace)).
Proof. reflexivity. Qed.
Definition YL0 f:=negb(bool_decide(f=strlit "main") ||bool_decide(f=strlit "u256_ws_init")).
Example workspace_table_checked:List.forallb(entry_ok Yib YL0)(functions guestAst)=true.
Proof. vm_compute;reflexivity. Qed.
Example workspace_suffix_checked:keeps_key Yib YL0 after_workspace=true.
Proof. vm_compute;reflexivity. Qed.
Lemma Ybf8 {F} (s u:state 64 F)p:code s=Yi ->reached after_workspace s p u ->FLOOKUP(globals u)Yib=FLOOKUP(globals s)Yib.
Proof. intros C R;apply(proj2(Yai _ _ workspace_table_checked _ _ _ _ C workspace_suffix_checked R)). Qed.
Theorem Ybf9 {F} (s t:state 64 F)hp:code s=Yi ->FLOOKUP(globals s)(strlit "heap_ptr")=Some(ValWord hp) ->w2n hp<=w2n Yy ->FLOOKUP(globals s)Yib=Some(ValWord(n2w 0)) ->evaluate(Ybf7,s)=(None,t) ->let frontier:=Yab hp(n2w 640)in w2n hp+640<=w2n frontier/\w2n frontier<=w2n Yy/\ FLOOKUP(globals t)(strlit "heap_ptr")=Some(ValWord frontier) /\ forall p u,reached after_workspace t p u ->FLOOKUP(globals u)Yib=Some(ValWord hp).
Proof.
intros C Hp Hi Zero E frontier;pose proof(evaluate_code_invariant _ _ _ _ E)as Ct.
destruct(YbM _ _ _ _ _ E Logic.I)as(vs&pc&ls&sh&rv&last&_&L&Run&_& ->).
assert(D:FLOOKUP Yi(strlit "u256_ws_init")=Some([],(Yh guestFn_u256_ws_init,One)))by(vm_compute;reflexivity).
pose proof(Yak _ _ _ _ _ _ _ _ _ C D L)as ->.
lazymatch type of Run with evaluate(_,?st)=_=>set(child:=st)in*end.
change(evaluate(Seq(If(Cmp asm.Equal(Var Global Yib)(Const(n2w 0))) (Ymg Yib 640)Skip)(panLang.Return(Const(n2w 0))),child)=(Some(panSem.Return rv),last))in Run.
destruct(YaE(If(Cmp asm.Equal(Var Global Yib)(Const(n2w 0))) (Ymg Yib 640)Skip)_ child last rv eq_refl Run)as(mid&Guard&Ret).
rewrite evaluate_eqn in Guard;cbn[evaluate_body eval extra.OPT_MMAP]in Guard.
change(FLOOKUP(globals child)Yib=Some(ValWord(n2w 0)))in Zero.
rewrite Zero in Guard.
change(evaluate(Ymg Yib 640,child)=(None,mid))in Guard.
destruct(Ytr child mid _ 640 hp C Hp Hi eq_refl Guard)as(Room&Limit&_&G).
destruct(Yml mid last(Const(n2w 0))(n2w 0)rv eq_refl Ret)as(-> & ->).
split;[exact Room|split;[exact Limit|split]].
- change(FLOOKUP(globals mid)(strlit "heap_ptr")=Some(ValWord frontier));rewrite G,!FLOOKUP_UPDATE;reflexivity.
- intros p u R;rewrite(Ybf8 _ _ _(eq_trans Ct C)R).
change(FLOOKUP(globals mid)Yib=Some(ValWord hp));rewrite G,FLOOKUP_UPDATE;reflexivity.
Qed.
End Qeq.
Module QlG.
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
Import Qag Qps Qbr QT QaM QaY QlY QaP Qbb.
Local Opaque evaluate Yi.
Import SourceSemantics.
Import Qeq.
Fixpoint declared_literal key(expected:word 64) (prior:bool) (ds:list(decl 64)):=match ds with|[]=>prior|panLang.Decl _ name expr::tail=>declared_literal key expected(if decide(key=name)then match expr with Const w=>bool_decide(w=expected)|_=>false end else prior)tail|_::tail=>declared_literal key expected prior tail end.
Lemma YbfA {F} key expected ds(s t:state 64 F)prior: (prior=true ->FLOOKUP(globals s)key=Some(ValWord expected)) ->evaluate_decls s ds=Some t ->declared_literal key expected prior ds=true ->FLOOKUP(globals t)key=Some(ValWord expected).
Proof.
revert s prior;induction ds as[|d ds IH];intros s prior Before E Quote.
- injection E as<-;exact(Before Quote).
- rewrite evaluate_decls_cons_cases in E;destruct d;cbn[declared_literal]in Quote;try solve[destruct(andb _ _)in E;[refine(IH _ _ _ E Quote);exact Before|discriminate E]|exact(IH s prior Before E Quote)].
destruct(eval _ _)as[v|]eqn:V in E;[|discriminate E].
destruct(bool_decide _)in E;[|discriminate E];refine(IH _ _ _ E Quote).
cbn[set_globals globals];rewrite FLOOKUP_UPDATE;destruct(decide _)as[Eq|Ne].
+subst;destruct e;try discriminate;intro Same;apply bool_decide_spec in Same;subst;injection V as<-;destruct(decide _);congruence.
+intro P;destruct(decide _);[congruence|apply Before,P].
Qed.
Lemma YHh {F} (s t:state 64 F):evaluate_decls s guestAst=Some t ->FLOOKUP(globals t)Yib=Some(ValWord(n2w 0)).
Proof. intro E;apply(YbfA Yib(n2w 0)guestAst s t false);[discriminate|exact E|vm_compute;reflexivity]. Qed.
Definition Y07:=Seq Ynl(Seq YnR(Seq(discard "ssz_init" [])(discard "mpt_init" []))).
Lemma YbfB {F}:@YaD2 F Y07.
Proof. apply(Yv0 YbLA YbLB);vm_compute;reflexivity. Qed.
Lemma YbfC {F} p(s t:state 64 F):code s=Yi ->keeps_key Yib YL0 p=true ->evaluate(p,s)=(None,t) ->FLOOKUP(globals t)Yib=FLOOKUP(globals s)Yib.
Proof. intros C Q E;exact(Yap _ _ workspace_table_checked(p,s)C Q _ _ E). Qed.
Lemma normal_sequence {F} a b(s u t:state 64 F):evaluate(a,s)=(None,u) ->evaluate(b,u)=(None,t) ->evaluate(Seq a b,s)=(None,t).
Proof. intros H B;rewrite evaluate_eqn;cbn[evaluate_body];rewrite fix_clock_evaluate,H;exact B. Qed.
End QlG.
Module QaCn.
Import Base Classical.
Import words.
Import list.
Import extra.
Import finite_map alist.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QJ Qaf QbA ProtectedGlobal.
Import string.
Open Scope N_scope.
Import Qvw.
Definition YbfD(p:prog 64):bool:=match p with|Dec _ _ _ _|Seq _ _|If _ _ _|While _ _|DecCall _ _ _ _ _=>true|_=>false end.
Section GlobalChecks.
Context {F:Type} (keys:list mlstring)(valid:fmap mlstring(panSem.v 64)->Prop).
Hypothesis agrees:forall g h,(forall k,List.In k keys ->FLOOKUP h k=FLOOKUP g k) ->valid g ->valid h.
Context(root:prog 64)(start:state 64 F).
Hypothesis Code:code start=Yi.
Hypothesis sites:forall p s,reached root start p s ->YbfD p=false ->YbLb keys p \/YZP valid 0 p s.
Local Opaque evaluate Yi.
Lemma YbfE(x:prog 64*state 64 F):reached root start(fst x)(snd x) ->YZP valid 0(fst x)(snd x).
Proof.
induction x as[[p s]IH]using(well_founded_induction eval_lt_wf);cbn[fst snd];intro At.
pose proof(YJ _ _ Code _ _ At)as C.
assert(Children:YbLa valid 0 p s).
{ intros q u Edge;exact(IH(q,u)(YOh _ _ _ _ Edge)(reached_child _ _ _ _ _ _ At Edge)). }
destruct(YbfD p)eqn:Compound.
2:{ destruct(sites p s At Compound)as[Safe|Done];[exact(YbLg keys valid agrees 0 p s C Safe Children)|exact Done]. }
destruct p;try discriminate Compound;try solve[apply YbLe;exact Children].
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
Theorem YbfF:valid(globals start) ->forall p s,reached root start p s ->valid(globals s).
Proof.
intros Initial p s R;induction R;[exact Initial|].
assert(Post:forall q u,child_run p s q u ->YZP valid 0 q u).
{ intros a st Edge;exact(YbfE(a,st)(reached_child _ _ _ _ _ _ R Edge)). }
destruct H;try exact IHR.
- exact(Post _ _(seq_left_run _ _ _)_ _ H Logic.I(N.le_0_l _)IHR).
- exact(Post _ _(while_body_run _ _ _ _ H H0 H1)_ _ H2 ltac:(destruct H3 as[->| ->];exact Logic.I) (N.le_0_l _)IHR).
- exact(Post _ _(called_run _ _ _ _ _ _ _ H)_ _ H0 Logic.I(N.le_0_l _)IHR).
- exact(Post _ _(bound_run _ _ _ _ _ _ _ _ _ H)_ _ H0 Logic.I(N.le_0_l _)IHR).
Qed.
End GlobalChecks.
End QaCn.
Module Qur.
Import Base Classical.
Import string.
Import mlstring.
Import panLang.
Import Ast.
Import QT Qlo.
Definition YbfG:=Eval vm_compute in grow_preparation 25[strlit "merge_tx_into_block"].
Definition merge_name f:=existsb(fun member=>bool_decide(f=member))YbfG.
Import finite_map alist.
Import panSem.
Import QN QJ QaW.
Definition YbfH(p:prog 64):bool:=match p with Store _ _|StoreByte _ _=>true|_=>false end.
Definition YbfI:=map strlit["memcpy";"htab_new";"htab_new_node";"htab_new_leaf";"htab_new_internal";"htab_grow";"htab_set"].
Definition YbfJ f:=existsb(fun name=>bool_decide(f=name))YbfI.
Definition YbfK(d:funname*(list(varname*shape)*(prog 64*shape))):bool:=negb(merge_name(fst d)) ||YbfJ(fst d) ||match YbNX YbfH d with[]=>true|_=>false end.
Local Opaque Yi evaluate.
Example merge_root_decl:FLOOKUP Yi(strlit "merge_tx_into_block")=Some([],(Yh guestFn_merge_tx_into_block,One)).
Proof. vm_compute;reflexivity. Qed.
Local Abbreviation Yin:= (Yh guestFn_merge_tx_into_block).
Local Opaque merge_name YbfJ YbfK FLOOKUP FUPDATE_LIST.
Local Transparent Yi.
End Qur.
Module QaCo.
Import Base Classical.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Parameters.
Import QN Qar QAr Qoz QlA QkU.
Open Scope N_scope.
Local Opaque evaluate.
Definition YbfL tag:=Seq(Y4E(strlit "scratch_release") (Yb5t tag)) (Y4E(strlit "frame_mem_release") (Yb5u tag)).
Theorem YbfM {F} tag(s t:state 64 F) :code s=Yi ->YZ s -> (forall scratch frame,eval s(Yb5t tag)=Some(ValWord scratch) ->eval s(Yb5u tag)=Some(ValWord frame) ->w2n scratch<=scratchEnd/\ aligned 3 scratch/\ YY0 scratch frame) ->evaluate(YbfL tag,s)=(None,t) ->YZ t.
Proof.
intros Code(hp&fp&sp& (Heap&Fp&Sp) &Order)Marks Run.
unfold YbfL in Run.
rewrite evaluate_eqn in Run;cbn[evaluate_body]in Run;rewrite fix_clock_evaluate in Run.
destruct(evaluate(Y4E(strlit "scratch_release") (Yb5t tag),s))as[[r|]u]eqn:First;[discriminate|].
destruct(Yb5p _ _ _ _ _ scratch_release_decl Code First)as(scratch&ReadS&Scratch&Memory&Locals).
destruct(Yb5p _ _ _ _ _ frame_release_decl(eq_trans(evaluate_code_invariant _ _ _ _ First)Code)Run)as(frame&ReadF&Frame&_&_).
destruct(evaluate_invariants _ _ _ _ First)as(Domain&_&_&_&_&Structs&_).
rewrite(Yb61 tag s u Locals Memory Domain Structs)in ReadF.
destruct(Marks _ _ ReadS ReadF)as(End&Align&Safe).
exists hp,frame,scratch;split.
- unfold YaI;rewrite Frame,Scratch,!FLOOKUP_UPDATE;auto.
- unfold YbA,YY0 in*;tauto.
Qed.
End QaCo.
Module QAE.
Import Base Classical.
Import string.
Import extra.
Import mlstring.
Import panLang.
Import Ast.
Import Qoz QAr QaCo.
Definition YbfN tag(p:prog 64):bool:=match p with|Call(Some(None,None))f[x] =>bool_decide(f=strlit "frame_mem_release") &&Yb5v x(Yb5u tag) |_=>false end.
Lemma YbfO tag p:YbfN tag p=true ->p=Y4E(strlit "frame_mem_release") (Yb5u tag).
Proof.
destruct p;cbn[YbfN];try discriminate.
destruct o as[[dest handler]|];try discriminate;destruct dest,handler;try discriminate.
destruct l as[|x[|y xs]];try discriminate.
intros H;apply Bool.andb_true_iff in H as[Name Operand].
apply bool_decide_spec in Name;apply Yb5w in Operand;subst;reflexivity.
Qed.
Definition YbfP a b:=match Yb5y a with|Some tag=>if YbfN tag b then Some tag else None|None=>None end.
Lemma YbfQ a b tag:YbfP a b=Some tag ->Seq a b=YbfL tag.
Proof.
unfold YbfP;destruct(Yb5y a)as[kind|]eqn:First;[|discriminate].
destruct(YbfN kind b)eqn:Second;[|discriminate].
intro E;injection E as<-;rewrite(Yb5z _ _ First), (YbfO _ _ Second);reflexivity.
Qed.
Definition YbfR f(args:list(exp 64)) :=if bool_decide(f=strlit "frame_mem_release")then false else if bool_decide(f=strlit "scratch_release")then match args with[Var Local key]=>bool_decide(key=strlit "mark")|_=>false end else true.
Fixpoint complete_pairs(p:prog 64):bool:=match p with|Seq a(Seq b tail as rest)=>match YbfP a b with Some _=>complete_pairs tail|None=>complete_pairs a&&complete_pairs rest end|Seq a b=>match YbfP a b with Some _=>true|None=>complete_pairs a&&complete_pairs b end|While _ b|Dec _ _ _ b=>complete_pairs b|If _ a b=>complete_pairs a&&complete_pairs b|DecCall _ _ f args b=>YbfR f args&&complete_pairs b|Call(Some(_,Some(_,(_,h))))f args=>YbfR f args&&complete_pairs h|Call _ f args=>YbfR f args|_=>true end.
Example guest_release_pairs_complete:forallb(fun d=>complete_pairs(fst(snd(snd d)))) (functions guestAst)=true.
Proof. vm_compute;reflexivity. Qed.
End QAE.
Module QaCp.
Import Base.
Import finite_map alist.
Import panLang.
Import panSem.
Import Ast.
Import QN QJ QAE.
Local Opaque guestAst.
Lemma YbfS {F} (s:state 64 F)f args body ls sh:code s=Yi ->QJ.entry_call s f args body ls sh ->complete_pairs body=true.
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
End QaCp.
Module QaCq.
Import Base.
Import panLang.
Import panSem.
Import QN QJ QAE QaCp.
Inductive pair_prefix:prog 64 ->Prop:= |pair_at_end a b tag:YbfP a b=Some tag ->pair_prefix(Seq a b) |pair_before_tail a b tail tag:YbfP a b=Some tag ->pair_prefix(Seq a(Seq b tail)).
Lemma YbfT {F} p(s:state 64 F)q u:code s=Yi ->complete_pairs p=true ->~pair_prefix p ->child_run p s q u ->complete_pairs q=true.
Proof.
intros C P Prefix Child;destruct Child;try solve[eapply YbfS;eassumption].
all:cbn[complete_pairs]in P;try exact P.
all:try solve[apply Bool.andb_true_iff in P;tauto].
all:try match goal with|- complete_pairs ?q=true=>lazymatch type of P with context[match ?b with Seq _ _=>_|_=>_ end] =>destruct b end;cbn[complete_pairs]in P;repeat match type of P with context[match YbfP ?a ?b with _=>_ end] =>destruct(YbfP a b)eqn:Tag;[exfalso;apply Prefix;first[eapply pair_at_end;exact Tag|eapply pair_before_tail;exact Tag]|]end;apply Bool.andb_true_iff in P;tauto end.
all:try solve[destruct(negb _);apply Bool.andb_true_iff in P;tauto].
Qed.
End QaCq.
Module QbF.
Import Base Classical.
Import words.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QJ QAE QaCq QaCo Qoz QAr.
Local Opaque evaluate.
Definition YbfU tag:=Y4E(strlit "scratch_release") (Yb5t tag).
Definition YbfV tag:=Y4E(strlit "frame_mem_release") (Yb5u tag).
Lemma YbfW p:pair_prefix p ->exists tag,p=Seq(YbfU tag) (YbfV tag) \/exists tail,p=Seq(YbfU tag) (Seq(YbfV tag)tail).
Proof.
intros[a b tag Match|a b tail tag Match];exists tag;pose proof(YbfQ _ _ _ Match)as E.
- left;exact E.
- right;exists tail;unfold YbfL in E;injection E as -> ->;reflexivity.
Qed.
Lemma YbfX {F} f arg(s u:state 64 F)q:child_run(Y4E f arg)s q u ->exists ls sh,QJ.entry_call s f[arg]q ls sh.
Proof. intro Edge;inversion Edge;subst;eexists;eexists;eassumption. Qed.
Lemma seq_child_cases {F} a b(s u:state 64 F)q:child_run(Seq a b)s q u -> (q=a/\ u=s) \/ (q=b/\ evaluate(a,s)=(None,u)).
Proof. intro Edge;inversion Edge;subst;auto. Qed.
Lemma YbfY tag:YbfP(YbfU tag) (YbfV tag)=Some tag.
Proof. destruct tag;reflexivity. Qed.
End QbF.
Module QGw.
Import Base Classical.
Import words.
Import string.
Import mlstring.
Import panLang.
Import QbP QcC QaW QG Qoz.
Definition YbfZ p:=match Yb5y p with Some system_pair=>true|_=>false end.
Definition Ybfa:=Yjw YbfZ.
Definition Ybfb:=Yjw Ybfa.
Definition Ybfc:=List.hd panLang.Skip(YeM Ybfa QG.entry_call).
Definition Ybfd:=List.hd panLang.Skip(YeM Ybfb QG.entry_call).
Definition Ybfe:=match Ybfd with Seq p _=>p|_=>panLang.Skip end.
Example system_pair_ancestry:YqC YbfZ Ybfc/\ YqC Ybfa Ybfd.
Proof. vm_compute;repeat split;reflexivity. Qed.
Example system_copy_pair_shape:Ybfd=Seq Ybfe Ybfc.
Proof. reflexivity. Qed.
End QGw.
Module QaCr.
Import Base Classical.
Import words.
Import string.
Import mlstring.
Import panLang.
Import QbP QcC QaW QG Qoz.
Import QGw.
Definition Ybff:=Yjw Ybfb.
Definition Ybfg:=Yjw Ybff.
Definition Ybfh:=Yjw Ybfg.
Definition Ybfi:=Yjw Ybfh.
Definition Ybfj:=List.hd panLang.Skip(YeM Ybff QG.entry_call).
Definition Ybfk:=List.hd panLang.Skip(YeM Ybfg QG.entry_call).
Definition Ybfl:=List.hd panLang.Skip(YeM Ybfh QG.entry_call).
Definition YoK:=List.hd panLang.Skip(YeM Ybfi QG.entry_call).
Example system_mark_ancestry:YqC Ybfb Ybfj/\ YqC Ybff Ybfk/\ YqC Ybfg Ybfl/\ YqC Ybfh YoK.
Proof. vm_compute;repeat split;reflexivity. Qed.
End QaCr.
Module QbV.
Import Base Classical.
Import words.
Import string.
Import mlstring.
Import panLang.
Import QbP QcC QaW QG Qoz.
Import QaCr.
Definition YKu:=Yjw Ybfi.
Definition Ybfm:=Yjw YKu.
Definition Ybfn:=Yjw Ybfm.
Definition YeJ:=List.hd panLang.Skip(YeM YKu QG.entry_call).
Definition Ybfo:=List.hd panLang.Skip(YeM Ybfm QG.entry_call).
Definition Ybfp:=List.hd panLang.Skip(YeM Ybfn QG.entry_call).
Example system_output_ancestry:YqC Ybfi YeJ/\ YqC YKu Ybfo/\ YqC Ybfm Ybfp.
Proof. vm_compute;repeat split;reflexivity. Qed.
Definition Yba:prog 64:=panLang.Call(Some(None,None))(strlit "incorporate_tx_into_block")[].
Example system_incorporate_shape:YeJ=Seq Yba YoK.
Proof. vm_compute;reflexivity. Qed.
Example system_tail_shape:Ybfo=Seq panLang.Skip YeJ.
Proof. vm_compute;reflexivity. Qed.
Example system_binding_shape:exists args,Ybfp=DecCall(strlit "out")One(strlit "process_message_call")args Ybfo.
Proof. eexists;vm_compute;reflexivity. Qed.
End QbV.
Module Qcz.
Import Base.
Import finite_map.
Import words.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ Qao.
Local Opaque evaluate Yi.
Definition Ybs:prog 64:=panLang.Call(Some(None,None))(strlit "update_builder_from_tx")[].
Definition Y8o:prog 64:=panLang.Call(Some(None,None))(strlit "merge_tx_into_block")[].
Example incorporation_body_exact:Yh guestFn_incorporate_tx_into_block=Seq Ybs(Seq Y8o(panLang.Return(panLang.Const(words.n2w 0)))).
Proof. reflexivity. Qed.
Example incorporated_lookup:FLOOKUP Yi(strlit "incorporate_tx_into_block")=Some([],(Yh guestFn_incorporate_tx_into_block,One)).
Proof. vm_compute;reflexivity. Qed.
End Qcz.
Module Qeg.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import Ast.
Import QN QT QJ QbA Qcs QaP Qav Qlo Qur.
Local Abbreviation Yin:= (Yh guestFn_merge_tx_into_block).
Local Abbreviation union_body:= (Yh guestFn_htab_union_into).
Definition Ybfq:=Eval vm_compute in grow_preparation 10[strlit "htab_item";strlit "htab_get";strlit "alloc"].
Definition Ybfr f:=existsb(fun reader=>bool_decide(f=reader))Ybfq.
Example table_readers_closed:forallb(YaF YbfH Ybfr) (functions guestAst) =true.
Proof. vm_compute;reflexivity. Qed.
Example table_reader_effects: (Yqo(Yh guestFn_htab_item),Yqo(Yh guestFn_htab_get)) = (true,true).
Proof. vm_compute;reflexivity. Qed.
Lemma Ybfs {F} p(s t:state 64 F)r a:code s=Yi ->excludes_site YbfH Ybfr p=true ->Yqo p=true ->evaluate(p,s) = (r,t) ->memory t a=memory s a.
Proof.
intros Code Excludes Checked Run.
assert(Layout:Yft p s a).
{ split;intros address value state dst; [intros v Reach|intro Reach];pose proof(YaU YbfH Ybfr table_readers_closed p s _ state Code Excludes Reach)as Impossible;discriminate. }
exact(YhE p s a Code Layout(p,s) (reached_root _ _)Checked r t Run).
Qed.
Local Opaque Yi evaluate.
Lemma Ybft name vs ps body sh p ls rt:FLOOKUP Yi(strlit name) =Some(ps,(body,sh)) ->lookup_code Yi(strlit name) (vs:list(panSem.v 64)) =Some(p,(ls,rt)) ->p=body.
Proof.
intros Decl Lookup. unfold lookup_code in Lookup. rewrite Decl in Lookup.
destruct(_&&_)%bool in Lookup;congruence.
Qed.
Ltac lookup_merge_table_body lookup concrete:=lazymatch type of lookup with|lookup_code Yi(strlit ?name) ?vs=Some(?p,(?ls,?rt)) =>let declared:=fresh "Declared" in let equality:=fresh "Body" in assert(declared:exists ps sh,FLOOKUP Yi(strlit name) =Some(ps,(concrete,sh)))by(vm_compute;do 2 eexists;reflexivity);destruct declared as(ps&sh&declared);pose proof(Ybft name vs ps concrete sh p ls rt declared lookup)as equality;subst p end.
  End Qeg.
Module Qgg.
Import Base Classical.
Import string.
Import mlstring.
Import panLang.
Import Ast.
Import QaO Qoz.
Definition Ybfu key f:bool:=bool_decide(key=strlit "out") &&bool_decide(f=strlit "process_message_call").
Definition Ybfv(p:prog 64):bool:=match Yb5y p with Some system_pair|Some Yb5s=>true|_=>false end.
Definition Ybfw key flag:=negb(bool_decide(key=strlit "out")) &&flag.
Definition Ybfx key f flag:=Ybfu key f||Ybfw key flag.
Definition Ybfy p flag:=framed(strlit "out")p&&flag.
Fixpoint output_flow(flag:bool) (p:prog 64):bool:= (negb(Ybfv p) ||flag) &&match p with|Seq a b=>output_flow flag a&&output_flow(Ybfy a flag)b|If _ a b=>output_flow flag a&&output_flow flag b|While _ b=>output_flow(Ybfy b flag)b|Dec key _ _ b=>output_flow(Ybfw key flag)b|DecCall key _ f _ b=>output_flow(Ybfx key f flag)b|Call(Some(_,Some(_,(_,h))))_ _=>output_flow false h|_=>true end.
Example output_flows_checked:forallb(fun d=>output_flow false(fst(snd(snd d))))(functions guestAst)=true.
Proof. vm_compute;reflexivity. Qed.
End Qgg.
Module Qe9.
Import Base Classical.
Import string.
Import mlstring.
Import panLang.
Import Ast.
Import QN QG Qgg QGw Qch QbI Qc7 Qav QuP Qfe.
Definition YD7 p:=check_marks[]p&&Yg5 p&&excludes_site YmI YFh p.
Fixpoint checked_output_tails(p:prog 64):bool:=match p with|Seq a b|If _ a b=>checked_output_tails a&&checked_output_tails b|DecCall key _ f _ b=>(negb(Ybfu key f) ||YD7 b) &&checked_output_tails b|Dec _ _ _ b|While _ b|Call(Some(_,Some(_,(_,b))))_ _=>checked_output_tails b|_=>true end.
Example caller_output_tails_checked:forallb(fun d=>checked_output_tails(fst(snd(snd d)))) (functions guestAst)=true.
Proof. vm_compute;reflexivity. Qed.
Definition Ybfz(p:prog 64):bool:=Ybfv p||match p with|If(Cmp _ _(Var Local key))_ _=>bool_decide(key=strlit "system_ret_n") |_=>false end.
Example output_retention_observer_checked:Ybfz Ybfe=true/\ forallb(YaF Ybfz writer_family)(functions guestAst)=true.
Proof. vm_compute;split;reflexivity. Qed.
Import finite_map alist.
Import panSem.
Import QJ Qaf.
Local Opaque guestAst Yi.
Lemma Ybg0(ds:list(funname*(list(varname*shape)*(prog 64*shape))))f ps body rt:forallb(fun d=>checked_output_tails(fst(snd(snd d))))ds=true ->FLOOKUP(FUPDATE_LIST FEMPTY ds)f=Some(ps,(body,rt)) ->checked_output_tails body=true.
Proof.
intros All L;rewrite FLOOKUP_FUPDATE_LIST in L;destruct(ALOOKUP _ _)as[value|]eqn:D;[|discriminate].
injection L as ->;apply ALOOKUP_In,List.in_rev in D.
rewrite forallb_forall in All;exact(All _ D).
Qed.
Lemma Ybg1 {F} (s:state 64 F)tab f args p ls sh: (forall name ps body rt,FLOOKUP tab name=Some(ps,(body,rt)) ->checked_output_tails body=true) ->code s=tab ->QJ.entry_call s f args p ls sh ->checked_output_tails p=true.
Proof.
intros All C(vs&Args&L&Time);unfold lookup_code in L;rewrite C in L.
destruct(FLOOKUP tab f)as[[ps[p0 rt]]|]eqn:D;[|discriminate].
destruct(_&&_)%bool in L;[injection L as<- _ _|discriminate].
exact(All f ps p0 rt D).
Qed.
Lemma Ybg2 {F} root(start s:state 64 F)p:code start=Yi ->checked_output_tails root=true ->reached root start p s ->checked_output_tails p=true.
Proof.
intros C Initial At;induction At;[exact Initial|].
pose proof(YJ _ _ C _ _ At)as Code;destruct H;cbn[checked_output_tails]in IHAt;try exact IHAt.
all:try solve[apply Bool.andb_true_iff in IHAt;tauto].
all:try solve[destruct(negb _);apply Bool.andb_true_iff in IHAt;tauto].
all:eapply(Ybg1 s Yi);[|exact Code|eassumption].
all:exact(fun name ps body rt=>Ybg0(functions guestAst)name ps body rt caller_output_tails_checked).
Qed.
End Qe9.
Module QfV.
Import Base Classical.
Import string.
Import words.
Import finite_map alist.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QU QaO Qoz Qgg Qbv QJ Qaf QG QaJ QbL Qe9.
Open Scope N_scope.
Local Opaque guestAst Yi evaluate Ybe.
Lemma Ybg3(ds:list(funname*(list(varname*shape)*(prog 64*shape))))f ps body rt:forallb(fun d=>output_flow false(fst(snd(snd d))))ds=true ->FLOOKUP(FUPDATE_LIST FEMPTY ds)f=Some(ps,(body,rt)) ->output_flow false body=true.
Proof.
intros All L;rewrite FLOOKUP_FUPDATE_LIST in L;destruct(ALOOKUP _ _)as[value|]eqn:D;[|discriminate].
injection L as ->;apply ALOOKUP_In,List.in_rev in D.
rewrite forallb_forall in All;exact(All _ D).
Qed.
Lemma Ybg4 {F} tab(s:state 64 F)f args body ls sh: (forall name ps p rt,FLOOKUP tab name=Some(ps,(p,rt)) ->output_flow false p=true) ->code s=tab ->QJ.entry_call s f args body ls sh ->output_flow false body=true.
Proof.
intros Bodies C(vs&Args&Look&Time);unfold lookup_code in Look;rewrite C in Look.
destruct(FLOOKUP tab f)as[[ps[p rt]]|]eqn:L;[|discriminate].
destruct(_&&_)%bool in Look;[injection Look as<- _ _|discriminate].
exact(Bodies f ps p rt L).
Qed.
Lemma Ybg5 {F} (s:state 64 F)f args body ls sh:code s=Yi ->QJ.entry_call s f args body ls sh ->output_flow false body=true.
Proof.
apply(Ybg4 Yi s f args body ls sh).
exact(fun name ps p rt=>Ybg3(functions guestAst)name ps p rt output_flows_checked).
Qed.
Local Transparent Ybe.
Example output_wrapper_decl:FLOOKUP Yi(strlit "process_message_call")=Some([(strlit "msg",One)],(Ybe,One)).
Proof. vm_compute;reflexivity. Qed.
Local Opaque Ybe.
Section Output.
Context {F:Type} (root:prog 64) (start:state 64 F).
Definition Ybg6 flag p(s:state 64 F):=flag=true ->exists ptr entry returned tail caller,Ya s(strlit "out")ptr/\reached root start Ybe entry/\ evaluate(Ybe,entry)=(Some(panSem.Return(ValWord ptr)),returned) /\clock s<=clock returned/\ code caller=Yi/\globals caller=globals returned/\YD7 tail=true/\ reached tail caller p s.
Definition Ybg7 ptr(returned:state 64 F)tail caller:Prop:=exists callsite args sh,reached root start(DecCall(strlit "out")sh(strlit "process_message_call")args tail)callsite/\ caller=set_var(strlit "out")(ValWord ptr)(set_locals(locals callsite)returned).
Definition Ybg8 flag p(s:state 64 F):=flag=true ->exists ptr entry returned tail caller,Ya s(strlit "out")ptr/\reached root start Ybe entry/\ evaluate(Ybe,entry)=(Some(panSem.Return(ValWord ptr)),returned) /\clock s<=clock returned/\ code caller=Yi/\globals caller=globals returned/\YD7 tail=true/\ reached tail caller p s/\Ybg7 ptr returned tail caller.
Lemma Ybg9 flag p q(s t:state 64 F):FLOOKUP(locals t)(strlit "out")=FLOOKUP(locals s)(strlit "out") ->child_run p s q t ->Ybg8 flag p s ->Ybg8 flag q t.
Proof.
intros Keep Edge H Q;destruct(H Q)as(ptr&en&ret&tail&caller&Out&At&Run&Earlier&C&G&Tail&Trace&Binding).
pose proof(YBD _ _ _ _ Edge)as Time.
exists ptr,en,ret,tail,caller;repeat split;try assumption.
- unfold Ya;congruence.
- lia.
- exact(reached_child _ _ _ _ _ _ Trace Edge).
Qed.
Lemma YbgA:code start=Yi ->output_flow false root=true ->checked_output_tails root=true ->forall p s,reached root start p s ->exists flag,output_flow flag p=true/\Ybg8 flag p s.
Proof.
intros C Root RootTail p s Path;induction Path.
- exists false;split;[exact Root|intros H;discriminate H].
- destruct IHPath as(flag&Checked&Origin).
pose proof(YJ _ _ C _ _ Path)as Code.
pose proof H as Edge.
pose proof(Ybg2 _ _ _ _ C RootTail Path)as TailCheck.
destruct H;cbn[output_flow]in Checked;apply Bool.andb_true_iff in Checked as[_ Rest].
+exists(Ybfw x flag);split;[exact Rest|].
intro Good;unfold Ybfw in Good;apply Bool.andb_true_iff in Good as[Key Known].
eapply(Ybg9 flag _ _ s(set_var x val s));[|exact Edge|exact Origin|exact Known].
cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide(x=strlit "out"))as[->|];[discriminate Key|reflexivity].
+exists flag;apply Bool.andb_true_iff in Rest as[Left _];split;[exact Left|].
exact(Ybg9 flag _ _ s s eq_refl Edge Origin).
+exists(Ybfy p flag);apply Bool.andb_true_iff in Rest as[_ Rest];split;[exact Rest|].
intro Good;apply Bool.andb_true_iff in Good as[Frame Known].
exact(Ybg9 flag _ _ s u(Ybf _ _ Frame _ _ _ H I)Edge Origin Known).
+exists flag;split.
*apply Bool.andb_true_iff in Rest;destruct(negb _);tauto.
*exact(Ybg9 flag _ _ s s eq_refl Edge Origin).
+exists false;split;[exact(Ybg5 s _ _ _ _ _ Code H)|intros X;discriminate X].
+exists false;split;[exact(Ybg5 s _ _ _ _ _ Code H)|intros X;discriminate X].
+exists(Ybfy p flag);split;[exact Rest|].
intros Good;apply Bool.andb_true_iff in Good as[_ Known].
exact(Ybg9 flag _ _ s(dec_clock s)eq_refl Edge Origin Known).
+exists(Ybfy p flag);split.
*change((true&&output_flow(Ybfy p(Ybfy p flag))p)%bool=true).
unfold Ybfy in*;destruct(framed _ _);exact Rest.
*intros Good;apply Bool.andb_true_iff in Good as[Frame Known].
exact(Ybg9 flag _ _ s u(Ybf _ _ Frame _ _ _ H2 ltac:(destruct H3 as[->| ->];exact I))Edge Origin Known).
+exists false;split;[exact Rest|intros X;discriminate X].
+exists(Ybfx key f flag);split;[exact Rest|].
intro Good;apply Bool.orb_true_iff in Good as[New|Old].
*apply Bool.andb_true_iff in New as[Key Name];apply bool_decide_spec in Key,Name;subst key f.
pose proof H as(vs&Args&Look&Fresh).
unfold lookup_code in Look;rewrite Code,output_wrapper_decl in Look.
destruct(_&&_)%bool in Look;[injection Look as<- _<-|discriminate].
destruct(YfD val ltac:(eassumption))as(ptr& ->).
exists ptr,(set_locals ls(dec_clock s)),u,q,(set_var(strlit "out")(ValWord ptr)(set_locals(locals s)u));split.
-- unfold Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity.
-- split;[eapply reached_child;[exact Path|eapply bound_run;exact H]|].
split;[eassumption|split;[apply N.le_refl|]].
split.
++match goal with Exec:evaluate(Ybe,_)=(Some(panSem.Return _),u) |- _=>exact(eq_trans(evaluate_code_invariant _ _ _ _ Exec)Code)end.
++split;[reflexivity|split;[|split;[apply reached_root|eexists;exists args,sh;split;[exact Path|reflexivity]]]].
cbn[checked_output_tails]in TailCheck;apply Bool.andb_true_iff in TailCheck as[FreshTail _].
exact FreshTail.
*apply Bool.andb_true_iff in Old as[Key Known].
eapply(Ybg9 flag _ _ s _);[|exact Edge|exact Origin|exact Known].
cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide(key=strlit "out"))as[->|];[discriminate Key|reflexivity].
Qed.
Lemma YbgB:code start=Yi ->output_flow false root=true ->checked_output_tails root=true ->forall p s,reached root start p s ->exists flag,output_flow flag p=true/\Ybg6 flag p s.
Proof.
intros C Check T p s At;destruct(YbgA C Check T p s At)as(flag&Flow&Origin).
exists flag;split;[exact Flow|intros Live].
destruct(Origin Live)as(ptr&en&ret&tail&caller&Name&Entry&Run&Time&Code&Globals&Checked&Trace&_).
exists ptr,en,ret,tail,caller;auto 9.
Qed.
End Output.
End QfV.
Module QaCs.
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
Import QbB Qdc QU QaZ Qef Qet QT QN.
Open Scope N_scope.
Local Opaque evaluate Yi.
Definition YbgC(base:word 64)ret:=exists(buf:word 64)n,w2n base<=w2n buf<w2n base+10/\1<=n<=heapEnd/\ ret=panSem.RStruct[ValWord buf;ValWord(n2w n)].
Definition transaction_prefix:prog 64:=If(Cmp asm.NotEqual(loc "t")(Const(n2w 0))) (Seq(Assign Local(strlit "start")(Op asm.Sub[loc "start";Const(n2w 1)]))(StoreByte(loc "start")(loc "t")))Skip.
Lemma YbgD {F}(s t:state 64 F)dst p:Ya s(strlit "start")dst ->Ya s(strlit "p")p ->evaluate(transaction_prefix,s)=(None,t) ->Ya t(strlit "p")p/\(Ya t(strlit "start")dst \/Ya t(strlit "start")(dst-n2w 1)%w).
Proof.
intros D P E;unfold transaction_prefix in E;rewrite evaluate_eqn in E;cbn[evaluate_body]in E.
destruct(eval s _)as[[[test]| |]|]in E;try discriminate E;destruct(negb _)in E.
2:{ rewrite(evaluate_eqn Skip)in E;injection E as<-;auto. }
destruct(Ya2 _ _ _ _ E)as(u&A&Store);destruct(YcZ _ _ _ _ A)as(v&Read& ->).
cbn[eval OPT_MMAP loc]in Read;rewrite D in Read;injection Read as<-.
unfold Ya;rewrite(Yb9V _ _ _ _ Store);cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;auto.
Qed.
Lemma YbgE {F}(s t:state 64 F)base dst p ret:Ya s(strlit "start")dst ->Ya s(strlit "p")p ->256<=w2n base ->w2n base<=w2n dst<w2n base+10 ->w2n base+10<=w2n p<=heapEnd+225 ->evaluate(panLang.Return(panLang.RStruct[loc "start";Op asm.Sub[loc "p";loc "start"]]),s)=(Some(panSem.Return ret),t) ->YbgC base ret.
Proof.
intros D P Low Dest End Run;pose proof(YuE _ _ _ _ Run)as R.
cbn[eval loc OPT_MMAP]in R;rewrite !D,P in R.
change(Some(panSem.RStruct[ValWord dst;ValWord(p-dst)%w])=Some ret)in R;injection R as<-.
exists dst,(w2n(p-dst)%w);rewrite n2w_w2n;split;[exact Dest|split;[|reflexivity]].
rewrite word_sub_w2n;[lia|apply WORD_LS;lia].
Qed.
End QaCs.
Module QaCt.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import Qa5d QWD QaM Qak QJ.
Open Scope N_scope.
Local Opaque evaluate.
Definition YbgF:=match YatT with Dec _ _ _(Dec _ _ _ q)=>q|_=>Skip end.
Definition YbgG:=match prefix_target(Yaez "j") [strlit "ns"]YbgF with Some p=>p|_=>Skip end.
End QaCt.
Module QaCu.
Import Base Classical.
Import words.
Import lemmas.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Parameters SourceSemantics.
Import Qbb QT QU QgE QQ QQj Q22.
Open Scope N_scope.
Local Opaque evaluate.
  Theorem YbgH {F} (s t:state 64 F)dst len ret:mapped s ->Ya s(strlit "dst")dst ->Ya s(strlit "n")len ->9<=w2n len<=55 ->w2n dst+128<dimword 64 ->evaluate(YND,s)=(Some(panSem.Return ret),t) ->ret=ValWord(n2w(1+w2n len)) /\w2n dst+(1+w2n len)<=heapEnd+31/\ globals t=globals s/\YdV s t(w2n dst)(1+w2n len).
Proof.
intros M D Nn Width Fit Run.
assert(Ne:len<>n2w 1)by(intros ->;change(9<=1<=55)in Width;lia).
pose proof(branch_guard s _ _(n2w 1)Nn)as Guard;destruct(bool_decide _)eqn:Test in Guard;[apply bool_decide_spec in Test;contradiction|].
rewrite evaluate_eqn in Run;cbn[YND Yh Ast.guestFn_rlp_encode_bytes body evaluate_body]in Run;rewrite fix_clock_evaluate,(Ym8 _ _ _ _ Guard),(evaluate_eqn Skip)in Run.
change(evaluate(YbEj,s)=(Some(panSem.Return ret),t))in Run.
destruct(YbEm _ _ _ _ _(proj1 M)D Nn(proj2 Width)ltac:(lia)Run)as(R&G&Mem).
destruct(YbHk _ _ _ _ _ M D Nn Fit Run)as(k&_&End&Val&_).
unfold YbHi in End.
assert(B:heapEnd+31<dimword 64)by(vm_compute;reflexivity).
assert(K:k<dimword 64)by lia.
rewrite R in Val;injection Val as Eq;change((1+w2n len)mod dimword 64=k mod dimword 64)in Eq.
rewrite !N.mod_small in Eq by lia.
repeat split;try assumption;lia.
Qed.
End QaCu.
Module QaCv.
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
Import QU QaM Qdc QJ.
Local Opaque evaluate Yi.
Import QbB QaZ Qaa QQ QcG.
Import Parameters SourceSemantics.
Import ProtectedGlobal.
Import Q7Z QWD Qa6 Qgn QfR QtJ QbL QbY Qbb Qrl QQj QZr QZq QaCu.
Definition YbgI src width:=YPh(strlit "rlp_encode_bytes")[loc "p";src;Const(n2w width)].
Lemma YbgJ {F} (s u t:state 64 F)p src width:mapped s ->Ya s(strlit "p")p ->9<=width<=55 ->w2n p+128<dimword 64 ->evaluate(YbgI src width,s)=(None,u) ->evaluate(cursor_advance,u)=(None,t) ->Ya t(strlit "p")(p+n2w(1+width))%w/\w2n p+(1+width)<=heapEnd+31/\ globals t=globals s/\YdV s t(w2n p)(1+width) /\ forall key,key<>strlit "p" ->key<>strlit "w" ->FLOOKUP(locals t)key=FLOOKUP(locals s)key.
Proof.
intros M P Width Fit Call Advance;destruct(YbF8 _ _ _ _ Call)as(vs&pc&ls&sh&val&z&Args&Look&Run& ->).
cbn[OPT_MMAP]in Args;change(eval s(loc "p")=Some(ValWord p))in P;rewrite P in Args.
destruct(eval s src)as[source|]in Args;[|discriminate Args];injection Args as<-.
assert(Fn:FLOOKUP Yi(strlit "rlp_encode_bytes")=Some([(strlit "dst",One);(strlit "src",One);(strlit "n",One)],(YND,One)))by(vm_compute;reflexivity).
unfold lookup_code in Look;rewrite(proj1 M),Fn in Look;destruct(_&&_)%bool in Look;[injection Look as<- <- <-|discriminate Look].
lazymatch type of Run with evaluate(_,?st)=_=>set(entry:=st)in*end.
assert(D:Ya entry(strlit "dst")p)by(unfold entry,Ya;cbn[set_locals locals list.ZIP list.MAP List.map];rewrite FLOOKUP_FUPDATE_LIST;reflexivity).
assert(Nn:Ya entry(strlit "n")(n2w width))by(unfold entry,Ya;cbn[set_locals locals list.ZIP list.MAP List.map];rewrite FLOOKUP_FUPDATE_LIST;reflexivity).
assert(Id:w2n(n2w width:word 64)=width)by(rewrite w2n_n2w,N.mod_small;[reflexivity|lia]).
destruct(YbgH entry z p _ val M D Nn ltac:(rewrite Id;exact Width)Fit Run)as(R&Bound&G&Mem).
rewrite Id in R,Bound,Mem;subst val;destruct(YbF9 _ _ _ _ _ P Advance)as(Pt&Gt&Mt).
split;[exact Pt|split;[exact Bound|split;[exact(eq_trans Gt G)|split]]].
- intros a Outside;rewrite Mt;apply Mem;exact Outside.
- intros key Kp Kw;destruct(YcZ _ _ _ _ Advance)as(v&_& ->).
cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;repeat match goal with|- context[if ?test then _ else _] =>destruct test;try congruence end;reflexivity.
Qed.
Definition YbgK:exp 64:=Op asm.Add[loc "keys";Panop Mul[loc "j";Const(n2w 32)]].
Definition YbgL:prog 64:=Assign Local(strlit "j")(increment(strlit "j")(n2w 1)).
Definition key_row:=Seq(YbgI YbgK 32)(Seq cursor_advance YbgL).
Definition key_rows:=While(Cmp asm.Lower(loc "j")(loc "ns"))key_row.
Theorem YbgM {F} (s t:state 64 F)j ns p:mapped s ->Ya s(strlit "j")j ->Ya s(strlit "ns")ns ->Ya s(strlit "p")p ->w2n j<=w2n ns ->w2n p<=heapEnd+100 ->evaluate(key_rows,s)=(None,t) ->let bytes:=33*(w2n ns-w2n j)in Ya t(strlit "p")(p+n2w bytes)%w/\w2n p+bytes<=N.max(w2n p)(heapEnd+31) /\ globals t=globals s/\YdV s t(w2n p)bytes.
Proof.
remember(clock s)as fuel;revert s Heqfuel t j ns p.
induction fuel as[fuel IH]using(well_founded_induction N.lt_wf_0);intros s ->t j ns p M J Ns P Le Fit E.
rewrite evaluate_eqn in E;cbn[key_rows evaluate_body eval loc]in E;rewrite J,Ns in E;cbn[ValWord asm.word_cmp]in E;rewrite word_lo_w2n in E.
destruct(w2n j<? w2n ns)eqn:Test.
2:{ apply N.ltb_ge in Test;assert(Eq:w2n ns-w2n j=0)by lia;rewrite Eq;cbn;injection E as<-;rewrite(proj1 WORD_ADD_0);repeat split;try assumption;try lia;intros;reflexivity. }
apply N.ltb_lt in Test;cbn in E;destruct(clock s=?0)eqn:Clock;[discriminate E|apply N.eqb_neq in Clock];rewrite fix_clock_evaluate in E.
destruct(evaluate(key_row,dec_clock s))as[[r|]u]eqn:Body.
{ pose proof(YiD key_row eq_refl _ _ _ Body)as Ordinary;destruct r;contradiction||discriminate E. }
destruct(Ya2 _ _ _ _ Body)as(a&Call&Tail);destruct(Ya2 _ _ _ _ Tail)as(b&Advance&Next).
assert(Room:heapEnd+256<dimword 64)by(vm_compute;reflexivity).
destruct(YbgJ(dec_clock s)a b p YbgK 32 M P ltac:(lia)ltac:(lia)Call Advance)as(Pb&Bound&Gb&Outside&Keep).
assert(Jb:Ya b(strlit "j")j)by(unfold Ya;rewrite Keep by discriminate;exact J).
assert(Nb:Ya b(strlit "ns")ns)by(unfold Ya;rewrite Keep by discriminate;exact Ns).
destruct(YcZ _ _ _ _ Next)as(v&Inc&U).
rewrite(Ybg _ _ _ _ Jb)in Inc;injection Inc as<-.
assert(Ju:Ya u(strlit "j")(j+n2w 1)%w)by(rewrite U;unfold Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity).
assert(Nu:Ya u(strlit "ns")ns)by(rewrite U;unfold Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact Nb).
assert(Pu:Ya u(strlit "p")(p+n2w 33)%w)by(rewrite U;unfold Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact Pb).
assert(Jstep:w2n(j+n2w 1)%w=w2n j+1)by(apply Yo;pose proof(w2n_lt ns);lia).
assert(Pstep:w2n(p+n2w 33)%w=w2n p+33)by(apply Yo;lia).
pose proof(evaluate_clock _ _ _ _ Body)as Fuel;change(clock u<=clock s-1)in Fuel.
destruct(IH(clock u)ltac:(lia)u eq_refl t _ ns _(YI _ _ _ _ Body M)Ju Nu Pu ltac:(rewrite Jstep;lia)ltac:(rewrite Pstep;lia)E)as(Ptr&End&G&Mem).
rewrite Jstep in Ptr,End,Mem;rewrite Pstep in End,Mem.
assert(Sum:33*(w2n ns-w2n j)=33+33*(w2n ns-(w2n j+1)))by lia.
cbn zeta;split;[rewrite Sum,<-word_add_n2w,WORD_ADD_ASSOC;exact Ptr|split;[lia|split]].
- rewrite G,U;exact Gb.
- intros addr Disjoint;rewrite Mem by(destruct Disjoint;[left|right];lia);rewrite U;apply Outside;destruct Disjoint;[left|right];lia.
Qed.
Import QdL Qa2l.
End QaCv.
Module QaCw.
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
Import QN QT QU Qdc QQ QfL QZr QZq Qbb.
Open Scope N_scope.
Local Opaque evaluate Yi.
Lemma YbgN {F} (s t:state 64 F)result:evaluate(Yh guestFn_rlp_write_header,s)=(Some(panSem.Return result),t) ->exists n,Ya s(strlit "n")n.
Proof.
intro E;rewrite evaluate_eqn in E;cbn[Yh guestFn_rlp_write_header body evaluate_body]in E;rewrite fix_clock_evaluate,(evaluate_eqn(If _ _ _))in E;cbn[evaluate_body eval]in E.
unfold Ya;destruct(FLOOKUP(locals s)(strlit "n"))as[[[n]| |]|];try discriminate E;exists n;reflexivity.
Qed.
Lemma YbgO {F} (s t:state 64 F)dst ret:code s=Yi ->Ya s(strlit "dst")dst ->w2n dst+9<=dimword 64 ->evaluate(Yh guestFn_rlp_encode_list_header,s)=(Some(panSem.Return ret),t) ->YbEA s t dst ret.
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
destruct(YbgN entry z ret Run)as(n&Nn).
apply(YbEJ entry z dst n ret C);try assumption;unfold entry,Ya;cbn[set_locals locals list.ZIP list.MAP List.map];rewrite FLOOKUP_FUPDATE_LIST;reflexivity.
Qed.
Definition YbgP e:=YPh(strlit "rlp_encode_list_header")[loc "p";e].
Lemma YbgQ {F} (s u t:state 64 F)p e:mapped s ->Ya s(strlit "p")p ->w2n p+9<=dimword 64 ->evaluate(YbgP e,s)=(None,u) ->evaluate(cursor_advance,u)=(None,t) ->exists k,1<=k<=9/\Ya t(strlit "p")(p+n2w k)%w/\globals t=globals s/\YdV s t(w2n p)k.
Proof.
intros M P Fit Call Advance;destruct(YbF8 _ _ _ _ Call)as(vs&pc&ls&sh&val&z&Args&Look&Run& ->).
cbn[OPT_MMAP]in Args;change(eval s(loc "p")=Some(ValWord p))in P;rewrite P in Args.
destruct(eval s e)as[n|]in Args;[injection Args as<-|discriminate Args].
assert(Fn:FLOOKUP Yi(strlit "rlp_encode_list_header")=Some([(strlit "dst",One);(strlit "payload_len",One)],(Yh guestFn_rlp_encode_list_header,One)))by(vm_compute;reflexivity).
unfold lookup_code in Look;rewrite(proj1 M),Fn in Look;destruct(_&&_)%bool in Look;[injection Look as<- <- <-|discriminate Look].
lazymatch type of Run with evaluate(_,?st)=_=>set(entry:=st)in*end.
assert(D:Ya entry(strlit "dst")p)by(unfold entry,Ya;cbn[set_locals locals list.ZIP list.MAP List.map];rewrite FLOOKUP_FUPDATE_LIST;reflexivity).
destruct(YbgO entry z p val(proj1 M)D Fit Run)as(k&Bound& -> &G&Mem).
destruct(YbF9 _ _ _ _ _ P Advance)as(Ptr&Gt&Mt).
exists k;split;[exact Bound|split;[exact Ptr|split;[exact(eq_trans Gt G)|intros a H;rewrite Mt;apply Mem;exact H]]].
Qed.
End QaCw.
Module QaCx.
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
Import QN QT QU QQ QZq Qbb.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import Parameters SourceSemantics.
Import QaCt QaCv QaO Qaa QaZ QaB QbB.
Definition YbgR {F} (s t:state 64 F) (p:word 64)cap:=exists q,Ya t(strlit "p")q/\ w2n p<=w2n q<=cap/\ globals t=globals s/\ (forall a,w2n a+8<=w2n p ->memory t a=memory s a).
Lemma YbgS {F} (s t:state 64 F)p ns:mapped s ->Ya s(strlit "p")p ->Ya s(strlit "ns")ns ->w2n p<=heapEnd+40 ->evaluate(YbgG,s)=(None,t) ->YbgR s t p(heapEnd+40).
Proof.
intros M P Ns Fit E;destruct(YdW _ _ _ _ _ _ E)as(zero&end_& [= <-] &Tail& ->).
set(entry:=set_var(strlit "j")(ValWord(n2w 0))s)in*.
assert(J:Ya entry(strlit "j")(n2w 0))by(unfold entry,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity).
assert(Nn:Ya entry(strlit "ns")ns)by(unfold entry,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact Ns).
assert(Pe:Ya entry(strlit "p")p)by(unfold entry,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact P).
destruct(Ya2 _ _ _ _ Tail)as(u&Loop&Inc).
destruct(YbgM entry u _ ns p M J Nn Pe ltac:(change(0<=w2n ns);lia)ltac:(lia)Loop)as(Q&Bound&G&Outside).
set(bytes:=33*(w2n ns-w2n(n2w 0:word 64)))in*.
assert(Room:heapEnd+100<dimword 64)by(vm_compute;reflexivity).
destruct(YcZ _ _ _ _ Inc)as(v&_& ->).
exists(p+n2w bytes)%w;split.
- apply Ycy;[discriminate|unfold Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact Q].
- rewrite Yo by lia;split;[lia|split;[exact G|intros a Low;apply Outside;left;exact Low]].
Qed.
Import QaCw Qnn.
Definition row_path {F} cmd cap cap':=forall(s t:state 64 F)p ns,mapped s ->Ya s(strlit "p")p ->Ya s(strlit "ns")ns ->w2n p<=cap ->evaluate(cmd,s)=(None,t) ->YbgR s t p cap'.
Lemma YbgT {F} key shape e cmd a b:key<>strlit "p" ->key<>strlit "ns" -> @row_path F cmd a b ->@row_path F(Dec key shape e cmd)a b.
Proof.
intros Kp Kn H s t p ns M P Ns Cap E;destruct(YdW _ _ _ _ _ _ E)as(v&u&_&Run& ->).
set(entry:=set_var key v s)in*.
assert(Keep:forall name,name<>key ->FLOOKUP(locals entry)name=FLOOKUP(locals s)name).
{ intros name Ne;unfold entry;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide _);congruence. }
destruct(H entry u p ns M ltac:(unfold Ya;rewrite Keep by congruence;exact P)ltac:(unfold Ya;rewrite Keep by congruence;exact Ns)Cap Run)as(q&Q&Range&G&Mem).
exists q;split;[apply Ycy;assumption|auto].
Qed.
Lemma YbgU {F} arg cmd a b:@row_path F cmd a b -> @row_path F(DecCall(strlit "ih")One(strlit "rlp_list_header_len")[arg]cmd)a b.
Proof.
intros H s t p ns M P Ns Cap E;destruct(Yhp _ _ _ _ _ _ _ E)as(vs&body&ls&rt&val&z&u&_&L&Measure&Run& ->).
rewrite(proj1 M)in L.
pose proof(YbEQ YbER YbES(strlit "rlp_list_header_len")eq_refl _ _ _ _ L(set_locals ls(dec_clock s))z _(proj1 M)Measure)as Data.
set(entry:=set_var(strlit "ih")val(set_locals(locals s)z))in*.
assert(Me:mapped entry)by exact(YI _ _ _ _ Measure M).
destruct(H entry u p ns Me ltac:(unfold entry,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact P)ltac:(unfold entry,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact Ns)Cap Run)as(q&Q&Range&G&Mem).
exists q;split;[apply Ycy;[discriminate|exact Q]|split;[exact Range|split]].
- exact(eq_trans G(f_equal snd Data)).
- intros addr Low;exact(eq_trans(Mem addr Low)(f_equal(fun mg=>fst mg addr)Data)).
Qed.
Definition YbgV {F} call cap cap':=forall(s u t:state 64 F)p,mapped s ->Ya s(strlit "p")p ->w2n p<=cap ->evaluate(call,s)=(None,u) ->evaluate(cursor_advance,u)=(None,t) ->YbgR s t p cap'.
Lemma YbgW {F} call tail a b c:framed(strlit "ns")call=true -> @YbgV F call a b ->@row_path F tail b c -> @row_path F(Seq call(Seq cursor_advance tail))a c.
Proof.
intros Safe Head Tail s t p ns M P Ns Cap E;destruct(Ya2 _ _ _ _ E)as(u&Call&Rest).
destruct(Ya2 _ _ _ _ Rest)as(z&Advance&End).
destruct(Head _ _ _ _ M P Cap Call Advance)as(q&Q&Range&G&Mem).
assert(Nz:Ya z(strlit "ns")ns)by(unfold Ya;rewrite(Ybf(strlit "ns")cursor_advance eq_refl _ _ _ Advance Logic.I),(Ybf _ _ Safe _ _ _ Call Logic.I);exact Ns).
pose proof(YI _ _ _ _ Advance(YI _ _ _ _ Call M))as Mz.
destruct(Tail _ _ _ _ Mz Q Nz(proj2 Range)End)as(r&R&Bound&G' &Mem').
exists r;split;[exact R|split;[lia|split;[congruence|intros addr Low;rewrite Mem' by lia;apply Mem;exact Low]]].
Qed.
Lemma YbgX {F} e cap:cap+9<dimword 64 ->@YbgV F(YbgP e)cap(cap+9).
Proof.
intros Fit s u t p M P Cap E A;destruct(YbgQ _ _ _ _ _ M P ltac:(lia)E A)as(k&B&Q&G&Mem).
exists(p+n2w k)%w;split;[exact Q|rewrite Yo by lia;split;[lia|split;[exact G|intros addr Low;apply Mem;left;exact Low]]].
Qed.
Lemma YbgY {F} src cap:cap+128<dimword 64 ->@YbgV F(YbgI src 20)cap(heapEnd+31).
Proof.
intros Fit s u t p M P Cap E A;destruct(YbgJ _ _ _ _ _ 20 M P ltac:(lia)ltac:(lia)E A)as(Q&B&G&Mem&_).
exists(p+n2w 21)%w;split;[exact Q|rewrite Yo by lia;split;[lia|split;[exact G|intros addr Low;apply Mem;left;exact Low]]].
Qed.
Lemma YbgZ {F}:@row_path F YbgF(heapEnd+40)(heapEnd+40).
Proof.
apply YbgT;[discriminate|discriminate|apply YbgU].
eapply(YbgW(YbgP _)_);[reflexivity|apply YbgX;vm_compute;reflexivity|].
eapply(YbgW(YbgI _ 20)_);[reflexivity|apply YbgY;vm_compute;reflexivity|].
eapply(YbgW(YbgP _)_);[reflexivity|apply YbgX;vm_compute;reflexivity|].
apply YbgT;[discriminate|discriminate|].
exact(@YbgS F).
Qed.
Import Qa5d Qdb.
Theorem Ybga {F} (s t:state 64 F)p:mapped s ->Ya s(strlit "p")p ->w2n p<=heapEnd+40 ->evaluate(YatT,s)=(None,t) ->YbgR s t p(heapEnd+40).
Proof.
intros M P Fit E;destruct(YdW _ _ _ _ _ _ E)as(rec&u&_&R& ->).
destruct(YdW _ _ _ _ _ _ R)as(val&z&A&Body& ->).
destruct(Yg4 _ _ _ A)as(ns& ->).
lazymatch type of Body with evaluate(_,?st)=_=>set(entry:=st)in*end.
assert(Pe:Ya entry(strlit "p")p)by(unfold entry,Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;exact P).
assert(Ns:Ya entry(strlit "ns")ns)by(unfold entry,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity).
destruct(YbgZ entry z p ns M Pe Ns Fit Body)as(q&Q&Bound&G&Mem).
exists q;split;[apply Ycy;[discriminate|apply Ycy;[discriminate|exact Q]]|auto].
Qed.
End QaCx.
Module QaCy.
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
Import QN QT Qdc Qbb.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import Parameters SourceSemantics.
Import QWD Qa5d QJ Qa35 QcG QfR.
Fixpoint closed_break(p:prog 64):bool:=match p with Dec _ _ _ b|DecCall _ _ _ _ b=>closed_break b|Seq a b=>closed_break a&&closed_break b|While _ _=>true|_=>falls_through p end.
Lemma Ybgb {F} p:closed_break p=true ->forall s t:state 64 F,evaluate(p,s)<>(Some panSem.Break,t).
Proof.
induction p;intros H st final E;try solve[exact(YiD _ H _ _ _ E)|exact(YabQ _ _ _ _ E)].
all:rewrite evaluate_eqn in E;cbn[evaluate_body]in E;rewrite ?fix_clock_evaluate in E.
- destruct(eval st e);[|discriminate E];destruct(bool_decide _);[|discriminate E];destruct(evaluate(p,_))as[r u]eqn:B;injection E as ->_;exact(IHp H _ _ B).
- apply Bool.andb_true_iff in H as(A&B);destruct(evaluate(p1,st))as[[r|]u]eqn:R;[injection E as ->_;exact(IHp1 A _ _ R)|exact(IHp2 B _ _ E)].
- destruct(OPT_MMAP _ _);[|discriminate E];destruct(lookup_code _ _ _)as[[b[ls sh]]|];[|discriminate E].
destruct(clock st=?0);[discriminate E|];rewrite fix_clock_evaluate in E;destruct(evaluate(b,_))as[[r|]u];[destruct r|];try discriminate E.
destruct(_&&_)%bool;[|discriminate E];destruct(evaluate(p,_))as[r z]eqn:B;injection E as ->_;exact(IHp H _ _ B).
Qed.
Definition Ybgc:=While(Cmp asm.Lower(loc "i")(loc "n"))YatT.
End QaCy.
Module QaCz.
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
Import QN QT QU Qdc QQ QfL Qbb.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import Parameters SourceSemantics.
Import QaO Qaa QaCx QWD Qa5d QJ QaCy QcW.
Lemma Ybgd {F} (s t:state 64 F)p:mapped s ->Ya s(strlit "p")p ->w2n p<=heapEnd+40 ->evaluate(Ybgc,s)=(None,t) ->YbgR s t p(heapEnd+40).
Proof.
remember(clock s)as fuel;revert s Heqfuel t p;induction fuel as[fuel IH]using(well_founded_induction N.lt_wf_0).
intros s ->t p M P Fit E;rewrite evaluate_eqn in E;cbn[Ybgc evaluate_body]in E.
destruct(eval s _)as[[[w]| |]|]eqn:Guard;try discriminate E;destruct(negb _)eqn:Go.
2:{ injection E as<-;exists p;repeat split;try assumption;try lia;auto. }
destruct(clock s=?0)eqn:Clock;[discriminate E|apply N.eqb_neq in Clock];rewrite fix_clock_evaluate in E.
apply Bool.negb_true_iff in Go;assert(NZ:w<>n2w 0)by(intro Eq;apply(proj2(bool_decide_spec _))in Eq;congruence).
destruct(lower_true _ _ _ _ Guard NZ)as(i&n&I&_).
pose proof(YatX(dec_clock s)i I)as Inc.
destruct(evaluate(YatT,dec_clock s))as[[r|]u]eqn:Body;rewrite ?Body in Inc.
{ destruct r;try discriminate E;try contradiction;exfalso;exact(Ybgb YatT eq_refl _ _ Body). }
destruct(Ybga(dec_clock s)u p M P Fit Body)as(q&Q&Bound&G&Mem).
pose proof(evaluate_clock _ _ _ _ Body)as Fuel;change(clock u<=clock s-1)in Fuel.
destruct(IH(clock u)ltac:(lia)u eq_refl t q(YI _ _ _ _ Body M)Q(proj2 Bound)E)as(out&Out&Range&G' &Keep).
exists out;split;[exact Out|split;[lia|split;[exact(eq_trans G' G)|intros a Low;rewrite Keep by lia;apply Mem;exact Low]]].
Qed.
Import QaCw Qnn Qax Qa1 QaA QhR.
Definition Ybge:=Yh guestFn_tx_put_access_list.
Theorem Ybgf {F} (s t:state 64 F)dst ret:mapped s ->Ya s(strlit "dst")dst ->w2n dst<=heapEnd+31 ->evaluate(Ybge,s)=(Some(panSem.Return ret),t) ->exists bytes,1<=bytes/\w2n dst+bytes<=heapEnd+40/\ret=ValWord(n2w bytes) /\ globals t=globals s/\forall a,w2n a+8<=w2n dst ->memory t a=memory s a.
Proof.
intros M D Fit E;destruct(Ybc _ _ _ _ _ _ _ _ E)as(vs&pc&ls&rt&pl&z&end_&_&L&Meas&Run& ->).
rewrite(proj1 M)in L.
pose proof(YbEQ YbER YbES(strlit "access_list_payload_len")eq_refl _ _ _ _ L(set_locals ls(dec_clock s))z _(proj1 M)Meas)as Data.
lazymatch type of Run with evaluate(_,?st)=_=>set(start:=st)in*end.
assert(Ms:mapped start)by exact(YI _ _ _ _ Meas M).
assert(Dstart:Ya start(strlit "dst")dst)by(unfold start,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact D).
destruct(Ybc _ _ _ _ _ _ _ _ Run)as(args&header&hs&sh&h&mid&fin&A&Lh&Header&Next& ->).
cbn[OPT_MMAP eval]in A;rewrite Dstart in A;destruct(FLOOKUP(locals start)(strlit "pl"))as[val|]in A;[injection A as<-|discriminate A].
assert(Fn:FLOOKUP Yi(strlit "rlp_encode_list_header")=Some([(strlit "dst",One);(strlit "payload_len",One)],(Yh guestFn_rlp_encode_list_header,One)))by(vm_compute;reflexivity).
unfold lookup_code in Lh;rewrite(proj1 Ms),Fn in Lh;destruct(_&&_)%bool in Lh;[injection Lh as<- <- <-|discriminate Lh].
lazymatch type of Header with evaluate(_,?st)=_=>set(entry:=st)in*end.
assert(De:Ya entry(strlit "dst")dst)by(unfold entry,Ya;cbn[set_locals locals list.ZIP list.MAP List.map];rewrite FLOOKUP_FUPDATE_LIST;reflexivity).
assert(Room:heapEnd+100<dimword 64)by(vm_compute;reflexivity).
destruct(YbgO entry mid dst h(proj1 Ms)De ltac:(lia)Header)as(width&Small& -> &Gh&Hmem).
destruct(returned_decl _ _ _ _ _ _ _ Next)as(p&endp&Add&R& ->).
cbn[eval OPT_MMAP set_var set_locals locals]in Add;rewrite !FLOOKUP_UPDATE in Add;rewrite Dstart in Add;injection Add as<-.
rewrite(proj1 WORD_ADD_0)in R.
destruct(returned_decl _ _ _ _ _ _ _ R)as(zero&last& [= <-] &Tail& ->).
lazymatch type of Tail with evaluate(_,?st)=_=>set(first:=st)in*end.
assert(P:Ya first(strlit "p")(dst+n2w width)%w)by(unfold first,Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;reflexivity).
assert(Df:Ya first(strlit "dst")dst)by(unfold first,Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;exact Dstart).
assert(Mf:mapped first)by exact(YI _ entry _ _ Header Ms).
assert(Start:w2n(dst+n2w width)%w=w2n dst+width)by(apply Yo;lia).
destruct(YdA Ybgc _ first last ret(YOe(fun _=>false) (fun _=>False)ltac:(intros;discriminate)Ybgc eq_refl)Tail)as(u&Loop&End).
destruct(Ybgd first u _ Mf P ltac:(rewrite Start;lia)Loop)as(q&Q&Bound&G&Keep).
assert(Du:Ya u(strlit "dst")dst)by(unfold Ya;rewrite(Ybf(strlit "dst")Ybgc eq_refl _ _ _ Loop Logic.I);exact Df).
assert(Sub:eval u(Op asm.Sub[loc "p";loc "dst"])=Some(ValWord(q-dst)%w))by(cbn[eval loc OPT_MMAP];rewrite Q,Du;reflexivity).
destruct(Yml _ _ _ _ _ Sub End)as(-> & ->).
rewrite Start in Bound;exists(w2n q-w2n dst);split;[lia|split;[lia|split]].
- rewrite<-(word_sub_w2n q dst)by(apply WORD_LS;lia);rewrite n2w_w2n;reflexivity.
- split;[exact(eq_trans G(eq_trans Gh(f_equal snd Data)))|intros addr Low].
change(memory u addr=memory s addr);rewrite Keep by(rewrite Start;lia).
exact(eq_trans(Hmem addr(or_introl Low))(f_equal(fun mg=>fst mg addr)Data)).
Qed.
End QaCz.
Module QaD0.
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
Import QaM Qdc QJ.
Local Opaque evaluate Yi.
Import Q4J.
Import Parameters SourceSemantics.
Import ProtectedGlobal.
Import Q7Z QWD Qa6 Qgn QfR QtJ QbL QbY Qbb Qrl QZr.
Definition Ybgg:=YPh(strlit "rlp_encode_bytes")[loc "p";Yw1 192;Yw1 200].
Definition Ybgh:=match YbFD with Seq _(Seq _ q)=>q|_=>Skip end.
End QaD0.
Module QaD1.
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
Import QN QT QU Qdc QQ QZr QZq Qbb.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import Parameters SourceSemantics.
Import Q4J QaCz QaCx QaD0 QJ Qaa QaZ.
Definition Ybgi {F} cmd cap cap':=forall(s t:state 64 F)p,mapped s ->Ya s(strlit "p")p ->w2n p<=cap ->evaluate(cmd,s)=(None,t) ->YbgR s t p cap'.
Lemma Ybgj {F} guard cmd cap cap':cap<=cap' ->@Ybgi F cmd cap cap' -> @Ybgi F(If guard cmd Skip)cap cap'.
Proof.
intros Fits Step s t p M P Fit E;rewrite evaluate_eqn in E;cbn[evaluate_body]in E.
destruct(eval s guard)as[[[w]| |]|];try discriminate E;destruct(negb _);[exact(Step _ _ _ M P Fit E)|].
rewrite evaluate_eqn in E;injection E as<-;exists p;repeat split;try assumption;try lia;auto.
Qed.
Definition Ybgk:=YPh(strlit "tx_put_access_list")[loc "p";Yw1 208;Yw1 216].
Definition Ybgl:=If(Cmp asm.NotEqual(loc "t")(Const(n2w 0)))(Seq Ybgk cursor_advance)Skip.
Definition Ybgm:=match Ybgh with Seq _ rest=>rest|_=>Skip end.
Lemma Ybgn {F}:@Ybgi F(Seq Ybgk cursor_advance)(heapEnd+31)(heapEnd+40).
Proof.
intros s t p M P Fit E;destruct(Ya2 _ _ _ _ E)as(u&Call&Advance).
destruct(YbF8 _ _ _ _ Call)as(vs&pc&ls&sh&val&z&Args&Look&Run& ->).
cbn[OPT_MMAP]in Args;change(eval s(loc "p")=Some(ValWord p))in P;rewrite P in Args.
destruct(eval s(Yw1 208))as[r|]in Args;[|discriminate Args];destruct(eval s(Yw1 216))as[n|]in Args;[injection Args as<-|discriminate Args].
assert(Fn:FLOOKUP Yi(strlit "tx_put_access_list")=Some([(strlit "dst",One);(strlit "recs",One);(strlit "n",One)],(Ybge,One)))by(vm_compute;reflexivity).
unfold lookup_code in Look;rewrite(proj1 M),Fn in Look;destruct(_&&_)%bool in Look;[injection Look as<- <- <-|discriminate Look].
lazymatch type of Run with evaluate(_,?st)=_=>set(entry:=st)in*end.
assert(D:Ya entry(strlit "dst")p)by(unfold entry,Ya;cbn[set_locals locals list.ZIP list.MAP List.map];rewrite FLOOKUP_FUPDATE_LIST;reflexivity).
destruct(Ybgf entry z p val M D Fit Run)as(k&Lo&Hi& -> &G&Mem).
destruct(YbF9 _ _ _ _ k P Advance)as(Q&Gt&Mt).
assert(Room:heapEnd+40<dimword 64)by(vm_compute;reflexivity).
exists(p+n2w k)%w;split;[exact Q|rewrite Yo by lia;split;[lia|split;[exact(eq_trans Gt G)|intros addr H;rewrite Mt;apply Mem;exact H]]].
Qed.
End QaD1.
Module QaD2.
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
Import QN QT QU Qdc QQ QfL QZq Qbb.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import Parameters SourceSemantics.
Import QaCv QaO Qaa QaZ QbB QWD QJ QaD1 QcG Qa1 Qax QaA QhR.
Definition Ybgo:=Yh guestFn_tx_put_blob_hashes.
Definition Ybgp:exp 64:=Op asm.Add[loc "buf";Panop Mul[loc "i";Const(n2w 32)]].
Definition Ybgq:prog 64:=Assign Local(strlit "i")(increment(strlit "i")(n2w 1)).
Definition blob_row:=Seq(YbgI Ybgp 32)(Seq cursor_advance Ybgq).
Definition Ybgr:=While(Cmp asm.Lower(loc "i")(loc "n"))blob_row.
Lemma Ybgs {F} cap:heapEnd+31<=cap ->cap+128<dimword 64 ->@Ybgi F blob_row cap cap.
Proof.
intros Lo Fit s t p M P Cap E;destruct(Ya2 _ _ _ _ E)as(u&A&More).
destruct(Ya2 _ _ _ _ More)as(z&Adv&Inc).
destruct(YbgJ _ _ _ _ _ 32 M P ltac:(lia)ltac:(lia)A Adv)as(Q&Bound&G&Mem&_).
destruct(YcZ _ _ _ _ Inc)as(v&_& ->).
exists(p+n2w 33)%w;split;[unfold Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact Q|].
rewrite Yo by lia;split;[lia|split;[exact G|intros addr H;apply Mem;left;exact H]].
Qed.
Lemma Ybgt {F} g row cap:falls_through row=true ->@Ybgi F row cap cap ->@Ybgi F(While g row)cap cap.
Proof.
intros Falls Head s;remember(clock s)as fuel;revert s Heqfuel.
induction fuel as[fuel IH]using(well_founded_induction N.lt_wf_0);intros s ->t p M P Fit E.
rewrite evaluate_eqn in E;cbn[evaluate_body]in E;destruct(eval s g)as[[[w]| |]|];try discriminate E;destruct(negb _).
2:{ injection E as<-;exists p;repeat split;try assumption;try lia;auto. }
destruct(clock s=?0)eqn:Clock;[discriminate E|apply N.eqb_neq in Clock];rewrite fix_clock_evaluate in E.
destruct(evaluate(row,dec_clock s))as[[r|]u]eqn:Body.
{ pose proof(YiD row Falls _ _ _ Body)as Ord;destruct r;discriminate E||contradiction. }
destruct(Head(dec_clock s)u p M P Fit Body)as(q&Q&Range&G&Mem).
pose proof(evaluate_clock _ _ _ _ Body)as Fuel;change(clock u<=clock s-1)in Fuel.
destruct(IH(clock u)ltac:(lia)u eq_refl t q(YI _ _ _ _ Body M)Q(proj2 Range)E)as(out&Out&Bound&Gu&Keep).
exists out;split;[exact Out|split;[lia|split;[exact(eq_trans Gu G)|intros addr H;rewrite Keep by lia;apply Mem;exact H]]].
Qed.
Import QaCw Qad.
Definition Ybgu(size:exp 64)rows:prog 64:=DecCall(strlit "w")One(strlit "rlp_encode_list_header")[loc "dst";size] (Dec(strlit "p")One(Op asm.Add[loc "dst";loc "w"]) (Dec(strlit "i")One(Const(n2w 0))(Seq rows(panLang.Return(Op asm.Sub[loc "p";loc "dst"]))))).
Definition Ybgv {F} (s t:state 64 F) (base p:word 64)cap:=exists q,Ya t(strlit "p")q/\w2n p<=w2n q<=cap/\globals t=globals s/\ forall addr,w2n addr+8<=w2n base ->memory t addr=memory s addr.
Definition YRp {F} rows cap cap':=forall(s t:state 64 F)base top p,mapped s ->Ya s(strlit "p")p ->w2n base<=w2n p<=cap ->FLOOKUP(globals s)(strlit "heap_ptr")=Some(ValWord top) ->w2n base<=w2n top<=w2n Yy ->evaluate(rows,s)=(None,t) ->Ybgv s t base p cap'.
Lemma Ybgw {F} rows a b:@Ybgi F rows a b ->@YRp F rows a b.
Proof.
intros Cmd s t base top p M P Fit Hp Range E;destruct(Cmd s t p M P(proj2 Fit)E)as(q&Q&Pos&G&Keep).
exists q;split;[exact Q|split;[exact Pos|split;[exact G|intros addr Low;apply Keep;lia]]].
Qed.
Theorem Ybgx {F} size rows cap cap' (s t:state 64 F) (base top dst:word 64)ret:framed(strlit "dst")rows=true ->all_returns(fun _=>false)rows=true -> @YRp F rows cap cap' ->cap<dimword 64 ->mapped s ->Ya s(strlit "dst")dst ->w2n base<=w2n dst ->w2n dst+9<=cap ->FLOOKUP(globals s)(strlit "heap_ptr")=Some(ValWord top) ->w2n base<=w2n top<=w2n Yy ->evaluate(Ybgu size rows,s)=(Some(panSem.Return ret),t) ->exists bytes,1<=bytes/\w2n dst+bytes<=cap' /\ret=ValWord(n2w bytes) /\globals t=globals s/\ forall addr,w2n addr+8<=w2n base ->memory t addr=memory s addr.
Proof.
intros Fr NoReturn Cursor Room M D Low Fit Hp Limits Run.
destruct(Ybc _ _ _ _ _ _ _ _ Run)as(args&header&hs&sh&h&mid&fin&A&Lh&Header&Next& ->).
cbn[OPT_MMAP]in A;change(eval s(loc "dst")=Some(ValWord dst))in D;rewrite D in A;destruct(eval s size)as[v|]in A;[injection A as<-|discriminate A].
assert(Fn:FLOOKUP Yi(strlit "rlp_encode_list_header")=Some([(strlit "dst",One);(strlit "payload_len",One)],(Yh guestFn_rlp_encode_list_header,One)))by(vm_compute;reflexivity).
unfold lookup_code in Lh;rewrite(proj1 M),Fn in Lh;destruct(_&&_)%bool in Lh;[injection Lh as<- <- <-|discriminate Lh].
lazymatch type of Header with evaluate(_,?st)=_=>set(entry:=st)in*end.
assert(De:Ya entry(strlit "dst")dst)by(unfold entry,Ya;cbn[set_locals locals list.ZIP list.MAP List.map];rewrite FLOOKUP_FUPDATE_LIST;reflexivity).
destruct(YbgO entry mid dst h(proj1 M)De ltac:(lia)Header)as(width&Small& -> &Gh&Hmem).
destruct(returned_decl _ _ _ _ _ _ _ Next)as(p&endp&Add&R& ->).
cbn[loc eval OPT_MMAP set_var set_locals locals]in Add;rewrite !FLOOKUP_UPDATE in Add;change(Ya s(strlit "dst")dst)in D;rewrite D in Add;injection Add as<-.
rewrite(proj1 WORD_ADD_0)in R.
destruct(returned_decl _ _ _ _ _ _ _ R)as(zero&last& [= <-] &Tail& ->).
lazymatch type of Tail with evaluate(_,?st)=_=>set(first:=st)in*end.
assert(P:Ya first(strlit "p")(dst+n2w width)%w)by(unfold first,Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;reflexivity).
assert(Df:Ya first(strlit "dst")dst)by(unfold first,Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;exact D).
assert(Mf:mapped first)by exact(YI _ entry _ _ Header M).
assert(Pos:w2n(dst+n2w width)%w=w2n dst+width)by(apply Yo;lia).
destruct(YdA rows _ first last ret(YOe(fun _=>false) (fun _=>False)ltac:(intros;discriminate)rows NoReturn)Tail)as(u&Loop&End).
assert(Hf:FLOOKUP(globals first)(strlit "heap_ptr")=Some(ValWord top))by(change(FLOOKUP(globals mid)(strlit "heap_ptr")=Some(ValWord top));rewrite Gh;exact Hp).
destruct(Cursor first u base top _ Mf P ltac:(rewrite Pos;lia)Hf Limits Loop)as(q&Q&Bound&G&Keep).
assert(Du:Ya u(strlit "dst")dst)by(unfold Ya;rewrite(Ybf _ _ Fr _ _ _ Loop Logic.I);exact Df).
assert(Sub:eval u(Op asm.Sub[loc "p";loc "dst"])=Some(ValWord(q-dst)%w))by(cbn[eval loc OPT_MMAP];rewrite Q,Du;reflexivity).
destruct(Yml _ _ _ _ _ Sub End)as(-> & ->).
rewrite Pos in Bound;exists(w2n q-w2n dst);split;[lia|split;[lia|split]].
- rewrite<-(word_sub_w2n q dst)by(apply WORD_LS;lia);rewrite n2w_w2n;reflexivity.
- split;[exact(eq_trans G Gh)|intros addr H;change(memory u addr=memory s addr);rewrite Keep by exact H;apply Hmem;left;lia].
Qed.
Definition Ybgy {F} func a b:=forall(s t:state 64 F) (base top dst:word 64)ret,mapped s ->Ya s(strlit "dst")dst ->w2n base<=w2n dst<=a ->FLOOKUP(globals s)(strlit "heap_ptr")=Some(ValWord top) ->w2n base<=w2n top<=w2n Yy ->evaluate(func,s)=(Some(panSem.Return ret),t) ->exists bytes,1<=bytes/\w2n dst+bytes<=b/\ret=ValWord(n2w bytes) /\globals t=globals s/\ forall addr,w2n addr+8<=w2n base ->memory t addr=memory s addr.
Theorem Ybgz {F}:@Ybgy F Ybgo(heapEnd+73)(heapEnd+82).
Proof.
intros s t base top dst ret M D B Hp Range E.
eapply(Ybgx(Panop Mul[Const(n2w 33);loc "n"])Ybgr(heapEnd+82) (heapEnd+82)s t base top dst ret); [reflexivity|reflexivity|apply Ybgw,Ybgt;[reflexivity|apply Ybgs;vm_compute;discriminate||reflexivity]|vm_compute;reflexivity|exact M|exact D|lia|lia|exact Hp|exact Range|exact E].
Qed.
End QaD2.
Module QaD3.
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
Import QN QT QU Qdc QQ QZr QZq Qbb.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import Parameters SourceSemantics.
Import QJ Qaa QaZ QaD1 Qa7c QaD2.
Lemma Ybh0 {F} call tail a b c: @YRp F(Seq call cursor_advance)a b ->@YRp F tail b c -> @YRp F(Seq call(Seq cursor_advance tail))a c.
Proof.
intros H T s t base top p M P Pos Hp Range E;destruct(Ya2 _ _ _ _ E)as(u&Call&Rest).
destruct(Ya2 _ _ _ _ Rest)as(z&A&End).
assert(Pair:evaluate(Seq call cursor_advance,s)=(None,z))by(rewrite evaluate_eqn;cbn[evaluate_body];rewrite fix_clock_evaluate,Call;exact A).
destruct(H s z base top p M P Pos Hp Range Pair)as(q&Q&B&G&Keep).
destruct(T z t base top q(YI _ _ _ _ Pair M)Q ltac:(lia)ltac:(rewrite G;exact Hp)Range End)as(r&R&B' &G' &Keep').
exists r;split;[exact R|split;[lia|split;[congruence|intros addr Low;exact(eq_trans(Keep' addr Low)(Keep addr Low))]]].
Qed.
Lemma Ybh1 {F} e a:a+56<dimword 64 ->@YRp F(Seq(YbEv e)cursor_advance)a(a+33).
Proof.
intros Room s t base top p M P Pos Hp Range E;destruct(Ya2 _ _ _ _ E)as(u&Call&Step).
destruct(YbEw s u t base p top e(proj1 M)P Hp Range(proj1 Pos)ltac:(lia)Call Step)as(n&Small&Q&G&Keep).
exists(p+n2w n)%w;split;[exact Q|rewrite Yo by lia;split;[lia|auto]].
Qed.
Definition list_call f x y:=YPh f[loc "p";x;y].
Lemma Ybh2 {F} f x y arg1 arg2 func a b:FLOOKUP Yi f=Some([(strlit "dst",One);(arg1,One);(arg2,One)],(func,One)) ->arg1<>strlit "dst" ->arg2<>strlit "dst" ->b<dimword 64 ->@Ybgy F func a b -> @YRp F(Seq(list_call f x y)cursor_advance)a b.
Proof.
intros Fn K1 K2 Room Output s t base top p M P Pos Hp Range E;destruct(Ya2 _ _ _ _ E)as(u&Call&Advance).
destruct(YbF8 _ _ _ _ Call)as(vs&pc&ls&sh&val&z&Args&Look&Run& ->).
cbn[OPT_MMAP]in Args;change(eval s(loc "p")=Some(ValWord p))in P;rewrite P in Args.
destruct(eval s x)as[v|]in Args;[|discriminate Args];destruct(eval s y)as[w|]in Args;[injection Args as<-|discriminate Args].
unfold lookup_code in Look;rewrite(proj1 M),Fn in Look;destruct(_&&_)%bool in Look;[injection Look as<- <- <-|discriminate Look].
lazymatch type of Run with evaluate(_,?st)=_=>set(entry:=st)in*end.
assert(D:Ya entry(strlit "dst")p).
{ unfold entry,Ya;cbn[set_locals locals list.ZIP list.MAP List.map];rewrite FLOOKUP_FUPDATE_LIST;cbn;repeat match goal with|- context[if ?z then _ else _]=>destruct z;try congruence end;reflexivity. }
destruct(Output entry z base top p val M D Pos Hp Range Run)as(k&Lo&Hi& -> &G&Mem).
destruct(YbF9 _ _ _ _ k P Advance)as(Q&Gt&Mt).
exists(p+n2w k)%w;split;[exact Q|rewrite Yo by lia;split;[lia|split;[exact(eq_trans Gt G)|intros addr H;rewrite Mt;exact(Mem addr H)]]].
Qed.
Lemma Ybh3 {F} guard cmd a b:a<=b ->@YRp F cmd a b -> @YRp F(If guard cmd Skip)a b.
Proof.
intros Fit H s t base top p M P Pos Hp Range E;rewrite evaluate_eqn in E;cbn[evaluate_body]in E.
destruct(eval s guard)as[[[w]| |]|];try discriminate E;destruct(negb _);[exact(H s t base top p M P Pos Hp Range E)|].
rewrite evaluate_eqn in E;injection E as<-;exists p;repeat split;try assumption;try lia;auto.
Qed.
Import Qrl.
Definition Ybh4:=match Ybgm with Seq f _=>f|_=>Skip end.
Definition Ybh5:=match Ybgm with Seq _ rest=>rest|_=>Skip end.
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
Import QN QT QU Qdc QQ QZr QZq Qbb.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import Parameters SourceSemantics.
Import QaCx QJ Qaa QcG QaZ Qa7c QaD2 QaD3 QaCw QaCv Qnn QaB QbB QdL Qa2l Qax.
Definition Ybh6:=Yh guestFn_tx_put_authorizations.
Definition auth_row:=snd(YaVm guestFn_tx_put_authorizations).
Definition Ybh7:=While(Cmp asm.Lower(loc "i")(loc "n"))auth_row.
Lemma Ybh8 {F} e a:a+9<dimword 64 ->@YRp F(Y1p e)a(a+9).
Proof.
intros Room;apply Ybgw;intros s t p M P Fit E.
destruct(YbEp _ _ _ _(proj1 M)P ltac:(lia)E)as(k&B&Q&G&Mem).
exists(p+n2w k)%w;split;[exact Q|rewrite Yo by lia;split;[lia|split;[exact G|intros addr H;apply Mem;left;exact H]]].
Qed.
Lemma Ybh9 {F} call a b:@YbgV F call a b ->@YRp F(Seq call cursor_advance)a b.
Proof. intros Pair;apply Ybgw;intros s t p M P Fit E;destruct(Ya2 _ _ _ _ E)as(u&A&B);exact(Pair s u t p M P Fit A B). Qed.
Lemma YbhA {F} name sh e cmd a b:name<>strlit "p" ->@YRp F cmd a b ->@YRp F(Dec name sh e cmd)a b.
Proof.
intros K Cmd s t base top p M P Pos Hp Range E;destruct(YdW _ _ _ _ _ _ E)as(v&u&_&Body& ->).
set(entry:=set_var name v s)in*.
assert(Pe:Ya entry(strlit "p")p)by(unfold entry,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide _);congruence||exact P).
destruct(Cmd entry u base top p M Pe Pos Hp Range Body)as(q&Q&B&G&Keep).
exists q;split;[apply Ycy;assumption|auto].
Qed.
Lemma YbhB {F} name sh f es cmd a b:name<>strlit "p" ->reader_env YbER f=true -> @YRp F cmd a b ->@YRp F(DecCall name sh f es cmd)a b.
Proof.
intros K Read H s t base top p M P Pos Hp Range E;destruct(Yhp _ _ _ _ _ _ _ E)as(vs&body&ls&rt&val&z&u&_&L&Measure&Run& ->).
rewrite(proj1 M)in L;pose proof(YbEQ YbER YbES f Read _ _ _ _ L(set_locals ls(dec_clock s))z _(proj1 M)Measure)as Data.
set(entry:=set_var name val(set_locals(locals s)z))in*.
assert(Pe:Ya entry(strlit "p")p)by(unfold entry,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide _);congruence||exact P).
assert(Gz:globals z=globals s)by exact(f_equal snd Data).
destruct(H entry u base top p(YI _ _ _ _ Measure M)Pe Pos ltac:(change(FLOOKUP(globals z)(strlit "heap_ptr")=Some(ValWord top));rewrite Gz;exact Hp)Range Run)as(q&Q&B&G&Mem).
exists q;split;[apply Ycy;assumption|split;[exact B|split;[exact(eq_trans G Gz)|intros addr Low;exact(eq_trans(Mem addr Low)(f_equal(fun mg=>fst mg addr)Data))]]].
Qed.
Lemma YbhC {F} name e cap:name<>strlit "p" ->@YRp F(Assign Local name e)cap cap.
Proof.
intros K s t base top p M P Fit Hp Range E;destruct(YcZ _ _ _ _ E)as(v&_& ->).
exists p;split;[unfold Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide _);congruence||exact P|];repeat split;try lia;auto.
Qed.
Lemma YbhD {F}:@YRp F auth_row(heapEnd+115)(heapEnd+115).
Proof.
apply YbhA;[discriminate|apply YbhB;[discriminate|reflexivity|]].
eapply(Ybh0(YbgP _)_);[apply Ybh9,YbgX;vm_compute;reflexivity|].
eapply(Ybh0(YbEv _)_);[apply Ybh1;vm_compute;reflexivity|].
eapply(Ybh0(YbgI _ 20)_);[apply Ybh9,YbgY;vm_compute;reflexivity|].
do 2(eapply(Ybh0(YPh(strlit "rlp_encode_word")_)_);[apply Ybh8;vm_compute;reflexivity|]).
do 2(eapply(Ybh0(YbEv _)_);[apply Ybh1;vm_compute;reflexivity|]).
apply YbhC;discriminate.
Qed.
Lemma YbhE {F} g row cap:falls_through row=true ->@YRp F row cap cap ->@YRp F(While g row)cap cap.
Proof.
intros Falls Head s;remember(clock s)as fuel;revert s Heqfuel.
induction fuel as[fuel IH]using(well_founded_induction N.lt_wf_0);intros s ->t base top p M P Pos Hp Range E.
rewrite evaluate_eqn in E;cbn[evaluate_body]in E;destruct(eval s g)as[[[w]| |]|];try discriminate E;destruct(negb _).
2:{ injection E as<-;exists p;repeat split;try assumption;try lia;auto. }
destruct(clock s=?0)eqn:Clock;[discriminate E|apply N.eqb_neq in Clock];rewrite fix_clock_evaluate in E.
destruct(evaluate(row,dec_clock s))as[[r|]u]eqn:Body.
{ pose proof(YiD row Falls _ _ _ Body)as Ord;destruct r;discriminate E||contradiction. }
destruct(Head(dec_clock s)u base top p M P Pos Hp Range Body)as(q&Q&B&G&Mem).
pose proof(evaluate_clock _ _ _ _ Body)as Fuel;change(clock u<=clock s-1)in Fuel.
destruct(IH(clock u)ltac:(lia)u eq_refl t base top q(YI _ _ _ _ Body M)Q ltac:(lia)ltac:(rewrite G;exact Hp)Range E)as(out&Out&Bound&Gu&Keep).
exists out;split;[exact Out|split;[lia|split;[exact(eq_trans Gu G)|intros addr H;exact(eq_trans(Keep addr H)(Mem addr H))]]].
Qed.
Theorem YbhF {F}:@Ybgy F Ybh6(heapEnd+82)(heapEnd+115).
Proof.
intros s t base top dst ret M D Pos Hp Range Run.
destruct(Ybc _ _ _ _ _ _ _ _ Run)as(vs&body&ls&sh&v&z&u&_&L&Measure&Rest& ->).
rewrite(proj1 M)in L;pose proof(YbEQ YbER YbES(strlit "auth_list_payload_len")eq_refl _ _ _ _ L(set_locals ls(dec_clock s))z _(proj1 M)Measure)as Data.
lazymatch type of Rest with evaluate(_,?st)=_=>set(entry:=st)in*end.
assert(De:Ya entry(strlit "dst")dst)by(unfold entry,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact D).
assert(Gz:globals z=globals s)by exact(f_equal snd Data).
assert(He:FLOOKUP(globals entry)(strlit "heap_ptr")=Some(ValWord top))by(change(FLOOKUP(globals z)(strlit "heap_ptr")=Some(ValWord top));rewrite Gz;exact Hp).
destruct(Ybgx(loc "total")Ybh7(heapEnd+115)(heapEnd+115)entry u base top dst ret eq_refl eq_refl(YbhE _ auth_row _ eq_refl(@YbhD F))ltac:(vm_compute;reflexivity) (YI _ _ _ _ Measure M)De(proj1 Pos)ltac:(lia)He Range Rest)as(k&Small&Bound&R&G&Keep).
exists k;split;[exact Small|split;[exact Bound|split;[exact R|split;[exact(eq_trans G Gz)|intros addr H;exact(eq_trans(Keep addr H)(f_equal(fun mg=>fst mg addr)Data))]]]].
Qed.
Definition YbhG:=match Ybh5 with Seq field _=>field|_=>Skip end.
Definition YbhH:=match Ybh5 with Seq _ tail=>tail|_=>Skip end.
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
Import QN QT QU Qdc QZr QZq Qbb.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import Parameters SourceSemantics.
Import QJ Qaa QaD QaZ Qa7c QaD2 QaD3 QbB QdL Qa2l QaD4.
Definition YbhI:=match YbhH with Seq p _=>p|_=>Skip end.
Definition YbhJ:=match YbhH with Seq _ p=>p|_=>Skip end.
Definition YbhK:=match YbhJ with Seq p _=>p|_=>Skip end.
Definition YbhL:=match YbhJ with Seq _ p=>p|_=>Skip end.
Lemma YbhM {F}:@YRp F YbhI(heapEnd+115)(heapEnd+214).
Proof.
apply Ybh3;[lia|].
do 2(eapply(Ybh0(YbEv _)_);[apply Ybh1;vm_compute;reflexivity|]).
apply Ybh1;vm_compute;reflexivity.
Qed.
Definition YbhN:prog 64:=Seq(StoreByte(loc "p")(Const(n2w 128))) (Seq(StoreByte(increment(strlit "p")(n2w 1))(Const(n2w 128)))(Assign Local(strlit "p")(increment(strlit "p")(n2w 2)))).
Lemma YbhO {F} a:a+2<dimword 64 ->@YRp F YbhN a(a+2).
Proof.
intros Room s t base top p M P Pos Hp Range E;destruct(Ya2 _ _ _ _ E)as(u&A&Tail);destruct(Ya2 _ _ _ _ Tail)as(z&B&Adv).
destruct(YF5(loc "p")_ s u p(w2n p)1 P ltac:(lia)A)as(Lu&Gu&Mu).
assert(Pu:Ya u(strlit "p")p)by(unfold Ya;rewrite Lu;exact P).
pose proof(Ybg u _ _(n2w 1)Pu)as Ad.
assert(One:w2n(p+n2w 1)%w=w2n p+1)by(apply Yo;lia).
destruct(YF5 _ _ u z _(w2n p+1)1 Ad ltac:(rewrite One;lia)B)as(Lz&Gz&Mz).
assert(Pz:Ya z(strlit "p")p)by(unfold Ya;rewrite Lz;exact Pu).
destruct(YcZ _ _ _ _ Adv)as(v&V& ->);rewrite(Ybg _ _ _ _ Pz)in V;injection V as<-.
exists(p+n2w 2)%w;split;[unfold Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity|].
rewrite Yo by lia;split;[lia|split;[exact(eq_trans Gz Gu)|intros addr H;change(memory z addr=memory s addr);rewrite Mz by(left;lia);apply Mu;left;lia]].
Qed.
Lemma YbhP {F}:@YRp F YbhK(heapEnd+214)(heapEnd+225).
Proof.
apply Ybh3;[lia|].
eapply(Ybh0(YPh(strlit "rlp_encode_word")_)_);[apply Ybh8|apply YbhO];vm_compute;reflexivity.
Qed.
Import Qt7 Qrl.
Lemma YbhQ {F}:@YaXR F YbhK.
Proof.
intros s t v E;change(evaluate(If(Cmp asm.Equal(loc "mode")(Const(n2w 2)))(Seq(YPh(strlit "rlp_encode_word")[loc "p";loc "chain_id"])(Seq cursor_advance YbhN))Skip,s)=(Some(panSem.Return v),t))in E;rewrite evaluate_eqn in E;cbn[evaluate_body]in E;destruct(eval s _)as[[[w]| |]|];try discriminate E;destruct(negb _).
2:{ rewrite(evaluate_eqn Skip)in E;discriminate E. }
destruct(YaE(YPh(strlit "rlp_encode_word")[loc "p";loc "chain_id"])_ _ _ _ eq_refl E)as(u&_&Tail).
destruct(YaE cursor_advance _ _ _ _ eq_refl Tail)as(z&_&End).
pose proof(Ya3c YbhN z eq_refl)as Ordinary;rewrite End in Ordinary;exact Ordinary.
Qed.
End QaD5.
Module QaD6.
Import QaCs.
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
Import QN QT QU Qdc Qbb.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import Parameters SourceSemantics.
Import QJ Qaa QaZ QaCw Qnn QbB QdL Qa2l Qax QaD5 Qpo Qgn QaA Qa1 QaD Qrl Qt7.
Definition YbhR:prog 64:=If(Cmp asm.NotEqual(loc "t")(Const(n2w 0))) (Seq(Assign Local(strlit "start")(Op asm.Sub[loc "start";Const(n2w 1)]))(StoreByte(loc "start")(loc "t")))Skip.
Lemma YbhS {F} (s t:state 64 F) (base start:word 64):Ya s(strlit "start")start ->w2n base<w2n start ->evaluate(YbhR,s)=(None,t) ->globals t=globals s/\forall addr,w2n addr+8<=w2n base ->memory t addr=memory s addr.
Proof.
intros P Low E;unfold YbhR in E;rewrite evaluate_eqn in E;cbn[evaluate_body]in E.
destruct(eval s _)as[[[w]| |]|];try discriminate E;destruct(negb _).
2:{ rewrite(evaluate_eqn Skip)in E;injection E as<-;auto. }
destruct(Ya2 _ _ _ _ E)as(u&A&B);destruct(YcZ _ _ _ _ A)as(val&Sub& ->).
cbn[eval loc OPT_MMAP]in Sub;rewrite P in Sub;injection Sub as<-.
set(dst:=(start-n2w 1)%w).
assert(Pos:w2n dst=w2n start-1)by(unfold dst;rewrite word_sub_w2n;[reflexivity|apply WORD_LS;change(1<=w2n start);lia]).
lazymatch type of B with evaluate(_,?st)=_=>set(entry:=st)in*end.
assert(D:Ya entry(strlit "start")dst)by(unfold entry,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity).
destruct(YF5(loc "start")_ _ _ dst(w2n dst)1 D ltac:(lia)B)as(_&G&Mem).
split;[exact G|intros addr H;apply Mem;left;lia].
Qed.
Lemma YbhT {F}:@YaXR F YbhR.
Proof.
intros s t ret E;unfold YbhR in E;rewrite evaluate_eqn in E;cbn[evaluate_body]in E.
destruct(eval s _)as[[[w]| |]|];try discriminate E;destruct(negb _);[|rewrite(evaluate_eqn Skip)in E;discriminate E].
lazymatch type of E with evaluate(?cmd,_)=_=>pose proof(Ya3c cmd s eq_refl)as X end;rewrite E in X;exact X.
Qed.
Lemma YbhU {F} (s t:state 64 F) (base:word 64)ret:code s=Yi ->Ya s(strlit "body")(base+n2w 10)%w ->w2n base+20<dimword 64 ->evaluate(YbhL,s)=(Some(panSem.Return ret),t) -> (forall p,Ya s(strlit "p")p ->256<=w2n base ->w2n base+10<=w2n p<=heapEnd+225 ->YbgC base ret) /\ (globals t=globals s/\forall addr,w2n addr+8<=w2n base ->memory t addr=memory s addr).
Proof.
intros C B Fit E;destruct(returned_decl _ _ _ _ _ _ _ E)as(val&u&Sub&Run& ->).
destruct(Yxx _ _ _ _ Sub)as(len& ->).
set(s1:=set_var(strlit "payload_len")(ValWord len)s)in*.
destruct(Ybc _ _ _ _ _ _ _ _ Run)as(vs&pc&ls&rt&h&z&last&Args&Look&Measure&Next& ->).
cbn[OPT_MMAP eval]in Args;unfold s1 in Args;cbn[set_var set_locals locals]in Args;rewrite FLOOKUP_UPDATE in Args;injection Args as<-.
assert(Fn:FLOOKUP Yi(strlit "rlp_list_header_len")=Some([(strlit "payload_len",One)],(Yh guestFn_rlp_list_header_len,One)))by(vm_compute;reflexivity).
change(code s1)with(code s)in Look;rewrite C in Look.
pose proof(YbEQ YbER YbES(strlit "rlp_list_header_len")eq_refl _ _ _ _ Look(set_locals ls(dec_clock s1))z _ C Measure)as Data.
unfold lookup_code in Look;rewrite Fn in Look;destruct(_&&_)%bool in Look;[injection Look as<- <- <-|discriminate Look].
lazymatch type of Measure with evaluate(_,?st)=_=>set(entry:=st)in*end.
assert(L:Ya entry(strlit "payload_len")len)by(unfold entry,Ya;cbn[set_locals locals list.ZIP list.MAP List.map];rewrite FLOOKUP_FUPDATE_LIST;reflexivity).
destruct(YbFF entry z len h C L Measure)as(width&Small& ->).
destruct(returned_decl _ _ _ _ _ _ _ Next)as(start&final&V&Tail& ->).
unfold s1 in V;cbn[eval loc OPT_MMAP set_var set_locals locals]in V;rewrite !FLOOKUP_UPDATE in V;rewrite B in V;injection V as<-.
set(dst:=(base+n2w 10-n2w width)%w).
assert(B10:w2n(base+n2w 10)%w=w2n base+10)by(apply Yo;lia).
assert(W:w2n(n2w width:word 64)=width)by(rewrite w2n_n2w,N.mod_small;[reflexivity|lia]).
assert(Pos:w2n dst=w2n base+10-width)by(unfold dst;rewrite word_sub_w2n;[rewrite B10,W;reflexivity|apply WORD_LS;rewrite B10,W;lia]).
lazymatch type of Tail with evaluate(_,?st)=_=>set(at_start:=st)in*end.
assert(S:Ya at_start(strlit "start")dst)by(unfold at_start,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity).
destruct(YaE(Call(Some(None,None))(strlit "rlp_encode_list_header")[loc "start";loc "payload_len"])_ _ _ _ eq_refl Tail)as(a&Call&After).
destruct(YbM _ _ _ _ _ Call Logic.I)as(args&hd&hs&sh&rv&done_&A&Look&Header&_& ->).
cbn[OPT_MMAP loc eval]in A;rewrite S in A;destruct(FLOOKUP(locals at_start)(strlit "payload_len"))as[v|]in A;[injection A as<-|discriminate A].
assert(Ca:code at_start=Yi)by exact(eq_trans(evaluate_code_invariant _ _ _ _ Measure)C).
assert(Fh:FLOOKUP Yi(strlit "rlp_encode_list_header")=Some([(strlit "dst",One);(strlit "payload_len",One)],(Yh guestFn_rlp_encode_list_header,One)))by(vm_compute;reflexivity).
unfold lookup_code in Look;rewrite Ca,Fh in Look;destruct(_&&_)%bool in Look;[injection Look as<- <- <-|discriminate Look].
lazymatch type of Header with evaluate(_,?st)=_=>set(he:=st)in*end.
assert(D:Ya he(strlit "dst")dst)by(unfold he,Ya;cbn[set_locals locals list.ZIP list.MAP List.map];rewrite FLOOKUP_FUPDATE_LIST;reflexivity).
destruct(YbgO he done_ dst rv Ca D ltac:(lia)Header)as(k&_&_&Gh&Mem).
destruct(YdA YbhR _ _ _ _ YbhT After)as(post&Tag&End).
destruct(YbhS(set_locals(locals at_start)done_)post base dst S ltac:(lia)Tag)as(Gt&Keep).
split.
{ intros p P Floor PosP.
assert(Ps:Ya at_start(strlit "p")p).
{ unfold at_start,s1,Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;exact P. }
destruct(YbgD(set_locals(locals at_start)done_)post dst p S Ps Tag)as(Ppost& [AtDst|AtPrevious]).
- apply(YbgE post _ base dst p ret AtDst Ppost Floor ltac:(lia)PosP End).
- assert(Previous:w2n(dst-n2w 1)%w=w2n dst-1)by(rewrite word_sub_w2n;[reflexivity|apply WORD_LS;change(1<=w2n dst);lia]).
apply(YbgE post _ base(dst-n2w 1)%w p ret AtPrevious Ppost Floor ltac:(lia)PosP End). }
rewrite evaluate_eqn in End;cbn[evaluate_body]in End;destruct(eval post _)as[res|]in End;[|discriminate End];destruct(_<=? _)in End;[injection End as _<-|discriminate End].
split;[exact(eq_trans Gt(eq_trans Gh(f_equal snd Data)))|intros addr Low].
change(memory post addr=memory s addr);rewrite Keep by exact Low.
assert(Safe:w2n addr+8<=w2n dst)by lia;exact(eq_trans(Mem addr(or_introl Safe))(f_equal(fun mg=>fst mg addr)Data)).
Qed.
End QaD6.
Module QaD7.
Import QaCs.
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
Import QN QT QU Qdc QQ QZr QZq Qbb.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import Parameters SourceSemantics.
Import QaD0 QJ QcG QaZ QaD1 Qa7c QaD2 Qad QaO QaD3 QdL Qa2l QaD4 QaD5 Qgn QaA Qrl Qef QaD6.
Definition YbhV {F} cmd cap:=forall(s t:state 64 F) (base top p:word 64)ret,mapped s ->Ya s(strlit "body")(base+n2w 10)%w ->Ya s(strlit "p")p ->w2n base<=w2n p<=cap ->FLOOKUP(globals s)(strlit "heap_ptr")=Some(ValWord top) ->w2n base<=w2n top<=w2n Yy ->evaluate(cmd,s)=(Some(panSem.Return ret),t) -> (256<=w2n base ->w2n base+10<=w2n p ->YbgC base ret) /\ globals t=globals s/\forall addr,w2n addr+8<=w2n base ->memory t addr=memory s addr.
Lemma YbhW {F} head tail a b:@YaXR F head ->(forall(s t:state 64 F),evaluate(head,s)=(None,t) ->FLOOKUP(locals t)(strlit "body")=FLOOKUP(locals s)(strlit "body")) -> @YRp F head a b ->@YbhV F tail b ->@YbhV F(Seq head tail)a.
Proof.
intros No Fr Head Tail s t base top p ret M Body P Pos Hp Range E;destruct(YdA _ _ _ _ _ No E)as(u&H&End).
destruct(Head s u base top p M P Pos Hp Range H)as(q&Q&B&G&Mem).
assert(Bu:Ya u(strlit "body")(base+n2w 10)%w)by(unfold Ya;rewrite(Fr _ _ H);exact Body).
destruct(Tail u t base top q ret(YI _ _ _ _ H M)Bu Q ltac:(lia)ltac:(rewrite G;exact Hp)Range End)as(Value&Gt&K).
split;[intros Lo Start;apply Value;lia|].
split;[congruence|intros addr H';exact(eq_trans(K addr H')(Mem addr H'))].
Qed.
Lemma YbhX {F} head tail a b:@YaXR F head ->framed(strlit "body")head=true -> @YRp F head a b ->@YbhV F tail b ->@YbhV F(Seq head tail)a.
Proof. intros No Fr;apply YbhW;[exact No|intros s t E;exact(Ybf _ _ Fr _ _ _ E Logic.I)]. Qed.
Lemma YbhY {F} head tail a b:falls_through head=true ->framed(strlit "body")head=true -> @YRp F head a b ->@YbhV F tail b ->@YbhV F(Seq head tail)a.
Proof. intros Fh;apply YbhX;intros s t v E;exact(YiD _ Fh _ _ _ E). Qed.
Lemma YbhZ {F} p q r(s:state 64 F):evaluate(Seq p(Seq q r),s)=evaluate(Seq(Seq p q)r,s).
Proof.
rewrite(evaluate_eqn(Seq p _)),(evaluate_eqn(Seq(Seq p q)r));cbn[evaluate_body];rewrite !fix_clock_evaluate,(evaluate_eqn(Seq p q));cbn[evaluate_body];rewrite fix_clock_evaluate.
destruct(evaluate(p,s))as[[v|]u];[reflexivity|rewrite(evaluate_eqn(Seq q r));cbn[evaluate_body];rewrite fix_clock_evaluate;reflexivity].
Qed.
Lemma Ybha {F} call tail a b:falls_through call=true ->framed(strlit "body")call=true -> @YRp F(Seq call cursor_advance)a b ->@YbhV F tail b ->@YbhV F(Seq call(Seq cursor_advance tail))a.
Proof.
intros Fall Fr H T s t base top p ret M B P Pos Hp Range E;rewrite YbhZ in E.
eapply(YbhY(Seq call cursor_advance)tail a b);[cbn[falls_through];rewrite Fall;reflexivity|cbn[framed];rewrite Fr;reflexivity|exact H|exact T|exact M|exact B|exact P|exact Pos|exact Hp|exact Range|exact E].
Qed.
Lemma Ybhb {F} (s t:state 64 F):evaluate(YbhK,s)=(None,t) ->FLOOKUP(locals t)(strlit "body")=FLOOKUP(locals s)(strlit "body").
Proof.
intro E;change(evaluate(If(Cmp asm.Equal(loc "mode")(Const(n2w 2)))(Seq(YPh(strlit "rlp_encode_word")[loc "p";loc "chain_id"])(Seq cursor_advance YbhN))Skip,s)=(None,t))in E.
rewrite evaluate_eqn in E;cbn[evaluate_body]in E;destruct(eval s _)as[[[v]| |]|];try discriminate E;destruct(negb _).
2:{ rewrite(evaluate_eqn Skip)in E;injection E as<-;reflexivity. }
destruct(Ya2 _ _ _ _ E)as(a&Call&R);destruct(Ya2 _ _ _ _ R)as(b&Adv&Empty).
destruct(Ya2 _ _ _ _ Empty)as(c&Byte&Last);destruct(Ya2 _ _ _ _ Last)as(d&Byte2&Inc).
rewrite(Ybf(strlit "body") (Assign Local(strlit "p")(increment(strlit "p")(n2w 2)))eq_refl _ _ _ Inc Logic.I), (Yb9V _ _ _ _ Byte2),(Yb9V _ _ _ _ Byte),(Ybf(strlit "body")cursor_advance eq_refl _ _ _ Adv Logic.I).
exact(Ybf(strlit "body") (YPh(strlit "rlp_encode_word")[loc "p";loc "chain_id"])eq_refl _ _ _ Call Logic.I).
Qed.
Lemma Ybhc {F}:@YbhV F Ybgh(heapEnd+31).
Proof.
apply(YbhY Ybgl _ _(heapEnd+40));[reflexivity|reflexivity|apply Ybgw,Ybgj;[lia|apply Ybgn]|].
apply(YbhY Ybh4 _ _(heapEnd+82));[reflexivity|reflexivity| |].
- apply Ybh3;[lia|];eapply(Ybh0(YbEv _)_);[apply Ybh1;vm_compute;reflexivity|].
apply(Ybh2 _ _ _(strlit "buf")(strlit "n")Ybgo);[vm_compute;reflexivity|discriminate|discriminate|vm_compute;reflexivity|apply Ybgz].
- apply(YbhY YbhG _ _(heapEnd+115));[reflexivity|reflexivity| |].
+apply Ybh3;[lia|];apply(Ybh2 _ _ _(strlit "recs")(strlit "n")Ybh6); [vm_compute;reflexivity|discriminate|discriminate|vm_compute;reflexivity|apply YbhF].
+apply(YbhY YbhI _ _(heapEnd+214));[reflexivity|reflexivity|apply YbhM|].
apply(YbhW YbhK _ _(heapEnd+225));[apply YbhQ|apply Ybhb|apply YbhP|].
intros s t base top p ret M B P Pos Hp Range E.
assert(Fit:w2n base+20<dimword 64)by(assert(w2n Yy+20<dimword 64)by(vm_compute;reflexivity);lia).
destruct(YbhU s t base ret(proj1 M)B Fit E)as[Result Frame].
split;[intros Low Start;apply(Result p P Low);lia|exact Frame].
Qed.
End QaD7.
Module QaD8.
Import Base.
Import string.
Import words alignment.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Parameters.
Import QN QJ Qar QkU QAr Qoz QaCo QAE.
Open Scope N_scope.
Local Opaque evaluate.
Theorem Ybhd {F} (root:prog 64) (start s v u:state 64 F)a b tail tag:YbfP a b=Some tag ->code s=Yi ->YZ s ->reached root start(Seq a(Seq b tail))s -> (forall scratch frame,eval s(Yb5t tag)=Some(ValWord scratch) ->eval s(Yb5u tag)=Some(ValWord frame) ->w2n scratch<=scratchEnd/\ aligned 3 scratch/\ YY0 scratch frame) ->evaluate(a,s)=(None,v) ->evaluate(b,v)=(None,u) ->reached root start tail u/\YZ u.
Proof.
intros Match Code Arenas Site Marks First Second.
split.
- eapply reached_child;[eapply reached_child;[exact Site|exact(seq_right_run _ _ _ _ First)]|exact(seq_right_run _ _ _ _ Second)].
- apply(YbfM tag s u Code Arenas Marks).
rewrite<-(YbfQ a b tag Match);rewrite evaluate_eqn;cbn[evaluate_body];rewrite fix_clock_evaluate,First;exact Second.
Qed.
Lemma Ybhe {F} root(start s:state 64 F)a b tail tag:YbfP a b=Some tag ->reached root start(Seq a(Seq b tail))s ->reached root start(Y4E(strlit "scratch_release") (Yb5t tag))s.
Proof.
intros Match Site.
pose proof(YbfQ a b tag Match)as Eq;unfold YbfL in Eq;injection Eq as A _.
rewrite<-A;eapply reached_child;[exact Site|apply seq_left_run].
Qed.
End QaD8.
Module QaD9.
Import Base Classical.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Parameters.
Import QN QAr Qoz.
Open Scope N_scope.
Local Opaque evaluate.
Import extra.
Import Qch Qbw.
Lemma Ybhf {F} f key arg(s t:state 64 F)r:Yb5q f key ->code s=Yi ->evaluate(Y4E f arg,s)=(r,t) ->Yb2b r ->r=None.
Proof.
intros Decl Code Run Resumes.
unfold Y4E in Run;rewrite evaluate_eqn in Run;cbn[evaluate_body]in Run.
destruct(OPT_MMAP _ _)as[values|]eqn:Args;[|injection Run as<- _;contradiction].
destruct(lookup_code _ _ _)as[[body[ls sh]]|]eqn:L;[|injection Run as<- _;contradiction].
destruct(clock s=?0)eqn:Clock;[injection Run as<- _;contradiction|].
rewrite fix_clock_evaluate in Run.
rewrite Code in L;destruct(Yeb _ _ _ _ _ _ _ _ Decl L)as(mark&_&W& ->).
destruct(evaluate(Yb5n key,_))as[[result|]u]eqn:Body.
- rewrite(evaluate_eqn(Yb5n key))in Body;cbn[Yb5n evaluate_body]in Body;rewrite fix_clock_evaluate in Body.
rewrite(evaluate_eqn(Assign _ _ _))in Body;cbn[evaluate_body eval]in Body.
change(FLOOKUP(locals(set_locals ls(dec_clock s)))(strlit "m")=Some(ValWord mark))in W;rewrite W in Body.
destruct(is_valid_value _ _ _ _).
+rewrite evaluate_eqn in Body;cbn[evaluate_body eval]in Body;destruct(_<=?_)in Body;injection Body as<- _;cbn[shape_of]in Run;repeat(destruct(negb _)in Run);injection Run as<- _;try contradiction;reflexivity.
+injection Body as<- _;injection Run as<- _;contradiction.
- injection Run as<- _;contradiction.
Qed.
End QaD9.
Module QaDA.
Import Base.
Import panLang.
Import panSem panProps.
Import QN Qch QAr QaCo QaD9.
Local Opaque evaluate.
Lemma Ybhg {F} tag(s t:state 64 F)r:code s=Yi ->evaluate(YbfL tag,s)=(r,t) ->Yb2b r ->r=None.
Proof.
intros Code Run Resume.
unfold YbfL in Run.
rewrite evaluate_eqn in Run;cbn[evaluate_body]in Run;rewrite fix_clock_evaluate in Run.
destruct(evaluate(Y4E _ _,s))as[[first|]u]eqn:A.
- injection Run as<- <-;discriminate(Ybhf _ _ _ _ _ _ scratch_release_decl Code A Resume).
- exact(Ybhf _ _ _ _ _ _ frame_release_decl(eq_trans(evaluate_code_invariant _ _ _ _ A)Code)Run Resume).
Qed.
End QaDA.
Module QaDB.
Import Base.
Import words alignment.
Import panLang.
Import panSem panProps.
Import Parameters.
Import QN QJ Qvw Ql7 QkU Qoz QaCo QAE QaDA.
Open Scope N_scope.
Local Opaque evaluate.
Lemma Ybhh {F} (s:state 64 F)a b tag lower:YbfP a b=Some tag ->code s=Yi -> (forall scratch frame,eval s(Yb5t tag)=Some(ValWord scratch) ->eval s(Yb5u tag)=Some(ValWord frame) ->w2n scratch<=scratchEnd/\ aligned 3 scratch/\ YY0 scratch frame) ->YZP YbLo lower(Seq a b)s.
Proof.
intros Tag Code Words r t Run Resume _ Range.
rewrite(YbfQ _ _ _ Tag)in Run.
pose proof(Ybhg _ _ _ _ Code Run Resume)as ->.
exact(YbfM _ _ _ Code Range Words Run).
Qed.
End QaDB.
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
Import QN QJ Qaf QbA ProtectedGlobal.
Import string.
Open Scope N_scope.
Import Qag.
Import Parameters.
Import Qvw Qaq Qq4 Qa97 Qar Qbw Qv2 Ql7 QkC QiP.
Local Opaque Yi guestAst evaluate.
Import alignment.
Import QzD QAE QaCq QaCo QaD8 QaDB QAr Qoz QaDA QaD7 QkU.
Definition YB {F} root(start:state 64 F)lower:=forall p s f args b ls sh,complete_pairs p=true ->reached root start p s ->YN p f args ->QJ.entry_call s f args b ls sh ->lower<=clock s ->YZ s ->Yazm f(set_locals ls(dec_clock s)).
Definition YA {F} root(start:state 64 F)lower:=forall tag s scratch frame,reached root start(Y4E(strlit "scratch_release") (Yb5t tag))s ->lower<=clock s ->eval s(Yb5t tag)=Some(ValWord scratch) ->eval s(Yb5u tag)=Some(ValWord frame) ->w2n scratch<=scratchEnd/\ aligned 3 scratch/\ YY0 scratch frame.
Section Post.
Context {F:Type} (root:prog 64) (start:state 64 F).
Variable lower:N.
Hypothesis Code:code start=Yi.
Hypothesis Base:base_addr start=n2w sourceBase.
Hypothesis Release:YB root start lower.
Lemma Ybhi p s q u:complete_pairs p=true ->reached root start p s ->YbLq p s q u ->YZP YbLo lower q u.
Proof.
intros Complete Site(f&args&ls&sh&In&Here&Enter& ->)r t E Ok Low Arena.
pose proof(YJ _ _ Code _ _ Site)as C;destruct Enter as(vs&A&L&Time);pose proof L as Lookup;rewrite C in Lookup.
pose proof Lookup as Raw;unfold lookup_code in Raw;destruct(FLOOKUP Yi f)as[[ps[body rt]]|]eqn:D;[|discriminate].
destruct(_&&_)%bool in Raw;[injection Raw as<- _ _|discriminate].
pose proof checked_writer_exits as X;apply forallb_forall with(x:=f)in X;[|exact In];unfold YbLr in X;rewrite D in X.
pose proof(Yb2q _ false X _ _ _ E)as Exit.
pose proof(evaluate_clock _ _ _ _ E)as TimeAfter;change(clock t<=clock s-1)in TimeAfter.
refine(YbLi f vs body ls sh(dec_clock s)t r In Lookup C(eq_trans(YQX _ _ _ _ Site)Base)Arena(Release p s f args body ls sh Complete Site Here(ex_intro _ vs(conj A(conj L Time)))ltac:(lia)Arena)E _).
destruct r as[[| | | |v|tag val|ev]|];try contradiction;try discriminate Exit;exact I.
Qed.
Hypothesis PairWords:YA root start lower.
Theorem Ybhj x:reached root start(fst x)(snd x) ->Yq8(fst x) ->complete_pairs(fst x)=true ->YZP YbLo lower(fst x)(snd x).
Proof.
induction x as[[p s]IH]using(well_founded_induction eval_lt_wf);cbn[fst snd].
intros Site Normal Complete;pose proof(YJ _ _ Code _ _ Site)as C.
destruct(classical_dec(pair_prefix p))as[Pair|Unpaired].
- destruct Pair as[a b tag Match|a b tail tag Match].
+intros r t Run Ok Low Range.
assert(Time:lower<=clock s)by(pose proof(evaluate_clock _ _ _ _ Run);lia).
assert(At:reached root start(Y4E(strlit "scratch_release")(Yb5t tag))s).
{ pose proof(YbfQ _ _ _ Match)as Eq;unfold YbfL in Eq;injection Eq as A _.
rewrite<-A;eapply reached_child;[exact Site|apply seq_left_run]. }
exact(Ybhh s a b tag lower Match C(fun scratch frame=>PairWords tag s scratch frame At Time)r t Run Ok Low Range).
+intros r t Run Ok Low Range.
assert(Time:lower<=clock s)by(pose proof(evaluate_clock _ _ _ _ Run);lia).
pose proof(Ybhe _ _ _ _ _ _ _ Match Site)as At.
rewrite YbhZ in Run;rewrite evaluate_eqn in Run;cbn[evaluate_body]in Run;rewrite fix_clock_evaluate in Run.
pose proof(YbfQ a b tag Match)as Forms.
destruct(evaluate(Seq a b,s))as[[err|]u]eqn:Both.
*injection Run as<- <-;rewrite Forms in Both;discriminate(Ybhg _ _ _ _ C Both Ok).
*rewrite evaluate_eqn in Both;cbn[evaluate_body]in Both;rewrite fix_clock_evaluate in Both.
destruct(evaluate(a,s))as[[err|]v]eqn:A;[discriminate|].
destruct(Ybhd _ _ _ _ _ _ _ _ _ Match C Range Site(fun scratch frame=>PairWords tag s scratch frame At Time)A Both)as[R Arenas].
assert(Decreases:eval_lt(tail,u)(Seq a(Seq b tail),s)).
{ pose proof(YOh _ _ _ _(seq_right_run a(Seq b tail)s v A)).
pose proof(YOh _ _ _ _(seq_right_run b tail v u Both)).
unfold eval_lt in*;cbn[fst snd]in*;lia. }
assert(Safe:Yq8 tail).
{ intros k In;specialize(Normal k In);cbn[keeps_key]in Normal;apply Bool.andb_true_iff in Normal as[_ N];apply Bool.andb_true_iff in N;tauto. }
cbn[complete_pairs]in Complete;rewrite Match in Complete.
exact(IH(tail,u)Decreases R Safe Complete r t Run Ok Low Arenas).
- apply(YbLg YJJ YbLo YbLp lower p s C Normal).
intros q u Edge;destruct(YbLt p s q u Edge C Normal)as[Safe|W].
+exact(IH(q,u)(YOh _ _ _ _ Edge)(reached_child _ _ _ _ _ _ Site Edge)Safe(YbfT _ _ _ _ C Complete Unpaired Edge)).
+exact(Ybhi _ _ _ _ Complete Site W).
Qed.
End Post.
End Qai.
Module QaDC.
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
Import Parameters.
Import QaJ Qvw Qar Ql7 QkC QiP.
Local Opaque Yi guestAst evaluate.
Import alignment.
Import QzD QAE QaCq Qoz.
Import Qai.
Section Child.
Context {F:Type}(root:prog 64)(start:state 64 F)(lower:N).
Hypothesis Code:code start=Yi.
Hypothesis Base:base_addr start=n2w sourceBase.
Hypothesis Standalone:YB root start lower.
Hypothesis Saved:YA root start lower.
Lemma Ybhk p s q u:reached root start p s ->Yq8 p ->complete_pairs p=true ->~pair_prefix p ->child_run p s q u ->YZP YbLo lower q u.
Proof.
intros Site Safe Complete Ordinary Edge.
pose proof(YJ _ _ Code _ _ Site)as C.
destruct(YbLt p s q u Edge C Safe)as[Child|Writer].
- exact(Ybhj root start lower Code Base Standalone Saved(q,u) (reached_child _ _ _ _ _ _ Site Edge)Child(YbfT _ _ _ _ C Complete Ordinary Edge)).
- exact(Ybhi root start lower Code Base Standalone _ _ _ _ Complete Site Writer).
Qed.
Lemma Ybhl p s q u:reached root start p s ->Yq8 p ->complete_pairs p=true ->~pair_prefix p -> (lower<=clock s ->YZ s) ->child_run p s q u ->lower<=clock u ->YZ u.
Proof.
intros Site Pure Checked Ordinary Range Edge Low.
specialize(Range(N.le_trans _ _ _ Low(YBD _ _ _ _ Edge))).
destruct Edge;try exact Range.
- exact(Ybhk _ _ _ _ Site Pure Checked Ordinary(seq_left_run _ _ _)_ _ H I Low Range).
- exact(Ybhk _ _ _ _ Site Pure Checked Ordinary(while_body_run _ _ _ _ H H0 H1)_ _ H2 ltac:(destruct H3 as[->| ->];exact I)Low Range).
- exact(Ybhk _ _ _ _ Site Pure Checked Ordinary(called_run _ _ _ _ _ _ _ H)_ _ H0 I Low Range).
- exact(Ybhk _ _ _ _ Site Pure Checked Ordinary(bound_run _ _ _ _ _ _ _ _ _ H)_ _ H0 I Low Range).
Qed.
End Child.
End QaDC.
Module QBy.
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
Import Qag.
Import Parameters.
Import Qar Ql7 QkC QiP Qav.
Local Opaque Yi guestAst evaluate.
Import alignment.
Import QzD QAE QaCq QaCo Qoz.
Import Qai.
Import QaDC QbF.
Section PairedObserver.
Context {F:Type}(root:prog 64)(start:state 64 F)(lower:N).
Variable observer:prog 64->bool.
Hypothesis Closed:forallb(YaF observer YmW)(functions guestAst)=true.
Hypothesis Code:code start=Yi.
Hypothesis Base:base_addr start=n2w sourceBase.
Hypothesis Standalone:YB root start lower.
Hypothesis Saved:YA root start lower.
Hypothesis FrameCall:forall tag,observer(YbfV tag)=false.
Hypothesis FrameSeq:forall tag tail,observer(Seq(YbfV tag)tail)=false.
Let Good(s:state 64 F):=lower<=clock s ->YZ s.
Let Outside p:=excludes_site observer YmW p=true.
Inductive arena_path_state:prog 64->state 64 F->Prop:= |arena_ordinary p s:Yq8 p ->complete_pairs p=true ->Good s ->arena_path_state p s|arena_excluded p s:Outside p ->arena_path_state p s|arena_scratch tag s:Good s ->arena_path_state(YbfU tag)s|arena_frame tag s:arena_path_state(YbfV tag)s|arena_between tag tail before s:reached root start(YbfU tag)before ->evaluate(YbfU tag,before)=(None,s) ->Good before ->Yq8 tail ->complete_pairs tail=true ->arena_path_state(Seq(YbfV tag)tail)s.
Lemma Ybhm tag(s u:state 64 F)q:code s=Yi -> (child_run(YbfU tag)s q u \/child_run(YbfV tag)s q u) ->Outside q.
Proof.
intros C[A|B].
- destruct(YbfX _ _ _ _ _ A)as(ls&sh&Enter).
exact(YeP observer YmW Closed _ _ _ _ _ _ C Enter eq_refl).
- destruct(YbfX _ _ _ _ _ B)as(ls&sh&Enter).
exact(YeP observer YmW Closed _ _ _ _ _ _ C Enter eq_refl).
Qed.
Lemma Ybhn p s q u:reached root start p s ->arena_path_state p s ->child_run p s q u ->arena_path_state q u.
Proof.
intros At Track Step;pose proof(YJ _ _ Code _ _ At)as C.
destruct Track as[p s Safe Complete Range|p s X|tag s Range|tag s|tag tail before s Scratch First Range Safe Complete].
- destruct(classical_dec(pair_prefix p))as[Pair|Ordinary].
+destruct(YbfW _ Pair)as(tag& [->|(tail& ->)]).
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
++cbn[complete_pairs]in Complete;rewrite YbfY in Complete;exact Complete.
+destruct(YbLt p s q u Step C Safe)as[Child|Writer].
*refine(arena_ordinary q u Child(YbfT _ _ _ _ C Complete Ordinary Step)_).
exact(Ybhl root start lower Code Base Standalone Saved p s q u At Safe Complete Ordinary Range Step).
*destruct Writer as(f&args&ls&sh&W&_&Enter&_).
apply arena_excluded;exact(YeP observer YmW Closed _ _ _ _ _ _ C Enter(YbLv f W)).
- apply arena_excluded;exact(YAN observer YmW Closed _ _ _ _ C Step X).
- apply arena_excluded;apply(Ybhm tag s u q C);auto.
- apply arena_excluded;apply(Ybhm tag s u q C);auto.
- destruct(seq_child_cases _ _ _ _ _ Step)as[[-> ->]|[->Second]].
+apply arena_frame.
+apply(arena_ordinary tail u Safe Complete).
intros Low.
assert(Le:lower<=clock before).
{ pose proof(evaluate_clock _ _ _ _ First);pose proof(evaluate_clock _ _ _ _ Second);lia. }
apply(YbfM tag before u(YJ _ _ Code _ _ Scratch) (Range Le)).
*intros a b A B;exact(Saved tag before a b Scratch Le A B).
*unfold YbfL;rewrite evaluate_eqn;cbn[evaluate_body];rewrite fix_clock_evaluate;unfold YbfU in First;rewrite First;exact Second.
Qed.
Theorem Ybho:Yq8 root ->complete_pairs root=true ->YZ start ->forall p s,reached root start p s ->observer p=true ->lower<=clock s ->YZ s.
Proof.
intros Safe Complete Init p s Path Mark Low.
assert(Track:arena_path_state p s).
{ clear Mark Low;induction Path;[exact(arena_ordinary root start Safe Complete(fun _=>Init))|eapply Ybhn;eassumption]. }
destruct Track as[p s _ _ V|p s X|tag s V|tag s|tag tail before s _ _ _ _ _];try exact(V Low).
- pose proof(YaU observer YmW Closed p s p s(YJ _ _ Code _ _ Path)X(reached_root _ _));congruence.
- rewrite FrameCall in Mark;discriminate.
- rewrite FrameSeq in Mark;discriminate.
Qed.
End PairedObserver.
End QBy.
Module QBX.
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
Import Qao Qbb Qa6 Qgb.
Import Parameters.
Local Opaque Yi.
Local Opaque Yi.
Import ProtectedGlobal.
Import QaM Qar QvB Qav QkC Ql7 QiP QBW Qtb QzD QfT.
Import FrameIterationWork Qa4.
Section Observed.
Variable observer:prog 64->bool.
Hypothesis Excluded:forallb(YaF observer YmW)(functions guestAst)=true.
Context {F:Type}(root:prog 64)(start:state 64 F)(lower:N).
Hypothesis Code:code start=Yi.
Hypothesis Base:base_addr start=n2w sourceBase.
Hypothesis Releases:YbLx root start lower.
Let Valid p(s:state 64 F):=Yq8 p/\(lower<=clock s ->YZ s).
Let Closed p:=excludes_site observer YmW p=true.
End Observed.
Definition Ybhp(p:prog 64):=match p with While(Cmp _(Var Local k)_)_=>bool_decide(k=strlit "go")|_=>false end.
Example frame_loop_observed:Ybhp Yb9=true. Proof. reflexivity. Qed.
Example frame_observer_writers:forallb(YaF Ybhp YmW)(functions guestAst)=true.
Proof. vm_compute;reflexivity. Qed.
Example init_excludes_frame:forallb(YaF Ybhp YjX)(functions guestAst)=true.
Proof. vm_compute;reflexivity. Qed.
Local Opaque guestAst Yi evaluate.
End QBX.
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
Import QN QT.
Open Scope N_scope.
Import QU QaM QJ.
Local Opaque evaluate Yi.
Import QQ.
Import Parameters SourceSemantics.
Import ProtectedGlobal.
Import Q7Z QWD Qa6 Qgn QfR QtJ QbL QbY Qbb Qrl Qa7t.
Lemma Ybhq {F} (s t:state 64 F)dst len ret:mapped s ->Ya s(strlit "dst")dst ->Ya s(strlit "n")len ->evaluate(Yh guestFn_memcpy,s)=(Some(panSem.Return ret),t) ->w2n len<=heapEnd+31.
Proof.
intros M D Nn E;assert(B:YX9 dst<dimword 64).
{ unfold YX9;apply N.max_lub_lt;[apply w2n_lt|vm_compute;reflexivity]. }
pose proof(YbHQ s t dst len ret M D Nn B E);unfold YX9 in*;lia.
Qed.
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
Import Parameters.
Import Qax QaA QaD Qh4 QaDD QN QU Qrl Qmc QQ QaY QT.
Open Scope N_scope.
Local Opaque evaluate Yi.
Lemma Ybhr {F} (s t:state 64 F)dst src size len:mapped s ->eval s size=Some(ValWord len) ->evaluate(copy_call dst src size,s)=(None,t) ->w2n len<=heapEnd+31.
Proof.
intros M Len E;destruct(YbM _ _ _ _ _ E Logic.I)as(vs&pc&ls&sh&val&z&Args&Look&Call&_& ->).
change(OPT_MMAP(eval s)[dst;src;size]=Some vs)in Args.
cbn[OPT_MMAP]in Args;destruct(eval s dst)as[av|];[|discriminate Args];destruct(eval s src)as[sv|];[|discriminate Args];rewrite Len in Args;injection Args as<-.
assert(Fn:FLOOKUP Yi(strlit "memcpy")=Some([(strlit "dst",One);(strlit "src",One);(strlit "n",One)],(Yh guestFn_memcpy,One)))by(vm_compute;reflexivity).
unfold lookup_code in Look;rewrite(proj1 M),Fn in Look;destruct(_&&_)%bool eqn:Valid;[injection Look as<- <- <-|discriminate Look].
apply Bool.andb_true_iff in Valid as[_ Shape];apply bool_decide_spec in Shape.
assert(Sh:shape_of av=One)by(inversion Shape;subst;cbn in*;auto).
destruct av as[[dw]| |];try discriminate Sh.
lazymatch type of Call with evaluate(_,?st)=_=>set(entry:=st)in*end.
apply(Ybhq entry z dw len val M);[| |exact Call];unfold entry,Ya;cbn[set_locals locals list.ZIP list.MAP List.map];rewrite FLOOKUP_FUPDATE_LIST;reflexivity.
Qed.
Lemma Ybhs {F} (s t:state 64 F)a b ret:mapped s ->Ya s(strlit "al")a ->Ya s(strlit "bl")b ->evaluate(Yh guestFn_nibbles_concat,s)=(Some(panSem.Return ret),t) ->w2n a<=heapEnd+31/\ w2n b<=heapEnd+31.
Proof.
intros M A B E;destruct(Ybc _ _ _ _ _ _ _ _ E)as(vs&pc&ls&sh&h&mid&last&_&_&Alloc&Copies& ->).
lazymatch type of Copies with evaluate(_,?st)=_=>set(entry:=st)in*end.
destruct(YaE(copy_call(named "out")(named "a")(named "al"))_ entry last ret eq_refl Copies)as(u&First&Tail).
destruct(YaE(copy_call(Y7c "out" "al")(named "b")(named "bl"))_ u last ret eq_refl Tail)as(v&Second&_).
assert(Me:mapped entry)by exact(YI _ _ _ _ Alloc M).
assert(L:locals u=locals entry)by exact(Yig _ _ _ _ First).
split.
- refine(Ybhr _ _ _ _ _ _ Me _ First);change(Ya entry(strlit "al")a).
unfold entry,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact A.
- refine(Ybhr _ _ _ _ _ _(YI _ _ _ _ First Me)_ Second);change(Ya u(strlit "bl")b).
unfold Ya;rewrite L;unfold entry;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact B.
Qed.
End QaDE.
Module QaDF.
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
Import QT QU Qa1 QN Qbb.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import Qax Qar QQ QgE QrZ.
Import Parameters.
Import alist.
Import Qmc Qa7Q QrZ Qax QJu QaDE.
Theorem Ybht {F} (s t:state 64 F)hp fp sp v:mapped s ->YaI s hp fp sp ->YbA hp fp sp ->evaluate(concat_finish,s)=(Some(panSem.Return v),t) ->Yb9H s t hp fp sp.
Proof.
intros M P O E;pose proof E as Path.
destruct(Ybc _ _ _ _ _ _ _ _ Path)as(args&pc&ls&rt&buf&z&u&Args&L&Cat&Choose&End).
change(extra.OPT_MMAP(eval s) [named "seg";named "sl";panLang.Load One(increment(strlit "nc")(n2w 32));child_len]=Some args)in Args.
cbn[extra.OPT_MMAP]in Args.
destruct(eval s(named "seg"))as[ptr|];try discriminate Args;destruct(eval s(named "sl"))as[leftlen|]eqn:A;try discriminate Args;destruct(eval s(panLang.Load One _))as[key|];try discriminate Args;destruct(eval s child_len)as[length|]eqn:B;try discriminate Args;injection Args as<-.
assert(D:FLOOKUP Yi(strlit "nibbles_concat")=Some([(strlit "a",One);(strlit "al",One);(strlit "b",One);(strlit "bl",One)],(Yh guestFn_nibbles_concat,One)))by(vm_compute;reflexivity).
unfold lookup_code in L;rewrite(proj1 M),D in L;destruct(_&&_)%bool eqn:Valid;[injection L as<- <- <-|discriminate L].
apply Bool.andb_true_iff in Valid as[_ Shape];apply bool_decide_spec in Shape.
assert(Sh:shape_of length=One/\ shape_of leftlen=One).
{ repeat match goal with H:list.LIST_REL _(_::_)_|- _=>inversion H;clear H;subst end;cbn in*;auto. }
destruct Sh as[Sh Sa];destruct length as[[bl]| |];try discriminate Sh;destruct leftlen as[[al]| |];try discriminate Sa.
lazymatch type of Cat with evaluate(_,?st)=_=>set(entry:=st)in Cat end.
assert(Lens:Ya entry(strlit "al")al/\ Ya entry(strlit "bl")bl)by(unfold entry,Ya;cbn[set_locals locals];rewrite !FLOOKUP_FUPDATE_LIST;auto).
destruct Lens as[Al Bl];destruct(Ybhs entry z _ _ buf M Al Bl Cat)as[BoundA Bound].
apply(Yb9J s t hp fp sp(w2n al)(w2n bl)v(proj1 M)P O);[rewrite n2w_w2n;exact A|rewrite n2w_w2n;exact B| |exact E].
change(w2n al<=33806089704+31)in BoundA;change(w2n bl<=33806089704+31)in Bound;change(w2n al+w2n bl+32<18446744073709551616);lia.
Qed.
Theorem Ybhu {F} (s t:state 64 F)hp fp sp node child v:mapped s ->YaI s hp fp sp ->YbA hp fp sp ->Ya s(strlit "node")node ->Ya s(strlit "nc")child -> (child<>n2w 0 ->memory s child=panSem.Word(n2w 3) ->w2n(node+n2w 48)%w<w2n fp) ->evaluate(Yh guestFn__delete_ext_finish,s)=(Some(panSem.Return v),t) ->Yb9H s t hp fp sp.
Proof.
intros M P O Node Child Slot E;destruct(decide(child=n2w 0))as[->|NZ].
- destruct(Yb9A _ _ _ Child E)as(_&Mem&G);exists hp;split;[lia|split;[unfold YaI;rewrite G;exact P|split;[exact O|intros a _;rewrite Mem;reflexivity]]].
- destruct(decide(memory s child=panSem.Word(n2w 3)))as[Tag|Other].
+destruct(Yb9B _ _ _ _ _ Node Child NZ Tag E)as(_&G&_&Keep).
exists hp;split;[lia|split;[unfold YaI;rewrite G;exact P|split;[exact O|]]].
intros a Above;apply Keep;specialize(Slot NZ Tag);intros ->;lia.
+unfold Yh in E;cbn[guestFn__delete_ext_finish body]in E.
assert(G:eval s(Cmp Equal(Var Local(strlit "nc")) (panLang.Const(n2w 0)))=Some(ValWord(n2w 0))).
{ rewrite(branch_guard _ _ _ _ Child);destruct(bool_decide _)eqn:H;[apply bool_decide_spec in H;contradiction|reflexivity]. }
rewrite(Yb99 _ _ _ s G)in E;destruct(returned_decl _ _ _ _ _ _ _ E)as(ck&u&Read&Body& ->).
change(eval s(panLang.Load One(increment(strlit "nc")(n2w 0)))=Some ck)in Read;cbn[eval]in Read;rewrite(Ybg _ _ _ _ Child)in Read.
cbn[ValWord mem_load mem_load_f is_wf_shape]in Read;destruct(classical_dec _)in Read;[|discriminate Read];rewrite(proj1 WORD_ADD_0)in Read;injection Read as<-.
set(entry:=set_var(strlit "ck")(Val(memory s child))s)in Body.
assert(K:FLOOKUP(locals entry)(strlit "ck")=Some(Val(memory s child)))by(unfold entry;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity).
destruct(memory s child)as[tag]eqn:Tag.
*assert(G3:eval entry(Cmp Equal(Var Local(strlit "ck"))(panLang.Const(n2w 3)))=Some(ValWord(n2w 0))).
{ rewrite(branch_guard _ _ _ _ K);destruct(bool_decide _)eqn:H;[apply bool_decide_spec in H;congruence|reflexivity]. }
rewrite(Yb99 _ _ _ entry G3)in Body;apply after_mpt_guard in Body;[|exact(proj1 M)].
exact(Ybht entry u hp fp sp v M P O Body).
Qed.
End QaDF.
Module QaDG.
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
Import QT QU QN Qbb.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import Qax Qar QQ.
Import Parameters.
Import alist.
Import Qmc Qax QJu Qa7S QaDE.
Theorem Ybhv {F} (s t:state 64 F)hp fp sp v:mapped s ->YaI s hp fp sp ->YbA hp fp sp ->evaluate(Yb9M,s)=(Some(panSem.Return v),t) ->Yb9H s t hp fp sp.
Proof.
intros M P O E;pose proof E as Path.
destruct(Ybc _ _ _ _ _ _ _ _ Path)as(args&pc&ls&rt&buf&z&u&Args&L&Cat&Choose&End).
change(extra.OPT_MMAP(eval s) [named "nib";panLang.Const(n2w 1);panLang.Load One(increment(strlit "child")(n2w 32));Yb9N]=Some args)in Args.
cbn[extra.OPT_MMAP]in Args.
destruct(eval s(named "nib"))as[ptr|];try discriminate Args;destruct(eval s(panLang.Load One _))as[key|];try discriminate Args;destruct(eval s Yb9N)as[length|]eqn:B;try discriminate Args;injection Args as<-.
assert(D:FLOOKUP Yi(strlit "nibbles_concat")=Some([(strlit "a",One);(strlit "al",One);(strlit "b",One);(strlit "bl",One)],(Yh guestFn_nibbles_concat,One)))by(vm_compute;reflexivity).
unfold lookup_code in L;rewrite(proj1 M),D in L;destruct(_&&_)%bool eqn:Valid;[injection L as<- <- <-|discriminate L].
apply Bool.andb_true_iff in Valid as[_ Shape];apply bool_decide_spec in Shape.
assert(Sh:shape_of length=One).
{ repeat match goal with H:list.LIST_REL _(_::_)_|- _=>inversion H;clear H;subst end;cbn in*;auto. }
destruct length as[[bl]| |];try discriminate Sh.
lazymatch type of Cat with evaluate(_,?st)=_=>set(entry:=st)in Cat end.
assert(Lens:Ya entry(strlit "al")(n2w 1) /\ Ya entry(strlit "bl")bl)by(unfold entry,Ya;cbn[set_locals locals];rewrite !FLOOKUP_FUPDATE_LIST;auto).
destruct Lens as[Al Bl];destruct(Ybhs entry z _ _ buf M Al Bl Cat)as[_ Bound].
apply(Yb9O s t hp fp sp(w2n bl)v(proj1 M)P O);[rewrite n2w_w2n;exact B| |exact E].
change(w2n bl<=33806089704+31)in Bound;change(1+w2n bl+32<18446744073709551616);lia.
Qed.
End QaDG.
Module QPA.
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
Import QT QU Qa1 QN Qbb QaA.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import Qax QhT Qar QcG QQ QrZ QkB Qad.
Import Parameters.
Import alist.
Import Qmc Qa7R QrZ Qax QaB QJu QJ QU QHE Qpw Qaj QcZ Qi4 Qef QaDG Qa7S Qa7T.
Theorem Ybhw {F} (s t:state 64 F)hp fp sp v:mapped s ->YaI s hp fp sp ->YbA hp fp sp ->evaluate(Yb9L,s)=(Some(panSem.Return v),t) ->Yb9H s t hp fp sp.
Proof.
intros M P O E;pose proof(proj1 M)as C.
destruct(Ybc _ _ _ _ _ _ _ _ E)as(args&pc&ls&rt&nib&z&u& [= <-] &L&Alloc&Body& ->).
rewrite C in L;destruct(YAC _ _ _ _(dec_clock s)z hp fp sp nib C P O L Alloc)as(-> &Room&P1&O1&Mem).
change(w2n hp+8<=w2n(Yab hp(n2w 8)))in Room.
set(h:=Yab hp(n2w 8))in*.
lazymatch type of Body with evaluate(_,?st)=_=>set(entry:=st)in Body end.
assert(Nib:Ya entry(strlit "nib")hp)by(unfold entry,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity).
destruct(Yb9U _ _ _ _ _ _ Body)as(mid&Byte&Choose).
destruct(YF5(named "nib") (named "idx")entry mid hp(w2n hp)8 Nib ltac:(lia)Byte)as(Loc&G&Around).
assert(Cm:code mid=Yi)by exact(eq_trans(evaluate_code_invariant _ _ _ _ Byte)(eq_trans(evaluate_code_invariant _ _ _ _ Alloc)C)).
assert(Pm:YaI mid h fp sp)by(unfold YaI;rewrite G;exact P1).
assert(Lift:Yb9H mid u h fp sp ->Yb9H s(YcU s u(strlit "nib"))hp fp sp).
{ intros(next&Rise&P2&O2&High);exists next;split;[lia|split;[exact P2|split;[exact O2|]]].
intros a Above;change(memory u a=memory s a);rewrite High by exact Above;rewrite Around; [change(memory z a=memory s a);rewrite Mem;reflexivity|right;destruct O1 as(_&H1&Fp&_);lia]. }
apply Lift.
lazymatch type of Choose with evaluate(Seq(If ?g ?p _) ?q,_) =_=>assert(Out:evaluate(p,mid)=(Some(panSem.Return v),u) \/ (eval mid g=Some(ValWord(n2w 0)) /\ evaluate(q,mid)=(Some(panSem.Return v),u)))end.
{ rewrite evaluate_eqn in Choose;cbn[evaluate_body]in Choose;rewrite fix_clock_evaluate,(evaluate_eqn(If _ _ _))in Choose;cbn[evaluate_body]in Choose.
destruct(eval mid _)as[[[w]| | ]|]eqn:Guard;try discriminate Choose.
destruct(negb _)eqn:T.
- destruct(evaluate(panLang.Call None _ _,mid))as[[r|]z0]eqn:Run;[injection Choose as -> ->;left;reflexivity|].
exfalso;exact(Yb9W _ _ _ _ Run).
- apply Bool.negb_false_iff in T;apply bool_decide_spec in T;subst w;rewrite evaluate_eqn in Choose;auto. }
destruct Out as[Ext|(Guard&Cat)].
- destruct(Yb9G true _ mid u h fp sp v Cm Pm O1 Ext)as(next&_&Rest);exists next;exact Rest.
- apply(Ybhv mid u h fp sp v);[exact(YI _ _ _ _ Byte(YI _ _ _ _ Alloc M))|exact Pm|exact O1|exact Cat].
Qed.
Lemma Ybhx {F} (s t:state 64 F)hp fp sp v:mapped s ->YaI s hp fp sp ->YbA hp fp sp ->evaluate(Yb9p,s)=(Some(panSem.Return v),t) ->Yb9H s t hp fp sp.
Proof.
intros M P O E;destruct(returned_decl _ _ _ _ _ _ _ E)as(val&u&_&R& ->).
destruct(returned_decl _ _ _ _ _ _ _ R)as(ck&y&_&Run& ->).
apply after_mpt_guard in Run;[|exact(proj1 M)].
exact(Ybhw(set_var(strlit "ck")ck(set_var(strlit "child")val s))y hp fp sp v M P O Run).
Qed.
Theorem Ybhy {F} (s t:state 64 F)hp fp sp v:mapped s ->YaI s hp fp sp ->YbA hp fp sp ->evaluate(Yb9o,s)=(Some(panSem.Return v),t) ->Yb9H s t hp fp sp.
Proof.
intros M P O E;pose proof(proj1 M)as C.
let body:=eval hnf in Yb9o in change(evaluate(body,s)=(Some(panSem.Return v),t))in E.
lazymatch type of E with evaluate(Seq(If _ ?p _)_,_)=_=>destruct(Yb9n _ p _ s t v eq_refl E)as[Leaf|Rest]end.
- apply after_mpt_guard in Leaf;[|exact C].
destruct(Yb9G false _ s t hp fp sp v C P O Leaf)as(next&_&After);exists next;exact After.
- lazymatch type of Rest with evaluate(Seq(If _ ?p _)_,_)=_=>destruct(Yb9n _ p _ s t v eq_refl Rest)as[OneChild|Many]end.
+exact(Ybhx s t hp fp sp v M P O OneChild).
+apply YM2 in Many;subst t;exists hp;split;[lia|split;[exact P|split;[exact O|intros a H;reflexivity]]].
Qed.
Theorem Ybhz {F} (s t:state 64 F)hp fp sp v:mapped s ->YaI s hp fp sp ->YbA hp fp sp ->evaluate(Yh guestFn__collapse_branch,s)=(Some(panSem.Return v),t) ->Yb9H s t hp fp sp.
Proof.
intros M P O E;pose proof(proj1 M)as C.
destruct(returned_decl _ _ _ _ _ _ _ E)as(count&u& [= <-] &R1& ->).
destruct(returned_decl _ _ _ _ _ _ _ R1)as(idx&z& [= <-] &R2& ->).
destruct(returned_decl _ _ _ _ _ _ _ R2)as(i&y& [= <-] &R3& ->).
lazymatch type of R3 with evaluate(_,?st)=_=>set(entry:=st)in R3 end.
lazymatch type of R3 with evaluate(Seq _ ?q,_) =_=>change(evaluate(Seq Yb9X q,entry)=(Some(panSem.Return v),y))in R3 end.
destruct(YdA _ _ _ _ _(fun a b w R=>Yb9c scan_guard Yb9Y(@YiD F Yb9Y eq_refl)a b _ R)R3)as(mid&Scan&Cases).
pose proof(Ygp no_reads(@YhH F)Yb9X eq_refl entry mid _ C Scan)as Data.
assert(Mem:memory mid=memory s)by exact(f_equal fst Data).
assert(Gl:globals mid=globals s)by exact(f_equal snd Data).
destruct(returned_decl _ _ _ _ _ _ _ Cases)as(vl&last&_&Decide& ->).
set(start:=set_var(strlit "vl")vl mid)in Decide.
assert(Pf:YaI start hp fp sp)by(unfold YaI,start;cbn[set_var set_locals globals];rewrite Gl;exact P).
destruct(Ybhy start last hp fp sp v(YI _ _ _ _ Scan M)Pf O Decide)as(next&Rise&P2&O2&High).
exists next;split;[exact Rise|split;[exact P2|split;[exact O2|]]];intros a A.
change(memory last a=memory s a);rewrite High by exact A;change(memory mid a=memory s a);rewrite Mem;reflexivity.
Qed.
End QPA.
Module QaDH.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem.
Import Qad QN.
Open Scope N_scope.
Import panLang.
Import QT QJ.
Local Opaque evaluate.
Import Ast.
Import lemmas.
Import alist.
Import panProps.
Import asm.
Import Qao Qbb Qa6 Qgb.
Import Parameters.
Local Opaque Yi.
Local Opaque Yi.
Import ProtectedGlobal.
Import QaM QvB.
Import alignment.
Import Qa8x Qa8z QaP Qa8Z.
Import HostMemory.
Import SourceSemantics.
Definition Ybi0(node child hp st pad:word64):Prop:=w2n hp<=w2n Yy/\w2n node+56<=w2n hp/\w2n child+32<=w2n hp/\ (w2n child+32<=w2n node \/w2n node+56<=w2n child) /\ aligned 3 st/\aligned 3 pad/\ w2n st+200<=N.min(w2n node)(w2n child) /\w2n pad+136<=N.min(w2n node)(w2n child).
Theorem Ybi1 {F} (s:state 64 F)node child hp st pad:Ybi0 node child hp st pad ->memory s node=panSem.Word(n2w 2) ->memory s(node+n2w 48)%w=panSem.Word child ->memaddrs s(node+n2w 48)%w ->ordinaryDomain(child+n2w 16)%w ->w2n(theWord(memory s(child+n2w 16)%w))<=heapEnd ->YbKa s node hp st pad.
Proof.
intros(Lim&Node&Child&Sep&As&Ap&St&Pad)Kind Field InDom ChDom Size.
pose proof(w2n_lt hp)as Fp;pose proof(w2n_lt Yy)as Fl.
assert(Addr:forall(p:word64)i,w2n p+i<dimword 64 ->i<dimword 64 ->w2n(p+n2w i)%w=w2n p+i).
{ intros p i Sum I;unfold word_add;rewrite !w2n_n2w;rewrite(N.mod_small i _ I);apply N.mod_small;exact Sum. }
assert(AddN:forall i,i<=48 ->w2n(node+n2w i)%w=w2n node+i)by(intros;apply Addr;lia).
assert(AddC:forall i,i<=24 ->w2n(child+n2w i)%w=w2n child+i)by(intros;apply Addr;lia).
set(frame:=YbKV(memory s)node child).
assert(InCell:forall a,cells frame a ->w2n a=w2n node+48 \/w2n a=w2n child \/w2n a=w2n child+16 \/w2n Yy<=w2n a).
{ intros a[[<-|[<-|[<-|[]]]]|High];[left;apply AddN;lia|auto|right;right;left;apply AddC;lia|auto]. }
exists child,(theWord(memory s child)),(theWord(memory s(child+n2w 16)%w)).
split;[exact Kind|split;[exact Node|split;[exact Field|split;[exact InDom|split;[apply YbJd|split;[apply YbJd|]]]]]].
split;[intros a[<-|[<-|[<-|[]]]];try rewrite AddN by lia;try rewrite AddC by lia;lia|].
split;[exact As|split;[exact Ap|split;[lia|split;[lia|]]]].
split;[intros a Live[Hi Lo];specialize(InCell a Live);lia|].
split;[intros a Live[Hi Lo];specialize(InCell a Live);lia|].
split;[intro H;split;[exact ChDom|split;[change heapEnd with 33806089704 in Size;change(dimword 64)with 18446744073709551616;lia|intro Bad;specialize(InCell _ Bad);rewrite AddC in InCell by lia;lia]]|].
split;intro Bad;specialize(InCell _ Bad);rewrite AddN in InCell by lia;lia.
Qed.
End QaDH.
Module QaDI.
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
Import Qad ProtectedGlobal.
Import Q7Z QWD Qa6 Qgn QfR QaA QtJ QbL QbY Qbb Qrl Q7T.
Local Opaque YkD.
Import alignment.
Import Qa82 Qa8K QrW Qa87 Qa8x QaP Qa8g Qa8L Qr9 Qa8o Qa8w.
Definition Ybi2 {F} (s t:state 64 F)node:=exists buf bytes,FLOOKUP(globals s)(strlit "heap_ptr")=Some(ValWord buf) /\w2n buf+bytes<=w2n Yy/\ memory t(node+n2w 8)%w=panSem.Word buf/\memory t(node+n2w 16)%w=panSem.Word(n2w bytes) /\ forall a,w2n Yy<=w2n a ->memory t a=memory s a.
Lemma Ybi3 {F} (s t:state 64 F)fr node ret:mapped s ->Ya s(strlit "fr")fr ->Ya s(strlit "node")node ->YJT s fr node ->evaluate(Yh guestFn__node_rlp_finish,s)=(Some(panSem.Return ret),t) ->ret=ValWord(n2w 0) /\Ybi2 s t node.
Proof.
intros Map Fr Node Info Run.
assert(Field:forall i w,memory s(node+n2w i)%w=panSem.Word w ->memaddrs s(node+n2w i)%w ->eval s(YiO i)=Some(ValWord w)).
{ intros i w Cell Dom;unfold YiO;cbn[eval];rewrite(Ybg s _ _ _ Node);cbn[ValWord mem_load mem_load_f];destruct(classical_dec _);[rewrite Cell;reflexivity|contradiction]. }
destruct Info as[Leaf|[Ext|Branch]].
- destruct Leaf as(hp&payload&compact&clen&cf&value&vlen&vf&Hp&Fit&Tag&Pay&Comp&Cl&CF&VF&Ptr&Len&Pm&Lm&Sep&Before&CS&VS&PS&Sum).
destruct(YbIQ s t fr node hp payload compact clen cf value vlen vf ret Map Hp Fit Node Fr Tag Pay Comp Cl CF VF(Field 48 value Ptr Pm)(Field 56 vlen Len Lm)Sep Before CS VS PS Sum Run)as(Z&Cache&Count&Room&High).
split;[exact Z|exists hp,(YkD payload+w2n payload);exact(conj Hp(conj Room(conj Cache(conj Count High))))].
- destruct Ext as(hp&fp&sp&st&pad&compact&clen&cf&child&tag&len&P&Ord&StG&Pg&Kind&Pay&Comp&Len&First&Before&Ptr&Pm&Tag&Length&Outside&As&Ap&Rs&Rp&St&Pad&Digest&Small&Size&C8&C16).
set(frame:=YbKV(memory s)node child).
assert(Obs:forall m,holds frame m ->m(node+n2w 48)%w=memory s(node+n2w 48)%w/\m child=panSem.Word tag/\m(child+n2w 16)%w=panSem.Word len).
{ intros m H;rewrite<-Tag,<-Length;repeat split;apply H;left;unfold YbKU;cbn;auto. }
destruct(YbKT s t frame fr node hp fp sp st pad compact clen cf child tag len ret Map P Ord ltac:(intros a _;reflexivity)StG Pg Node Fr Kind Pay Comp Len First Before(Field 48 child Ptr Pm)Obs Outside As Ap Rs Rp St Pad Digest Small Size C8 C16 Run)as(Z&Cache&Count&Room&Saved).
split;[exact Z|eexists hp,_;split;[exact(proj1 P)|split;[exact Room|split;[exact Cache|split;[exact Count|intros;apply Saved;right;assumption]]]]].
- destruct Branch as(hp&fp&sp&st&pad&child&tag&len&value&vlen&vf&P&Ord&StG&Pg&Tag&Initial&Small&Ptr&Len&Pm&Lm&First&Below&Size&C8&C16&Table&Reads&As&Ap&Rs&Rp&St&Pad&Hash).
set(frame:=YbK5(memory s)node child tag value vlen).
destruct(YbKJ s t frame fr node hp fp sp st pad child tag len value vlen vf ret Map P Ord StG Pg Node Fr Tag Initial Small(Field 160 value Ptr Pm)(Field 168 vlen Len Lm)First ltac:(intros m H a Src;apply H;right;left;exact Src) (YbK7 _ _ _ _ _ _ _ Below)ltac:(intros a _;reflexivity)Size C8 C16 Table(YbK6 _ _ _ _ _ _ _ Reads)As Ap Rs Rp St Pad Hash Run)as(Z&Cache&Count&Room&Saved).
split;[exact Z|eexists hp,_;split;[exact(proj1 P)|split;[exact Room|split;[exact Cache|split;[exact Count|intros;apply Saved;right;right;assumption]]]]].
Qed.
Theorem Ybi4 {F} (s t:state 64 F)fr node:mapped s ->Ya s(strlit "top")fr ->Ya s(strlit "nd")node ->YJT s fr node ->evaluate(YyK,s)=(None,t) ->Ybi2 s t node.
Proof.
intros M Top Nd Data Call;destruct(YbM _ _ _ _ _ Call Logic.I)as(vs&pc&ls&rt&ret&z&Args&L&Run&_& ->).
change(extra.OPT_MMAP(eval s)[Var Local(strlit "top");Var Local(strlit "nd")]=Some vs)in Args.
cbn[extra.OPT_MMAP eval]in Args;rewrite Top,Nd in Args;injection Args as<-.
change(lookup_code(code s)(strlit "_node_rlp_finish")[ValWord fr;ValWord node]=Some(pc,(ls,rt)))in L.
rewrite(proj1 M)in L;destruct(YbI5 _ _ _ _ _ _ _ _ _ _ YbH8 L)as[-> [-> ->]].
lazymatch type of Run with evaluate(_,?st)=_=>set(entry:=st)in Run end.
exact(proj2(Ybi3 entry z fr node ret M eq_refl eq_refl Data Run)).
Qed.
End QaDI.
Module QaDJ.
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
Import Q7Z QWD Qa6 Qgn QfR QtJ QbL QbY Qbb Qrl Q7T.
Local Opaque YkD.
Import alignment.
Import QaP Qa8c.
Definition Ybi5(left right:heap_assertion):heap_assertion.
Proof.
refine {|cells:=fun a=>cells left a \/cells right a;holds:=fun m=>holds left m/\holds right m|}.
intros before after Same(L&R);split;[eapply(holds_local left before after);[intros;apply Same;left;assumption|exact L]|eapply(holds_local right before after);[intros;apply Same;right;assumption|exact R]].
Defined.
Lemma Ybi6 p q w:YiA(cells p)w ->YiA(cells q)w ->YiA(cells(Ybi5 p q))w.
Proof. intros P Q a[L|R];[exact(P a L)|exact(Q a R)]. Qed.
Lemma Ybi7 p q buf:Y2c p buf ->Y2c q buf ->Y2c(Ybi5 p q)buf.
Proof. intros P Q a[L|R];[exact(P a L)|exact(Q a R)]. Qed.
Lemma Ybi8 p q a:~cells p a ->~cells q a ->~cells(Ybi5 p q)a.
Proof. intros P Q[L|R];contradiction. Qed.
End QaDJ.
Module QaDK.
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
Import Qad Qax ProtectedGlobal.
Import Q7Z QWD Qa6 Qgn QfR QtJ QbL QbY Qbb Qrl Q7T Qa7w.
Local Opaque YkD.
Import Q6r.
Import alignment.
Import QaP Qbw Qoa Q1e QU.
Import SourceSemantics.
Import Qa8k Qa7r.
Theorem Ybi9 {F} (s t:state 64 F)hp payload ret:mapped s ->FLOOKUP(globals s)(strlit "heap_ptr")=Some(ValWord hp) ->w2n hp<=w2n Yy ->Ya s(strlit "payload")payload ->w2n payload+9<dimword 64 ->evaluate(Y6p,s)=(Some(panSem.Return ret),t) ->let bytes:=YkD payload+w2n payload in exists entry fin:state 64 F,evaluate(buffer_tail,entry)=(Some(panSem.Return ret),fin) /\memory t=memory fin/\ locals entry=(locals s|+ (strlit "hl",ValWord(n2w(YkD payload)))) |+ (strlit "buf",ValWord hp) /\ mapped entry/\w2n hp+bytes<=w2n Yy/\memory entry=memory s/\be entry=be s.
Proof.
intros Map Hp Fit Pay PS E bytes.
destruct(YbKD s t payload ret Map Pay E)as(h&last&Fill&Out&Loc&Mh&G&MemH&BEh).
assert(Keys:Ya h(strlit "hl")(n2w(YkD payload)) /\Ya h(strlit "payload")payload).
{ unfold Ya;rewrite Loc,!FLOOKUP_UPDATE;auto. }
destruct Keys as(Hl&Payload).
destruct(Ybc _ _ _ _ _ _ _ _ Fill)as(args&pc&ls&rt&rv&z&fin&A&L&Alloc&Run&Last).
assert(Add:eval h YbFT=Some(ValWord(n2w bytes))).
{ unfold YbFT;cbn[eval extra.OPT_MMAP];rewrite Hl,Payload.
change(Some(@ValWord 64(n2w(YkD payload)+(payload+n2w 0))%w)=Some(ValWord(n2w bytes)));rewrite(proj1 WORD_ADD_0);rewrite<-(n2w_w2n payload)at 2;rewrite word_add_n2w;reflexivity. }
cbn[extra.OPT_MMAP]in A;rewrite Add in A;injection A as<-.
rewrite(proj1 Mh)in L.
pose proof(evaluate_invariants _ _ _ _ Alloc)as(_&_&BE&_).
pose proof(YI _ _ _ _ Alloc Mh)as Mz.
destruct(Yeb _ _ _ _ _ _ _ _ YeA L)as(m& [= <-] &Key& ->).
destruct(YdX(set_locals ls(dec_clock h))z(n2w bytes)_(proj1 Mh)Key Alloc)as(p&Gp&Room&Limit& -> &Mem&_).
change(FLOOKUP(globals h)(strlit "heap_ptr")=Some(ValWord p))in Gp;rewrite G,Hp in Gp;injection Gp as<-.
specialize(Room Fit);assert(Small:bytes<dimword 64)by(unfold bytes;pose proof(YbHa payload);lia).
rewrite w2n_n2w,N.mod_small in Room by exact Small.
lazymatch type of Run with evaluate(_,?st)=_=>set(entry:=st)in Run end.
exists entry,fin;split;[exact Run|split;[rewrite Out,Last;reflexivity|split;[unfold entry;cbn[set_var set_locals locals];rewrite Loc;reflexivity|split;[exact Mz|split;[lia|split;[exact(eq_trans Mem MemH)|exact(eq_trans BE BEh)]]]]]].
Qed.
End QaDK.
Module QaDL.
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
Import Qad ProtectedGlobal.
Import Q7Z QWD Qa6 Qgn QfR QtJ QbL QbY Qbb Qrl Qa7x Q7T.
Local Opaque YkD.
Import Qa81.
Import alignment.
Import Qa86 QaDK QaP Qoa Q1e Qa82 QU.
Import SourceSemantics.
Import Qa8c Qa7r Qa86.
Theorem YbiA {F} (s t:state 64 F)frame node hp payload compact clen cf value vlen vf ret:mapped s ->FLOOKUP(globals s)(strlit "heap_ptr")=Some(ValWord hp) ->w2n hp<=w2n Yy ->holds frame(memory s) ->Ya s(strlit "node")node ->Ya s(strlit "k")(n2w 1) ->Ya s(strlit "payload")payload ->Ya s(strlit "cbuf")compact ->Ya s(strlit "clen")clen ->YoF s compact clen cf ->YoF s value vlen vf ->eval s(YiO 48)=Some(ValWord value) ->eval s(YiO 56)=Some(ValWord vlen) -> (forall a,YbI3 node compact value clen vlen a ->w2n a+8<=w2n hp) ->w2n payload=Ym1 clen cf+Ym1 vlen vf ->w2n payload+9<dimword 64 ->w2n clen+9<dimword 64 ->w2n vlen+9<dimword 64 ->Y2c frame hp ->~cells frame(node+n2w 8)%w ->~cells frame(node+n2w 16)%w ->evaluate(Y6p,s)=(Some(panSem.Return ret),t) ->holds frame(memory t).
Proof.
intros M Hp Fit Own Node Kind Pay C Cl CF VF V L Sep Sum Size CS VS Out C8 C16 E.
destruct(Ybi9 s t hp payload ret M Hp Fit Pay Size E)as(entry&fin&Body&MemOut&Loc&Me&Limit&Mem&BE).
assert(K:Ya entry(strlit "node")node/\Ya entry(strlit "k")(n2w 1) /\Ya entry(strlit "buf")hp/\ Ya entry(strlit "hl")(n2w(YkD payload)) /\Ya entry(strlit "payload")payload/\Ya entry(strlit "cbuf")compact/\Ya entry(strlit "clen")clen).
{ unfold Ya;rewrite Loc,!FLOOKUP_UPDATE;auto 8. }
destruct K as(N&KindE&B&H&PayE&Ce&ClE).
assert(D:memaddrs entry=memaddrs s)by(rewrite(proj2 M),(proj2 Me);reflexivity).
assert(Field:forall i,eval entry(YiO i)=eval s(YiO i))by(intro;apply(YOA s entry node _ Node N D);rewrite Mem;reflexivity).
assert(First:forall ptr len raw,YoF s ptr len raw ->YoF entry ptr len raw)by(intros;apply(Y1z s entry _ _ _ D BE);[rewrite Mem;reflexivity|assumption]).
assert(Room:w2n hp+YkD payload+Ym1 clen cf+128<dimword 64)by(change(w2n Yy)with 2952790016 in Limit;change(dimword 64)with 18446744073709551616;lia).
destruct(YbI4 entry fin node hp payload compact clen cf value vlen vf ret Me N KindE B H PayE Ce ClE(First _ _ _ CF)(First _ _ _ VF) (eq_trans(Field 48)V)(eq_trans(Field 56)L)Sep CS VS Room Body)as(_&_&_&Keep).
rewrite MemOut;apply(holds_local frame(memory s)(memory fin));[|exact Own].
intros a Live;rewrite Keep;[rewrite Mem;reflexivity|congruence|congruence|specialize(Out a Live);lia].
Qed.
End QaDL.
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
Import QN QT.
Open Scope N_scope.
Import Qa1 QU QaM QJ.
Local Opaque evaluate Yi.
Import QQ.
Import Parameters SourceSemantics.
Import Qi4 ProtectedGlobal.
Import Q7Z QWD Qa6 Qgn QfR QaA QtJ QbL QbY Qbb Qrl Q7T.
Local Opaque YkD.
Import alignment.
Import QaP Qoa Q1e Qa82 QU.
Import SourceSemantics.
Import Qa8c Qa7r Qa8M Qa8K QaDL Qqg Qs4.
Theorem YbiB {F} (s t:state 64 F)frame fr node hp ret:mapped s ->FLOOKUP(globals s)(strlit "heap_ptr")=Some(ValWord hp) ->Ya s(strlit "node")node ->Ya s(strlit "fr")fr ->YbIU s fr node ->holds frame(memory s) ->Y2c frame hp ->~cells frame(node+n2w 8)%w ->~cells frame(node+n2w 16)%w ->evaluate(Yh guestFn__node_rlp_finish,s)=(Some(panSem.Return ret),t) ->holds frame(memory t).
Proof.
intros Map Hp Node Fr(base&payload&compact&clen&cf&value&vlen&vf&Hb&Fit&Tag&Payload&Compact&Length&CF&VF&Ptr&Size&Pd&Ld&Sep&Before&CS&VS&PS&Sum)Own Outside C8 C16 Run.
rewrite Hp in Hb;injection Hb as<-.
assert(Fields:forall i w,memory s(node+n2w i)%w=panSem.Word w ->memaddrs s(node+n2w i)%w ->eval s(YiO i)=Some(ValWord w)).
{ intros i w Cell Dom;unfold YiO;cbn[eval];rewrite(Ybg s _ _ _ Node);cbn[ValWord mem_load mem_load_f];destruct(classical_dec _);[rewrite Cell;reflexivity|contradiction]. }
destruct(returned_decl _ _ _ _ _ _ _ Run)as(k&u&Read&A& ->).
assert(Ek:k=ValWord(n2w 1))by(apply(YvM s _ node 0 _ _ Node);[rewrite(proj1 WORD_ADD_0);exact Tag|exact Read]);subst k.
destruct(returned_decl _ _ _ _ _ _ _ A)as(pay&v&Rp&B& ->).
destruct(returned_decl _ _ _ _ _ _ _ B)as(buf&w&Rc&D& ->).
destruct(returned_decl _ _ _ _ _ _ _ D)as(len&last&Rl&E& ->).
assert(Vp:pay=ValWord payload).
{ lazymatch type of Rp with eval ?st _=_=>eapply(YvM st(strlit "fr")fr 40 payload pay);[|exact Payload|exact Rp]end.
unfold Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;exact Fr. }
subst pay.
assert(Vb:buf=ValWord compact).
{ lazymatch type of Rc with eval ?st _=_=>eapply(YvM st(strlit "fr")fr 24 compact buf);[|exact Compact|exact Rc]end.
unfold Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;exact Fr. }
subst buf.
assert(Vl:len=ValWord clen).
{ lazymatch type of Rl with eval ?st _=_=>eapply(YvM st(strlit "fr")fr 32 clen len);[|exact Length|exact Rl]end.
unfold Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;exact Fr. }
subst len;lazymatch type of E with evaluate(_,?st)=_=>set(entry:=st)in E end.
change(evaluate(Seq(Yu5 2 YHU)(Seq(Yu5 3 YIo)Y6p),entry)=(Some(panSem.Return ret),last))in E.
destruct(YdA _ _ _ _ _(fun a b v R=>Ytb(Yu5 2 YHU)eq_refl a b(Some(panSem.Return v))R)E)as(mid&Ext&Later).
assert(Keys:Ya entry(strlit "node")node/\Ya entry(strlit "k")(n2w 1) /\Ya entry(strlit "payload")payload/\ Ya entry(strlit "cbuf")compact/\Ya entry(strlit "clen")clen).
{ unfold entry,Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;auto 8. }
destruct Keys as(Ne&K&Pa&Co&Cl).
pose proof(YbIP _ _ _ _(or_introl eq_refl)K Ext)as ->.
destruct(YdA _ _ _ _ _(fun a b v R=>Ytb(Yu5 3 YIo)eq_refl a b(Some(panSem.Return v))R)Later)as(mid&Branch&Header).
pose proof(YbIP _ _ _ _(or_intror eq_refl)K Branch)as ->.
assert(Fi:forall i,eval entry(YiO i)=eval s(YiO i))by(intro;apply(YOA s entry node i Node Ne);reflexivity).
exact(YbiA entry last frame node hp payload compact clen cf value vlen vf ret Map Hp Fit Own Ne K Pa Co Cl CF VF(eq_trans(Fi 48)(Fields 48 value Ptr Pd))(eq_trans(Fi 56)(Fields 56 vlen Size Ld))Sep Sum PS CS VS Outside C8 C16 Header).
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
Import QN QT.
Open Scope N_scope.
Import QU QaM QJ.
Local Opaque evaluate Yi.
Import QQ.
Import Parameters SourceSemantics.
Import ProtectedGlobal.
Import Q7Z QWD Qa6 Qgn QfR QtJ QbL QbY Qbb Qrl Q7T.
Local Opaque YkD.
Import alignment.
Import Qa82 Qa8x QaP Qa8g Qr9 Qa8o Qa8w Qxs QaDJ QaDM QeZ Qa8Y Qa8Z Qa8c.
Definition YbiC(m:Yxn)node child:= (m node=panSem.Word(n2w 2) /\m(node+n2w 48)%w=panSem.Word child) \/ (m node=panSem.Word(n2w 3) /\exists i,i<16/\m(slot_address node i)=panSem.Word child).
Definition YbiD {F} (s:state 64 F)node frame:= (forall hp,FLOOKUP(globals s)(strlit "heap_ptr")=Some(ValWord hp) ->Y2c frame hp) /\ ~cells frame(node+n2w 8)%w/\~cells frame(node+n2w 16)%w/\ (memory s node<>panSem.Word(n2w 1) ->forall st pad,FLOOKUP(globals s)(strlit "keccak_st")=Some(ValWord st) ->FLOOKUP(globals s)(strlit "keccak_pad")=Some(ValWord pad) ->YiA(cells frame)(YnO(w2n st)200) /\YiA(cells frame)(YnO(w2n pad)136)) /\ (forall child,YbiC(memory s)node child ->YS8 child(YbJc s child)(child_length s child) ->~cells frame(child+n2w 24)%w).
Theorem YbiE {F} (s t:state 64 F)node fr outer ret:mapped s ->Ya s(strlit "fr")fr ->Ya s(strlit "node")node ->YJT s fr node ->YbiD s node outer ->holds outer(memory s) ->evaluate(Yh guestFn__node_rlp_finish,s)=(Some(panSem.Return ret),t) ->holds outer(memory t).
Proof.
intros Map Fr Node Info(Outside&O8&O16&Scratch&ChildSlot)Own Run.
assert(Field:forall i w,memory s(node+n2w i)%w=panSem.Word w ->memaddrs s(node+n2w i)%w ->eval s(YiO i)=Some(ValWord w)).
{ intros i w Cell Dom;unfold YiO;cbn[eval];rewrite(Ybg s _ _ _ Node);cbn[ValWord mem_load mem_load_f];destruct(classical_dec _);[rewrite Cell;reflexivity|contradiction]. }
destruct Info as[Leaf|[Ext|Branch]].
- pose proof Leaf as D;destruct D as(hp&payload&compact&clen&cf&value&vlen&vf&Hp&Rest).
exact(YbiB s t outer fr node hp ret Map Hp Node Fr Leaf Own(Outside _ Hp)O8 O16 Run).
- destruct Ext as(hp&fp&sp&st&pad&compact&clen&cf&child&tag&len&P&Ord&StG&Pg&Kind&Pay&Comp&Len&First&Before&Ptr&Pm&Tag&Length&Outside0&As&Ap&Rs&Rp&St&Pad&Digest&Small&Size&C8&C16).
set(frame:=YbKV(memory s)node child).
assert(Obs:forall m,holds frame m ->m(node+n2w 48)%w=memory s(node+n2w 48)%w/\m child=panSem.Word tag/\m(child+n2w 16)%w=panSem.Word len).
{ intros m H;rewrite<-Tag,<-Length;repeat split;apply H;left;unfold YbKU;cbn;auto. }
assert(BaseOwn:holds frame(memory s))by(intros a _;reflexivity).
destruct(Scratch ltac:(rewrite Kind;discriminate)st pad StG Pg)as(OS&OP).
assert(ChildSafe:YS8 child tag len ->~cells outer(child+n2w 24)%w).
{ intros Need;apply(ChildSlot child(or_introl(conj Kind Ptr)));unfold YbJc,child_length;rewrite Tag,Length;exact Need. }
destruct(YbKT s t(Ybi5 frame outer)fr node hp fp sp st pad compact clen cf child tag len ret Map P Ord(conj BaseOwn Own)StG Pg Node Fr Kind Pay Comp Len First Before(Field 48 child Ptr Pm)ltac:(intros m[Base X];exact(Obs m Base)) (Ybi7 _ _ _ Outside0(Outside _(proj1 P)))As Ap Rs Rp(Ybi6 _ _ _ St OS)(Ybi6 _ _ _ Pad OP)ltac:(intros Need;destruct(Digest Need)as(Dom&Safe&Sep);exact(conj Dom(conj Safe(Ybi8 _ _ _ Sep(ChildSafe Need)))))Small Size(Ybi8 _ _ _ C8 O8)(Ybi8 _ _ _ C16 O16)Run)as(_&_&_&_&_&Keep);exact Keep.
- destruct Branch as(hp&fp&sp&st&pad&child&tag&len&value&vlen&vf&P&Ord&StG&Pg&Tag&Initial&Small&Ptr&Len&Pm&Lm&First&Below&Size&C8&C16&Table&Reads&As&Ap&Rs&Rp&St&Pad&Hash).
set(frame:=YbK5(memory s)node child tag value vlen).
assert(BaseOwn:holds frame(memory s))by(intros a _;reflexivity).
destruct(Scratch ltac:(rewrite Tag;discriminate)st pad StG Pg)as(OS&OP).
assert(SafeChild:forall i,i<16 ->YS8(child i)(tag i)(len i) ->~cells outer(child i+n2w 24)%w).
{ intros i I Need;destruct(Reads i I)as(PtrI&Fields);destruct Need as(N&T&Large).
destruct(Fields N)as(Tg&Ln);apply(ChildSlot _(or_intror(conj Tag(ex_intro _ i(conj I PtrI))))).
unfold YbJc,child_length;rewrite Tg,(Ln T);exact(conj N(conj T Large)). }
destruct(YbKJ s t(Ybi5 frame outer)fr node hp fp sp st pad child tag len value vlen vf ret Map P Ord StG Pg Node Fr Tag Initial Small(Field 160 value Ptr Pm)(Field 168 vlen Len Lm)First ltac:(intros m[H _]a Src;apply H;right;left;exact Src) (Ybi7 _ _ _(YbK7 _ _ _ _ _ _ _ Below) (Outside _(proj1 P))) (conj BaseOwn Own)Size(Ybi8 _ _ _ C8 O8)(Ybi8 _ _ _ C16 O16)Table ltac:(intros m[H _];exact(YbK6 _ _ _ _ _ _ _ Reads m H))As Ap Rs Rp(Ybi6 _ _ _ St OS)(Ybi6 _ _ _ Pad OP)ltac:(intros i I Need;destruct(Hash i I Need)as(Dom&Safe&Sep);exact(conj Dom(conj Safe(Ybi8 _ _ _ Sep(SafeChild i I Need)))))Run)as(_&_&_&_&_&Keep);exact Keep.
Qed.
End QaDN.
Module QaDO.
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
Import Qaa.
Import Parameters SourceSemantics.
Import ProtectedGlobal.
Import Q7Z QWD Qa6 Qgn QfR Qar QtJ QbL QbY Qbb Qrl Qa7x Q7T.
Local Opaque YkD.
Import Qa81.
Import alignment.
Import Qa8N Qup Qa8z QqZ Qr9.
Definition YbiF {F} (s:state 64 F) (fr hp:word64)(extra:N):=exists compact clen cf,memory s(fr+n2w 24)%w=panSem.Word compact/\memory s(fr+n2w 32)%w=panSem.Word clen/\ memory s(fr+n2w 40)%w=panSem.Word(n2w(Ym1 clen cf+extra)) /\YoF s compact clen cf/\ ((n2w 0<+clen)%w=true ->w2n(byte_align compact)+8<=w2n hp) /\w2n clen<=heapEnd+2.
Definition YbiG {F} (s:state 64 F)fr hp node:=exists value vlen vf,memory s(node+n2w 48)%w=panSem.Word value/\memory s(node+n2w 56)%w=panSem.Word vlen/\YoF s value vlen vf/\YbiF s fr hp(Ym1 vlen vf).
Definition YbiH {F} (s:state 64 F)fr node:=exists hp fp sp,YaI s hp fp sp/\YbA hp fp sp/\ ((YbId s hp node/\YbiG s fr hp node) \/exists st pad,FLOOKUP(globals s)(strlit "keccak_st")=Some(ValWord st) /\FLOOKUP(globals s)(strlit "keccak_pad")=Some(ValWord pad) /\ ((YbKa s node hp st pad/\YbiF s fr hp 0) \/(YbKh s node hp st pad/\memory s(fr+n2w 40)%w=panSem.Word(n2w 0)))).
Lemma YbiI {F} (s:state 64 F)ptr len x y:YoF s ptr len x ->YoF s ptr len y ->x=y.
Proof. unfold YoF;destruct((n2w 0<+len)%w);unfold ValWord;congruence. Qed.
Theorem YbiJ {F} (s:state 64 F)fr node:YbiH s fr node ->YJT s fr node.
Proof.
intros(hp&fp&sp&P&Ord& [((v&n&f&Kind&Bound&V&L&DV&DL&First&Below&VS) & (v' &n' &f' &V' &L' &First' &Saved))|(st&pad&Sg&Pg& [[Ext Compact]|[Branch Zero]])]).
- rewrite V in V';injection V' as<-;rewrite L in L';injection L' as<-.
pose proof(YbiI s v n f f' First First')as<-.
destruct Saved as(buf&clen&cf&Buf&Cl&Pay&CF&Low&CS).
set(count:=Ym1 clen cf+Ym1 n f).
assert(Small:count+9<dimword 64)by(unfold count;pose proof(YbIW clen cf);pose proof(YbIW n f);change heapEnd with 33806089704 in CS,VS;change(dimword 64)with 18446744073709551616;lia).
assert(C:w2n(n2w count:word64)=count)by(rewrite w2n_n2w,N.mod_small;[reflexivity|lia]).
left;exists hp,(n2w count),buf,clen,cf,v,n,f;split;[exact(proj1 P)|split;[exact(proj1(proj2 Ord))|split;[exact Kind|split;[exact Pay|split;[exact Buf|split;[exact Cl|]]]]]].
split;[exact CF|split;[exact First|split;[exact V|split;[exact L|split;[exact DV|split;[exact DL|split]]]]]].
+intros a[[<-|[<-|[]]]|[[B ->]|[B ->]]];try(apply Low;exact B);try(apply Below;exact B);rewrite Yo;pose proof(w2n_lt hp);lia.
+rewrite C;change heapEnd with 33806089704 in CS,VS;change(dimword 64)with 18446744073709551616 in*;repeat split;lia.
- destruct Ext as(child&tag&len&K&Bound&Ptr&Pd&Tag&Len&Below&As&Ap&Rs&Rp&St&Pad&Digest&C8&C16).
destruct Compact as(buf&clen&cf&Buf&Cl&Pay&CF&Low&CS);rewrite N.add_0_r in Pay.
right;left;exists hp,fp,sp,st,pad,buf,clen,cf,child,tag,len.
split;[exact P|split;[exact Ord|split;[exact Sg|split;[exact Pg|split;[exact K|split;[exact Pay|]]]]]].
split;[exact Buf|split;[exact Cl|split;[exact CF|split;[exact Low|split;[exact Ptr|split;[exact Pd|split;[exact Tag|split;[exact Len|split]]]]]]]].
+intros a[Meta|High];[left;apply Below;exact Meta|right;exact High].
+split;[exact As|split;[exact Ap|split;[exact Rs|split;[exact Rp|split;[exact St|split;[exact Pad|split;[exact Digest|]]]]]]].
pose proof(YbIW clen cf);pose proof(YbKb child tag len);change heapEnd with 33806089704 in CS;change(dimword 64)with 18446744073709551616;split;[lia|split;[lia|exact(conj C8 C16)]].
- right;right;exact(YbKi s fr node hp fp sp st pad P Ord Sg Pg Zero Branch).
Qed.
End QaDO.
Module QaDP.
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
Import Q7Z QWD Qa6 Qgn QfR QtJ QbL QbY Qbb Qrl Q7T.
Local Opaque YkD.
Import Qa81.
Import alignment.
Import Qa82 QaDO QaP.
Definition YbiK(fr buf clen a:word64):=In a[(fr+n2w 24)%w;(fr+n2w 32)%w;(fr+n2w 40)%w] \/((n2w 0<+clen)%w=true/\a=byte_align buf).
Definition YbiL(m:Yxn)(fr buf clen:word64):heap_assertion.
Proof.
refine {|cells:=YbiK fr buf clen;holds:=fun m'=>forall a,YbiK fr buf clen a ->m' a=m a|}.
intros before after Equal Saved a Live;rewrite(Equal a Live);apply Saved;exact Live.
Defined.
Definition YbiM(m:Yxn)(fr:word64):=theWord(m(fr+n2w 24)%w).
Definition YbiN(m:Yxn)(fr:word64):=theWord(m(fr+n2w 32)%w).
Definition YbiO(m:Yxn)(fr:word64):=YbiL m fr(YbiM m fr)(YbiN m fr).
Theorem YbiP {F} (s t:state 64 F)fr hp next extra:YbiF s fr hp extra ->w2n hp<=w2n next ->memaddrs t=memaddrs s ->be t=be s ->holds(YbiO(memory s)fr)(memory t) ->YbiF t fr next extra.
Proof.
intros(buf&n&f&Buf&Len&Pay&First&Low&Size)G D B Same.
unfold YbiO,YbiM,YbiN in Same;rewrite Buf,Len in Same;cbn[theWord]in Same.
assert(Field:forall i,In i[24;32;40] ->memory t(fr+n2w i)%w=memory s(fr+n2w i)%w).
{ intros i[<-|[<-|[<-|[]]]];apply Same;left;cbn;auto. }
exists buf,n,f;rewrite(Field 24 ltac:(cbn;auto)),(Field 32 ltac:(cbn;auto)),(Field 40 ltac:(cbn;auto)).
split;[exact Buf|split;[exact Len|split;[exact Pay|split;[|split;[intros H;specialize(Low H);lia|exact Size]]]]].
destruct((n2w 0<+n)%w)eqn:Pos;[|unfold YoF in*;rewrite Pos in*;exact First].
apply(Y1z s t _ _ _ D B);[apply Same;right;auto|exact First].
Qed.
End QaDP.
Module QaDQ.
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
Import Q7Z QWD Qa6 Qgn QfR QaA QtJ QbL QbY Qbb Qrl Q7T.
Local Opaque YkD.
Import alignment.
Import QrW Qa87 QaP Qa8L Qr9 QaDN.
Theorem YbiQ {F} (s t:state 64 F)fr node outer:mapped s ->Ya s(strlit "top")fr ->Ya s(strlit "nd")node ->YJT s fr node ->YbiD s node outer ->holds outer(memory s) ->evaluate(YyK,s)=(None,t) ->holds outer(memory t).
Proof.
intros M Top Nd Data Perm Own Call;destruct(YbM _ _ _ _ _ Call Logic.I)as(vs&pc&ls&rt&ret&z&Args&L&Run&_& ->).
change(extra.OPT_MMAP(eval s)[Var Local(strlit "top");Var Local(strlit "nd")]=Some vs)in Args.
cbn[extra.OPT_MMAP eval]in Args;rewrite Top,Nd in Args;injection Args as<-.
change(lookup_code(code s)(strlit "_node_rlp_finish")[ValWord fr;ValWord node]=Some(pc,(ls,rt)))in L.
rewrite(proj1 M)in L;destruct(YbI5 _ _ _ _ _ _ _ _ _ _ YbH8 L)as[-> [-> ->]].
lazymatch type of Run with evaluate(_,?st)=_=>set(entry:=st)in Run end.
exact(YbiE entry z node fr outer ret M eq_refl eq_refl Data Perm Own Run).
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
Import QN QT.
Open Scope N_scope.
Import QaM QJ.
Local Opaque evaluate Yi.
Import Parameters SourceSemantics.
Import ProtectedGlobal.
Import Q7Z QWD Qa6 Qgn QfR QtJ QbL QbY Qbb Qrl Q7T.
Local Opaque YkD.
Import alignment.
Import QaP QeZ Qa8Y Qa8Z Qa8c QaDN.
Definition YbiR {F} (s:state 64 F)node(a:word64):=a=(node+n2w 8)%w \/a=(node+n2w 16)%w \/ (memory s node<>panSem.Word(n2w 1) /\exists st pad,FLOOKUP(globals s)(strlit "keccak_st")=Some(ValWord st) /\ FLOOKUP(globals s)(strlit "keccak_pad")=Some(ValWord pad) /\(YnO(w2n st)200 a \/YnO(w2n pad)136 a)) \/ (exists child,YbiC(memory s)node child/\YS8 child(YbJc s child)(child_length s child) /\a=(child+n2w 24)%w).
Lemma YbiS {F} (s:state 64 F)node frame: (forall hp,FLOOKUP(globals s)(strlit "heap_ptr")=Some(ValWord hp) ->Y2c frame hp) ->YiA(cells frame)(YbiR s node) ->YbiD s node frame.
Proof.
intros Outside Apart;split;[exact Outside|split;[intros Live;apply(Apart _ Live);left;reflexivity|split]].
- intros Live;apply(Apart _ Live);right;left;reflexivity.
- split.
+intros K st pad S P;split;intros a Live Over;apply(Apart _ Live);right;right;left;split;try exact K;exists st,pad;auto 6.
+intros child Slot Need Live;apply(Apart _ Live);right;right;right;exists child;auto.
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
Import QN QT.
Open Scope N_scope.
Import QaM QJ.
Local Opaque evaluate Yi.
Import QQ Qbr.
Import Parameters SourceSemantics.
Import Qad Qa2 ProtectedGlobal Qbr.
Import Q7Z QWD Qa6 Qgn QfR QtJ QbL QbY Qbb Qrl Q7T.
Local Opaque YkD.
Import alignment.
Import QaP QaS Qfx Qda Qkb Qhz Qo4 Qbw.
Example scratch_alloc_keeps_heap:call_global_check(strlit "heap_ptr")(preserves_key(strlit "heap_ptr")4)(Yh guestFn_scratch_alloc)=true.
Proof. vm_compute;reflexivity. Qed.
Lemma YbiT {F} low:@YsZ(YaK low)F YbHC.
Proof.
intros f Checked vs pc ls rt L s t value Map Floor Run;apply bool_decide_spec in Checked;destruct Checked as[->| ->].
- exact(YbJi low(strlit "alloc")eq_refl vs pc ls rt L s t value Map Floor Run).
- destruct(Yeb _ _ _ _ _ _ _ _ Yz5 L)as(n&Args&Arg& ->).
destruct Floor as(hp&Hp&Bounds);exists hp;split;[|exact Bounds].
rewrite(YbN _ _(YbK _ 4)_ scratch_alloc_keeps_heap(set_locals ls s)t _(proj1 Map)Run);exact Hp.
Qed.
Lemma YbiU {F} low:@YsZ(YaK low)F walk_helpers.
Proof. exact(Ypn YqW(@YsZ(YaK low)F) (@YDr(YaK low)(YsV low)F)Yb72 YbHC(YbiT low)). Qed.
Theorem YbiV {F} p(s t:state 64 F)hp r:arena_check walk_helpers p=true ->mapped s ->FLOOKUP(globals s)(strlit "heap_ptr")=Some(ValWord hp) ->w2n hp<=w2n Yy ->evaluate(p,s)=(r,t) ->successful r ->exists next,FLOOKUP(globals t)(strlit "heap_ptr")=Some(ValWord next) /\w2n hp<=w2n next<=w2n Yy.
Proof.
intros Ch M Hp Fit E Ok;apply(Yps _(YsV(w2n hp))_(YbiU(w2n hp))p Ch s t r M);[exists hp;exact(conj Hp(conj(N.le_refl _)Fit))|exact E|exact Ok].
Qed.
End QaDS.
Module QaDT.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem.
Import QN QU.
Open Scope N_scope.
Import panLang.
Import QQ QT QJ.
Local Opaque evaluate.
Import Ast.
Import lemmas.
Import alist.
Import panProps.
Import asm.
Import Qao Qbb Qa6 Qgb.
Import Parameters.
Local Opaque Yi.
Local Opaque Yi.
Import ProtectedGlobal.
Import QaM Qr9 QvB.
Import alignment.
Import QaP.
Import HostMemory.
Import SourceSemantics.
Import Qa8L QaDQ QaDR.
Lemma YbiW {F} (s t:state 64 F)fr child hp a:mapped s ->Ya s(strlit "top")fr ->Ya s(strlit "nd")child ->YJT s fr child ->FLOOKUP(globals s)(strlit "heap_ptr")=Some(ValWord hp) ->w2n a+8<=w2n hp -> ~YbiR s child a ->evaluate(YyK,s)=(None,t) ->memory t a=memory s a.
Proof.
intros M Top Nd Data Hp Low Safe Run.
apply(YbiQ s t fr child(Yja a(memory s a))M Top Nd Data);[|reflexivity|exact Run].
apply YbiS.
- intros b B x ->;rewrite Hp in B;injection B as<-;left;exact Low.
- intros x ->;exact Safe.
Qed.
End QaDT.
Module QGo.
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
Open Scope N_scope.
Import Ast.
Import QT QaA Qa3D.
Import list.
Import Qam.
Local Opaque evaluate Yi.
Import QaN QaR Qa6 QaI.
Definition YYu:prog 64:=panLang.Call(Some(None,None))(strlit "node_invalidate")[Var Local(strlit "node")].
Example invalidate_lookup:FLOOKUP Yi(strlit "node_invalidate")=Some([(strlit "nd",One)],(Yh guestFn_node_invalidate,One)).
Proof. vm_compute;reflexivity. Qed.
Lemma YbiX {F} (s t:state 64 F)node i:Ya s(strlit "nd")node ->evaluate(panLang.Store(increment(strlit "nd")(n2w i))(panLang.Const(n2w 0)),s)=(None,t) ->Ya t(strlit "nd")node/\ forall a,a<>(node+n2w i)%w ->memory t a=memory s a.
Proof.
intros Nd Run;destruct(YbQ s t _(panLang.Const(n2w 0))_(n2w 0) (Ybg _ _ _ _ Nd)eq_refl Run)as(_&_&Keep).
destruct(Ybm _ _ _ _ Run)as(L&_);split;[unfold Ya;rewrite L;exact Nd|exact Keep].
Qed.
Theorem YbiY {F} (s t:state 64 F)node:code s=Yi ->Ya s(strlit "node")node ->evaluate(YYu,s)=(None,t) ->locals t=locals s/\ forall a,a<>(node+n2w 8)%w ->a<>(node+n2w 16)%w ->a<>(node+n2w 24)%w ->memory t a=memory s a.
Proof.
intros Code Node E;destruct(YbM _ _ _ _ _ E I)as(vs&pc&ls&rt&val&u&Args&L&Run&_& ->).
split;[reflexivity|]. cbn[extra.OPT_MMAP eval]in Args;rewrite Node in Args;injection Args as<-.
unfold lookup_code in L;rewrite Code,invalidate_lookup in L;destruct(_&&_)%bool in L;[injection L as<- <- <-|discriminate].
lazymatch type of Run with evaluate(_,?st)=_=>set(entry:=st)in Run end.
assert(Nd:Ya entry(strlit "nd")node)by(unfold entry,Ya;cbn[set_locals locals ZIP MAP List.map];rewrite FLOOKUP_FUPDATE_LIST;reflexivity).
destruct(YcV _ _ _ _ _ _ Run)as(x&A&Tail).
destruct(YcV _ _ _ _ _ _ Tail)as(y&B&Rest).
destruct(YcV _ _ _ _ _ _ Rest)as(z&C&End).
destruct(YbiX entry x node 8 Nd A)as(Nx&M1).
destruct(YbiX x y node 16 Nx B)as(Ny&M2).
destruct(YbiX y z node 24 Ny C)as(_&M3).
rewrite evaluate_eqn in End;cbn[evaluate_body eval]in End;destruct(_<=?_)in End;[injection End as _<-|discriminate].
intros a D8 D16 D24;change(memory z a=memory s a);rewrite M3,M2,M1 by assumption;reflexivity.
Qed.
End QGo.
Module QLr.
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
Import QaA.
Import Ast.
Import lemmas.
Import alist.
Import panProps.
Import asm.
Import Qam Qao Qbb Qa6 Qgb.
Import Parameters.
Local Opaque Yi.
Import Qlv.
Local Opaque Yi.
Import ProtectedGlobal.
Import QaM QvB.
Import alignment.
Import QaP.
Import HostMemory.
Import SourceSemantics.
Import QGo.
Import list.
Theorem YbiZ {F} (s t:state 64 F)node ret:Ya s(strlit "nd")node ->evaluate(Yh guestFn_node_invalidate,s)=(Some(panSem.Return ret),t) ->ret=ValWord(n2w 0) /\globals t=globals s/\ forall a,memory t a=if decide(In a[(node+n2w 8)%w;(node+n2w 16)%w;(node+n2w 24)%w])then panSem.Word(n2w 0)else memory s a.
Proof.
intros Nd Run;destruct(YcV _ _ _ _ _ _ Run)as(x&A&T1).
destruct(YcV _ _ _ _ _ _ T1)as(y&B&T2).
destruct(YcV _ _ _ _ _ _ T2)as(z&C&End).
destruct(header_store s x _ node 8(panLang.Const(n2w 0))(n2w 0)Nd eq_refl A)as(L1&G1&M1).
assert(Nx:Ya x(strlit "nd")node)by(unfold Ya;rewrite L1;exact Nd).
destruct(header_store x y _ node 16(panLang.Const(n2w 0))(n2w 0)Nx eq_refl B)as(L2&G2&M2).
assert(Ny:Ya y(strlit "nd")node)by(unfold Ya;rewrite L2,L1;exact Nd).
destruct(header_store y z _ node 24(panLang.Const(n2w 0))(n2w 0)Ny eq_refl C)as(L3&G3&M3).
rewrite evaluate_eqn in End;cbn[evaluate_body eval]in End;destruct(_<=?_)in End;[injection End as<- <-|discriminate].
split;[reflexivity|split;[change(globals z=globals s);congruence|]]. intro a;change(memory(empty_locals z)a)with(memory z a);rewrite M3,M2,M1.
repeat destruct(decide _);cbn[In]in*;intuition congruence.
Qed.
Theorem Ybia {F} (s t:state 64 F)node:code s=Yi ->Ya s(strlit "node")node ->evaluate(YYu,s)=(None,t) ->globals t=globals s/\ forall a,memory t a=if decide(In a[(node+n2w 8)%w;(node+n2w 16)%w;(node+n2w 24)%w])then panSem.Word(n2w 0)else memory s a.
Proof.
intros Code Node E;destruct(YbM _ _ _ _ _ E Logic.I)as(vs&pc&ls&rt&val&u&Args&L&Run&_& ->).
cbn[extra.OPT_MMAP eval]in Args;rewrite Node in Args;injection Args as<-.
unfold lookup_code in L;rewrite Code,invalidate_lookup in L;destruct(_&&_)%bool;[injection L as<- <- <-|discriminate].
lazymatch type of Run with evaluate(_,?st)=_=>set(entry:=st)in Run end.
assert(Nd:Ya entry(strlit "nd")node)by(unfold entry,Ya;cbn[set_locals locals ZIP MAP List.map];rewrite FLOOKUP_FUPDATE_LIST;reflexivity).
exact(proj2(YbiZ entry u node val Nd Run)).
Qed.
End QLr.
Module QaDU.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import QgE QU Qa6 QN.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import Qf8.
Import list.
Definition Ybib {F}(s:state 64 F):=Ya s Ybx(n2w 0) \/exists sp fp q tail,FLOOKUP(globals s)(strlit "scratch_ptr")=Some(ValWord sp) /\ FLOOKUP(globals s)(strlit "frame_mem_ptr")=Some(ValWord fp) /\w2n fp<=w2n sp/\ Ya s Ybx q/\deletion_stack(memory s)(w2n sp)(q::tail).
End QaDU.
Module QaDV.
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
Import QT QU QaN QN Qbb QaZ.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import Qar QQ Qa7P QaI.
Import Parameters.
Import alist.
Import Qmc QJu QJ QU QaN QaZ Qa7U Qgb QaDF QKJ QPA.
Theorem Ybic {F} (s t:state 64 F)hp fp sp res:mapped s ->YaI s hp fp sp ->YbA hp fp sp ->Ya s(strlit "res")res -> (forall a,eval s Yb9r=Some(ValWord a) ->w2n a<w2n fp) ->evaluate(Yb9v,s)=(None,t) ->Yb9H s t hp fp sp.
Proof.
intros M P O Res Slot E;destruct(Ya2 _ _ _ _ E)as(mid&Write&Call).
destruct(eval s Yb9r)as[[[a]| |]|]eqn:A;try solve[unfold Yb9s in Write;rewrite evaluate_eqn in Write;cbn[evaluate_body]in Write;rewrite A in Write;discriminate Write].
destruct(YbQ s mid Yb9r(named "res")a res A Res Write)as(_&_&Other).
destruct(Ybm _ _ _ _ Write)as(_&G).
destruct(Yqm _ _ _ _ _ Call)as(args&pc&ls&sh&rv&z&Args&L&Run& ->).
assert(D:FLOOKUP Yi(strlit "_collapse_branch")=Some([(strlit "node",One)],(Yh guestFn__collapse_branch,One)))by(vm_compute;reflexivity).
assert(Mm:mapped mid)by exact(YI _ _ _ _ Write M).
unfold lookup_code in L;rewrite(proj1 Mm),D in L;destruct(_&&_)%bool in L;[injection L as<- <- <-|discriminate L].
lazymatch type of Run with evaluate(_,?st)=_=>set(entry:=st)in Run end.
assert(Pm:YaI mid hp fp sp)by(unfold YaI;rewrite G;exact P).
destruct(Ybhz entry z hp fp sp rv Mm Pm O Run)as(n&Rise&Pz&Oz&Above).
exists n;split;[exact Rise|split;[exact Pz|split;[exact Oz|]]].
intros x Range;change(memory z x=memory s x);rewrite Above by exact Range.
apply Other;specialize(Slot a eq_refl);intros ->;lia.
Qed.
Theorem Ybid {F} (s t:state 64 F)node res hp fp sp:mapped s ->YaI s hp fp sp ->YbA hp fp sp ->Ya s(strlit "fnode")node ->Ya s(strlit "res")res ->(res<>n2w 0 ->memory s res=panSem.Word(n2w 3) ->w2n(node+n2w 48)%w<w2n fp) ->evaluate(Yb9x,s)=(None,t) ->Yb9H s t hp fp sp.
Proof.
intros M P O N R Layout E;pose proof(proj1 M)as C.
destruct(Yqm _ _ _ _ _ E)as(args&pc&ls&rt&rv&z&Args&L&Run& ->).
change(extra.OPT_MMAP(eval s)Yb9w=Some args)in Args;unfold Yb9w in Args;cbn[extra.OPT_MMAP]in Args.
change(eval s(named "fnode")=Some(ValWord node))in N;change(eval s(named "res")=Some(ValWord res))in R;rewrite N,R in Args.
destruct(eval s(panLang.Load One _))as[seg|]eqn:Seg;try discriminate Args;destruct(eval s saved_slot)as[sl|]eqn:Len;try discriminate Args;injection Args as<-.
assert(D:FLOOKUP Yi(strlit "_delete_ext_finish")=Some([(strlit "node",One);(strlit "seg",One);(strlit "sl",One);(strlit "nc",One)],(Yh guestFn__delete_ext_finish,One)))by(vm_compute;reflexivity).
unfold lookup_code in L;rewrite C,D in L;destruct(_&&_)%bool in L;[injection L as<- <- <-|discriminate L].
lazymatch type of Run with evaluate(_,?st)=_=>set(entry:=st)in Run end.
assert(Ids:Ya entry(strlit "node")node/\ Ya entry(strlit "nc")res/\ FLOOKUP(locals entry)(strlit "sl")=Some sl)by(unfold entry,Ya;cbn[set_locals locals];rewrite !FLOOKUP_FUPDATE_LIST;auto).
destruct Ids as(Nd&Ch&Vl).
exact(Ybhu entry z hp fp sp node res rv M P O Nd Ch Layout Run).
Qed.
Definition Ybie {F}(s:state 64 F)(fp:word 64):=exists node res,Ya s(strlit "fnode")node/\Ya s(strlit "res")res/\ forall w,eval s Yb9y=Some(ValWord w) ->if negb(bool_decide(w=n2w 0))then(res<>n2w 0 ->memory s res=panSem.Word(n2w 3) ->w2n(node+n2w 48)%w<w2n fp)else(forall a,eval s Yb9r=Some(ValWord a) ->w2n a<w2n fp).
Theorem Ybif {F}(s t:state 64 F)hp fp sp:mapped s ->YaI s hp fp sp ->YbA hp fp sp ->Ybie s fp ->evaluate(Yb8l,s)=(None,t) ->Yb9H s t hp fp sp.
Proof.
intros M P O(node&res&Nn&R&Cases)E;rewrite unwind_branches,evaluate_eqn in E;cbn[evaluate_body]in E.
destruct(eval s Yb9y)as[[[w]| |]|]eqn:G;try discriminate E;specialize(Cases w eq_refl).
destruct(negb _);[exact(Ybid _ _ _ _ _ _ _ M P O Nn R Cases E)|exact(Ybic _ _ _ _ _ _ M P O R Cases E)].
Qed.
End QaDV.
Module QaDW.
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
Import QT QU QN Qbb QcW.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QQ Qa7P QgE.
Import Parameters.
Import alist.
Import QaB QJ QU QcW Qgb QmP QQ QnQ.
Import Parameters.
Import QhC QeR.
Lemma Ybig {F}(s t:state 64 F):mapped s ->evaluate(YqZ,s)=(None,t) ->YNM s "top"<heapEnd.
Proof.
intros M E;rewrite Yb8o in E;destruct(YdW _ _ _ _ _ _ E)as(v&end_&Read&_).
destruct(Ya7K false(increment Ybx(n2w 8))s v(proj2 M)Read)as(addr&A&Range).
destruct(YBt _ _ _ _ A)as(q&d&H&D&Eq);injection D as<-;injection Eq as ->.
unfold YNM;fold Ybx;rewrite(Yxd w2n s Ybx q H).
change(2701131776<=w2n(q+n2w 8)%w<33806089704)in Range;change(w2n q<33806089704).
unfold word_add in Range;rewrite !w2n_n2w in Range;change(dimword 64)with 18446744073709551616 in Range.
change(8 mod 18446744073709551616)with 8 in Range;pose proof(w2n_lt q)as B;change(w2n q<18446744073709551616)in B.
destruct(N.lt_ge_cases(w2n q+8)18446744073709551616);[rewrite N.mod_small in Range by lia;lia|].
replace(w2n q+8)with((w2n q+8-18446744073709551616)+1*18446744073709551616)in Range by lia.
rewrite N.Div0.mod_add,N.mod_small in Range by lia;lia.
Qed.
End QaDW.
Module QLf.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Qa6 QN.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import list.
Import QJ QbL.
Definition Ybih:prog 64:=panLang.Call(Some(Some(Local,strlit "res"),None))(strlit "_collapse_branch")[Var Local(strlit "node")].
End QLf.
Module QNR.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import QU Qa6 QN.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QaO.
Import list.
Import QkH QaZ QJ QbL QmP QdL QT QaR.
Import Ast.
Lemma Ybii {F}(s:state 64 F)e v:eval s(LoadByte e)=Some v ->exists w,v=ValWord w.
Proof.
cbn[eval];destruct(eval s e)as[[[ptr]| |]|];try discriminate;unfold mem_load_byte;destruct(memory s _);destruct(classical_dec _);try discriminate;intros[= <-];eexists;reflexivity.
Qed.
Lemma Ybij {F}(s t:state 64 F):evaluate(YjH,s)=(None,t) ->exists node,Ya s(strlit "node")node.
Proof.
rewrite erase_reset_site;intro E;destruct(Ya2 _ _ _ _ E)as(u&Reset&Run).
unfold YaI2 in Run;cbn[YjH outer_step first_loop Yh guestFn__mpt_delete_node_body body]in Run.
rewrite evaluate_eqn in Run;cbn[evaluate_body eval]in Run.
destruct(FLOOKUP(locals u)(strlit "node"))as[[[n]| |]|]eqn:N;try discriminate Run.
exists n;unfold Ya;lazymatch type of Reset with evaluate(?p,_)=_=>rewrite(Ybf(strlit "node")p eq_refl _ _ _ Reset Logic.I)in N end;exact N.
Qed.
End QNR.
Module Qnj.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import QgE QU Qa6 QN.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import list.
Import QaDU QkH QJ QbL QdL QT QaR.
Import Ast.
Import Qgb QfR.
Import QiN.
Definition delete_start {F}(s:state 64 F):=set_var(strlit "go")(ValWord(n2w 1)) (set_var(strlit "res")(ValWord(n2w 0))(set_var Ybx(ValWord(n2w 0))s)).
Ltac enter_delete_prefix H:=cbn[Yh guestFn__mpt_delete_node_body body]in H;do 3(lazymatch type of H with reached ?root ?start(Dec ?k ?sh(Const ?w) ?p) ?s=>let Next:=fresh "Next" in pose proof(reached_child _ _ _ _ _ _ H(dec_run k sh(Const w)p s(ValWord w)eq_refl eq_refl))as Next;clear H;rename Next into H end).
Theorem Ybik {F}root(start s:state 64 F):reached root start(Yh guestFn__mpt_delete_node_body)s ->reached root start(While YeD YjH)(delete_start s) /\Ybib(delete_start s).
Proof.
intro At;split.
- enter_delete_prefix At;eapply reached_child;[exact At|apply seq_left_run].
- left;unfold delete_start,Ya,Ybx;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;reflexivity.
Qed.
End Qnj.
Module QaDX.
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
Import QT QN Qbb.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import Qf8.
Import Parameters.
Import alist.
Import QJ Qgb.
Import Parameters.
Import Qnj.
Fixpoint possible_pops(frames:list(word 64)):N:=match frames with| []=>0|q::tail=>if w2n q<? heapEnd then 1+possible_pops tail else 1 end.
Lemma Ybil m frames low:deletion_stack m low frames ->possible_pops frames<=1+(heapEnd+39-low)/40.
Proof.
revert low;induction frames as[|q tail IH];intros low Stack;[cbn;lia|].
destruct Stack as(B&_&_&Rest);cbn[possible_pops];destruct(N.ltb_spec(w2n q)heapEnd);[|lia].
specialize(IH _ Rest);assert(Le:(heapEnd+39-(w2n q+40))/40+1<=(heapEnd+39-low)/40).
{ replace((heapEnd+39-(w2n q+40))/40+1)with(((heapEnd+39-(w2n q+40))+1*40)/40)by(rewrite N.div_add;lia).
apply N.Div0.div_le_mono;lia. }
lia.
Qed.
Definition Ybim:=Eval vm_compute in(1+(heapEnd+39)/40).
End QaDX.
Module QCD.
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
Import Qao Qbb Qa6 Qgb.
Import Parameters.
Local Opaque Yi.
Local Opaque Yi.
Import ProtectedGlobal.
Import QaM Qar QvB Qav QkC Ql7 QiP QBW Qtb QzD.
Definition Ybin(p:prog 64):=heap_observer p||match p with panLang.Call _ f _=>bool_decide(f=strlit "_collapse_branch")|Seq _(Assign Local k(panLang.Load One _))=>bool_decide(k=strlit "top")|_=>false end.
Section Observer.
Context {F:Type}(root:prog 64)(start:state 64 F).
Hypothesis Code:code start=Yi.
Hypothesis Base:base_addr start=n2w sourceBase.
Hypothesis Releases:YbLu root start.
Let Valid p(s:state 64 F):=Yq8 p/\YZ s.
Let Closed p:=excludes_site Ybin YmW p=true.
End Observer.
Local Opaque guestAst Yi evaluate.
End QCD.
Module Qci.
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
Import Qao Qbb Qa6 Qgb.
Import Parameters.
Local Opaque Yi.
Local Opaque Yi.
Import ProtectedGlobal.
Import QaM Qar QvB Qav Qbp QlJ QG QcT QkC QY QiP QBW Qtb QvV QzD QfT.
Import FrameIterationWork Qa4.
Import QBy Qai QAE QbF.
Lemma Ybio:complete_pairs YoO=true.
Proof. vm_compute;reflexivity. Qed.
Theorem Yli {F} observer(s u:state 64 F)p lower: (forallb(YaF observer YmW)(functions guestAst)=true) -> (forallb(YaF observer YjX)(functions guestAst)=true) ->observer QG.entry_call=false ->observer(Seq YgB YoO)=false ->excludes_site observer YjX YgB=true -> (forall tag,observer(YbfV tag)=false) -> (forall tag tail,observer(Seq(YbfV tag)tail)=false) ->mapped s ->base_addr s=n2w sourceBase ->YB QG.entry_call s lower ->YA QG.entry_call s lower ->observer p=true ->reached QG.entry_call s p u ->lower<=clock u ->YZ u.
Proof.
intros Closed InitClosed Entry Top InitExcluded Frame Slice M Base Standalone Saved Mark Path Low.
destruct(Ya5 _ _ _ _ Path)as[(<- & <-)|(q&t&Edge&Tail)];[congruence|].
inversion Edge;subst.
match goal with E:QJ.entry_call _ _ _ _ _ _|- _=>destruct E as(vs&Args&L&_);unfold lookup_code in L;rewrite(proj1 M),entry_declaration in L;destruct(_&&_)%bool in L;[injection L as<- _ _|discriminate]end.
lazymatch type of Tail with reached _ ?x _ _=>change(reached(Seq YgB YoO)x p u)in Tail end.
destruct(Ya5 _ _ _ _ Tail)as[(<- & <-)|(q&t&Edge2&More)];[congruence|].
inversion Edge2;subst.
- pose proof(YaU observer YjX InitClosed YgB(set_locals ls(dec_clock s))p u(proj1 M)InitExcluded More);congruence.
- lazymatch goal with Init:evaluate(YgB,?st)=(None,?a) |- _=>pose proof(Yy6 st a M Base Init)as A;pose proof(evaluate_invariants _ _ _ _ Init)as(_&_&_&_&BaseA&_);refine(Ybho YoO a lower observer Closed(eq_trans(evaluate_code_invariant _ _ _ _ Init)(proj1 M)) (eq_trans BaseA Base)_ _ Frame Slice YbLw Ybio A p u More Mark Low)end.
+intros sub v f args b ls0 sh Check Site Here Enter Before Range;eapply(Standalone sub v f args b ls0 sh Check);[|exact Here|exact Enter|exact Before|exact Range].
refine(reached_trans _ _ _ _ _ _ _ Site);eapply reached_child;[eapply reached_child;[apply reached_root|exact Edge]|exact Edge2].
+intros tag v scratch frame Site Before Scratch Fm;eapply(Saved tag v scratch frame);[|exact Before|exact Scratch|exact Fm].
refine(reached_trans _ _ _ _ _ _ _ Site);eapply reached_child;[eapply reached_child;[apply reached_root|exact Edge]|exact Edge2].
Qed.
Import QBX QCD QCY.
Definition Ybip(p:prog 64):bool:=match p with panLang.Call _ f _=>bool_decide(f=strlit "frame_mem_release")|_=>false end.
Definition Ybiq p:=match p with Seq a _=>negb(Ybip a) |_=>negb(Ybip p)end&& (Ybhp p||Ybin p||YbMJ p).
Example consumer_excludes_writers:forallb(YaF Ybiq YmW)(functions guestAst)=true.
Proof. vm_compute;reflexivity. Qed.
Example consumer_excludes_initializers:forallb(YaF Ybiq YjX)(functions guestAst)=true.
Proof. vm_compute;reflexivity. Qed.
Theorem Ymi {F}(s u:state 64 F)p lower:mapped s ->base_addr s=n2w sourceBase ->YB QG.entry_call s lower ->YA QG.entry_call s lower ->Ybiq p=true ->reached QG.entry_call s p u ->lower<=clock u ->YZ u.
Proof.
apply(Yli Ybiq s u p lower consumer_excludes_writers consumer_excludes_initializers).
- reflexivity.
- reflexivity.
- vm_compute;reflexivity.
- destruct tag;reflexivity.
- intros tag tail;destruct tag;destruct tail;reflexivity.
Qed.
End Qci.
Module QdR.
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
Import Qao Qbb Qa6 Qgb.
Import Parameters.
Local Opaque Yi.
Local Opaque Yi.
Import ProtectedGlobal.
Import QaM Qar QvB Qav QG QkC QiP QBW Qtb QzD QfT.
Import FrameIterationWork Qa4.
Import QBy Qai Qci Qd8 Qbv Qoz.
Import alignment.
Definition Ybir(p:prog 64):bool:=match p with|Seq panLang.Skip(DecCall k One f[panLang.Const n]_)=>bool_decide(k=strlit "out") &&bool_decide(f=strlit "alloc") &&bool_decide(n=n2w 96) |_=>false end.
Example message_entry_excludes_writers:forallb(YaF Ybir YmW)(functions guestAst)=true.
Proof. vm_compute;reflexivity. Qed.
Example message_entry_excludes_setup:forallb(YaF Ybir YjX)(functions guestAst)=true.
Proof. vm_compute;reflexivity. Qed.
Theorem Ybis {F}(start s:state 64 F)lower:mapped start ->base_addr start=n2w sourceBase ->YB QG.entry_call start lower ->YA QG.entry_call start lower ->reached QG.entry_call start Ybe s ->lower<=clock s ->YZ s.
Proof.
intros M B U P At Bound.
refine(Yli Ybir start s Ybe lower message_entry_excludes_writers message_entry_excludes_setup eq_refl eq_refl _ _ _ M B U P eq_refl At Bound).
- vm_compute;reflexivity.
- destruct tag;reflexivity.
- intros tag tail;destruct tag;reflexivity.
Qed.
Lemma Y0x {F} key shape f args body(s t:state 64 F)value:evaluate(DecCall key shape f args body,s)=(Some(panSem.Return value),t) ->clock t<clock s.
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
Lemma Ybit {F} (s t:state 64 F)value:evaluate(Ybe,s)=(Some(panSem.Return value),t) ->clock t<clock s.
Proof.
intro Run;rewrite(proj1 wrapper_allocation)in Run;rewrite evaluate_eqn in Run;cbn[evaluate_body]in Run.
rewrite fix_clock_evaluate,(evaluate_eqn panLang.Skip)in Run.
eapply Y0x;exact Run.
Qed.
End QdR.
Module QDk.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Parameters.
Import QN QJ Qaq QbI Qpa Qdr Qea Qc7 Qch Qav QuP Qfe Qd8 Qbv Qbw Qad Qax.
Open Scope N_scope.
Local Opaque Yi evaluate.
Example output_suffix_floor_checks:check_marks[]Y5d=true/\ Yg5 Y5d=true/\ excludes_site YmI YFh Y5d=true.
Proof. vm_compute;repeat split;reflexivity. Qed.
Lemma Ybiu {F} (start t:state 64 F)value low:code start=Yi ->Ykg(Ylf low)start ->evaluate(Y5d,start)=(Some(panSem.Return value),t) ->Ykg(Ylf low)t.
Proof.
intros C Init Run;destruct output_suffix_floor_checks as(Marks&Pure&NoInitCode).
assert(NoInit:forall p s args,reached Y5d start p s ->YN p(strlit "mem_init")args ->False).
{ intros p s args At Here.
pose proof(YaU _ _(proj1(proj2 output_floor_checks))_ _ _ _ C NoInitCode At)as Absent.
destruct p;cbn[YN]in Here;try contradiction;destruct Here as[->_];discriminate Absent. }
assert(Saved:Ybdu Y5d start low 0).
{ apply(Ybdx _ _ _ C Marks);intros lower Earlier k sh tail u At Bound.
exact(Ybdq Y5d start lower(Ylf low)C(Y2o Y5d start low C NoInit lower Earlier)heap_observer observer_table Init Pure _ _ At eq_refl Bound). }
exact(Ybdn Y5d start 0(Ylf low)C(Y2o Y5d start low C NoInit 0 Saved) (Y5d,start) (reached_root _ _)Pure _ _ Run Logic.I(N.le_0_l _)Init).
Qed.
Theorem Ybiv {F}(s t:state 64 F)out:code s=Yi ->FLOOKUP(globals s)(strlit "heap_ptr")=Some(ValWord out) ->w2n out<=scratchStart ->evaluate(Ybe,s)=(Some(panSem.Return(ValWord out)),t) ->Ykg(Ylf(w2n out+96))t.
Proof.
intros C Heap Limit Run.
rewrite(proj1 wrapper_allocation)in Run;rewrite evaluate_eqn in Run;cbn[evaluate_body]in Run.
rewrite fix_clock_evaluate,(evaluate_eqn panLang.Skip)in Run.
destruct(Ybc _ _ _ _ _ _ _ _ Run)as(vs&pc&ls&rt&val&u&fin&Args&Look&Alloc&Tail& ->).
rewrite C in Look.
destruct(Yeb _ _ _ _ _ _ _ _ YeA Look)as(bytes&Vals&Arg& ->).
change(Some[ValWord(n2w 96:word 64)]=Some vs)in Args;rewrite Vals in Args;injection Args as<-.
destruct(YdX(set_locals ls(dec_clock s))u(n2w 96)val C Arg Alloc)as(base&At&Fits&Hi& -> &_&Changed).
change(FLOOKUP(globals s)(strlit "heap_ptr")=Some(ValWord base))in At;rewrite Heap in At;injection At as Eq;subst base.
lazymatch type of Tail with evaluate(_,?st)=_=>set(entry:=st)in*end.
assert(Entry:code entry=Yi)by(exact(eq_trans(evaluate_code_invariant _ _ _ _ Alloc)C)).
assert(Above:Ykg(Ylf(w2n out+96))entry).
{ unfold Ykg,Ylf,entry;cbn[set_locals set_var globals];rewrite Changed,FLOOKUP_UPDATE.
exists(Yab out(n2w 96));split;[reflexivity|].
apply Fits in Limit;exact(conj Limit Hi). }
exact(Ybiu entry fin(ValWord out) (w2n out+96)Entry Above Tail).
Qed.
Import Qoz.
Import alignment.
End QDk.
Module QHe.
Import Base.
Import string.
Import finite_map.
Import mlstring.
Import panLang.
Import panSem panProps.
Import QN QJ QbP QbF Qoz QaCo QG QGw QaO.
Local Opaque evaluate Yi.
Example system_frame_pair_exact:Ybfc=YbfL system_pair.
Proof. vm_compute;reflexivity. Qed.
Example system_copy_is_not_pair:Ybfe<>Ybfc.
Proof. vm_compute;discriminate. Qed.
Example system_copy_keeps_out:framed(strlit "out")Ybfe=true.
Proof. vm_compute;reflexivity. Qed.
Theorem Ybiw {F}(start s:state 64 F):code start=Yi ->reached QG.entry_call start(YbfU system_pair)s ->exists before,reached QG.entry_call start Ybfe before/\ reached QG.entry_call start Ybfd before/\ evaluate(Ybfe,before)=(None,s) /\ FLOOKUP(locals s)(strlit "out")=FLOOKUP(locals before)(strlit "out").
Proof.
intros C At;destruct system_pair_ancestry as[Pair Copy].
destruct(YkT _ _ _ _ _ Pair C At eq_refl)as(u&PairAt&Edge).
rewrite system_frame_pair_exact in Edge;unfold YbfL in Edge.
destruct(seq_child_cases _ _ _ _ _ Edge)as[[_ ->]|[Bad _]];[|discriminate Bad].
destruct(YkT _ _ _ _ _ Copy C PairAt eq_refl)as(v&AtCopy&Move).
rewrite system_copy_pair_shape in Move.
destruct(seq_child_cases _ _ _ _ _ Move)as[[Eq _]|[_ Run]].
- exfalso;apply system_copy_is_not_pair;symmetry;exact Eq.
- exists v;split.
+rewrite system_copy_pair_shape in AtCopy;eapply reached_child;[exact AtCopy|apply seq_left_run].
+split;[exact AtCopy|split;[exact Run|exact(Ybf _ _ system_copy_keeps_out _ _ _ Run Logic.I)]].
Qed.
End QHe.
Module QGH.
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
Import QN QT QU QJ QQ Qrl Qa7t Qbb QGw QaB Qad Qax Qaa QaA QaZ QaI QZ.
Open Scope N_scope.
Local Opaque evaluate Yi.
Definition Ybix:=Var Local(strlit "system_ret_n"):exp 64.
Definition Ybiy:=Var Local(strlit "system_ret"):exp 64.
Definition Ybiz off:=Op Add[Var Local(strlit "out");panLang.Const(n2w off)]:exp 64.
Definition Ybj0:=panLang.Call(Some(None,None))(strlit "memcpy") [Ybiy;panLang.Load One(Ybiz 40);Ybix].
Definition Ybj1:=Store(Ybiz 40)Ybiy.
Definition Ybj2:=DecCall(strlit "system_ret")One(strlit "alloc") [Op Add[Ybix;panLang.Const(n2w 8)]] (Seq Ybj0 Ybj1).
Example retention_checked:Ybfe=If(Cmp asm.Lower(panLang.Const(n2w 0))Ybix)Ybj2 panLang.Skip.
Proof. vm_compute;reflexivity. Qed.
Lemma Ybj3(table:fmap funname(list(varname*shape)*(prog 64*shape)))params body rt f(dst:word 64)(src:panSem.v 64)(len:word 64)ls sh p:FLOOKUP table f=Some(params,(body,rt)) ->lookup_code table f[ValWord dst;src;ValWord len]=Some(p,(ls,sh)) ->p=body/\ls=FUPDATE_LIST FEMPTY(List.combine(List.map fst params)[ValWord dst;src;ValWord len]).
Proof.
intros D;unfold lookup_code;rewrite D;destruct(_&&_)%bool;[|discriminate].
intros[= <- <- _];split;reflexivity.
Qed.
Example installed_retention_memcpy:FLOOKUP Yi(strlit "memcpy")=Some([(strlit "dst",One);(strlit "src",One);(strlit "n",One)], (Yh guestFn_memcpy,One)).
Proof. vm_compute;reflexivity. Qed.
Lemma Ybj4 {F} dst_exp src_exp len_exp(s t:state 64 F)dst len:mapped s ->eval s dst_exp=Some(ValWord dst) ->eval s len_exp=Some(ValWord len) ->w2n dst<=scratchStart ->evaluate(panLang.Call(Some(None,None))(strlit "memcpy")[dst_exp;src_exp;len_exp],s)=(None,t) ->YdV s t(w2n dst)(w2n len) /\locals t=locals s.
Proof.
intros M D N Size Run;pose proof(proj1 M)as C.
destruct(YbM _ _ _ _ _ Run Logic.I)as(vs&pc&ls&sh&val&z&Args&Look&Call&_& ->).
cbn[OPT_MMAP]in Args;rewrite D,N in Args;destruct(eval s src_exp)as[src|];[injection Args as<-|discriminate].
rewrite C in Look.
destruct(Ybj3 _ _ _ _ _ _ _ _ _ _ _ installed_retention_memcpy Look)as[-> ->].
lazymatch type of Call with evaluate(_,?st)=_=>set(entry:=st)in*end.
assert(Dst:Ya entry(strlit "dst")dst)by(unfold entry,Ya;cbn[set_locals locals list.ZIP list.MAP List.map];rewrite FLOOKUP_FUPDATE_LIST;reflexivity).
assert(Len:Ya entry(strlit "n")len)by(unfold entry,Ya;cbn[set_locals locals list.ZIP list.MAP List.map];rewrite FLOOKUP_FUPDATE_LIST;reflexivity).
assert(ME:mapped entry)by exact M.
assert(Fit:YX9 dst+32<dimword 64).
{ assert(Hi:scratchStart<=heapEnd+31)by(vm_compute;discriminate||reflexivity).
assert(Max:YX9 dst<=heapEnd+31)by(unfold YX9;apply N.max_lub;lia).
assert(Cap:heapEnd+63<dimword 64)by(vm_compute;reflexivity).
lia. }
pose proof(YbHQ entry z dst len val ME Dst Len ltac:(lia)Call)as End.
split;[|reflexivity];change(YdV entry z(w2n dst)(w2n len)).
apply(YX7 entry z dst(w2n len)val Dst);[rewrite n2w_w2n;exact Len|lia|lia|exact Call].
Qed.
Import Qbw.
Theorem Ybj5 {F}(s t:state 64 F)out hp:mapped s ->Ya s(strlit "out")out ->FLOOKUP(globals s)(strlit "heap_ptr")=Some(ValWord hp) ->w2n out+96<=w2n hp ->w2n hp<=scratchStart ->evaluate(Ybfe,s)=(None,t) ->forall off,off=80 \/off=88 ->Yl t out off=Yl s out off.
Proof.
intros M Out Heap Before High Run off Off.
rewrite retention_checked,evaluate_eqn in Run;cbn[evaluate_body eval]in Run.
destruct(eval s Ybix)as[[[len]| | ]|]eqn:Len;try discriminate Run.
cbn[ValWord]in Run;destruct(negb _)eqn:On in Run.
2:{ rewrite evaluate_eqn in Run;injection Run as<-;reflexivity. }
destruct(Yhp _ _ _ _ _ _ _ Run)as(vs&pc&ls&rt&val&z&u&Args&Look&Alloc&Rest& ->).
pose proof(proj1 M)as Code.
rewrite Code in Look.
destruct(Yeb _ _ _ _ _ _ _ _ YeA Look)as(bytes&_&Arg& ->).
pose proof(evaluate_code_invariant _ _ _ _ Alloc)as CZ.
destruct(YdX(set_locals ls(dec_clock s))z bytes val Code Arg Alloc)as(dst&H&Fits&Bound& -> &Mem&_).
change(FLOOKUP(globals s)(strlit "heap_ptr")=Some(ValWord dst))in H;rewrite Heap in H;injection H as<-.
lazymatch type of Rest with evaluate(_,?st)=_=>set(copy_start:=st)in*end.
destruct(Ya2 _ _ _ _ Rest)as(mid&Copy&Store).
assert(Mcopy:mapped copy_start).
{ unfold copy_start;apply(YI _(set_locals ls(dec_clock s))_ _ Alloc);exact M. }
assert(Dst:eval copy_start Ybiy=Some(ValWord hp)).
{ unfold copy_start;cbn[Ybiy eval lookup_kvar set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity. }
assert(Ln:eval copy_start Ybix=Some(ValWord len)).
{ unfold copy_start;cbn[Ybix eval lookup_kvar set_var set_locals locals]in Len|-*;rewrite FLOOKUP_UPDATE;exact Len. }
destruct(Ybj4 Ybiy _ Ybix copy_start mid hp len Mcopy Dst Ln High Copy)as(Outside&Loc).
assert(OutM:Ya mid(strlit "out")out).
{ unfold Ya;rewrite Loc;unfold copy_start;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact Out. }
assert(OutAt:eval mid(Ybiz 40)=Some(ValWord(out+n2w 40)%w)).
{ unfold Ybiz;exact(Ybg mid _ _(n2w 40)OutM). }
assert(Value:eval mid Ybiy=Some(ValWord hp)).
{ change(FLOOKUP(locals mid)(strlit "system_ret")=Some(ValWord hp));rewrite Loc;exact Dst. }
destruct(YbQ _ _ _ _ _ _ OutAt Value Store)as(_&_&Other).
assert(Fit:w2n out+96<=dimword 64).
{ transitivity(w2n hp);[exact Before|pose proof(w2n_lt hp);lia]. }
unfold Yl;change(memory u(out+n2w off)%w=memory s(out+n2w off)%w).
rewrite Other.
- rewrite Outside.
+unfold copy_start;change(memory z(out+n2w off)%w=memory s(out+n2w off)%w);exact(f_equal(fun m=>m(out+n2w off)%w)Mem).
+left;rewrite Yo by lia;lia.
- intro Eq;apply(f_equal w2n)in Eq;rewrite !Yo in Eq by lia;lia.
Qed.
End QGH.
Module Qdo.
Import Base Classical.
Import words.
Import string.
Import finite_map.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Parameters.
Import QN QJ Qaq Qdr Qea Qpa Qav Qfe Qe9 Qoz.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import string.
Import Ast.
Import Qc7.
Lemma YpQ {F} observer tail(caller s:state 64 F)p low: (forallb(YaF observer Qc7.writer_family)(functions guestAst)=true) ->code caller=Yi ->YD7 tail=true ->Ykg(Ylf low)caller ->reached tail caller p s ->observer p=true ->Ykg(Ylf low)s.
Proof.
intros Table C Q Init At Observe;unfold YD7 in Q.
apply Bool.andb_true_iff in Q as[Q NoInit];apply Bool.andb_true_iff in Q as[Marks Pure].
refine(YnQ tail caller low C _ observer Table Marks Pure Init p s At Observe).
intros sub u args Site Here.
pose proof(YaU _ _(proj1(proj2 output_floor_checks))_ _ _ _ C NoInit Site)as Absent.
destruct sub;cbn[YN]in Here;try contradiction;destruct Here as[->_];discriminate Absent.
Qed.
Definition Ybj6(p:prog 64):bool:=match p with|DecCall key One f[Const _]_=>bool_decide(f=strlit "alloc") && (bool_decide(key=strlit "t") ||bool_decide(key=strlit "l") ||bool_decide(key=strlit "nd")) |_=>false end.
Example factory_excludes_heap_primitives:forallb(YaF Ybj6 Qc7.writer_family)(functions guestAst)=true.
Proof. vm_compute;reflexivity. Qed.
End Qdo.
Module QaDY.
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
Import QN QT QU Qax QaB Qbw Qad QaP.
Open Scope N_scope.
Local Opaque evaluate Yi.
Lemma Ybj7 {F} key sh args tail(s t:state 64 F)ret:code s=Yi ->evaluate(DecCall key sh(strlit "alloc")args tail,s)=(Some(panSem.Return ret),t) ->exists base size(allocated final:state 64 F),FLOOKUP(globals s)(strlit "heap_ptr")=Some(ValWord base) /\ (w2n base<=w2n Yy ->w2n base+w2n size<=w2n(Yab base size)) /\ w2n(Yab base size)<=w2n Yy/\ memory allocated=memory s/\code allocated=Yi/\ globals allocated=globals s|+ (strlit "heap_ptr",ValWord(Yab base size)) /\ extra.OPT_MMAP(eval s)args=Some[ValWord size] /\ evaluate(tail,set_var key(ValWord base)(set_locals(locals s)allocated))=(Some(panSem.Return ret),final) /\ t=YcU s final key.
Proof.
intros C Run.
destruct(Ybc _ _ _ _ _ _ _ _ Run)as(vs&body&ls&rt&r&mid&fin&Args&Look&Alloc&Tail&Exit).
rewrite C in Look.
destruct(Yeb _ _ _ _ _ _ _ _ YeA Look)as(size& -> &N& ->).
pose proof(evaluate_code_invariant _ _ _ _ Alloc)as B.
destruct(YdX(set_locals ls(dec_clock s))mid size r C N Alloc)as(base&H&Reserve&Limit& -> &Mem&Globals).
exists base,size,mid,fin;repeat split;try assumption;exact(eq_trans B C).
Qed.
Definition Ybj8:=match Yh guestFn_lst_new with|DecCall _ _ _ _(DecCall _ _ _ _ tail)=>tail|_=>panLang.Skip end.
Definition Ybj9:=Panop Mul[Var Local(strlit "esz");Var Local(strlit "cap")]:exp 64.
Example fresh_list_syntax:Yh guestFn_lst_new=DecCall(strlit "l")One(strlit "alloc") [panLang.Const(n2w 24)] (DecCall(strlit "p")One(strlit "alloc") [Ybj9]Ybj8).
Proof. reflexivity. Qed.
Example fresh_list_fields_checked:init_fields(strlit "l") [strlit "p";strlit "cap"]24 Ybj8=true.
Proof. vm_compute;reflexivity. Qed.
Theorem YbjA {F} (s t:state 64 F)hp cap ret frame:code s=Yi ->FLOOKUP(globals s)(strlit "heap_ptr")=Some(ValWord hp) ->w2n hp<=w2n Yy ->Ya s(strlit "cap")cap ->evaluate(Yh guestFn_lst_new,s)=(Some(panSem.Return ret),t) ->owned_below frame hp ->holds frame(memory s) ->holds frame(memory t).
Proof.
intros C Heap Limit Cap Run Owned Saved.
rewrite fresh_list_syntax in Run.
destruct(Ybj7 _ _ _ _ _ _ _ C Run)as(header&bytes&init&fin&H&Room&Hi&Mem&Code&G&Arg&Tail& ->).
rewrite Heap in H;injection H as Same;subst header.
change(Some[ValWord(n2w 24:word 64)]=Some[ValWord bytes])in Arg;injection Arg as Same;subst bytes.
specialize(Room Limit);change(w2n(n2w 24:word 64))with 24 in Room.
set(body:=set_var(strlit "l")(ValWord hp)(set_locals(locals s)init))in*.
destruct(Ybj7 _ _ _ _ body fin ret Code Tail)as(buffer&len&u&v&Hp&R&Top&M&Cu&Gu&A&Fields& ->).
set(fields:=set_var(strlit "p")(ValWord buffer)(set_locals(locals body)u))in*.
assert(L:Ya fields(strlit "l")hp).
{ unfold fields,body,Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;reflexivity. }
assert(S:YzK[strlit "p";strlit "cap"]fields).
{ intros key[<-|[<-|[]]];unfold fields,body;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE; [exists(panSem.Word buffer);reflexivity|exists(panSem.Word cap);exact Cap]. }
assert(Fit:w2n hp+24<=dimword 64)by(pose proof(w2n_lt Yy);lia).
destruct(YaAM(strlit "l") [strlit "p";strlit "cap"]24 Ybj8 fresh_list_fields_checked fields v hp ret L S Fit Fields)as(_&_&Except).
change(holds frame(memory v)).
apply(YbCJ frame hp(memory s) (memory v));[|exact Owned|exact Saved].
intros a Below;rewrite(Except a ltac:(left;lia)).
unfold fields;change(memory u a=memory s a);rewrite M;unfold body;change(memory init a=memory s a);now rewrite Mem.
Qed.
End QaDY.
Module QaDZ.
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
Import QN QT QU Qax Qad QaP.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QaDY QbL Qao QaA Qbb.
Import Parameters.
Definition YbjB {F} (header:mlstring)size names p:=forall(s t:state 64 F)base hp ret frame,code s=Yi ->Ya s header base ->YzK names s ->FLOOKUP(globals s)(strlit "heap_ptr")=Some(ValWord hp) ->w2n base+size<=w2n hp ->w2n hp<=w2n Yy ->evaluate(p,s)=(Some(panSem.Return ret),t) ->owned_below frame base ->holds frame(memory s) ->holds frame(memory t).
Lemma YbjC {F} names key(s:state 64 F)w:YzK names s ->YzK(key::names)(set_var key(ValWord w)s).
Proof.
intros Old k In;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide(key=k))as[->|Different].
- exists(panSem.Word w);reflexivity.
- destruct In as[Same|In];[contradiction|exact(Old k In)].
Qed.
Lemma YbjD {F} header key(s:state 64 F)base val:key<>header ->Ya s header base ->Ya(set_var key val s)header base.
Proof.
intros Diff V;unfold Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide(key=header));congruence.
Qed.
Lemma YbjE {F} key e p(s t:state 64 F)ret:evaluate(Dec key One e p,s)=(Some(panSem.Return ret),t) ->exists w u,evaluate(p,set_var key(ValWord w)s)=(Some(panSem.Return ret),u) /\memory t=memory u.
Proof.
rewrite evaluate_eqn;cbn[evaluate_body];destruct(eval s e)as[v|];[|discriminate].
destruct(bool_decide _)eqn:Shape;[|discriminate];apply bool_decide_spec in Shape.
destruct(YfD v(eq_sym Shape))as[w ->].
destruct(evaluate(p,_))as[r u]eqn:B;intros[= -> <-];exists w,u;split;[exact B|reflexivity].
Qed.
Lemma YbjF {F} header size names key e p:key<>header ->@YbjB F header size(key::names)p -> @YbjB F header size names(Dec key One e p).
Proof.
intros Diff Next s t base hp ret frame C Pointer Scalars Hp Floor Limit Run Below Saved.
destruct(YbjE _ _ _ _ _ _ Run)as(w&u&Tail&Mem);rewrite Mem.
apply(Next(set_var key(ValWord w)s)u base hp ret frame C(YbjD _ _ _ _ _ Diff Pointer) (YbjC _ _ _ _ Scalars)Hp Floor Limit Tail Below Saved).
Qed.
Lemma YbjG {F} header size names key args p:key<>header ->@YbjB F header size(key::names)p -> @YbjB F header size names(DecCall key One(strlit "alloc")args p).
Proof.
intros Diff Next s t base hp ret frame C Pointer Scalars Hp Floor Limit Run Below Saved.
destruct(Ybj7 _ _ _ _ s t ret C Run)as(fresh&bytes&alloc&u&H&Fit&High&M&Ca&G&Arg&Tail& ->).
rewrite Hp in H;injection H as Eq;subst fresh;specialize(Fit Limit).
set(v:=set_locals(locals s)alloc)in*;set(entry:=set_var key(ValWord hp)v)in*.
change(holds frame(memory u)).
apply(Next entry u base(Yab hp bytes)ret frame Ca(YbjD _ _ _ _ _ Diff Pointer) (YbjC _ _ _ _ Scalars));try assumption.
- change(FLOOKUP(globals alloc)(strlit "heap_ptr")=Some(ValWord(Yab hp bytes)));rewrite G,FLOOKUP_UPDATE;reflexivity.
- lia.
- unfold entry,v;change(holds frame(memory alloc));now rewrite M.
Qed.
Lemma YbjH {F} header size names off e p:w2n off+8<=size ->scalar_field names e=true ->@YbjB F header size names p -> @YbjB F header size names(Seq(Store(Op Add[Var Local header;Const off])e)p).
Proof.
intros Offset Scalar Next s t base hp ret frame C Ptr Names Heap Floor Hi Run Below Hold.
destruct(YaAK _ _ _ Scalar Names)as(v&V).
assert(A:eval s(Op Add[Var Local header;Const off])=Some(ValWord(base+off)%w))by exact(Ybg s header base off Ptr).
destruct(YdA _ _ _ _ _(Ynh(Store(Op Add[Var Local header;Const off])e)eq_refl)Run)as(u&Store&Tail).
rewrite evaluate_eqn in Store;cbn[evaluate_body]in Store;rewrite A,V in Store.
cbn[ValWord flatten mem_stores]in Store;unfold mem_store in Store.
destruct(classical_dec _)in Store;[injection Store as<-|discriminate Store].
set(u:=set_memory(combin.UPDATE(base+off)%w v(memory s))s)in*.
refine(Next u t base hp ret frame C Ptr Names Heap Floor Hi Tail Below _).
eapply holds_local;[|exact Hold].
intros a T;unfold u;cbn[memory set_memory];rewrite combin.APPLY_UPDATE_THM;destruct(decide _)as[Alias|];[|reflexivity].
exfalso;specialize(Below a T);subst a.
unfold word_add in Below;rewrite w2n_n2w,N.mod_small in Below;[lia|pose proof(w2n_lt Yy);lia].
Qed.
Lemma YbjI {F} header size names e:@YbjB F header size names(panLang.Return e).
Proof.
intros s t base hp ret frame C Ptr Fields Heap Floor Hi Run Below Hold.
rewrite evaluate_eqn in Run;cbn[evaluate_body]in Run.
destruct(eval s e);[destruct(_<=?_)|];try discriminate Run.
injection Run as _<-;exact Hold.
Qed.
Lemma YbjJ {F} header size names key g(constant:word 64)p:key<>header ->@YbjB F header size names p -> @YbjB F header size names(Seq(If g(Assign Local key(Const constant))panLang.Skip)p).
Proof.
intros Diff Next s t base hp ret frame C Ptr Names Heap Floor Hi Run Below Hold.
rewrite evaluate_eqn in Run;cbn[evaluate_body]in Run;rewrite fix_clock_evaluate in Run.
rewrite(evaluate_eqn(If _ _ _))in Run;cbn[evaluate_body]in Run.
destruct(eval s g)as[[[w]| | ]|];try discriminate Run.
destruct(negb _)in Run.
- rewrite(evaluate_eqn(Assign _ _ _))in Run;cbn[evaluate_body eval]in Run.
destruct(is_valid_value _ _ _ _)in Run;[|discriminate].
assert(Scalars:YzK names(set_var key(ValWord constant)s)).
{ intros k In;apply(YbjC names key s constant Names k);right;exact In. }
exact(Next(set_var key(ValWord constant)s)t base hp ret frame C(YbjD _ _ _ _ _ Diff Ptr)Scalars Heap Floor Hi Run Below Hold).
- rewrite(evaluate_eqn panLang.Skip)in Run;exact(Next s t base hp ret frame C Ptr Names Heap Floor Hi Run Below Hold).
Qed.
Lemma YbjK {F} header names bytes tail(s t:state 64 F)hp ret frame: @YbjB F header(w2n bytes)names tail ->code s=Yi ->YzK names s ->FLOOKUP(globals s)(strlit "heap_ptr")=Some(ValWord hp) ->w2n hp<=w2n Yy ->evaluate(DecCall header One(strlit "alloc")[Const bytes]tail,s)=(Some(panSem.Return ret),t) ->owned_below frame hp ->holds frame(memory s) ->holds frame(memory t).
Proof.
intros Frame C Names Hp Limit Run Below Safe.
destruct(Ybj7 _ _ _ _ s t ret C Run)as(base&size&mid&fin&H&Fits&Hi&Mem&Code&G&Args&Tail& ->).
rewrite Hp in H;injection H as Eq;subst base.
change(Some[ValWord bytes]=Some[ValWord size])in Args;injection Args as Eq;subst size.
set(v:=set_locals(locals s)mid)in*;set(entry:=set_var header(ValWord hp)v)in*.
change(holds frame(memory fin)).
apply(Frame entry fin hp(Yab hp bytes)ret frame Code);try assumption.
- unfold entry,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide(header=header));congruence.
- intros k In;apply(YbjC names header v hp Names k);right;exact In.
- unfold entry,v;cbn[set_var set_locals globals];rewrite G,FLOOKUP_UPDATE;reflexivity.
- exact(Fits Limit).
- unfold entry,v;change(holds frame(memory mid));now rewrite Mem.
Qed.
End QaDZ.
Module QaDa.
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
Import QN QT QU Qad QaP.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QbL Qao Qbb.
Import Parameters.
Import QaDZ.
Definition YbjL:=match Yh guestFn_htab_new with|DecCall _ _ _[panLang.Const n]_=>n|_=>n2w 0 end.
Definition YbjM:=match Yh guestFn_htab_new with|DecCall _ _ _ _ q=>q|_=>panLang.Skip end.
Example new_table_entry:Yh guestFn_htab_new=DecCall(strlit "t")One(strlit "alloc")[panLang.Const YbjL]YbjM.
Proof. reflexivity. Qed.
Lemma YbjN {F}: @YbjB F(strlit "t") (w2n YbjL)[strlit "key_len";strlit "cap"]YbjM.
Proof.
cbv[YbjM Yh guestFn_htab_new body].
repeat first[solve[apply YbjI]|apply YbjJ;[discriminate|]|apply YbjF;[discriminate|]|apply YbjG;[discriminate|]|apply YbjH;[vm_compute;discriminate||reflexivity|vm_compute;reflexivity|]].
Qed.
Theorem YbjO {F} (s t:state 64 F)hp key_len cap ret frame:code s=Yi ->FLOOKUP(globals s)(strlit "heap_ptr")=Some(ValWord hp) ->w2n hp<=w2n Yy ->Ya s(strlit "key_len")key_len ->Ya s(strlit "cap")cap ->evaluate(Yh guestFn_htab_new,s)=(Some(panSem.Return ret),t) ->owned_below frame hp ->holds frame(memory s) ->holds frame(memory t).
Proof.
intros C Heap Limit Key Cap Run Below Safe;rewrite new_table_entry in Run.
apply(YbjK(strlit "t") [strlit "key_len";strlit "cap"]YbjL YbjM s t hp ret frame YbjN C);try assumption.
intros k[<-|[<-|[]]];[exists(panSem.Word key_len);exact Key|exists(panSem.Word cap);exact Cap].
Qed.
End QaDa.
Module Qht.
Import Base.
Import words.
Import panSem.
Import QaP QZ Qaa.
Open Scope N_scope.
Definition Y0C(out scratch frame:word 64):heap_assertion:=YbCH(Yja(out+n2w 80)%w(Word scratch)) (Yja(out+n2w 88)%w(Word frame)).
Lemma YbjP {F} (s:state 64 F)out scratch frame:w2n out+96<=dimword 64 ->holds(Y0C out scratch frame)(memory s) <->Yl s out 80=Word scratch/\Yl s out 88=Word frame.
Proof.
intro Fit;cbn[Y0C YbCH Yja holds cells];split;[tauto|].
intros[Scratch Frame];split;[|exact(conj Scratch Frame)].
intros a L R;rewrite L in R;apply(f_equal w2n)in R;rewrite !Yo in R by lia;lia.
Qed.
Lemma YbjQ out scratch frame frontier:w2n out+96<=w2n frontier ->owned_below(Y0C out scratch frame)frontier.
Proof.
intros Fits a In;cbn[Y0C YbCH Yja cells]in In.
destruct In as[->| ->];rewrite Yo by(pose proof(w2n_lt frontier);lia);lia.
Qed.
End Qht.
Module QaDb.
Import Base Classical.
Import words.
Import string.
Import finite_map.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Parameters.
Import QN QQ QU QJ Qaf Qaq Qdr Qea Qpa Qav Qfe Qe9 Qgg QfV Qbv Qd8 QdR QDk QGw QHe QGH Qoz QbF Qai QG QZ Qac.
Open Scope N_scope.
Local Opaque evaluate Yi.
Lemma YbjR {F} tail(caller s:state 64 F)p low:code caller=Yi ->YD7 tail=true ->Ykg(Ylf low)caller ->reached tail caller p s ->Ybfz p=true ->Ykg(Ylf low)s.
Proof.
intros C Q Init At Observe;unfold YD7 in Q.
apply Bool.andb_true_iff in Q as[Q NoInit];apply Bool.andb_true_iff in Q as[Marks Pure].
refine(YnQ tail caller low C _ Ybfz(proj2 output_retention_observer_checked)Marks Pure Init p s At Observe).
intros sub u args Site Here.
pose proof(YaU _ _(proj1(proj2 output_floor_checks))_ _ _ _ C NoInit Site)as Absent.
destruct sub;cbn[YN]in Here;try contradiction;destruct Here as[->_];discriminate Absent.
Qed.
Lemma YbjS flag:output_flow flag Ybfd=true ->flag=true.
Proof. destruct flag;[reflexivity|vm_compute;discriminate]. Qed.
Theorem YbjT {F} (start s:state 64 F):mapped start ->base_addr start=n2w sourceBase ->reached QG.entry_call start(YbfU system_pair)s ->YB QG.entry_call start(clock s+1) ->YA QG.entry_call start(clock s+1) ->exists before out entry returned,reached QG.entry_call start Ybe entry/\ evaluate(Ybe,entry)=(Some(panSem.Return(ValWord out)),returned) /\ clock before<=clock returned/\ reached QG.entry_call start Ybfd before/\ reached QG.entry_call start Ybfe before/\ evaluate(Ybfe,before)=(None,s) /\ Ya before(strlit "out")out/\Ya s(strlit "out")out/\ (forall off,off=80 \/off=88 ->Yl s out off=Yl before out off).
Proof.
intros M B At Earlier Saved;pose proof(proj1 M)as C.
destruct(Ybiw start s C At)as(before&CopyAt&ParentAt&Copy&Slots).
destruct(YbgB QG.entry_call start C eq_refl eq_refl _ _ ParentAt)as(flag&Check&Trace).
destruct(Trace(YbjS flag Check))as(out&entry&returned&tail&caller&Out&Entry&Return&Time&Code&Global&Conditions&Tail).
pose proof(evaluate_clock _ _ _ _ Copy)as ClockCopy.
pose proof(Ybit _ _ _ Return)as ClockWrapper.
destruct(Ybis start entry(clock s+1)M B Earlier Saved Entry ltac:(lia))as(hp&fp&sp& (Heap&_) &_&High&_).
pose proof(Yzc entry returned(ValWord out) (YJ _ _ C _ _ Entry)Return)as(base&Same&Hp&_).
injection Same as Eq;subst base;rewrite Heap in Hp;injection Hp as Eq;subst hp.
assert(Init:Ykg(Ylf(w2n out+96))caller).
{ unfold Ykg;rewrite Global.
exact(Ybiv entry returned out(YJ _ _ C _ _ Entry)Heap High Return). }
assert(TailCopy:reached tail caller Ybfe before).
{ rewrite system_copy_pair_shape in Tail;eapply reached_child;[exact Tail|apply seq_left_run]. }
destruct(YbjR tail caller before Ybfe(w2n out+96)Code Conditions Init TailCopy(proj1 output_retention_observer_checked))as(floor&AtFloor&Lower&Upper).
exists before,out,entry,returned;repeat split;try assumption.
- unfold Ya;rewrite Slots;exact Out.
- exact(Ybj5 before s out floor(path_mapped _ _ _ _ M CopyAt)Out AtFloor Lower Upper Copy).
Qed.
End QaDb.
Module QmM.
Import Base Classical.
Import string.
Import words.
Import finite_map.
Import mlstring.
Import panLang.
Import panSem.
Import Ast.
Import Parameters.
Import QN QT QU QJ QG QaP.
Open Scope N_scope.
Local Opaque guestAst Yi evaluate.
Inductive fresh_constructor:=ListHeader|HashTableHeader|TrieBranch.
Definition YbjU k:=Yh(match k with|ListHeader=>guestFn_lst_new|HashTableHeader=>guestFn_htab_new|TrieBranch=>guestFn_node_new_branch end).
Definition YbjV {F} k(s:state 64 F):=match k with|ListHeader=>exists cap,Ya s(strlit "cap")cap|HashTableHeader=>exists keylen cap,Ya s(strlit "key_len")keylen/\Ya s(strlit "cap")cap|TrieBranch=>True end.
Import Qoz.
Import list.
Import QbL Qak.
Definition YbjW k:=strlit(match k with|ListHeader=>"lst_new" |HashTableHeader=>"htab_new" |TrieBranch=>"node_new_branch" end).
Lemma YbjX(tab:fmap funname(list(varname*shape)*(prog 64*shape)))f key1 key2 expected ret(args:list(panSem.v 64))body ls sh:key1<>key2 ->FLOOKUP tab f=Some([(key1,One);(key2,One)],(expected,ret)) ->lookup_code tab f args=Some(body,(ls,sh)) ->body=expected/\exists a b,FLOOKUP ls key1=Some(ValWord a) /\FLOOKUP ls key2=Some(ValWord b).
Proof.
intros Diff D;unfold lookup_code;rewrite D;destruct(_&&_)%bool eqn:Check;[|discriminate].
intros[= -> <- _];apply Bool.andb_true_iff in Check as[_ Shape];apply bool_decide_spec in Shape.
destruct args as[|v args];[inversion Shape|].
inversion Shape as[|x y xs ys V Tail];subst.
destruct args as[|u rest];[inversion Tail|].
inversion Tail as[|x y xs ys U End];subst;inversion End;subst.
destruct(YfD v(eq_sym V))as[a ->].
destruct(YfD u(eq_sym U))as[b ->].
split;[reflexivity|exists a,b;split];cbn[ZIP MAP List.map FUPDATE_LIST].
- change(FLOOKUP((FEMPTY|+ (key1,ValWord a)) |+ (key2,ValWord b))key1=Some(ValWord a)).
rewrite !FLOOKUP_UPDATE;destruct(decide(key2=key1)),(decide(key1=key1));congruence.
- change(FLOOKUP((FEMPTY|+ (key1,ValWord a)) |+ (key2,ValWord b))key2=Some(ValWord b)).
rewrite FLOOKUP_UPDATE;destruct(decide(key2=key2));congruence.
Qed.
Lemma YbjY {F} k(s:state 64 F)args p ls sh:code s=Yi ->QJ.entry_call s(YbjW k)args p ls sh ->p=YbjU k/\YbjV k(set_locals ls(dec_clock s)).
Proof.
intros C(values&Eval&Look&Tick);rewrite C in Look;destruct k;cbn[YbjW YbjU]in Look|-*.
- assert(D:FLOOKUP Yi(strlit "lst_new")=Some([(strlit "esz",One);(strlit "cap",One)],(Yh guestFn_lst_new,One)))by(vm_compute;reflexivity).
destruct(YbjX Yi(strlit "lst_new") (strlit "esz") (strlit "cap") (Yh guestFn_lst_new)One values p ls sh ltac:(discriminate)D Look)as[-> (esz&cap&A&B)].
exact(conj eq_refl(ex_intro _ cap B)).
- assert(D:FLOOKUP Yi(strlit "htab_new")=Some([(strlit "key_len",One);(strlit "cap",One)],(Yh guestFn_htab_new,One)))by(vm_compute;reflexivity).
destruct(YbjX Yi(strlit "htab_new") (strlit "key_len") (strlit "cap") (Yh guestFn_htab_new)One values p ls sh ltac:(discriminate)D Look)as[-> (len&cap&A&B)].
exact(conj eq_refl(ex_intro _ len(ex_intro _ cap(conj A B)))).
- assert(D:FLOOKUP Yi(strlit "node_new_branch")=Some([],(Yh guestFn_node_new_branch,One)))by(vm_compute;reflexivity).
rewrite<-C in Look.
exact(conj(Yak s(strlit "node_new_branch")values[] (Yh guestFn_node_new_branch)One p ls sh C D Look)Logic.I).
Qed.
End QmM.
Module Qgv.
Import Base Classical.
Import words.
Import finite_map.
Import panLang.
Import panSem panProps.
Import QJ.
Open Scope N_scope.
Local Opaque evaluate.
Lemma YbjZ {F} p(s:state 64 F) :clock(snd(evaluate(p,s))) <=clock s.
Proof.
destruct(evaluate(p,s))as[r t]eqn:Run. exact(evaluate_clock _ _ _ _ Run).
Qed.
Local Ltac resume_entry H:=destruct H as(vs&Args&Lookup&Nonzero);rewrite Args,Lookup, (proj2(N.eqb_neq _ _)Nonzero),fix_clock_evaluate.
Local Ltac later_clock:=lazymatch goal with| |- clock(snd(evaluate(?p,?s))) <= ?bound=>etransitivity; [apply(YbjZ p s)|cbn[snd clock set_var set_locals set_clock];reflexivity]end.
  Lemma YFm {F} p(s:state 64 F)q u:child_run p s q u ->clock(snd(evaluate(p,s))) <=clock(snd(evaluate(q,u))).
Proof.
intros Edge. destruct Edge;rewrite(evaluate_eqn _)at 1;cbn[evaluate_body];try rewrite fix_clock_evaluate.
- rewrite H. rewrite(proj2(bool_decide_spec _)H0).
change(set_var x val s)with(set_locals(locals s|+ (x,val))s).
destruct(evaluate(p,set_locals(locals s|+ (x,val))s));reflexivity.
- destruct(evaluate(p,s))as[[res|]next].
+reflexivity.
+apply(YbjZ q next).
- now rewrite H.
- rewrite H. cbn[ValWord]. now destruct(negb _).
- resume_entry H.
destruct(evaluate(body,set_locals ls(dec_clock s)))as[[res|]next]; [destruct res|];try reflexivity.
+destruct(negb _); [reflexivity|].
destruct kind as[[[[k name]|]handler]|];try reflexivity.
destruct(is_valid_value _ _ _ _);destruct k;reflexivity.
+destruct kind as[[dst[[tag[key handler]]|]]|];try reflexivity.
destruct(bool_decide _); [|reflexivity].
destruct(FLOOKUP(eshapes s)_); [|reflexivity].
destruct(_&&_)%bool; [|reflexivity].
later_clock.
- resume_entry H.
destruct(evaluate(body,set_locals ls(dec_clock s)))as[[res|]next]; [destruct res|];try reflexivity.
destruct(_&&_)%bool; [|reflexivity].
destruct(evaluate(q,_))as[rr finish]eqn:Tail.
pose proof(evaluate_clock _ _ _ _ Tail)as Clock.
exact Clock.
- rewrite H. cbn[ValWord]. assert(Nonzero:bool_decide(w=n2w 0) =false).
{ destruct(bool_decide _)eqn:Zero; [apply bool_decide_spec in Zero;contradiction|reflexivity]. }
rewrite Nonzero, (proj2(N.eqb_neq _ _)H1).
cbn[negb].
destruct(evaluate(p,dec_clock s))as[[res|]next]; [destruct res|];try reflexivity;apply(YbjZ _ next).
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
Theorem Yxf {F} root(start:state 64 F)p s:reached root start p s ->clock(snd(evaluate(root,start))) <=clock s.
Proof.
intros Path.
assert(Bound:clock(snd(evaluate(root,start))) <=clock(snd(evaluate(p,s)))).
{ induction Path; [reflexivity|].
eapply N.le_trans; [exact IHPath|exact(YFm _ _ _ _ H)]. }
eapply N.le_trans; [exact Bound|].
destruct(evaluate(p,s))as[r t]eqn:Run. exact(evaluate_clock _ _ _ _ Run).
Qed.
End Qgv.
Module Qhl.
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
Import QN QT QU Qax QQ Qaj QcZ QaO QaP Qad Qbw Qaa Qh5 Qge Qeg Qdz Qbe QaN Qae.
Open Scope N_scope.
Local Opaque evaluate Yi.
Local Abbreviation YhC:= (Yh guestFn_alloc).
Lemma Ybja {F} key sh args tail(s t:state 64 F)r:code s=Yi ->evaluate(DecCall key sh(strlit "alloc")args tail,s) = (r,t) -> (forall a,memory t a=memory s a) \/exists size ls v mid last,extra.OPT_MMAP(eval s)args=Some[ValWord size] /\ Ya(set_locals ls(dec_clock s)) (strlit "n")size/\ evaluate(YhC,set_locals ls(dec_clock s)) = (Some(panSem.Return v),mid) /\ evaluate(tail,set_var key v(set_locals(locals s)mid)) = (r,last) /\ memory t=memory last/\ (forall a,memory mid a=memory s a).
Proof.
intros Code Run. rewrite evaluate_eqn in Run. cbn[evaluate_body]in Run.
destruct(extra.OPT_MMAP _ _)as[vs|]eqn:Args; [|injection Run as<- <-;now left].
destruct(lookup_code _ _ _)as[[body[ls rt]]|]eqn:Lookup; [|injection Run as<- <-;now left].
destruct(clock s=? 0); [injection Run as<- <-;now left|].
rewrite fix_clock_evaluate in Run.
rewrite Code in Lookup.
destruct(Yeb _ _ _ _ _ _ _ _ YeA Lookup)as(size& -> &Param& ->).
destruct(evaluate(YhC,_))as[res mid]eqn:Allocated.
assert(Mem:forall a,memory mid a=memory s a).
{ intro a. apply(Ybfs YhC(set_locals ls(dec_clock s))mid res a).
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
Variables(YbAy:mlstring) (width:N).
Definition Ybjb {F} p:=forall(s t:state 64 F)tab r,mapped s ->Ya s YbAy tab ->w2n tab+width<=dimword 64 ->evaluate(p,s) = (r,t) ->forall a,w2n a+8<=w2n tab ->memory t a=memory s a.
Lemma Ybjc {F} e: @Ybjb F(panLang.Return e).
Proof.
intros s t tab r _ _ _ Run a _.
rewrite evaluate_eqn in Run. cbn[evaluate_body]in Run.
destruct(eval s e); [destruct(_<=? _)in Run|];injection Run as _<-;reflexivity.
Qed.
Lemma Ybjd {F} k sh e q:k<>YbAy -> @Ybjb F q -> @Ybjb F(Dec k sh e q).
Proof.
intros Name Tail s t tab r Map Ptr Fit Run a Below.
rewrite evaluate_eqn in Run. cbn[evaluate_body]in Run.
destruct(eval s e)as[v|]; [|injection Run as _<-;reflexivity].
destruct(bool_decide _); [|injection Run as _<-;reflexivity].
destruct(evaluate(q,_))as[rr last]eqn:Body. injection Run as<- <-.
exact(Tail(set_var k v s)last tab rr Map(Yat _ _ _ _ _ Name Ptr)Fit Body a Below).
Qed.
Lemma Ybje {F} k sh args q:k<>YbAy -> @Ybjb F q -> @Ybjb F(DecCall k sh(strlit "alloc")args q).
Proof.
intros Name Tail s t tab r Map Ptr Fit Run a Below.
destruct(Ybja k sh args q s t r(proj1 Map)Run)as[Keep|(size&ls&v&mid&last&_&_&Alloc&Execute&Memory&Keep)].
- exact(Keep a).
- rewrite Memory.
set(entry:=set_var k v(set_locals(locals s)mid))in*.
assert(EPtr:Ya entry YbAy tab)by(apply Yat; [exact Name|exact Ptr]).
assert(EMap:mapped entry)by exact(YI _(set_locals ls(dec_clock s))_ _ Alloc Map).
rewrite(Tail entry last tab r EMap EPtr Fit Execute a Below).
exact(Keep a).
Qed.
Lemma Ybjf {F} e off q:off<width -> @Ybjb F q -> @Ybjb F(Seq(Store(increment YbAy(n2w off))e)q).
Proof.
intros Offset Tail s t tab r Map Ptr Fit Run a Below.
rewrite evaluate_eqn in Run. cbn[evaluate_body]in Run. rewrite fix_clock_evaluate in Run.
destruct(evaluate(Store(increment YbAy(n2w off))e,s))as[rr next]eqn:Write.
destruct rr as[res|].
- injection Run as<- <-. rewrite evaluate_eqn in Write. cbn[evaluate_body]in Write.
rewrite(Ybg _ _ _ _ Ptr)in Write. cbn[ValWord]in Write.
destruct(eval s e); [|injection Write as _<-;reflexivity].
destruct(mem_stores _ _ _ _)in Write; [discriminate Write|].
injection Write as _<-. reflexivity.
- assert(NextPtr:Ya next YbAy tab)by(unfold Ya;rewrite(proj1(Ybm _ _ _ _ Write));exact Ptr).
rewrite(Tail next t tab r(YI _ _ _ _ Write Map)NextPtr Fit Run a Below).
eapply(Ys6 s next _ _(tab+n2w off)%w(w2n tab)Map(Ybg _ _ _ _ Ptr)); [rewrite Yo by lia;lia|exact Write|lia].
Qed.
Lemma Ybjg {F} head q:Ymw no_reads head=true ->QaO.framed YbAy head=true -> @Ybjb F q -> @Ybjb F(Seq head q).
Proof.
intros Read Frame Tail s t tab r Map Ptr Fit Run a Below.
rewrite evaluate_eqn in Run. cbn[evaluate_body]in Run. rewrite fix_clock_evaluate in Run.
destruct(evaluate(head,s))as[rr next]eqn:First.
pose proof(f_equal fst(Ygp _(@YhH F)_ Read _ _ _(proj1 Map)First))as Same.
destruct rr.
- injection Run as<- <-. exact(f_equal(fun m=>m a)Same).
- assert(NextPtr:Ya next YbAy tab)by(unfold Ya;rewrite(QaO.Ybf _ _ Frame _ _ _ First Logic.I);exact Ptr).
rewrite(Tail next t tab r(YI _ _ _ _ First Map)NextPtr Fit Run a Below).
exact(f_equal(fun m=>m a)Same).
Qed.
End RecordPrefix.
Definition Ybjh {F}:=@Ybjb(strlit "t")88 F.
Lemma Ybji {F} e: @Ybjh F(panLang.Return e).
Proof. exact(@Ybjc(strlit "t")88 F e). Qed.
Lemma Ybjj {F} k sh e q:k<>strlit "t" -> @Ybjh F q -> @Ybjh F(Dec k sh e q).
Proof. exact(@Ybjd(strlit "t")88 F k sh e q). Qed.
Lemma Ybjk {F} k sh args q:k<>strlit "t" -> @Ybjh F q -> @Ybjh F(DecCall k sh(strlit "alloc")args q).
Proof. exact(@Ybje(strlit "t")88 F k sh args q). Qed.
Lemma Ybjl {F} e off q:off<88 -> @Ybjh F q -> @Ybjh F(Seq(Store(increment(strlit "t") (n2w off))e)q).
Proof. exact(@Ybjf(strlit "t")88 F e off q). Qed.
Lemma Ybjm {F} head q:Ymw no_reads head=true ->QaO.framed(strlit "t")head=true -> @Ybjh F q -> @Ybjh F(Seq head q).
Proof. exact(@Ybjg(strlit "t")88 F head q). Qed.
Lemma Ybjn {F} : @Ybjh F constructor_tail.
Proof.
unfold constructor_tail,Yh. cbn[guestFn_htab_new body].
repeat first[apply Ybji|apply Ybjj; [discriminate|]|apply Ybjk; [discriminate|]|lazymatch goal with|- Ybjh(Seq(Store(Op asm.Add[_;Const(n2w ?off)]) ?e) ?q) =>apply(Ybjl e off q); [vm_compute;reflexivity|]end|apply Ybjm; [reflexivity|reflexivity|]].
Qed.
Theorem Ybjo {F} (s t:state 64 F)hp r a:mapped s ->Yn s hp ->w2n hp<=w2n Yy ->w2n a+8<=w2n hp ->evaluate(Yh guestFn_htab_new,s) = (r,t) ->memory t a=memory s a.
Proof.
intros Map Heap Limit Below Run.
change(evaluate(DecCall(strlit "t")One(strlit "alloc") [Const(n2w 88)]constructor_tail,s) = (r,t))in Run.
destruct(Ybja _ _ _ _ s t r(proj1 Map)Run)as[Keep|(size&ls&val&mid&last&Args&Param&Alloc&Tail&Memory&Keep)].
- exact(Keep a).
- change(Some[ValWord(n2w 88:word 64)] =Some[ValWord size])in Args.
injection Args as<-.
destruct(YdX(set_locals ls(dec_clock s))mid(n2w 88)val(proj1 Map)Param Alloc)as(base&Base&Size&_& -> &_&_).
change(Yn s base)in Base. unfold Yn in Heap,Base.
rewrite Heap in Base. injection Base as<-.
specialize(Size Limit).
change(w2n(n2w 88:word 64))with 88 in Size.
assert(Fit:w2n hp+88<=dimword 64)by(pose proof(w2n_lt(Yab hp(n2w 88)));lia).
rewrite Memory.
set(entry:=set_var(strlit "t") (ValWord hp) (set_locals(locals s)mid))in*.
rewrite(Ybjn entry last hp r(YI _(set_locals ls(dec_clock s))_ _ Alloc Map) (YaT _ _ _)Fit Tail a Below).
exact(Keep a).
Qed.
Import QJ QmM.
Import Qgv.
End Qhl.
Module Qnk.
Import Base Classical.
Import words.
Import string.
Import finite_map.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Parameters.
Import QN QJ Qav Qoz.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import string.
Import Ast.
Import Qc7 QT.
Definition Ybjp(p:prog 64) :=match p with Dec key _ _ _=>bool_decide(key=strlit "klen") |_=>false end.
Example setter_floor_checked:forallb(YaF Ybjp Qc7.writer_family)(functions guestAst)=true.
Proof. vm_compute;reflexivity. Qed.
End Qnk.
Module QaDc.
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
Import QT QU QN QAZ QZ.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import Qh5 Qaa Qad Qa1 QaA QN QT Qh4 QsX Qa6 Qbe QaZ Qao Qbb Qgn Qe2 QeM QaL Qs2 QdL QaAs QDv.
Lemma Ybjq {F} (s t:state 64 F)tab keys(nodes:word 64)idx stride size:code s=Yi ->Ya s(strlit "t")tab ->memaddrs s(tab+n2w 32)%w ->Yl s tab 32=panSem.Word keys ->Ya s(strlit "n") (n2w idx) ->Ya s(strlit "stride") (n2w stride) ->Ya s(strlit "klen") (n2w size) ->w2n tab+88<=w2n keys ->w2n keys+idx*stride+size<=w2n nodes ->w2n keys+idx*stride<dimword 64 ->size+32<dimword 64 ->evaluate(YaZB,s)=(None,t) ->forall a,(w2n a+8<=w2n keys+idx*stride \/w2n keys+idx*stride+size<=w2n a) ->memory t a=memory s a.
Proof.
intros C T Dom Key I Str Len Below Above Addr Fit Run.
assert(D:eval s Y1S=Some(ValWord(keys+n2w(idx*stride))%w)).
{ unfold Y1S;cbn[eval extra.OPT_MMAP];rewrite(Ydt _ _ _ _ T Dom Key),I,Str.
change(Some(ValWord(keys+((n2w idx*n2w stride)+n2w 0))%w)=Some(ValWord(keys+n2w(idx*stride))%w)).
rewrite(proj1 WORD_ADD_0),word_mul_n2w;reflexivity. }
pose proof(Yo keys(idx*stride)Addr)as Address.
destruct(copy_call_range s t Y1S(Var Local(strlit "key")) (Var Local(strlit "klen"))_ size C D Len Fit ltac:(rewrite Address;pose proof(w2n_lt nodes);lia)Run)as(Loc&O).
intros a Outside;apply O;rewrite Address;exact Outside.
Qed.
Theorem Ybjr {F} (s t:state 64 F)tab idx size stride keys nodes order pos cap value ret:code s=Yi ->Ya s(strlit "t")tab ->Ya s(strlit "n")idx ->FLOOKUP(locals s) (strlit "value")=Some(Val value) ->YzU s tab idx size stride keys nodes order pos cap ->evaluate(Y1Q,s)=(Some(panSem.Return ret),t) ->forall a,(w2n a+8<=w2n keys+w2n idx*stride \/w2n keys+w2n idx*stride+size<=w2n a) -> ~YW8 nodes idx a ->a<>YfR order pos ->a<>(tab+n2w 24)%w ->memory t a=memory s a.
Proof.
intros Code T I V(Ranges&Ix&Bound&Low&Room&Small&Len&Str&Key&Nodes&Count&Ord)Run.
destruct(returned_decl _ _ _ _ _ _ _ Run)as(len&last&Read&Tail& ->).
rewrite(Ydt _ _ _ _ T(proj1 Len) (proj2 Len))in Read;injection Read as<-.
set(one:=set_var(strlit "klen") (ValWord(n2w size))s)in*.
assert(T1:Ya one(strlit "t")tab)by(apply Yat;[discriminate|exact T]).
destruct(returned_decl _ _ _ _ _ _ _ Tail)as(w&fin&Read&Body& ->).
rewrite(Ydt _ _ _ _ T1(proj1 Str) (proj2 Str))in Read;injection Read as<-.
set(two:=set_var(strlit "stride") (ValWord(n2w stride))one)in*.
assert(T2:Ya two(strlit "t")tab)by(apply Yat;[discriminate|exact T1]).
assert(I2:Ya two(strlit "n")idx)by(repeat(apply Yat;[discriminate|]);exact I).
assert(K2:Ya two(strlit "klen") (n2w size))by(apply Yat;[discriminate|apply YaT]).
destruct(YdA _ _ _ _ _(Ynh YaZB eq_refl)Body)as(u&Copy&Stores).
assert(Id:Ya two(strlit "n") (n2w(w2n idx)))by(now rewrite n2w_w2n).
destruct(YaZC two u tab keys nodes(w2n idx)stride size Code T2(proj1 Key) (proj2 Key)Id(YaT _ _ _)K2 Low Room ltac:(pose proof(w2n_lt nodes);lia)Small Copy)as(Lu&Hu&Upper&_).
pose proof(proj1(evaluate_invariants _ _ _ _ Copy))as Du.
assert(Slots:forall f x,f+8<=88 ->Yao s tab f x ->Yao u tab f x).
{ intros f x B(D&C);split;[rewrite Du|rewrite Hu by exact B];assumption. }
assert(Vu:FLOOKUP(locals u) (strlit "value")=Some(Val value))by(rewrite Lu;unfold two,one;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;exact V).
intros a Outside Out Dist CountDist.
transitivity(memory u a).
2:{ exact(Ybjq two u tab keys nodes(w2n idx)stride size Code T2(proj1 Key) (proj2 Key)Id(YaT _ _ _)K2 Low Room ltac:(pose proof(w2n_lt nodes);lia)Small Copy a Outside). }
exact(YbYH u fin tab nodes idx(n2w size)value pos order cap ret Ranges Ix Bound ltac:(unfold Ya;rewrite Lu;exact T2)ltac:(unfold Ya;rewrite Lu;exact I2)ltac:(unfold Ya;rewrite Lu;exact K2)Vu(Slots 40 _ ltac:(lia)Nodes) (Slots 24 _ ltac:(lia)Count) (Slots 48 _ ltac:(lia)Ord)Stores a Out Dist CountDist).
Qed.
Import Qmw.
Theorem Ybjs {F} (s t:state 64 F)tab idx size stride keys nodes order pos cap value ret:code s=Yi ->Ya s(strlit "t")tab ->Ya s(strlit "n")idx ->FLOOKUP(locals s)(strlit "value")=Some(Val value) ->YzU s tab idx size stride keys nodes order pos cap ->evaluate(Y1Q,s)=(Some(panSem.Return ret),t) ->forall a,w2n a+8<=w2n keys ->a<>(tab+n2w 24)%w ->memory t a=memory s a.
Proof.
intros Code T I V Layout Run a Before Count.
pose proof Layout as((H&NRoom&ORoom) &Ix&Pos&Low&Space&_).
apply(Ybjr s t tab idx size stride keys nodes order pos cap value ret Code T I V Layout Run a);[left;lia| | |exact Count].
- intros(off&Off&Eq). apply(f_equal w2n)in Eq.
destruct Off as[<-|[<-|[<-|[<-|[]]]]];rewrite(Ysb nodes idx _ cap)in Eq by(first[exact Ix|reflexivity|change(w2n nodes+(cap+1)*32<=18446744073709551616);change(w2n Yy)with 2952790016 in ORoom;lia]);lia.
- intros Eq. apply(f_equal w2n)in Eq. rewrite(YOL _ _ cap ORoom Pos)in Eq;lia.
Qed.
End QaDc.
Module QaDd.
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
Import QT QU QN Qax QAZ QQ.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import Qh5 Qad QN QT Qa6 Qbe QaZ Qao Qbb QpB Qgn Qes QeM QaL QdN QdL Q6S QaDc QDv.
Theorem Ybjt {F} (s t:state 64 F)tab next size stride keys nodes order pos cap value ret:mapped s ->Ya s(strlit "t")tab ->FLOOKUP(locals s)(strlit "value")=Some(Val value) ->Ydj s tab(n2w 0)next cap stride ->w2n next<=cap ->w2n pos<cap ->YdQ s tab keys nodes order pos size stride cap ->evaluate(Yh guestFn_htab_new_leaf,s)=(Some(panSem.Return ret),t) ->forall a,(w2n a+8<=w2n keys+w2n next*stride \/w2n keys+w2n next*stride+size<=w2n a) -> ~YW8 nodes next a ->a<>YfR order pos ->a<>(tab+n2w 24)%w ->a<>(tab+n2w 64)%w ->memory t a=memory s a.
Proof.
intros M T V Head Ix P Layout0 Run.
pose proof Layout0 as(Ranges&Low&Room&_&Width&Len&Str&K&N&Count&O).
pose proof Ranges as(_&RoomN&RoomO);change(w2n Yy)with 2952790016 in RoomO.
assert(Small:cap+2<dimword 64/\ size+32<dimword 64)by(change(dimword 64)with 18446744073709551616;nia).
rewrite Y1R in Run.
destruct(Ybc _ _ _ _ _ _ _ _ Run)as(vs&pc&ls&sh&id&z&fin&A&L&Node&Tail& ->).
cbn[extra.OPT_MMAP eval]in A;rewrite T in A;injection A as<-.
assert(Fn:FLOOKUP Yi(strlit "htab_new_node")=Some([(strlit "t",One)],(Yh guestFn_htab_new_node,One)))by(vm_compute;reflexivity).
unfold lookup_code in L;rewrite(proj1 M),Fn in L;destruct(_&&_)%bool in L;[injection L as<- <- <-|discriminate L].
lazymatch type of Node with evaluate(_,?st)=_=>set(entry:=st)in*end.
lazymatch type of Tail with evaluate(_,?st)=_=>set(pre:=st)in*end.
assert(H:YDM entry tab next(n2w cap))by(intros off w Case;apply Head;destruct Case as[Eq|[Eq|Eq]];auto).
assert(Ixw:w2n next<=w2n(n2w cap:word 64))by(rewrite w2n_n2w,N.mod_small by lia;exact Ix).
destruct(YaZ9 entry z tab next(n2w cap)id eq_refl H Ixw Node)as(-> &Changed&Outside).
assert(Cp:code pre=Yi)by(change(code z=Yi);rewrite(evaluate_code_invariant _ _ _ _ Node);exact(proj1 M)).
assert(Tp:Ya pre(strlit "t")tab)by(apply Yat;[discriminate|exact T]).
assert(Vp:FLOOKUP(locals pre)(strlit "value")=Some(Val value))by(unfold pre;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact V).
assert(Dz:memaddrs pre=memaddrs s)by exact(proj1(evaluate_invariants _ _ _ _ Node)).
assert(Post:forall off w,off+8<=88 ->off<>64 ->Yao s tab off w ->Yao pre tab off w).
{ intros off w B Diff[Dom Old];split;[rewrite Dz;exact Dom|].
change(memory z(tab+n2w off)%w=panSem.Word w);rewrite Outside;[exact Old|].
intro Eq;apply YdC in Eq;[lia|change(off<18446744073709551616);lia|reflexivity]. }
assert(LayoutP:YdQ pre tab keys nodes order pos size stride cap).
{ unfold YdQ;repeat first[assumption|solve[eapply Post;[lia|discriminate|assumption]]|split|lia]. }
intros cell KeyOut NodeOut OrderOut CountOut NextOut.
pose proof(YZ8 pre tab keys nodes order pos size stride cap next LayoutP Ix)as Lp.
transitivity(memory pre cell);[exact(Ybjr pre fin tab next size stride keys nodes order pos cap value ret Cp Tp(YaT _ _ _)Vp Lp Tail cell KeyOut NodeOut OrderOut CountOut)|].
change(memory z cell=memory entry cell);apply Outside.
exact NextOut.
Qed.
End QaDd.
Module QaDe.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QT QN QU Qam Qao Qab Qil QdL QZ QaI.
Import asm.
Import QaN Qmk QaR QfR Qqm QJ.
Import alignment.
Import QU Qek Qil QZ Qae Qh5 Qaa QaI QaN QaA Qam QN QT Qh4 Qa6 QaZ Qao Qec Qlp Qbb QoE QaB3 QaBR Qmk.
Open Scope N_scope.
Local Opaque Yi evaluate.
Import QaBR Qh4 QeM QaBW.
Lemma Ybju {F} (s t:state 64 F)tab heap old cap stride lanes q ret:stride=8*lanes ->YLL s tab heap cap stride ->Yl s tab 32=Word old ->aligned 3 old ->aligned 3 heap ->w2n old+(cap+1)*stride<=w2n heap -> (2*cap+1)*stride<dimword 64 ->(cap+1)*stride+32<dimword 64 ->evaluate(YaaT(strlit "keys")32(Var Local(strlit "stride"))q,s)=(Some(panSem.Return ret),t) ->exists(w fin:state 64 F)next,YLL w tab next cap stride/\w2n heap+(2*cap+1)*stride<=w2n next/\Yl w tab 32=Word heap/\evaluate(q,w)=(Some(panSem.Return ret),fin) /\memory fin=memory t/\ forall i,w2n i<(cap+1)*lanes ->memory w(YfR heap i)=memory s(YfR old i).
Proof.
intros Str(Code&T&Loc&N&Hp&Below&Limit)Old As Ad Apart Large Small E.
destruct(YbYu(strlit "keys")_ _ s t heap _ ret Code Hp Limit(Yac2 s _(Var Local(strlit "stride"))_ stride N(proj2 Loc))E)as(u&fin&next&Lu&Mu&Cu&Hu&Space&Lim&Run&Result&_).
assert(Tu:Ya u(strlit "t")tab)by(unfold Ya;rewrite Lu,FLOOKUP_UPDATE;exact T).
assert(Locu:Yyd u cap stride)by(destruct Loc as(I&K);unfold Yyd,Ya in*;rewrite Lu,!FLOOKUP_UPDATE;auto).
assert(Dest:Ya u(strlit "keys")heap)by(unfold Ya;rewrite Lu,FLOOKUP_UPDATE;reflexivity).
destruct(YdA _ _ _ _ _(Ynh(copy_call _ _ _)eq_refl)Run)as(v&Copy&Tail).
rewrite w2n_n2w,(N.mod_small _ _ Large)in Space.
assert(Room:w2n heap+(cap+1)*stride<dimword 64)by(pose proof(w2n_lt next);nia).
assert(Source:eval u(Ye3 32)=Some(ValWord old))by(eapply YbaH;[exact Tu|unfold Yl;rewrite Mu;exact Old|exact Copy]).
pose proof(Yaaa u(Var Local(strlit "stride"))cap stride(proj1 Locu) (proj2 Locu))as Bytes.
assert(BytesEq:(cap+1)*stride=8*((cap+1)*lanes))by nia.
rewrite BytesEq in Bytes,Room,Small,Apart.
pose proof(Ybab u v(Var Local(strlit "keys"))_ _ old heap((cap+1)*lanes)Cu Dest Source Bytes ltac:(lia)As Ad Apart Room Copy)as Moved.
pose proof(proj1(YyI _ _ _ _ Copy))as Lv.
assert(Tv:Ya v(strlit "t")tab)by(unfold Ya;rewrite Lv;exact Tu).
assert(Dv:Ya v(strlit "keys")heap)by(unfold Ya;rewrite Lv;exact Dest).
destruct(YcV _ _ _ _ _ _ Tail)as(w&Put&End).
destruct(YbQ _ _ _(Var Local(strlit "keys"))_ _(Ybg v _ _(n2w 32)Tv)Dv Put)as(_&Slot&Other).
assert(Global:globals v=globals u)by exact(globals_check_sound _ YB0(copy_call _ _ _)eq_refl u v _ Cu Copy).
destruct(Ybm _ _ _ _ Put)as(Lw&Gw).
assert(Ew:YLL w tab next cap stride).
{ unfold YLL;split;[rewrite(evaluate_code_invariant _ _ _ _ Put),(evaluate_code_invariant _ _ _ _ Copy);exact Cu|].
split;[unfold Ya;rewrite Lw;exact Tv|split;[unfold Yyd,Ya in*;rewrite Lw,Lv;exact Locu|]].
split;[unfold Ya;rewrite Lw,Lv,Lu,FLOOKUP_UPDATE;exact N|split;[unfold Yn;rewrite Gw,Global;exact Hu|split;nia]]. }
exists w,fin,next;split;[exact Ew|split;[exact Space|]];split;[exact Slot|split;[exact End|split;[exact Result|]]].
intros i Ix;rewrite Other.
- specialize(Moved i ltac:(lia));rewrite Mu in Moved;exact Moved.
- intro Eq;apply(f_equal w2n)in Eq;rewrite YbaZ,!Yo in Eq by lia;lia.
Qed.
End QaDe.
Module QaDf.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QT QN QU Qao Qab Qa1 QdL QZ.
Import asm.
Import Qmk QaR QfR Qqm QJ.
Import alignment.
Import QU Qek QZ Qae Qh5 Qaa Qad Qa1 QN QT QsX Qa6 Qao Qbb QoE QaBQ Qmk QaBS.
Open Scope N_scope.
Local Opaque Yi evaluate.
Import QaBW QeM QaDe.
Theorem Ybjv {F} (s t:state 64 F)tab heap old cap stride lanes ret:stride=8*lanes ->aligned 3 heap ->YLL s tab heap cap stride ->Yl s tab 32=Word old ->aligned 3 old ->w2n tab+88<=w2n old ->w2n old+(cap+1)*stride<=w2n heap ->Yi9 cap stride ->YjM cap stride ->evaluate(YRM,s)=(Some(panSem.Return ret),t) ->forall idx,w2n idx<(cap+1)*lanes ->memory t(YfR heap idx)=memory s(YfR old idx).
Proof.
intros Str Ah Entry Old Align Low End Fit Large Run;unfold YRM in Run.
pose proof Entry as(_&_&_&_&_&Before&Limit).
destruct(Ybju s t tab heap old cap stride lanes _ ret Str Entry Old Align Ah End(Large stride ltac:(auto)) (Fit stride ltac:(auto))Run)as(w&fin&nodes&Ew&KeyRoom&Ptr&R1&F1&Copied).
destruct(YbaG(strlit "nodes")40(panLang.Const(n2w 32))_ cap stride 32 w fin tab nodes ret ltac:(discriminate)ltac:(discriminate)ltac:(discriminate)ltac:(discriminate)ltac:(lia) (fun u Loc=>eq_refl) (Large 32 ltac:(auto)) (Fit 32 ltac:(auto))Ew R1)as(order&x&z&Ex&NodeRoom&_&AO&KeepN&R2&F2).
destruct(YbaG(strlit "order")48(panLang.Const(n2w 8))_ cap stride 8 x z tab order ret ltac:(discriminate)ltac:(discriminate)ltac:(discriminate)ltac:(discriminate)ltac:(lia) (fun u Loc=>eq_refl) (Large 8 ltac:(auto)) (Fit 8 ltac:(auto))Ex R2)as(stop&y&last&Ey&OrderRoom&_&_&KeepO&R3&F3).
destruct Ey as(_&Ty&_&Ny&_&_&_).
pose proof(YbaI y last tab cap ret Ty Ny R3)as Finish.
intros idx Ix.
assert(Dst:w2n(YfR heap idx)=w2n heap+8*w2n idx)by(rewrite YbaZ;apply Yo;pose proof(w2n_lt nodes);nia).
assert(Header:forall f:N,f<=80 ->w2n(tab+n2w f)%w=w2n tab+f)by(intros;apply Yo;pose proof(w2n_lt heap);lia).
rewrite<-F1,<-F2,<-F3,Finish,KeepO,KeepN;try solve[exact(Copied idx Ix)|nia|intro Eq;apply(f_equal w2n)in Eq;rewrite Header in Eq by lia;lia].
Qed.
Theorem Ybjw {F} (s t:state 64 F)tab heap old cap stride lanes ret:stride=8*lanes ->aligned 3 heap ->code s=Yi ->Ya s(strlit "t")tab ->Yn s heap ->w2n tab+88<=w2n heap ->w2n heap<=w2n Yy ->memaddrs s(tab+n2w 80)%w ->Yl s tab 80=panSem.Word(n2w cap) ->memaddrs s(tab+n2w 8)%w ->Yl s tab 8=panSem.Word(n2w stride) ->Yl s tab 32=Word old ->aligned 3 old ->w2n tab+88<=w2n old ->w2n old+(cap+1)*stride<=w2n heap ->Yi9 cap stride ->YjM cap stride ->evaluate(Yh guestFn_htab_grow,s)=(Some(panSem.Return ret),t) ->forall idx,w2n idx<(cap+1)*lanes ->memory t(YfR heap idx)=memory s(YfR old idx).
Proof.
intros Str Ah Code T Hp Low Lim D C Ds S Old Align OldLow OldEnd Fits Large E.
rewrite grow_shape in E;destruct(returned_decl _ _ _ _ _ _ _ E)as(oldcap&z&R&Body& ->).
rewrite(Ydt _ _ _ _ T D C)in R;injection R as<-.
destruct(returned_decl _ _ _ _ _ _ _ Body)as(v&u&V&Tail& ->).
cbn[YaaV eval extra.OPT_MMAP set_var set_locals locals]in V;rewrite FLOOKUP_UPDATE in V.
change(Some(ValWord((n2w cap:word 64)*n2w 2)%w)=Some v)in V;rewrite word_mul_n2w,N.mul_comm in V;injection V as<-.
lazymatch type of Tail with evaluate(_,?st)=_=>set(pre:=st)in*end.
assert(Tp:Ya pre(strlit "t")tab)by(unfold pre,Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;exact T).
destruct(returned_decl _ _ _ _ _ _ _ Tail)as(v&last&R&End& ->).
rewrite(Ydt pre tab 8 _ Tp Ds S)in R;injection R as<-.
lazymatch type of End with evaluate(_,?st)=_=>apply(Ybjv st last tab heap old cap stride lanes ret Str Ah);[|exact Old|exact Align|exact OldLow|exact OldEnd|exact Fits|exact Large|exact End]end.
unfold YLL;repeat first[assumption|exact Code|exact Hp|split];unfold Ya,pre;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;auto.
Qed.
End QaDf.
Module QaDg.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QT QN QU Qao Qab QdL QZ.
Import asm.
Import Qmk QQ QaR QfR Qqm QJ.
Import alignment.
Import QU Qek QQ QZ Qae Qh5 Qad QN QT Qa6 QaZ Qao Qbb QoE QDu Qmk.
Open Scope N_scope.
Local Opaque Yi evaluate.
Import QaBW QeM.
Import Parameters SourceSemantics.
Import QGg QaB6 Q7U QaBo QaBp Qli Qna Qm0 QaDf.
Lemma Ybjx {F} (s t:state 64 F)old fresh words:mapped s ->mapped t ->be t=be s ->aligned 3 old ->aligned 3 fresh ->sourceBase<=w2n old ->w2n old+8*words<=scratchStart ->sourceBase<=w2n fresh ->w2n fresh+8*words<=scratchStart -> (forall i,w2n i<words ->memory t(YfR fresh i)=memory s(YfR old i)) ->forall off,off<8*words ->Yh4 t(byte_offset fresh off)=Yh4 s(byte_offset old off).
Proof.
intros Ms Mt End Ao Af Lo Ro Lf Rf Cells off B.
set(i:=off/8);set(j:=off mod 8).
assert(I:i<words)by(unfold i;lia).
assert(J:j<8)by(unfold j;apply N.mod_lt;discriminate).
assert(Off:off=8*i+j)by(apply N.div_mod;discriminate).
assert(Small:scratchStart<dimword 64)by reflexivity.
assert(Lane:forall(p:word 64),aligned 3 p ->sourceBase<=w2n p ->w2n p+8*words<=scratchStart ->aligned 3(byte_offset p(8*i)) /\ ordinaryDomain(byte_offset p(8*i))).
{ intros p A LoP Room.
assert(Al:aligned 3(byte_offset p(8*i)))by(apply YbbF;[exact A|lia|lia]).
split;[exact Al|apply Y5K;try rewrite YAc by lia;lia||assumption]. }
destruct(Lane old Ao Lo Ro)as(A1&D1);destruct(Lane fresh Af Lf Rf)as(A2&D2).
assert(Iw:w2n(n2w i:word 64)=i)by(rewrite w2n_n2w,N.mod_small by lia;reflexivity).
specialize(Cells(n2w i)ltac:(rewrite Iw;exact I));rewrite !YbaZ,Iw in Cells.
change(memory t(byte_offset fresh(8*i))=memory s(byte_offset old(8*i)))in Cells.
destruct(memory s(byte_offset old(8*i)))as[w]eqn:Src.
rewrite Off,<-!offset_add.
unfold byte_offset at 1 3.
rewrite(YbZ2 t _ w j A2 ltac:(rewrite(proj2 Mt);exact D2)Cells J), (YbZ2 s _ w j A1 ltac:(rewrite(proj2 Ms);exact D1)Src J),End;reflexivity.
Qed.
Theorem Ybjy {F} (s t:state 64 F)tab heap old cap stride lanes size ret:stride=8*lanes ->size<=stride ->mapped s ->Ya s(strlit "t")tab ->Yn s heap ->sourceBase<=w2n old ->w2n tab+88<=w2n old ->w2n old+(cap+1)*stride<=w2n heap ->w2n heap<=w2n Yy ->aligned 3 old ->aligned 3 heap ->memaddrs s(tab+n2w 80)%w ->Yl s tab 80=Word(n2w cap) ->memaddrs s(tab+n2w 8)%w ->Yl s tab 8=Word(n2w stride) ->Yl s tab 32=Word old ->Yi9 cap stride ->YjM cap stride ->evaluate(Yh guestFn_htab_grow,s)=(Some(panSem.Return ret),t) ->forall i q,w2n i<=cap ->w2n q<size*8 ->Yc6 t(slot_address heap i stride)q=Yc6 s(slot_address old i stride)q.
Proof.
intros Str Width Map T Hp Base Header SrcEnd Limit Ao Ah D C Ds S Old Fit Large Run.
assert(Before:w2n tab+88<=w2n heap)by lia.
pose proof(Ybjw s t tab heap old cap stride lanes ret Str Ah(proj1 Map)T Hp Before Limit D C Ds S Old Ao Header SrcEnd Fit Large Run)as Cells.
destruct(Yace s t tab heap cap stride ret(proj1 Map)T Hp Before Limit D C Ds S Fit Large Run)as((nodes&order& (_&NodeEnd&OrdEnd) &_&KeyEnd&_) &_).
change(w2n Yy)with scratchStart in*.
assert(Suffix:w2n heap+8*((cap+1)*lanes)<=scratchStart)by nia.
pose proof(Ybjx s t old heap((cap+1)*lanes)Map(YI _ _ _ _ Run Map) (proj1(proj2(proj2(evaluate_invariants _ _ _ _ Run))))Ao Ah Base ltac:(nia)ltac:(lia)Suffix Cells)as Bytes.
intros i q I Q;set(j:=w2n q/8);assert(J:j<size)by(unfold j;apply N.Div0.div_lt_upper_bound;lia).
assert(P:w2n i*stride<=cap*stride)by(apply N.mul_le_mono_r;exact I).
unfold Yc6;fold j;unfold slot_address;change(Yh4 t(byte_offset(byte_offset heap(w2n i*stride))j))with(Yh4 t(byte_offset heap(w2n i*stride)+n2w j)%w).
change(byte_offset heap(w2n i*stride)+n2w j)%w with(byte_offset(byte_offset heap(w2n i*stride))j).
change(byte_offset old(w2n i*stride)+n2w j)%w with(byte_offset(byte_offset old(w2n i*stride))j).
rewrite !offset_add,Bytes by nia;reflexivity.
Qed.
End QaDg.
Module QaDh.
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
Import QT QU QN Qax Qek QZ.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import Qae Qh5 Qad Qa1 QN QT QsX Qa6 Qao Qec Qlp Qbb QoE QDu QaB3.
Import alignment.
Lemma Ybjz {F} (s t:state 64 F)cap stride tab order ret:YLL s tab order cap stride ->evaluate(YaaT(strlit "order")48(Const(n2w 8))YaaU,s)=(Some(panSem.Return ret),t) ->forall stop,Yn t stop ->aligned 3 stop.
Proof.
intros(C&T&L&N&Hp&Room&Lim)Run stop Read.
destruct(Ybc _ _ _ _ _ _ _ _ Run)as(vs&pc&ls&sh&val&z&last&Args&Look&Call&Body& ->).
cbn[extra.OPT_MMAP]in Args;rewrite(Yac2 _ _ _ _ _ N(eq_refl:eval s(Const(n2w 8))=Some(ValWord(n2w 8))))in Args;injection Args as<-.
unfold lookup_code in Look;rewrite C,YeA in Look;destruct(_&&_)%bool in Look;[injection Look as<- <- <-|discriminate Look].
lazymatch type of Call with evaluate(_,?entry)=_=>destruct(YdX entry z _ val C ltac:(reflexivity)Call)as(base&_&_&_& -> &_&G)end.
lazymatch type of Body with evaluate(?q,?st)=_=>pose proof(globals_check_sound _ YB0 q eq_refl st last _(eq_trans(evaluate_code_invariant _ _ _ _ Call)C)Body)as Same end.
change(FLOOKUP(globals last)(strlit "heap_ptr")=Some(ValWord stop))in Read;rewrite Same in Read;change(FLOOKUP(globals z)(strlit "heap_ptr")=Some(ValWord stop))in Read.
rewrite G,FLOOKUP_UPDATE in Read;injection Read as<-;apply aligned_align.
Qed.
Lemma Ybk0 {F} (s t:state 64 F)tab heap cap stride ret:YLL s tab heap cap stride ->Yi9 cap stride ->YjM cap stride ->evaluate(YRM,s)=(Some(panSem.Return ret),t) -> (Yacc t tab heap cap stride/\ Yl t tab 24=Yl s tab 24) /\ exists ord stop,Yl t tab 48=Word ord/\Yn t stop/\ w2n ord+(2*cap+1)*8<=w2n stop/\ w2n stop<=w2n Yy/\aligned 3 stop.
Proof.
intros Entry Fit Large E;unfold YRM in E.
pose proof Entry as(_&_&_&_&_&Low&_).
destruct(YbYv(strlit "keys")32(Var Local(strlit "stride"))_ cap stride stride s t tab heap ret ltac:(discriminate)ltac:(discriminate)ltac:(discriminate)ltac:(discriminate)ltac:(lia) (fun u Loc=>proj2 Loc) (Large stride ltac:(auto)) (Fit stride ltac:(auto))Entry E)as(nodes&w&fin&Ew&KeyRoom&Key&KeepK&Run&Result&G1).
destruct(YbYv(strlit "nodes")40(Const(n2w 32))_ cap stride 32 w fin tab nodes ret ltac:(discriminate)ltac:(discriminate)ltac:(discriminate)ltac:(discriminate)ltac:(lia) (fun u Loc=>eq_refl) (Large 32 ltac:(auto)) (Fit 32 ltac:(auto))Ew Run)as(order&x&z&Ex&NodeRoom&Node&KeepN&Run2&Result2&G2).
destruct(YbYv(strlit "order")48(Const(n2w 8))_ cap stride 8 x z tab order ret ltac:(discriminate)ltac:(discriminate)ltac:(discriminate)ltac:(discriminate)ltac:(lia) (fun u Loc=>eq_refl) (Large 8 ltac:(auto)) (Fit 8 ltac:(auto))Ex Run2)as(stop&y&last& (Cy&Ty&Loy&Ny&Hp&Ly&Limit) &OrderRoom&Ord&KeepO&Run3&Result3&G3).
assert(Last:forall f,f=24 \/f=32 \/f=40 \/f=48 ->Yl t tab f=Yl y tab f).
{ intros f Cases;pose proof(Yac5 cap stride f ltac:(lia)ltac:(lia)y last tab stop ret Cy Ty Loy Ny Hp Ly Limit Run3)as H.
unfold Yac0,Yl in*;rewrite<-Result,<-Result2,<-Result3,H;destruct(N.eqb_spec f 80);[lia|reflexivity]. }
assert(Heap:exists ord stop,Yl t tab 48=Word ord/\Yn t stop/\ w2n ord+(2*cap+1)*8<=w2n stop/\ w2n stop<=w2n Yy/\aligned 3 stop).
{ assert(H:Yn z stop)by(unfold Yn;rewrite<-G3,(globals_check_sound _ YB0 YaaU eq_refl y last _ Cy Run3);exact Hp).
exists order,stop;split;[rewrite(Last 48 ltac:(auto));exact Ord|split;[unfold Yn;rewrite<-G1,<-G2;exact H|]].
split;[exact OrderRoom|split;[exact Limit|exact(Ybjz x z cap stride tab order ret Ex Run2 stop H)]]. }
split;[|exact Heap]. split;[exists nodes,order;split;[unfold YmX;lia|]|].
- split;[exact Low|split;[exact KeyRoom|]].
rewrite(Last 32 ltac:(auto)),KeepO,KeepN by lia;rewrite(Last 40 ltac:(auto)),KeepO by lia;rewrite(Last 48 ltac:(auto));auto.
- rewrite(Last 24 ltac:(auto)),KeepO,KeepN,KeepK by lia;reflexivity.
Qed.
Theorem Ybk1 {F} (s t:state 64 F)tab heap cap stride ret:code s=Yi ->Ya s(strlit "t")tab ->Yn s heap ->w2n tab+88<=w2n heap ->w2n heap<=w2n Yy ->memaddrs s(tab+n2w 80)%w ->Yl s tab 80=panSem.Word(n2w cap) ->memaddrs s(tab+n2w 8)%w ->Yl s tab 8=panSem.Word(n2w stride) ->Yi9 cap stride ->YjM cap stride ->evaluate(Yh guestFn_htab_grow,s)=(Some(panSem.Return ret),t) -> (Yacc t tab heap cap stride/\ Yl t tab 24=Yl s tab 24) /\ exists ord stop,Yl t tab 48=Word ord/\Yn t stop/\ w2n ord+(2*cap+1)*8<=w2n stop/\ w2n stop<=w2n Yy/\aligned 3 stop.
Proof.
intros Code T Hp Low Lim D C Ds S Fits Large E.
rewrite grow_shape in E;destruct(returned_decl _ _ _ _ _ _ _ E)as(old&z&R&Body& ->).
rewrite(Ydt _ _ _ _ T D C)in R;injection R as<-.
destruct(returned_decl _ _ _ _ _ _ _ Body)as(v&u&V&Tail& ->).
cbn[YaaV eval extra.OPT_MMAP set_var set_locals locals]in V;rewrite FLOOKUP_UPDATE in V.
change(Some(ValWord((n2w cap:word 64)*n2w 2)%w)=Some v)in V;rewrite word_mul_n2w,N.mul_comm in V;injection V as<-.
lazymatch type of Tail with evaluate(_,?st)=_=>set(pre:=st)in*end.
assert(Tp:Ya pre(strlit "t")tab)by(unfold pre,Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;exact T).
destruct(returned_decl _ _ _ _ _ _ _ Tail)as(v&last&R&End& ->).
rewrite(Ydt pre tab 8 _ Tp Ds S)in R;injection R as<-.
lazymatch type of End with evaluate(_,?st)=_=>apply(Ybk0 st last tab heap cap stride ret);[|exact Fits|exact Large|exact End]end.
unfold YLL;repeat first[assumption|exact Code|exact Hp|split];unfold Ya,pre;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;auto.
Qed.
End QaDh.
Module QaDi.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QT QN QU Qam Qao Qab Qa1 Qil QdL QZ QaI.
Import asm.
Import QaN Qmk Qe2 Qbe QaR QfR Qqm QJ.
Import alignment.
Import QU Qsv Qek Qil QZ Qh5 Qad QaI QaN Qa1 Qam QN QT QsX Qa6 Qbe Qao Qbb QoE Qe2 Qmk.
Open Scope N_scope.
Local Opaque Yi evaluate.
Import Parameters SourceSemantics.
Import QoE QaL QkN QaBT.
Lemma Ybk2 {F} (s t:state 64 F)tab idx ret:Ya s(strlit "t")tab ->Yao s tab 64 idx ->evaluate(Yabd,s)=(Some(panSem.Return ret),t) ->forall a,a<>(tab+n2w 64)%w ->memory t a=memory s a.
Proof.
intros T[D64 Next]Run.
destruct(returned_decl _ _ _ _ _ _ _ Run)as(v&last&Read&Writes& ->).
change(eval s(Ye3 64)=Some v)in Read;rewrite(Ydt _ _ _ _ T D64 Next)in Read;injection Read as<-.
set(pre:=set_var(strlit "n")(ValWord idx)s)in*.
assert(Tp:Ya pre(strlit "t")tab)by(apply Yat;[discriminate|exact T]).
assert(Np:Ya pre(strlit "n")idx)by apply YaT.
destruct(YcV _ _ _ _ _ _ Writes)as(z&Put&End).
destruct(YbQ _ _ _ _ _ _(Ybg _ _ _(n2w 64)Tp) (Ybg _ _ _(n2w 1)Np)Put)as(_&Slot&Other).
destruct(Ybm _ _ _ _ Put)as(L&_).
rewrite evaluate_eqn in End;cbn[evaluate_body eval]in End;rewrite L,Np in End;destruct(_<=?_)in End;[injection End as<- <-|discriminate End].
exact Other.
Qed.
Theorem Ybk3 {F} (s t:state 64 F)tab heap old cap stride:code s=Yi ->Ya s(strlit "t")tab ->YZQ s tab heap cap stride ->w2n tab+88<=w2n heap ->w2n heap<=w2n Yy ->Yl s tab 40=Word old ->aligned 3 old ->w2n tab+88<=w2n old ->w2n old+32*(cap+1)<=w2n heap ->Yi9 cap stride ->YjM cap stride ->evaluate(Yt2,s)=(None,t) ->exists nodes,Yl t tab 40=Word nodes/\aligned 3 nodes/\w2n heap<=w2n nodes/\ forall i lane,w2n i<=cap ->lane<4 ->memory t(Yb1 nodes i(n2w(8*lane)))=memory s(Yb1 old i(n2w(8*lane))).
Proof.
intros C T(Hp&D&Cap&Ds&S)Low Lim Old Al Lo Hi Fit Large E;unfold Yt2 in E.
rewrite evaluate_eqn in E;cbn[evaluate_body extra.OPT_MMAP eval]in E;rewrite T in E;cbn[option.OPTION_BIND Basics.compose]in E.
assert(Fn:FLOOKUP Yi(strlit "htab_grow")=Some([(strlit "t",One)],(Yh guestFn_htab_grow,One)))by(vm_compute;reflexivity).
unfold lookup_code in E;rewrite C,Fn in E;destruct(_&&_)%bool in E;try discriminate E.
destruct(clock s=?0)in E;try discriminate E;rewrite fix_clock_evaluate in E.
lazymatch type of E with context[evaluate(_,?st)]=>set(entry:=st)in*end.
destruct(evaluate(Yh guestFn_htab_grow,entry))as[[r|]u]eqn:R;[destruct r|];try discriminate E.
destruct(negb _)in E;try discriminate E;injection E as<-.
exact(YbaO entry u tab heap old cap stride _ C eq_refl Hp Low Lim D Cap Ds S Old Al Lo Hi Fit Large R).
Qed.
End QaDi.
Module QaDj.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QT QN QU Qao Qab Qa1 QdL QZ.
Import asm.
Import Qmk QaR QfR Qqm QJ.
Import alignment.
Import QU Qek QZ Qae Qh5 Qad Qa1 QN QT QsX Qa6 QaZ Qao Qbb QoE QaBQ Qmk QaBS.
Open Scope N_scope.
Local Opaque Yi evaluate.
Import QaBQ QaBS QaP.
Definition YHn(off:N) :=off=16 \/off=32 \/off=40 \/off=48 \/off=80.
Theorem Ybk4 {F}(s t:state 64 F)tab heap cap stride ret:YLL s tab heap cap stride ->Yi9 cap stride ->YjM cap stride ->evaluate(YRM,s)=(Some(panSem.Return ret),t) ->forall cell,w2n cell+8<=w2n heap -> (forall off,YHn off ->cell<>(tab+n2w off)%w) ->memory t cell=memory s cell.
Proof.
intros Entry Fit Large Run cell Low Apart;unfold YRM in Run.
pose proof Entry as(_&_&_&_&_&Before&Limit).
destruct(YbaG(strlit "keys")32(Var Local(strlit "stride"))_ cap stride stride s t tab heap ret ltac:(discriminate)ltac:(discriminate)ltac:(discriminate)ltac:(discriminate)ltac:(lia) (fun u Loc=>proj2 Loc) (Large stride ltac:(auto)) (Fit stride ltac:(auto))Entry Run)as(nodes&w&fin&Ew&KRoom&_&_&KeepK&R1&F1).
destruct(YbaG(strlit "nodes")40(panLang.Const(n2w 32))_ cap stride 32 w fin tab nodes ret ltac:(discriminate)ltac:(discriminate)ltac:(discriminate)ltac:(discriminate)ltac:(lia) (fun u Loc=>eq_refl) (Large 32 ltac:(auto)) (Fit 32 ltac:(auto))Ew R1)as(order&x&z&Ex&NRoom&_&_&KeepN&R2&F2).
destruct(YbaG(strlit "order")48(panLang.Const(n2w 8))_ cap stride 8 x z tab order ret ltac:(discriminate)ltac:(discriminate)ltac:(discriminate)ltac:(discriminate)ltac:(lia) (fun u Loc=>eq_refl) (Large 8 ltac:(auto)) (Fit 8 ltac:(auto))Ex R2)as(stop&y&last&Ey&ORoom&_&_&KeepO&R3&F3).
destruct Ey as(_&Ty&_&Ny&_&_&_).
pose proof(YbaI y last tab cap ret Ty Ny R3)as End.
rewrite<-F1,<-F2,<-F3,End,KeepO,KeepN,KeepK;auto;try(apply Apart;unfold YHn;tauto);lia.
Qed.
Theorem Ybk5 {F}(s t:state 64 F)tab heap cap stride ret:code s=Yi ->Ya s(strlit "t")tab ->Yn s heap ->w2n tab+88<=w2n heap ->w2n heap<=w2n Yy ->memaddrs s(tab+n2w 80)%w ->Yl s tab 80=panSem.Word(n2w cap) ->memaddrs s(tab+n2w 8)%w ->Yl s tab 8=panSem.Word(n2w stride) ->Yi9 cap stride ->YjM cap stride ->evaluate(Yh guestFn_htab_grow,s)=(Some(panSem.Return ret),t) ->forall cell,w2n cell+8<=w2n heap -> (forall off,YHn off ->cell<>(tab+n2w off)%w) ->memory t cell=memory s cell.
Proof.
intros Code T Hp Low Lim D C Ds S Fits Large E.
rewrite grow_shape in E;destruct(returned_decl _ _ _ _ _ _ _ E)as(oldcap&z&R&Body& ->).
rewrite(Ydt _ _ _ _ T D C)in R;injection R as<-.
destruct(returned_decl _ _ _ _ _ _ _ Body)as(v&u&V&Tail& ->).
cbn[YaaV eval extra.OPT_MMAP set_var set_locals locals]in V;rewrite FLOOKUP_UPDATE in V.
change(Some(ValWord((n2w cap:word 64)*n2w 2)%w)=Some v)in V;rewrite word_mul_n2w,N.mul_comm in V;injection V as<-.
lazymatch type of Tail with evaluate(_,?st)=_=>set(pre:=st)in*end.
assert(Tp:Ya pre(strlit "t")tab)by(unfold pre,Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;exact T).
destruct(returned_decl _ _ _ _ _ _ _ Tail)as(v&last&R&End& ->).
rewrite(Ydt pre tab 8 _ Tp Ds S)in R;injection R as<-.
lazymatch type of End with evaluate(_,?st)=_=>apply(Ybk4 st last tab heap cap stride ret);[|exact Fits|exact Large|exact End]end.
unfold YLL;repeat first[assumption|exact Code|exact Hp|split];unfold Ya,pre;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;auto.
Qed.
End QaDj.
Module QaDk.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QT QN QU Qao Qab Qa1 Qil QdL QZ QcG.
Import asm.
Import Qmk Qbe QaR QfR Qqm QJ.
Import alignment.
Import QU Qsv Qek Qil QZ Qae Qh5 Qaa Qad Qa1 QaA QN QT QsX Qa6 Qbe QaZ Qao Qbb QoE Qmk.
Open Scope N_scope.
Local Opaque Yi evaluate.
Import Parameters SourceSemantics.
Import QaL Qes.
Import QpB QaDj QaDi QoE Qa6.
Lemma Ybk6 {F}(s t:state 64 F)tab heap cap stride idx:code s=Yi ->Ya s(strlit "t")tab ->Yn s heap ->w2n tab+88<=w2n heap ->w2n heap<=w2n Yy ->Yao s tab 80(n2w cap) ->Yao s tab 8(n2w stride) ->Yao s tab 64 idx ->Yi9 cap stride ->YjM cap stride ->evaluate(Yt2,s)=(None,t) ->Yao t tab 64 idx/\(forall cell,w2n cell+8<=w2n heap -> (forall off,YHn off ->cell<>(tab+n2w off)%w) ->memory t cell=memory s cell).
Proof.
intros Code T Hp Low Lim(Dc&Cap) (Ds&Str) (Dn&Idx)Fit Large E.
destruct(YbM _ _ _ _ _ E Logic.I)as(vs&pc&ls&rt&ret&mid&Args&Look&Body&_& ->).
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
pose proof(Yac6 en mid tab heap cap stride 64 ret ltac:(auto)Code eq_refl Hp Low Lim Dc Cap Ds Str Fit Large Body)as Keep.
change(Yl mid tab 64=panSem.Word idx);change(Yl mid tab 64=Yl en tab 64)in Keep;exact(eq_trans Keep Idx).
- exact(Ybk5 en mid tab heap cap stride ret Code eq_refl Hp Low Lim Dc Cap Ds Str Fit Large Body).
Qed.
Theorem Ybk7 {F}(s t:state 64 F)tab heap cap stride next ret:code s=Yi ->Ya s(strlit "t")tab ->Ydj s tab(n2w 0)next cap stride ->Yn s heap ->w2n tab+88<=w2n heap ->w2n heap<=w2n Yy ->cap<dimword 64 ->Yi9 cap stride ->YjM cap stride ->evaluate(Yh guestFn_htab_new_node,s)=(Some(panSem.Return ret),t) ->forall cell,w2n cell+8<=w2n heap -> (forall off,(YHn off \/off=64) ->cell<>(tab+n2w off)%w) ->memory t cell=memory s cell.
Proof.
intros Code T Head Hp Low Lim Small Fit Large Run cell Below Apart.
assert(Dist:cell<>(tab+n2w 64)%w)by(apply Apart;right;reflexivity).
destruct(Head _ _(or_introl eq_refl))as(Df&F0).
destruct(Head _ _(or_intror(or_introl eq_refl)))as(Dn&Nv).
rewrite Yabf in Run;destruct(returned_decl _ _ _ _ _ _ _ Run)as(f&last&Read&Body& ->).
rewrite(Ydt _ _ _ _ T Df F0)in Read;injection Read as<-.
set(one:=set_var(strlit "f") (ValWord(n2w 0))s)in*.
assert(T1:Ya one(strlit "t")tab)by(apply Yat;[discriminate|exact T]).
assert(G:eval one YGG=Some(ValWord(n2w 0)))by(unfold one;cbn[YGG eval set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity).
apply(YaZ5 _ _ _ _ _ _ G)in Body.
destruct(returned_decl _ _ _ _ _ _ _ Body)as(n&finish&Read&Tail& ->).
change(eval one(Ye3 64)=Some n)in Read;rewrite(Ydt _ _ _ _ T1 Dn Nv)in Read;injection Read as<-.
set(two:=set_var(strlit "next") (ValWord next)one)in*.
assert(T2:Ya two(strlit "t")tab)by(apply Yat;[discriminate|exact T1]).
destruct(YdA _ _ _ _ _(fun a b r R=>QcG.YiD(If Yy7 Yt2 panLang.Skip)eq_refl a b _ R)Tail)as(u&Guard&End).
destruct(Head 80 _(or_intror(or_intror(or_introl eq_refl))))as(Dc&C).
destruct(Head 8 _(or_intror(or_intror(or_intror eq_refl))))as(Ds&S).
assert(Test:eval two Yy7=Some(ValWord(if cap<?w2n next then n2w 1 else n2w 0))).
{ unfold Yy7;cbn[eval];rewrite(Ydt two tab 80 _ T2 Dc C).
assert(I:Ya two(strlit "next")next)by apply YaT;rewrite I;cbn[ValWord word_cmp];rewrite word_lo_w2n,w2n_n2w,N.mod_small by exact Small.
destruct(cap<?w2n next);reflexivity. }
rewrite evaluate_eqn in Guard;cbn[evaluate_body]in Guard;rewrite Test in Guard.
destruct(N.ltb_spec cap(w2n next))as[Grow|No].
- change(evaluate(Yt2,two)=(None,u))in Guard.
destruct(Ybk6 two u tab heap cap stride next Code T2 Hp Low Lim(conj Dc C) (conj Ds S) (conj Dn Nv)Fit Large Guard)as(Slot&Frame).
assert(Tu:Ya u(strlit "t")tab)by(unfold Ya;rewrite(proj1(YyI _ _ _ _ Guard));exact T2).
exact(eq_trans(Ybk2 u finish tab next ret Tu Slot End cell Dist)(Frame cell Below(fun off H=>Apart off(or_introl H)))).
- change(evaluate(panLang.Skip,two)=(None,u))in Guard;rewrite evaluate_eqn in Guard;injection Guard as<-.
exact(Ybk2 two finish tab next ret T2(conj Dn Nv)End cell Dist).
Qed.
Theorem Ybk8 {F}(s t:state 64 F)tab heap cap stride next ret:code s=Yi ->Ya s(strlit "t")tab ->Ydj s tab(n2w 0)next cap stride ->Yn s heap ->w2n tab+88<=w2n heap ->w2n heap<=w2n Yy ->cap<dimword 64 ->Yi9 cap stride ->YjM cap stride ->evaluate(Yh guestFn_htab_new_node,s)=(Some(panSem.Return ret),t) ->forall cell,w2n cell+8<=w2n tab ->memory t cell=memory s cell.
Proof.
intros Code T Head Hp Low Lim Small Fit Large Run cell Below.
apply(Ybk7 s t tab heap cap stride next ret Code T Head Hp Low Lim Small Fit Large Run);[lia|].
intros off O Eq;unfold YHn in O;apply(f_equal w2n)in Eq;rewrite Yo in Eq by(pose proof(w2n_lt heap);lia);lia.
Qed.
End QaDk.
Module QaDl.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QaDk QaP Qht QaDj QT QN Qes Qae Qad Qaa Qek QoE QU.
Open Scope N_scope.
Local Opaque evaluate Yi.
Theorem Ybk9 {F} (s t:state 64 F)tab heap cap stride next ret out scratch frame:code s=Yi ->Ya s(strlit "t")tab ->Ydj s tab(n2w 0)next cap stride ->Yn s heap ->w2n tab+88<=w2n heap ->w2n heap<=w2n Yy ->cap<dimword 64 ->Yi9 cap stride ->YjM cap stride ->w2n out+96<=w2n heap -> (w2n tab+88<=w2n out+80 \/w2n out+96<=w2n tab) ->evaluate(Yh guestFn_htab_new_node,s)=(Some(panSem.Return ret),t) ->forall a,cells(Y0C out scratch frame)a ->memory t a=memory s a.
Proof.
intros Code Table Header Heap Fits Limit Cap Small Large Room Apart Run a Owned.
apply(Ybk7 s t tab heap cap stride next ret Code Table Header Heap Fits Limit Cap Small Large Run a(YbjQ _ _ _ _ Room a Owned)).
intros off Offset Clash. unfold YHn in Offset.
cbn[Y0C YbCH Yja cells]in Owned.
apply(f_equal w2n)in Clash. destruct Owned as[->| ->];rewrite !Yo in Clash by(pose proof(w2n_lt heap);lia);lia.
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
Import QT QU QN Qax QAZ Qek QQ.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import Qae Qh5 Qaa Qad QN QT Qa6 Qbe Qao Qbb Qgn Qes QoE QqH QdN QdL QaB4 Q6S QaDc QaDl Qht QaP.
Theorem YbkA {F} (s t:state 64 F)tab heap next size stride keys nodes order pos cap value ret out scratch frame:mapped s ->Ya s(strlit "t")tab ->FLOOKUP(locals s)(strlit "value")=Some(Val value) ->Ydj s tab(n2w 0)next cap stride ->Yn s heap ->w2n tab+88<=w2n heap ->w2n heap<=w2n Yy ->2<=cap ->cap<w2n next<=cap+1 ->YdQ s tab keys nodes order pos size stride cap ->evaluate(Yh guestFn_htab_new_leaf,s)=(Some(panSem.Return ret),t) ->w2n out+96<=w2n heap -> (w2n tab+88<=w2n out+80 \/w2n out+96<=w2n tab) ->forall cell,cells(Y0C out scratch frame)cell ->memory t cell=memory s cell.
Proof.
intros M T V Head Hp Low Lim Min Grow Layout0 Run.
pose proof Layout0 as(Ranges&KeyLow&Room&P&Width&Len&Str&K&N&Count&O).
pose proof Ranges as(_&RoomN&RoomO);change(w2n Yy)with 2952790016 in RoomO.
assert(Small:cap+2<dimword 64/\ size+32<dimword 64)by(change(dimword 64)with 18446744073709551616;nia).
rewrite Y1R in Run.
destruct(Ybc _ _ _ _ _ _ _ _ Run)as(vs&pc&ls&sh&id&z&fin&A&L&Node&Tail& ->).
cbn[extra.OPT_MMAP eval]in A;rewrite T in A;injection A as<-.
assert(Fn:FLOOKUP Yi(strlit "htab_new_node")=Some([(strlit "t",One)],(Yh guestFn_htab_new_node,One)))by(vm_compute;reflexivity).
unfold lookup_code in L;rewrite(proj1 M),Fn in L;destruct(_&&_)%bool in L;[injection L as<- <- <-|discriminate L].
lazymatch type of Node with evaluate(_,?st)=_=>set(entry:=st)in*end.
lazymatch type of Tail with evaluate(_,?st)=_=>set(pre:=st)in*end.
assert(Fit:Yi9 cap stride/\ YjM cap stride).
{ unfold Yi9,YjM;split;intros d[->|[->| ->]];change(dimword 64)with 18446744073709551616;nia. }
destruct Fit as[Fit Large].
assert(Slots:Yacf entry tab size pos)by(split;[exact Len|split;[exact Count|intros f[->|[->| ->]];first[exact(proj1 K)|exact(proj1 N)|exact(proj1 O)]]]).
destruct(YbZ0 entry z tab heap next size stride pos cap id(proj1 M)eq_refl Head Hp Low Lim ltac:(lia)Fit Large Slots ltac:(lia)ltac:(lia)Width ltac:(lia)Node)as(ns&ord&stop&Lz&Hz&Bz&Limit).
destruct(YacJ entry z tab heap next cap stride id(proj1 M)eq_refl Head Hp Low Lim ltac:(lia)Fit Large Node)as(-> &Header).
unfold YacH in Header;destruct(N.ltb_spec cap(w2n next));[|lia].
assert(Cp:code pre=Yi)by(change(code z=Yi);rewrite(evaluate_code_invariant _ _ _ _ Node);exact(proj1 M)).
assert(Tp:Ya pre(strlit "t")tab)by(apply Yat;[discriminate|exact T]).
assert(Vp:FLOOKUP(locals pre)(strlit "value")=Some(Val value))by(unfold pre;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact V).
intros Fits Apart cell Owned.
pose proof(YbjQ out scratch frame heap Fits cell Owned)as Below.
pose proof(YZ8 pre tab heap ns ord pos size stride(2*cap)next Lz ltac:(lia))as Lp.
transitivity(memory pre cell).
- apply(Ybjs pre fin tab next size stride heap ns ord pos(2*cap)value ret Cp Tp(YaT _ _ _)Vp Lp Tail cell Below).
intros Eq;apply(f_equal w2n)in Eq;cbn[Y0C YbCH Yja cells]in Owned.
destruct Owned as[->| ->];rewrite !Yo in Eq by(pose proof(w2n_lt heap);lia);lia.
- exact(Ybk9 entry z tab heap cap stride next _ out scratch frame(proj1 M)eq_refl Head Hp Low Lim ltac:(lia)Fit Large Fits Apart Node cell Owned).
Qed.
End QaDm.
Module QGk.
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
Import Qae Qh5 Qaa Qad QN QT Qa6 QaZ Qao Qbb Qgn Qes Qe2 QdN QdL QDv QaDd QaDm QaP Qht Qmw.
Definition YwA(cell base:word 64) (size:N) :=w2n cell+8<=w2n base \/w2n base+size<=w2n cell.
Lemma YbkB tab nodes order cap idx a:YmX tab nodes order cap ->w2n idx<=cap ->YwA a nodes((cap+1)*32) -> ~YW8 nodes idx a.
Proof.
intros(_&NR&ORoom)Ix N;unfold YwA in N.
intros(off&Field&Eq). apply(f_equal w2n)in Eq.
destruct Field as[<-|[<-|[<-|[<-|[]]]]];rewrite(Ysb nodes idx _ cap)in Eq by(first[exact Ix|reflexivity|change(w2n nodes+(cap+1)*32<=18446744073709551616);change(w2n Yy)with 2952790016 in ORoom;lia]);rewrite w2n_n2w in Eq;change(dimword 64)with 18446744073709551616 in Eq;rewrite N.mod_small in Eq by lia;destruct N;lia.
Qed.
Theorem YbkC {F} (s t:state 64 F)tab heap next size stride keys nodes order pos cap value ret out scratch frame:mapped s ->Ya s(strlit "t")tab ->FLOOKUP(locals s)(strlit "value")=Some(Val value) ->Ydj s tab(n2w 0)next cap stride ->Yn s heap ->w2n tab+88<=w2n heap ->w2n heap<=w2n Yy ->2<=cap ->w2n next<=cap+1 ->(w2n next<=cap ->w2n pos<cap) ->YdQ s tab keys nodes order pos size stride cap ->w2n out+96<=w2n heap -> (w2n tab+88<=w2n out+80 \/w2n out+96<=w2n tab) -> (forall a,cells(Y0C out scratch frame)a ->YwA a keys((cap+1)*stride) /\YwA a nodes((cap+1)*32) /\ YwA a order((cap+1)*8)) ->evaluate(Yh guestFn_htab_new_leaf,s)=(Some(panSem.Return ret),t) ->forall a,cells(Y0C out scratch frame)a ->memory t a=memory s a.
Proof.
intros M T V Head Hp Low Lim Min Max Pos Layout Fits Apart Arrays Run a Owned.
destruct(N.le_gt_cases(w2n next)cap)as[InCap|Grow].
2:{ exact(YbkA s t tab heap next size stride keys nodes order pos cap value ret out scratch frame M T V Head Hp Low Lim Min(conj Grow Max)Layout Run Fits Apart a Owned). }
destruct(Arrays a Owned)as[K[N O]];unfold YwA in*.
pose proof Layout as((TH&NR&ORoom) &KL&KR&P&W&_).
assert(Header:forall off,off<88 ->a<>(tab+n2w off)%w).
{ intros off Bound Eq;apply(f_equal w2n)in Eq.
cbn[Y0C YbCH Yja cells]in Owned.
destruct Owned as[->| ->];rewrite !Yo in Eq by(pose proof(w2n_lt heap);lia);lia. }
apply(Ybjt s t tab next size stride keys nodes order pos cap value ret M T V Head InCap(Pos InCap)Layout Run a).
- destruct K as[K|K];[left;lia|right].
pose proof(N.mul_le_mono_r _ _ stride InCap)as Step. rewrite N.mul_add_distr_r,N.mul_1_l in K;lia.
- apply(YbkB tab nodes order cap next a);[exact(proj1 Layout)|exact InCap|exact N].
- intro Eq. apply(f_equal w2n)in Eq. rewrite(YOL _ _ cap ORoom P)in Eq;destruct O;lia.
- apply Header;lia.
- apply Header;lia.
Qed.
End QGk.
Module QaDn.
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
Import QT QU QN Qax QAZ Qil.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import Qae Qh5 Qad QN QT QsX Qa6 Qbe QaZ Qao Qbb Qgn Qzu Qe2 QdL.
Import Q6M QFb QaAZ Q5i Q6z QDv QGk.
Lemma YbkD {F}(s t:state 64 F)tab nodes order cap ni nl n p ret cell:YmX tab nodes order cap ->cell<>(tab+n2w 56)%w ->YwA cell nodes((cap+1)*32) ->w2n ni<=cap ->w2n nl<=cap ->w2n n<=cap ->w2n p<=cap ->Ya s(strlit "t")tab ->eval s(Ye3 40)=Some(ValWord nodes) ->Ya s(strlit "ni")ni ->Ya s(strlit "nl")nl ->Ya s(strlit "n")n ->Ya s(strlit "p")p ->evaluate(Yu0,s)=(Some(panSem.Return ret),t) ->memory t cell=memory s cell.
Proof.
intros R Header A BI BL BN BP T Read I L N P Run.
destruct(YbYK _ _ _ _ _ _ _ _ _ T Read I L N P Run cell)as[Same|(w&_&In)];[exact Same|exfalso].
assert(Node:forall i off,w2n i<=cap ->List.In off[0;8;16;24] ->cell<>Yb1 nodes i(n2w off))by(intros i off Ix Off Eq;apply(YbkB tab nodes order cap i cell R Ix A);exists off;auto).
cbn[YR9 List.In]in In;repeat destruct In as[In|In];try contradiction;injection In as D Val;symmetry in D;first[contradiction|refine(Node _ _ _ _ D);[assumption|cbn;tauto]].
Qed.
Theorem YbkE {F} (s t:state 64 F)tab keys nodes order pos size stride cap ni nl n p d ret:fresh_layout s tab keys nodes order pos size stride cap ni ->w2n ni<=cap ->w2n nl<=cap ->w2n n<=cap ->w2n p<=cap ->code s=Yi ->Ya s(strlit "t")tab ->Ya s(strlit "d")d ->Ya s(strlit "nl")nl ->Ya s(strlit "n")n ->Ya s(strlit "p")p ->evaluate(YoZ,s)=(Some(panSem.Return ret),t) ->forall cell,cell<>(tab+n2w 56)%w ->cell<>(tab+n2w 64)%w ->YwA cell nodes((cap+1)*32) ->memory t cell=memory s cell.
Proof.
intros Layout BI BL BN BP Code T Bit L N P Run.
change YoZ with(DecCall(strlit "ni")One(strlit "htab_new_internal")[Var Local(strlit "t");Var Local(strlit "d")]Yu0)in Run.
destruct(Ybc _ _ _ _ _ _ _ _ Run)as(vs&pc&ls&sh&id&z&fin&Args&Look&Call&Tail& ->).
cbn[extra.OPT_MMAP eval]in Args;rewrite T,Bit in Args;injection Args as<-.
assert(Fn:FLOOKUP Yi(strlit "htab_new_internal")=Some([(strlit "t",One);(strlit "bit",One)],(Yh guestFn_htab_new_internal,One)))by(vm_compute;reflexivity).
unfold lookup_code in Look;rewrite Code,Fn in Look;destruct(_&&_)%bool in Look;[injection Look as<- <- <-|discriminate Look].
lazymatch type of Call with evaluate(_,?st)=_=>set(entry:=st)in*end.
destruct(Ybce entry z tab keys nodes order pos size stride cap ni d id Layout BI Code eq_refl eq_refl Call)as(-> &New).
lazymatch type of Tail with evaluate(_,?st)=_=>set(pre:=st)in*end.
pose proof New as((Range&_&_&_&_&_&_&_&Ns&_) &_).
assert(Tp:Ya pre(strlit "t")tab)by(apply Yat;[discriminate|exact T]).
assert(Read:eval pre(Ye3 40)=Some(ValWord nodes))by(exact(Ydt pre tab 40 nodes Tp(proj1 Ns)(proj2 Ns))).
intros cell Root Count Apart;transitivity(memory pre cell).
- eapply(YbkD pre fin tab nodes order cap ni nl n p ret cell Range Root Apart BI BL BN BP Tp Read(YaT _ _ _));[apply Yat;[discriminate|exact L]|apply Yat;[discriminate|exact N]|apply Yat;[discriminate|exact P]|exact Tail].
- destruct Layout as((R&_&_&_&_&_&_&_&Ns0&_) &Head).
assert(Bound:w2n ni<=w2n(n2w cap:word 64))by(rewrite w2n_n2w,N.mod_small;[exact BI|destruct R as(_&NR&OR);change(w2n Yy)with 2952790016 in OR;change(dimword 64)with 18446744073709551616;lia]).
assert(H:YDM entry tab ni(n2w cap))by(intros off w Case;apply Head;destruct Case as[Eq|[Eq|Eq]];auto).
destruct(YbX4 entry z tab nodes ni(n2w cap)d _ Code eq_refl eq_refl H Bound Ns0 Call)as(_&Writes).
change(memory z cell=memory entry cell);rewrite Writes,YVD by exact(YbkB tab nodes order cap ni cell R BI Apart);destruct(decide _);[exfalso;apply Count;congruence|reflexivity].
Qed.
End QaDn.
Module QkM.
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
Import Qae Qh5 Qaa Qad QN QT Qa6 Qbe QaZ Qao Qbb Qgn Qzu QdL.
Import Q6M QBN.
Import alignment.
Import Parameters.
Import QFb QGk QaDn Qht QaP.
Definition YbkF out scratch frame keys nodes order stride cap:=forall a,cells(Y0C out scratch frame)a ->YwA a keys((cap+1)*stride) /\YwA a nodes((cap+1)*32) /\YwA a order((cap+1)*8).
Lemma YbkG out scratch frame tab(heap:word 64) :w2n tab+88<=w2n heap ->w2n out+96<=w2n heap -> (w2n tab+88<=w2n out+80 \/w2n out+96<=w2n tab) ->forall a,cells(Y0C out scratch frame)a ->forall off,off<88 ->a<>(tab+n2w off)%w.
Proof.
intros Low Fits Apart a Owned off Bound Eq;apply(f_equal w2n)in Eq;cbn[Y0C YbCH Yja cells]in Owned.
destruct Owned as[->| ->];rewrite !Yo in Eq by(pose proof(w2n_lt heap);lia);lia.
Qed.
Theorem YbkH {F} (s t:state 64 F)tab heap keys nodes order pos size stride cap next n p d value ret out scratch frame:fresh_layout s tab keys nodes order pos size stride cap next ->w2n next+1<=cap ->w2n pos<cap ->w2n n<=cap ->w2n p<=cap ->Yn s heap ->w2n tab+88<=w2n heap ->w2n heap<=w2n Yy ->2<=cap ->mapped s ->Ya s(strlit "t")tab ->Ya s(strlit "d")d ->FLOOKUP(locals s)(strlit "value")=Some(Val value) ->Ya s(strlit "n")n ->Ya s(strlit "p")p ->evaluate(YjI,s)=(Some(panSem.Return ret),t) ->w2n out+96<=w2n heap ->(w2n tab+88<=w2n out+80 \/w2n out+96<=w2n tab) ->YbkF out scratch frame keys nodes order stride cap ->forall cell,cells(Y0C out scratch frame)cell ->memory t cell=memory s cell.
Proof.
intros(Lay&Head)Room Pos BN BP Hp Low Lim Min M T Bit V N P Run.
change YjI with(DecCall(strlit "nl")One(strlit "htab_new_leaf")[Var Local(strlit "t");Var Local(strlit "key");Var Local(strlit "value")]YoZ)in Run.
destruct(Ybc _ _ _ _ _ _ _ _ Run)as(vs&pc&ls&sh&id&z&fin&Args&Look&Call&Tail& ->).
cbn[extra.OPT_MMAP eval]in Args;rewrite T,V in Args;destruct(FLOOKUP(locals s)(strlit "key"));[injection Args as<-|discriminate Args].
assert(Fn:FLOOKUP Yi(strlit "htab_new_leaf")=Some([(strlit "t",One);(strlit "key",One);(strlit "value",One)],(Yh guestFn_htab_new_leaf,One)))by(vm_compute;reflexivity).
unfold lookup_code in Look;rewrite(proj1 M),Fn in Look;destruct(_&&_)%bool in Look;[injection Look as<- <- <-|discriminate Look].
lazymatch type of Call with evaluate(_,?st)=_=>set(entry:=st)in*end.
destruct(Y73 entry z tab next size stride keys nodes order pos cap value id M eq_refl eq_refl Head ltac:(lia)Pos Lay Call)as(-> &_&Next&Layout).
lazymatch type of Tail with evaluate(_,?st)=_=>set(pre:=st)in*end.
pose proof Lay as((_&_&OR) &_);change(w2n Yy)with 2952790016 in OR.
assert(BI:w2n(next+n2w 1)%w<=cap)by(rewrite Yo by(change(dimword 64)with 18446744073709551616;lia);lia).
intros Fits Apart Arrays cell Owned;pose proof(YbkG _ _ _ _ _ Low Fits Apart cell Owned)as Header;transitivity(memory pre cell).
- exact(YbkE pre fin tab keys nodes order(pos+n2w 1)%w size stride cap(next+n2w 1)%w next n p d ret(conj Layout Next)BI ltac:(lia)BN BP(eq_trans(evaluate_code_invariant _ _ _ _ Call)(proj1 M))ltac:(apply Yat;[discriminate|exact T])ltac:(apply Yat;[discriminate|exact Bit]) (YaT _ _ _)ltac:(apply Yat;[discriminate|exact N])ltac:(apply Yat;[discriminate|exact P])Tail cell(Header 56 ltac:(lia)) (Header 64 ltac:(lia)) (proj1(proj2(Arrays cell Owned)))).
- exact(YbkC entry z tab heap next size stride keys nodes order pos cap value _ out scratch frame M eq_refl eq_refl Head Hp Low Lim Min ltac:(lia) (fun _=>Pos)Lay Fits Apart Arrays Call cell Owned).
Qed.
End QkM.
Module QaDo.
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
Import QT QU QN Qax Qek QQ.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import Qae Qh5 Qad QN QT QsX Qa6 Qbe Qao Qbb Qgn Qes QoE QqH QaL QdN QdL QaB4 QDv QaCE QSW QaDl QGk Qht QaP.
Theorem YbkI {F}(s t:state 64 F)tab heap keys nodes order pos size stride cap idx bit ret out scratch frame:mapped s ->Ya s(strlit "t")tab ->Ya s(strlit "bit")bit ->Ydj s tab(n2w 0)idx cap stride ->Yn s heap ->w2n tab+88<=w2n heap ->w2n heap<=w2n Yy ->2<=cap ->cap<w2n idx<=cap+1 ->YdQ s tab keys nodes order pos size stride cap ->evaluate(Yh guestFn_htab_new_internal,s)=(Some(panSem.Return ret),t) ->ret=ValWord idx/\ (exists ns ord,YmX tab ns ord(2*cap) /\w2n heap<=w2n ns/\Yao t tab 40 ns) /\ (w2n out+96<=w2n heap -> (w2n tab+88<=w2n out+80 \/w2n out+96<=w2n tab) ->forall cell,cells(Y0C out scratch frame)cell ->memory t cell=memory s cell).
Proof.
intros M T Bit Head Hp Low Lim Min Grow Layout0 Run.
pose proof Layout0 as(Ranges&KeyLow&Room&P&Width&Len&Str&K&N&Count&O).
pose proof Ranges as(_&RoomN&RoomO);change(w2n Yy)with 2952790016 in RoomO.
assert(Small:cap+2<dimword 64/\ size+32<dimword 64)by(change(dimword 64)with 18446744073709551616;nia).
change(evaluate(DecCall(strlit "n")One(strlit "htab_new_node")[Var Local(strlit "t")]Y5R,s)=(Some(panSem.Return ret),t))in Run.
destruct(Ybc _ _ _ _ _ _ _ _ Run)as(vs&pc&ls&sh&id&z&fin&A&L&Node&Tail& ->).
cbn[extra.OPT_MMAP eval]in A;rewrite T in A;injection A as<-.
assert(Fn:FLOOKUP Yi(strlit "htab_new_node")=Some([(strlit "t",One)],(Yh guestFn_htab_new_node,One)))by(vm_compute;reflexivity).
unfold lookup_code in L;rewrite(proj1 M),Fn in L;destruct(_&&_)%bool in L;[injection L as<- <- <-|discriminate L].
lazymatch type of Node with evaluate(_,?st)=_=>set(entry:=st)in*end.
lazymatch type of Tail with evaluate(_,?st)=_=>set(pre:=st)in*end.
assert(Fit:Yi9 cap stride/\ YjM cap stride).
{ unfold Yi9,YjM;split;intros d[->|[->| ->]];change(dimword 64)with 18446744073709551616;nia. }
destruct Fit as[Fit Large].
assert(Slots:Yacf entry tab size pos)by(split;[exact Len|split;[exact Count|intros f[->|[->| ->]];first[exact(proj1 K)|exact(proj1 N)|exact(proj1 O)]]]).
destruct(YbZ0 entry z tab heap idx size stride pos cap id(proj1 M)eq_refl Head Hp Low Lim ltac:(lia)Fit Large Slots ltac:(lia)ltac:(lia)Width ltac:(lia)Node)as(ns&ord&stop&Lz&Hz&Bz&Limit).
destruct(YacJ entry z tab heap idx cap stride id(proj1 M)eq_refl Head Hp Low Lim ltac:(lia)Fit Large Node)as(-> &Header).
unfold YacH in Header;destruct(N.ltb_spec cap(w2n idx));[|lia].
assert(Cp:code pre=Yi)by(change(code z=Yi);rewrite(evaluate_code_invariant _ _ _ _ Node);exact(proj1 M)).
assert(Tp:Ya pre(strlit "t")tab)by(apply Yat;[discriminate|exact T]).
assert(Bp:Ya pre(strlit "bit")bit)by(apply Yat;[discriminate|exact Bit]).
pose proof Lz as(Range&_&_&_&_&_&_&_&Ns&_).
destruct(Ybc0 pre fin tab ns idx bit ret Tp(YaT _ _ _)Bp Ns Tail)as(Id&Domains&Writes).
split;[exact Id|split].
- exists ns,ord;split;[exact Range|]. split;[pose proof Lz as(_&_&Space&_);lia|split].
+change(memaddrs fin(tab+n2w 40)%w);rewrite(proj1(evaluate_invariants _ _ _ _ Tail));exact(proj1 Ns).
+pose proof(YbWW pre fin tab ns ord(2*cap)idx bit ret Range ltac:(lia) (Ydt pre tab 40 ns Tp(proj1 Ns)(proj2 Ns)) (YaT _ _ _)Bp Tail)as(_&_&Hdr).
exact(eq_trans(Hdr 40 ltac:(lia))(proj2 Ns)).
- intros Fits Apart cell Owned.
pose proof(YbjQ out scratch frame heap Fits cell Owned)as Below.
transitivity(memory pre cell).
+change(memory fin cell=memory pre cell);rewrite Writes,YVD;[reflexivity|].
apply(YbkB tab ns ord(2*cap)idx cell Range ltac:(lia)).
left;pose proof Lz as(_&_&Space&_);lia.
+exact(Ybk9 entry z tab heap cap stride idx _ out scratch frame(proj1 M)eq_refl Head Hp Low Lim ltac:(lia)Fit Large Fits Apart Node cell Owned).
Qed.
End QaDo.
Module QaDp.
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
Import QT QU QN Qax QQ Qil.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import Qae Qh5 Qaa Qad QN QT QsX Qa6 Qbe Qao Qbb Qgn Qzu QdL.
Import Q6M QBN.
Import alignment.
Import Parameters.
Import QFb QGk QaDn Qht QaP QaDm QkM QaB5 QaDo.
Theorem YbkJ {F} (s t:state 64 F)tab heap keys nodes order pos size stride cap next n p d value ret out scratch frame:fresh_layout s tab keys nodes order pos size stride cap next ->Yn s heap ->w2n tab+88<=w2n heap ->w2n heap<=w2n Yy ->2<=cap ->cap<w2n next<=cap+1 ->w2n n<=cap ->w2n p<=cap ->mapped s ->Ya s(strlit "t")tab ->Ya s(strlit "d")d ->FLOOKUP(locals s)(strlit "value")=Some(Val value) ->Ya s(strlit "n")n ->Ya s(strlit "p")p ->evaluate(YjI,s)=(Some(panSem.Return ret),t) ->w2n out+96<=w2n heap ->(w2n tab+88<=w2n out+80 \/w2n out+96<=w2n tab) ->forall cell,cells(Y0C out scratch frame)cell ->memory t cell=memory s cell.
Proof.
intros(Lay&Head)Hp Low Lim Min Grows BN BP M T Bit V N P Run.
change YjI with(DecCall(strlit "nl")One(strlit "htab_new_leaf")[Var Local(strlit "t");Var Local(strlit "key");Var Local(strlit "value")]YoZ)in Run.
destruct(Ybc _ _ _ _ _ _ _ _ Run)as(vs&pc&ls&sh&id&z&fin&Args&Look&Call&Tail& ->).
cbn[extra.OPT_MMAP eval]in Args;rewrite T,V in Args;destruct(FLOOKUP(locals s)(strlit "key"));[injection Args as<-|discriminate Args].
assert(Fn:FLOOKUP Yi(strlit "htab_new_leaf")=Some([(strlit "t",One);(strlit "key",One);(strlit "value",One)],(Yh guestFn_htab_new_leaf,One)))by(vm_compute;reflexivity).
unfold lookup_code in Look;rewrite(proj1 M),Fn in Look;destruct(_&&_)%bool in Look;[injection Look as<- <- <-|discriminate Look].
lazymatch type of Call with evaluate(_,?st)=_=>set(entry:=st)in*end.
destruct(YbZ1 entry z tab heap next size stride keys nodes order pos cap value id M eq_refl eq_refl Head Hp Low Lim Min Grows Lay Call)as(ns&ord&stop& -> &_&_&_&Next&Layout).
lazymatch type of Tail with evaluate(_,?st)=_=>set(pre:=st)in*end.
pose proof Lay as((_&_&OR) &_);change(w2n Yy)with 2952790016 in OR.
assert(BI:w2n(next+n2w 1)%w<=2*cap)by(rewrite Yo by(change(dimword 64)with 18446744073709551616;lia);lia).
intros Fits Apart cell Owned;pose proof(YbkG _ _ _ _ _ Low Fits Apart cell Owned)as Header;pose proof(YbjQ _ _ _ _ Fits cell Owned)as Below;transitivity(memory pre cell).
- assert(NodeOut:YwA cell ns((2*cap+1)*32))by(left;pose proof Layout as(_&_&Room&_);lia).
exact(YbkE pre fin tab heap ns ord(pos+n2w 1)%w size stride(2*cap)(next+n2w 1)%w next n p d ret(conj Layout Next)BI ltac:(lia)ltac:(lia)ltac:(lia) (eq_trans(evaluate_code_invariant _ _ _ _ Call)(proj1 M))ltac:(apply Yat;[discriminate|exact T])ltac:(apply Yat;[discriminate|exact Bit]) (YaT _ _ _)ltac:(apply Yat;[discriminate|exact N])ltac:(apply Yat;[discriminate|exact P])Tail cell(Header 56 ltac:(lia)) (Header 64 ltac:(lia))NodeOut).
- exact(YbkA entry z tab heap next size stride keys nodes order pos cap value _ out scratch frame M eq_refl eq_refl Head Hp Low Lim Min Grows Lay Call Fits Apart cell Owned).
Qed.
Theorem YbkK {F} (s t:state 64 F)tab heap keys nodes order pos size stride cap ni nl n p d ret out scratch frame:fresh_layout s tab keys nodes order pos size stride cap ni ->Yn s heap ->w2n tab+88<=w2n heap ->w2n heap<=w2n Yy ->2<=cap ->cap<w2n ni<=cap+1 ->w2n nl<=cap ->w2n n<=cap ->w2n p<=cap ->mapped s ->Ya s(strlit "t")tab ->Ya s(strlit "d")d ->Ya s(strlit "nl")nl ->Ya s(strlit "n")n ->Ya s(strlit "p")p ->evaluate(YoZ,s)=(Some(panSem.Return ret),t) ->w2n out+96<=w2n heap ->(w2n tab+88<=w2n out+80 \/w2n out+96<=w2n tab) ->forall cell,cells(Y0C out scratch frame)cell ->memory t cell=memory s cell.
Proof.
intros(Layout&Head)Hp Low Lim Min BI BL BN BP M T Bit L N P Run;pose proof(proj1 M)as Code.
change YoZ with(DecCall(strlit "ni")One(strlit "htab_new_internal")[Var Local(strlit "t");Var Local(strlit "d")]Yu0)in Run.
destruct(Ybc _ _ _ _ _ _ _ _ Run)as(vs&pc&ls&sh&id&z&fin&Args&Look&Call&Tail& ->).
cbn[extra.OPT_MMAP eval]in Args;rewrite T,Bit in Args;injection Args as<-.
assert(Fn:FLOOKUP Yi(strlit "htab_new_internal")=Some([(strlit "t",One);(strlit "bit",One)],(Yh guestFn_htab_new_internal,One)))by(vm_compute;reflexivity).
unfold lookup_code in Look;rewrite Code,Fn in Look;destruct(_&&_)%bool in Look;[injection Look as<- <- <-|discriminate Look].
lazymatch type of Call with evaluate(_,?st)=_=>set(entry:=st)in*end.
destruct(YbkI entry z tab heap keys nodes order pos size stride cap ni d id out scratch frame M eq_refl eq_refl Head Hp Low Lim Min BI Layout Call)as(-> & (ns&ord&Range&After&Ns) &Frame).
lazymatch type of Tail with evaluate(_,?st)=_=>set(pre:=st)in*end.
assert(Tp:Ya pre(strlit "t")tab)by(apply Yat;[discriminate|exact T]).
assert(Read:eval pre(Ye3 40)=Some(ValWord ns))by(exact(Ydt pre tab 40 ns Tp(proj1 Ns)(proj2 Ns))).
intros Fits Apart cell Owned;pose proof(YbkG _ _ _ _ _ Low Fits Apart cell Owned)as Header;pose proof(YbjQ _ _ _ _ Fits cell Owned)as Below;transitivity(memory pre cell).
- assert(NodeOut:YwA cell ns((2*cap+1)*32))by(left;lia).
eapply(YbkD pre fin tab ns ord(2*cap)ni nl n p ret cell Range(Header 56 ltac:(lia))NodeOut ltac:(lia)ltac:(lia)ltac:(lia)ltac:(lia)Tp Read(YaT _ _ _));[apply Yat;[discriminate|exact L]|apply Yat;[discriminate|exact N]|apply Yat;[discriminate|exact P]|exact Tail].
- exact(Frame Fits Apart cell Owned).
Qed.
Theorem YbkL {F} (s t:state 64 F)tab heap keys nodes order pos size stride cap next n p d value ret out scratch frame:fresh_layout s tab keys nodes order pos size stride cap next ->Yn s heap ->w2n tab+88<=w2n heap ->w2n heap<=w2n Yy ->2<=cap ->w2n next=cap ->w2n pos<cap ->w2n n<=cap ->w2n p<=cap ->mapped s ->Ya s(strlit "t")tab ->Ya s(strlit "d")d ->FLOOKUP(locals s)(strlit "value")=Some(Val value) ->Ya s(strlit "n")n ->Ya s(strlit "p")p ->evaluate(YjI,s)=(Some(panSem.Return ret),t) ->w2n out+96<=w2n heap ->(w2n tab+88<=w2n out+80 \/w2n out+96<=w2n tab) ->YbkF out scratch frame keys nodes order stride cap ->forall cell,cells(Y0C out scratch frame)cell ->memory t cell=memory s cell.
Proof.
intros(Lay&Head)Hp Low Lim Min Room Pos BN BP M T Bit V N P Run.
change YjI with(DecCall(strlit "nl")One(strlit "htab_new_leaf")[Var Local(strlit "t");Var Local(strlit "key");Var Local(strlit "value")]YoZ)in Run.
destruct(Ybc _ _ _ _ _ _ _ _ Run)as(vs&pc&ls&sh&id&z&fin&Args&Look&Call&Tail& ->).
cbn[extra.OPT_MMAP eval]in Args;rewrite T,V in Args;destruct(FLOOKUP(locals s)(strlit "key"));[injection Args as<-|discriminate Args].
assert(Fn:FLOOKUP Yi(strlit "htab_new_leaf")=Some([(strlit "t",One);(strlit "key",One);(strlit "value",One)],(Yh guestFn_htab_new_leaf,One)))by(vm_compute;reflexivity).
unfold lookup_code in Look;rewrite(proj1 M),Fn in Look;destruct(_&&_)%bool in Look;[injection Look as<- <- <-|discriminate Look].
lazymatch type of Call with evaluate(_,?st)=_=>set(entry:=st)in*end.
destruct(Y73 entry z tab next size stride keys nodes order pos cap value id M eq_refl eq_refl Head ltac:(lia)Pos Lay Call)as(-> &Globals&Next&Layout).
lazymatch type of Tail with evaluate(_,?st)=_=>set(pre:=st)in*end.
pose proof Lay as((_&_&OR) &_);change(w2n Yy)with 2952790016 in OR.
assert(BI:w2n(next+n2w 1)%w=cap+1)by(rewrite Yo by(change(dimword 64)with 18446744073709551616;lia);lia).
intros Fits Apart Arrays cell Owned;transitivity(memory pre cell).
- assert(Heap:Yn pre heap)by(change(Yn z heap);unfold Yn;rewrite Globals;exact Hp).
exact(YbkK pre fin tab heap keys nodes order(pos+n2w 1)%w size stride cap(next+n2w 1)%w next n p d ret out scratch frame(conj Layout Next)Heap Low Lim Min ltac:(lia)ltac:(lia)BN BP(YI _ _ _ _ Call M)ltac:(apply Yat;[discriminate|exact T])ltac:(apply Yat;[discriminate|exact Bit]) (YaT _ _ _)ltac:(apply Yat;[discriminate|exact N])ltac:(apply Yat;[discriminate|exact P])Tail Fits Apart cell Owned).
- exact(YbkC entry z tab heap next size stride keys nodes order pos cap value _ out scratch frame M eq_refl eq_refl Head Hp Low Lim Min ltac:(lia) (fun _=>Pos)Lay Fits Apart Arrays Call cell Owned).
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
Import QT QU QN QQ.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import Qae Qh5 Qad QN QT QsX Qa6 Qao Qbb Qgn Qes Qzu QdL.
Import Q6M Qlj QdN.
Import alignment.
Import Parameters.
Import QaBe Q8y Qna QaBb QAh Qab Qm0 QFb QaDp QkM QaP Qht.
Theorem YbkM {F} (s t:state 64 F)tab heap keys nodes order pos size stride cap root next d live tag value key side leaf ret out scratch frame:let ni:=(next+n2w 1)%w in let count:=(pos+n2w 1)%w in let bits:=(n2w size*n2w 8)%w in let stored:=fun i=>slot_address keys i stride in YdQ s tab keys nodes order pos size stride cap ->YDZ s tab nodes order root(n2w size)pos cap live tag ->Ydj s tab(n2w 0)next cap stride ->0<w2n next ->w2n next<=cap+1 ->(w2n next<=cap ->w2n pos<cap) ->2<=cap ->Yn s heap ->w2n tab+88<=w2n heap ->w2n heap<=w2n Yy -> (forall i,live i ->0<w2n i<w2n next) ->mapped s ->Ya s(strlit "t")tab ->Ya s(strlit "d")d ->FLOOKUP(locals s)(strlit "value")=Some(Val value) ->Ya s(strlit "key")key ->w2n d<w2n bits ->tag leaf=bits ->YLZ s nodes live tag stored bits ->Yc6 s key d=Some side ->Yc6 s(stored leaf)d=Some(negb side) ->lookup_path(YuK s nodes key tag)(fun j=>j=n2w 0 \/tag j=bits)root leaf ->evaluate(YE2 YjI,s)=(Some(panSem.Return ret),t) ->w2n out+96<=w2n heap ->(w2n tab+88<=w2n out+80 \/w2n out+96<=w2n tab) ->YbkF out scratch frame keys nodes order stride cap ->forall cell,cells(Y0C out scratch frame)cell ->memory t cell=memory s cell.
Proof.
intros ni count bits stored Lay Index Head Nonzero Room Pos Min Hp Low Lim Before M T D V Key Cut Leaf Parts Query Opp Path Run.
pose proof Index as((Lo&NR&OR) &_&_&_& [ND NV] &_& [RD RV] & (Tree&Top&_) &_).
pose proof Lay as(_&KL&KR&_&W&_);change(w2n Yy)with 2952790016 in OR.
assert(NZ:forall i,live i ->i<>n2w 0)by(intros i L Eq;specialize(Before i L);rewrite Eq in Before;change(0<0<w2n next)in Before;lia).
destruct(Ybat s t YjI nodes root bits live tag d key stored leaf ret NZ Tree Top D Cut Key Leaf Parts ltac:(rewrite Query,Opp;destruct side;discriminate)Path(Ydt s tab 40 nodes T ND NV)(Ydt s tab 56 root T RD RV)Run)as(u&fin& (i&p&I&L&P&Par&Strict&Located) &Fr&Loc&Tail&Final).
assert(Tu:Ya u(strlit "t")tab)by(unfold Ya;rewrite(Loc(strlit "t")eq_refl ltac:(discriminate)ltac:(discriminate)ltac:(discriminate));exact T).
assert(Du:Ya u(strlit "d")d)by(unfold Ya;rewrite(Loc(strlit "d")eq_refl ltac:(discriminate)ltac:(discriminate)ltac:(discriminate));exact D).
assert(Vu:FLOOKUP(locals u)(strlit "value")=Some(Val value))by(rewrite(Loc(strlit "value")eq_refl ltac:(discriminate)ltac:(discriminate)ltac:(discriminate));exact V).
assert(LayU:fresh_layout u tab keys nodes order pos size stride cap next).
{ change(fresh_layout(Yj u)tab keys nodes order pos size stride cap next);rewrite Fr;exact(conj Lay Head). }
assert(BN:w2n i<=cap)by(pose proof(Before i L);lia).
assert(BP:w2n p<=cap)by(destruct Par as[(-> &_)|(VP&_)];[apply N.le_0_l|pose proof(Before p VP);lia]).
intros Fits Apart Arrays cell Owned;change(memory(Yj t)cell=memory(Yj s)cell);rewrite<-Final,<-Fr.
assert(Hpu:Yn u heap)by(change(Yn(Yj u)heap);rewrite Fr;exact Hp).
assert(Mu:mapped u)by(change(mapped(Yj u));rewrite Fr;exact M).
destruct(N.lt_trichotomy(w2n next)cap)as[Free|[Edge|Full]].
- exact(YbkH u fin tab heap keys nodes order pos size stride cap next i p d value ret out scratch frame LayU ltac:(lia) (Pos ltac:(lia))BN BP Hpu Low Lim Min Mu Tu Du Vu I P Tail Fits Apart Arrays cell Owned).
- exact(YbkL u fin tab heap keys nodes order pos size stride cap next i p d value ret out scratch frame LayU Hpu Low Lim Min Edge(Pos ltac:(lia))BN BP Mu Tu Du Vu I P Tail Fits Apart Arrays cell Owned).
- exact(YbkJ u fin tab heap keys nodes order pos size stride cap next i p d value ret out scratch frame LayU Hpu Low Lim Min(conj Full Room)BN BP Mu Tu Du Vu I P Tail Fits Apart cell Owned).
Qed.
End QaDq.
Module QaDr.
Import Base Classical.
Import words.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import QU Qil QaP QaBs QQx Qe2.
Open Scope N_scope.
Local Opaque evaluate.
Theorem YbkN {F} (s t:state 64 F)nodes idx value result a:eval s(Ye3 40) =Some(ValWord nodes) ->Ya s(strlit "leaf")idx ->eval s(Var Local(strlit "value")) =Some(panSem.Val value) ->a<>Yb1 nodes idx(n2w 8) ->evaluate(YQd,s) = (result,t) ->memory t a=memory s a.
Proof.
intros Nodes Leaf Value Disjoint Run.
change(evaluate(Seq(Store YbbM(Var Local(strlit "value"))) (panLang.Return(Const(n2w 0))),s) = (result,t))in Run.
rewrite evaluate_eqn in Run. cbn[evaluate_body]in Run. rewrite fix_clock_evaluate in Run.
destruct(evaluate(Store YbbM(Var Local(strlit "value")),s))as[r next]eqn:StoreRun.
assert(Address:eval s YbbM=Some(ValWord(Yb1 nodes idx(n2w 8)))).
{ unfold YbbM. cbn[eval extra.OPT_MMAP].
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
End QaDr.
Module Qof.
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
Import QT QU QN Qax QQ Qil.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import Qae Qh5 Qad Qa1 QN QT QsX Qa6 Qbe Qao Qbb Qgn Qes QeM QaL QdL.
Import Q6M QdN.
Import alignment.
Import Parameters.
Import Q8y QaBb QPQ Qm0 QOe QQx Qab QaCA QaCB QU9 Qsz QxY QeM Q7U QgQ QaDq QkM QGk QaDr Qd4 QaP Qht.
Theorem YbkO {F} (s t:state 64 F)tab heap keys nodes order pos size stride cap root next live tag value key leaf ret out scratch frame:let stored:=fun i=>slot_address keys i stride in let bits:=(n2w size*n2w 8)%w in YdQ s tab keys nodes order pos size stride cap ->YvE s tab nodes order root size pos cap live tag stored ->Ydj s tab(n2w 0)next cap stride ->0<w2n next ->w2n next<=cap+1 ->(w2n next<=cap ->w2n pos<cap) ->2<=cap ->Yn s heap ->w2n tab+88<=w2n heap ->w2n heap<=w2n Yy -> (forall i,live i ->0<w2n i<w2n next) ->mapped s ->Ya s(strlit "t")tab ->FLOOKUP(locals s)(strlit "value")=Some(Val value) ->Ya s(strlit "key")key ->Ya s(strlit "klen")(n2w size) ->Ylj size ->Ya s(strlit "leaf")leaf ->live leaf ->tag leaf=bits ->eval s Yo7=Some(ValWord(stored leaf)) ->lookup_path(YuK s nodes key tag)(fun j=>j=n2w 0 \/tag j=bits)root leaf ->evaluate(YqM,s)=(Some(panSem.Return ret),t) ->w2n out+96<=w2n heap ->(w2n tab+88<=w2n out+80 \/w2n out+96<=w2n tab) ->YbkF out scratch frame keys nodes order stride cap ->forall cell,cells(Y0C out scratch frame)cell ->memory t cell=memory s cell.
Proof.
intros stored bits Lay Routed Head Nonzero Room Pos Min Hp Low Lim Before M T V Key Len Width Leaf Live Tag A Path Run.
destruct(Ybbo s t(stored leaf)key size ret M Key A Len Width Run)as[(f&w&fin&Ne&Up&Frame)|(f&g&d&fin&side&Small&Side&Opp&Earlier&New&Frame)].
- lazymatch type of Up with evaluate(_,?st)=_=>set(pre:=st)in Up end.
intros Fits Apart Arrays cell Owned;change(memory(Yj t)cell=memory s cell);rewrite Frame.
pose proof Lay as(Range&_&_&_&_&_&_&_&Ns&_).
apply(YbkN pre fin nodes leaf value(Some(panSem.Return ret))cell).
+apply(Ydt pre tab 40 nodes);[unfold pre,Ya;cbn[set_clock set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact T|exact(proj1 Ns)|exact(proj2 Ns)].
+unfold pre,Ya;cbn[set_clock set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact Leaf.
+unfold pre;cbn[eval set_clock set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact V.
+intro Eq;apply(YbkB tab nodes order cap leaf cell Range ltac:(pose proof(Before leaf Live);lia) (proj1(proj2(Arrays cell Owned))));exists 8;split;[cbn;tauto|exact Eq].
+exact Up.
- lazymatch type of New with evaluate(_,?st)=_=>set(pre:=st)in New end.
destruct Routed as(Index&Part&Prefix).
assert(Cut:w2n d<w2n bits)by(unfold bits;rewrite word_mul_n2w,w2n_n2w,N.mod_small;[exact Small|exact(proj2(Ybbm _ Width))]).
assert(Tu:Ya pre(strlit "t")tab)by(unfold pre,Ya;cbn[set_clock set_var set_locals locals];rewrite !FLOOKUP_UPDATE;exact T).
assert(Ku:Ya pre(strlit "key")key)by(unfold pre,Ya;cbn[set_clock set_var set_locals locals];rewrite !FLOOKUP_UPDATE;exact Key).
assert(Vu:FLOOKUP(locals pre)(strlit "value")=Some(Val value))by(unfold pre;cbn[set_clock set_var set_locals locals];rewrite !FLOOKUP_UPDATE;exact V).
assert(Du:Ya pre(strlit "d")d)by apply YaT.
intros Fits Apart Arrays cell Owned;change(memory(Yj t)cell=memory s cell);rewrite Frame.
exact(YbkM pre fin tab heap keys nodes order pos size stride cap root next d live tag value key side leaf ret out scratch frame Lay Index Head Nonzero Room Pos Min Hp Low Lim Before M Tu Du Vu Ku Cut Tag ltac:(rewrite word_mul_n2w;exact Part)Side Opp Path New Fits Apart Arrays cell Owned).
Qed.
Theorem YbkP {F} (s t:state 64 F)tab heap keys nodes order pos size stride cap next value key ret out scratch frame:YwF s tab keys nodes order size stride cap pos next ->0<w2n next ->w2n next<=cap+1 ->(w2n next<=cap ->w2n pos<cap) ->2<=cap ->Yn s heap ->w2n tab+88<=w2n heap ->w2n heap<=w2n Yy ->mapped s ->Ya s(strlit "t")tab ->FLOOKUP(locals s)(strlit "value")=Some(Val value) ->Ya s(strlit "key")key ->Ylj size ->evaluate(Yh guestFn_htab_set,s)=(Some(panSem.Return ret),t) ->w2n out+96<=w2n heap ->(w2n tab+88<=w2n out+80 \/w2n out+96<=w2n tab) ->YbkF out scratch frame keys nodes order stride cap ->forall cell,cells(Y0C out scratch frame)cell ->memory t cell=memory s cell.
Proof.
intros((Lay&Head) &root&live&tag&Routed&Before)Nonzero Room Pos Min Hp Low Lim M T V K Width Run.
set(stored:=fun i=>slot_address keys i stride)in*.
pose proof Routed as((R&_&Len&_&Ns&_&Root& (Tree&Top&_) &_) &_).
pose proof Lay as(_&_&_&_&_&_&Str&Ks&_).
destruct(returned_decl _ _ _ _ _ _ _ Run)as(len&last1&Read&R1& ->).
change(eval s(Ye3 0)=Some len)in Read;rewrite(Ydt _ _ _ _ T(proj1 Len) (proj2 Len))in Read;injection Read as<-.
destruct(returned_decl _ _ _ _ _ _ _ R1)as(str&last2&ReadS&R2& ->).
assert(T1:Ya(set_var(strlit "klen")(ValWord(n2w size))s)(strlit "t")tab)by(apply Yat;[discriminate|exact T]).
change(eval(set_var(strlit "klen")(ValWord(n2w size))s)(Ye3 8)=Some str)in ReadS.
rewrite(Ydt _ _ _ _ T1(proj1 Str)(proj2 Str))in ReadS;injection ReadS as<-.
lazymatch type of R2 with evaluate(_,?st)=_=>set(before:=st)in*end.
assert(Tb:Ya before(strlit "t")tab)by(unfold before,Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;exact T).
destruct(Ybc _ _ _ _ _ _ _ _ R2)as(vs&b&ls&rt&val&z&u&A&L&Call&Tail& ->);clear Run R1 R2.
assert(Kb:Ya before(strlit "key")key)by(unfold before,Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;exact K).
cbn[extra.OPT_MMAP eval]in A;rewrite Tb,Kb in A;injection A as<-.
assert(Fn:FLOOKUP Yi(strlit "htab_find_leaf")=Some([(strlit "t",One);(strlit "key",One)],(Yh guestFn_htab_find_leaf,One)))by(vm_compute;reflexivity).
unfold lookup_code in L;change(code before)with(code s)in L;rewrite(proj1 M),Fn in L;destruct(_&&_)%bool in L;[|discriminate L].
injection L as B LS RT;subst b ls rt.
lazymatch type of Call with evaluate(_,?st)=_=>set(entry:=st)in*end.
destruct(Ybbw entry z tab(n2w size)nodes root live tag key val eq_refl eq_refl Len Ns Root Tree Top Call)as(leaf& -> &Valid&Path).
destruct(YbXq entry z tab(n2w size)nodes root live tag _ eq_refl Len Ns Root Tree Top Call)as(other&Eq&_&Terminal);injection Eq as<-.
assert(NZ:leaf<>n2w 0)by(intro Eq;pose proof(Before leaf Valid)as B;rewrite Eq in B;change(0<0<w2n next)in B;lia).
destruct Terminal as[Zero|Tag];[contradiction|].
pose proof(YzD entry z _(proj1 M)Call)as Frame.
destruct(returned_decl _ _ _ _ _ _ _ Tail)as(keyptr&last&KR&End& ->).
lazymatch type of KR with eval ?q _=_=>set(lookup_end:=q)in*end.
assert(Tl:Ya lookup_end(strlit "t")tab)by(unfold lookup_end,before,Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;exact T).
assert(KSlot:Yao lookup_end tab 32 keys)by(change(Yao(Yj z)tab 32 keys);rewrite Frame;exact Ks).
change(eval lookup_end(Ye3 32)=Some keyptr)in KR;rewrite(Ydt _ _ _ _ Tl(proj1 KSlot)(proj2 KSlot))in KR;injection KR as<-.
lazymatch type of End with evaluate(_,?st)=_=>set(st0:=st)in*end.
assert(F0:Yj st0=Yj s)by exact Frame.
assert(L:Ya st0(strlit "leaf")leaf)by(unfold st0,lookup_end,Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;reflexivity).
change(evaluate(Seq(If YmV YqE panLang.Skip)YqM,st0)=(Some(panSem.Return ret),last))in End.
rewrite evaluate_eqn in End;cbn[evaluate_body]in End;rewrite fix_clock_evaluate,(evaluate_eqn(If _ _ _))in End;cbn[evaluate_body]in End.
assert(Z:eval st0 YmV=Some(ValWord(n2w 0))).
{ cbn[YmV eval];rewrite L;cbn[ValWord word_cmp];destruct(bool_decide(leaf=n2w 0))eqn:Q;[apply bool_decide_spec in Q;contradiction|reflexivity]. }
rewrite Z in End;change(negb(bool_decide((n2w 0:word 64)=n2w 0)))with false in End.
rewrite(evaluate_eqn panLang.Skip)in End;cbn[evaluate_body]in End.
assert(Adr:eval st0 Yo7=Some(ValWord(stored leaf))).
{ unfold Yo7,st0,lookup_end,before;cbn[eval extra.OPT_MMAP set_var set_locals locals];rewrite !FLOOKUP_UPDATE.
change(Some(ValWord(keys+(leaf*n2w stride+n2w 0))%w)=Some(ValWord(slot_address keys leaf stride))).
unfold slot_address,byte_offset;rewrite(proj1 WORD_ADD_0),<-(n2w_w2n leaf)at 1;rewrite word_mul_n2w;reflexivity. }
intros Fits Apart Arrays cell Owned;change(memory last cell=memory(Yj s)cell);rewrite<-F0.
apply(YbkO st0 last tab heap keys nodes order pos size stride cap root next live tag value key leaf ret out scratch frame).
- change(YdQ(Yj st0)tab keys nodes order pos size stride cap);rewrite F0;exact Lay.
- exact(Ybbv s st0 _ _ _ _ _ _ _ _ _ _ F0 Routed).
- change(Ydj(Yj st0)tab(n2w 0)next cap stride);rewrite F0;exact Head.
- exact Nonzero.
- exact Room.
- exact Pos.
- exact Min.
- change(Yn(Yj st0)heap);rewrite F0;exact Hp.
- exact Low.
- exact Lim.
- exact Before.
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
- change(lookup_path(YuK(Yj st0)nodes key tag)(fun j=>j=n2w 0 \/tag j=(n2w size*n2w 8)%w)root leaf);rewrite F0;exact Path.
- exact End.
- exact Fits.
- exact Apart.
- exact Arrays.
- exact Owned.
Qed.
End Qof.
Module Qog.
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
Import Qae Qh5 Qad QaI Qa1 Qam QN QT Qa6 Qbe Qao Qbb Qgn Qes QeM QaL QdN QxY Qdj Qsz Qab QBN QkM QGk Qht QaP.
Lemma YbkQ {F} (s t:state 64 F)tab heap idx size stride keys nodes order pos cap value ret out scratch frame:mapped s ->Ya s(strlit "t")tab ->FLOOKUP(locals s)(strlit "value")=Some(Val value) ->Ydj s tab(n2w 0)idx cap stride ->w2n idx<=cap ->w2n pos<cap ->YdQ s tab keys nodes order pos size stride cap ->evaluate(YqE,s)=(Some(panSem.Return ret),t) ->Yn s heap ->w2n tab+88<=w2n heap ->w2n heap<=w2n Yy ->2<=cap ->w2n out+96<=w2n heap ->(w2n tab+88<=w2n out+80 \/w2n out+96<=w2n tab) ->YbkF out scratch frame keys nodes order stride cap ->forall cell,cells(Y0C out scratch frame)cell ->memory t cell=memory s cell.
Proof.
intros M T V Head Ix Bound Layout Run.
destruct(Ybc _ _ _ _ _ _ _ _ Run)as(vs&b&ls&rt&val&z&u&A&L&Call&Tail& ->).
cbn[extra.OPT_MMAP eval]in A;rewrite T,V in A;destruct(FLOOKUP(locals s)(strlit "key"));[injection A as<-|discriminate].
assert(Fn:FLOOKUP Yi(strlit "htab_new_leaf")=Some([(strlit "t",One);(strlit "key",One);(strlit "value",One)],(Yh guestFn_htab_new_leaf,One)))by(vm_compute;reflexivity).
unfold lookup_code in L.
rewrite(proj1 M),Fn in L.
destruct(_&&_)%bool in L;[|discriminate L].
injection L as B LS RT;subst b ls rt.
lazymatch type of Call with evaluate(_,?st)=_=>set(entry:=st)in*end.
destruct(Y73 entry z tab idx size stride keys nodes order pos cap value val M eq_refl eq_refl Head Ix Bound Layout Call)as(Id&G&H&Lay).
subst val;lazymatch type of Tail with evaluate(_,?st)=_=>set(pre:=st)in*end.
assert(Tp:Ya pre(strlit "t")tab)by(apply Yat;[discriminate|exact T]).
destruct(YcV _ _ _ _ _ _ Tail)as(post&Put&End).
destruct(YbQ pre post _(Var Local(strlit "nl"))_ _(Ybg pre _ _(n2w 56)Tp) (YaT _ _ _)Put)as(_&_&Else).
rewrite evaluate_eqn in End;cbn[evaluate_body eval]in End;destruct(_<=?_)in End;[injection End as<- <-|discriminate].
intros Hp Low Lim Min Fits Apart Arrays cell Owned;change(memory post cell=memory s cell);rewrite Else.
- exact(YbkC entry z tab heap idx size stride keys nodes order pos cap value _ out scratch frame M eq_refl eq_refl Head Hp Low Lim Min ltac:(lia) (fun _=>Bound)Layout Fits Apart Arrays Call cell Owned).
- exact(YbkG _ _ _ _ _ Low Fits Apart cell Owned 56 ltac:(lia)).
Qed.
Theorem YbkR {F} (s t:state 64 F)tab heap idx size stride keys nodes order pos cap value ret out scratch frame:mapped s ->Ya s(strlit "t")tab ->FLOOKUP(locals s)(strlit "value")=Some(Val value) ->Yep s tab ->Ydj s tab(n2w 0)idx cap stride ->w2n idx<=cap ->w2n pos<cap ->YdQ s tab keys nodes order pos size stride cap ->evaluate(Yh guestFn_htab_set,s)=(Some(panSem.Return ret),t) ->Yn s heap ->w2n tab+88<=w2n heap ->w2n heap<=w2n Yy ->2<=cap ->w2n out+96<=w2n heap ->(w2n tab+88<=w2n out+80 \/w2n out+96<=w2n tab) ->YbkF out scratch frame keys nodes order stride cap ->forall cell,cells(Y0C out scratch frame)cell ->memory t cell=memory s cell.
Proof.
intros M T V Empty Head Ix Bound Layout Run.
destruct(returned_decl _ _ _ _ _ _ _ Run)as(len&last1&_&R1& ->).
destruct(returned_decl _ _ _ _ _ _ _ R1)as(str&last2&_&R2& ->).
lazymatch type of R2 with evaluate(_,?st)=_=>set(before:=st)in*end.
assert(Tb:Ya before(strlit "t")tab)by(unfold before,Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;exact T).
destruct(Ybc _ _ _ _ _ _ _ _ R2)as(vs&b&ls&rt&val&z&u&A&L&Call&Tail& ->);clear Run R1 R2.
cbn[extra.OPT_MMAP eval]in A;rewrite Tb in A;destruct(FLOOKUP(locals before)(strlit "key"));[injection A as<-|discriminate A].
assert(Fn:FLOOKUP Yi(strlit "htab_find_leaf")=Some([(strlit "t",One);(strlit "key",One)],(Yh guestFn_htab_find_leaf,One)))by(vm_compute;reflexivity).
unfold lookup_code in L;change(code before)with(code s)in L;rewrite(proj1 M),Fn in L;destruct(_&&_)%bool in L;[|discriminate L].
injection L as B LS RT;subst b ls rt.
lazymatch type of Call with evaluate(_,?st)=_=>set(entry:=st)in*end.
pose proof(YaZJ entry z tab val eq_refl Empty Call)as ->.
pose proof(YzD entry z _(proj1 M)Call)as Frame.
assert(Mem:memory z=memory s)by exact(f_equal(@memory 64 F)Frame).
assert(Gl:globals z=globals s)by exact(f_equal(@globals 64 F)Frame).
pose proof(proj1(evaluate_invariants _ _ _ _ Call))as Dom;change(memaddrs z=memaddrs s)in Dom.
destruct(returned_decl _ _ _ _ _ _ _ Tail)as(kptr&fin&_&Branch& ->).
lazymatch type of Branch with evaluate(_,?st)=_=>set(st0:=st)in*end.
assert(T0:Ya st0(strlit "t")tab)by(unfold st0,Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;exact Tb).
assert(V0:FLOOKUP(locals st0)(strlit "value")=Some(Val value))by(unfold st0,before;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;exact V).
assert(Zero:Ya st0(strlit "leaf") (n2w 0))by(unfold st0,Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;reflexivity).
assert(G:eval st0 YmV=Some(ValWord(n2w 1)))by(cbn[YmV eval];rewrite Zero;reflexivity).
lazymatch type of Branch with evaluate(Seq _ ?other,_) =_=>change(evaluate(Seq(If YmV YqE panLang.Skip)other,st0)=(Some(panSem.Return ret),fin))in Branch end.
rewrite evaluate_eqn in Branch;cbn[evaluate_body]in Branch;rewrite fix_clock_evaluate,(evaluate_eqn(If _ _ _))in Branch;cbn[evaluate_body]in Branch;rewrite G in Branch.
change(negb(bool_decide((n2w 1:word 64)=n2w 0)))with true in Branch.
destruct(evaluate(YqE,st0))as[[r|]finish]eqn:R;[injection Branch as -> ->|exact(False_ind _(YaaO st0 finish R))].
assert(Head0:Ydj st0 tab(n2w 0)idx cap stride)by(unfold Ydj,Yl;change(memaddrs st0)with(memaddrs z);change(memory st0)with(memory z);rewrite Dom,Mem;exact Head).
assert(Layout0:YdQ st0 tab keys nodes order pos size stride cap)by(change(YdQ z tab keys nodes order pos size stride cap);unfold YdQ,Yao,Yl;rewrite Dom,Mem;exact Layout).
intros Hp Low Lim Min Fits Apart Arrays cell Owned;change(memory fin cell=memory s cell);rewrite<-Mem.
assert(Heap:Yn st0 heap)by(change(Yn z heap);unfold Yn;rewrite Gl;exact Hp).
exact(YbkQ st0 fin tab heap idx size stride keys nodes order pos cap value ret out scratch frame(YI _ entry _ _ Call M)T0 V0 Head0 Ix Bound Layout0 R Heap Low Lim Min Fits Apart Arrays cell Owned).
Qed.
End Qog.
Module Qnm.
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
Import QN QT QU QQ QaP Qad Qh5 Qeg Qae.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QJ QmM Qht.
Import Qhl Qgv Qof Qog QkM QgQ Qd4 Qdj QdN Qes Qae.
Definition YbkS {F} (s:state 64 F)out scratch frame(heap:word 64) :=exists tab keys nodes order pos size stride cap next value,Ya s(strlit "t")tab/\ FLOOKUP(locals s)(strlit "value")=Some(Val value) /\ w2n tab+88<=w2n heap/\ 2<=cap/\ (w2n tab+88<=w2n out+80 \/w2n out+96<=w2n tab) /\ YbkF out scratch frame keys nodes order stride cap/\ ((Yep s tab/\Ydj s tab(n2w 0)next cap stride/\w2n next<=cap/\ w2n pos<cap/\YdQ s tab keys nodes order pos size stride cap) \/ (exists key,Ya s(strlit "key")key/\Ylj size/\ YwF s tab keys nodes order size stride cap pos next/\ 0<w2n next/\w2n next<=cap+1/\(w2n next<=cap ->w2n pos<cap))).
Lemma YbkT {F} (s t:state 64 F)out scratch frame heap ret:mapped s ->Yn s heap ->w2n out+96<=w2n heap ->w2n heap<=w2n Yy ->YbkS s out scratch frame heap ->evaluate(Yh guestFn_htab_set,s)=(Some(panSem.Return ret),t) ->forall a,cells(Y0C out scratch frame)a ->memory t a=memory s a.
Proof.
intros M Hp Floor Limit(tab&keys&nodes&order&pos&size&stride&cap&next&value&T&V&Low&Min&Apart&Arrays& [Empty|Live])Run.
- destruct Empty as(E&Head&Ix&P&Lay).
exact(YbkR s t tab heap next size stride keys nodes order pos cap value ret out scratch frame M T V E Head Ix P Lay Run Hp Low Limit Min Floor Apart Arrays).
- destruct Live as(key&K&Width&Lay&NZ&Room&Pos).
exact(YbkP s t tab heap keys nodes order pos size stride cap next value key ret out scratch frame Lay NZ Room Pos Min Hp Low Limit M T V K Width Run Floor Apart Arrays).
Qed.
End Qnm.
Module Qj7.
Import Base Classical.
Import words.
Import finite_map alist.
Import string.
Import mlstring.
Import asm.
Import panLang.
Import panSem.
Import Ast.
Import QT QJ QaW Qur.
Open Scope N_scope.
Definition YbkU(p:prog 64) :=match p with|Call _ f _|DecCall _ _ f _ _=>bool_decide(f=strlit "htab_set") ||bool_decide(f=strlit "htab_union_into") |_=>false end.
Inductive merge_destination:= |BlockStateField(offset:N) |OuterStorageTable|InnerStorageTable|UnionParameter.
Definition destination_key(route:merge_destination) :mlstring+N:=match route with|BlockStateField offset=>inr offset|OuterStorageTable=>inl(strlit "bouter") |InnerStorageTable=>inl(strlit "binner") |UnionParameter=>inl(strlit "dst")end.
Definition YbkV(dst:exp 64) :option(mlstring+N) :=match dst with|Var Local name=>Some(inl name) |panLang.Load One(Op asm.Add[head;tail]) =>match head,tail with|Var Global name,Const off=>if bool_decide(name=strlit "bs")then Some(inr(w2n off))else None|_,_=>None end|_=>None end.
Definition YbkW:=let merge:=strlit "merge_tx_into_block" in let union:=strlit "htab_union_into" in let insert:=strlit "htab_set" in map(fun offset=> (merge,union,1%nat,BlockStateField offset)) [8;16;24;40;48] ++ [(merge,union,1%nat,InnerStorageTable); (merge,insert,2%nat,OuterStorageTable); (union,insert,2%nat,UnionParameter)].
Definition YbkX(caller callee:funname) (dst:exp 64) (args:list(exp 64)) (site:funname*funname*nat*merge_destination) :=let '(scope,name,arity,route) :=site in bool_decide(caller=scope/\ callee=name/\ List.length args=arity/\ YbkV dst=Some(destination_key route)).
Definition YbkY(caller:funname) (p:prog 64) :option merge_destination:=match p with|Call(Some(None,None))callee(dst::args) =>option_map snd(find(YbkX caller callee dst args)YbkW) |_=>None end.
Definition YbkZ name p:=match YbkY name p with Some _=>true|None=>false end.
Definition Ybka(decl:funname* (list(varname*shape) * (prog 64*shape))) :=negb(merge_name(fst decl)) ||forallb(YbkZ(fst decl)) (YbNX YbkU decl).
Local Opaque merge_name YbkY Ybka FLOOKUP FUPDATE_LIST.
End Qj7.
Module QjA.
Import Base Classical.
Import finite_map.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import Ast.
Import QN QT QJ Qav QcC Qj7.
Local Abbreviation Yin:= (Yh guestFn_merge_tx_into_block).
Local Abbreviation setter:= (Yh guestFn_htab_set).
Definition YGt(p:prog 64) :=match p with Dec a One _(Dec b One _(DecCall k One f _(Dec _ One _ _))) =>bool_decide(a=strlit "klen" /\ b=strlit "stride" /\ k=strlit "leaf" /\ f=strlit "htab_find_leaf") |_=>false end.
Definition YJr f:=bool_decide(f=strlit "htab_set").
Example setter_incoming_checked:forallb(Yrn YGt YJr)(functions guestAst)=true/\ forallb(YaF(Yip YGt(fun _=>false))(fun _=>true))(functions guestAst)=true.
Proof. vm_compute;split;reflexivity. Qed.
Local Opaque evaluate Yi.
Import list.
Import QbL Qab.
Example setter_decl:FLOOKUP Yi(strlit "htab_set") =Some([(strlit "t",One);(strlit "key",One);(strlit "value",One)],(setter,One)).
Proof. vm_compute;reflexivity. Qed.
Lemma Y2N vals ls rt:lookup_code Yi(strlit "htab_set") (vals:list(panSem.v 64))=Some(setter,(ls,rt)) ->exists tab key value,vals=[ValWord tab;ValWord key;ValWord value] /\ FLOOKUP ls(strlit "t")=Some(ValWord tab) /\FLOOKUP ls(strlit "key")=Some(ValWord key) /\ FLOOKUP ls(strlit "value")=Some(ValWord value).
Proof.
unfold lookup_code;rewrite setter_decl;destruct(_&&_)%bool eqn:Good;[|discriminate].
intros E;injection E as<- <-.
apply Bool.andb_true_iff in Good as(_&Shapes);apply bool_decide_spec in Shapes.
repeat match goal with H:list.LIST_REL _(_::_)_|- _=>inversion H;clear H;subst end.
match goal with H:list.LIST_REL _[]_|- _=>inversion H;clear H;subst end.
repeat match goal with H:snd(_,One)=shape_of ?v|- _=>destruct(YfD v(eq_sym H))as(? & ->);clear H end.
do 3 eexists;repeat split;reflexivity.
Qed.
End QjA.
Module QdT.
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
Import QN QT QaP Qh5 Qeg.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QJ QmM.
Import Qhl Qgv QkM QgQ Qd4 Qdj QdN Qes Qj7 Qab.
Definition Ybkb {F} (s:state 64 F)out scratch frame(heap tab:word 64) :=let mem:=Yj s in exists keys nodes order pos size stride cap next,w2n tab+88<=w2n heap/\ 2<=cap/\ (w2n tab+88<=w2n out+80 \/w2n out+96<=w2n tab) /\ YbkF out scratch frame keys nodes order stride cap/\ ((Yep mem tab/\Ydj mem tab(n2w 0)next cap stride/\w2n next<=cap/\ w2n pos<cap/\YdQ mem tab keys nodes order pos size stride cap) \/ (Ylj size/\ YwF mem tab keys nodes order size stride cap pos next/\ 0<w2n next/\w2n next<=cap+1/\(w2n next<=cap ->w2n pos<cap))).
End QdT.
Module Qoc.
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
Import Qh5 QN QT Qa6 Qao Qbb Qgn QdL.
Import Q6M.
Import alignment.
Import Parameters.
Import Q8y QaBb Qab.
Import QnD QgQ.
Definition Ybkc {F}(t:state 64 F)tab heap keys nodes order size stride cap pos next:=YwF t tab keys nodes order size stride cap pos next \/exists ns ord,YwF t tab heap ns ord size stride(2*cap)(pos+n2w 1)%w((next+n2w 1)+n2w 1)%w/\YQa t tab(2*cap).
End Qoc.
Module Qjq.
Import Base Classical.
Import words.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import Ast.
Import QT Qbr Qda QaS Qfx.
Definition Ybkd:=map strlit["htab_find_leaf";"memeq";"htab_first_diff";"memcpy";"htab_grow";"htab_new_node";"htab_new_leaf";"htab_new_internal"].
Definition Ybke:=fold_left YqW Ybkd YNl.
Example setter_heap_checked:arena_check Ybke(Yh guestFn_htab_set)=true.
Proof. vm_compute;reflexivity. Qed.
Theorem YHF {F} low:@Y7G(YaK low)F(Yh guestFn_htab_set).
Proof.
refine(Yps _(YsV low)_ _ _ setter_heap_checked).
exact(Ypn YqW(@YsZ(YaK low)F) (@YDr(YaK low)(YsV low)F)Ybkd YNl(YbJi low)).
Qed.
Import alignment.
Import finite_map.
Import Qax Qbw Qad Qhz.
Definition YzQ(gs:fmap mlstring(panSem.v 64)):=exists hp,FLOOKUP gs(strlit "heap_ptr")=Some(ValWord hp) /\aligned 3 hp.
Lemma Y6Z gs k v:YaD4 Global k=true ->YzQ gs ->YzQ(gs|+ (k,v)).
Proof.
intros Safe(hp&H&Al);exists hp;split;[|exact Al];rewrite FLOOKUP_UPDATE.
apply bool_decide_spec in Safe;destruct(decide _);intuition congruence.
Qed.
Lemma Ybkf {F}:@YsZ YzQ F YNl.
Proof.
intros f OK vs pc ls sh L s t value M(hp&Hp&Al)E;apply bool_decide_spec in OK;subst f.
destruct(Yeb _ _ _ _ _ _ _ _ YeA L)as(n&_&Arg& ->).
destruct(YdX(set_locals ls s)t n value(proj1 M)Arg E)as(p&G&Room&Fit&_&_&Gl).
exists(Yab p n);split;[rewrite Gl,FLOOKUP_UPDATE;reflexivity|apply aligned_align].
Qed.
Theorem Y0L {F}:@Y7G YzQ F(Yh guestFn_htab_set).
Proof.
refine(Yps _ Y6Z _ _ _ setter_heap_checked).
exact(Ypn YqW(@YsZ YzQ F) (@YDr YzQ Y6Z F)Ybkd YNl Ybkf).
Qed.
End Qjq.
Module Qoh.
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
Import QN QT QaP Qh5 Qeg Qae.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QJ QmM.
Import Qhl Qgv Qae Qj7 Qab QgQ.
Import alignment.
Import QnD.
Lemma Ybkg {F} (s:state 64 F)tab keys nodes order size stride cap pos next:YwF s tab keys nodes order size stride cap pos next ->YQa s tab cap ->exists heap,Yn s heap/\aligned 3 keys/\aligned 3 nodes/\aligned 3 order/\ w2n order+(cap+1)*8<=w2n heap.
Proof.
intros(((_&_&_&_&_&_&_& [_ K] & [_ N] &_& [_ O]) &_) &_) (ks&ns&ord&hp&K0&N0&O0&AK&AN&AO&HP&AH&L).
rewrite K in K0;rewrite N in N0;rewrite O in O0;injection K0 as<-;injection N0 as<-;injection O0 as<-.
exists hp;auto 6.
Qed.
End Qoh.
Module Qf9.
Import Base.
Import words.
Import finite_map.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Qab QJ QT QN.
Open Scope N_scope.
Import Qaf.
Definition YYG(r:option(result 64)) :Prop:=match r with None|Some panSem.Break|Some panSem.Continue|Some(panSem.Return _) =>True|_=>False end.
Section NormalEffects.
Context {F:Type} (root:prog 64) (start:state 64 F) (addr:word 64).
Definition Ybkh p:=forall s t r,reached root start p s ->evaluate(p,s)=(r,t) ->YYG r ->memory t addr=memory s addr.
Definition Ybki allow:=forall f(vs:list(panSem.v 64))p ls rt,allow f=true ->lookup_code Yi f vs=Some(p,(ls,rt)) ->forall s t v,reached root start p s ->evaluate(p,s)=(Some(panSem.Return v),t) ->memory t addr=memory s addr.
Hypothesis Code:code start=Yi.
Lemma Ybkj g b:Ybkh b ->Ybkh(While g b).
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
Lemma Ybkk special writes allow:Ybki allow -> (forall p,special p=true ->Ybkh p) -> (forall a e,writes a e=true ->Ybkh(Store a e)) ->forall p,effect_body special writes allow p=true ->Ybkh p.
Proof.
intros Env Special Stores p;induction p;cbn[effect_body];intros Q;match type of Q with context[if special ?cmd then _ else _]=>destruct(special cmd)eqn:Sp;[exact(Special cmd Sp)|]end;try discriminate Q;try solve[apply Ybkj,IHp,Q|exact(Stores _ _ Q)].
all:intros st t r R E Good;pose proof(YJ _ _ Code _ _ R)as C;rewrite evaluate_eqn in E;cbn[evaluate_body]in E;rewrite ?fix_clock_evaluate in E.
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
End Qf9.
Module QeX.
Import Base.
Import words.
Import finite_map.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Qab QJ QT QN.
Open Scope N_scope.
Import Qaf Qf9.
Fixpoint checked_frame_control(special:prog 64->bool) (allow:mlstring->bool) (p:prog 64) :=if special p then true else match p with|Skip|Assign Local _ _|Raise _ _|panLang.Return _=>true|Seq a b|If _ a b=>checked_frame_control special allow a&&checked_frame_control special allow b|While _ b|Dec _ _ _ b=>checked_frame_control special allow b|Call None f _|Call(Some(None,None))f _|Call(Some(Some(Local,_),None))f _=>allow f|DecCall _ _ f _ b=>allow f&&checked_frame_control special allow b|_=>false end.
Section NormalEffects.
Context {F:Type} (root:prog 64) (start:state 64 F) (P:state 64 F ->Prop).
Definition YGQ p:=forall s t r,reached root start p s ->evaluate(p,s)=(r,t) ->YYG r ->P(Yj s) ->P(Yj t).
Definition Yyg allow:=forall f(vs:list(panSem.v 64))p ls rt,allow f=true ->lookup_code Yi f vs=Some(p,(ls,rt)) ->forall s t v,reached root start p s ->evaluate(p,s)=(Some(panSem.Return v),t) ->P(Yj s) ->P(Yj t).
Hypothesis Code:code start=Yi.
Lemma Ybkl g b:YGQ b ->YGQ(While g b).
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
Lemma YNv special allow:Yyg allow -> (forall p,special p=true ->YGQ p) ->forall p,checked_frame_control special allow p=true ->YGQ p.
Proof.
intros Env Special p;induction p;cbn[checked_frame_control];intros Q;match type of Q with context[if special ?cmd then _ else _]=>destruct(special cmd)eqn:Sp;[exact(Special cmd Sp)|]end;try discriminate Q;try solve[apply Ybkl,IHp,Q].
all:intros st t r R E Good Initial;pose proof(YJ _ _ Code _ _ R)as C;rewrite evaluate_eqn in E;cbn[evaluate_body]in E;rewrite ?fix_clock_evaluate in E.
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
End QeX.
Module QaDs.
Import Base.
Import words.
Import finite_map.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Qab QJ QT QN.
Open Scope N_scope.
Import Qaf.
Import Ast.
Import QeX Qav.
Local Opaque Yi evaluate.
Section Reach.
Context {F:Type} (mark:prog 64->bool) (allow closure:mlstring->bool) (root:prog 64) (start:state 64 F) (P:state 64 F->Prop).
Hypothesis Table:forallb(YaF mark closure)(functions guestAst)=true.
Hypothesis Subs:forall f,allow f=true ->closure f=true.
Hypothesis Code:code start=Yi.
Hypothesis Calls:Yyg root start P allow.
Local Abbreviation check:= (checked_frame_control(fun _=>false)allow).
Lemma Ybkm target s:check root=true ->P(Yj start) ->reached root start target s ->mark target=true ->P(Yj s).
Proof.
intros Checked Initial Reach Observe.
pose proof(YNv root start P Code(fun _=>false)allow Calls ltac:(intros;discriminate))as Normal.
assert(Path:excludes_site mark closure target=true \/ (check target=true/\ P(Yj s))).
{ clear Observe;induction Reach as[|p x q y Visit IH Step];[right;auto|].
pose proof(YJ _ _ Code _ _ Visit)as C.
destruct IH as[Closed|[Check Bound]];[left;exact(YAN _ _ Table _ _ _ _ C Step Closed)|].
destruct Step;cbn[checked_frame_control]in Check;repeat rewrite andb_true_iff in Check.
- right;split;assumption.
- right;tauto.
- right;split;[tauto|]. eapply Normal;[exact(proj1 Check)|eapply reached_child;[exact Visit|apply seq_left_run]|exact H|exact I|exact Bound].
- destruct(negb _);right;tauto.
- left;eapply YeP;[exact Table|exact C|eassumption|apply Subs].
destruct kind as[[[[kind k]|][handler|]]|];try destruct kind;try discriminate Check;exact Check.
- left;eapply YeP;[exact Table|exact C|eassumption|apply Subs;tauto].
- right;split;assumption.
- right;split;[exact Check|]. eapply Normal;[exact Check|eapply reached_child;[exact Visit|eapply while_body_run;eassumption]|exact H2|destruct H3 as[->| ->];exact I|exact Bound].
- destruct dst as[[kind k]|];try destruct kind;discriminate Check.
- right;split;[tauto|]. pose proof H as Entry;destruct H as(vs&Args&Look&Clock);rewrite C in Look.
exact(Calls _ _ _ _ _(proj1 Check)Look _ _ _(reached_child _ _ _ _ _ _ Visit(bound_run _ _ _ _ _ _ _ _ _ Entry))H0 Bound). }
destruct Path as[Closed|[_ Safe]];[pose proof(YaU _ _ Table target s target s(YJ _ _ Code _ _ Reach)Closed(reached_root _ _));congruence|exact Safe].
Qed.
End Reach.
End QaDs.
Module QH8.
Import Base Classical.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import Ast.
Import QT QN QJ Qaf QaO Qav.
Local Opaque Yi evaluate.
Fixpoint local_path_check key(callee:funname->bool) (p:prog 64) :=match p with|Dec name _ _ q=>negb(bool_decide(name=key)) &&local_path_check key callee q|Seq a b=>framed key a&&local_path_check key callee a&&local_path_check key callee b|If _ a b=>local_path_check key callee a&&local_path_check key callee b|While _ b=>framed key b&&local_path_check key callee b|DecCall name _ f _ q=>negb(bool_decide(name=key)) &&callee f&&local_path_check key callee q|Call(Some(_,Some _))_ _=>false|Call _ f _=>callee f|_=>true end.
Lemma Ybkn {F} mark callee key root(start:state 64 F):forallb(YaF mark callee)(functions guestAst)=true ->code start=Yi ->local_path_check key callee root=true ->forall target s,reached root start target s ->mark target=true ->FLOOKUP(locals s)key=FLOOKUP(locals start)key.
Proof.
intros Table Code Checked target s Reach Observe.
assert(Path:excludes_site mark callee target=true \/ (local_path_check key callee target=true/\FLOOKUP(locals s)key=FLOOKUP(locals start)key)).
{ clear Observe;induction Reach as[|p x q y Visit IH Step];[right;auto|].
pose proof(YJ _ _ Code _ _ Visit)as C.
destruct IH as[Closed|[Check Bound]];[left;exact(YAN _ _ Table _ _ _ _ C Step Closed)|].
destruct Step;cbn[local_path_check]in Check;repeat rewrite andb_true_iff in Check.
- right;split;[tauto|]. cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE.
lazymatch goal with|-context[if decide ?P then _ else _]=>destruct(decide P)as[Eq|];[subst;lazymatch type of Check with context[bool_decide ?S]=>assert(Same:bool_decide S=true)by(apply bool_decide_spec;reflexivity);rewrite Same in Check end;intuition discriminate|exact Bound]end.
- right;tauto.
- destruct Check as[[Fr _]Q];right;split;[exact Q|]. rewrite(Ybf _ _ Fr _ _ _ H Logic.I);exact Bound.
- destruct(negb _);right;tauto.
- left;eapply YeP;[exact Table|exact C|eassumption|].
destruct kind as[[dst[handler|]]|];[discriminate Check|exact Check|exact Check].
- left;eapply YeP;[exact Table|exact C|eassumption|tauto].
- right;split;[tauto|exact Bound].
- right;split;[cbn[local_path_check];apply andb_true_iff;tauto|].
rewrite(Ybf _ _(proj1 Check)_ _ _ H2 ltac:(destruct H3 as[->| ->];exact Logic.I));exact Bound.
- discriminate Check.
- right;split;[tauto|]. cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE.
lazymatch goal with|-context[if decide ?P then _ else _]=>destruct(decide P)as[Eq|];[subst;lazymatch type of Check with context[bool_decide ?S]=>assert(Same:bool_decide S=true)by(apply bool_decide_spec;reflexivity);rewrite Same in Check end;intuition discriminate|exact Bound]end. }
destruct Path as[Closed|[_ Eq]];[pose proof(YaU _ _ Table target s target s(YJ _ _ Code _ _ Reach)Closed(reached_root _ _));congruence|exact Eq].
Qed.
End QH8.
Module Qnx.
Import Base Classical.
Import finite_map.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import Ast.
Import QN QT QJ Qav Qj7.
Local Abbreviation Yin:= (Yh guestFn_merge_tx_into_block).
Local Abbreviation setter:= (Yh guestFn_htab_set).
Import QH8 Qlo Qur.
Local Abbreviation union_body:= (Yh guestFn_htab_union_into).
Definition Ybko(p:prog 64) :=match p with|Call(Some(None,None))f(Var Local k::_) =>bool_decide(f=strlit "htab_set" /\ k=strlit "dst") |_=>false end.
Definition Ybkp:=Eval vm_compute in grow_preparation 18[strlit "htab_item";strlit "htab_set"].
Definition Ybkq f:=existsb(fun g=>bool_decide(f=g))Ybkp.
Example union_local_checked:forallb(YaF Ybko Ybkq)(functions guestAst)=true/\ local_path_check(strlit "dst")Ybkq union_body=true.
Proof. vm_compute;split;reflexivity. Qed.
Example union_decl:FLOOKUP Yi(strlit "htab_union_into")=Some([(strlit "dst",One);(strlit "src",One)],(union_body,One)).
Proof. vm_compute;reflexivity. Qed.
Local Opaque Yi evaluate.
End Qnx.
Module Ql0.
Import Base.
Import words.
Import finite_map.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Qab QJ QT QN.
Open Scope N_scope.
Import Ast.
Import QeX.
Import string.
Import QaDs Qnx Qeg.
Definition Ybkr(f:mlstring) :=bool_decide(f=strlit "htab_item" \/f=strlit "htab_set").
Local Abbreviation union_body:= (Yh guestFn_htab_union_into).
Local Abbreviation item_body:= (Yh guestFn_htab_item).
Local Abbreviation setter:= (Yh guestFn_htab_set).
Local Opaque evaluate Yi.
Section Union.
Context {F:Type} (start:state 64 F) (P:state 64 F->Prop).
Hypothesis Code:code start=Yi.
Hypothesis Write:forall entry finish v,reached union_body start setter entry ->evaluate(setter,entry)=(Some(panSem.Return v),finish) ->P(Yj entry)->P(Yj finish).
Lemma Ybks:Yyg union_body start P Ybkr.
Proof.
intros f vs p ls rt Allow Lookup s t v Site Run Initial.
apply bool_decide_spec in Allow as[->| ->].
- lookup_merge_table_body Lookup(Yh guestFn_htab_item).
exact(YNv union_body start P Code(fun _=>false) (fun _=>false)ltac:(intros ff vv pp ll rr H;discriminate H)ltac:(intros p H;discriminate H)item_body eq_refl s t _ Site Run I Initial).
- lookup_merge_table_body Lookup(Yh guestFn_htab_set). exact(Write _ _ _ Site Run Initial).
Qed.
Theorem Ybkt p s:P(Yj start) ->reached union_body start p s ->Ybko p=true ->P(Yj s).
Proof.
assert(Subs:forall f,Ybkr f=true ->Ybkq f=true).
{ intros f H;apply bool_decide_spec in H as[->| ->];vm_compute;reflexivity. }
apply(Ybkm Ybko Ybkr Ybkq union_body start P(proj1 union_local_checked)Subs Code Ybks p s eq_refl).
Qed.
Theorem Ybku t v:evaluate(union_body,start)=(Some(panSem.Return v),t) ->P(Yj start)->P(Yj t).
Proof.
intros Run Initial;exact(YNv union_body start P Code(fun _=>false)Ybkr Ybks ltac:(intros p H;discriminate H)union_body eq_refl start t _(reached_root _ _)Run I Initial).
Qed.
End Union.
End Ql0.
Module Qoi.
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
Import QN QT QU QQ QaP Qh5 Qeg.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QJ QmM.
Import Qhl Qgv QjA Qj7 Qab.
Import alignment.
Import Qh7.
Import Ql0 Qnx.
Local Abbreviation union_body:= (Yh guestFn_htab_union_into).
Local Abbreviation setter:= (Yh guestFn_htab_set).
Section Union.
Context {F:Type} (start:state 64 F) (tab:word 64).
Hypothesis M:mapped start.
Hypothesis Base:sourceBase<=w2n tab.
Hypothesis Args:forall s,reached union_body start setter s ->exists key value,Ya s(strlit "t")tab/\ Ya s(strlit "key")key/\ Ya s(strlit "value")value/\ w2n key+32+7<=w2n tab.
End Union.
End Qoi.
