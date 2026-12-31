From Candidate Require Import ProofBatch0055 ProofBatch0056 ProofBatch0054 ProofBatch0047 ProofBatch0039 ProofBatch0049 ProofBatch0002 ProofBatch0000 ProofBatch0007 ProofBatch0012 ProofBatch0023 ProofBatch0038 ProofBatch0029 ProofBatch0036 ProofBatch0032 ProofBatch0018 ProofBatch0040 ProofBatch0046 ProofBatch0035 ProofBatch0003 ProofBatch0013 ProofBatch0037 ProofBatch0011 ProofBatch0025 ProofBatch0024 ProofBatch0001 ProofBatch0034 ProofBatch0006 ProofBatch0042 ProofBatch0028 ProofBatch0050 ProofBatch0043 ProofBatch0052 ProofBatch0021 ProofBatch0053 ProofBatch0022 ProofBatch0014 ProofBatch0020 ProofBatch0051 ProofBatch0044 ProofBatch0041 ProofBatch0062 ProofBatch0057 ProofBatch0080 ProofBatch0058 ProofBatch0066 ProofBatch0004 ProofBatch0008 ProofBatch0010 ProofBatch0005 ProofBatch0073 ProofBatch0009 ProofBatch0063 ProofBatch0026 ProofBatch0078 ProofBatch0045 ProofBatch0060 ProofBatch0069 ProofBatch0079 ProofBatch0067 ProofBatch0072 ProofBatch0061 ProofBatch0059 ProofBatch0077 ProofBatch0065 ProofBatch0064.
From Galette Require Base Classical.
From Galette.HOL.src.n_bit Require words alignment.
From Galette.HOL.src.finite_maps Require finite_map alist.
From Galette.HOL.src.string Require string.
From Galette.cakeml.basis.pure Require mlstring.
From Galette.cakeml.pancake Require panLang.
From Galette.cakeml.pancake.semantics Require panSem panProps.
From InitE.Guest Require Ast.
From InitE.InitE Require Parameters SourceSemantics SourceAllocation.
From Galette.HOL.src.n_bit.words Require lemmas.
From Galette.cakeml.compiler.encoders.asm Require asm.
From Galette.HOL.src.list.src.list Require extra.
From Galette.cakeml.semantics.ffi Require ffi.
From Galette.HOL.src.list.src Require list extra.
Module Qb9p.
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
Import QQ QY Qgj QgK QaX QG Qae Qad.
Import SourceSemantics.
Import Qac Qah QaT QG.
Local Opaque guestAst Yi.
Import lemmas.
Import QU Qac QgU QbX Qab Qau Qfq Qa7.
Import alignment.
Import QcQ QlB.
Import alignment.
Import QjH QaL QgS Qb9i Qb9o QqV.
Local Opaque guestAst Yi evaluate.
Import Q5W.
Theorem Yf3j {scope:prog 64} input ctxt s0 k sys en st last target rv addr sp lower bs pl rows n bo arr tx log builder msg fence first:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in reached QG.entry_call start(Yh guestFn_process_unchecked_system_transaction)sys ->reached(Yh guestFn_process_unchecked_system_transaction)sys scope en ->reached scope en block_lookup_tail st ->Yam st bs pl rows n bo arr tx log builder msg fence first ->Ya st(strlit "addr")target ->FLOOKUP(globals st)(strlit "scratch_ptr")=Some(ValWord sp) ->w2n sp<=w2n addr ->scratchStart<=w2n addr ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->lower<=clock(snd(evaluate(Yh guestFn_process_unchecked_system_transaction,sys))) ->evaluate(block_lookup_tail,st)=(Some(panSem.Return rv),last) ->memory last addr=memory st addr.
Proof.
intros D start Sys Active Site Tables Key Sp Cap Floor U P Cut Run.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions(set_structs ctxt(sourceInitialState input))guestAst s0 D)|exact(YQ guestAst(set_structs ctxt(sourceInitialState input))s0 D)]).
pose proof(reached_trans _ _ _ _ _ _ Sys Active)as Root.
pose proof(path_mapped _ _ _ _ M(reached_trans _ _ _ _ _ _ Root Site))as Ms.
destruct(Yqj _ _ st last target rv Site(proj1 Ms)Key Run)as[Eq|(m&fin&before&done_&v&AtMark&Entry&K&Mark&Next&_&AtW&Read&Exit)].
- exact(f_equal(fun s=>memory s addr)Eq).
- pose proof(Ycr st m _ _ _ _ _ _ _ _ _ _ _ _ Entry Tables)as Re.
assert(Me:mapped m)by(change(mapped(Yl m));rewrite Entry;exact Ms).
pose proof(Yf3D m fin bs pl rows n bo arr tx log builder msg fence first v Re Me Mark addr Floor)as MarkHigh.
destruct(Yf3i m fin bs pl rows n bo arr tx log builder msg fence first v Re Me Mark)as(Gl&h&H&Fit).
assert(Hb:Yn before h)by(change(Yn(Yl before)h);rewrite Next;exact H).
assert(G:forall k,List.In k YxK ->FLOOKUP(globals before)k=FLOOKUP(globals st)k).
{ intros key In;change(FLOOKUP(globals(Yl before))key=FLOOKUP(globals(Yl st))key);rewrite Next,<-Entry;exact(Gl key In). }
pose proof(reached_trans _ _ _ _ _ _ Active AtW)as Wsys.
destruct(Ycv6 input ctxt s0 k sys after_block_read before D Sys Wsys)as(owner&nib&B&Nib&Nlo).
pose proof Tables as(hp&old&fresh&warm&Hp&Al&Lim&BsFit&TxFit&F0&F1&First&BG&_).
rewrite(G(strlit "bs") (or_introl eq_refl)),BG in B;injection B as<-.
pose proof(YaP _ _ _ _ Wsys)as Time;rewrite Read in Time;cbn[snd]in Time.
assert(S:FLOOKUP(globals before)(strlit "scratch_ptr")=Some(ValWord sp))by(rewrite G;[exact Sp|unfold YxK;cbn[List.map List.In];tauto]).
pose proof(Ydy9 input ctxt s0 k before done_ rv nib addr h sp lower D(reached_trans _ _ _ _ _ _ Root AtW)Floor Hb Fit S Cap U P ltac:(lia)Nib ltac:(change(w2n Yy)with scratchStart in Lim;lia)Read)as W.
change(memory(Yl last)addr=memory(Yl st)addr);rewrite Exit,<-Entry;change(memory done_ addr=memory m addr).
rewrite W;change(memory(Yl before)addr=memory m addr);rewrite Next;exact MarkHigh.
Qed.
End Qb9p.
Module Qb9q.
Import Qai.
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
Import QQ Qgj QgK QaX QG Qad.
Import SourceSemantics.
Import Qac Qah QaT QG.
Local Opaque guestAst Yi.
Import lemmas.
Import QU Qac QgU QbX Qab Qau Qfq Qa7.
Import alignment.
Import Qez.
Import alignment.
Import Qbl Qao QaL QgS QTf QQb QSv Qaiy QajX QqV.
Local Opaque guestAst Yi evaluate.
Definition account_key_phase {F}(initial:bool)(s:state 64 F)tx key:= (Y1x s tx/\w2n Yy<=w2n key/\w2n key+20<=dimword 64) \/YdaF initial s tx key.
Lemma account_key_phase_frame {F} phase(s t:state 64 F)tx key:Yl t=Yl s ->account_key_phase phase s tx key ->account_key_phase phase t tx key.
Proof. intros E[(A&Hi&Fit)|H];[left;exact(conj(Y4K s t tx E A)(conj Hi Fit))|right;exact(YLw phase s t tx key E H)]. Qed.
Theorem account_mark_step {F} phase(s t:state 64 F)bs pl rows n bo arr tx log builder msg fence first key:let R:=fun u=>Yam u bs pl rows n bo arr tx log builder msg fence first in R s ->account_key_phase phase s tx key ->mapped s ->Ya s(strlit "addr")key ->evaluate(Yd5 8 "addr",s)=(None,t) ->R t/\(phase=true ->account_key_phase false t tx key).
Proof.
intros R Tables[(A&Hi&Fit)|H]M Key Run.
- destruct(YdZd s t bs pl rows n bo arr tx log builder msg fence first key Tables A Hi Fit M Key Run)as(Rt&At).
split;[exact Rt|intros _;left;auto].
- destruct(YdaG phase s t bs pl rows n bo arr tx log builder msg fence first key Tables H M Key Run)as(Rt&Post).
split;[exact Rt|intros ->;right;exact Post].
Qed.
Import Qb9p.
Theorem Yf3k {scope:prog 64} input ctxt s0 k sys en mark after result target rv addr sp lower bs pl rows n bo arr tx log builder msg fence first:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in reached QG.entry_call start(Yh guestFn_process_unchecked_system_transaction)sys ->reached(Yh guestFn_process_unchecked_system_transaction)sys scope en ->reached scope en(YnA(Yh guestFn_get_account_optional))after ->Yam mark bs pl rows n bo arr tx log builder msg fence first ->account_key_phase true mark tx target ->mapped mark ->Ya mark(strlit "addr")target ->evaluate(Yd5 8 "addr",mark)=(None,after) ->FLOOKUP(globals mark)(strlit "scratch_ptr")=Some(ValWord sp) ->w2n sp<=w2n addr ->scratchStart<=w2n addr ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->lower<=clock(snd(evaluate(Yh guestFn_process_unchecked_system_transaction,sys))) ->evaluate(YnA(Yh guestFn_get_account_optional),after)=(Some(panSem.Return rv),result) ->memory result addr=memory mark addr.
Proof.
intros D start Sys Active After R Phase M Key Mark Sp Cap Floor U P Time Tail.
pose proof(account_mark_step true mark after bs pl rows n bo arr tx log builder msg fence first target R Phase M Key Mark)as(Ra&Next).
pose proof(YdZk mark after bs pl rows n bo arr tx log builder msg fence first(Build_record_table 8 20 24 32) "addr" target R(or_introl eq_refl)M Key Mark addr Floor)as H1.
pose proof(YdbY mark after bs pl rows n bo arr tx log builder msg fence first(Build_record_table 8 20 24 32) "addr" target R(or_introl eq_refl)M Key Mark)as G1.
assert(Slot:List.In(strlit "scratch_ptr")YxK)by(unfold YxK;cbn[List.map List.In];tauto).
assert(Ka:Ya after(strlit "addr")target)by(destruct(Ydi mark after None _ _ Mark)as(pc&ls&sh&v&fin&En&Ev&Eq&Names);unfold Ya;rewrite Names;exact Key).
assert(Ms:mapped start)by(split;[exact(evaluate_decls_functions(set_structs ctxt(sourceInitialState input))guestAst s0 D)|exact(Qah.YQ guestAst(set_structs ctxt(sourceInitialState input))s0 D)]).
pose proof(path_mapped _ _ _ _(path_mapped _ _ _ _(path_mapped _ _ _ _ Ms Sys)Active)After)as Ma.
destruct(YyX _ _ after result target rv After(proj1 Ma)Ka Tail)as[Hit|(m&z&last&v&K2&Fm&Write&Where&Read&Final)].
- rewrite<-H1;exact(f_equal(fun s=>memory s addr)Hit).
- assert(M2:mapped m)by(change(mapped(Yl m));rewrite Fm;exact Ma).
pose proof(Ycr after m _ _ _ _ _ _ _ _ _ _ _ _ Fm Ra)as Rm.
destruct(account_mark_step false m z bs pl rows n bo arr tx log builder msg fence first target Rm(account_key_phase_frame false after m tx target Fm(Next eq_refl))M2 K2 Write)as(Rz&_).
pose proof(YdZk m z bs pl rows n bo arr tx log builder msg fence first(Build_record_table 8 20 24 32) "addr" target Rm(or_introl eq_refl)M2 K2 Write addr Floor)as H2.
pose proof(YdbY m z bs pl rows n bo arr tx log builder msg fence first(Build_record_table 8 20 24 32) "addr" target Rm(or_introl eq_refl)M2 K2 Write)as G2.
assert(Sz:FLOOKUP(globals z)(strlit "scratch_ptr")=Some(ValWord sp)).
{ rewrite G2 by exact Slot;change(FLOOKUP(globals(Yl m))(strlit "scratch_ptr")=Some(ValWord sp));rewrite Fm;change(FLOOKUP(globals after)(strlit "scratch_ptr")=Some(ValWord sp));rewrite G1 by exact Slot;exact Sp. }
assert(K3:Ya z(strlit "addr")target)by(destruct(Ydi m z None _ _ Write)as(pc&ls&sh&w&fin&En&Ev&Eq&Names);unfold Ya;rewrite Names;exact K2).
pose proof(Yf3j input ctxt s0 k sys en z last target v addr sp lower bs pl rows n bo arr tx log builder msg fence first D Sys Active Where Rz K3 Sz Cap Floor U P Time Read)as Hb.
rewrite<-H1;change(memory(Yl result)addr=memory(Yl after)addr);rewrite Final,<-Fm;change(memory last addr=memory m addr);now rewrite Hb,H2.
Qed.
End Qb9q.
Module Qb9r.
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
Import QT QU QN Qax QAK QQ.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QhS QN QT Qa6 Qbc QaZ Qao Qbb QoR Qgv Qem QeL QaK QdP QDi.
Import alignment.
Import QqB QXj.
Lemma Yf3l {F} (s t:state 64 F)tab next size stride keys nodes order pos cap value ret:mapped s ->Ya s(strlit "t")tab ->FLOOKUP(locals s)(strlit "value")=Some(Val value) ->Ydt s tab(n2w 0)next cap stride ->w2n next<=cap ->w2n pos<cap ->Ynt s tab keys nodes order pos size stride cap ->evaluate(Yh guestFn_htab_new_leaf,s)=(Some(panSem.Return ret),t) ->forall a,(w2n a+8<=w2n keys+w2n next*stride \/w2n keys+w2n next*stride+size<=w2n a) ->~YWQ nodes next a ->a<>YfO order pos ->a<>(tab+n2w 24)%w ->a<>(tab+n2w 64)%w ->memory t a=memory s a.
Proof.
intros M T V Head Ix P Layout0 Run.
pose proof Layout0 as(Ranges&Dist&Stride&Width&Fit&KeyRoom&Len&Str&K&N&Count&O).
pose proof Ranges as(_&NodeRoom&_).
assert(Small:cap+2<dimword 64)by lia.
rewrite Y5y in Run.
destruct(Ybd _ _ _ _ _ _ _ _ Run)as(vs&pc&ls&sh&id&z&fin&A&L&Node&Tail& ->).
cbn[extra.OPT_MMAP eval]in A;rewrite T in A;injection A as<-.
assert(Fn:FLOOKUP Yi(strlit "htab_new_node")=Some([(strlit "t",One)],(Yh guestFn_htab_new_node,One)))by(vm_compute;reflexivity).
unfold lookup_code in L;rewrite(proj1 M),Fn in L;destruct(_&&_)%bool in L;[injection L as<- <- <-|discriminate L].
lazymatch type of Node with evaluate(_,?st)=_=>set(entry:=st)in*end.
lazymatch type of Tail with evaluate(_,?st)=_=>set(pre:=st)in*end.
assert(H:YE2 entry tab next(n2w cap))by(intros off w Case;apply Head;destruct Case as[Eq|[Eq|Eq]];auto).
assert(Ixw:w2n next<=w2n(n2w cap:word 64))by(rewrite w2n_n2w,N.mod_small by lia;exact Ix).
destruct(YaZ9 entry z tab next(n2w cap)id eq_refl H Ixw Node)as(-> &Changed&Outside).
assert(Cp:code pre=Yi)by(change(code z=Yi);rewrite(evaluate_code_invariant _ _ _ _ Node);exact(proj1 M)).
assert(Tp:Ya pre(strlit "t")tab)by(apply Yat;[discriminate|exact T]).
assert(Vp:FLOOKUP(locals pre)(strlit "value")=Some(Val value))by(unfold pre;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact V).
assert(Dz:memaddrs pre=memaddrs s)by exact(proj1(evaluate_invariants _ _ _ _ Node)).
assert(Post:forall off w,off+8<=88 ->off<>64 ->Yao s tab off w ->Yao pre tab off w).
{ intros off w B Diff[Dom Old];split;[rewrite Dz;exact Dom|].
change(memory z(tab+n2w off)%w=panSem.Word w);rewrite Outside;[exact Old|].
intro Eq;apply Ydy in Eq;[lia|change(off<18446744073709551616);lia|reflexivity]. }
assert(LayoutP:Ynt pre tab keys nodes order pos size stride cap).
{ unfold Ynt;repeat first[assumption|solve[eapply Post;[lia|discriminate|assumption]]|split|lia]. }
intros a Above Out Entry CountDist AllocDist;transitivity(memory pre a);[|exact(Outside a AllocDist)].
exact(YeTz pre fin tab next size stride keys nodes order pos cap value ret Cp Tp(YaT _ _ _)Vp Ix ltac:(lia)LayoutP Tail a Above Out Entry CountDist).
Qed.
End Qb9r.
Module Qb9s.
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
Import QhS QaH Qa1 Qam QN QT Qa6 Qbc Qao Qbb Qgv Qem QaK QxM Qdg QrI Qab QDi QeL QbJ Qb9r QXj QaP QcW.
Definition Yf3m(tab keys nodes order idx pos:word 64)(size stride:N):footprint:=fun a=> (w2n keys+w2n idx*stride<w2n a+8/\w2n a<w2n keys+w2n idx*stride+size) \/YWQ nodes idx a \/a=YfO order pos \/exists i,List.In i[24;56;64] /\a=(tab+n2w i)%w.
Lemma Yf3n {F} (s t:state 64 F)tab idx size stride keys nodes order pos cap value ret:mapped s ->Ya s(strlit "t")tab ->FLOOKUP(locals s)(strlit "value")=Some(Val value) ->Ydt s tab(n2w 0)idx cap stride ->w2n idx<=cap ->w2n pos<cap ->Ynt s tab keys nodes order pos size stride cap ->evaluate(Ysx,s)=(Some(panSem.Return ret),t) ->YvP(Yf3m tab keys nodes order idx pos size stride)(memory s)(memory t).
Proof.
intros M T V Head Ix Bound Layout Run.
destruct(Ybd _ _ _ _ _ _ _ _ Run)as(vs&b&ls&rt&val&z&u&A&L&Call&Tail& ->).
pose proof(Ypw _ _ _ _ _ _ _ _ _ _ _ _ _ Run A L Call)as Shape.
cbn[extra.OPT_MMAP eval]in A;rewrite T,V in A;destruct(FLOOKUP(locals s)(strlit "key"));[injection A as<-|discriminate].
assert(Fn:FLOOKUP Yi(strlit "htab_new_leaf")=Some([(strlit "t",One);(strlit "key",One);(strlit "value",One)],(Yh guestFn_htab_new_leaf,One)))by(vm_compute;reflexivity).
unfold lookup_code in L.
rewrite(proj1 M),Fn in L.
destruct(_&&_)%bool in L;[|discriminate L].
injection L as B LS RT;subst b ls rt.
lazymatch type of Call with evaluate(_,?st)=_=>set(entry:=st)in*end.
destruct(YfC val Shape)as(w& ->);lazymatch type of Tail with evaluate(_,?st)=_=>set(pre:=st)in*end.
assert(Tp:Ya pre(strlit "t")tab)by(apply Yat;[discriminate|exact T]).
destruct(YcY _ _ _ _ _ _ Tail)as(post&Put&End).
destruct(YbS pre post _(Var Local(strlit "nl"))_ _(Ybh pre _ _(n2w 56)Tp) (YaT _ _ _)Put)as(_&_&Else).
rewrite evaluate_eqn in End;cbn[evaluate_body eval]in End;destruct(_<=?_)in End;[injection End as<- <-|discriminate].
intros cell Apart;change(memory post cell=memory s cell);rewrite Else.
- apply(Yf3l entry z tab idx size stride keys nodes order pos cap value _ M eq_refl eq_refl Head Ix Bound Layout Call).
+destruct(N.le_gt_cases(w2n cell+8)(w2n keys+w2n idx*stride));[now left|right;apply NNPP;intro No;apply Apart;left;lia].
+intro X;apply Apart;right;now left.
+intro X;apply Apart;right;right;now left.
+intro X;apply Apart;right;right;right;exists 24;split;[cbn;auto|exact X].
+intro X;apply Apart;right;right;right;exists 64;split;[cbn;auto|exact X].
- intro X;apply Apart;right;right;right;exists 56;split;[cbn;auto|exact X].
Qed.
Theorem Yf3o {F} (s t:state 64 F)tab idx size stride keys nodes order pos cap value ret:mapped s ->Ya s(strlit "t")tab ->FLOOKUP(locals s)(strlit "value")=Some(Val value) ->Yej s tab ->Ydt s tab(n2w 0)idx cap stride ->w2n idx<=cap ->w2n pos<cap ->Ynt s tab keys nodes order pos size stride cap ->evaluate(Yh guestFn_htab_set,s)=(Some(panSem.Return ret),t) ->YvP(Yf3m tab keys nodes order idx pos size stride)(memory s)(memory t).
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
assert(Layout0:Ynt st0 tab keys nodes order pos size stride cap)by(change(Ynt z tab keys nodes order pos size stride cap);unfold Ynt,Yao,Yj;rewrite Dom,Mem;exact Layout).
intros cell Apart;change(memory fin cell=memory s cell);rewrite<-Mem.
exact(Yf3n st0 fin tab idx size stride keys nodes order pos cap value ret(YI _ entry _ _ Call M)T0 V0 Head0 Ix Bound Layout0 R cell Apart).
Qed.
End Qb9s.
Module QCC.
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
Import QhS Qaa QN QT Qa6 Qao Qbb Qgv Qem QeU QaK Qdg Qab QbJ QXj Qb9s Qayq QaBU Qar QaP.
Import Parameters.
Definition YsN(tab keys nodes ord parent:word 64)stride cap:=scratchStart<=w2n ord/\ w2n ord+(cap+1)*8<=w2n nodes/\w2n nodes+(cap+1)*32<=w2n keys/\ w2n keys+(cap+1)*stride<=w2n tab/\w2n tab+88<=w2n parent.
Lemma Yf3p tab keys nodes ord parent stride cap:YsN tab keys nodes ord parent stride cap ->YeTt tab nodes ord cap/\YU tab 88 keys((cap+1)*stride).
Proof. intros(_&O&N&K&H);pose proof(w2n_lt parent);unfold YeTt,YU;repeat split;lia. Qed.
Lemma Yf3q tab keys nodes ord parent idx pos size stride cap:YsN tab keys nodes ord parent stride cap ->w2n idx<=cap ->w2n pos<=cap ->size<=stride ->forall a,Yf3m tab keys nodes ord idx pos size stride a ->scratchStart<w2n a+8/\w2n a<w2n parent.
Proof.
intros(Low&O&N&K&H)I J Len a[Copy|[Node|[->|(i&In& ->)]]];pose proof(w2n_lt parent)as Big.
- split;nia.
- destruct Node as(i&In& ->);assert(Small:i<=24)by(destruct In as[<-|[<-|[<-|[<-|[]]]]];lia).
assert(Fit:w2n(n2w i:word 64)=i)by(rewrite w2n_n2w,N.mod_small;[reflexivity|change(dimword 64)with 18446744073709551616;lia]).
rewrite(Yr4 _ _ _ cap),Fit by(try rewrite Fit;lia);lia.
- rewrite Yba5,Yo by lia;lia.
- destruct In as[<-|[<-|[<-|[]]]];rewrite Yo by lia;lia.
Qed.
Theorem Yf3r {F}(s t:state 64 F)tab keys nodes ord parent idx pos key value ret cap:mapped s ->Ya s(strlit "t")tab ->Ya s(strlit "key")key ->Ya s(strlit "value")value ->YsN tab keys nodes ord parent 24 cap ->Yej s tab ->Ydt s tab(n2w 0)idx cap 24 ->w2n idx<=cap ->w2n pos<cap ->Yao s tab 0(n2w 20) ->Yao s tab 8(n2w 24) ->Yao s tab 32 keys ->Yao s tab 40 nodes ->Yao s tab 24 pos ->Yao s tab 48 ord ->evaluate(Yh guestFn_htab_set,s)=(Some(panSem.Return ret),t) ->forall P:footprint,(forall a,P a ->w2n a+8<=scratchStart \/w2n parent<=w2n a) ->exists W,Yiy P W/\YvP W(memory s)(memory t).
Proof.
intros M T Key V Layout Root Head I J Len Str Keys Nodes Count Ord Run P Band.
exists(Yf3m tab keys nodes ord idx pos 20 24);split.
- intros a Read W;destruct(Yf3q tab keys nodes ord parent idx pos 20 24 cap Layout I ltac:(lia)ltac:(lia)a W);destruct(Band a Read);lia.
- apply(Yf3o s t tab idx 20 24 keys nodes ord pos cap(panSem.Word value)ret M T V Root Head I J);[|exact Run].
destruct(Yf3p _ _ _ _ _ _ _ Layout)as(Ranges&Apart);pose proof Layout as(_&_&_&K&_).
unfold Ynt;split;[exact Ranges|split;[exact Apart|]];repeat first[exact Len|exact Str|exact Keys|exact Nodes|exact Count|exact Ord|split|solve[change(dimword 64)with 18446744073709551616;lia]|solve[pose proof(w2n_lt tab);lia]|lia].
Qed.
End QCC.
Module Qb9t.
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
Import QhS QaH Qa1 Qam QN QT Qa6 Qbc QaZ Qao Qbb Qgv Qem QaK QxM Qdg QrI Qab QeL QbJ QXj QaP Qayq Qayr QhR.
Definition Yf3s {F}(s:state 64 F)tab idx size stride keys nodes order pos cap:=Ynt s tab keys nodes order(pos+n2w 1)%w size stride cap/\ Ydt s tab(n2w 0) (idx+n2w 1)%w cap stride/\Yj s tab 56=panSem.Word idx/\ Ylx s nodes idx 24(n2w size*n2w 8)%w/\ memory s(YfO order pos)=panSem.Word idx.
Lemma Yf3t {F} (s t:state 64 F)tab idx size stride keys nodes order pos cap value ret:mapped s ->Ya s(strlit "t")tab ->FLOOKUP(locals s)(strlit "value")=Some(Val value) ->Ydt s tab(n2w 0)idx cap stride ->w2n idx<=cap ->w2n pos<cap ->Ynt s tab keys nodes order pos size stride cap ->evaluate(Ysx,s)=(Some(panSem.Return ret),t) ->Yf3s t tab idx size stride keys nodes order pos cap.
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
destruct(YeU1 entry z tab idx size stride keys nodes order pos cap value val M eq_refl eq_refl Head Ix Bound Layout Call)as(Tag&Ord& -> &Gl&Hd&Lay).
lazymatch type of Tail with evaluate(_,?st)=_=>set(pre:=st)in*end.
assert(Tp:Ya pre(strlit "t")tab)by(apply Yat;[discriminate|exact T]).
destruct(YcY _ _ _ _ _ _ Tail)as(post&Put&End).
destruct(YbS pre post _(Var Local(strlit "nl"))_ _(Ybh pre _ _(n2w 56)Tp) (YaT _ _ _)Put)as(_&New&Else).
rewrite evaluate_eqn in End;cbn[evaluate_body eval]in End;destruct(_<=?_)in End;[injection End as<- <-|discriminate End].
pose proof(proj1(evaluate_invariants _ _ _ _ Put))as Dom.
assert(Keep:forall off w,off<88 ->off<>56 ->Yao z tab off w ->Yao post tab off w).
{ intros off w B D[Valid Old];split;[rewrite Dom;exact Valid|unfold Yj;rewrite Else;[exact Old|]].
intro Eq;apply Ydy in Eq;[contradiction|change(dimword 64)with 18446744073709551616;lia|reflexivity]. }
change(Yf3s post tab idx size stride keys nodes order pos cap).
destruct Lay as(Ranges&Apart&Stride&Width&Fit&KeyRoom&Len&Str&K&N&Count&O).
destruct(YeTu tab nodes order cap idx pos Ranges Ix ltac:(lia))as(NH&OH&_).
split;[unfold Ynt;repeat first[assumption|solve[eapply Keep;[reflexivity|discriminate|assumption]]|split]|].
split;[intros off w Case;apply Keep;[destruct Case as[[= -> ->]|[[= -> ->]|[[= -> ->]|[= -> ->]]]];reflexivity|destruct Case as[[= -> ->]|[[= -> ->]|[[= -> ->]|[= -> ->]]]];discriminate|apply Hd;exact Case]|].
split;[exact New|split].
- destruct Tag as(Link&In);split;[unfold YfR;rewrite Else;[exact Link|intro Eq;apply(NH 56(n2w 24)ltac:(reflexivity)ltac:(reflexivity));symmetry;exact Eq]|rewrite Dom;exact In].
- rewrite Else;[exact Ord|intro Eq;apply(OH 56 ltac:(reflexivity));symmetry;exact Eq].
Qed.
Theorem Yf3u {F} (s t:state 64 F)tab idx size stride keys nodes order pos cap value ret:mapped s ->Ya s(strlit "t")tab ->FLOOKUP(locals s)(strlit "value")=Some(Val value) ->Yej s tab ->Ydt s tab(n2w 0)idx cap stride ->w2n idx<=cap ->w2n pos<cap ->Ynt s tab keys nodes order pos size stride cap ->evaluate(Yh guestFn_htab_set,s)=(Some(panSem.Return ret),t) ->Yf3s t tab idx size stride keys nodes order pos cap.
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
assert(Layout0:Ynt st0 tab keys nodes order pos size stride cap)by(change(Ynt z tab keys nodes order pos size stride cap);unfold Ynt,Yao,Yj;rewrite Dom,Mem;exact Layout).
exact(Yf3t st0 fin tab idx size stride keys nodes order pos cap value ret(YI _ entry _ _ Call M)T0 V0 Head0 Ix Bound Layout0 R).
Qed.
End Qb9t.
Module QDs.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Parameters.
Import QDi QeU QeL Qaa QQ QU QaP QN QT QXj Qb9r Qem.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
  Definition YtY(a base:word 64)len:=w2n a+8<=w2n base \/w2n base+len<=w2n a.
Definition YGh(a tab keys nodes order:word 64)stride cap:=YtY a tab 88/\YtY a keys((cap+1)*stride) /\YtY a nodes((cap+1)*32) /\YtY a order((cap+1)*8).
Definition Y8M(tab keys nodes order:word 64)stride cap:=w2n tab+88<=dimword 64/\w2n keys+(cap+1)*stride<=dimword 64/\w2n nodes+(cap+1)*32<=dimword 64/\w2n order+(cap+1)*8<=dimword 64.
Lemma Yf3v(a tab:word 64)off:off+8<=88 ->w2n tab+88<=dimword 64 ->YtY a tab 88 ->a<>(tab+n2w off)%w.
Proof.
intros O R S E;subst a;unfold YtY in S;rewrite Yo in S by lia;lia.
Qed.
Lemma node_field_unsigned'(nodes i:word 64)cap off:w2n nodes+(cap+1)*32<=dimword 64 ->w2n i<=cap ->off<32 ->w2n(YbZ nodes i(n2w off))=w2n nodes+w2n i*32+off.
Proof.
intros R I O;change(dimword 64)with 18446744073709551616 in R.
unfold YbZ,word_add,word_mul;rewrite !w2n_n2w;change(dimword 64)with 18446744073709551616.
rewrite(N.mod_small 32)by lia;rewrite(N.mod_small off)by lia.
rewrite(N.mod_small(w2n i*32))by lia;rewrite(N.mod_small(w2n i*32+off))by lia;rewrite N.mod_small by lia;lia.
Qed.
Lemma order_slot_unsigned'(order pos:word 64)cap:w2n order+(cap+1)*8<=dimword 64 ->w2n pos<=cap ->w2n(YfO order pos)=w2n order+w2n pos*8.
Proof.
intros R I;change(dimword 64)with 18446744073709551616 in R.
unfold YfO,word_add,word_mul;rewrite !w2n_n2w;change(dimword 64)with 18446744073709551616.
rewrite(N.mod_small 8)by lia;rewrite(N.mod_small(w2n pos*8))by lia;rewrite N.mod_small by lia;lia.
Qed.
Lemma Yf3w(a nodes i:word 64)cap off:w2n i<=cap ->off+8<=32 ->w2n nodes+(cap+1)*32<=dimword 64 ->YtY a nodes((cap+1)*32) ->a<>YbZ nodes i(n2w off).
Proof. intros I O R S E;subst a;unfold YtY in S;rewrite(node_field_unsigned' nodes i cap off R I ltac:(lia))in S;lia. Qed.
Lemma Yf3x(a nodes i:word 64)cap:w2n i<=cap ->w2n nodes+(cap+1)*32<=dimword 64 ->YtY a nodes((cap+1)*32) ->~YWQ nodes i a.
Proof. intros I R S(k&In&E);apply(Yf3w a nodes i cap k I ltac:(cbn in In;lia)R S E). Qed.
Lemma Yf3y(a order pos:word 64)cap:w2n pos<=cap ->w2n order+(cap+1)*8<=dimword 64 ->YtY a order((cap+1)*8) ->a<>YfO order pos.
Proof. intros I R S E;subst a;unfold YtY in S;rewrite(order_slot_unsigned' order pos cap R I)in S;lia. Qed.
      Lemma Yf3z {F}(s t:state 64 F)(tab next keys nodes order pos a:word 64)size stride cap value ret:mapped s ->Ya s(strlit "t")tab ->FLOOKUP(locals s)(strlit "value")=Some(Val value) ->Ydt s tab(n2w 0)next cap stride ->w2n next<=cap ->w2n pos<cap ->Ynt s tab keys nodes order pos size stride cap ->evaluate(Yh guestFn_htab_new_leaf,s)=(Some(panSem.Return ret),t) ->Y8M tab keys nodes order stride cap ->YGh a tab keys nodes order stride cap ->memory t a=memory s a.
Proof.
intros M T V Head Ix P Layout Run(R&Rk&Rn&Ro)(S&Sk&Sn&So).
pose proof Layout as(_&_&_&Width&_).
assert(Mul:w2n next*stride<=cap*stride)by(apply N.mul_le_mono_r;exact Ix).
apply(Yf3l s t tab next size stride keys nodes order pos cap value ret M T V Head Ix P Layout Run).
- unfold YtY in Sk;destruct Sk as[L|H];[left;lia|right;lia].
- exact(Yf3x a nodes next cap Ix Rn Sn).
- exact(Yf3y a order pos cap ltac:(lia)Ro So).
- exact(Yf3v a tab 24 ltac:(lia)R S).
- exact(Yf3v a tab 64 ltac:(lia)R S).
Qed.
End QDs.
Module Qb9u.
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
Import QT QU QN Qib.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QhS QN QT Qa6 QaZ Qao Qbb Qgv QyN QeU Qab QbJ Qb9s QaP.
Import Parameters.
Import QCC Q43 Q6f.
Definition Yf40(parent a:word 64):=w2n a+8<=scratchStart \/w2n parent<=w2n a.
Lemma Yf41 tab keys nodes ord parent idx pos a:YsN tab keys nodes ord parent 24 4 ->w2n idx<=4 ->w2n pos<=4 ->Yf40 parent a -> ~Yf3m tab keys nodes ord idx pos 20 24 a.
Proof. intros L I J Outside W;destruct(Yf3q tab keys nodes ord parent idx pos 20 24 4 L I J ltac:(change(20<=24);lia)a W);unfold Yf40 in Outside;lia. Qed.
Lemma Yf42 {F}(s t:state 64 F)tab keys nodes ord parent ni nl n p ret:YsN tab keys nodes ord parent 24 4 ->w2n ni<=4 ->w2n nl<=4 ->w2n n<=4 ->w2n p<=4 ->Ya s(strlit "t")tab ->eval s(YeX 40)=Some(ValWord nodes) ->Ya s(strlit "ni")ni ->Ya s(strlit "nl")nl ->Ya s(strlit "n")n ->Ya s(strlit "p")p ->evaluate(Yvd,s)=(Some(panSem.Return ret),t) ->forall a,Yf40 parent a ->memory t a=memory s a.
Proof.
intros L BI BL BN BP T Ns I Lf N P Run a Out.
destruct(YbXq s t tab nodes ni nl n p ret T Ns I Lf N P Run a)as[Eq|(w&_&In)];[exact Eq|exfalso].
assert(Node:forall i off,w2n i<=4 ->List.In off[0;8;16;24] ->a<>YbZ nodes i(n2w off)).
{ intros i off B O Eq;apply(Yf41 _ _ _ _ _ i i a L B B Out);right;left;exists off;auto. }
assert(Header:a<>(tab+n2w 56)%w).
{ intro Eq;apply(Yf41 _ _ _ _ _ p p a L BP BP Out);right;right;right;exists 56;split;[cbn;auto|exact Eq]. }
unfold YRP in In;repeat destruct In as[Eq|In];try contradiction;injection Eq as Eq _;try(symmetry in Eq);first[exact(Header Eq)|match type of Eq with a=YbZ nodes ?i(n2w ?off)=>exact(Node i off ltac:(assumption)ltac:(cbn;auto 6)Eq)end].
Qed.
End Qb9u.
Module Qb9v.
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
Import QT QU QN Qax QAK Qib.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QhS QN QT Qr7 Qa6 Qbc QaZ Qao Qbb Qgv QyN QaK Qab QDi QbJ Qayq QaP Qax.
Import Parameters.
Import QCC QaAZ Qb9u.
Theorem Yf43 {F}(s t:state 64 F)tab keys nodes ord parent ni nl n p bit ret:YsN tab keys nodes ord parent 24 4 ->w2n ni<=4 ->w2n nl<=4 ->w2n n<=4 ->w2n p<=4 ->YE2 s tab ni(n2w 4) ->Yao s tab 40 nodes ->code s=Yi ->Ya s(strlit "t")tab ->Ya s(strlit "d")bit ->Ya s(strlit "nl")nl ->Ya s(strlit "n")n ->Ya s(strlit "p")p ->evaluate(Ypm,s)=(Some(panSem.Return ret),t) ->forall a,Yf40 parent a ->memory t a=memory s a.
Proof.
intros Layout BI BL BN BP Head Ns Code T Bit L N P Run.
change Ypm with(DecCall(strlit "ni")One(strlit "htab_new_internal")[Var Local(strlit "t");Var Local(strlit "d")]Yvd)in Run.
destruct(Ybd _ _ _ _ _ _ _ _ Run)as(vs&pc&ls&sh&id&z&fin&Args&Look&Call&Tail& ->).
cbn[extra.OPT_MMAP eval]in Args;rewrite T,Bit in Args;injection Args as<-.
assert(Fn:FLOOKUP Yi(strlit "htab_new_internal")=Some([(strlit "t",One);(strlit "bit",One)],(Yh guestFn_htab_new_internal,One)))by(vm_compute;reflexivity).
unfold lookup_code in Look;rewrite Code,Fn in Look;destruct(_&&_)%bool in Look;[injection Look as<- <- <-|discriminate Look].
lazymatch type of Call with evaluate(_,?st)=_=>set(entry:=st)in*end.
destruct(YbWa entry z tab nodes ni(n2w 4)bit id Code eq_refl eq_refl Head BI Ns Call)as(-> &Words).
lazymatch type of Tail with evaluate(_,?st)=_=>set(pre:=st)in*end.
assert(Keep:forall a,a<>(tab+n2w 64)%w ->~YWQ nodes ni a ->memory z a=memory s a).
{ intros a D Out;rewrite Words,YVl by exact Out;destruct(decide _)as[Eq|Ne];[contradiction|reflexivity]. }
assert(Tp:Ya pre(strlit "t")tab)by(apply Yat;[discriminate|exact T]).
assert(Read:eval pre(YeX 40)=Some(ValWord nodes)).
{ apply(Ydv _ _ _ _ Tp);[change(memaddrs z(tab+n2w 40)%w);rewrite(proj1(evaluate_invariants _ _ _ _ Call));exact(proj1 Ns)|].
change(memory z(tab+n2w 40)%w=panSem.Word nodes);rewrite Keep;[exact(proj2 Ns)| |].
- intro Eq;apply Ydy in Eq;[discriminate|reflexivity|reflexivity].
- intros(off&In&Eq);destruct(Yf3p _ _ _ _ _ _ _ Layout)as(Ranges&_).
apply(proj1(YeTu _ _ _ _ ni ni Ranges BI BI)40(n2w off)ltac:(reflexivity));[destruct In as[<-|[<-|[<-|[<-|[]]]]];reflexivity|exact Eq]. }
intros a Outside;change(memory fin a=memory s a);transitivity(memory pre a).
- apply(Yf42 pre fin tab keys nodes ord parent ni nl n p ret Layout BI BL BN BP Tp Read(YaT _ _ _));try exact Tail;try exact Outside;try(apply Yat;[discriminate|assumption]).
- change(memory z a=memory s a);apply Keep;intro Bad;apply(Yf41 _ _ _ _ _ ni ni a Layout BI BI Outside).
+right;right;right;exists 64;split;[cbn;auto|exact Bad].
+right;now left.
Qed.
End Qb9v.
Module Qb9w.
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
Import QT QU QN Qax QAK QQ.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QhS QN QT Qa6 Qbc QaZ Qao Qbb Qgv Qem QyN Qab QbJ Qb9r QXj QaP Qax.
Import Parameters.
Import QCC Qayr Qb9t Qb9u Qb9v.
Theorem Yf44 {F}(s t:state 64 F)tab keys nodes ord parent bit value ret:YsN tab keys nodes ord parent 24 4 ->Yf3s s tab(n2w 1)20 24 keys nodes ord(n2w 0)4 ->mapped s ->Ya s(strlit "t")tab ->Ya s(strlit "d")bit ->FLOOKUP(locals s)(strlit "value")=Some(Val value) ->Ya s(strlit "n")(n2w 1) ->Ya s(strlit "p")(n2w 0) ->evaluate(Ykg,s)=(Some(panSem.Return ret),t) ->forall a,Yf40 parent a ->memory t a=memory s a.
Proof.
intros Region(Lay&Head&Root&Tag&Ord)M T Bit V N P Run.
change Ykg with(DecCall(strlit "nl")One(strlit "htab_new_leaf")[Var Local(strlit "t");Var Local(strlit "key");Var Local(strlit "value")]Ypm)in Run.
destruct(Ybd _ _ _ _ _ _ _ _ Run)as(vs&pc&ls&sh&id&z&fin&Args&Look&Call&Tail& ->).
cbn[extra.OPT_MMAP eval]in Args;rewrite T,V in Args;destruct(FLOOKUP(locals s)(strlit "key"));[injection Args as<-|discriminate Args].
assert(Fn:FLOOKUP Yi(strlit "htab_new_leaf")=Some([(strlit "t",One);(strlit "key",One);(strlit "value",One)],(Yh guestFn_htab_new_leaf,One)))by(vm_compute;reflexivity).
unfold lookup_code in Look;rewrite(proj1 M),Fn in Look;destruct(_&&_)%bool in Look;[injection Look as<- <- <-|discriminate Look].
lazymatch type of Call with evaluate(_,?st)=_=>set(entry:=st)in*end.
change(Ynt s tab keys nodes ord(n2w 1)20 24 4)in Lay.
change(Ydt s tab(n2w 0)(n2w 2)4 24)in Head.
assert(B:w2n(n2w 2:word 64)<=4)by(change(2<=4);lia).
assert(J:w2n(n2w 1:word 64)<4)by(change(1<4);lia).
destruct(YeU1 entry z tab(n2w 2)20 24 keys nodes ord(n2w 1)4 value id M eq_refl eq_refl Head B J Lay Call)as(_&_& -> &_&Next&Layout).
lazymatch type of Tail with evaluate(_,?st)=_=>set(pre:=st)in*end.
assert(Alloc:YE2 pre tab(n2w 3)(n2w 4))by(intros off w Cases;apply Next;destruct Cases as[Eq|[Eq|Eq]];auto).
pose proof Layout as(_&_&_&_&_&_&_&_&_&Ns&_).
intros a Outside;change(memory fin a=memory s a);transitivity(memory pre a).
- apply(Yf43 pre fin tab keys nodes ord parent(n2w 3)(n2w 2)(n2w 1)(n2w 0)bit ret Region);try(change(3<=4);lia);try(change(2<=4);lia);try(change(1<=4);lia);try(change(0<=4);lia);try exact Alloc;try exact Ns;try exact Tail;try exact Outside;try apply YaT;try(apply Yat;[discriminate|assumption]).
exact(eq_trans(evaluate_code_invariant _ _ _ _ Call)(proj1 M)).
- pose proof(Yf41 _ _ _ _ _(n2w 2)(n2w 1)a Region B ltac:(change(1<=4);lia)Outside)as Out.
apply(Yf3l entry z tab(n2w 2)20 24 keys nodes ord(n2w 1)4 value _ M eq_refl eq_refl Head B J Lay Call).
+destruct(N.le_gt_cases(w2n a+8)(w2n keys+w2n(n2w 2:word 64)*24));[now left|right;apply NNPP;intro No;apply Out;left;lia].
+intro Hit;apply Out;right;now left.
+intro Hit;apply Out;right;right;now left.
+intro Hit;apply Out;right;right;right;exists 24;split;[cbn;auto|exact Hit].
+intro Hit;apply Out;right;right;right;exists 64;split;[cbn;auto|exact Hit].
Qed.
End Qb9w.
Module Qb9x.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics.
Import asm.
Import panLang.
Import QT QN QU Qax QpZ Qgv.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QRK Qam QaH QaM QZ Qa6 QhS.
Definition Yf45 {F}(s:state 64 F)(fp sp:word 64):=FLOOKUP(globals s)YBv=Some(ValWord fp) /\ FLOOKUP(globals s)scratch_key=Some(ValWord sp) /\ w2n fp<=w2n sp.
Definition Yf46 {F} (need:bool)names p:=forall(s t:state 64 F)tab fp sp ret,code s=Yi ->Yf45 s fp sp ->Ya s(strlit "t")tab ->Yzs names s -> (need=true ->Yj s tab 24=panSem.Word(n2w 0)) ->evaluate(p,s)=(Some(panSem.Return ret),t) ->Yj t tab 24=panSem.Word(n2w 0).
Lemma Yf47 {F} need names off e p:off<>n2w 24 ->scalar_field names e=true -> @Yf46 F need names p -> @Yf46 F need names(Seq(Store(increment(strlit "t")off)e)p).
Proof.
intros Ne Sc Tail s t tab fp sp ret C A T V Z Run.
destruct(YaAL _ _ _ Sc V)as(v&E).
destruct(YaAM _ _ _ _ _ _ _ _(Ybh _ _ _ _ T)E Run)as(u' &L&G&O&R').
  assert(Cu:code u'=Yi)by(pose proof(evaluate_code_invariant _ _ _ _ Run);pose proof(evaluate_code_invariant _ _ _ _ R');congruence).
apply(Tail u' t tab fp sp ret Cu);try exact R'.
- unfold Yf45 in*;rewrite G;exact A.
- unfold Ya;rewrite L;exact T.
- intros k I;rewrite L;exact(V k I).
- intro N;unfold Yj;rewrite O;[apply Z,N|].
intro Eq;apply WORD_EQ_ADD_LCANCEL in Eq;congruence.
Qed.
Lemma Yf48 {F} names p:@Yf46 F true names p -> @Yf46 F false names(Seq(Store(increment(strlit "t")(n2w 24))(Const(n2w 0)))p).
Proof.
intros Tail s t tab fp sp ret C A T V _ Run.
destruct(YcY _ _ _ _ _ _ Run)as(u&Put&R).
destruct(YbS s u _(Const(n2w 0))_(n2w 0) (Ybh _ _ _ _ T)eq_refl Put)as(_&New&_).
destruct(Ybl _ _ _ _ Put)as(L&G).
apply(Tail u t tab fp sp ret(eq_trans(evaluate_code_invariant _ _ _ _ Put)C));try exact R.
- unfold Yf45 in*;rewrite G;exact A.
- unfold Ya;rewrite L;exact T.
- intros k I;rewrite L;exact(V k I).
- intros _;exact New.
Qed.
Lemma Yf49 {F} need names k e p:k<>strlit "t" ->Yav3 e=true -> @Yf46 F need(k::names)p ->@Yf46 F need names(DecCall k One(strlit "scratch_alloc")[e]p).
Proof.
intros Diff Arg Tail s t tab fp sp ret C(Fp&Sp&Ord)T V Z Run.
destruct(Yav5 _ _ _ _ _ _ _ _ C Fp Sp Ord Arg Run)as(u&last&ptr&bytes&_&L&Mem&Cu&Gu&Low&_&Mt&_&R).
unfold Yj;rewrite Mt;apply(Tail u last tab fp ptr ret Cu);try exact R.
- unfold Yf45;rewrite Gu,!FLOOKUP_UPDATE;auto.
- unfold Ya;rewrite L,FLOOKUP_UPDATE;destruct(decide _);congruence||exact T.
- intros key In;rewrite L,FLOOKUP_UPDATE;destruct(decide _)as[Eq|Ne];[eexists;reflexivity|].
destruct In as[Eq|I];[congruence|apply V,I].
- intro H;unfold Yj;rewrite Mem;apply Z,H.
Qed.
Lemma Yf4A {F} names:@Yf46 F true names(panLang.Return(Var Local(strlit "t"))).
Proof.
intros s t tab fp sp ret C A T V Z Run;rewrite evaluate_eqn in Run;cbn[evaluate_body eval]in Run;rewrite T in Run;destruct(_<=?_)in Run;[injection Run as<- <-;apply Z;reflexivity|discriminate].
Qed.
Theorem Yf4B {F}:@Yf46 F false table_names table_fields.
Proof.
repeat first[apply Yf48|apply Yf47;[vm_compute;discriminate|reflexivity|] |apply Yf49;[discriminate|reflexivity|]|apply Yf4A].
Qed.
End Qb9x.
Module QPh.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics.
Import asm.
Import panLang.
Import QT QN QU Qgv.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QZ Qam.
Import Parameters.
Import QaH QaM Qa6 QhS.
Definition Y47(keys nodes ord:word 64):list(N*word 64):= [(0,n2w 20);(8,n2w 24);(16,n2w 4);(24,n2w 0);(32,keys);(40,nodes);(48,ord);(56,n2w 0);(64,n2w 1);(72,n2w 0);(80,n2w 4)].
Local Lemma effect_of_field {F}(s u:state 64 F)tab off rhs val:Ya s(strlit "t")tab ->eval s rhs=Some(ValWord val) ->evaluate(Store(increment(strlit "t")(n2w off))rhs,s)=(None,u) ->forall i,i<88 ->off<88 ->Yj u tab i=if N.eq_dec i off then panSem.Word val else Yj s tab i.
Proof.
intros T V E i Small Off;destruct(YbS _ _ _ _ _ _(Ybh _ _ _ _ T)V E)as(_&New&Rest).
destruct(N.eq_dec i off)as[->|Ne];[exact New|apply Rest;intro Eq;apply Ydy in Eq;[lia|change(dimword 64)with 18446744073709551616;lia|change(dimword 64)with 18446744073709551616;lia]].
Qed.
Local Ltac resolve_local:=unfold Ya in*;cbn[eval extra.OPT_MMAP];repeat first[progress rewrite FLOOKUP_UPDATE|match goal with H:locals ?a=_|-context[locals ?a]=>rewrite H end|match goal with H:FLOOKUP _ _=Some _|-context[FLOOKUP _ _]=>rewrite H end];reflexivity.
Local Ltac resolve_global:=repeat first[progress rewrite FLOOKUP_UPDATE|match goal with H:globals ?a=_|-context[globals ?a]=>rewrite H end|match goal with H:FLOOKUP _ _=Some _|-context[FLOOKUP _ _]=>rewrite H end];reflexivity.
Local Ltac record_field tab offset value run previous_code next tail new_code effect:=let put:=fresh "put" in let loc:=fresh "locals_after_store" in let gl:=fresh "globals_after_store" in destruct(YcY _ _ _ _ _ _ run)as(next&put&tail);lazymatch type of put with evaluate(Store _ ?rhs,?st)=_=>pose proof(effect_of_field st next tab offset rhs value ltac:(resolve_local)ltac:(resolve_local)put)as effect end;destruct(Ybl _ _ _ _ put)as(loc&gl);pose proof(eq_trans(evaluate_code_invariant _ _ _ _ put)previous_code)as new_code.
End QPh.
Module QOg.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics.
Import asm.
Import panLang.
Import QT QN Qgv.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QZ.
Import Parameters.
Import QCC QPh.
Definition Yf4C {F}(s:state 64 F)tab parent:=exists keys nodes ord,YsN tab keys nodes ord parent 24 4/\ forall i w,List.In(i,w)(Y47 keys nodes ord) ->Yj s tab i=panSem.Word w.
End QOg.
Module Q4X.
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
Import QhS Qa1 QN QT Qa6 QaZ Qao Qbb Qgv QaK Qab QbJ QaP.
Import Parameters.
Import QOg QPh QCC QaB7 Qbn Qao.
Import alignment.
Lemma Yf4D {F}(s t:state 64 F)tab ret:mapped s ->Ya s(strlit "t")tab ->evaluate(Yh guestFn_htab_set,s)=(Some(panSem.Return ret),t) ->aligned 3 tab.
Proof.
intros M T Run;destruct(returned_decl _ _ _ _ _ _ _ Run)as(v&last&Read&_).
change(eval s(panLang.Load One(increment(strlit "t")(n2w 0)))=Some v)in Read;cbn[eval]in Read.
rewrite(Ybh s _ _ _ T)in Read;cbn[ValWord mem_load mem_load_f is_wf_shape]in Read.
destruct(classical_dec _)as[D|D];[|discriminate Read].
apply YbYa;rewrite<-(proj2 M);rewrite(proj1 WORD_ADD_0)in D;exact D.
Qed.
Theorem Yf4E {F}(s t:state 64 F)parent tab key value ret P:mapped s ->YH parent ->Yf4C s tab parent ->Ya s(strlit "t")tab ->Ya s(strlit "key")key ->Ya s(strlit "value")value ->evaluate(Yh guestFn_htab_set,s)=(Some(panSem.Return ret),t) -> (forall a,P a ->w2n a+8<=scratchStart \/w2n parent<=w2n a) ->exists W,Yiy P W/\YvP W(memory s)(memory t).
Proof.
intros M Fr(keys&nodes&ord&Layout&Cells)T K V Run Band.
assert(Ftab:YH tab).
{ pose proof(Yf4D s t tab ret M T Run)as Al;destruct Fr as(_&Roof&_);destruct Layout as(Lo&A&B&C&End);split;[lia|split;[lia|exact Al]]. }
assert(Slots:forall i w,i<88 ->i mod 8=0 ->List.In(i,w)(Y47 keys nodes ord) ->Yao s tab i w).
{ intros i w Small Div In;exact(conj(Ycm s tab i M Ftab ltac:(lia)Div)(Cells i w In)). }
apply(Yf3r s t tab keys nodes ord parent(n2w 1)(n2w 0)key value ret 4 M T K V Layout);try exact Run;try exact Band;try reflexivity.
{ apply Cells;cbn;auto 12. }
{ intros off w[Eq|[Eq|[Eq|Eq]]];injection Eq as -> ->;apply Slots;try reflexivity;cbn;auto 12. }
all:try solve[change(1<=4);lia|change(0<4);lia].
all:apply Slots;try reflexivity;cbn;auto 12.
Qed.
End Q4X.
Module Qb9y.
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
Import QhS QN QT Qr7 Qa6 Qao Qbb Qgv QyN QaK QdP.
Import Q6y QaBd QAh Qab.
Import Parameters.
Import Qb9w QCC Qb9u Qb9t QaB7 Qbn.
Lemma Yf4F {F}(s:state 64 F)tab keys nodes ord parent:mapped s ->YH parent ->YsN tab keys nodes ord parent 24 4 ->Yf3s s tab(n2w 1)20 24 keys nodes ord(n2w 0)4 ->Yao s tab 56(n2w 1).
Proof.
intros M Fr Region((_&_&_&_&_&_&Len&_) &_&Root&_).
split;[|exact Root].
assert(Ftab:YH tab).
{ destruct Fr as(_&Roof&_);destruct Region as(Lo&A&B&C&End);split;[lia|split;[lia|]].
apply YbYa;rewrite<-(proj2 M);pose proof(proj1 Len)as Al;rewrite(proj1 WORD_ADD_0)in Al;exact Al. }
exact(Ycm s tab 56 M Ftab ltac:(lia)eq_refl).
Qed.
Theorem Yf4G {F}(s t:state 64 F)tab keys nodes ord parent d value ret:YsN tab keys nodes ord parent 24 4 ->YH parent ->Yf3s s tab(n2w 1)20 24 keys nodes ord(n2w 0)4 ->w2n d<160 ->mapped s ->Ya s(strlit "t")tab ->Ya s(strlit "d")d ->FLOOKUP(locals s)(strlit "value")=Some(Val value) ->evaluate(YFY Ykg,s)=(Some(panSem.Return ret),t) ->forall a,Yf40 parent a ->memory t a=memory s a.
Proof.
intros Region Fr State Strict M T D V Run a Out.
pose proof State as((_&_&_&_&_&_&_&_&_&Ns&_) &_&_&Tag&_).
pose proof(Yf4F s tab keys nodes ord parent M Fr Region State)as Root.
destruct(YbaR s t Ykg nodes(n2w 1)(n2w 160)d ret Tag D ltac:(change(w2n d<=160);lia) (Ydv _ _ _ _ T(proj1 Ns)(proj2 Ns))(Ydv _ _ _ _ T(proj1 Root)(proj2 Root))Run)as(u&fin&N&P&Frame&Keep&Tail&End).
assert(Mu:mapped u)by(change(mapped(Yl u));rewrite Frame;exact M).
assert(Su:Yf3s u tab(n2w 1)20 24 keys nodes ord(n2w 0)4)by(change(Yf3s(Yl u)tab(n2w 1)20 24 keys nodes ord(n2w 0)4);rewrite Frame;exact State).
change(memory(Yl t)a=memory(Yl s)a);rewrite<-End,<-Frame.
apply(Yf44 u fin tab keys nodes ord parent d value ret Region Su Mu);try assumption.
all:unfold Ya;match goal with|- FLOOKUP _ ?k=_=>rewrite(Keep k eq_refl ltac:(discriminate)ltac:(discriminate)ltac:(discriminate));assumption end.
Qed.
End Qb9y.
Module Qb9z.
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
Import Q6y Qab QaC4 QQd QNL Qb9y Qb9u QCC Qb9t QaBr.
Theorem Yf4H {F}(s t:state 64 F)tab keys nodes ord parent a b value ret:YsN tab keys nodes ord parent 24 4 ->YH parent ->Yf3s s tab(n2w 1)20 24 keys nodes ord(n2w 0)4 ->mapped s ->Ya s(strlit "t")tab ->Ya s(strlit "key")b ->eval s Ypd=Some(ValWord a) ->Ya s(strlit "klen")(n2w 20) ->Ya s(strlit "leaf")(n2w 1) ->FLOOKUP(locals s)(strlit "value")=Some(Val value) ->evaluate(Yr0,s)=(Some(panSem.Return ret),t) ->forall x,Yf40 parent x ->memory t x=memory s x.
Proof.
intros Region Fr State M T B A Len Leaf V Run x Out.
destruct(YbbM s t a b 20 ret M B A Len(or_introl eq_refl)Run)as[(f&w&fin&Ne&Up&Frame)|(f&g&d&fin&Small&New&Frame)].
all:change(memory(Yl t)x=memory s x);rewrite Frame.
- lazymatch type of Up with evaluate(_,?st)=_=>set(pre:=st)in Up end.
pose proof State as((_&_&_&_&_&_&_&_&_&Ns&_) &_).
assert(Tp:Ya pre(strlit "t")tab)by(unfold pre,Ya;cbn[set_clock set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact T).
apply(proj2(Ybau pre fin nodes(n2w 1)value ret(Ydv _ _ _ _ Tp(proj1 Ns)(proj2 Ns))ltac:(apply Yat;[discriminate|exact Leaf])ltac:(unfold pre;cbn[eval set_clock set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact V)Up)).
intro Eq;apply(Yf41 _ _ _ _ _(n2w 1)(n2w 1)x Region ltac:(change(1<=4);lia)ltac:(change(1<=4);lia)Out);right;left;exists 8;split;[cbn;auto|exact Eq].
- lazymatch type of New with evaluate(_,?st)=_=>set(pre:=st)in New end.
apply(Yf4G pre fin tab keys nodes ord parent d value ret Region Fr State Small M);try exact New;try exact Out.
+unfold pre,Ya;cbn[set_clock set_var set_locals locals];rewrite !FLOOKUP_UPDATE;exact T.
+unfold pre,Ya;cbn[set_clock set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity.
+unfold pre;cbn[set_clock set_var set_locals locals];rewrite !FLOOKUP_UPDATE;exact V.
Qed.
End Qb9z.
Module QbA0.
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
Import QhS Qa1 QN QT Qr7 Qa6 Qbc Qao Qbb Qgv QeL QaK QxM QrI Qab.
Import QUO QQd QhR QNL Qb9y Qb9u QCC Qb9t Qb9z.
Theorem Yf4I {F}(s t:state 64 F)tab keys nodes ord parent key value ret:YsN tab keys nodes ord parent 24 4 ->YH parent ->Yf3s s tab(n2w 1)20 24 keys nodes ord(n2w 0)4 ->mapped s ->Ya s(strlit "t")tab ->Ya s(strlit "key")key ->FLOOKUP(locals s)(strlit "value")=Some(Val value) ->evaluate(Yh guestFn_htab_set,s)=(Some(panSem.Return ret),t) ->forall a,Yf40 parent a ->memory t a=memory s a.
Proof.
intros Region Fr State M T K V Run a Out.
pose proof(Yf4F s tab keys nodes ord parent M Fr Region State)as Root.
pose proof State as((_&_&_&_&_&_&Len&Str&Ks&Ns&_) &_&_&Tag&_).
assert(Tree:YrH s nodes(n2w 160)(fun i=>i=n2w 1)(fun _=>n2w 160)).
{ intros i ->;split;[exact Tag|split;[reflexivity|contradiction]]. }
destruct(returned_decl _ _ _ _ _ _ _ Run)as(len&last1&Read&R1& ->).
change(eval s(YeX 0)=Some len)in Read;rewrite(Ydv _ _ _ _ T(proj1 Len) (proj2 Len))in Read;injection Read as<-.
destruct(returned_decl _ _ _ _ _ _ _ R1)as(str&last2&ReadS&R2& ->).
assert(T1:Ya(set_var(strlit "klen")(ValWord(n2w 20))s)(strlit "t")tab)by(apply Yat;[discriminate|exact T]).
change(eval(set_var(strlit "klen")(ValWord(n2w 20))s)(YeX 8)=Some str)in ReadS.
rewrite(Ydv _ _ _ _ T1(proj1 Str)(proj2 Str))in ReadS;injection ReadS as<-.
lazymatch type of R2 with evaluate(_,?st)=_=>set(before:=st)in*end.
assert(Tb:Ya before(strlit "t")tab)by(unfold before,Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;exact T).
destruct(Ybd _ _ _ _ _ _ _ _ R2)as(vs&b&ls&rt&val&z&u&A&L&Call&Tail& ->);clear Run R1 R2.
cbn[extra.OPT_MMAP eval]in A;rewrite Tb in A;destruct(FLOOKUP(locals before)(strlit "key"));[injection A as<-|discriminate A].
assert(Fn:FLOOKUP Yi(strlit "htab_find_leaf")=Some([(strlit "t",One);(strlit "key",One)],(Yh guestFn_htab_find_leaf,One)))by(vm_compute;reflexivity).
unfold lookup_code in L;change(code before)with(code s)in L;rewrite(proj1 M),Fn in L;destruct(_&&_)%bool in L;[|discriminate L].
injection L as B LS RT;subst b ls rt.
lazymatch type of Call with evaluate(_,?st)=_=>set(entry:=st)in*end.
assert(Oe:YrH entry nodes(n2w 20*n2w 8)%w(fun i=>i=n2w 1)(fun _=>n2w(20*8)))by(rewrite word_mul_n2w;exact Tree).
destruct(YbXM entry z tab(n2w 20)nodes(n2w 1)_ _ val eq_refl Len Ns Root Oe eq_refl Call)as(leaf& -> &Valid&Terminal).
change(leaf=n2w 1)in Valid;subst leaf.
pose proof(YzD entry z _(proj1 M)Call)as Frame.
destruct(returned_decl _ _ _ _ _ _ _ Tail)as(keyptr&last&KR&End& ->).
lazymatch type of KR with eval ?q _=_=>set(lookup_end:=q)in*end.
assert(Tl:Ya lookup_end(strlit "t")tab)by(unfold lookup_end,before,Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;exact T).
assert(KSlot:Yao lookup_end tab 32 keys)by(change(Yao(Yl z)tab 32 keys);rewrite Frame;exact Ks).
change(eval lookup_end(YeX 32)=Some keyptr)in KR;rewrite(Ydv _ _ _ _ Tl(proj1 KSlot)(proj2 KSlot))in KR;injection KR as<-.
lazymatch type of End with evaluate(_,?st)=_=>set(st0:=st)in*end.
assert(F0:Yl st0=Yl s)by exact Frame.
assert(L:Ya st0(strlit "leaf")(n2w 1))by(unfold st0,lookup_end,Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;reflexivity).
change(evaluate(Seq(If Ynf Ysx panLang.Skip)Yr0,st0)=(Some(panSem.Return ret),last))in End.
rewrite evaluate_eqn in End;cbn[evaluate_body]in End;rewrite fix_clock_evaluate,(evaluate_eqn(If _ _ _))in End;cbn[evaluate_body Ynf eval]in End;rewrite L in End.
change(evaluate(Yr0,st0)=(Some(panSem.Return ret),last))in End.
assert(Adr:eval st0 Ypd=Some(ValWord(keys+n2w 1*n2w 24)%w)).
{ unfold Ypd,st0,lookup_end,before;cbn[eval extra.OPT_MMAP set_var set_locals locals];rewrite !FLOOKUP_UPDATE.
change(Some(ValWord(keys+(n2w 1*n2w 24+n2w 0))%w)=Some(ValWord(keys+n2w 1*n2w 24)%w));rewrite(proj1 WORD_ADD_0);reflexivity. }
assert(S0:Yf3s st0 tab(n2w 1)20 24 keys nodes ord(n2w 0)4)by(change(Yf3s(Yl st0)tab(n2w 1)20 24 keys nodes ord(n2w 0)4);rewrite F0;exact State).
change(memory last a=memory(Yl s)a);rewrite<-F0.
apply(Yf4H st0 last tab keys nodes ord parent(keys+n2w 1*n2w 24)%w key value ret Region Fr S0(YI _ entry _ _ Call M)).
- unfold st0,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact Tl.
- unfold st0,lookup_end,before,Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;exact K.
- exact Adr.
- unfold st0,lookup_end,before,Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;reflexivity.
- exact L.
- unfold st0,lookup_end,before;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;exact V.
- exact End.
- exact Out.
Qed.
End QbA0.
Module QbA1.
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
Import QT QU QN.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QdP QhR Qr7 QwQ Qbc Q7e QaR Qe3 Qa34.
Import QaAg QT QU QN.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QdP QhR Qr7 QwQ Qbc Q7e QaR Qe3 Qa34.
Import QUO QSJ Qib Q1H Qaz Qa1 QaK QAh Qab.
  Definition YqP {F} (s:state 64 F)nodes bits(live:word 64->Prop) (tag:word 64->word 64) :=forall i,live i ->Ylx s nodes i 24(tag i) /\ w2n(tag i)<=w2n bits/\ (tag i<>bits ->exists l h,Ylx s nodes i 8 l/\ Ylx s nodes i 16 h/\ live l/\ live h).
Lemma Yf4J {F} (s t:state 64 F)nodes bits live tag i:YqP s nodes bits live tag ->Ya s(strlit "nodes")nodes ->Ya s(strlit "keybits")bits ->Ya s(strlit "n")i ->live i ->evaluate(YBx,s)=(None,t) ->exists leaf,Ya t(strlit "n")leaf/\ live leaf/\ (leaf=n2w 0 \/tag leaf=bits).
Proof.
remember(clock s)as fuel;revert s i Heqfuel;induction fuel as[fuel IH]using(well_founded_induction N.lt_wf_0).
intros s i ->O B K I Live Run.
change YBx with(While(YCO(strlit "n"))leaf_body)in Run.
rewrite evaluate_eqn in Run;cbn[evaluate_body]in Run;rewrite fix_clock_evaluate in Run.
cbn[YCO eval]in Run;rewrite I in Run;cbn[ValWord word_cmp]in Run.
destruct(bool_decide(i=n2w 0))eqn:Zero.
{ apply bool_decide_spec in Zero;subst i;injection Run as<-;exists(n2w 0);auto. }
change(negb(bool_decide((n2w 1:word 64)=n2w 0)))with true in Run.
destruct(clock s=?0)eqn:Z in Run;try discriminate Run;apply N.eqb_neq in Z.
destruct(evaluate(leaf_body,dec_clock s))as[res u]eqn:E in Run.
assert(Repeat:YkU res=true ->exists child,live child/\ Ya u(strlit "n")child/\ YqP u nodes bits live tag/\ Ya u(strlit "nodes")nodes/\ Ya u(strlit "keybits")bits).
{ intro Rep;destruct(O _ Live)as(Tag&_&Edges).
destruct(decide(tag i=bits))as[Eq|Ne].
- destruct(YaYZ(dec_clock s)u nodes i bits(tag i)i i res B I K Tag ltac:(contradiction)E Rep)as(Diff&_);contradiction.
- destruct(Edges Ne)as(l&h&L&H&VL&VH).
destruct(YaYZ(dec_clock s)u nodes i bits(tag i)l h res B I K Tag ltac:(auto)E Rep)as(_& [->| ->]).
all:lazymatch goal with|-context[set_var _(ValWord ?child)_]=>exists child end;split;[assumption|split;[apply YaT|split;[exact O|split;apply Yat;[discriminate|assumption|discriminate|assumption]]]].
}
assert(Step:clock u<clock s)by(pose proof(evaluate_clock _ _ _ _ E)as Cl;cbn[dec_clock set_clock clock]in Cl;lia).
destruct res as[r|];[destruct r|];try discriminate Run.
all:try solve[destruct(Repeat eq_refl)as(child&Valid&J&O' &B' &K');exact(IH _ Step u child eq_refl O' B' K' J Valid Run)].
injection Run as<-;exists i;split;[unfold Ya;rewrite(YbWv _ _(strlit "n")ltac:(discriminate)E);exact I|split;[exact Live|right;exact(YbXK(dec_clock s)u nodes i bits(tag i)B I K(proj1(O _ Live))E)]].
Qed.
Theorem Yf4K {F} (s t:state 64 F)tab bytes nodes root live tag ret:Ya s(strlit "t")tab ->Yao s tab 0 bytes ->Yao s tab 40 nodes ->Yao s tab 56 root ->YqP s nodes(bytes*n2w 8)%w live tag ->live root ->evaluate(Yh guestFn_htab_find_leaf,s)=(Some(panSem.Return ret),t) ->exists i,ret=ValWord i/\ live i/\ (i=n2w 0 \/tag i=(bytes*n2w 8)%w).
Proof.
intros T[D0 H0] [D40 H40] [D56 H56]O Live E.
destruct(returned_decl _ _ _ _ _ _ _ E)as(bits&last&Read&Body& ->).
change(eval s YaYg=Some bits)in Read;unfold YaYg in Read;cbn[eval extra.OPT_MMAP]in Read;rewrite(Ydv s tab 0 bytes T D0 H0)in Read;change(Some(ValWord(bytes*n2w 8)%w)=Some bits)in Read;injection Read as<-.
set(one:=set_var(strlit "keybits")(ValWord(bytes*n2w 8)%w)s)in*.
destruct(returned_decl _ _ _ _ _ _ _ Body)as(ptr&mid&Read&Tail& ->).
change(eval one(YeX 40)=Some ptr)in Read;rewrite(Ydv one tab 40 nodes ltac:(apply Yat;[discriminate|exact T])D40 H40)in Read;injection Read as<-.
set(two:=set_var(strlit "nodes")(ValWord nodes)one)in*.
destruct(returned_decl _ _ _ _ _ _ _ Tail)as(i&fin&Read&Run& ->).
change(eval two(YeX 56)=Some i)in Read;rewrite(Ydv two tab 56 root ltac:(repeat(apply Yat;[discriminate|]);exact T)D56 H56)in Read;injection Read as<-.
set(entry:=set_var(strlit "n")(ValWord root)two)in*.
destruct(YdE YBx(panLang.Return(Var Local(strlit "n")))entry fin ret ltac:(intros a b w R;exact(proj2(YacS(strlit "t")YBx eq_refl a b _ R)))Run)as(u&Loop&End).
destruct(Yf4J entry u nodes(bytes*n2w 8)%w live tag root O ltac:(apply Yat;[discriminate|apply YaT])ltac:(apply Yat;[discriminate|apply Yat;[discriminate|apply YaT]]) (YaT _ _ _)Live Loop)as(leaf&L&Valid&Terminal).
rewrite evaluate_eqn in End;cbn[evaluate_body eval]in End;rewrite L in End;destruct(_<=?_)in End;[injection End as<- _;exists leaf;auto|discriminate End].
Qed.
Theorem Yf4L {F} (s t:state 64 F)nodes bits live tag d:YqP s nodes bits live tag ->Ya s(strlit "nodes")nodes ->Ya s(strlit "d")d ->w2n d<=w2n bits ->YbYO s live ->evaluate(Ys0,s)=(None,t) ->YbYO t live.
Proof.
remember(clock s)as fuel;revert s Heqfuel;induction fuel as[fuel IH]using(well_founded_induction N.lt_wf_0).
intros s ->O B D Cut(i&p&I&Live&P&Parent)Run;rewrite insert_shape,evaluate_eqn in Run;cbn[evaluate_body]in Run;rewrite fix_clock_evaluate in Run.
destruct(eval s(YCO(strlit "n")))as[[[w]| | ]|]in Run;try discriminate Run.
destruct(negb _)in Run;[|injection Run as<-;exists i,p;auto].
destruct(clock s=?0)eqn:Z in Run;try discriminate Run;apply N.eqb_neq in Z.
destruct(evaluate(YJO,dec_clock s))as[res u]eqn:E in Run.
assert(Repeat:YkU res=true ->YbYO u live/\ YqP u nodes bits live tag/\ Ya u(strlit "nodes")nodes/\ Ya u(strlit "d")d).
{ intro Rep;destruct(O _ Live)as(Tag&Width&Edges).
destruct(decide(tag i=bits))as[Eq|Ne].
- exfalso;destruct(YabC(dec_clock s)u nodes i d(tag i)i i res B I D Tag ltac:(rewrite Eq;lia)E Rep)as(Lt&_);rewrite Eq in Lt;lia.
- destruct(Edges Ne)as(l&h&L&H&VL&VH).
destruct(YabC(dec_clock s)u nodes i d(tag i)l h res B I D Tag ltac:(auto)E Rep)as(_& [->| ->]).
all:split;[lazymatch goal with|-YbYO(set_var _(ValWord ?child)_)_=>exists child,i end;split;[apply YaT|split;[assumption|split;[apply Yat;[discriminate|apply YaT]|auto]]]|].
all:split;[exact O|split];repeat(apply Yat;[discriminate|]);assumption. }
assert(Step:clock u<clock s)by(pose proof(evaluate_clock _ _ _ _ E)as Cl;cbn[dec_clock set_clock clock]in Cl;lia).
destruct res as[r|];[destruct r|];try discriminate Run.
all:try(destruct(Repeat eq_refl)as(Positions&Ou&Bu&Du);exact(IH _ Step u eq_refl Ou Bu Du Cut Positions Run)).
injection Run as<-;exists i,p;split;[|split;[exact Live|split;[|exact Parent]]].
- unfold Ya;rewrite(YbYN _ _(strlit "n")ltac:(discriminate)E);exact I.
- unfold Ya;rewrite(YbYN _ _(strlit "p")ltac:(discriminate)E);exact P.
Qed.
Theorem Yf4M {F} (s t:state 64 F)tail nodes root bits live tag d ret:YqP s nodes bits live tag ->live root ->Ya s(strlit "d")d ->w2n d<=w2n bits ->eval s(YxP 40)=Some(ValWord nodes) ->eval s(YxP 56)=Some(ValWord root) ->evaluate(YFY tail,s)=(Some(panSem.Return ret),t) ->exists u fin,YbYO u live/\ Yl u=Yl s/\ (forall key,walk_preserves key Ys0=true ->key<>strlit "nodes" ->key<>strlit "n" ->key<>strlit "p" ->FLOOKUP(locals u)key=FLOOKUP(locals s)key) /\ evaluate(tail,u)=(Some(panSem.Return ret),fin) /\ Yl fin=Yl t.
Proof.
intros O Live D Cut Nodes Root Run.
destruct(returned_decl _ _ _ _ _ _ _ Run)as(v&last&Read&Body& ->).
change(eval s(YxP 40)=Some v)in Read;rewrite Nodes in Read;injection Read as<-.
destruct(returned_decl _ _ _ _ _ _ _ Body)as(zero&next& [= <-] &More& ->).
destruct(returned_decl _ _ _ _ _ _ _ More)as(i&fin&Read&E& ->).
assert(Eq:eval(set_var(strlit "p") (ValWord(n2w 0)) (set_var(strlit "nodes") (ValWord nodes)s)) (YxP 56)=eval s(YxP 56))by(unfold YxP;cbn[eval extra.OPT_MMAP set_var set_locals locals];rewrite !FLOOKUP_UPDATE;reflexivity).
rewrite Eq,Root in Read;injection Read as<-.
set(entry:=YabR s nodes root)in*.
destruct(YdE _ _ _ _ _(@YacT F)E)as(u&Loop&Tail).
assert(Pos:YbYO entry live).
{ exists root,(n2w 0);split;[apply YaT|split;[exact Live|split;[apply Yat;[discriminate|apply YaT]|auto]]]. }
exists u,fin;split.
- exact(Yf4L entry u nodes bits live tag d O ltac:(apply Yat;[discriminate|apply Yat;[discriminate|apply YaT]])ltac:(repeat(apply Yat;[discriminate|]);exact D)Cut Pos Loop).
- pose proof(proj1(YacS(strlit "t")Ys0 eq_refl entry u _ Loop)I)as Obs.
split;[exact(f_equal fst Obs)|split;[|split;[exact Tail|reflexivity]]].
intros key Safe Ns N P;pose proof(proj1(YacS key Ys0 Safe entry u _ Loop)I)as Keep.
pose proof(f_equal snd Keep)as K;change(FLOOKUP(locals u)key=FLOOKUP(locals entry)key)in K.
rewrite K;unfold entry,YabR;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;repeat destruct(decide _);congruence.
Qed.
End QbA1.
Module QbA2.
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
Import QU QAK QQ Qib.
Import QhS Qa1 QN QT Qr7 Qa6 Qbc QaZ Qao Qbb Qgv Qem QyN QeU QaK QxM QrI Qab QDi QeL QbJ QXj Qayq QaP Qax.
Import Parameters.
Import Q43 Q6f QaAZ QDs Qayr Qem QAh Qab QaC4 QaBr QQd QNL QrI QxM QeL QbA1.
Open Scope N_scope.
Local Opaque evaluate Yi.
  Lemma Yf4N {F}(s t:state 64 F)(tab keys nodes ord ni nl n p a:word 64)stride cap ret:Y8M tab keys nodes ord stride cap ->YGh a tab keys nodes ord stride cap ->w2n ni<=cap ->w2n nl<=cap ->w2n n<=cap ->w2n p<=cap ->Ya s(strlit "t")tab ->eval s(YeX 40)=Some(ValWord nodes) ->Ya s(strlit "ni")ni ->Ya s(strlit "nl")nl ->Ya s(strlit "n")n ->Ya s(strlit "p")p ->evaluate(Yvd,s)=(Some(panSem.Return ret),t) ->memory t a=memory s a.
Proof.
intros(R&_&Rn&_)(S&_&Sn&_)BI BL BN BP T Ns I Lf N P Run.
destruct(YbXq s t tab nodes ni nl n p ret T Ns I Lf N P Run a)as[Eq|(w&_&In)];[exact Eq|exfalso].
assert(Node:forall i off,w2n i<=cap ->List.In off[0;8;16;24] ->a<>YbZ nodes i(n2w off)).
{ intros i off B O;apply(Yf3w a nodes i cap off B ltac:(cbn in O;lia)Rn Sn). }
assert(Header:a<>(tab+n2w 56)%w)by exact(Yf3v a tab 56 ltac:(lia)R S).
unfold YRP in In;repeat destruct In as[Eq|In];try contradiction;injection Eq as Eq _;try(symmetry in Eq);first[exact(Header Eq)|match type of Eq with a=YbZ nodes ?i(n2w ?off)=>exact(Node i off ltac:(assumption)ltac:(cbn;auto 6)Eq)end].
Qed.
Lemma Yf4O {F}(s t:state 64 F)(tab keys nodes ord ni nl n p bit a cw:word 64)stride cap ret:Y8M tab keys nodes ord stride cap ->YGh a tab keys nodes ord stride cap ->YeTt tab nodes ord cap ->w2n ni<=cap ->w2n nl<=cap ->w2n n<=cap ->w2n p<=cap ->w2n ni<=w2n cw ->YE2 s tab ni cw ->Yao s tab 40 nodes ->code s=Yi ->Ya s(strlit "t")tab ->Ya s(strlit "d")bit ->Ya s(strlit "nl")nl ->Ya s(strlit "n")n ->Ya s(strlit "p")p ->evaluate(Ypm,s)=(Some(panSem.Return ret),t) ->memory t a=memory s a.
Proof.
intros Room Ap Dist BI BL BN BP Bw Head Ns Code T Bit L N P Run.
change Ypm with(DecCall(strlit "ni")One(strlit "htab_new_internal")[Var Local(strlit "t");Var Local(strlit "d")]Yvd)in Run.
destruct(Ybd _ _ _ _ _ _ _ _ Run)as(vs&pc&ls&sh&id&z&fin&Args&Look&Call&Tail& ->).
cbn[extra.OPT_MMAP eval]in Args;rewrite T,Bit in Args;injection Args as<-.
assert(Fn:FLOOKUP Yi(strlit "htab_new_internal")=Some([(strlit "t",One);(strlit "bit",One)],(Yh guestFn_htab_new_internal,One)))by(vm_compute;reflexivity).
unfold lookup_code in Look;rewrite Code,Fn in Look;destruct(_&&_)%bool in Look;[injection Look as<- <- <-|discriminate Look].
lazymatch type of Call with evaluate(_,?st)=_=>set(entry:=st)in*end.
destruct(YbWa entry z tab nodes ni cw bit id Code eq_refl eq_refl Head Bw Ns Call)as(-> &Words).
lazymatch type of Tail with evaluate(_,?st)=_=>set(pre:=st)in*end.
assert(Keep:forall c,c<>(tab+n2w 64)%w ->~YWQ nodes ni c ->memory z c=memory s c).
{ intros c D Out;rewrite Words,YVl by exact Out;destruct(decide _)as[Eq|Ne];[contradiction|reflexivity]. }
assert(Tp:Ya pre(strlit "t")tab)by(apply Yat;[discriminate|exact T]).
assert(Read:eval pre(YeX 40)=Some(ValWord nodes)).
{ apply(Ydv _ _ _ _ Tp);[change(memaddrs z(tab+n2w 40)%w);rewrite(proj1(evaluate_invariants _ _ _ _ Call));exact(proj1 Ns)|].
change(memory z(tab+n2w 40)%w=panSem.Word nodes);rewrite Keep;[exact(proj2 Ns)| |].
- intro Eq;apply Ydy in Eq;[discriminate|reflexivity|reflexivity].
- intros(off&In&Eq);apply(proj1(YeTu _ _ _ _ ni ni Dist BI BI)40(n2w off)ltac:(lia));[destruct In as[<-|[<-|[<-|[<-|[]]]]];reflexivity|exact Eq]. }
change(memory fin a=memory s a);transitivity(memory pre a).
- apply(Yf4N pre fin tab keys nodes ord ni nl n p a stride cap ret Room Ap BI BL BN BP Tp Read(YaT _ _ _));try exact Tail;try(apply Yat;[discriminate|assumption]).
- change(memory z a=memory s a);destruct Room as(R&_&Rn&_);destruct Ap as(S&_&Sn&_).
apply Keep;[exact(Yf3v a tab 64 ltac:(lia)R S)|exact(Yf3x a nodes ni cap BI Rn Sn)].
Qed.
  Lemma Yf4P {F}(s t:state 64 F)(tab keys nodes ord pos next n p bit a:word 64)size stride cap value ret:Y8M tab keys nodes ord stride cap ->YGh a tab keys nodes ord stride cap ->Ynt s tab keys nodes ord pos size stride cap ->Ydt s tab(n2w 0)next cap stride ->w2n next+1<=cap ->w2n pos<cap ->w2n n<=cap ->w2n p<=cap ->cap<dimword 64 ->mapped s ->Ya s(strlit "t")tab ->Ya s(strlit "d")bit ->FLOOKUP(locals s)(strlit "value")=Some(Val value) ->Ya s(strlit "n")n ->Ya s(strlit "p")p ->evaluate(Ykg,s)=(Some(panSem.Return ret),t) ->memory t a=memory s a.
Proof.
intros Room Ap Lay Head Nx Ps Bn Bp Small M T Bit V N P Run.
change Ykg with(DecCall(strlit "nl")One(strlit "htab_new_leaf")[Var Local(strlit "t");Var Local(strlit "key");Var Local(strlit "value")]Ypm)in Run.
destruct(Ybd _ _ _ _ _ _ _ _ Run)as(vs&pc&ls&sh&id&z&fin&Args&Look&Call&Tail& ->).
cbn[extra.OPT_MMAP eval]in Args;rewrite T,V in Args;destruct(FLOOKUP(locals s)(strlit "key"));[injection Args as<-|discriminate Args].
assert(Fn:FLOOKUP Yi(strlit "htab_new_leaf")=Some([(strlit "t",One);(strlit "key",One);(strlit "value",One)],(Yh guestFn_htab_new_leaf,One)))by(vm_compute;reflexivity).
unfold lookup_code in Look;rewrite(proj1 M),Fn in Look;destruct(_&&_)%bool in Look;[injection Look as<- <- <-|discriminate Look].
lazymatch type of Call with evaluate(_,?st)=_=>set(entry:=st)in*end.
assert(B:w2n next<=cap)by lia.
destruct(YeU1 entry z tab next size stride keys nodes ord pos cap value id M eq_refl eq_refl Head B Ps Lay Call)as(_&_& -> &_&Next&Layout).
lazymatch type of Tail with evaluate(_,?st)=_=>set(pre:=st)in*end.
assert(Ni:w2n(next+n2w 1)%w=w2n next+1).
{ rewrite<-(n2w_w2n next)at 1;rewrite word_add_n2w,w2n_n2w,N.mod_small;[reflexivity|lia]. }
assert(Alloc:YE2 pre tab(next+n2w 1)%w(n2w cap))by(intros off w Cases;apply Next;destruct Cases as[Eq|[Eq|Eq]];auto).
pose proof Layout as(Dist&_&_&_&_&_&_&_&_&Ns&_).
change(memory fin a=memory s a);transitivity(memory pre a).
- apply(Yf4O pre fin tab keys nodes ord(next+n2w 1)%w next n p bit a(n2w cap)stride cap ret Room Ap Dist);try(rewrite Ni;lia);try lia;try exact Alloc;try exact Ns;try exact Tail;try apply YaT;try(apply Yat;[discriminate|assumption]).
+rewrite Ni,w2n_n2w,N.mod_small by exact Small;lia.
+exact(eq_trans(evaluate_code_invariant _ _ _ _ Call)(proj1 M)).
- exact(Yf3z entry z tab next keys nodes ord pos a size stride cap value _ M eq_refl eq_refl Head B Ps Lay Call Room Ap).
Qed.
  Lemma Yf4Q {F}(s t:state 64 F)(tab keys nodes ord pos next root bits d bit a:word 64)live tag size stride cap value ret:Y8M tab keys nodes ord stride cap ->YGh a tab keys nodes ord stride cap ->Ynt s tab keys nodes ord pos size stride cap ->Ydt s tab(n2w 0)next cap stride ->w2n next+1<=cap ->w2n pos<cap ->cap<dimword 64 ->YqP s nodes bits live tag ->live root ->(forall i,live i ->w2n i<=cap) ->w2n d<=w2n bits ->eval s(YxP 40)=Some(ValWord nodes) ->eval s(YxP 56)=Some(ValWord root) ->mapped s ->Ya s(strlit "t")tab ->Ya s(strlit "d")d ->FLOOKUP(locals s)(strlit "value")=Some(Val value) ->evaluate(YFY Ykg,s)=(Some(panSem.Return ret),t) ->memory t a=memory s a.
Proof.
intros Room Ap Lay Head Nx Ps Small O Live B Cut Nodes Root M T D V Run.
destruct(Yf4M s t Ykg nodes root bits live tag d ret O Live D Cut Nodes Root Run)as(u&fin& (i&p&I&Li&P&Lp) &Fr&Keep&Tail&End).
change(memory(Yl t)a=memory(Yl s)a);rewrite<-End,<-Fr.
assert(Mu:mapped u)by(change(mapped(Yl u));rewrite Fr;exact M).
assert(Layu:Ynt u tab keys nodes ord pos size stride cap)by(change(Ynt(Yl u)tab keys nodes ord pos size stride cap);rewrite Fr;exact Lay).
assert(Headu:Ydt u tab(n2w 0)next cap stride)by(change(Ydt(Yl u)tab(n2w 0)next cap stride);rewrite Fr;exact Head).
assert(Bp:w2n p<=cap)by(destruct Lp as[->|L];[change(0<=cap);lia|exact(B p L)]).
refine(Yf4P u fin tab keys nodes ord pos next i p d a size stride cap value ret Room Ap Layu Headu Nx Ps(B i Li)Bp Small Mu _ _ _ I P Tail).
- unfold Ya;rewrite Keep;[exact T|vm_compute;reflexivity|discriminate|discriminate|discriminate].
- unfold Ya;rewrite Keep;[exact D|vm_compute;reflexivity|discriminate|discriminate|discriminate].
- rewrite Keep;[exact V|vm_compute;reflexivity|discriminate|discriminate|discriminate].
Qed.
    Lemma Yf4R {F}(s t:state 64 F)(tab keys nodes ord pos next root leaf b ka a:word 64)live tag size stride cap value ret:Y8M tab keys nodes ord stride cap ->YGh a tab keys nodes ord stride cap ->Ynt s tab keys nodes ord pos size stride cap ->Ydt s tab(n2w 0)next cap stride ->cap<dimword 64 ->size*8<dimword 64 ->YqP s nodes(n2w size*n2w 8)%w live tag ->live root ->(forall i,live i ->w2n i<=cap) ->Yao s tab 40 nodes ->Yao s tab 56 root ->mapped s ->Ya s(strlit "t")tab ->Ya s(strlit "key")b ->eval s Ypd=Some(ValWord ka) ->Ya s(strlit "klen")(n2w size) ->(size=20 \/size=52) ->Ya s(strlit "leaf")leaf ->w2n leaf<=cap ->FLOOKUP(locals s)(strlit "value")=Some(Val value) ->evaluate(Yr0,s)=(Some(panSem.Return ret),t) ->memory t a=memory s a \/(~(w2n next+1<=cap/\w2n pos<cap) /\exists f g d fin,w2n d<size*8/\evaluate(YFY Ykg,set_clock g(set_var(strlit "d")(ValWord d)(set_clock f(set_var(strlit "eq")(ValWord(n2w 0))s))))=(Some(panSem.Return ret),fin) /\Yl t=Yl fin).
Proof.
intros Room Ap Lay Head Small Bsz O Live B Ns Rs M T K A Len Width L Bl V Run.
destruct(YbbM s t ka b size ret M K A Len Width Run)as[(f&w&fin&Ne&Up&Frame)|(f&g&d&fin&Dsm&New&Frame)]; [left;change(memory(Yl t)a=memory s a);rewrite Frame;change(memory fin a=memory s a)|].
- lazymatch type of Up with evaluate(_,?st)=_=>set(pre:=st)in Up end.
assert(Tp:Ya pre(strlit "t")tab)by(unfold pre,Ya;cbn[set_clock set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact T).
destruct(Ybau pre fin nodes leaf value ret(Ydv _ _ _ _ Tp(proj1 Ns)(proj2 Ns))ltac:(apply Yat;[discriminate|exact L])ltac:(unfold pre;cbn[eval set_clock set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact V)Up)as(_&Keep).
destruct Room as(_&_&Rn&_);destruct Ap as(_&_&Sn&_).
exact(Keep a(Yf3w a nodes leaf cap 8 Bl ltac:(lia)Rn Sn)).
- destruct(classic(w2n next+1<=cap/\w2n pos<cap))as[(Nx&Ps)|No];[left|right;split;[exact No|exists f,g,d,fin;split;[exact Dsm|split;[exact New|exact Frame]]]].
change(memory(Yl t)a=memory s a);rewrite Frame;change(memory fin a=memory s a).
lazymatch type of New with evaluate(_,?st)=_=>set(pre:=st)in New end.
assert(Fp:Yl pre=Yl s)by reflexivity.
assert(Tp:Ya pre(strlit "t")tab)by(unfold pre,Ya;cbn[set_clock set_var set_locals locals];rewrite !FLOOKUP_UPDATE;exact T).
assert(Mp:mapped pre)by exact M.
assert(Lay':Ynt pre tab keys nodes ord pos size stride cap)by(change(Ynt(Yl pre)tab keys nodes ord pos size stride cap);rewrite Fp;exact Lay).
assert(Head':Ydt pre tab(n2w 0)next cap stride)by(change(Ydt(Yl pre)tab(n2w 0)next cap stride);rewrite Fp;exact Head).
assert(O':YqP pre nodes(n2w size*n2w 8)%w live tag)by(change(YqP(Yl pre)nodes(n2w size*n2w 8)%w live tag);rewrite Fp;exact O).
assert(Bits:w2n(n2w size*n2w 8:word 64)=size*8)by(rewrite word_mul_n2w,w2n_n2w,N.mod_small;[reflexivity|exact Bsz]).
change(memory fin a=memory pre a).
refine(Yf4Q pre fin tab keys nodes ord pos next root(n2w size*n2w 8)%w d d a live tag size stride cap value ret Room Ap Lay' Head' Nx Ps Small O' Live B ltac:(rewrite Bits;lia)(Ydv _ _ _ _ Tp(proj1 Ns)(proj2 Ns)) (Ydv _ _ _ _ Tp(proj1 Rs)(proj2 Rs))Mp Tp _ _ New).
+unfold pre,Ya;cbn[set_clock set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity.
+unfold pre;cbn[set_clock set_var set_locals locals];rewrite !FLOOKUP_UPDATE;exact V.
Qed.
Theorem Yf4S {F}(s t:state 64 F)(tab keys nodes ord pos next root b a:word 64)live tag size stride cap value ret:Y8M tab keys nodes ord stride cap ->YGh a tab keys nodes ord stride cap ->Ynt s tab keys nodes ord pos size stride cap ->Ydt s tab(n2w 0)next cap stride ->cap<dimword 64 ->size*8<dimword 64 ->(size=20 \/size=52) ->YqP s nodes(n2w size*n2w 8)%w live tag ->live root ->(forall i,live i ->w2n i<=cap) ->(forall i,live i ->i<>n2w 0) ->Yao s tab 56 root ->mapped s ->Ya s(strlit "t")tab ->Ya s(strlit "key")b ->FLOOKUP(locals s)(strlit "value")=Some(Val value) ->evaluate(Yh guestFn_htab_set,s)=(Some(panSem.Return ret),t) ->memory t a=memory s a \/~(w2n next+1<=cap/\w2n pos<cap).
Proof.
intros Room Ap Lay Head Small Bsz Width O Live B NZ Rs M T K V Run.
pose proof Lay as(_&_&_&_&_&_&Len&Str&Ks&Ns&_).
destruct(returned_decl _ _ _ _ _ _ _ Run)as(len&last1&Read&R1& ->).
change(eval s(YeX 0)=Some len)in Read;rewrite(Ydv _ _ _ _ T(proj1 Len) (proj2 Len))in Read;injection Read as<-.
destruct(returned_decl _ _ _ _ _ _ _ R1)as(str&last2&ReadS&R2& ->).
assert(T1:Ya(set_var(strlit "klen")(ValWord(n2w size))s)(strlit "t")tab)by(apply Yat;[discriminate|exact T]).
change(eval(set_var(strlit "klen")(ValWord(n2w size))s)(YeX 8)=Some str)in ReadS.
rewrite(Ydv _ _ _ _ T1(proj1 Str)(proj2 Str))in ReadS;injection ReadS as<-.
lazymatch type of R2 with evaluate(_,?st)=_=>set(before:=st)in*end.
assert(Tb:Ya before(strlit "t")tab)by(unfold before,Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;exact T).
destruct(Ybd _ _ _ _ _ _ _ _ R2)as(vs&bd&ls&rt&val&z&u&A&L&Call&Tail& ->);clear Run R1 R2.
cbn[extra.OPT_MMAP eval]in A;rewrite Tb in A;destruct(FLOOKUP(locals before)(strlit "key"))eqn:Kb;[injection A as<-|discriminate A].
assert(Fn:FLOOKUP Yi(strlit "htab_find_leaf")=Some([(strlit "t",One);(strlit "key",One)],(Yh guestFn_htab_find_leaf,One)))by(vm_compute;reflexivity).
unfold lookup_code in L;change(code before)with(code s)in L;rewrite(proj1 M),Fn in L;destruct(_&&_)%bool in L;[|discriminate L].
injection L as Bd LS RT;subst bd ls rt.
lazymatch type of Call with evaluate(_,?st)=_=>set(entry:=st)in*end.
destruct(Yf4K entry z tab(n2w size)nodes root live tag val eq_refl Len Ns Rs O Live Call)as(leaf& -> &Valid&_).
pose proof(YzD entry z _(proj1 M)Call)as Frame.
destruct(returned_decl _ _ _ _ _ _ _ Tail)as(keyptr&last&KR&End& ->).
lazymatch type of KR with eval ?q _=_=>set(lookup_end:=q)in*end.
assert(Tl:Ya lookup_end(strlit "t")tab)by(unfold lookup_end,before,Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;exact T).
assert(KSlot:Yao lookup_end tab 32 keys)by(change(Yao(Yl z)tab 32 keys);rewrite Frame;exact Ks).
change(eval lookup_end(YeX 32)=Some keyptr)in KR;rewrite(Ydv _ _ _ _ Tl(proj1 KSlot)(proj2 KSlot))in KR;injection KR as<-.
lazymatch type of End with evaluate(_,?st)=_=>set(st0:=st)in*end.
assert(F0:Yl st0=Yl s)by exact Frame.
assert(Lf:Ya st0(strlit "leaf")leaf)by(unfold st0,lookup_end,Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;reflexivity).
change(evaluate(Seq(If Ynf Ysx panLang.Skip)Yr0,st0)=(Some(panSem.Return ret),last))in End.
rewrite evaluate_eqn in End;cbn[evaluate_body]in End;rewrite fix_clock_evaluate,(evaluate_eqn(If _ _ _))in End;cbn[evaluate_body Ynf eval]in End;rewrite Lf in End.
cbn[ValWord asm.word_cmp]in End.
destruct(bool_decide(leaf=n2w 0))eqn:Z in End.
{ apply bool_decide_spec in Z;exfalso;exact(NZ leaf Valid Z). }
cbn in End;rewrite evaluate_eqn in End;cbn[evaluate_body]in End.
change(evaluate(Yr0,st0)=(Some(panSem.Return ret),last))in End.
assert(Same:memory st0 a=memory s a)by(change(memory(Yl st0)a=memory(Yl s)a);rewrite F0;reflexivity).
change(memory last a=memory s a \/~(w2n next+1<=cap/\w2n pos<cap));rewrite<-Same.
assert(Adr:eval st0 Ypd=Some(ValWord(keys+leaf*n2w stride)%w)).
{ unfold Ypd,st0,lookup_end,before;cbn[eval extra.OPT_MMAP set_var set_locals locals];rewrite !FLOOKUP_UPDATE.
change(Some(ValWord(keys+(leaf*n2w stride+n2w 0))%w)=Some(ValWord(keys+leaf*n2w stride)%w));rewrite(proj1 WORD_ADD_0);reflexivity. }
assert(Mst:mapped st0)by(change(mapped(Yl st0));rewrite F0;exact M).
refine(match Yf4R st0 last tab keys nodes ord pos next root leaf b(keys+leaf*n2w stride)%w a live tag size stride cap value ret Room Ap ltac:(change(Ynt(Yl st0)tab keys nodes ord pos size stride cap);rewrite F0;exact Lay)ltac:(change(Ydt(Yl st0)tab(n2w 0)next cap stride);rewrite F0;exact Head)Small Bsz ltac:(change(YqP(Yl st0)nodes(n2w size*n2w 8)%w live tag);rewrite F0;exact O)Live B ltac:(change(Yao(Yl st0)tab 40 nodes);rewrite F0;exact Ns)ltac:(change(Yao(Yl st0)tab 56 root);rewrite F0;exact Rs)Mst _ _ Adr _ Width Lf(B leaf Valid)_ End with|or_introl Kept=>or_introl Kept|or_intror(conj No _)=>or_intror No end).
- unfold st0,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact Tl.
- unfold st0,lookup_end,before,Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;exact K.
- unfold st0,lookup_end,before,Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;reflexivity.
- unfold st0,lookup_end,before;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;exact V.
Qed.
End QbA2.
Module QbA3.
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
Import QT QU QN Qax Qrw Qej QQ Qib QZ Qam.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import Qae QhS Qad QaH QaM Qa1 Qaz Qam QN QT QhT Qr7 QaZ Qao Qd8 Qk1 Qbb QbA2 QyN Qayr QXj QAh Qab QQd QNL QrI QxM QeL QbA1 QSu QaCC QDi QpY QaK QoR QaDg Qem Qbc Qa6 Qaa.
Import QaDh Qn4 QDs QhT Qbb QaH.
Open Scope N_scope.
Local Opaque evaluate Yi.
  Definition Yf4T {F}(s:state 64 F)tab heap cap stride:=code s=Yi/\Ya s(strlit "t")tab/\Yx0 s cap stride/\ Ya s(strlit "ncap")(n2w(2*cap)) /\Yn s heap/\w2n heap<=w2n Yy.
Lemma Yf4U {F} key off width q cap stride d(s t:state 64 F)(tab heap:word 64)ret:key<>strlit "t" ->key<>strlit "stride" ->key<>strlit "ncap" ->key<>strlit "nodecap" ->off+8<=88 ->(forall s:state 64 F,Yx0 s cap stride ->eval s width=Some(ValWord(n2w d))) -> (2*cap+1)*d<dimword 64 ->(cap+1)*d+32<dimword 64 ->w2n tab+88<=dimword 64 ->Yf4T s tab heap cap stride ->evaluate(YaaP key off width q,s)=(Some(panSem.Return ret),t) ->exists next(w fin:state 64 F),Yf4T w tab next cap stride/\ (forall a,w2n Yy<=w2n a ->a<>(tab+n2w off)%w ->memory w a=memory s a) /\ memory w(tab+n2w off)%w=panSem.Word heap/\w2n heap+(2*cap+1)*d<=w2n next/\ evaluate(q,w)=(Some(panSem.Return ret),fin) /\memory fin=memory t.
Proof.
intros Kt Ks Kn Kc Off Width Large Small Rt(Code&T&Loc&N&Hp&Limit)E.
destruct(YaZK key _ _ s t heap _ ret Code Hp Limit(Yabp _ _ _ _ _ N(Width _ Loc))E)as(u&fin&next&Lu&Mu&Cu&Hu&Space&Lim&Run&Result).
assert(U:Ya u(strlit "t")tab/\Yx0 u cap stride/\Ya u(strlit "ncap")(n2w(2*cap)) /\Ya u key heap).
{ destruct Loc as(Old&Str);unfold Yx0,Ya in*;rewrite Lu,!FLOOKUP_UPDATE;repeat split;repeat match goal with|-context[if decide ?P then _ else _]=>destruct(decide P)end;congruence. }
destruct U as(Tu&Locu&Nu&Dest).
destruct(YdE _ _ _ _ _(Ync(copy_call _ _ _)eq_refl)Run)as(v&Copy&Tail).
rewrite w2n_n2w,(N.mod_small _ _ Large)in Space.
assert(Room:w2n heap+(cap+1)*d<=dimword 64)by(pose proof(w2n_lt next);nia).
destruct(copy_call_range u v(Var Local key)(YeX off)_ heap((cap+1)*d)Cu Dest(YaaW _ _ _ _(proj1 Locu)(Width _ Locu))Small Room Copy)as(Lv&Outside).
assert(Gv:globals v=globals u)by exact(globals_check_sound _ YBQ(copy_call _ _ _)eq_refl u v _ Cu Copy).
assert(Tv:Ya v(strlit "t")tab)by(unfold Ya;rewrite Lv;exact Tu).
assert(Dv:Ya v key heap)by(unfold Ya;rewrite Lv;exact Dest).
destruct(YcY _ _ _ _ _ _ Tail)as(w&Put&End).
destruct(YbS _ _ _(Var Local key)_ _(Ybh v _ _(n2w off)Tv)Dv Put)as(_&Slot&Other).
destruct(Ybl _ _ _ _ Put)as(Lw&Gw).
assert(Tw:Ya w(strlit "t")tab)by(unfold Ya;rewrite Lw;exact Tv).
assert(Locw:Yx0 w cap stride)by(unfold Yx0,Ya in*;rewrite Lw,Lv;exact Locu).
assert(Nw:Ya w(strlit "ncap")(n2w(2*cap)))by(unfold Ya;rewrite Lw,Lv;exact Nu).
assert(Hw:Yn w next)by(unfold Yn;rewrite Gw,Gv;exact Hu).
assert(Cw:code w=Yi)by(rewrite(evaluate_code_invariant _ _ _ _ Put),(evaluate_code_invariant _ _ _ _ Copy);exact Cu).
exists next,w,fin;split;[exact(conj Cw(conj Tw(conj Locw(conj Nw(conj Hw Lim)))))|split;[|split;[exact Slot|split;[exact Space|split;[exact End|exact Result]]]]].
intros a High Apart;rewrite Other,Outside,Mu;[reflexivity|right;lia|exact Apart].
Qed.
Definition Yf4V {F} cap stride(q:prog 64):=forall(s t:state 64 F)tab heap ret,w2n tab+88<=dimword 64 ->Yf4T s tab heap cap stride ->evaluate(q,s)=(Some(panSem.Return ret),t) ->forall a,w2n Yy<=w2n a ->(forall off,YHb off ->a<>(tab+n2w off)%w) ->memory t a=memory s a.
Lemma Yf4W {F} key off width q cap stride d:key<>strlit "t" ->key<>strlit "stride" ->key<>strlit "ncap" ->key<>strlit "nodecap" ->off+8<=88 ->YHb off ->(forall s:state 64 F,Yx0 s cap stride ->eval s width=Some(ValWord(n2w d))) -> (2*cap+1)*d<dimword 64 ->(cap+1)*d+32<dimword 64 -> @Yf4V F cap stride q ->@Yf4V F cap stride(YaaP key off width q).
Proof.
intros Kt Ks Kn Kc Off Ho Width Large Small Rest s t tab heap ret Rt Entry E a High Apart.
destruct(Yf4U key off width q cap stride d s t tab heap ret Kt Ks Kn Kc Off Width Large Small Rt Entry E)as(next&w&fin&Ew&Keep&_&_&End&Result).
rewrite<-Result,(Rest w fin tab next ret Rt Ew End a High Apart);exact(Keep a High(Apart off Ho)).
Qed.
Lemma Yf4X {F}(s t:state 64 F)tab heap cap stride ret:Yf4T s tab heap cap stride ->evaluate(YaaQ,s)=(Some(panSem.Return ret),t) ->forall a,a<>(tab+n2w 16)%w ->a<>(tab+n2w 80)%w ->memory t a=memory s a.
Proof.
intros(_&T&_&N&_)E a A16 A80.
destruct(YcY _ _ _ _ _ _ E)as(u&First&Tail).
destruct(Yug _ _ _ _ First)as(v&V).
assert(Word:exists w,v=ValWord w).
{ cbn[eval extra.OPT_MMAP]in V;destruct(eval s(YeX 16))as[[[w]| | ]|];try discriminate V;injection V as<-;eauto. }
destruct Word as(w& ->).
destruct(YbS _ _ _ _ _ _(Ybh _ _ _(n2w 16)T)V First)as(_&_&Other1).
destruct(Ybl _ _ _ _ First)as(Lu&_).
assert(Tu:Ya u(strlit "t")tab)by(unfold Ya;rewrite Lu;exact T).
assert(Nu:Ya u(strlit "ncap") (n2w(2*cap)))by(unfold Ya;rewrite Lu;exact N).
destruct(YcY _ _ _ _ _ _ Tail)as(z&Put&Ret).
destruct(YbS _ _ _(Var Local(strlit "ncap"))_ _(Ybh _ _ _(n2w 80)Tu)Nu Put)as(_&_&Other2).
rewrite(YpX _ _ _ Ret);cbn[memory empty_locals set_locals].
rewrite Other2,Other1;[reflexivity|exact A16|exact A80].
Qed.
Lemma Yf4Y {F}(s t:state 64 F)tab heap cap stride ret:Yf4T s tab heap cap stride ->evaluate(YaaQ,s)=(Some(panSem.Return ret),t) ->memory t(tab+n2w 80)%w=panSem.Word(n2w(2*cap)).
Proof.
intros(_&T&_&N&_)E.
destruct(YcY _ _ _ _ _ _ E)as(u&First&Tail).
destruct(Yug _ _ _ _ First)as(v&V).
assert(Word:exists w,v=ValWord w).
{ cbn[eval extra.OPT_MMAP]in V;destruct(eval s(YeX 16))as[[[w]| | ]|];try discriminate V;injection V as<-;eauto. }
destruct Word as(w& ->).
destruct(YbS _ _ _ _ _ _(Ybh _ _ _(n2w 16)T)V First)as(_&_&Other1).
destruct(Ybl _ _ _ _ First)as(Lu&_).
assert(Tu:Ya u(strlit "t")tab)by(unfold Ya;rewrite Lu;exact T).
assert(Nu:Ya u(strlit "ncap") (n2w(2*cap)))by(unfold Ya;rewrite Lu;exact N).
destruct(YcY _ _ _ _ _ _ Tail)as(z&Put&Ret).
destruct(YbS _ _ _(Var Local(strlit "ncap"))_ _(Ybh _ _ _(n2w 80)Tu)Nu Put)as(_&Stored&_).
rewrite(YpX _ _ _ Ret);cbn[memory empty_locals set_locals].
exact Stored.
Qed.
Lemma Yf4Z {F} cap stride:@Yf4V F cap stride YaaQ.
Proof.
intros s t tab heap ret Rt Entry E a _ Apart.
apply(Yf4X s t tab heap cap stride ret Entry E a);apply Apart;unfold YHb;lia.
Qed.
  Theorem Yf4a {F}(s t:state 64 F)tab heap cap stride ret:code s=Yi ->Ya s(strlit "t")tab ->Yn s heap ->w2n heap<=w2n Yy ->w2n tab+88<=dimword 64 ->memaddrs s(tab+n2w 80)%w ->Yj s tab 80=panSem.Word(n2w cap) ->memaddrs s(tab+n2w 8)%w ->Yj s tab 8=panSem.Word(n2w stride) ->Yj8 cap stride ->Ykk cap stride ->evaluate(Yh guestFn_htab_grow,s)=(Some(panSem.Return ret),t) ->forall a,w2n Yy<=w2n a ->(forall off,YHb off ->a<>(tab+n2w off)%w) ->memory t a=memory s a.
Proof.
intros Code T Hp Lim Rt D C Ds S Fits Large E.
assert(Post:@Yf4V F cap stride YRq).
{ unfold YRq;apply(Yf4W _ _ _ _ _ _ stride);[discriminate|discriminate|discriminate|discriminate|lia|unfold YHb;lia|intros st H;exact(proj2 H)|apply Large;auto|apply Fits;auto|].
apply(Yf4W _ _ _ _ _ _ 32);[discriminate|discriminate|discriminate|discriminate|lia|unfold YHb;lia|intros;reflexivity|apply Large;auto|apply Fits;auto|].
apply(Yf4W _ _ _ _ _ _ 8);[discriminate|discriminate|discriminate|discriminate|lia|unfold YHb;lia|intros;reflexivity|apply Large;auto|apply Fits;auto|].
apply Yf4Z. }
rewrite grow_shape in E;destruct(returned_decl _ _ _ _ _ _ _ E)as(old&z&R&Body& ->).
rewrite(Ydv _ _ _ _ T D C)in R;injection R as<-.
destruct(returned_decl _ _ _ _ _ _ _ Body)as(v&u&V&Tail& ->).
cbn[YaaR eval extra.OPT_MMAP set_var set_locals locals]in V;rewrite FLOOKUP_UPDATE in V.
change(Some(ValWord((n2w cap:word 64)*n2w 2)%w)=Some v)in V;rewrite word_mul_n2w,N.mul_comm in V;injection V as<-.
lazymatch type of Tail with evaluate(_,?st)=_=>set(pre:=st)in*end.
assert(Tp:Ya pre(strlit "t")tab)by(unfold pre,Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;exact T).
destruct(returned_decl _ _ _ _ _ _ _ Tail)as(v&last&R&End& ->).
rewrite(Ydv pre tab 8 _ Tp Ds S)in R;injection R as<-.
intros a High Apart.
lazymatch type of End with evaluate(_,?st)=_=>refine(Post st last tab heap ret Rt _ End a High Apart)end.
unfold Yf4T,Yx0,Ya,pre;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;repeat split;auto.
Qed.
  Lemma Yf4b {F}(s t:state 64 F)tab heap cap stride idx:code s=Yi ->Ya s(strlit "t")tab ->Yn s heap ->w2n heap<=w2n Yy ->w2n Yy<=w2n tab ->w2n tab+88<=dimword 64 ->Yao s tab 80(n2w cap) ->Yao s tab 8(n2w stride) ->Yao s tab 64 idx ->Yj8 cap stride ->Ykk cap stride ->evaluate(Yvb,s)=(None,t) ->Yao t tab 64 idx/\(forall cell,w2n Yy<=w2n cell -> (forall off,YHb off ->cell<>(tab+n2w off)%w) ->memory t cell=memory s cell).
Proof.
intros Code T Hp Lim Hi Rt(Dc&Cap) (Ds&Str) (Dn&Idx)Fit Large E.
destruct(YbM _ _ _ _ _ E Logic.I)as(vs&pc&ls&rt&ret&mid&Args&Look&Body&_& ->).
cbn[extra.OPT_MMAP eval]in Args;rewrite T in Args;injection Args as<-.
assert(Fn:FLOOKUP Yi(strlit "htab_grow")=Some([(strlit "t",One)],(Yh guestFn_htab_grow,One)))by(vm_compute;reflexivity).
unfold lookup_code in Look;rewrite Code in Look;rewrite Fn in Look.
destruct(_&&_)%bool in Look;[|discriminate Look].
injection Look as BP LS RT;subst pc ls rt.
lazymatch type of Body with evaluate(_,?st)=_=>set(en:=st)in Body end.
pose proof(Yf4a en mid tab heap cap stride ret Code eq_refl Hp Lim Rt Dc Cap Ds Str Fit Large Body)as Keep.
split;[split|exact Keep].
- change(memaddrs mid(tab+n2w 64)%w);rewrite(proj1(evaluate_invariants _ _ _ _ Body));exact Dn.
- change(memory mid(tab+n2w 64)%w=panSem.Word idx);rewrite Keep;[exact Idx|rewrite Yo by lia;lia|].
intros off O Eq;apply Ydy in Eq;unfold YHb in O;try lia;change(dimword 64)with 18446744073709551616;lia.
Qed.
Theorem Yf4c {F}(s t:state 64 F)tab heap cap stride next ret:code s=Yi ->Ya s(strlit "t")tab ->Ydt s tab(n2w 0)next cap stride ->Yn s heap ->w2n heap<=w2n Yy ->w2n Yy<=w2n tab ->w2n tab+88<=dimword 64 ->cap<dimword 64 ->Yj8 cap stride ->Ykk cap stride ->evaluate(Yh guestFn_htab_new_node,s)=(Some(panSem.Return ret),t) ->forall cell,w2n Yy<=w2n cell -> (forall off,(YHb off \/off=64) ->cell<>(tab+n2w off)%w) ->memory t cell=memory s cell.
Proof.
intros Code T Head Hp Lim Hi Rt Small Fit Large Run cell Above Apart.
assert(Dist:cell<>(tab+n2w 64)%w)by(apply Apart;right;reflexivity).
destruct(Head _ _(or_introl eq_refl))as(Df&F0).
destruct(Head _ _(or_intror(or_introl eq_refl)))as(Dn&Nv).
rewrite Yaba in Run;destruct(returned_decl _ _ _ _ _ _ _ Run)as(f&last&Read&Body& ->).
rewrite(Ydv _ _ _ _ T Df F0)in Read;injection Read as<-.
set(one:=set_var(strlit "f") (ValWord(n2w 0))s)in*.
assert(T1:Ya one(strlit "t")tab)by(apply Yat;[discriminate|exact T]).
assert(G:eval one YI8=Some(ValWord(n2w 0)))by(unfold one;cbn[YI8 eval set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity).
apply(YaZ5 _ _ _ _ _ _ G)in Body.
destruct(returned_decl _ _ _ _ _ _ _ Body)as(n&finish&Read&Tail& ->).
change(eval one(YeX 64)=Some n)in Read;rewrite(Ydv _ _ _ _ T1 Dn Nv)in Read;injection Read as<-.
set(two:=set_var(strlit "next") (ValWord next)one)in*.
assert(T2:Ya two(strlit "t")tab)by(apply Yat;[discriminate|exact T1]).
destruct(YdE _ _ _ _ _(fun a b r R=>QcE.YiI(If YA2 Yvb panLang.Skip)eq_refl a b _ R)Tail)as(u&Guard&End).
destruct(Head 80 _(or_intror(or_intror(or_introl eq_refl))))as(Dc&C).
destruct(Head 8 _(or_intror(or_intror(or_intror eq_refl))))as(Ds&S).
assert(Test:eval two YA2=Some(ValWord(if cap<?w2n next then n2w 1 else n2w 0))).
{ unfold YA2;cbn[eval];rewrite(Ydv two tab 80 _ T2 Dc C).
assert(I:Ya two(strlit "next")next)by apply YaT;rewrite I;cbn[ValWord word_cmp];rewrite word_lo_w2n,w2n_n2w,N.mod_small by exact Small.
destruct(cap<?w2n next);reflexivity. }
rewrite evaluate_eqn in Guard;cbn[evaluate_body]in Guard;rewrite Test in Guard.
destruct(N.ltb_spec cap(w2n next))as[Grow|No].
- change(evaluate(Yvb,two)=(None,u))in Guard.
destruct(Yf4b two u tab heap cap stride next Code T2 Hp Lim Hi Rt(conj Dc C) (conj Ds S) (conj Dn Nv)Fit Large Guard)as(Slot&Frame).
assert(Tu:Ya u(strlit "t")tab)by(unfold Ya;rewrite(proj1(YyN _ _ _ _ Guard));exact T2).
exact(eq_trans(YbjY u finish tab next ret Tu Slot End cell Dist)(Frame cell Above(fun off H=>Apart off(or_introl H)))).
- change(evaluate(panLang.Skip,two)=(None,u))in Guard;rewrite evaluate_eqn in Guard;injection Guard as<-.
exact(YbjY two finish tab next ret T2(conj Dn Nv)End cell Dist).
Qed.
  Theorem Yf4d {F}(s t:state 64 F)tab heap cap stride ret:code s=Yi ->Ya s(strlit "t")tab ->Yn s heap ->w2n heap<=w2n Yy ->w2n Yy<=w2n tab ->w2n tab+88<=dimword 64 ->memaddrs s(tab+n2w 80)%w ->Yj s tab 80=panSem.Word(n2w cap) ->memaddrs s(tab+n2w 8)%w ->Yj s tab 8=panSem.Word(n2w stride) ->Yj8 cap stride ->Ykk cap stride ->evaluate(Yh guestFn_htab_grow,s)=(Some(panSem.Return ret),t) ->exists ns,memory t(tab+n2w 40)%w=panSem.Word ns/\w2n heap<=w2n ns/\w2n ns+(2*cap+1)*32<=w2n Yy.
Proof.
intros Code T Hp Lim Hi Rt D C Ds S Fits Large E.
rewrite grow_shape in E;destruct(returned_decl _ _ _ _ _ _ _ E)as(old&z&R&Body& ->).
rewrite(Ydv _ _ _ _ T D C)in R;injection R as<-.
destruct(returned_decl _ _ _ _ _ _ _ Body)as(v&u&V&Tail& ->).
cbn[YaaR eval extra.OPT_MMAP set_var set_locals locals]in V;rewrite FLOOKUP_UPDATE in V.
change(Some(ValWord((n2w cap:word 64)*n2w 2)%w)=Some v)in V;rewrite word_mul_n2w,N.mul_comm in V;injection V as<-.
lazymatch type of Tail with evaluate(_,?st)=_=>set(pre:=st)in*end.
assert(Tp:Ya pre(strlit "t")tab)by(unfold pre,Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;exact T).
destruct(returned_decl _ _ _ _ _ _ _ Tail)as(v&last&R&End& ->).
rewrite(Ydv pre tab 8 _ Tp Ds S)in R;injection R as<-.
lazymatch type of End with evaluate(_,?st)=_=>set(e0:=st)in End end.
assert(E0:Yf4T e0 tab heap cap stride).
{ unfold Yf4T,Yx0,Ya,e0,pre;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;repeat split;auto. }
unfold YRq in End.
destruct(Yf4U(strlit "keys")32(Var Local(strlit "stride"))_ cap stride stride e0 _ tab heap ret ltac:(discriminate)ltac:(discriminate)ltac:(discriminate)ltac:(discriminate)ltac:(lia)(fun st H=>proj2 H)(Large stride(or_introl eq_refl))(Fits stride(or_introl eq_refl))Rt E0 End)as(n1&w1&f1&E1&_&_&S1&End1&R1).
destruct(Yf4U(strlit "nodes")40(Const(n2w 32))_ cap stride 32 w1 _ tab n1 ret ltac:(discriminate)ltac:(discriminate)ltac:(discriminate)ltac:(discriminate)ltac:(lia)(fun st H=>eq_refl)(Large 32(or_intror(or_introl eq_refl)))(Fits 32(or_intror(or_introl eq_refl)))Rt E1 End1)as(n2&w2&f2&E2&_&Slot&S2&End2&R2).
exists n1;split;[|split;[lia|]].
- change(memory last(tab+n2w 40)%w=panSem.Word n1);rewrite<-R1,<-R2.
assert(Hi40:w2n Yy<=w2n(tab+n2w 40)%w)by(rewrite Yo by lia;lia).
assert(Off:forall off,YHb off ->off<>40 ->(tab+n2w 40)%w<>(tab+n2w off)%w).
{ intros off O Ne Eq;apply Ydy in Eq;[lia|reflexivity|unfold YHb in O;change(dimword 64)with 18446744073709551616;lia]. }
destruct(Yf4U(strlit "order")48(Const(n2w 8))YaaQ cap stride 8 w2 f2 tab n2 ret ltac:(discriminate)ltac:(discriminate)ltac:(discriminate)ltac:(discriminate)ltac:(lia)(fun st H=>eq_refl)(Large 8(or_intror(or_intror eq_refl)))(Fits 8(or_intror(or_intror eq_refl)))Rt E2 End2)as(n3&w3&f3&E3&K3&_&_&End3&R3).
rewrite<-R3,(Yf4X w3 f3 tab n3 cap stride ret E3 End3);[rewrite K3;[exact Slot|exact Hi40|apply Off;unfold YHb;lia]|apply Off;unfold YHb;lia|apply Off;unfold YHb;lia].
- destruct E2 as(_&_&_&_&_&L2);lia.
Qed.
  Theorem Yf4e {F}(s t:state 64 F)tab heap cap stride ret:code s=Yi ->Ya s(strlit "t")tab ->Yn s heap ->w2n heap<=w2n Yy ->w2n Yy<=w2n tab ->w2n tab+88<=dimword 64 ->memaddrs s(tab+n2w 80)%w ->Yj s tab 80=panSem.Word(n2w cap) ->memaddrs s(tab+n2w 8)%w ->Yj s tab 8=panSem.Word(n2w stride) ->Yj8 cap stride ->Ykk cap stride ->evaluate(Yh guestFn_htab_grow,s)=(Some(panSem.Return ret),t) ->Yj t tab 80=panSem.Word(n2w(2*cap)) /\ (forall off,(off=0 \/off=8 \/off=24 \/off=56 \/off=64 \/off=72) ->Yj t tab off=Yj s tab off).
Proof.
intros Code T Hp Lim Hi Rt D C Ds S Fits Large E.
split.
2:{ intros off O;unfold Yj;apply(Yf4a s t tab heap cap stride ret Code T Hp Lim Rt D C Ds S Fits Large E).
- rewrite Yo by lia;lia.
- intros o G Eq;apply Ydy in Eq;unfold YHb in G;[lia|change(dimword 64)with 18446744073709551616;lia|change(dimword 64)with 18446744073709551616;lia]. }
rewrite grow_shape in E;destruct(returned_decl _ _ _ _ _ _ _ E)as(old&z&R&Body& ->).
rewrite(Ydv _ _ _ _ T D C)in R;injection R as<-.
destruct(returned_decl _ _ _ _ _ _ _ Body)as(v&u&V&Tail& ->).
cbn[YaaR eval extra.OPT_MMAP set_var set_locals locals]in V;rewrite FLOOKUP_UPDATE in V.
change(Some(ValWord((n2w cap:word 64)*n2w 2)%w)=Some v)in V;rewrite word_mul_n2w,N.mul_comm in V;injection V as<-.
lazymatch type of Tail with evaluate(_,?st)=_=>set(pre:=st)in*end.
assert(Tp:Ya pre(strlit "t")tab)by(unfold pre,Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;exact T).
destruct(returned_decl _ _ _ _ _ _ _ Tail)as(v&last&R&End& ->).
rewrite(Ydv pre tab 8 _ Tp Ds S)in R;injection R as<-.
lazymatch type of End with evaluate(_,?st)=_=>set(e0:=st)in End end.
assert(E0:Yf4T e0 tab heap cap stride).
{ unfold Yf4T,Yx0,Ya,e0,pre;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;repeat split;auto. }
unfold YRq in End.
destruct(Yf4U(strlit "keys")32(Var Local(strlit "stride"))_ cap stride stride e0 _ tab heap ret ltac:(discriminate)ltac:(discriminate)ltac:(discriminate)ltac:(discriminate)ltac:(lia)(fun st H=>proj2 H)(Large stride(or_introl eq_refl))(Fits stride(or_introl eq_refl))Rt E0 End)as(n1&w1&f1&E1&_&_&_&End1&R1).
destruct(Yf4U(strlit "nodes")40(Const(n2w 32))_ cap stride 32 w1 _ tab n1 ret ltac:(discriminate)ltac:(discriminate)ltac:(discriminate)ltac:(discriminate)ltac:(lia)(fun st H=>eq_refl)(Large 32(or_intror(or_introl eq_refl)))(Fits 32(or_intror(or_introl eq_refl)))Rt E1 End1)as(n2&w2&f2&E2&_&_&_&End2&R2).
destruct(Yf4U(strlit "order")48(Const(n2w 8))YaaQ cap stride 8 w2 f2 tab n2 ret ltac:(discriminate)ltac:(discriminate)ltac:(discriminate)ltac:(discriminate)ltac:(lia)(fun st H=>eq_refl)(Large 8(or_intror(or_intror eq_refl)))(Fits 8(or_intror(or_intror eq_refl)))Rt E2 End2)as(n3&w3&f3&E3&_&_&_&End3&R3).
unfold Yj;change(memory last(tab+n2w 80)%w=panSem.Word(n2w(2*cap)));rewrite<-R1,<-R2,<-R3.
exact(Yf4Y w3 f3 tab n3 cap stride ret E3 End3).
Qed.
Lemma Yf4f {F}(s t:state 64 F)tab heap cap stride next:code s=Yi ->Ya s(strlit "t")tab ->Yn s heap ->w2n heap<=w2n Yy ->w2n Yy<=w2n tab ->w2n tab+88<=dimword 64 ->Ydt s tab(n2w 0)next cap stride ->memaddrs s(tab+n2w 40)%w ->Yj8 cap stride ->Ykk cap stride ->evaluate(Yvb,s)=(None,t) ->Ya t(strlit "t")tab/\Ydt t tab(n2w 0)next(2*cap)stride/\ (exists ns,Yao t tab 40 ns/\w2n heap<=w2n ns/\w2n ns+(2*cap+1)*32<=w2n Yy) /\ (forall cell,w2n Yy<=w2n cell ->(forall off,YHb off ->cell<>(tab+n2w off)%w) ->memory t cell=memory s cell).
Proof.
intros Code T Hp Lim Hi Rt Head D40 Fit Large E.
destruct(Head 80 _(or_intror(or_intror(or_introl eq_refl))))as(Dc&C).
destruct(Head 8 _(or_intror(or_intror(or_intror eq_refl))))as(Ds&S).
destruct(YbM _ _ _ _ _ E Logic.I)as(vs&pc&ls&rt&ret&mid&Args&Look&Body&_& ->).
cbn[extra.OPT_MMAP eval]in Args;rewrite T in Args;injection Args as<-.
assert(Fn:FLOOKUP Yi(strlit "htab_grow")=Some([(strlit "t",One)],(Yh guestFn_htab_grow,One)))by(vm_compute;reflexivity).
unfold lookup_code in Look;rewrite Code in Look;rewrite Fn in Look.
destruct(_&&_)%bool in Look;[|discriminate Look].
injection Look as BP LS RT;subst pc ls rt.
lazymatch type of Body with evaluate(_,?st)=_=>set(en:=st)in Body end.
pose proof(proj1(evaluate_invariants _ _ _ _ Body))as Dom.
destruct(Yf4e en mid tab heap cap stride ret Code eq_refl Hp Lim Hi Rt Dc C Ds S Fit Large Body)as(Cap&Keep).
destruct(Yf4d en mid tab heap cap stride ret Code eq_refl Hp Lim Hi Rt Dc C Ds S Fit Large Body)as(ns&Ns&Lo&Up).
split;[unfold Ya;exact T|split;[|split;[exists ns;split;[split;[change(memaddrs mid(tab+n2w 40)%w);rewrite Dom;exact D40|exact Ns]|split;[exact Lo|exact Up]]|exact(Yf4a en mid tab heap cap stride ret Code eq_refl Hp Lim Rt Dc C Ds S Fit Large Body)]]].
- intros off w Case;change(memaddrs mid(tab+n2w off)%w/\Yj mid tab off=panSem.Word w);rewrite Dom.
destruct Case as[[= -> ->]|[[= -> ->]|[[= -> ->]|[= -> ->]]]].
+rewrite(Keep 72 ltac:(lia));exact(Head 72 _(or_introl eq_refl)).
+rewrite(Keep 64 ltac:(lia));exact(Head 64 _(or_intror(or_introl eq_refl))).
+exact(conj Dc Cap).
+rewrite(Keep 8 ltac:(lia));exact(conj Ds S).
Qed.
  Theorem Yf4g {F}(s t:state 64 F)tab heap cap stride next ret:code s=Yi ->Ya s(strlit "t")tab ->Ydt s tab(n2w 0)next cap stride ->memaddrs s(tab+n2w 40)%w ->Yn s heap ->w2n heap<=w2n Yy ->w2n Yy<=w2n tab ->w2n tab+88<=dimword 64 ->cap<dimword 64 ->cap<w2n next ->Yj8 cap stride ->Ykk cap stride ->evaluate(Yh guestFn_htab_new_node,s)=(Some(panSem.Return ret),t) ->ret=ValWord next/\Ydt t tab(n2w 0)(next+n2w 1)%w(2*cap)stride/\ (exists ns,Yao t tab 40 ns/\w2n heap<=w2n ns/\w2n ns+(2*cap+1)*32<=w2n Yy) /\ (forall cell,w2n Yy<=w2n cell ->(forall off,(YHb off \/off=64) ->cell<>(tab+n2w off)%w) ->memory t cell=memory s cell).
Proof.
intros Code T Head D40 Hp Lim Hi Rt Small Grow Fit Large Run.
destruct(Head _ _(or_introl eq_refl))as(Df&F0).
destruct(Head _ _(or_intror(or_introl eq_refl)))as(Dn&Nv).
rewrite Yaba in Run;destruct(returned_decl _ _ _ _ _ _ _ Run)as(f&last&Read&Body& ->).
rewrite(Ydv _ _ _ _ T Df F0)in Read;injection Read as<-.
set(one:=set_var(strlit "f") (ValWord(n2w 0))s)in*.
assert(T1:Ya one(strlit "t")tab)by(apply Yat;[discriminate|exact T]).
assert(G:eval one YI8=Some(ValWord(n2w 0)))by(unfold one;cbn[YI8 eval set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity).
apply(YaZ5 _ _ _ _ _ _ G)in Body.
destruct(returned_decl _ _ _ _ _ _ _ Body)as(n&finish&Read&Tail& ->).
change(eval one(YeX 64)=Some n)in Read;rewrite(Ydv _ _ _ _ T1 Dn Nv)in Read;injection Read as<-.
set(two:=set_var(strlit "next") (ValWord next)one)in*.
assert(T2:Ya two(strlit "t")tab)by(apply Yat;[discriminate|exact T1]).
destruct(YdE _ _ _ _ _(fun a b r R=>QcE.YiI(If YA2 Yvb panLang.Skip)eq_refl a b _ R)Tail)as(u&Guard&End).
destruct(Head 80 _(or_intror(or_intror(or_introl eq_refl))))as(Dc&C).
assert(Test:eval two YA2=Some(ValWord(n2w 1))).
{ unfold YA2;cbn[eval];rewrite(Ydv two tab 80 _ T2 Dc C).
assert(I:Ya two(strlit "next")next)by apply YaT;rewrite I;cbn[ValWord word_cmp];rewrite word_lo_w2n,w2n_n2w,N.mod_small by exact Small.
destruct(N.ltb_spec cap(w2n next));[reflexivity|lia]. }
rewrite evaluate_eqn in Guard;cbn[evaluate_body]in Guard;rewrite Test in Guard.
change(evaluate(Yvb,two)=(None,u))in Guard.
destruct(Yf4f two u tab heap cap stride next Code T2 Hp Lim Hi Rt Head D40 Fit Large Guard)as(Tu&Hu& (ns& (Du&Su) &Lo&Up) &Frame).
destruct(Yac1 u finish tab next(2*cap)stride ret Tu Hu End)as(Ret&Hf).
pose proof(YbjY u finish tab next ret Tu(Hu 64 _(or_intror(or_introl eq_refl)))End)as Fin.
split;[exact Ret|split;[exact Hf|split]].
- exists ns;split;[split|split;[exact Lo|exact Up]].
+change(memaddrs finish(tab+n2w 40)%w);rewrite(proj1(evaluate_invariants _ _ _ _ End));exact Du.
+change(memory finish(tab+n2w 40)%w=panSem.Word ns);rewrite Fin;[exact Su|].
intro Eq;apply Ydy in Eq;[discriminate|reflexivity|reflexivity].
- intros cell Above Apart.
change(memory finish cell=memory s cell);rewrite Fin by(apply Apart;right;reflexivity).
exact(Frame cell Above(fun off H=>Apart off(or_introl H))).
Qed.
  Theorem Yf4h {F}(s t:state 64 F)tab heap cap stride next bit ret:code s=Yi ->Ya s(strlit "t")tab ->Ya s(strlit "bit")bit ->Ydt s tab(n2w 0)next cap stride ->memaddrs s(tab+n2w 40)%w ->Yn s heap ->w2n heap<=w2n Yy ->w2n Yy<=w2n tab ->w2n tab+88<=dimword 64 ->cap<dimword 64 ->cap<w2n next ->w2n next<=2*cap ->Yj8 cap stride ->Ykk cap stride ->evaluate(Yh guestFn_htab_new_internal,s)=(Some(panSem.Return ret),t) ->ret=ValWord next/\(exists ns,Yao t tab 40 ns/\w2n ns+(2*cap+1)*32<=w2n Yy) /\ (forall cell,w2n Yy<=w2n cell ->YtY cell tab 88 ->memory t cell=memory s cell).
Proof.
intros Code T Bit Head D40 Hp Lim Hi Rt Small Grow Bound Fit Large Run.
change(evaluate(DecCall(strlit "n")One(strlit "htab_new_node")[Var Local(strlit "t")]Y5t,s)=(Some(panSem.Return ret),t))in Run.
destruct(Ybd _ _ _ _ _ _ _ _ Run)as(vs&pc&ls&sh&id&z&fin&A&L&Node&Tail& ->).
cbn[extra.OPT_MMAP eval]in A;rewrite T in A;injection A as<-.
assert(Fn:FLOOKUP Yi(strlit "htab_new_node")=Some([(strlit "t",One)],(Yh guestFn_htab_new_node,One)))by(vm_compute;reflexivity).
unfold lookup_code in L;rewrite Code,Fn in L;destruct(_&&_)%bool in L;[injection L as<- <- <-|discriminate L].
lazymatch type of Node with evaluate(_,?st)=_=>set(entry:=st)in*end.
lazymatch type of Tail with evaluate(_,?st)=_=>set(pre:=st)in*end.
destruct(Yf4g entry z tab heap cap stride next id Code eq_refl Head D40 Hp Lim Hi Rt Small Grow Fit Large Node)as(-> &_& (ns&Ns&_&Up) &Keep).
assert(Tp:Ya pre(strlit "t")tab)by(apply Yat;[discriminate|exact T]).
assert(Bp:Ya pre(strlit "bit")bit)by(apply Yat;[discriminate|exact Bit]).
assert(Nsp:Yao pre tab 40 ns)by exact Ns.
destruct(YbbW pre fin tab ns next bit ret Tp(YaT _ _ _)Bp Nsp Tail)as(Id&_&Writes).
assert(Rn:w2n ns+(2*cap+1)*32<=dimword 64)by(pose proof(w2n_lt Yy);lia).
assert(Out:forall cell,w2n Yy<=w2n cell ->~YWQ ns next cell).
{ intros cell High;apply(Yf3x cell ns next(2*cap)Bound Rn);right;lia. }
assert(Hi40:w2n Yy<=w2n(tab+n2w 40)%w)by(rewrite Yo by lia;lia).
split;[exact Id|split].
- exists ns;split;[split|exact Up].
+change(memaddrs fin(tab+n2w 40)%w);rewrite(proj1(evaluate_invariants _ _ _ _ Tail));exact(proj1 Ns).
+change(memory fin(tab+n2w 40)%w=panSem.Word ns);rewrite Writes,YVl by exact(Out _ Hi40);exact(proj2 Ns).
- intros cell High Apart;change(memory fin cell=memory s cell).
rewrite Writes,YVl by exact(Out _ High).
change(memory z cell=memory s cell);apply Keep;[exact High|].
intros off O;apply Yf3v;[unfold YHb in O;lia|exact Rt|exact Apart].
Qed.
  Theorem Yf4i {F}(s t:state 64 F)(tab heap ni nl n p bit a:word 64)cap stride ret:code s=Yi ->Ya s(strlit "t")tab ->Ya s(strlit "d")bit ->Ya s(strlit "nl")nl ->Ya s(strlit "n")n ->Ya s(strlit "p")p ->Ydt s tab(n2w 0)ni cap stride ->memaddrs s(tab+n2w 40)%w ->Yn s heap ->w2n heap<=w2n Yy ->w2n Yy<=w2n tab ->w2n tab+88<=dimword 64 ->cap<dimword 64 ->cap<w2n ni ->w2n ni<=2*cap ->w2n nl<=2*cap ->w2n n<=2*cap ->w2n p<=2*cap ->Yj8 cap stride ->Ykk cap stride ->evaluate(Ypm,s)=(Some(panSem.Return ret),t) ->w2n Yy<=w2n a ->YtY a tab 88 ->memory t a=memory s a.
Proof.
intros Code T Bit L N P Head D40 Hp Lim Hi Rt Small Grow BI BL BN BP Fit Large Run High Apart.
change Ypm with(DecCall(strlit "ni")One(strlit "htab_new_internal")[Var Local(strlit "t");Var Local(strlit "d")]Yvd)in Run.
destruct(Ybd _ _ _ _ _ _ _ _ Run)as(vs&pc&ls&sh&id&z&fin&Args&Look&Call&Tail& ->).
cbn[extra.OPT_MMAP eval]in Args;rewrite T,Bit in Args;injection Args as<-.
assert(Fn:FLOOKUP Yi(strlit "htab_new_internal")=Some([(strlit "t",One);(strlit "bit",One)],(Yh guestFn_htab_new_internal,One)))by(vm_compute;reflexivity).
unfold lookup_code in Look;rewrite Code,Fn in Look;destruct(_&&_)%bool in Look;[injection Look as<- <- <-|discriminate Look].
lazymatch type of Call with evaluate(_,?st)=_=>set(entry:=st)in*end.
destruct(Yf4h entry z tab heap cap stride ni bit id Code eq_refl eq_refl Head D40 Hp Lim Hi Rt Small Grow BI Fit Large Call)as(-> & (ns&Ns&Up) &Keep).
lazymatch type of Tail with evaluate(_,?st)=_=>set(pre:=st)in*end.
assert(Tp:Ya pre(strlit "t")tab)by(apply Yat;[discriminate|exact T]).
assert(Read:eval pre(YeX 40)=Some(ValWord ns))by exact(Ydv _ _ _ _ Tp(proj1 Ns)(proj2 Ns)).
assert(Rn:w2n ns+(2*cap+1)*32<=dimword 64)by(pose proof(w2n_lt Yy);lia).
assert(Room:Y8M tab ns ns ns 32(2*cap))by(unfold Y8M;repeat split;lia).
assert(Ap:YGh a tab ns ns ns 32(2*cap))by(unfold YGh,YtY;repeat split;[exact Apart|right;lia..]).
change(memory fin a=memory s a);transitivity(memory pre a).
- apply(Yf4N pre fin tab ns ns ns ni nl n p a 32(2*cap)ret Room Ap BI BL BN BP Tp Read(YaT _ _ _));try exact Tail;try(apply Yat;[discriminate|assumption]).
- exact(Keep a High Apart).
Qed.
  Theorem Yf4j {F}(s t:state 64 F)(tab keys nodes ord pos next n p bit heap a:word 64)size stride cap value ret:Y8M tab keys nodes ord stride cap ->YGh a tab keys nodes ord stride cap ->Ynt s tab keys nodes ord pos size stride cap ->Ydt s tab(n2w 0)next cap stride ->w2n next=cap ->w2n pos<cap ->1<=cap ->w2n n<=cap ->w2n p<=cap ->2*cap<dimword 64 ->Yn s heap ->w2n heap<=w2n Yy ->w2n Yy<=w2n tab ->Yj8 cap stride ->Ykk cap stride ->mapped s ->Ya s(strlit "t")tab ->Ya s(strlit "d")bit ->FLOOKUP(locals s)(strlit "value")=Some(Val value) ->Ya s(strlit "n")n ->Ya s(strlit "p")p ->evaluate(Ykg,s)=(Some(panSem.Return ret),t) ->w2n Yy<=w2n a ->memory t a=memory s a.
Proof.
intros Room Ap Lay Head Nx Ps Pos1 Bn Bp Small Hp Lim Hi Fit Large M T Bit V N P Run High.
change Ykg with(DecCall(strlit "nl")One(strlit "htab_new_leaf")[Var Local(strlit "t");Var Local(strlit "key");Var Local(strlit "value")]Ypm)in Run.
destruct(Ybd _ _ _ _ _ _ _ _ Run)as(vs&pc&ls&sh&id&z&fin&Args&Look&Call&Tail& ->).
cbn[extra.OPT_MMAP eval]in Args;rewrite T,V in Args;destruct(FLOOKUP(locals s)(strlit "key"));[injection Args as<-|discriminate Args].
assert(Fn:FLOOKUP Yi(strlit "htab_new_leaf")=Some([(strlit "t",One);(strlit "key",One);(strlit "value",One)],(Yh guestFn_htab_new_leaf,One)))by(vm_compute;reflexivity).
unfold lookup_code in Look;rewrite(proj1 M),Fn in Look;destruct(_&&_)%bool in Look;[injection Look as<- <- <-|discriminate Look].
lazymatch type of Call with evaluate(_,?st)=_=>set(entry:=st)in*end.
assert(B:w2n next<=cap)by lia.
destruct(YeU1 entry z tab next size stride keys nodes ord pos cap value id M eq_refl eq_refl Head B Ps Lay Call)as(_&_& -> &Gz&Next&Layout).
lazymatch type of Tail with evaluate(_,?st)=_=>set(pre:=st)in*end.
assert(Ni:w2n(next+n2w 1)%w=w2n next+1).
{ rewrite<-(n2w_w2n next)at 1;rewrite word_add_n2w,w2n_n2w,N.mod_small;[reflexivity|lia]. }
pose proof Layout as(_&_&_&_&_&_&_&_&_&Ns&_).
destruct Room as(Rt&Rk&Rn&Ro);destruct Ap as(St&Sk&Sn&So).
change(memory fin a=memory s a);transitivity(memory pre a).
- apply(Yf4i pre fin tab heap(next+n2w 1)%w next n p bit a cap stride ret);try exact Tail;try exact High;try exact St;try exact Rt;try exact Fit;try exact Large;try exact Hi;try exact Lim;try(rewrite Ni;lia);try lia;try apply YaT;try(apply Yat;[discriminate|assumption]).
+exact(eq_trans(evaluate_code_invariant _ _ _ _ Call)(proj1 M)).
+exact Next.
+exact(proj1 Ns).
+unfold Yn;change(FLOOKUP(globals z)(strlit "heap_ptr")=Some(ValWord heap));rewrite Gz;exact Hp.
- exact(Yf3z entry z tab next keys nodes ord pos a size stride cap value _ M eq_refl eq_refl Head B Ps Lay Call(conj Rt(conj Rk(conj Rn Ro)))(conj St(conj Sk(conj Sn So)))).
Qed.
Lemma Yf4k {F}(s t:state 64 F)(tab keys nodes ord pos next root bits d bit heap a:word 64)live tag size stride cap value ret:Y8M tab keys nodes ord stride cap ->YGh a tab keys nodes ord stride cap ->Ynt s tab keys nodes ord pos size stride cap ->Ydt s tab(n2w 0)next cap stride ->w2n next=cap ->w2n pos<cap ->1<=cap ->2*cap<dimword 64 ->Yn s heap ->w2n heap<=w2n Yy ->w2n Yy<=w2n tab ->Yj8 cap stride ->Ykk cap stride ->YqP s nodes bits live tag ->live root ->(forall i,live i ->w2n i<=cap) ->w2n d<=w2n bits ->eval s(YxP 40)=Some(ValWord nodes) ->eval s(YxP 56)=Some(ValWord root) ->mapped s ->Ya s(strlit "t")tab ->Ya s(strlit "d")d ->FLOOKUP(locals s)(strlit "value")=Some(Val value) ->evaluate(YFY Ykg,s)=(Some(panSem.Return ret),t) ->w2n Yy<=w2n a ->memory t a=memory s a.
Proof.
intros Room Ap Lay Head Nx Ps Pos1 Small Hp Lim Hi Fit Large O Live B Cut Nodes Root M T D V Run High.
destruct(Yf4M s t Ykg nodes root bits live tag d ret O Live D Cut Nodes Root Run)as(u&fin& (i&p&I&Li&P&Lp) &Fr&Keep&Tail&End).
change(memory(Yl t)a=memory(Yl s)a);rewrite<-End,<-Fr.
assert(Mu:mapped u)by(change(mapped(Yl u));rewrite Fr;exact M).
assert(Layu:Ynt u tab keys nodes ord pos size stride cap)by(change(Ynt(Yl u)tab keys nodes ord pos size stride cap);rewrite Fr;exact Lay).
assert(Headu:Ydt u tab(n2w 0)next cap stride)by(change(Ydt(Yl u)tab(n2w 0)next cap stride);rewrite Fr;exact Head).
assert(Bp:w2n p<=cap)by(destruct Lp as[->|L];[change(0<=cap);lia|exact(B p L)]).
assert(Hpu:Yn u heap)by(unfold Yn;change(FLOOKUP(globals(Yl u))(strlit "heap_ptr")=Some(ValWord heap));rewrite Fr;exact Hp).
refine(Yf4j u fin tab keys nodes ord pos next i p d heap a size stride cap value ret Room Ap Layu Headu Nx Ps Pos1(B i Li)Bp Small Hpu Lim Hi Fit Large Mu _ _ _ I P Tail High).
- unfold Ya;rewrite Keep;[exact T|vm_compute;reflexivity|discriminate|discriminate|discriminate].
- unfold Ya;rewrite Keep;[exact D|vm_compute;reflexivity|discriminate|discriminate|discriminate].
- rewrite Keep;[exact V|vm_compute;reflexivity|discriminate|discriminate|discriminate].
Qed.
Theorem Yf4l {F}(s t:state 64 F)(tab keys nodes ord pos next root leaf b ka heap a:word 64)live tag size stride cap value ret:Y8M tab keys nodes ord stride cap ->YGh a tab keys nodes ord stride cap ->Ynt s tab keys nodes ord pos size stride cap ->Ydt s tab(n2w 0)next cap stride ->w2n next<=cap ->w2n pos<cap ->1<=cap ->2*cap<dimword 64 ->size*8<dimword 64 ->Yn s heap ->w2n heap<=w2n Yy ->w2n Yy<=w2n tab ->Yj8 cap stride ->Ykk cap stride ->w2n Yy<=w2n a ->YqP s nodes(n2w size*n2w 8)%w live tag ->live root ->(forall i,live i ->w2n i<=cap) ->Yao s tab 40 nodes ->Yao s tab 56 root ->mapped s ->Ya s(strlit "t")tab ->Ya s(strlit "key")b ->eval s Ypd=Some(ValWord ka) ->Ya s(strlit "klen")(n2w size) ->(size=20 \/size=52) ->Ya s(strlit "leaf")leaf ->w2n leaf<=cap ->FLOOKUP(locals s)(strlit "value")=Some(Val value) ->evaluate(Yr0,s)=(Some(panSem.Return ret),t) ->memory t a=memory s a.
Proof.
intros Room Ap Lay Head Nx Ps Pos1 Small Bsz Hp Lim Hi Fit Large High O Live B Ns Rs M T K A Len Width L Bl V Run.
destruct(Yf4R s t tab keys nodes ord pos next root leaf b ka a live tag size stride cap value ret Room Ap Lay Head ltac:(lia)Bsz O Live B Ns Rs M T K A Len Width L Bl V Run)as[Kept|(No&f&g&d&fin&Dsm&New&Frame)];[exact Kept|].
assert(Eqc:w2n next=cap)by lia.
change(memory(Yl t)a=memory s a);rewrite Frame;change(memory fin a=memory s a).
lazymatch type of New with evaluate(_,?st)=_=>set(pre:=st)in New end.
assert(Fp:Yl pre=Yl s)by reflexivity.
assert(Tp:Ya pre(strlit "t")tab)by(unfold pre,Ya;cbn[set_clock set_var set_locals locals];rewrite !FLOOKUP_UPDATE;exact T).
assert(Mp:mapped pre)by exact M.
assert(Lay':Ynt pre tab keys nodes ord pos size stride cap)by(change(Ynt(Yl pre)tab keys nodes ord pos size stride cap);rewrite Fp;exact Lay).
assert(Head':Ydt pre tab(n2w 0)next cap stride)by(change(Ydt(Yl pre)tab(n2w 0)next cap stride);rewrite Fp;exact Head).
assert(O':YqP pre nodes(n2w size*n2w 8)%w live tag)by(change(YqP(Yl pre)nodes(n2w size*n2w 8)%w live tag);rewrite Fp;exact O).
assert(Hpp:Yn pre heap)by exact Hp.
assert(Bits:w2n(n2w size*n2w 8:word 64)=size*8)by(rewrite word_mul_n2w,w2n_n2w,N.mod_small;[reflexivity|exact Bsz]).
change(memory fin a=memory pre a).
refine(Yf4k pre fin tab keys nodes ord pos next root(n2w size*n2w 8)%w d d heap a live tag size stride cap value ret Room Ap Lay' Head' Eqc Ps Pos1 Small Hpp Lim Hi Fit Large O' Live B ltac:(rewrite Bits;lia)(Ydv _ _ _ _ Tp(proj1 Ns)(proj2 Ns)) (Ydv _ _ _ _ Tp(proj1 Rs)(proj2 Rs))Mp Tp _ _ New High).
+unfold pre,Ya;cbn[set_clock set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity.
+unfold pre;cbn[set_clock set_var set_locals locals];rewrite !FLOOKUP_UPDATE;exact V.
Qed.
Theorem Yf4m {F}(s t:state 64 F)(tab keys nodes ord pos next root b heap a:word 64)live tag size stride cap value ret:Y8M tab keys nodes ord stride cap ->YGh a tab keys nodes ord stride cap ->Ynt s tab keys nodes ord pos size stride cap ->Ydt s tab(n2w 0)next cap stride ->w2n next<=cap ->w2n pos<cap ->1<=cap ->2*cap<dimword 64 ->size*8<dimword 64 ->(size=20 \/size=52) ->Yn s heap ->w2n heap<=w2n Yy ->w2n Yy<=w2n tab ->Yj8 cap stride ->Ykk cap stride ->w2n Yy<=w2n a ->YqP s nodes(n2w size*n2w 8)%w live tag ->live root ->(forall i,live i ->w2n i<=cap) ->(forall i,live i ->i<>n2w 0) ->Yao s tab 56 root ->mapped s ->Ya s(strlit "t")tab ->Ya s(strlit "key")b ->FLOOKUP(locals s)(strlit "value")=Some(Val value) ->evaluate(Yh guestFn_htab_set,s)=(Some(panSem.Return ret),t) ->memory t a=memory s a.
Proof.
intros Room Ap Lay Head Nx Ps Pos1 Small Bsz Width Hp Lim Hi Fit Large High O Live B NZ Rs M T K V Run.
pose proof Lay as(_&_&_&_&_&_&Len&Str&Ks&Ns&_).
destruct(returned_decl _ _ _ _ _ _ _ Run)as(len&last1&Read&R1& ->).
change(eval s(YeX 0)=Some len)in Read;rewrite(Ydv _ _ _ _ T(proj1 Len) (proj2 Len))in Read;injection Read as<-.
destruct(returned_decl _ _ _ _ _ _ _ R1)as(str&last2&ReadS&R2& ->).
assert(T1:Ya(set_var(strlit "klen")(ValWord(n2w size))s)(strlit "t")tab)by(apply Yat;[discriminate|exact T]).
change(eval(set_var(strlit "klen")(ValWord(n2w size))s)(YeX 8)=Some str)in ReadS.
rewrite(Ydv _ _ _ _ T1(proj1 Str)(proj2 Str))in ReadS;injection ReadS as<-.
lazymatch type of R2 with evaluate(_,?st)=_=>set(before:=st)in*end.
assert(Tb:Ya before(strlit "t")tab)by(unfold before,Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;exact T).
destruct(Ybd _ _ _ _ _ _ _ _ R2)as(vs&bd&ls&rt&val&z&u&A&L&Call&Tail& ->);clear Run R1 R2.
cbn[extra.OPT_MMAP eval]in A;rewrite Tb in A;destruct(FLOOKUP(locals before)(strlit "key"))eqn:Kb;[injection A as<-|discriminate A].
assert(Fn:FLOOKUP Yi(strlit "htab_find_leaf")=Some([(strlit "t",One);(strlit "key",One)],(Yh guestFn_htab_find_leaf,One)))by(vm_compute;reflexivity).
unfold lookup_code in L;change(code before)with(code s)in L;rewrite(proj1 M),Fn in L;destruct(_&&_)%bool in L;[|discriminate L].
injection L as Bd LS RT;subst bd ls rt.
lazymatch type of Call with evaluate(_,?st)=_=>set(entry:=st)in*end.
destruct(Yf4K entry z tab(n2w size)nodes root live tag val eq_refl Len Ns Rs O Live Call)as(leaf& -> &Valid&_).
pose proof(YzD entry z _(proj1 M)Call)as Frame.
destruct(returned_decl _ _ _ _ _ _ _ Tail)as(keyptr&last&KR&End& ->).
lazymatch type of KR with eval ?q _=_=>set(lookup_end:=q)in*end.
assert(Tl:Ya lookup_end(strlit "t")tab)by(unfold lookup_end,before,Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;exact T).
assert(KSlot:Yao lookup_end tab 32 keys)by(change(Yao(Yl z)tab 32 keys);rewrite Frame;exact Ks).
change(eval lookup_end(YeX 32)=Some keyptr)in KR;rewrite(Ydv _ _ _ _ Tl(proj1 KSlot)(proj2 KSlot))in KR;injection KR as<-.
lazymatch type of End with evaluate(_,?st)=_=>set(st0:=st)in*end.
assert(F0:Yl st0=Yl s)by exact Frame.
assert(Lf:Ya st0(strlit "leaf")leaf)by(unfold st0,lookup_end,Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;reflexivity).
change(evaluate(Seq(If Ynf Ysx panLang.Skip)Yr0,st0)=(Some(panSem.Return ret),last))in End.
rewrite evaluate_eqn in End;cbn[evaluate_body]in End;rewrite fix_clock_evaluate,(evaluate_eqn(If _ _ _))in End;cbn[evaluate_body Ynf eval]in End;rewrite Lf in End.
cbn[ValWord asm.word_cmp]in End.
destruct(bool_decide(leaf=n2w 0))eqn:Z in End.
{ apply bool_decide_spec in Z;exfalso;exact(NZ leaf Valid Z). }
cbn in End;rewrite evaluate_eqn in End;cbn[evaluate_body]in End.
change(evaluate(Yr0,st0)=(Some(panSem.Return ret),last))in End.
assert(Same:memory st0 a=memory s a)by(change(memory(Yl st0)a=memory(Yl s)a);rewrite F0;reflexivity).
change(memory last a=memory s a);rewrite<-Same.
assert(Hpst:Yn st0 heap)by(unfold Yn;change(FLOOKUP(globals(Yl st0))(strlit "heap_ptr")=Some(ValWord heap));rewrite F0;exact Hp).
assert(Adr:eval st0 Ypd=Some(ValWord(keys+leaf*n2w stride)%w)).
{ unfold Ypd,st0,lookup_end,before;cbn[eval extra.OPT_MMAP set_var set_locals locals];rewrite !FLOOKUP_UPDATE.
change(Some(ValWord(keys+(leaf*n2w stride+n2w 0))%w)=Some(ValWord(keys+leaf*n2w stride)%w));rewrite(proj1 WORD_ADD_0);reflexivity. }
assert(Mst:mapped st0)by(change(mapped(Yl st0));rewrite F0;exact M).
refine(Yf4l st0 last tab keys nodes ord pos next root leaf b(keys+leaf*n2w stride)%w heap a live tag size stride cap value ret Room Ap ltac:(change(Ynt(Yl st0)tab keys nodes ord pos size stride cap);rewrite F0;exact Lay)ltac:(change(Ydt(Yl st0)tab(n2w 0)next cap stride);rewrite F0;exact Head)Nx Ps Pos1 Small Bsz Hpst Lim Hi Fit Large High ltac:(change(YqP(Yl st0)nodes(n2w size*n2w 8)%w live tag);rewrite F0;exact O)Live B ltac:(change(Yao(Yl st0)tab 40 nodes);rewrite F0;exact Ns)ltac:(change(Yao(Yl st0)tab 56 root);rewrite F0;exact Rs)Mst _ _ Adr _ Width Lf(B leaf Valid)_ End).
- unfold st0,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact Tl.
- unfold st0,lookup_end,before,Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;exact K.
- unfold st0,lookup_end,before,Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;reflexivity.
- unfold st0,lookup_end,before;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;exact V.
Qed.
End QbA3.
Module Q2b.
Import mlstring.
Import asm.
Import panLang.
Import panSem panProps.
Import finite_map.
Import words.
Import lemmas.
Import string.
Import Base Classical.
Import Ast.
Import Qax QQ Qib QZ QhS Qa1 Qr7 QaZ Qao Qbb QT QN QeU Qbc QhR QaAq QaAp QaAr QQA QbA1 QyN Qaa Qa6 Qb9r Qayq QXj Qar QeL QDi Qem QaAZ QaAU QSu QAK QB7 QaK Qayr QaBr QQd QaC4 QNL Qab QrI QxM Qdg QaH Qam QU.
Open Scope N_scope.
Local Opaque evaluate Yi.
  Lemma Yf4n(nodes i j:word 64)cap x y:w2n nodes+(cap+1)*32<=dimword 64 ->w2n i<=cap ->w2n j<=cap ->x<32 ->y<32 ->YbZ nodes i(n2w x)=YbZ nodes j(n2w y) ->i=j/\x=y.
Proof.
intros Room I J X Y E;apply(f_equal w2n)in E.
assert(Small:forall off,off<32 ->w2n(n2w off:word 64)=off)by(intros off Bound;rewrite w2n_n2w,N.mod_small;[reflexivity|change(off<18446744073709551616);lia]).
rewrite(Yr4 nodes i(n2w x)cap),(Yr4 nodes j(n2w y)cap)in E;try rewrite Small by assumption;try lia.
rewrite !Small in E by assumption;assert(A:w2n i=w2n j)by lia;split;[rewrite<-(n2w_w2n i),<-(n2w_w2n j),A;reflexivity|lia].
Qed.
Lemma Yf4o path(m:word 64->word_lab 64)c:replay_links path m c=m c \/exists w,replay_links path m c=panSem.Word w/\List.In(c,w)path.
Proof.
revert m;induction path as[|(dst,w)tl IH];intros m;cbn[replay_links];[left;reflexivity|].
destruct(IH(YbXW dst w m))as[E|(v&E&In)];[|right;exists v;split;[exact E|right;exact In]].
rewrite E;unfold YbXW;destruct(decide(c=dst))as[->|_];[right;exists w;split;[reflexivity|left;reflexivity]|left;reflexivity].
Qed.
Ltac refute_field NoAlias Hdr:=match goal with|E:YbZ ?nodes ?a(n2w ?x)=YbZ ?nodes ?b(n2w ?y) |- _=>exact(NoAlias a b x y ltac:(assumption)ltac:(assumption)ltac:(lia)ltac:(lia)ltac:(first[right;lia|left;congruence|left;let Q:=fresh in intro Q;rewrite Q in*;contradiction])E) |E:(?tab+n2w 56)%w=YbZ ?nodes ?b(n2w ?y) |- _=>exact(Hdr b y ltac:(assumption)ltac:(lia)E)end.
Theorem Yf4p {F}(s t:state 64 F)tab nodes cap ni nl n p d bits live tag ret:Yv1 tab nodes cap ->w2n ni<=cap ->w2n nl<=cap ->w2n n<=cap ->w2n p<=cap ->ni<>nl ->ni<>n ->nl<>n ->ni<>p ->~live ni ->~live nl ->live n ->(forall i,live i ->w2n i<=cap) ->d<>bits ->w2n d<=w2n bits ->YqP s nodes bits live tag ->Ylx s nodes ni 24 d ->Ylx s nodes nl 24 bits ->memaddrs s(YbZ nodes ni(n2w 8)) ->memaddrs s(YbZ nodes ni(n2w 16)) ->Ya s(strlit "t")tab ->eval s(YeX 40)=Some(ValWord nodes) ->Ya s(strlit "ni")ni ->Ya s(strlit "nl")nl ->Ya s(strlit "n")n ->Ya s(strlit "p")p ->evaluate(Yvd,s)=(Some(panSem.Return ret),t) ->YqP t nodes bits(YkP live ni nl)(Yl3 tag ni nl d bits).
Proof.
intros Sep BI BL BN BP D1 D2 D3 D4 Fi Fl Ln Bound Dn Dw O Vi Vl Mi8 Mi16 T R I L S P Run.
pose proof(proj1(evaluate_invariants _ _ _ _ Run))as Dom.
destruct(YbXi _ _ _ _ _ _ _ _ _ T R I L S P Run)as(lo&hi&dst&Pair&Target&Mem).
pose proof Sep as(Rt&Rn&HS).
assert(NoAlias:forall i j x y,w2n i<=cap ->w2n j<=cap ->x<32 ->y<32 ->(i<>j \/x<>y) ->YbZ nodes i(n2w x)<>YbZ nodes j(n2w y)).
{ intros i j x y Bi Bj Bx By Diff Eq;destruct(Yf4n nodes i j cap x y Rn Bi Bj Bx By Eq);tauto. }
assert(Hdr:forall i x,w2n i<=cap ->x<32 ->(tab+n2w 56)%w<>YbZ nodes i(n2w x)).
{ intros i x B X;apply(Yz2 tab nodes cap i(n2w x)56 Sep B);[rewrite w2n_n2w,N.mod_small;[exact X|change(x<18446744073709551616);lia]|lia]. }
assert(Cell:forall c,memory t c=memory s c \/exists w,memory t c=panSem.Word w/\List.In(c,w) [(YbZ nodes ni(n2w 0),p);(YbZ nodes nl(n2w 0),ni);(YbZ nodes n(n2w 0),ni); (YbZ nodes ni(n2w 8),lo);(YbZ nodes ni(n2w 16),hi);(dst,ni)])by(intros c;rewrite Mem;apply Yf4o).
assert(LoHi:(lo=nl \/lo=n) /\(hi=nl \/hi=n))by(destruct Pair as[(-> & ->)|(-> & ->)];auto).
assert(Keep24:forall j,w2n j<=cap ->j<>p \/True ->memory t(YbZ nodes j(n2w 24))=memory s(YbZ nodes j(n2w 24))).
{ intros j Bj _;destruct(Cell(YbZ nodes j(n2w 24)))as[E|(w&_&In)];[exact E|exfalso].
cbn[List.In]in In;repeat destruct In as[E|In];try contradiction;apply(f_equal fst)in E;cbn[fst]in E;destruct Target as[->|[->| ->]];refute_field NoAlias Hdr. }
assert(Ni8:memory t(YbZ nodes ni(n2w 8))=panSem.Word lo/\memory t(YbZ nodes ni(n2w 16))=panSem.Word hi).
{ rewrite Mem;cbn[replay_links];unfold YbXW.
destruct Target as[->|[->| ->]];split;repeat match goal with|-context[if decide(?a= ?b)then _ else _]=>first[constr_eq a b;destruct(decide(a=b));[|contradiction] |let D:=fresh in assert(D:a<>b)by(intro;refute_field NoAlias Hdr||(symmetry in H;refute_field NoAlias Hdr));destruct(decide(a=b));[contradiction|clear D]]end;reflexivity. }
intros i Live;unfold Yl3.
destruct(decide(i=ni))as[->|Nni];[|destruct(decide(i=nl))as[->|Nnl]].
- split;[split;[unfold YfR;rewrite Keep24 by auto;exact(proj1 Vi)|rewrite Dom;exact(proj2 Vi)]|split;[exact Dw|intros _]].
exists lo,hi;split;[split;[exact(proj1 Ni8)|rewrite Dom;exact Mi8]|split;[split;[exact(proj2 Ni8)|rewrite Dom;exact Mi16]|]].
unfold YkP;destruct LoHi as[[-> | ->][-> | ->]];split;auto.
- split;[split;[unfold YfR;rewrite Keep24 by auto;exact(proj1 Vl)|rewrite Dom;exact(proj2 Vl)]|split;[lia|intros Ne;contradiction]].
- destruct Live as[Lv|[E|E]];[|contradiction|contradiction].
assert(Bi:w2n i<=cap)by exact(Bound i Lv).
destruct(O i Lv)as(Vt&W&Edges).
split;[split;[unfold YfR;rewrite Keep24 by auto;exact(proj1 Vt)|rewrite Dom;exact(proj2 Vt)]|split;[exact W|intros Ne]].
destruct(Edges Ne)as(l&h&Vl8&Vh16&Ll&Lh).
assert(Child:forall k c,(k=8 \/k=16) ->YfR s nodes i k c ->YfR t nodes i k c \/YfR t nodes i k ni).
{ intros k c K Old;unfold YfR in*;destruct(Cell(YbZ nodes i(n2w k)))as[E|(w&E&In)];[left;rewrite E;exact Old|right;rewrite E].
cbn[List.In]in In;repeat destruct In as[Eq|In];try contradiction;pose proof(f_equal snd Eq)as Ev;apply(f_equal fst)in Eq;cbn[fst snd]in Eq,Ev;subst w;try reflexivity;exfalso;destruct K as[->| ->];destruct Target as[->|[->| ->]];try refute_field NoAlias Hdr. }
destruct(Child 8 l(or_introl eq_refl)(proj1 Vl8))as[C8|C8];destruct(Child 16 h(or_intror eq_refl)(proj1 Vh16))as[C16|C16]; [exists l,h|exists l,ni|exists ni,h|exists ni,ni]; (split;[split;[assumption|rewrite Dom;exact(proj2 Vl8)]|split;[split;[assumption|rewrite Dom;exact(proj2 Vh16)]|]]);unfold YkP;auto.
Qed.
Lemma Yf4q {F}(s t:state 64 F)nodes bits live tag:memaddrs t=memaddrs s -> (forall j k,live j ->(k=8 \/k=16 \/k=24) ->memory t(YbZ nodes j(n2w k))=memory s(YbZ nodes j(n2w k))) ->YqP s nodes bits live tag ->YqP t nodes bits live tag.
Proof.
intros Dom Keep O i L;destruct(O i L)as((V&M) &W&E).
split;[split;[unfold YfR;rewrite Keep by auto;exact V|rewrite Dom;exact M]|split;[exact W|intros Ne]].
destruct(E Ne)as(l&h& (Vl&Ml) & (Vh&Mh) &Ll&Lh);exists l,h.
split;[split;[unfold YfR;rewrite Keep by auto;exact Vl|rewrite Dom;exact Ml]|split;[split;[unfold YfR;rewrite Keep by auto;exact Vh|rewrite Dom;exact Mh]|auto]].
Qed.
  Lemma Yf4r {F}(s t:state 64 F)tab next size stride keys nodes order pos cap value ret bits live tag:mapped s ->Ya s(strlit "t")tab ->FLOOKUP(locals s)(strlit "value")=Some(Val value) ->Ydt s tab(n2w 0)next cap stride ->w2n next<=cap ->w2n pos<cap ->Ynt s tab keys nodes order pos size stride cap ->YU keys((cap+1)*stride)nodes((cap+1)*32) -> (forall i,live i ->w2n i<=cap/\i<>next) ->YqP s nodes bits live tag ->evaluate(Yh guestFn_htab_new_leaf,s)=(Some(panSem.Return ret),t) ->YqP t nodes bits live tag.
Proof.
intros M T V Head B P Lay KN Live O Run.
pose proof Lay as(Dist&_&Pos&Width&_&Rk&_).
pose proof Dist as(Rt&Rn&Ro&_).
apply(Yf4q s t);[exact(proj1(evaluate_invariants _ _ _ _ Run))| |exact O].
intros j k Lj K;destruct(Live j Lj)as(Bj&Nj).
assert(Kb:k<32)by lia.
assert(Fw:w2n(YbZ nodes j(n2w k))=w2n nodes+w2n j*32+k).
{ rewrite(Yr4 nodes j(n2w k)cap Rn Bj);[rewrite w2n_n2w,N.mod_small;[reflexivity|change(k<18446744073709551616);lia]|rewrite w2n_n2w,N.mod_small;[exact Kb|change(k<18446744073709551616);lia]]. }
destruct(YeTu tab nodes order cap j pos Dist Bj ltac:(lia))as(Hd&_&Od).
assert(Kw:w2n(n2w k:word 64)<32)by(rewrite w2n_n2w,N.mod_small;[exact Kb|change(k<18446744073709551616);lia]).
apply(Yf3l s t tab next size stride keys nodes order pos cap value ret M T V Head B P Lay Run).
- assert(Nm:w2n next*stride<=cap*stride)by(apply N.mul_le_mono_r;exact B).
unfold YU in KN;destruct KN as[KN|KN];[right|left];nia.
- intros(off&In&Eq);destruct(Yf4n nodes j next cap k off Rn Bj B Kb ltac:(cbn in In;lia)Eq)as(Ej&_);exact(Nj Ej).
- exact(Od _ Kw).
- intro Eq;exact(Hd 24 _ ltac:(lia)Kw(eq_sym Eq)).
- intro Eq;exact(Hd 64 _ ltac:(lia)Kw(eq_sym Eq)).
Qed.
  Lemma Yf4s {F}(s t:state 64 F)(tab nodes next cw bit:word 64)cap ret bits live tag:code s=Yi ->Ya s(strlit "t")tab ->Ya s(strlit "bit")bit ->YE2 s tab next cw ->w2n next<=w2n cw ->Yao s tab 40 nodes ->Yv1 tab nodes cap ->w2n next<=cap ->(forall i,live i ->w2n i<=cap/\i<>next) ->memaddrs s(YbZ nodes next(n2w 24)) ->YqP s nodes bits live tag ->evaluate(Yh guestFn_htab_new_internal,s)=(Some(panSem.Return ret),t) ->ret=ValWord next/\YqP t nodes bits live tag/\Ylx t nodes next 24 bit.
Proof.
intros C T Bit Head B Ns Sep Bn Live M24 O Run.
pose proof(proj1(evaluate_invariants _ _ _ _ Run))as Dom.
destruct(YbWa s t tab nodes next cw bit ret C T Bit Head B Ns Run)as(Ret&Words).
pose proof Sep as(Rt&Rn&_).
split;[exact Ret|split].
- apply(Yf4q s t);[exact Dom| |exact O].
intros j k Lj K;destruct(Live j Lj)as(Bj&Nj).
assert(Kb:k<32)by lia.
rewrite Words,YVl.
+destruct(decide _)as[E|_];[exfalso|reflexivity].
apply(Yz2 tab nodes cap j(n2w k)64 Sep Bj);[rewrite w2n_n2w,N.mod_small;[exact Kb|change(k<18446744073709551616);lia]|lia|symmetry;exact E].
+intros(off&In&Eq);destruct(Yf4n nodes j next cap k off Rn Bj Bn Kb ltac:(cbn in In;lia)Eq)as(Ej&_);exact(Nj Ej).
- split;[unfold YfR;rewrite Words;unfold initialized_word,YbW0|rewrite Dom;exact M24].
destruct(decide(_=YbZ nodes next(n2w 24)))as[_|Ne];[reflexivity|contradiction].
Qed.
Lemma Yf4t {F}(s t:state 64 F)tab nodes cap ni nl n p ret:Yv1 tab nodes cap ->w2n ni<=cap ->w2n nl<=cap ->w2n n<=cap ->w2n p<=cap ->Ya s(strlit "t")tab ->eval s(YeX 40)=Some(ValWord nodes) ->Ya s(strlit "ni")ni ->Ya s(strlit "nl")nl ->Ya s(strlit "n")n ->Ya s(strlit "p")p ->evaluate(Yvd,s)=(Some(panSem.Return ret),t) ->memaddrs t=memaddrs s/\(forall off,off<88 ->off<>56 ->memory t(tab+n2w off)%w=memory s(tab+n2w off)%w) /\ (memory t(tab+n2w 56)%w=memory s(tab+n2w 56)%w \/memory t(tab+n2w 56)%w=panSem.Word ni).
Proof.
intros Sep BI BL BN BP T R I L S P Run.
split;[exact(proj1(evaluate_invariants _ _ _ _ Run))|].
destruct(YbXi _ _ _ _ _ _ _ _ _ T R I L S P Run)as(lo&hi&dst&Pair&Target&Mem).
assert(Node:forall i x off,w2n i<=cap ->x<32 ->off<88 ->(tab+n2w off)%w<>YbZ nodes i(n2w x)).
{ intros i x off B X O;apply(Yz2 tab nodes cap i(n2w x)off Sep B);[rewrite w2n_n2w,N.mod_small;[exact X|change(x<18446744073709551616);lia]|exact O]. }
pose proof Sep as(Rt&_).
assert(Off:forall a b,a<88 ->b<88 ->a<>b ->(tab+n2w a)%w<>(tab+n2w b)%w).
{ intros a b A B D E;apply Ydy in E;[contradiction|change(dimword 64)with 18446744073709551616;lia..]. }
split.
- intros off O N56;rewrite Mem;match goal with|-replay_links ?path _ _=_=>destruct(Yf4o path(memory s)(tab+n2w off)%w)as[E|(w&_&In)];[exact E|exfalso]end.
cbn[List.In]in In;repeat destruct In as[E|In];try contradiction;apply(f_equal fst)in E;cbn[fst]in E;destruct Target as[->|[->| ->]];lazymatch type of E with|YbZ nodes ?i(n2w ?x)=_=>exact(Node i x off ltac:(assumption)ltac:(lia)O(eq_sym E)) |(tab+n2w 56)%w=_=>exact(Off 56 off ltac:(lia)O ltac:(lia)E)end.
- destruct Target as[->|[->| ->]];[right|left|left];rewrite Mem;cbn[replay_links];unfold YbXW.
+destruct(decide((tab+n2w 56)%w=(tab+n2w 56)%w));[reflexivity|contradiction].
+repeat match goal with|-context[if decide(?a= ?b)then _ else _]=>let D:=fresh in assert(D:a<>b)by(lazymatch b with YbZ nodes ?i(n2w ?x)=>intro E;exact(Node i x 56 ltac:(assumption)ltac:(lia)ltac:(lia)E)end);destruct(decide(a=b));[contradiction|clear D]end;reflexivity.
+repeat match goal with|-context[if decide(?a= ?b)then _ else _]=>let D:=fresh in assert(D:a<>b)by(lazymatch b with YbZ nodes ?i(n2w ?x)=>intro E;exact(Node i x 56 ltac:(assumption)ltac:(lia)ltac:(lia)E)end);destruct(decide(a=b));[contradiction|clear D]end;reflexivity.
Qed.
Lemma Yf4u {F}(s t:state 64 F)tab keys nodes ord pos size stride cap:memaddrs t=memaddrs s -> (forall off,List.In off[0;8;24;32;40;48] ->memory t(tab+n2w off)%w=memory s(tab+n2w off)%w) ->Ynt s tab keys nodes ord pos size stride cap ->Ynt t tab keys nodes ord pos size stride cap.
Proof.
intros D K(A&B&C&E&G&H&L0&L8&L32&L40&L24&L48).
assert(Tr:forall off w,List.In off[0;8;24;32;40;48] ->Yao s tab off w ->Yao t tab off w).
{ intros off w In(Dm&V);split;[rewrite D;exact Dm|unfold Yj;rewrite K by exact In;exact V]. }
refine(conj A(conj B(conj C(conj E(conj G(conj H(conj(Tr 0 _ _ L0) (conj(Tr 8 _ _ L8) (conj(Tr 32 _ _ L32) (conj(Tr 40 _ _ L40) (conj(Tr 24 _ _ L24) (Tr 48 _ _ L48))))))))))));cbn;auto 7.
Qed.
Lemma header_transfer {F}(s t:state 64 F)tab free next cap stride:memaddrs t=memaddrs s -> (forall off,List.In off[72;64;80;8] ->memory t(tab+n2w off)%w=memory s(tab+n2w off)%w) ->Ydt s tab free next cap stride ->Ydt t tab free next cap stride.
Proof.
intros D K H off w Cases;destruct(H off w Cases)as(Dm&V);split;[rewrite D;exact Dm|unfold Yj;rewrite K;[exact V|]].
destruct Cases as[E|[E|[E|E]]];injection E as ->_;cbn;auto 5.
Qed.
  Theorem Yf4v {F}(s t:state 64 F)(tab keys nodes ord pos next n p bit root:word 64)size stride cap value ret live tag:Ynt s tab keys nodes ord pos size stride cap ->Ydt s tab(n2w 0)next cap stride ->YU keys((cap+1)*stride)nodes((cap+1)*32) -> (forall i k,w2n i<=cap ->List.In k[0;8;16;24] ->memaddrs s(YbZ nodes i(n2w k))) ->w2n next+1<=cap ->w2n pos<cap ->cap<dimword 64 -> (forall i,live i ->0<w2n i<w2n next) ->YqP s nodes(n2w size*n2w 8)%w live tag ->live n ->(p=n2w 0 \/live p) ->w2n bit<w2n(n2w size*n2w 8:word 64) ->Yao s tab 56 root ->mapped s ->Ya s(strlit "t")tab ->Ya s(strlit "d")bit ->FLOOKUP(locals s)(strlit "value")=Some(Val value) ->Ya s(strlit "n")n ->Ya s(strlit "p")p ->evaluate(Ykg,s)=(Some(panSem.Return ret),t) ->YqP t nodes(n2w size*n2w 8)%w(YkP live(next+n2w 1)%w next)(Yl3 tag(next+n2w 1)%w next bit(n2w size*n2w 8)%w) /\ Ydt t tab(n2w 0)(next+n2w 1+n2w 1)%w cap stride/\Ynt t tab keys nodes ord(pos+n2w 1)%w size stride cap/\ (Yao t tab 56 root \/Yao t tab 56(next+n2w 1)%w) /\memaddrs t=memaddrs s.
Proof.
intros Lay Head KN Mapped Nx Ps Small Live O Ln Lp Bb Root M T Bit V N P Run.
pose proof Lay as(Dist&KH&_&Width&_&Rk&_&_&_&Ns&_).
pose proof Dist as(Rt&Rn&Ro&NH&OH&NO).
assert(Sep:Yv1 tab nodes cap)by(unfold Yv1;unfold YU in NH;lia).
assert(Off:forall a b,a<88 ->b<88 ->a<>b ->(tab+n2w a)%w<>(tab+n2w b)%w).
{ intros a b A B D E;apply Ydy in E;[contradiction|change(dimword 64)with 18446744073709551616;lia..]. }
assert(Ni:w2n(next+n2w 1)%w=w2n next+1).
{ rewrite<-(n2w_w2n next)at 1;rewrite word_add_n2w,w2n_n2w,N.mod_small;[reflexivity|lia]. }
assert(Bits:w2n bit<=w2n(n2w size*n2w 8:word 64))by lia.
change Ykg with(DecCall(strlit "nl")One(strlit "htab_new_leaf")[Var Local(strlit "t");Var Local(strlit "key");Var Local(strlit "value")]Ypm)in Run.
destruct(Ybd _ _ _ _ _ _ _ _ Run)as(vs&pc&ls&sh&id&z&fin&Args&Look&Call&Tail& ->).
cbn[extra.OPT_MMAP eval]in Args;rewrite T,V in Args;destruct(FLOOKUP(locals s)(strlit "key"));[injection Args as<-|discriminate Args].
assert(Fn:FLOOKUP Yi(strlit "htab_new_leaf")=Some([(strlit "t",One);(strlit "key",One);(strlit "value",One)],(Yh guestFn_htab_new_leaf,One)))by(vm_compute;reflexivity).
unfold lookup_code in Look;rewrite(proj1 M),Fn in Look;destruct(_&&_)%bool in Look;[injection Look as<- <- <-|discriminate Look].
lazymatch type of Call with evaluate(_,?st)=_=>set(entry:=st)in*end.
assert(B:w2n next<=cap)by lia.
assert(LiveB:forall i,live i ->w2n i<=cap/\i<>next)by(intros i L;destruct(Live i L);split;[lia|intro E;subst;lia]).
pose proof(Yf4r entry z tab next size stride keys nodes ord pos cap value id _ live tag M eq_refl eq_refl Head B Ps Lay KN LiveB O Call)as Lz.
destruct(YeU1 entry z tab next size stride keys nodes ord pos cap value id M eq_refl eq_refl Head B Ps Lay Call)as(V24&_& -> &Gz&Next&Layout).
pose proof(proj1(evaluate_invariants _ _ _ _ Call))as Dz.
destruct(YeTu tab nodes ord cap next pos Dist B ltac:(lia))as(Hd&Ho&_).
assert(R56:Yao z tab 56 root).
{ split;[change(memaddrs z(tab+n2w 56)%w);rewrite Dz;exact(proj1 Root)|].
unfold Yj;rewrite(Yf3l entry z tab next size stride keys nodes ord pos cap value(ValWord next)M eq_refl eq_refl Head B Ps Lay Call);[exact(proj2 Root)| | | | |].
- assert(Nm:w2n next*stride<=cap*stride)by(apply N.mul_le_mono_r;exact B).
rewrite Yo by lia;unfold YU in KH;destruct KH as[KH|KH];[left;lia|right;nia].
- intros(off&In&Eq);refine(Hd 56(n2w off)ltac:(lia)_ Eq);rewrite w2n_n2w,N.mod_small;[cbn in In;lia|change(off<18446744073709551616);cbn in In;lia].
- exact(Ho 56 ltac:(lia)).
- exact(Off 56 24 ltac:(lia)ltac:(lia)ltac:(lia)).
- exact(Off 56 64 ltac:(lia)ltac:(lia)ltac:(lia)). }
lazymatch type of Tail with evaluate(_,?st)=_=>set(pre:=st)in*end.
change Ypm with(DecCall(strlit "ni")One(strlit "htab_new_internal")[Var Local(strlit "t");Var Local(strlit "d")]Yvd)in Tail.
destruct(Ybd _ _ _ _ _ _ _ _ Tail)as(vs2&pc2&ls2&sh2&id2&z2&fin2&Args2&Look2&Call2&Tail2& ->).
assert(Tp:Ya pre(strlit "t")tab)by(apply Yat;[discriminate|exact T]).
assert(Dp:Ya pre(strlit "d")bit)by(apply Yat;[discriminate|exact Bit]).
cbn[extra.OPT_MMAP eval]in Args2;rewrite Tp,Dp in Args2;injection Args2 as<-.
assert(Fn2:FLOOKUP Yi(strlit "htab_new_internal")=Some([(strlit "t",One);(strlit "bit",One)],(Yh guestFn_htab_new_internal,One)))by(vm_compute;reflexivity).
assert(Cp:code pre=Yi)by exact(eq_trans(evaluate_code_invariant _ _ _ _ Call)(proj1 M)).
unfold lookup_code in Look2;rewrite Cp,Fn2 in Look2;destruct(_&&_)%bool in Look2;[injection Look2 as<- <- <-|discriminate Look2].
lazymatch type of Call2 with evaluate(_,?st)=_=>set(entry2:=st)in*end.
assert(Head2:YE2 entry2 tab(next+n2w 1)%w(n2w cap))by(intros off w Cases;apply Next;destruct Cases as[Eq|[Eq|Eq]];auto).
pose proof Layout as(_&_&_&_&_&_&_&_&_&Nsz&_).
assert(Ns2:Yao entry2 tab 40 nodes)by exact Nsz.
assert(Bw:w2n(next+n2w 1)%w<=w2n(n2w cap:word 64))by(rewrite Ni,w2n_n2w,N.mod_small by exact Small;lia).
destruct(YbWa entry2 z2 tab nodes(next+n2w 1)%w(n2w cap)bit id2 Cp eq_refl eq_refl Head2 Bw Ns2 Call2)as(-> &Words).
pose proof(proj1(evaluate_invariants _ _ _ _ Call2))as Dz2.
assert(LiveB2:forall i,live i ->w2n i<=cap/\i<>(next+n2w 1)%w)by(intros i L;destruct(Live i L);split;[lia|intro E;subst;lia]).
destruct(Yf4s entry2 z2 tab nodes(next+n2w 1)%w(n2w cap)bit cap _ _ live tag Cp eq_refl eq_refl Head2 Bw Ns2 Sep ltac:(lia)LiveB2 ltac:(change(memaddrs z(YbZ nodes(next+n2w 1)%w(n2w 24)));rewrite Dz;exact(Mapped(next+n2w 1)%w 24 ltac:(lia)ltac:(cbn;auto 6)))Lz Call2)as(_&Lz2&Vni).
assert(HdrKeep:forall off,off<88 ->off<>64 ->memory z2(tab+n2w off)%w=memory z(tab+n2w off)%w).
{ intros off Oo D;rewrite Words,YVl.
- destruct(decide _)as[E|_];[exfalso;exact(Off off 64 Oo ltac:(lia)D E)|reflexivity].
- intros(k&In&E);destruct(YeTu tab nodes ord cap(next+n2w 1)%w pos Dist ltac:(lia)ltac:(lia))as(Hd1&_&_).
refine(Hd1 off(n2w k)Oo _ E);rewrite w2n_n2w,N.mod_small;[cbn in In;lia|change(k<18446744073709551616);cbn in In;lia]. }
assert(N64:memory z2(tab+n2w 64)%w=panSem.Word(next+n2w 1+n2w 1)%w).
{ rewrite Words,YVl;[destruct(decide _)as[_|Ne];[reflexivity|contradiction]|].
intros(k&In&E);destruct(YeTu tab nodes ord cap(next+n2w 1)%w pos Dist ltac:(lia)ltac:(lia))as(Hd1&_&_).
refine(Hd1 64(n2w k)ltac:(lia)_ E);rewrite w2n_n2w,N.mod_small;[cbn in In;lia|change(k<18446744073709551616);cbn in In;lia]. }
assert(Vnl:Ylx z2 nodes next 24(n2w size*n2w 8)%w).
{ destruct V24 as(V24&M24);split;[unfold YfR;rewrite Words,YVl|change(memaddrs z2(YbZ nodes next(n2w 24)));rewrite Dz2;exact M24].
- destruct(decide _)as[E|_];[exfalso;exact(Hd 64(n2w 24)ltac:(lia)ltac:(rewrite w2n_n2w,N.mod_small;[lia|change(24<18446744073709551616);lia])(eq_sym E))|exact V24].
- intros(k&In&E);destruct(Yf4n nodes next(next+n2w 1)%w cap 24 k Rn B ltac:(lia)ltac:(lia)ltac:(cbn in In;lia)E)as(Ej&_).
apply(f_equal w2n)in Ej;lia. }
lazymatch type of Tail2 with evaluate(_,?st)=_=>set(pre2:=st)in*end.
assert(Tp2:Ya pre2(strlit "t")tab)by(unfold Ya,pre2,pre;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;exact T).
assert(Ns3:Yao pre2 tab 40 nodes).
{ split;[change(memaddrs z2(tab+n2w 40)%w);rewrite Dz2;exact(proj1 Ns2)|unfold Yj;change(memory z2(tab+n2w 40)%w=panSem.Word nodes);rewrite HdrKeep by lia;exact(proj2 Ns2)]. }
assert(Bn:w2n n<=cap)by(destruct(Live n Ln);lia).
assert(Bp:w2n p<=cap)by(destruct Lp as[->|L];[change(0<=cap);lia|destruct(Live p L);lia]).
assert(Mi:forall k,List.In k[0;8;16;24] ->memaddrs pre2(YbZ nodes(next+n2w 1)%w(n2w k))).
{ intros k In;change(memaddrs z2(YbZ nodes(next+n2w 1)%w(n2w k)));rewrite Dz2;change(memaddrs z(YbZ nodes(next+n2w 1)%w(n2w k)));rewrite Dz;exact(Mapped(next+n2w 1)%w k ltac:(lia)In). }
assert(NiNl:(next+n2w 1)%w<>next)by(intro E;apply(f_equal w2n)in E;lia).
assert(NiN:(next+n2w 1)%w<>n)by(intro E;destruct(Live n Ln);apply(f_equal w2n)in E;lia).
assert(NlN:next<>n)by(intro E;destruct(Live n Ln);subst;lia).
assert(NiP:(next+n2w 1)%w<>p)by(intro E;destruct Lp as[->|L];apply(f_equal w2n)in E;[change(w2n(n2w 0:word 64))with 0 in E;lia|destruct(Live p L);lia]).
assert(FNi:~live(next+n2w 1)%w)by(intro L;destruct(Live _ L);lia).
assert(FNl:~live next)by(intro L;destruct(Live _ L);lia).
assert(LzP:YqP pre2 nodes(n2w size*n2w 8)%w live tag)by exact Lz2.
assert(VniP:Ylx pre2 nodes(next+n2w 1)%w 24 bit)by exact Vni.
assert(VnlP:Ylx pre2 nodes next 24(n2w size*n2w 8)%w)by exact Vnl.
pose proof(Yf4p pre2 fin2 tab nodes cap(next+n2w 1)%w next n p bit(n2w size*n2w 8)%w live tag ret Sep ltac:(lia)B Bn Bp NiNl NiN NlN NiP FNi FNl Ln(fun i L=>proj1(LiveB i L))ltac:(intro E;rewrite E in Bb;lia)Bits LzP VniP VnlP(Mi 8 ltac:(cbn;auto))(Mi 16 ltac:(cbn;auto))Tp2(Ydv _ _ _ _ Tp2(proj1 Ns3)(proj2 Ns3))(YaT _ _ _)ltac:(unfold Ya,pre2,pre;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;reflexivity)ltac:(unfold Ya,pre2,pre;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;exact N)ltac:(unfold Ya,pre2,pre;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;exact P)Tail2)as Lfin.
destruct(Yf4t pre2 fin2 tab nodes cap(next+n2w 1)%w next n p ret Sep ltac:(lia)B Bn Bp Tp2(Ydv _ _ _ _ Tp2(proj1 Ns3)(proj2 Ns3))(YaT _ _ _)ltac:(unfold Ya,pre2,pre;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;reflexivity)ltac:(unfold Ya,pre2,pre;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;exact N)ltac:(unfold Ya,pre2,pre;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;exact P)Tail2)as(Dfin&Hkeep&R56').
assert(Dall:memaddrs fin2=memaddrs s)by(rewrite Dfin;change(memaddrs z2=memaddrs s);rewrite Dz2;exact Dz).
split;[exact Lfin|split;[|split;[|split;[|exact Dall]]]].
- apply(header_transfer z2 fin2);[rewrite Dfin;reflexivity|intros off In;rewrite Hkeep;[reflexivity|cbn in In;lia|cbn in In;lia]|].
intros off w Cases;split;[change(memaddrs z2(tab+n2w off)%w);rewrite Dz2;destruct Cases as[E|[E|[E|E]]];injection E as ->_;first[exact(proj1(Next 72 _(or_introl eq_refl)))|exact(proj1(Next 64 _(or_intror(or_introl eq_refl))))|exact(proj1(Next 80 _(or_intror(or_intror(or_introl eq_refl)))))|exact(proj1(Next 8 _(or_intror(or_intror(or_intror eq_refl)))))]|].
unfold Yj;destruct Cases as[E|[E|[E|E]]];injection E as -> ->.
+rewrite HdrKeep by lia;exact(proj2(Next 72 _(or_introl eq_refl))).
+exact N64.
+rewrite HdrKeep by lia;exact(proj2(Next 80 _(or_intror(or_intror(or_introl eq_refl))))).
+rewrite HdrKeep by lia;exact(proj2(Next 8 _(or_intror(or_intror(or_intror eq_refl))))).
- apply(Yf4u z fin2);[exact(eq_trans Dfin Dz2)|intros off In;rewrite Hkeep by(cbn in In;lia);change(memory z2(tab+n2w off)%w=memory z(tab+n2w off)%w);apply HdrKeep;cbn in In;lia|exact Layout].
- destruct R56' as[E|E];[left|right];(split;[change(memaddrs fin2(tab+n2w 56)%w);rewrite Dall;exact(proj1 Root)|unfold Yj]).
+change(memory fin2(tab+n2w 56)%w=panSem.Word root);rewrite E;change(memory z2(tab+n2w 56)%w=panSem.Word root);rewrite HdrKeep by lia;exact(proj2 R56).
+change(memory fin2(tab+n2w 56)%w=panSem.Word(next+n2w 1)%w);exact E.
Qed.
  Lemma Yf4w {F}(s t:state 64 F)(tab nodes leaf:word 64)cap value ret bits live tag:Yv1 tab nodes cap ->(forall i,live i ->w2n i<=cap) ->live leaf ->tag leaf=bits ->eval s(YeX 40)=Some(ValWord nodes) ->Ya s(strlit "leaf")leaf ->eval s(Var Local(strlit "value"))=Some(Val value) ->YqP s nodes bits live tag ->evaluate(YR4,s)=(Some(panSem.Return ret),t) ->YqP t nodes bits live tag/\memaddrs t=memaddrs s/\(forall off,off<88 ->memory t(tab+n2w off)%w=memory s(tab+n2w off)%w).
Proof.
intros Sep Bound Ll Tl Ns L V O Run.
destruct(Ybau s t nodes leaf value ret Ns L V Run)as(Dom&Keep).
pose proof Sep as(_&Rn&_).
split;[|split;[exact Dom|intros off Oo;apply Keep;intro E;exact(Yz2 tab nodes cap leaf(n2w 8)off Sep(Bound _ Ll)ltac:(rewrite w2n_n2w,N.mod_small;[lia|change(8<18446744073709551616);lia])Oo E)]].
intros i Li;destruct(O i Li)as((V24&M24) &W&E).
assert(Bi:w2n i<=cap)by exact(Bound i Li).
assert(K24:memory t(YbZ nodes i(n2w 24))=memory s(YbZ nodes i(n2w 24))).
{ apply Keep;intro Eq;destruct(Yf4n nodes i leaf cap 24 8 Rn Bi(Bound _ Ll)ltac:(lia)ltac:(lia)Eq)as(_&X);discriminate X. }
split;[split;[unfold YfR;rewrite K24;exact V24|rewrite Dom;exact M24]|split;[exact W|intros Ne]].
assert(Ni:i<>leaf)by(intro;subst;contradiction).
destruct(E Ne)as(l&h& (Vl&Ml) & (Vh&Mh) &L1&L2);exists l,h.
assert(Kk:forall k,k<32 ->memory t(YbZ nodes i(n2w k))=memory s(YbZ nodes i(n2w k))).
{ intros k Kb;apply Keep;intro Eq;destruct(Yf4n nodes i leaf cap k 8 Rn Bi(Bound _ Ll)Kb ltac:(lia)Eq)as(X&_);exact(Ni X). }
split;[split;[unfold YfR;rewrite Kk by lia;exact Vl|rewrite Dom;exact Ml]|split;[split;[unfold YfR;rewrite Kk by lia;exact Vh|rewrite Dom;exact Mh]|auto]].
Qed.
Definition Yf4x {F}(t:state 64 F)tab keys nodes ord pos next root size stride cap live tag:=YqP t nodes(n2w size*n2w 8)%w live tag/\Ydt t tab(n2w 0)next cap stride/\ Ynt t tab keys nodes ord pos size stride cap/\Yao t tab 56 root.
  Lemma Yf4y {F}(s t:state 64 F)(tab keys nodes ord pos next root leaf b ka:word 64)live tag size stride cap value ret:Ynt s tab keys nodes ord pos size stride cap ->Ydt s tab(n2w 0)next cap stride ->YU keys((cap+1)*stride)nodes((cap+1)*32) -> (forall i k,w2n i<=cap ->List.In k[0;8;16;24] ->memaddrs s(YbZ nodes i(n2w k))) ->w2n next+1<=cap ->w2n pos<cap ->cap<dimword 64 ->size*8<dimword 64 -> (forall i,live i ->0<w2n i<w2n next) ->YqP s nodes(n2w size*n2w 8)%w live tag ->live root ->Yao s tab 56 root ->live leaf ->tag leaf=(n2w size*n2w 8)%w ->mapped s ->Ya s(strlit "t")tab ->Ya s(strlit "key")b ->eval s Ypd=Some(ValWord ka) ->Ya s(strlit "klen")(n2w size) ->(size=20 \/size=52) ->Ya s(strlit "leaf")leaf ->FLOOKUP(locals s)(strlit "value")=Some(Val value) ->evaluate(Yr0,s)=(Some(panSem.Return ret),t) ->memaddrs t=memaddrs s/\ (Yf4x t tab keys nodes ord pos next root size stride cap live tag \/exists bit root',w2n bit<size*8/\(root'=root \/root'=(next+n2w 1)%w) /\ Yf4x t tab keys nodes ord(pos+n2w 1)%w(next+n2w 1+n2w 1)%w root' size stride cap(YkP live(next+n2w 1)%w next)(Yl3 tag(next+n2w 1)%w next bit(n2w size*n2w 8)%w)).
Proof.
intros Lay Head KN Mapped Nx Ps Small Bsz Live O Lr Rs Ll Tl M T K A Len Width L V Run.
pose proof Lay as(Dist&_&_&_&_&_&_&_&_&Ns&_).
pose proof Dist as(Rt&Rn&_&NH&_).
assert(Sep:Yv1 tab nodes cap)by(unfold Yv1;unfold YU in NH;lia).
assert(Bound:forall i,live i ->w2n i<=cap)by(intros i Li;destruct(Live i Li);lia).
destruct(YbbM s t ka b size ret M K A Len Width Run)as[(f&w&fin&Ne&Up&Frame)|(f&g&d&fin&Dsm&New&Frame)].
- lazymatch type of Up with evaluate(_,?st)=_=>set(pre:=st)in Up end.
assert(Tp:Ya pre(strlit "t")tab)by(unfold pre,Ya;cbn[set_clock set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact T).
destruct(Yf4w pre fin tab nodes leaf cap value ret _ live tag Sep Bound Ll Tl(Ydv _ _ _ _ Tp(proj1 Ns)(proj2 Ns))ltac:(apply Yat;[discriminate|exact L])ltac:(unfold pre;cbn[eval set_clock set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact V)O Up)as(Lf&Df&Hf).
assert(Dt:memaddrs t=memaddrs s)by(change(memaddrs(Yl t)=memaddrs s);rewrite Frame;exact Df).
split;[exact Dt|left].
change(Yf4x(Yl t)tab keys nodes ord pos next root size stride cap live tag);rewrite Frame.
split;[exact Lf|split;[|split]].
+apply(header_transfer pre fin);[exact Df|intros off In;apply Hf;cbn in In;lia|exact Head].
+apply(Yf4u pre fin);[exact Df|intros off In;apply Hf;cbn in In;lia|exact Lay].
+split;[change(memaddrs fin(tab+n2w 56)%w);rewrite Df;exact(proj1 Rs)|unfold Yj;change(memory fin(tab+n2w 56)%w=panSem.Word root);rewrite Hf by lia;exact(proj2 Rs)].
- lazymatch type of New with evaluate(_,?st)=_=>set(pre:=st)in New end.
assert(Tp:Ya pre(strlit "t")tab)by(unfold pre,Ya;cbn[set_clock set_var set_locals locals];rewrite !FLOOKUP_UPDATE;exact T).
assert(Bits:w2n(n2w size*n2w 8:word 64)=size*8)by(rewrite word_mul_n2w,w2n_n2w,N.mod_small;[reflexivity|exact Bsz]).
destruct(Yf4M pre fin Ykg nodes root(n2w size*n2w 8)%w live tag d ret O Lr ltac:(unfold pre,Ya;cbn[set_clock set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity)ltac:(rewrite Bits;lia) (Ydv _ _ _ _ Tp(proj1 Ns)(proj2 Ns))(Ydv _ _ _ _ Tp(proj1 Rs)(proj2 Rs))New)as(u&fin2& (i&p&I&Li&P&Lp) &Fr&Keep&Tail&End).
assert(Mu:mapped u)by(change(mapped(Yl u));rewrite Fr;exact M).
assert(Tu:Ya u(strlit "t")tab)by(unfold Ya;rewrite Keep;[exact Tp|vm_compute;reflexivity|discriminate|discriminate|discriminate]).
assert(Du:Ya u(strlit "d")d)by(unfold Ya;rewrite Keep;[unfold pre;cbn[set_clock set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity|vm_compute;reflexivity|discriminate|discriminate|discriminate]).
assert(Vu:FLOOKUP(locals u)(strlit "value")=Some(Val value))by(rewrite Keep;[unfold pre;cbn[set_clock set_var set_locals locals];rewrite !FLOOKUP_UPDATE;exact V|vm_compute;reflexivity|discriminate|discriminate|discriminate]).
destruct(Yf4v u fin2 tab keys nodes ord pos next i p d root size stride cap value ret live tag ltac:(change(Ynt(Yl u)tab keys nodes ord pos size stride cap);rewrite Fr;exact Lay)ltac:(change(Ydt(Yl u)tab(n2w 0)next cap stride);rewrite Fr;exact Head)KN ltac:(intros j k Bj In;change(memaddrs(Yl u)(YbZ nodes j(n2w k)));rewrite Fr;exact(Mapped j k Bj In))Nx Ps Small Live ltac:(change(YqP(Yl u)nodes(n2w size*n2w 8)%w live tag);rewrite Fr;exact O)Li Lp ltac:(rewrite Bits;lia)ltac:(change(Yao(Yl u)tab 56 root);rewrite Fr;exact Rs)Mu Tu Du Vu I P Tail)as(Lf&Hf&Yf&Rf&Df).
assert(Dt:memaddrs t=memaddrs s)by(change(memaddrs(Yl t)=memaddrs s);rewrite Frame,<-End;change(memaddrs fin2=memaddrs s);rewrite Df;change(memaddrs(Yl u)=memaddrs(Yl s));rewrite Fr;reflexivity).
split;[exact Dt|right].
destruct Rf as[Rf|Rf];[exists d,root|exists d,(next+n2w 1)%w];(split;[exact Dsm|split;[auto|]]).
+change(Yf4x(Yl t)tab keys nodes ord(pos+n2w 1)%w(next+n2w 1+n2w 1)%w root size stride cap(YkP live(next+n2w 1)%w next)(Yl3 tag(next+n2w 1)%w next d(n2w size*n2w 8)%w));rewrite Frame,<-End;exact(conj Lf(conj Hf(conj Yf Rf))).
+change(Yf4x(Yl t)tab keys nodes ord(pos+n2w 1)%w(next+n2w 1+n2w 1)%w(next+n2w 1)%w size stride cap(YkP live(next+n2w 1)%w next)(Yl3 tag(next+n2w 1)%w next d(n2w size*n2w 8)%w));rewrite Frame,<-End;exact(conj Lf(conj Hf(conj Yf Rf))).
Qed.
Theorem Yf4z {F}(s t:state 64 F)(tab keys nodes ord pos next root b:word 64)live tag size stride cap value ret:Ynt s tab keys nodes ord pos size stride cap ->Ydt s tab(n2w 0)next cap stride ->YU keys((cap+1)*stride)nodes((cap+1)*32) -> (forall i k,w2n i<=cap ->List.In k[0;8;16;24] ->memaddrs s(YbZ nodes i(n2w k))) ->w2n next+1<=cap ->w2n pos<cap ->cap<dimword 64 ->size*8<dimword 64 ->(size=20 \/size=52) -> (forall i,live i ->0<w2n i<w2n next) ->YqP s nodes(n2w size*n2w 8)%w live tag ->live root ->Yao s tab 56 root ->mapped s ->Ya s(strlit "t")tab ->Ya s(strlit "key")b ->FLOOKUP(locals s)(strlit "value")=Some(Val value) ->evaluate(Yh guestFn_htab_set,s)=(Some(panSem.Return ret),t) ->memaddrs t=memaddrs s/\ (Yf4x t tab keys nodes ord pos next root size stride cap live tag \/exists bit root',w2n bit<size*8/\(root'=root \/root'=(next+n2w 1)%w) /\ Yf4x t tab keys nodes ord(pos+n2w 1)%w(next+n2w 1+n2w 1)%w root' size stride cap(YkP live(next+n2w 1)%w next)(Yl3 tag(next+n2w 1)%w next bit(n2w size*n2w 8)%w)).
Proof.
intros Lay Head KN Mapped Nx Ps Small Bsz Width Live O Lr Rs M T K V Run.
assert(B:forall i,live i ->w2n i<=cap)by(intros i Li;destruct(Live i Li);lia).
assert(NZ:forall i,live i ->i<>n2w 0)by(intros i Li E;destruct(Live i Li);subst;change(w2n(n2w 0:word 64))with 0 in*;lia).
pose proof Lay as(_&_&_&_&_&_&Len&Str&Ks&Ns&_).
destruct(returned_decl _ _ _ _ _ _ _ Run)as(len&last1&Read&R1& ->).
change(eval s(YeX 0)=Some len)in Read;rewrite(Ydv _ _ _ _ T(proj1 Len) (proj2 Len))in Read;injection Read as<-.
destruct(returned_decl _ _ _ _ _ _ _ R1)as(str&last2&ReadS&R2& ->).
assert(T1:Ya(set_var(strlit "klen")(ValWord(n2w size))s)(strlit "t")tab)by(apply Yat;[discriminate|exact T]).
change(eval(set_var(strlit "klen")(ValWord(n2w size))s)(YeX 8)=Some str)in ReadS.
rewrite(Ydv _ _ _ _ T1(proj1 Str)(proj2 Str))in ReadS;injection ReadS as<-.
lazymatch type of R2 with evaluate(_,?st)=_=>set(before:=st)in*end.
assert(Tb:Ya before(strlit "t")tab)by(unfold before,Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;exact T).
destruct(Ybd _ _ _ _ _ _ _ _ R2)as(vs&bd&ls&rt&val&z&u&A&L&Call&Tail& ->);clear Run R1 R2.
cbn[extra.OPT_MMAP eval]in A;rewrite Tb in A;destruct(FLOOKUP(locals before)(strlit "key"))eqn:Kb;[injection A as<-|discriminate A].
assert(Fn:FLOOKUP Yi(strlit "htab_find_leaf")=Some([(strlit "t",One);(strlit "key",One)],(Yh guestFn_htab_find_leaf,One)))by(vm_compute;reflexivity).
unfold lookup_code in L;change(code before)with(code s)in L;rewrite(proj1 M),Fn in L;destruct(_&&_)%bool in L;[|discriminate L].
injection L as Bd LS RT;subst bd ls rt.
lazymatch type of Call with evaluate(_,?st)=_=>set(entry:=st)in*end.
destruct(Yf4K entry z tab(n2w size)nodes root live tag val eq_refl Len Ns Rs O Lr Call)as(leaf& -> &Valid&Tag).
pose proof(YzD entry z _(proj1 M)Call)as Frame.
destruct(returned_decl _ _ _ _ _ _ _ Tail)as(keyptr&last&KR&End& ->).
lazymatch type of KR with eval ?q _=_=>set(lookup_end:=q)in*end.
assert(Tl:Ya lookup_end(strlit "t")tab)by(unfold lookup_end,before,Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;exact T).
assert(KSlot:Yao lookup_end tab 32 keys)by(change(Yao(Yl z)tab 32 keys);rewrite Frame;exact Ks).
change(eval lookup_end(YeX 32)=Some keyptr)in KR;rewrite(Ydv _ _ _ _ Tl(proj1 KSlot)(proj2 KSlot))in KR;injection KR as<-.
lazymatch type of End with evaluate(_,?st)=_=>set(st0:=st)in*end.
assert(F0:Yl st0=Yl s)by exact Frame.
assert(Lf:Ya st0(strlit "leaf")leaf)by(unfold st0,lookup_end,Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;reflexivity).
change(evaluate(Seq(If Ynf Ysx panLang.Skip)Yr0,st0)=(Some(panSem.Return ret),last))in End.
rewrite evaluate_eqn in End;cbn[evaluate_body]in End;rewrite fix_clock_evaluate,(evaluate_eqn(If _ _ _))in End;cbn[evaluate_body Ynf eval]in End;rewrite Lf in End.
cbn[ValWord asm.word_cmp]in End.
destruct(bool_decide(leaf=n2w 0))eqn:Z in End.
{ apply bool_decide_spec in Z;exfalso;exact(NZ leaf Valid Z). }
cbn in End;rewrite evaluate_eqn in End;cbn[evaluate_body]in End.
change(evaluate(Yr0,st0)=(Some(panSem.Return ret),last))in End.
assert(Adr:eval st0 Ypd=Some(ValWord(keys+leaf*n2w stride)%w)).
{ unfold Ypd,st0,lookup_end,before;cbn[eval extra.OPT_MMAP set_var set_locals locals];rewrite !FLOOKUP_UPDATE.
change(Some(ValWord(keys+(leaf*n2w stride+n2w 0))%w)=Some(ValWord(keys+leaf*n2w stride)%w));rewrite(proj1 WORD_ADD_0);reflexivity. }
assert(Mst:mapped st0)by(change(mapped(Yl st0));rewrite F0;exact M).
assert(Tg:tag leaf=(n2w size*n2w 8)%w)by(destruct Tag as[E|E];[exfalso;exact(NZ leaf Valid E)|exact E]).
assert(Ds0:memaddrs st0=memaddrs s)by(change(memaddrs(Yl st0)=memaddrs(Yl s));rewrite F0;reflexivity).
destruct(Yf4y st0 last tab keys nodes ord pos next root leaf b(keys+leaf*n2w stride)%w live tag size stride cap value ret ltac:(change(Ynt(Yl st0)tab keys nodes ord pos size stride cap);rewrite F0;exact Lay)ltac:(change(Ydt(Yl st0)tab(n2w 0)next cap stride);rewrite F0;exact Head)KN ltac:(intros j k Bj In;rewrite Ds0;exact(Mapped j k Bj In))Nx Ps Small Bsz Live ltac:(change(YqP(Yl st0)nodes(n2w size*n2w 8)%w live tag);rewrite F0;exact O)Lr ltac:(change(Yao(Yl st0)tab 56 root);rewrite F0;exact Rs)Valid Tg Mst ltac:(unfold st0,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact Tl)ltac:(unfold st0,lookup_end,before,Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;exact K)Adr ltac:(unfold st0,lookup_end,before,Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;reflexivity)Width Lf ltac:(unfold st0,lookup_end,before;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;exact V)End)as(Dl&Post).
split;[change(memaddrs last=memaddrs s);rewrite Dl;exact Ds0|exact Post].
Qed.
  Lemma Yf50 {F}(s t:state 64 F)(tab next keys nodes ord pos:word 64)size stride cap value ret:mapped s ->Ya s(strlit "t")tab ->FLOOKUP(locals s)(strlit "value")=Some(Val value) ->Ydt s tab(n2w 0)next cap stride ->w2n next<=cap ->w2n pos<cap ->Ynt s tab keys nodes ord pos size stride cap ->evaluate(Ysx,s)=(Some(panSem.Return ret),t) ->memaddrs t=memaddrs s/\ Yf4x t tab keys nodes ord(pos+n2w 1)%w(next+n2w 1)%w next size stride cap(fun i=>i=next)(fun _=>(n2w size*n2w 8)%w).
Proof.
intros M T V Head Ix Bound Layout Run.
pose proof Layout as(Dist&_).
destruct(Ybd _ _ _ _ _ _ _ _ Run)as(vs&b&ls&rt&val&z&u&A&L&Call&Tail& ->).
cbn[extra.OPT_MMAP eval]in A;rewrite T,V in A;destruct(FLOOKUP(locals s)(strlit "key"));[injection A as<-|discriminate].
assert(Fn:FLOOKUP Yi(strlit "htab_new_leaf")=Some([(strlit "t",One);(strlit "key",One);(strlit "value",One)],(Yh guestFn_htab_new_leaf,One)))by(vm_compute;reflexivity).
unfold lookup_code in L;rewrite(proj1 M),Fn in L;destruct(_&&_)%bool in L;[|discriminate L].
injection L as B LS RT;subst b ls rt.
lazymatch type of Call with evaluate(_,?st)=_=>set(entry:=st)in*end.
destruct(YeU1 entry z tab next size stride keys nodes ord pos cap value val M eq_refl eq_refl Head Ix Bound Layout Call)as(V24&_& -> &_&Next&Lay1).
pose proof(proj1(evaluate_invariants _ _ _ _ Call))as Dz.
lazymatch type of Tail with evaluate(_,?st)=_=>set(pre:=st)in*end.
assert(Tp:Ya pre(strlit "t")tab)by(apply Yat;[discriminate|exact T]).
destruct(YcY _ _ _ _ _ _ Tail)as(post&Put&End).
destruct(YbS pre post _(Var Local(strlit "nl"))_ _(Ybh pre _ _(n2w 56)Tp) (YaT _ _ _)Put)as(D56&Slot&Else).
pose proof(proj1(evaluate_invariants _ _ _ _ Put))as Dp.
rewrite evaluate_eqn in End;cbn[evaluate_body eval]in End;destruct(_<=?_)in End;[injection End as<- <-|discriminate].
destruct(YeTu tab nodes ord cap next pos Dist Ix ltac:(lia))as(Hd&_&_).
pose proof Dist as(Rt&_).
assert(Off:forall a,a<88 ->a<>56 ->(tab+n2w a)%w<>(tab+n2w 56)%w).
{ intros a Aa D E;apply Ydy in E;[contradiction|change(dimword 64)with 18446744073709551616;lia..]. }
assert(Dall:memaddrs post=memaddrs s)by(rewrite Dp;exact Dz).
change(memaddrs post=memaddrs s/\Yf4x post tab keys nodes ord(pos+n2w 1)%w(next+n2w 1)%w next size stride cap(fun i=>i=next)(fun _=>(n2w size*n2w 8)%w)).
split;[exact Dall|split;[|split;[|split]]].
- intros i ->;split;[split;[unfold YfR;rewrite Else;[exact(proj1 V24)|exact(fun E=>Hd 56(n2w 24)ltac:(lia)ltac:(rewrite w2n_n2w,N.mod_small;[lia|change(24<18446744073709551616);lia])(eq_sym E))]|rewrite Dp;exact(proj2 V24)]|split;[lia|intros Ne;contradiction]].
- apply(header_transfer z post);[exact Dp|intros off In;apply Else;apply Off;cbn in In;lia|exact Next].
- apply(Yf4u z post);[exact Dp|intros off In;apply Else;apply Off;cbn in In;lia|exact Lay1].
- split;[change(memaddrs post(tab+n2w 56)%w);rewrite Dp;exact D56|exact Slot].
Qed.
Theorem Yf51 {F} (s t:state 64 F)tab idx size stride keys nodes order pos cap value ret:mapped s ->Ya s(strlit "t")tab ->FLOOKUP(locals s)(strlit "value")=Some(Val value) ->Yej s tab ->Ydt s tab(n2w 0)idx cap stride ->w2n idx<=cap ->w2n pos<cap ->Ynt s tab keys nodes order pos size stride cap ->evaluate(Yh guestFn_htab_set,s)=(Some(panSem.Return ret),t) ->memaddrs t=memaddrs s/\ Yf4x t tab keys nodes order(pos+n2w 1)%w(idx+n2w 1)%w idx size stride cap(fun i=>i=idx)(fun _=>(n2w size*n2w 8)%w).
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
assert(Layout0:Ynt st0 tab keys nodes order pos size stride cap)by(change(Ynt z tab keys nodes order pos size stride cap);unfold Ynt,Yao,Yj;rewrite Dom,Mem;exact Layout).
destruct(Yf50 st0 fin tab idx keys nodes order pos size stride cap value ret(YI _ entry _ _ Call M)T0 V0 Head0 Ix Bound Layout0 R)as(Df&Post).
split;[change(memaddrs fin=memaddrs s);rewrite Df;exact Dom|exact Post].
Qed.
Lemma Yf52 {F}(s:state 64 F)nodes bits live live' tag tag': (forall i,live' i<->live i) ->(forall i,live i ->tag' i=tag i) ->YqP s nodes bits live tag ->YqP s nodes bits live' tag'.
Proof.
intros Eq Tg O i L';apply Eq in L';destruct(O i L')as(V&W&E);rewrite Tg by exact L'.
split;[exact V|split;[exact W|intros Ne;destruct(E Ne)as(l&h&A&B&C&D);exists l,h;exact(conj A(conj B(conj(proj2(Eq l)C)(proj2(Eq h)D))))]].
Qed.
  Definition Yf53 {F}(s:state 64 F)tab keys nodes ord size stride cap:=exists pos next root tag,Yf4x s tab keys nodes ord pos next root size stride cap(fun i=>0<w2n i<w2n next)tag/\ YU keys((cap+1)*stride)nodes((cap+1)*32) /\ (forall i k,w2n i<=cap ->List.In k[0;8;16;24] ->memaddrs s(YbZ nodes i(n2w k))) /\ ((w2n next=1/\root=n2w 0/\w2n pos=0) \/(0<w2n root<w2n next/\w2n next=2*w2n pos)) /\ w2n next<=cap/\N.Even cap/\cap<dimword 64/\size*8<dimword 64/\(size=20 \/size=52).
Lemma Yf54(w:word 64)n:w2n w+1<n ->n<=dimword 64 ->w2n(w+n2w 1)%w=w2n w+1.
Proof. intros B D;rewrite<-(n2w_w2n w)at 1;rewrite word_add_n2w,w2n_n2w,N.mod_small;[reflexivity|lia]. Qed.
Lemma word_eq_w2n(a b:word 64):w2n a=w2n b ->a=b.
Proof. intros E;rewrite<-(n2w_w2n a),<-(n2w_w2n b),E;reflexivity. Qed.
  Theorem Yf55 {F}(s t:state 64 F)(tab keys nodes ord pos next root b:word 64)tag size stride cap value ret:Yf4x s tab keys nodes ord pos next root size stride cap(fun i=>0<w2n i<w2n next)tag ->YU keys((cap+1)*stride)nodes((cap+1)*32) -> (forall i k,w2n i<=cap ->List.In k[0;8;16;24] ->memaddrs s(YbZ nodes i(n2w k))) -> ((w2n next=1/\root=n2w 0/\w2n pos=0) \/(0<w2n root<w2n next/\w2n next=2*w2n pos)) ->w2n next<cap ->N.Even cap ->cap<dimword 64 ->size*8<dimword 64 ->(size=20 \/size=52) ->mapped s ->Ya s(strlit "t")tab ->Ya s(strlit "key")b ->FLOOKUP(locals s)(strlit "value")=Some(Val value) ->evaluate(Yh guestFn_htab_set,s)=(Some(panSem.Return ret),t) ->memaddrs t=memaddrs s/\Yf53 t tab keys nodes ord size stride cap.
Proof.
intros(O&Head&Lay&Rs)KN Mapped Shape Below Ev Small Bsz Width M T K V Run.
destruct Ev as(h&Ch).
assert(Mt:forall u:state 64 F,memaddrs u=memaddrs s ->forall i k,w2n i<=cap ->List.In k[0;8;16;24] ->memaddrs u(YbZ nodes i(n2w k)))by(intros u D i k Bi In;rewrite D;exact(Mapped i k Bi In)).
destruct Shape as[(N1&R0&P0)|(Rr&Np)].
- subst root.
assert(Pc:w2n pos<cap)by lia.
destruct(Yf51 s t tab next size stride keys nodes ord pos cap value ret M T V(proj2 Rs)Head ltac:(lia)Pc Lay Run)as(Dt&Post).
split;[exact Dt|].
assert(Nx:w2n(next+n2w 1)%w=2)by(rewrite Yf54 with(n:=dimword 64);lia).
assert(Px:w2n(pos+n2w 1)%w=1)by(rewrite Yf54 with(n:=dimword 64);lia).
exists(pos+n2w 1)%w,(next+n2w 1)%w,next,(fun _=>(n2w size*n2w 8)%w).
destruct Post as(Ot&Ht&Lt&St).
split;[split;[|exact(conj Ht(conj Lt St))]|].
+apply(Yf52 t nodes _(fun i=>i=next)_(fun _=>(n2w size*n2w 8)%w));[|reflexivity|exact Ot].
intros i;rewrite Nx;split;[intros B;apply word_eq_w2n;lia|intros ->;lia].
+split;[exact KN|split;[exact(Mt t Dt)|split;[right;split;[lia|lia]|split;[lia|split;[exists h;exact Ch|split;[exact Small|split;[exact Bsz|exact Width]]]]]]].
- assert(Nx1:w2n next+1<=cap)by lia.
assert(Pc:w2n pos<cap)by lia.
destruct(Yf4z s t tab keys nodes ord pos next root b(fun i=>0<w2n i<w2n next)tag size stride cap value ret Lay Head KN Mapped Nx1 Pc Small Bsz Width ltac:(intros i L;exact L)O Rr Rs M T K V Run)as(Dt& [Same|(bit&root' &Bb&Rr' &Post)]);split;try exact Dt.
+exists pos,next,root,tag;split;[exact Same|split;[exact KN|split;[exact(Mt t Dt)|split;[right;split;[exact Rr|exact Np]|split;[lia|split;[exists h;exact Ch|split;[exact Small|split;[exact Bsz|exact Width]]]]]]]].
+assert(Even2:w2n next+2<=cap)by lia.
assert(N1:w2n(next+n2w 1)%w=w2n next+1)by(apply Yf54 with(n:=dimword 64);lia).
assert(N2:w2n(next+n2w 1+n2w 1)%w=w2n next+2)by(rewrite Yf54 with(n:=dimword 64);try rewrite N1;lia).
assert(Px:w2n(pos+n2w 1)%w=w2n pos+1)by(apply Yf54 with(n:=dimword 64);lia).
exists(pos+n2w 1)%w,(next+n2w 1+n2w 1)%w,root',(Yl3 tag(next+n2w 1)%w next bit(n2w size*n2w 8)%w).
destruct Post as(Ot&Ht&Lt&St).
split;[split;[|exact(conj Ht(conj Lt St))]|].
*apply(Yf52 t nodes _(YkP(fun i=>0<w2n i<w2n next)(next+n2w 1)%w next)_(Yl3 tag(next+n2w 1)%w next bit(n2w size*n2w 8)%w));[|reflexivity|exact Ot].
intros i;unfold YkP;rewrite N2;split.
{ intros B;destruct(N.lt_ge_cases(w2n i)(w2n next))as[Lt'|Ge];[left;lia|right].
destruct(N.eq_dec(w2n i)(w2n next))as[E|Ne];[right;exact(word_eq_w2n _ _ E)|left;apply word_eq_w2n;lia]. }
{ intros[B|[->| ->]];lia. }
*split;[exact KN|split;[exact(Mt t Dt)|split;[right;split;[destruct Rr' as[->| ->];lia|lia]|split;[lia|split;[exists h;exact Ch|split;[exact Small|split;[exact Bsz|exact Width]]]]]]].
Qed.
End Q2b.
Module Q7P.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QT QN QU Qam Qao Qab Qa1 Qax Qib.
Open Scope N_scope.
Local Opaque Yi evaluate.
Import QrI QdP QZ QaH QcE.
Import asm.
Import QaM QlW QeU Qbc QQ QaR QfC Qqm QJ.
Import alignment.
Import Q9T QaBN Qbc Qae Qad Qej Qn4 QbA3 QhT Qbb QaH QaM Qam QU Qaz Qao Qd8 Qk1 QaK Qar QZ Qa6 Qaa Qr7 Qa1 QN QT QFQ Qnr QQ QbA1 QhR QeU.
Import Parameters SourceSemantics.
Import Qrw QoR QaDg QpY Qem QaZ.
Import QaDh QSu QaCC QDi QaAU Q2b QXj Qayq Qb9r Qayr QyN Qbc QQA Qem QQ QeL QaC4 QQd QNL Qab QrI QxM.
  Lemma Yf56 blocks(src dst:word 64):w2n dst+32*blocks<=w2n src ->w2n src+32*blocks<=dimword 64 ->YbZd blocks src dst.
Proof.
intros Before Room j k J K Same;apply(f_equal w2n)in Same;rewrite !Yo in Same by lia;lia.
Qed.
Lemma Yf57 {F}(s t:state 64 F)de se ne(src dst:word 64)blocks:code s=Yi ->eval s de=Some(ValWord dst) ->eval s se=Some(ValWord src) ->eval s ne=Some(ValWord(n2w(32*blocks))) ->32*blocks+32<dimword 64 ->aligned 3 src ->aligned 3 dst ->YbZd blocks src dst ->w2n dst+32*blocks<dimword 64 ->evaluate(copy_call de se ne,s)=(None,t) ->forall i lane,w2n i<blocks ->lane<4 ->memory t(YbZ dst i(n2w(8*lane)))=memory s(YbZ src i(n2w(8*lane))).
Proof.
intros C D S N Size As Ad Apart Room Run;destruct(YbM _ _ _ _ _ Run I)as(vs&pc&ls&sh&rv&u&Args&L&Call&_& ->).
cbn[extra.OPT_MMAP]in Args;rewrite D,S,N in Args;injection Args as<-.
unfold lookup_code in L;rewrite C,(proj2 scan_code_lookup)in L;destruct(_&&_)%bool in L;[injection L as<- <- <-|discriminate L].
lazymatch type of Call with evaluate(_,?st)=_=>set(entry:=st)in Call end.
destruct(YbZj blocks Size entry u src dst rv eq_refl eq_refl eq_refl As Ad Apart Room Call)as(_&Target).
intros i lane I L;change(memory u(YbZ dst i(n2w(8*lane)))=memory s(YbZ src i(n2w(8*lane)))).
rewrite !YbZk,Target by lia;reflexivity.
Qed.
Lemma Yf58 {F} k e q(s t:state 64 F)p bytes ret:code s=Yi ->Yn s p ->w2n p<=w2n Yy ->eval s e=Some(ValWord bytes) ->evaluate(DecCall k One(strlit "alloc") [e]q,s)=(Some(panSem.Return ret),t) ->exists(entry final:state 64 F)next,next=Yac p bytes/\locals entry=locals s|+ (k,ValWord p) /\ memory entry=memory s/\ code entry=Yi/\ Yn entry next/\ w2n p+w2n bytes<=w2n next/\ w2n next<=w2n Yy/\ evaluate(q,entry)=(Some(panSem.Return ret),final) /\ memory final=memory t/\globals final=globals t/\memaddrs entry=memaddrs s.
Proof.
intros C Hp Fit V E;destruct(Ybd _ _ _ _ _ _ _ _ E)as(vs&pc&ls&sh&val&z&final&A&L&Alloc&Tail& ->).
cbn[extra.OPT_MMAP]in A;rewrite V in A;injection A as<-.
unfold lookup_code in L;rewrite C,Yex in L;destruct(_&&_)%bool in L;[injection L as<- <- <-|discriminate L].
lazymatch type of Alloc with evaluate(_,?st)=_=>destruct(YdU st z bytes val C ltac:(reflexivity)Alloc)as(base&Start&Room&Lim& -> &Mem&G)end.
change(Yn s base)in Start;unfold Yn in Start,Hp;rewrite Hp in Start;injection Start as<-.
lazymatch type of Tail with evaluate(_,?st)=_=>exists st,final,(Yac p bytes)end.
repeat split;try reflexivity;try assumption.
- exact(eq_trans(evaluate_code_invariant _ _ _ _ Alloc)C).
- unfold Yn;cbn[set_var set_locals globals];rewrite G,FLOOKUP_UPDATE;reflexivity.
- exact(Room Fit).
- exact(proj1(evaluate_invariants _ _ _ _ Alloc)).
Qed.
  Lemma Yf59 {F} key off width q cap stride d(s t:state 64 F)(tab heap:word 64)ret:key<>strlit "t" ->key<>strlit "stride" ->key<>strlit "ncap" ->key<>strlit "nodecap" ->off+8<=88 ->(forall s:state 64 F,Yx0 s cap stride ->eval s width=Some(ValWord(n2w d))) -> (2*cap+1)*d<dimword 64 ->(cap+1)*d+32<dimword 64 ->w2n tab+88<=dimword 64 ->Yf4T s tab heap cap stride ->evaluate(YaaP key off width q,s)=(Some(panSem.Return ret),t) ->exists next(u v w fin:state 64 F),Yf4T w tab next cap stride/\next=Yac heap(n2w((2*cap+1)*d)) /\ w2n heap+(2*cap+1)*d<=w2n next/\memory u=memory s/\Ya u key heap/\Ya u(strlit "t")tab/\code u=Yi/\Yx0 u cap stride/\ evaluate(copy_call(Var Local key)(YeX off)(YaaO(strlit "nodecap")width),u)=(None,v) /\ (forall a,a<>(tab+n2w off)%w ->memory w a=memory v a) /\memory w(tab+n2w off)%w=panSem.Word heap/\ YdS u v(w2n heap)((cap+1)*d) /\memaddrs u=memaddrs s/\memaddrs w=memaddrs s/\ evaluate(q,w)=(Some(panSem.Return ret),fin) /\memory fin=memory t/\globals fin=globals t.
Proof.
intros Kt Ks Kn Kc Off Width Large Small Rt(Code&T&Loc&N&Hp&Limit)E.
destruct(Yf58 key _ _ s t heap _ ret Code Hp Limit(Yabp _ _ _ _ _ N(Width _ Loc))E)as(u&fin&next&Nx&Lu&Mu&Cu&Hu&Space&Lim&Run&Result&Gres&Du).
assert(U:Ya u(strlit "t")tab/\Yx0 u cap stride/\Ya u(strlit "ncap")(n2w(2*cap)) /\Ya u key heap).
{ destruct Loc as(Old&Str);unfold Yx0,Ya in*;rewrite Lu,!FLOOKUP_UPDATE;repeat split;repeat match goal with|-context[if decide ?P then _ else _]=>destruct(decide P)end;congruence. }
destruct U as(Tu&Locu&Nu&Dest).
destruct(YdE _ _ _ _ _(Ync(copy_call _ _ _)eq_refl)Run)as(v&Copy&Tail).
rewrite w2n_n2w,(N.mod_small _ _ Large)in Space.
assert(Room:w2n heap+(cap+1)*d<=dimword 64)by(pose proof(w2n_lt next);nia).
destruct(copy_call_range u v(Var Local key)(YeX off)_ heap((cap+1)*d)Cu Dest(YaaW _ _ _ _(proj1 Locu)(Width _ Locu))Small Room Copy)as(Lv&Outside).
assert(Gv:globals v=globals u)by exact(globals_check_sound _ YBQ(copy_call _ _ _)eq_refl u v _ Cu Copy).
assert(Tv:Ya v(strlit "t")tab)by(unfold Ya;rewrite Lv;exact Tu).
assert(Dv:Ya v key heap)by(unfold Ya;rewrite Lv;exact Dest).
destruct(YcY _ _ _ _ _ _ Tail)as(w&Put&End).
destruct(YbS _ _ _(Var Local key)_ _(Ybh v _ _(n2w off)Tv)Dv Put)as(_&Slot&Other).
destruct(Ybl _ _ _ _ Put)as(Lw&Gw).
assert(Tw:Ya w(strlit "t")tab)by(unfold Ya;rewrite Lw;exact Tv).
assert(Locw:Yx0 w cap stride)by(unfold Yx0,Ya in*;rewrite Lw,Lv;exact Locu).
assert(Nw:Ya w(strlit "ncap")(n2w(2*cap)))by(unfold Ya;rewrite Lw,Lv;exact Nu).
assert(Hw:Yn w next)by(unfold Yn;rewrite Gw,Gv;exact Hu).
assert(Cw:code w=Yi)by(rewrite(evaluate_code_invariant _ _ _ _ Put),(evaluate_code_invariant _ _ _ _ Copy);exact Cu).
assert(Dw:memaddrs w=memaddrs s)by(rewrite(proj1(evaluate_invariants _ _ _ _ Put)),(proj1(evaluate_invariants _ _ _ _ Copy));exact Du).
exists next,u,v,w,fin.
exact(conj(conj Cw(conj Tw(conj Locw(conj Nw(conj Hw Lim))))) (conj Nx(conj Space(conj Mu(conj Dest(conj Tu(conj Cu(conj Locu(conj Copy(conj Other(conj Slot(conj Outside(conj Du(conj Dw(conj End(conj Result Gres)))))))))))))))).
Qed.
Lemma Yf5A {F}(s t:state 64 F)ret:evaluate(YaaQ,s)=(Some(panSem.Return ret),t) ->globals t=globals s.
Proof.
intros E;destruct(YcY _ _ _ _ _ _ E)as(u&First&Tail).
destruct(YcY _ _ _ _ _ _ Tail)as(z&Put&Ret).
rewrite(YpX _ _ _ Ret);cbn[globals empty_locals set_locals].
rewrite(proj2(Ybl _ _ _ _ Put)),(proj2(Ybl _ _ _ _ First));reflexivity.
Qed.
  Theorem Yf5B {F}(s t:state 64 F)(tab heap nodes:word 64)cap stride ret:code s=Yi ->Ya s(strlit "t")tab ->Yn s heap ->w2n heap<=w2n Yy ->w2n Yy<=w2n tab ->w2n tab+88<=dimword 64 ->Yao s tab 80(n2w cap) ->Yao s tab 8(n2w stride) ->Yao s tab 40 nodes ->aligned 3 nodes ->YU tab 88 nodes((cap+1)*32) -> ((w2n Yy<=w2n nodes/\w2n nodes+(cap+1)*32<=dimword 64) \/w2n nodes+(cap+1)*32<=w2n heap) ->Yj8 cap stride ->Ykk cap stride ->evaluate(Yh guestFn_htab_grow,s)=(Some(panSem.Return ret),t) ->exists ns os hp,memory t(tab+n2w 32)%w=panSem.Word heap/\memory t(tab+n2w 40)%w=panSem.Word ns/\memory t(tab+n2w 48)%w=panSem.Word os/\ w2n heap+(2*cap+1)*stride<=w2n ns/\w2n ns+(2*cap+1)*32<=w2n os/\w2n os+(2*cap+1)*8<=w2n hp/\w2n hp<=w2n Yy/\ aligned 3 ns/\aligned 3 os/\aligned 3 hp/\Yn t hp/\ (forall i lane,w2n i<=cap ->lane<4 ->memory t(YbZ ns i(n2w(8*lane)))=memory s(YbZ nodes i(n2w(8*lane)))).
Proof.
intros Code T Hp Lim Hi Rt(D80&C80)(D8&C8)(D40&C40)An NH Place Fits Large E.
rewrite grow_shape in E;destruct(returned_decl _ _ _ _ _ _ _ E)as(old&z&R&Body& ->).
rewrite(Ydv _ _ _ _ T D80 C80)in R;injection R as<-.
destruct(returned_decl _ _ _ _ _ _ _ Body)as(v&u&V&Tail& ->).
cbn[YaaR eval extra.OPT_MMAP set_var set_locals locals]in V;rewrite FLOOKUP_UPDATE in V.
change(Some(ValWord((n2w cap:word 64)*n2w 2)%w)=Some v)in V;rewrite word_mul_n2w,N.mul_comm in V;injection V as<-.
lazymatch type of Tail with evaluate(_,?st)=_=>set(pre:=st)in*end.
assert(Tp:Ya pre(strlit "t")tab)by(unfold pre,Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;exact T).
destruct(returned_decl _ _ _ _ _ _ _ Tail)as(v&last&R&End& ->).
rewrite(Ydv pre tab 8 _ Tp D8 C8)in R;injection R as<-.
lazymatch type of End with evaluate(_,?st)=_=>set(e0:=st)in End end.
assert(E0:Yf4T e0 tab heap cap stride).
{ unfold Yf4T,Yx0,Ya,e0,pre;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;repeat split;auto. }
unfold YRq in End.
destruct(Yf59(strlit "keys")32(Var Local(strlit "stride"))_ cap stride stride e0 _ tab heap ret ltac:(discriminate)ltac:(discriminate)ltac:(discriminate)ltac:(discriminate)ltac:(lia)(fun st H=>proj2 H)(Large stride(or_introl eq_refl))(Fits stride(or_introl eq_refl))Rt E0 End)as(n1&u1&v1&w1&f1&E1&Nx1&Sp1&Mu1&Dk1&Tu1&Cu1&Lu1&Cp1&Oth1&Sl1&Out1&Du1&Dw1&End1&R1&G1).
destruct(Yf59(strlit "nodes")40(panLang.Const(n2w 32))_ cap stride 32 w1 _ tab n1 ret ltac:(discriminate)ltac:(discriminate)ltac:(discriminate)ltac:(discriminate)ltac:(lia)(fun st H=>eq_refl)(Large 32(or_intror(or_introl eq_refl)))(Fits 32(or_intror(or_introl eq_refl)))Rt E1 End1)as(n2&u2&v2&w2&f2&E2&Nx2&Sp2&Mu2&Dk2&Tu2&Cu2&Lu2&Cp2&Oth2&Sl2&Out2&Du2&Dw2&End2&R2&G2).
destruct(Yf59(strlit "order")48(panLang.Const(n2w 8))YaaQ cap stride 8 w2 f2 tab n2 ret ltac:(discriminate)ltac:(discriminate)ltac:(discriminate)ltac:(discriminate)ltac:(lia)(fun st H=>eq_refl)(Large 8(or_intror(or_intror eq_refl)))(Fits 8(or_intror(or_intror eq_refl)))Rt E2 End2)as(n3&u3&v3&w3&f3&E3&Nx3&Sp3&Mu3&Dk3&Tu3&Cu3&Lu3&Cp3&Oth3&Sl3&Out3&Du3&Dw3&End3&R3&G3).
pose proof E3 as(_&_&_&_&Hp3&Lim3).
pose proof E2 as(_&_&_&_&_&Lim2).
pose proof E1 as(_&_&_&_&_&Lim1).
assert(An1:aligned 3 n1)by(rewrite Nx1;apply aligned_align).
assert(An2:aligned 3 n2)by(rewrite Nx2;apply aligned_align).
assert(An3:aligned 3 n3)by(rewrite Nx3;apply aligned_align).
assert(Rn:w2n nodes+(cap+1)*32<=dimword 64)by(destruct Place as[[_ P]|P];[exact P|pose proof(w2n_lt heap);lia]).
assert(Fw:forall i lane,w2n i<=cap ->lane<4 ->forall base:word 64,w2n base+(cap+1)*32<=dimword 64 ->w2n(YbZ base i(n2w(8*lane)))=w2n base+w2n i*32+8*lane).
{ intros i lane I L base B;rewrite(Yr4 base i(n2w(8*lane))cap B I);[rewrite w2n_n2w,N.mod_small;[reflexivity|change(8*lane<18446744073709551616);lia]|rewrite w2n_n2w,N.mod_small;[lia|change(8*lane<18446744073709551616);lia]]. }
assert(Src:forall i lane,w2n i<=cap ->lane<4 ->memory w1(YbZ nodes i(n2w(8*lane)))=memory s(YbZ nodes i(n2w(8*lane)))).
{ intros i lane I L;pose proof(Fw i lane I L nodes Rn)as W.
rewrite Oth1,Out1,Mu1;[reflexivity| |].
- destruct Place as[[P _]|P];[right|left];lia.
- intro Eq;apply(f_equal w2n)in Eq;rewrite W,Yo in Eq by lia;unfold YU in NH;lia. }
assert(Disj:YbZd(cap+1)nodes n1).
{ destruct Place as[[P _]|P].
- apply Yf56;lia.
- apply YbZl;[lia|pose proof(w2n_lt Yy);lia]. }
clear Place NH.
assert(Fin:forall a,a<>(tab+n2w 16)%w ->a<>(tab+n2w 80)%w ->memory last a=memory w3 a).
{ intros a A16 A80;rewrite<-R1,<-R2,<-R3;exact(Yf4X w3 f3 tab n3 cap stride ret E3 End3 a A16 A80). }
assert(Off:forall a b,a<88 ->b<88 ->a<>b ->(tab+n2w a)%w<>(tab+n2w b)%w).
{ intros a b A B D Eq;apply Ydy in Eq;[contradiction|change(dimword 64)with 18446744073709551616;lia..]. }
assert(High:forall off,off<88 ->w2n Yy<=w2n(tab+n2w off)%w)by(intros off O;rewrite Yo by lia;lia).
assert(Read40:eval u2(YeX 40)=Some(ValWord nodes)).
{ apply(Ydv u2 tab 40 nodes Tu2);[rewrite Du2,Dw1;exact D40|].
pose proof(High 40 ltac:(lia)).
unfold Yj;rewrite Mu2;rewrite Oth1 by(apply Off;lia);rewrite Out1 by lia;rewrite Mu1;exact C40. }
assert(Amount:eval u2(YaaO(strlit "nodecap")(panLang.Const(n2w 32)))=Some(ValWord(n2w(32*(cap+1))))).
{ rewrite N.mul_comm;exact(YaaW u2(panLang.Const(n2w 32))cap 32(proj1 Lu2)eq_refl). }
pose proof(Yf57 u2 v2(Var Local(strlit "nodes"))(YeX 40)_ nodes n1(cap+1)Cu2 Dk2 Read40 Amount ltac:(pose proof(Fits 32(or_intror(or_introl eq_refl)));lia)An An1 Disj ltac:(pose proof(w2n_lt Yy);lia)Cp2)as Copied.
exists n1,n2,n3.
split;[|split;[|split;[|split;[lia|split;[lia|split;[lia|split;[exact Lim3|split;[exact An1|split;[exact An2|split;[exact An3|split]]]]]]]]]].
- pose proof(High 32 ltac:(lia));change(memory last(tab+n2w 32)%w=panSem.Word heap).
rewrite Fin by(apply Off;lia);rewrite Oth3 by(apply Off;lia);rewrite Out3 by lia;rewrite Mu3;rewrite Oth2 by(apply Off;lia);rewrite Out2 by lia;rewrite Mu2;exact Sl1.
- pose proof(High 40 ltac:(lia));change(memory last(tab+n2w 40)%w=panSem.Word n1).
rewrite Fin by(apply Off;lia);rewrite Oth3 by(apply Off;lia);rewrite Out3 by lia;rewrite Mu3;exact Sl2.
- change(memory last(tab+n2w 48)%w=panSem.Word n2);rewrite Fin by(apply Off;lia);exact Sl3.
- unfold Yn;change(FLOOKUP(globals last)(strlit "heap_ptr")=Some(ValWord n3)).
rewrite<-G1,<-G2,<-G3,(Yf5A w3 f3 ret End3);exact Hp3.
- intros i lane I L;pose proof(Fw i lane I L n1 ltac:(pose proof(w2n_lt Yy);lia))as W.
assert(Ne:forall off,off<88 ->YbZ n1 i(n2w(8*lane))<>(tab+n2w off)%w)by(intros off O Eq;apply(f_equal w2n)in Eq;rewrite W,Yo in Eq by lia;lia).
change(memory last(YbZ n1 i(n2w(8*lane)))=memory s(YbZ nodes i(n2w(8*lane)))).
rewrite Fin by(apply Ne;lia);rewrite Oth3 by(apply Ne;lia);rewrite Out3 by lia;rewrite Mu3;rewrite Oth2 by(apply Ne;lia).
rewrite(Copied i lane ltac:(lia)L),Mu2;exact(Src i lane I L).
Qed.
  Lemma Yf5C(nodes i:word 64)cap k:sourceBase<=w2n nodes ->w2n nodes+(cap+1)*32<=2952790016 ->aligned 3 nodes=true ->w2n i<=cap ->List.In k[0;8;16;24] ->ordinaryDomain(YbZ nodes i(n2w k)).
Proof.
intros Lo Hi Al Ix K.
assert(Kb:k<32)by(cbn in K;lia).
assert(W:w2n(YbZ nodes i(n2w k))=w2n nodes+w2n i*32+k).
{ rewrite(Yr4 nodes i(n2w k)cap);[rewrite w2n_n2w,N.mod_small;[reflexivity|change(k<18446744073709551616);lia]|change(dimword 64)with 18446744073709551616;lia|exact Ix|rewrite w2n_n2w,N.mod_small;[exact Kb|change(k<18446744073709551616);lia]]. }
apply Y5l;[rewrite W;lia|rewrite W,YeU7;lia|].
apply aligned_iff;rewrite W;apply aligned_iff in Al;change(w2n nodes mod 8=0)in Al;change((w2n nodes+w2n i*32+k)mod 8=0).
assert(K8:k mod 8=0)by(cbn in K;destruct K as[<-|[<-|[<-|[<-|[]]]]];reflexivity).
rewrite N.Div0.add_mod,(N.Div0.add_mod(w2n nodes)),Al,K8,N.add_0_l.
replace(w2n i*32)with((w2n i*4)*8)by lia;rewrite N.Div0.mod_mul;reflexivity.
Qed.
  Lemma Yf5D {F}(s t:state 64 F)nodes ns bits live tag: (forall j k,live j ->(k=8 \/k=16 \/k=24) ->memory t(YbZ ns j(n2w k))=memory s(YbZ nodes j(n2w k))) -> (forall j k,live j ->(k=8 \/k=16 \/k=24) ->memaddrs t(YbZ ns j(n2w k))) ->YqP s nodes bits live tag ->YqP t ns bits live tag.
Proof.
intros Keep Dom O i L;destruct(O i L)as((V&_) &W&E).
split;[split;[unfold YfR;rewrite Keep by auto;exact V|apply Dom;auto]|split;[exact W|intros Ne]].
destruct(E Ne)as(l&h& (Vl&_) & (Vh&_) &Ll&Lh);exists l,h.
split;[split;[unfold YfR;rewrite Keep by auto;exact Vl|apply Dom;auto]|split;[split;[unfold YfR;rewrite Keep by auto;exact Vh|apply Dom;auto]|auto]].
Qed.
Definition Yf5E {F}(t:state 64 F)(tab heap ns os hp:word 64)cap stride:=memory t(tab+n2w 32)%w=panSem.Word heap/\memory t(tab+n2w 40)%w=panSem.Word ns/\memory t(tab+n2w 48)%w=panSem.Word os/\ w2n heap+(2*cap+1)*stride<=w2n ns/\w2n ns+(2*cap+1)*32<=w2n os/\w2n os+(2*cap+1)*8<=w2n hp/\w2n hp<=w2n Yy/\ aligned 3 ns/\aligned 3 os/\aligned 3 hp/\Yn t hp.
Lemma Yf5F {F}(s t:state 64 F)(tab heap nodes:word 64)cap stride:code s=Yi ->Ya s(strlit "t")tab ->Yn s heap ->w2n heap<=w2n Yy ->w2n Yy<=w2n tab ->w2n tab+88<=dimword 64 ->Yao s tab 80(n2w cap) ->Yao s tab 8(n2w stride) ->Yao s tab 40 nodes ->aligned 3 nodes ->YU tab 88 nodes((cap+1)*32) -> ((w2n Yy<=w2n nodes/\w2n nodes+(cap+1)*32<=dimword 64) \/w2n nodes+(cap+1)*32<=w2n heap) ->Yj8 cap stride ->Ykk cap stride ->evaluate(Yvb,s)=(None,t) ->exists ns os hp,Yf5E t tab heap ns os hp cap stride/\ (forall i lane,w2n i<=cap ->lane<4 ->memory t(YbZ ns i(n2w(8*lane)))=memory s(YbZ nodes i(n2w(8*lane)))).
Proof.
intros Code T Hp Lim Hi Rt S80 S8 S40 An NH Place Fit Large E.
destruct(YbM _ _ _ _ _ E Logic.I)as(vs&pc&ls&rt&ret&mid&Args&Look&Body&_& ->).
cbn[extra.OPT_MMAP eval]in Args;rewrite T in Args;injection Args as<-.
assert(Fn:FLOOKUP Yi(strlit "htab_grow")=Some([(strlit "t",One)],(Yh guestFn_htab_grow,One)))by(vm_compute;reflexivity).
unfold lookup_code in Look;rewrite Code in Look;rewrite Fn in Look.
destruct(_&&_)%bool in Look;[|discriminate Look].
injection Look as BP LS RT;subst pc ls rt.
lazymatch type of Body with evaluate(_,?st)=_=>set(en:=st)in Body end.
destruct(Yf5B en mid tab heap nodes cap stride ret Code eq_refl Hp Lim Hi Rt S80 S8 S40 An NH Place Fit Large Body)as(ns&os&hp&A&B&C&D&G&H&I&J&K&L&M&Copy).
exists ns,os,hp;exact(conj(conj A(conj B(conj C(conj D(conj G(conj H(conj I(conj J(conj K(conj L M))))))))))Copy).
Qed.
Lemma Yf5G {F}(s t:state 64 F)r:code s=Yi ->evaluate(YabY,s)=(r,t) ->globals t=globals s.
Proof. intros C E;exact(globals_check_sound _ YBQ YabY eq_refl s t _ C E). Qed.
  Theorem Yf5H {F}(s t:state 64 F)(tab heap nodes next:word 64)cap stride ret:code s=Yi ->Ya s(strlit "t")tab ->Ydt s tab(n2w 0)next cap stride ->Yao s tab 40 nodes ->Yn s heap ->w2n heap<=w2n Yy ->w2n Yy<=w2n tab ->w2n tab+88<=dimword 64 ->cap<dimword 64 ->cap<w2n next ->aligned 3 nodes ->YU tab 88 nodes((cap+1)*32) -> ((w2n Yy<=w2n nodes/\w2n nodes+(cap+1)*32<=dimword 64) \/w2n nodes+(cap+1)*32<=w2n heap) ->Yj8 cap stride ->Ykk cap stride ->evaluate(Yh guestFn_htab_new_node,s)=(Some(panSem.Return ret),t) ->ret=ValWord next/\Ydt t tab(n2w 0)(next+n2w 1)%w(2*cap)stride/\memaddrs t=memaddrs s/\ (forall off,List.In off[0;24;56] ->memory t(tab+n2w off)%w=memory s(tab+n2w off)%w) /\ exists ns os hp,Yf5E t tab heap ns os hp cap stride/\ (forall i lane,w2n i<=cap ->lane<4 ->memory t(YbZ ns i(n2w(8*lane)))=memory s(YbZ nodes i(n2w(8*lane)))).
Proof.
intros Code T Head S40 Hp Lim Hi Rt Small Grow An NH Place Fit Large Run.
pose proof(proj1(evaluate_invariants _ _ _ _ Run))as Dall.
destruct(Head _ _(or_introl eq_refl))as(Df&F0).
destruct(Head _ _(or_intror(or_introl eq_refl)))as(Dn&Nv).
rewrite Yaba in Run;destruct(returned_decl _ _ _ _ _ _ _ Run)as(f&last&Read&Body& ->).
rewrite(Ydv _ _ _ _ T Df F0)in Read;injection Read as<-.
set(one:=set_var(strlit "f") (ValWord(n2w 0))s)in*.
assert(T1:Ya one(strlit "t")tab)by(apply Yat;[discriminate|exact T]).
assert(G:eval one YI8=Some(ValWord(n2w 0)))by(unfold one;cbn[YI8 eval set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity).
apply(YaZ5 _ _ _ _ _ _ G)in Body.
destruct(returned_decl _ _ _ _ _ _ _ Body)as(n&finish&Read&Tail& ->).
change(eval one(YeX 64)=Some n)in Read;rewrite(Ydv _ _ _ _ T1 Dn Nv)in Read;injection Read as<-.
set(two:=set_var(strlit "next") (ValWord next)one)in*.
assert(T2:Ya two(strlit "t")tab)by(apply Yat;[discriminate|exact T1]).
destruct(YdE _ _ _ _ _(fun a b r R=>QcE.YiI(If YA2 Yvb panLang.Skip)eq_refl a b _ R)Tail)as(u&Guard&End).
destruct(Head 80 _(or_intror(or_intror(or_introl eq_refl))))as(Dc&C).
destruct(Head 8 _(or_intror(or_intror(or_intror eq_refl))))as(Ds&S).
assert(Test:eval two YA2=Some(ValWord(n2w 1))).
{ unfold YA2;cbn[eval];rewrite(Ydv two tab 80 _ T2 Dc C).
assert(I:Ya two(strlit "next")next)by apply YaT;rewrite I;cbn[ValWord word_cmp];rewrite word_lo_w2n,w2n_n2w,N.mod_small by exact Small.
destruct(N.ltb_spec cap(w2n next));[reflexivity|lia]. }
rewrite evaluate_eqn in Guard;cbn[evaluate_body]in Guard;rewrite Test in Guard.
change(evaluate(Yvb,two)=(None,u))in Guard.
destruct(Yf4f two u tab heap cap stride next Code T2 Hp Lim Hi Rt Head(proj1 S40)Fit Large Guard)as(Tu&Hu&_&Frame).
destruct(Yf5F two u tab heap nodes cap stride Code T2 Hp Lim Hi Rt(conj Dc C)(conj Ds S)S40 An NH Place Fit Large Guard)as(ns&os&hp&Arr&Copy).
destruct(Yac1 u finish tab next(2*cap)stride ret Tu Hu End)as(Ret&Hf).
pose proof(YbjY u finish tab next ret Tu(Hu 64 _(or_intror(or_introl eq_refl)))End)as Fin.
assert(Cu:code u=Yi)by exact(eq_trans(evaluate_code_invariant _ _ _ _ Guard)Code).
pose proof(Yf5G u finish _ Cu End)as Gf.
assert(Off:forall a b,a<88 ->b<88 ->a<>b ->(tab+n2w a)%w<>(tab+n2w b)%w).
{ intros a b A B D Eq;apply Ydy in Eq;[contradiction|change(dimword 64)with 18446744073709551616;lia..]. }
pose proof Arr as(A32&A40&A48&B1&B2&B3&B4&Al1&Al2&Al3&Hpu).
change(ret=ValWord next/\Ydt finish tab(n2w 0)(next+n2w 1)%w(2*cap)stride/\memaddrs finish=memaddrs s/\ (forall off,List.In off[0;24;56] ->memory finish(tab+n2w off)%w=memory s(tab+n2w off)%w) /\ exists ns os hp,Yf5E finish tab heap ns os hp cap stride/\ (forall i lane,w2n i<=cap ->lane<4 ->memory finish(YbZ ns i(n2w(8*lane)))=memory s(YbZ nodes i(n2w(8*lane))))).
split;[exact Ret|split;[exact Hf|split;[exact Dall|split]]].
- intros off In;rewrite Fin by(apply Off;cbn in In;lia).
change(memory u(tab+n2w off)%w=memory two(tab+n2w off)%w);apply Frame;[rewrite Yo by(cbn in In;lia);lia|].
intros o O;apply Off;unfold YHb in O;cbn in In;lia.
- exists ns,os,hp;split.
+refine(conj _(conj _(conj _(conj B1(conj B2(conj B3(conj B4(conj Al1(conj Al2(conj Al3 _)))))))))).
*rewrite Fin by(apply Off;lia);exact A32.
*rewrite Fin by(apply Off;lia);exact A40.
*rewrite Fin by(apply Off;lia);exact A48.
*unfold Yn;rewrite Gf;exact Hpu.
+intros i lane I L;rewrite Fin;[exact(Copy i lane I L)|].
intro Eq;apply(f_equal w2n)in Eq.
rewrite(Yr4 ns i(n2w(8*lane))(2*cap))in Eq;[|pose proof(w2n_lt Yy);lia|lia|rewrite w2n_n2w,N.mod_small;[lia|change(8*lane<18446744073709551616);lia]].
rewrite Yo in Eq by lia;rewrite w2n_n2w,N.mod_small in Eq by(change(8*lane<18446744073709551616);lia);pose proof(w2n_lt Yy);lia.
Qed.
  Theorem Yf5I {F}(s t:state 64 F)(tab heap nodes next bit:word 64)cap stride ret bits live tag:mapped s ->Ya s(strlit "t")tab ->Ya s(strlit "bit")bit ->Ydt s tab(n2w 0)next cap stride ->Yao s tab 40 nodes ->Yn s heap ->sourceBase<=w2n heap ->w2n heap<=w2n Yy ->w2n Yy<=w2n tab ->w2n tab+88<=dimword 64 ->cap<w2n next ->w2n next<=2*cap ->2*cap<dimword 64 ->aligned 3 nodes ->YU tab 88 nodes((cap+1)*32) -> ((w2n Yy<=w2n nodes/\w2n nodes+(cap+1)*32<=dimword 64) \/w2n nodes+(cap+1)*32<=w2n heap) ->Yj8 cap stride ->Ykk cap stride -> (forall i,live i ->w2n i<=cap) ->YqP s nodes bits live tag ->evaluate(Yh guestFn_htab_new_internal,s)=(Some(panSem.Return ret),t) ->ret=ValWord next/\Ydt t tab(n2w 0)(next+n2w 1)%w(2*cap)stride/\memaddrs t=memaddrs s/\ (forall off,List.In off[0;24;56] ->memory t(tab+n2w off)%w=memory s(tab+n2w off)%w) /\ exists ns os hp,Yf5E t tab heap ns os hp cap stride/\YqP t ns bits live tag/\ Ylx t ns next 24 bit/\(forall k,List.In k[0;8;16;24] ->memaddrs t(YbZ ns next(n2w k))).
Proof.
intros M T Bit Head S40 Hp Base Lim Hi Rt Grow Bn Small An NH Place Fit Large Bound O Run.
change(evaluate(DecCall(strlit "n")One(strlit "htab_new_node")[Var Local(strlit "t")]Y5t,s)=(Some(panSem.Return ret),t))in Run.
destruct(Ybd _ _ _ _ _ _ _ _ Run)as(vs&pc&ls&sh&id&z&fin&A&L&Node&Tail& ->).
cbn[extra.OPT_MMAP eval]in A;rewrite T in A;injection A as<-.
assert(Fn:FLOOKUP Yi(strlit "htab_new_node")=Some([(strlit "t",One)],(Yh guestFn_htab_new_node,One)))by(vm_compute;reflexivity).
unfold lookup_code in L;rewrite(proj1 M),Fn in L;destruct(_&&_)%bool in L;[injection L as<- <- <-|discriminate L].
lazymatch type of Node with evaluate(_,?st)=_=>set(entry:=st)in*end.
lazymatch type of Tail with evaluate(_,?st)=_=>set(pre:=st)in*end.
destruct(Yf5H entry z tab heap nodes next cap stride id(proj1 M)eq_refl Head S40 Hp Lim Hi Rt ltac:(lia)Grow An NH Place Fit Large Node)as(-> &Hz&Dz&Kz&ns&os&hp&Arr&Copy).
pose proof Arr as(A32&A40&A48&B1&B2&B3&B4&Al1&Al2&Al3&Hpz).
assert(Tp:Ya pre(strlit "t")tab)by(apply Yat;[discriminate|exact T]).
assert(Bp:Ya pre(strlit "bit")bit)by(apply Yat;[discriminate|exact Bit]).
assert(Nsp:Yao pre tab 40 ns).
{ split;[change(memaddrs z(tab+n2w 40)%w);rewrite Dz;exact(proj1 S40)|exact A40]. }
destruct(YbbW pre fin tab ns next bit ret Tp(YaT _ _ _)Bp Nsp Tail)as(Id&Doms&Writes).
pose proof(proj1(evaluate_invariants _ _ _ _ Tail))as Dfin.
assert(Rn:w2n ns+(2*cap+1)*32<=dimword 64)by(pose proof(w2n_lt Yy);lia).
assert(Out:forall c,w2n Yy<=w2n c ->~YWQ ns next c).
{ intros c High(k&In&E);subst c;rewrite(Yr4 ns next(n2w k)(2*cap)Rn Bn)in High; [rewrite w2n_n2w,N.mod_small in High;[cbn in In;lia|change(k<18446744073709551616);cbn in In;lia]|rewrite w2n_n2w,N.mod_small;[cbn in In;lia|change(k<18446744073709551616);cbn in In;lia]]. }
assert(Hfield:forall off,off<88 ->w2n Yy<=w2n(tab+n2w off)%w)by(intros off Oo;rewrite Yo by lia;lia).
assert(Dall:memaddrs fin=memaddrs s)by(rewrite Dfin;exact Dz).
change(ret=ValWord next/\Ydt fin tab(n2w 0)(next+n2w 1)%w(2*cap)stride/\memaddrs fin=memaddrs s/\ (forall off,List.In off[0;24;56] ->memory fin(tab+n2w off)%w=memory s(tab+n2w off)%w) /\ exists ns os hp,Yf5E fin tab heap ns os hp cap stride/\YqP fin ns bits live tag/\ Ylx fin ns next 24 bit/\(forall k,List.In k[0;8;16;24] ->memaddrs fin(YbZ ns next(n2w k)))).
assert(HK:forall off,off<88 ->memory fin(tab+n2w off)%w=memory z(tab+n2w off)%w)by(intros off Oo;rewrite Writes,YVl by exact(Out _(Hfield off Oo));reflexivity).
split;[exact Id|split;[|split;[exact Dall|split]]].
- apply(header_transfer z fin);[exact Dfin|intros off In;apply HK;cbn in In;lia|exact Hz].
- intros off In;rewrite HK by(cbn in In;lia);exact(Kz off In).
- assert(Cp:code pre=Yi)by exact(eq_trans(evaluate_code_invariant _ _ _ _ Node)(proj1 M)).
pose proof(globals_check_sound _ YBQ Y5t eq_refl pre fin _ Cp Tail)as Gfin.
exists ns,os,hp;split;[|split;[|split]].
+refine(conj _(conj _(conj _(conj B1(conj B2(conj B3(conj B4(conj Al1(conj Al2(conj Al3 _)))))))))); [rewrite HK by lia;exact A32|rewrite HK by lia;exact A40|rewrite HK by lia;exact A48|unfold Yn;rewrite Gfin;exact Hpz].
+apply(Yf5D s fin nodes ns bits live tag);[|intros j k Lj K|exact O].
*intros j k Lj K.
assert(Bj:w2n j<=cap)by exact(Bound j Lj).
assert(Nj:~YWQ ns next(YbZ ns j(n2w k))).
{ intros(o&In&E);destruct(Yf4n ns j next(2*cap)k o Rn ltac:(lia)Bn ltac:(lia)ltac:(cbn in In;lia)E)as(Ej&_);subst j;lia. }
rewrite Writes,YVl by exact Nj.
change(memory z(YbZ ns j(n2w k))=memory s(YbZ nodes j(n2w k))).
destruct K as[->|[->| ->]];[exact(Copy j 1 Bj ltac:(lia))|exact(Copy j 2 Bj ltac:(lia))|exact(Copy j 3 Bj ltac:(lia))].
*rewrite Dall,(proj2 M);apply(Yf5C ns j(2*cap)k);[lia|rewrite<-YF0;lia|exact Al1|pose proof(Bound j Lj);lia|destruct K as[->|[->| ->]];cbn;auto].
+split;[unfold YfR;rewrite Writes;unfold initialized_word,YbW0|rewrite Dfin;exact(Doms 24 ltac:(cbn;auto 5))].
destruct(decide(_=YbZ ns next(n2w 24)))as[_|Ne];[reflexivity|contradiction].
+intros k In;rewrite Dfin;exact(Doms k In).
Qed.
  Theorem Yf5J {F}(s t:state 64 F)(tab keys nodes ord pos next n p bit root heap:word 64)size stride cap value ret live tag:Ynt s tab keys nodes ord pos size stride cap ->Ydt s tab(n2w 0)next cap stride ->YU keys((cap+1)*stride)nodes((cap+1)*32) ->w2n next=cap ->1<=cap ->w2n pos<cap ->2*cap<dimword 64 ->Yn s heap ->sourceBase<=w2n heap ->w2n heap<=w2n Yy ->w2n Yy<=w2n tab ->aligned 3 nodes -> ((w2n Yy<=w2n nodes/\w2n nodes+(cap+1)*32<=dimword 64) \/w2n nodes+(cap+1)*32<=w2n heap) ->Yj8 cap stride ->Ykk cap stride -> (forall i,live i ->0<w2n i<w2n next) ->YqP s nodes(n2w size*n2w 8)%w live tag ->live n ->(p=n2w 0 \/live p) ->w2n bit<w2n(n2w size*n2w 8:word 64) ->Yao s tab 56 root ->mapped s ->Ya s(strlit "t")tab ->Ya s(strlit "d")bit ->FLOOKUP(locals s)(strlit "value")=Some(Val value) ->Ya s(strlit "n")n ->Ya s(strlit "p")p ->evaluate(Ykg,s)=(Some(panSem.Return ret),t) ->exists ns os hp,Yf5E t tab heap ns os hp cap stride/\ YqP t ns(n2w size*n2w 8)%w(YkP live(next+n2w 1)%w next)(Yl3 tag(next+n2w 1)%w next bit(n2w size*n2w 8)%w) /\ Ydt t tab(n2w 0)(next+n2w 1+n2w 1)%w(2*cap)stride/\Ynt t tab heap ns os(pos+n2w 1)%w size stride(2*cap) /\ (Yao t tab 56 root \/Yao t tab 56(next+n2w 1)%w) /\memaddrs t=memaddrs s.
Proof.
intros Lay Head KN Nx Cap1 Ps Small Hp Base Lim Hi An Place Fit Large Live O Ln Lp Bb Root M T Bit V N P Run.
pose proof Lay as(Dist&KH&_&Width&_&Rk&_&_&_&Ns&_).
pose proof Dist as(Rt&Rn&Ro&NH&OH&NO).
assert(Sep:Yv1 tab nodes cap)by(unfold Yv1;unfold YU in NH;lia).
assert(Off:forall a b,a<88 ->b<88 ->a<>b ->(tab+n2w a)%w<>(tab+n2w b)%w).
{ intros a b A B D E;apply Ydy in E;[contradiction|change(dimword 64)with 18446744073709551616;lia..]. }
assert(Ni:w2n(next+n2w 1)%w=w2n next+1).
{ rewrite<-(n2w_w2n next)at 1;rewrite word_add_n2w,w2n_n2w,N.mod_small;[reflexivity|lia]. }
assert(Bits:w2n bit<=w2n(n2w size*n2w 8:word 64))by lia.
change Ykg with(DecCall(strlit "nl")One(strlit "htab_new_leaf")[Var Local(strlit "t");Var Local(strlit "key");Var Local(strlit "value")]Ypm)in Run.
destruct(Ybd _ _ _ _ _ _ _ _ Run)as(vs&pc&ls&sh&id&z&fin&Args&Look&Call&Tail& ->).
cbn[extra.OPT_MMAP eval]in Args;rewrite T,V in Args;destruct(FLOOKUP(locals s)(strlit "key"));[injection Args as<-|discriminate Args].
assert(Fn:FLOOKUP Yi(strlit "htab_new_leaf")=Some([(strlit "t",One);(strlit "key",One);(strlit "value",One)],(Yh guestFn_htab_new_leaf,One)))by(vm_compute;reflexivity).
unfold lookup_code in Look;rewrite(proj1 M),Fn in Look;destruct(_&&_)%bool in Look;[injection Look as<- <- <-|discriminate Look].
lazymatch type of Call with evaluate(_,?st)=_=>set(entry:=st)in*end.
assert(B:w2n next<=cap)by lia.
assert(LiveB:forall i,live i ->w2n i<=cap/\i<>next)by(intros i L;destruct(Live i L);split;[lia|intro E;subst;lia]).
pose proof(Yf4r entry z tab next size stride keys nodes ord pos cap value id _ live tag M eq_refl eq_refl Head B Ps Lay KN LiveB O Call)as Lz.
destruct(YeU1 entry z tab next size stride keys nodes ord pos cap value id M eq_refl eq_refl Head B Ps Lay Call)as(V24&_& -> &Gz&Next&Layout).
pose proof(proj1(evaluate_invariants _ _ _ _ Call))as Dz.
destruct(YeTu tab nodes ord cap next pos Dist B ltac:(lia))as(Hd&Ho&_).
assert(R56:Yao z tab 56 root).
{ split;[change(memaddrs z(tab+n2w 56)%w);rewrite Dz;exact(proj1 Root)|].
unfold Yj;rewrite(Yf3l entry z tab next size stride keys nodes ord pos cap value(ValWord next)M eq_refl eq_refl Head B Ps Lay Call);[exact(proj2 Root)| | | | |].
- assert(Nm:w2n next*stride<=cap*stride)by(apply N.mul_le_mono_r;exact B).
rewrite Yo by lia;unfold YU in KH;destruct KH as[KH|KH];[left;lia|right;nia].
- intros(off&In&Eq);refine(Hd 56(n2w off)ltac:(lia)_ Eq);rewrite w2n_n2w,N.mod_small;[cbn in In;lia|change(off<18446744073709551616);cbn in In;lia].
- exact(Ho 56 ltac:(lia)).
- exact(Off 56 24 ltac:(lia)ltac:(lia)ltac:(lia)).
- exact(Off 56 64 ltac:(lia)ltac:(lia)ltac:(lia)). }
lazymatch type of Tail with evaluate(_,?st)=_=>set(pre:=st)in*end.
change Ypm with(DecCall(strlit "ni")One(strlit "htab_new_internal")[Var Local(strlit "t");Var Local(strlit "d")]Yvd)in Tail.
destruct(Ybd _ _ _ _ _ _ _ _ Tail)as(vs2&pc2&ls2&sh2&id2&z2&fin2&Args2&Look2&Call2&Tail2& ->).
assert(Tp:Ya pre(strlit "t")tab)by(apply Yat;[discriminate|exact T]).
assert(Dp:Ya pre(strlit "d")bit)by(apply Yat;[discriminate|exact Bit]).
cbn[extra.OPT_MMAP eval]in Args2;rewrite Tp,Dp in Args2;injection Args2 as<-.
assert(Fn2:FLOOKUP Yi(strlit "htab_new_internal")=Some([(strlit "t",One);(strlit "bit",One)],(Yh guestFn_htab_new_internal,One)))by(vm_compute;reflexivity).
assert(Cp:code pre=Yi)by exact(eq_trans(evaluate_code_invariant _ _ _ _ Call)(proj1 M)).
unfold lookup_code in Look2;rewrite Cp,Fn2 in Look2;destruct(_&&_)%bool in Look2;[injection Look2 as<- <- <-|discriminate Look2].
lazymatch type of Call2 with evaluate(_,?st)=_=>set(entry2:=st)in*end.
pose proof Layout as(_&_&_&_&_&_&L0z&L8z&L32z&Nsz&L24z&L48z).
assert(M2:mapped entry2)by exact(YI _ entry _ _ Call M).
assert(Hp2:Yn entry2 heap)by(unfold Yn;change(FLOOKUP(globals z)(strlit "heap_ptr")=Some(ValWord heap));rewrite Gz;exact Hp).
assert(Bd:forall i,live i ->w2n i<=cap)by(intros i L;destruct(Live i L);lia).
assert(Gr:cap<w2n(next+n2w 1)%w)by lia.
destruct(Yf5I entry2 z2 tab heap nodes(next+n2w 1)%w bit cap stride id2(n2w size*n2w 8)%w live tag M2 eq_refl eq_refl Next Nsz Hp2 Base Lim Hi Rt Gr ltac:(lia)Small An NH Place Fit Large Bd Lz Call2)as(-> &Hz2&Dz2&Kz2&ns&os&hp&Arr&Lns&Vni&Dni).
assert(Lone:YqP z nodes(n2w size*n2w 8)%w(fun i=>i=next)(fun _=>(n2w size*n2w 8)%w)).
{ intros i ->;split;[exact V24|split;[lia|intros Ne;contradiction]]. }
destruct(Yf5I entry2 z2 tab heap nodes(next+n2w 1)%w bit cap stride(ValWord(next+n2w 1)%w)(n2w size*n2w 8)%w(fun i=>i=next)(fun _=>(n2w size*n2w 8)%w)M2 eq_refl eq_refl Next Nsz Hp2 Base Lim Hi Rt Gr ltac:(lia)Small An NH Place Fit Large ltac:(intros i ->;lia)Lone Call2)as(_&_&_&_&ns' &os' &hp' &Arr' &Lnl&_&_).
assert(Ens:ns'=ns)by(pose proof(proj1(proj2 Arr))as X;pose proof(proj1(proj2 Arr'))as Y;rewrite X in Y;injection Y as ->;reflexivity).
subst ns'.
assert(Vnl:Ylx z2 ns next 24(n2w size*n2w 8)%w)by exact(proj1(Lnl next eq_refl)).
pose proof Arr as(A32&A40&A48&B1&B2&B3&B4&Al1&Al2&Al3&Hpz).
pose proof(proj1(evaluate_invariants _ _ _ _ Call2))as Dz2'.
lazymatch type of Tail2 with evaluate(_,?st)=_=>set(pre2:=st)in*end.
assert(Tp2:Ya pre2(strlit "t")tab)by(unfold Ya,pre2,pre;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;exact T).
assert(Ns3:Yao pre2 tab 40 ns).
{ split;[change(memaddrs z2(tab+n2w 40)%w);rewrite Dz2;change(memaddrs entry2(tab+n2w 40)%w);exact(proj1 Nsz)|exact A40]. }
assert(Sep2:Yv1 tab ns(2*cap))by(unfold Yv1;pose proof(w2n_lt Yy);lia).
assert(Bn:w2n n<=cap)by(destruct(Live n Ln);lia).
assert(Bp:w2n p<=cap)by(destruct Lp as[->|L];[change(0<=cap);lia|destruct(Live p L);lia]).
assert(NiNl:(next+n2w 1)%w<>next)by(intro E;apply(f_equal w2n)in E;lia).
assert(NiN:(next+n2w 1)%w<>n)by(intro E;destruct(Live n Ln);apply(f_equal w2n)in E;lia).
assert(NlN:next<>n)by(intro E;destruct(Live n Ln);subst;lia).
assert(NiP:(next+n2w 1)%w<>p)by(intro E;destruct Lp as[->|L];apply(f_equal w2n)in E;[change(w2n(n2w 0:word 64))with 0 in E;lia|destruct(Live p L);lia]).
assert(FNi:~live(next+n2w 1)%w)by(intro L;destruct(Live _ L);lia).
assert(FNl:~live next)by(intro L;destruct(Live _ L);lia).
assert(LzP:YqP pre2 ns(n2w size*n2w 8)%w live tag)by exact Lns.
assert(VniP:Ylx pre2 ns(next+n2w 1)%w 24 bit)by exact Vni.
assert(VnlP:Ylx pre2 ns next 24(n2w size*n2w 8)%w)by exact Vnl.
pose proof(Yf4p pre2 fin2 tab ns(2*cap)(next+n2w 1)%w next n p bit(n2w size*n2w 8)%w live tag ret Sep2 ltac:(lia)ltac:(lia)ltac:(lia)ltac:(lia)NiNl NiN NlN NiP FNi FNl Ln(fun i L=>ltac:(pose proof(Bd i L);lia))ltac:(intro E;rewrite E in Bb;lia)Bits LzP VniP VnlP(Dni 8 ltac:(cbn;auto))(Dni 16 ltac:(cbn;auto))Tp2(Ydv _ _ _ _ Tp2(proj1 Ns3)(proj2 Ns3))(YaT _ _ _)ltac:(unfold Ya,pre2,pre;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;reflexivity)ltac:(unfold Ya,pre2,pre;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;exact N)ltac:(unfold Ya,pre2,pre;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;exact P)Tail2)as Lfin.
destruct(Yf4t pre2 fin2 tab ns(2*cap)(next+n2w 1)%w next n p ret Sep2 ltac:(lia)ltac:(lia)ltac:(lia)ltac:(lia)Tp2(Ydv _ _ _ _ Tp2(proj1 Ns3)(proj2 Ns3))(YaT _ _ _)ltac:(unfold Ya,pre2,pre;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;reflexivity)ltac:(unfold Ya,pre2,pre;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;exact N)ltac:(unfold Ya,pre2,pre;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;exact P)Tail2)as(Dfin&Hkeep&R56').
assert(Cz2:code pre2=Yi)by exact(eq_trans(evaluate_code_invariant _ _ _ _ Call2)Cp).
pose proof(globals_check_sound _ YBQ Yvd eq_refl pre2 fin2 _ Cz2 Tail2)as Gfin.
assert(Dall:memaddrs fin2=memaddrs s)by(rewrite Dfin;change(memaddrs z2=memaddrs s);rewrite Dz2;exact Dz).
assert(Dz2s:memaddrs z2=memaddrs z)by(rewrite Dz2;reflexivity).
assert(HK:forall off,off<88 ->off<>56 ->memory fin2(tab+n2w off)%w=memory z2(tab+n2w off)%w)by(intros off O1 O2;exact(Hkeep off O1 O2)).
change(exists ns0 os0 hp0,Yf5E fin2 tab heap ns0 os0 hp0 cap stride/\ YqP fin2 ns0(n2w size*n2w 8)%w(YkP live(next+n2w 1)%w next)(Yl3 tag(next+n2w 1)%w next bit(n2w size*n2w 8)%w) /\ Ydt fin2 tab(n2w 0)(next+n2w 1+n2w 1)%w(2*cap)stride/\Ynt fin2 tab heap ns0 os0(pos+n2w 1)%w size stride(2*cap) /\ (Yao fin2 tab 56 root \/Yao fin2 tab 56(next+n2w 1)%w) /\memaddrs fin2=memaddrs s).
exists ns,os,hp;split;[|split;[exact Lfin|split;[|split;[|split;[|exact Dall]]]]].
- refine(conj _(conj _(conj _(conj B1(conj B2(conj B3(conj B4(conj Al1(conj Al2(conj Al3 _)))))))))); [rewrite HK by lia;exact A32|rewrite HK by lia;exact A40|rewrite HK by lia;exact A48|unfold Yn;rewrite Gfin;exact Hpz].
- apply(header_transfer z2 fin2);[exact Dfin|intros off In;apply HK;cbn in In;lia|exact Hz2].
- pose proof Lay as(_&_&Pos0&Wd&Sz&_).
assert(Slot:forall off w,off<88 ->off<>56 ->Yao z2 tab off w ->Yao fin2 tab off w).
{ intros off w O1 O2(Dm&Vm);split;[rewrite Dfin;exact Dm|unfold Yj;rewrite HK by lia;exact Vm]. }
assert(SlotZ:forall off w,List.In off[0;24] ->Yao z tab off w ->Yao z2 tab off w).
{ intros off w In(Dm&Vm);split;[rewrite Dz2s;exact Dm|unfold Yj;change(memory z2(tab+n2w off)%w=panSem.Word w);rewrite(Kz2 off ltac:(cbn in In|-*;tauto));exact Vm]. }
refine(conj _(conj _(conj Pos0(conj Wd(conj Sz(conj _(conj _(conj _(conj _(conj _(conj _ _))))))))))).
+unfold YeTt,YU;pose proof(w2n_lt Yy);lia.
+unfold YU;lia.
+pose proof(w2n_lt Yy);lia.
+apply Slot;[lia|lia|exact(SlotZ 0 _ ltac:(cbn;auto)L0z)].
+apply Slot;[lia|lia|exact(Hz2 8 _(or_intror(or_intror(or_intror eq_refl))))].
+apply Slot;[lia|lia|split;[change(memaddrs z2(tab+n2w 32)%w);rewrite Dz2s;exact(proj1 L32z)|exact A32]].
+apply Slot;[lia|lia|split;[change(memaddrs z2(tab+n2w 40)%w);rewrite Dz2s;exact(proj1 Nsz)|exact A40]].
+apply Slot;[lia|lia|exact(SlotZ 24 _ ltac:(cbn;auto)L24z)].
+apply Slot;[lia|lia|split;[change(memaddrs z2(tab+n2w 48)%w);rewrite Dz2s;exact(proj1 L48z)|exact A48]].
- assert(R56z2:Yao z2 tab 56 root).
{ split;[change(memaddrs z2(tab+n2w 56)%w);rewrite Dz2s;exact(proj1 R56)|unfold Yj;change(memory z2(tab+n2w 56)%w=panSem.Word root);rewrite(Kz2 56 ltac:(cbn;tauto));exact(proj2 R56)]. }
destruct R56' as[E|E];[left|right];(split;[change(memaddrs fin2(tab+n2w 56)%w);rewrite Dfin;exact(proj1 R56z2)|unfold Yj]).
+change(memory fin2(tab+n2w 56)%w=panSem.Word root);rewrite E;exact(proj2 R56z2).
+change(memory fin2(tab+n2w 56)%w=panSem.Word(next+n2w 1)%w);exact E.
Qed.
Lemma Yf5K {F}(s t:state 64 F)(tab keys nodes ord pos next root leaf b ka heap:word 64)live tag size stride cap value ret:Ynt s tab keys nodes ord pos size stride cap ->Ydt s tab(n2w 0)next cap stride ->YU keys((cap+1)*stride)nodes((cap+1)*32) -> (forall i k,w2n i<=cap ->List.In k[0;8;16;24] ->memaddrs s(YbZ nodes i(n2w k))) ->w2n next=cap ->1<=cap ->w2n pos<cap ->2*cap<dimword 64 ->size*8<dimword 64 ->Yn s heap ->sourceBase<=w2n heap ->w2n heap<=w2n Yy ->w2n Yy<=w2n tab ->aligned 3 nodes -> ((w2n Yy<=w2n nodes/\w2n nodes+(cap+1)*32<=dimword 64) \/w2n nodes+(cap+1)*32<=w2n heap) ->Yj8 cap stride ->Ykk cap stride -> (forall i,live i ->0<w2n i<w2n next) ->YqP s nodes(n2w size*n2w 8)%w live tag ->live root ->Yao s tab 56 root ->live leaf ->tag leaf=(n2w size*n2w 8)%w ->mapped s ->Ya s(strlit "t")tab ->Ya s(strlit "key")b ->eval s Ypd=Some(ValWord ka) ->Ya s(strlit "klen")(n2w size) ->(size=20 \/size=52) ->Ya s(strlit "leaf")leaf ->FLOOKUP(locals s)(strlit "value")=Some(Val value) ->evaluate(Yr0,s)=(Some(panSem.Return ret),t) ->memaddrs t=memaddrs s/\ (Yf4x t tab keys nodes ord pos next root size stride cap live tag \/exists bit root' ns os hp,w2n bit<size*8/\(root'=root \/root'=(next+n2w 1)%w) /\Yf5E t tab heap ns os hp cap stride/\ Yf4x t tab heap ns os(pos+n2w 1)%w(next+n2w 1+n2w 1)%w root' size stride(2*cap) (YkP live(next+n2w 1)%w next)(Yl3 tag(next+n2w 1)%w next bit(n2w size*n2w 8)%w)).
Proof.
intros Lay Head KN Mapped Nx Cap1 Ps Small Bsz Hp Base Lim Hi An Place Fit Large Live O Lr Rs Ll Tl M T K A Len Width L V Run.
pose proof Lay as(Dist&_&_&_&_&_&_&_&_&Ns&_).
pose proof Dist as(Rt&Rn&_&NH&_).
assert(Sep:Yv1 tab nodes cap)by(unfold Yv1;unfold YU in NH;lia).
assert(Bound:forall i,live i ->w2n i<=cap)by(intros i Li;destruct(Live i Li);lia).
destruct(YbbM s t ka b size ret M K A Len Width Run)as[(f&w&fin&Ne&Up&Frame)|(f&g&d&fin&Dsm&New&Frame)].
- lazymatch type of Up with evaluate(_,?st)=_=>set(pre:=st)in Up end.
assert(Tp:Ya pre(strlit "t")tab)by(unfold pre,Ya;cbn[set_clock set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact T).
destruct(Yf4w pre fin tab nodes leaf cap value ret _ live tag Sep Bound Ll Tl(Ydv _ _ _ _ Tp(proj1 Ns)(proj2 Ns))ltac:(apply Yat;[discriminate|exact L])ltac:(unfold pre;cbn[eval set_clock set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact V)O Up)as(Lf&Df&Hf).
assert(Dt:memaddrs t=memaddrs s)by(change(memaddrs(Yl t)=memaddrs s);rewrite Frame;exact Df).
split;[exact Dt|left].
change(Yf4x(Yl t)tab keys nodes ord pos next root size stride cap live tag);rewrite Frame.
split;[exact Lf|split;[|split]].
+apply(header_transfer pre fin);[exact Df|intros off In;apply Hf;cbn in In;lia|exact Head].
+apply(Yf4u pre fin);[exact Df|intros off In;apply Hf;cbn in In;lia|exact Lay].
+split;[change(memaddrs fin(tab+n2w 56)%w);rewrite Df;exact(proj1 Rs)|unfold Yj;change(memory fin(tab+n2w 56)%w=panSem.Word root);rewrite Hf by lia;exact(proj2 Rs)].
- lazymatch type of New with evaluate(_,?st)=_=>set(pre:=st)in New end.
assert(Tp:Ya pre(strlit "t")tab)by(unfold pre,Ya;cbn[set_clock set_var set_locals locals];rewrite !FLOOKUP_UPDATE;exact T).
assert(Bits:w2n(n2w size*n2w 8:word 64)=size*8)by(rewrite word_mul_n2w,w2n_n2w,N.mod_small;[reflexivity|exact Bsz]).
destruct(Yf4M pre fin Ykg nodes root(n2w size*n2w 8)%w live tag d ret O Lr ltac:(unfold pre,Ya;cbn[set_clock set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity)ltac:(rewrite Bits;lia) (Ydv _ _ _ _ Tp(proj1 Ns)(proj2 Ns))(Ydv _ _ _ _ Tp(proj1 Rs)(proj2 Rs))New)as(u&fin2& (i&p&I&Li&P&Lp) &Fr&Keep&Tail&End).
assert(Mu:mapped u)by(change(mapped(Yl u));rewrite Fr;exact M).
assert(Tu:Ya u(strlit "t")tab)by(unfold Ya;rewrite Keep;[exact Tp|vm_compute;reflexivity|discriminate|discriminate|discriminate]).
assert(Du:Ya u(strlit "d")d)by(unfold Ya;rewrite Keep;[unfold pre;cbn[set_clock set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity|vm_compute;reflexivity|discriminate|discriminate|discriminate]).
assert(Vu:FLOOKUP(locals u)(strlit "value")=Some(Val value))by(rewrite Keep;[unfold pre;cbn[set_clock set_var set_locals locals];rewrite !FLOOKUP_UPDATE;exact V|vm_compute;reflexivity|discriminate|discriminate|discriminate]).
assert(Hpu:Yn u heap)by(unfold Yn;change(FLOOKUP(globals(Yl u))(strlit "heap_ptr")=Some(ValWord heap));rewrite Fr;exact Hp).
destruct(Yf5J u fin2 tab keys nodes ord pos next i p d root heap size stride cap value ret live tag ltac:(change(Ynt(Yl u)tab keys nodes ord pos size stride cap);rewrite Fr;exact Lay)ltac:(change(Ydt(Yl u)tab(n2w 0)next cap stride);rewrite Fr;exact Head)KN Nx Cap1 Ps Small Hpu Base Lim Hi An Place Fit Large Live ltac:(change(YqP(Yl u)nodes(n2w size*n2w 8)%w live tag);rewrite Fr;exact O)Li Lp ltac:(rewrite Bits;lia)ltac:(change(Yao(Yl u)tab 56 root);rewrite Fr;exact Rs)Mu Tu Du Vu I P Tail)as(ns&os&hp&Arr&Lf&Hf&Yf&Rf&Df).
assert(Dt:memaddrs t=memaddrs s)by(change(memaddrs(Yl t)=memaddrs s);rewrite Frame,<-End;change(memaddrs fin2=memaddrs s);rewrite Df;change(memaddrs(Yl u)=memaddrs(Yl s));rewrite Fr;reflexivity).
split;[exact Dt|right].
assert(ArrT:Yf5E t tab heap ns os hp cap stride)by(change(Yf5E(Yl t)tab heap ns os hp cap stride);rewrite Frame,<-End;exact Arr).
destruct Rf as[Rf|Rf];[exists d,root,ns,os,hp|exists d,(next+n2w 1)%w,ns,os,hp];(split;[exact Dsm|split;[auto|split;[exact ArrT|]]]).
+change(Yf4x(Yl t)tab heap ns os(pos+n2w 1)%w(next+n2w 1+n2w 1)%w root size stride(2*cap) (YkP live(next+n2w 1)%w next)(Yl3 tag(next+n2w 1)%w next d(n2w size*n2w 8)%w));rewrite Frame,<-End;exact(conj Lf(conj Hf(conj Yf Rf))).
+change(Yf4x(Yl t)tab heap ns os(pos+n2w 1)%w(next+n2w 1+n2w 1)%w(next+n2w 1)%w size stride(2*cap) (YkP live(next+n2w 1)%w next)(Yl3 tag(next+n2w 1)%w next d(n2w size*n2w 8)%w));rewrite Frame,<-End;exact(conj Lf(conj Hf(conj Yf Rf))).
Qed.
Theorem Yf5L {F}(s t:state 64 F)(tab keys nodes ord pos next root b heap:word 64)live tag size stride cap value ret:Ynt s tab keys nodes ord pos size stride cap ->Ydt s tab(n2w 0)next cap stride ->YU keys((cap+1)*stride)nodes((cap+1)*32) -> (forall i k,w2n i<=cap ->List.In k[0;8;16;24] ->memaddrs s(YbZ nodes i(n2w k))) ->w2n next=cap ->1<=cap ->w2n pos<cap ->2*cap<dimword 64 ->size*8<dimword 64 ->(size=20 \/size=52) ->Yn s heap ->sourceBase<=w2n heap ->w2n heap<=w2n Yy ->w2n Yy<=w2n tab ->aligned 3 nodes -> ((w2n Yy<=w2n nodes/\w2n nodes+(cap+1)*32<=dimword 64) \/w2n nodes+(cap+1)*32<=w2n heap) ->Yj8 cap stride ->Ykk cap stride -> (forall i,live i ->0<w2n i<w2n next) ->YqP s nodes(n2w size*n2w 8)%w live tag ->live root ->Yao s tab 56 root ->mapped s ->Ya s(strlit "t")tab ->Ya s(strlit "key")b ->FLOOKUP(locals s)(strlit "value")=Some(Val value) ->evaluate(Yh guestFn_htab_set,s)=(Some(panSem.Return ret),t) ->memaddrs t=memaddrs s/\ (Yf4x t tab keys nodes ord pos next root size stride cap live tag \/exists bit root' ns os hp,w2n bit<size*8/\(root'=root \/root'=(next+n2w 1)%w) /\Yf5E t tab heap ns os hp cap stride/\ Yf4x t tab heap ns os(pos+n2w 1)%w(next+n2w 1+n2w 1)%w root' size stride(2*cap) (YkP live(next+n2w 1)%w next)(Yl3 tag(next+n2w 1)%w next bit(n2w size*n2w 8)%w)).
Proof.
intros Lay Head KN Mapped Nx Cap1 Ps Small Bsz Width Hp Base Lim Hi An Place Fit Large Live O Lr Rs M T K V Run.
assert(B:forall i,live i ->w2n i<=cap)by(intros i Li;destruct(Live i Li);lia).
assert(NZ:forall i,live i ->i<>n2w 0)by(intros i Li E;destruct(Live i Li);subst;change(w2n(n2w 0:word 64))with 0 in*;lia).
pose proof Lay as(_&_&_&_&_&_&Len&Str&Ks&Ns&_).
destruct(returned_decl _ _ _ _ _ _ _ Run)as(len&last1&Read&R1& ->).
change(eval s(YeX 0)=Some len)in Read;rewrite(Ydv _ _ _ _ T(proj1 Len) (proj2 Len))in Read;injection Read as<-.
destruct(returned_decl _ _ _ _ _ _ _ R1)as(str&last2&ReadS&R2& ->).
assert(T1:Ya(set_var(strlit "klen")(ValWord(n2w size))s)(strlit "t")tab)by(apply Yat;[discriminate|exact T]).
change(eval(set_var(strlit "klen")(ValWord(n2w size))s)(YeX 8)=Some str)in ReadS.
rewrite(Ydv _ _ _ _ T1(proj1 Str)(proj2 Str))in ReadS;injection ReadS as<-.
lazymatch type of R2 with evaluate(_,?st)=_=>set(before:=st)in*end.
assert(Tb:Ya before(strlit "t")tab)by(unfold before,Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;exact T).
destruct(Ybd _ _ _ _ _ _ _ _ R2)as(vs&bd&ls&rt&val&z&u&A&L&Call&Tail& ->);clear Run R1 R2.
cbn[extra.OPT_MMAP eval]in A;rewrite Tb in A;destruct(FLOOKUP(locals before)(strlit "key"))eqn:Kb;[injection A as<-|discriminate A].
assert(Fn:FLOOKUP Yi(strlit "htab_find_leaf")=Some([(strlit "t",One);(strlit "key",One)],(Yh guestFn_htab_find_leaf,One)))by(vm_compute;reflexivity).
unfold lookup_code in L;change(code before)with(code s)in L;rewrite(proj1 M),Fn in L;destruct(_&&_)%bool in L;[|discriminate L].
injection L as Bd LS RT;subst bd ls rt.
lazymatch type of Call with evaluate(_,?st)=_=>set(entry:=st)in*end.
destruct(Yf4K entry z tab(n2w size)nodes root live tag val eq_refl Len Ns Rs O Lr Call)as(leaf& -> &Valid&Tag).
pose proof(YzD entry z _(proj1 M)Call)as Frame.
destruct(returned_decl _ _ _ _ _ _ _ Tail)as(keyptr&last&KR&End& ->).
lazymatch type of KR with eval ?q _=_=>set(lookup_end:=q)in*end.
assert(Tl:Ya lookup_end(strlit "t")tab)by(unfold lookup_end,before,Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;exact T).
assert(KSlot:Yao lookup_end tab 32 keys)by(change(Yao(Yl z)tab 32 keys);rewrite Frame;exact Ks).
change(eval lookup_end(YeX 32)=Some keyptr)in KR;rewrite(Ydv _ _ _ _ Tl(proj1 KSlot)(proj2 KSlot))in KR;injection KR as<-.
lazymatch type of End with evaluate(_,?st)=_=>set(st0:=st)in*end.
assert(F0:Yl st0=Yl s)by exact Frame.
assert(Lf:Ya st0(strlit "leaf")leaf)by(unfold st0,lookup_end,Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;reflexivity).
change(evaluate(Seq(If Ynf Ysx panLang.Skip)Yr0,st0)=(Some(panSem.Return ret),last))in End.
rewrite evaluate_eqn in End;cbn[evaluate_body]in End;rewrite fix_clock_evaluate,(evaluate_eqn(If _ _ _))in End;cbn[evaluate_body Ynf eval]in End;rewrite Lf in End.
cbn[ValWord asm.word_cmp]in End.
destruct(bool_decide(leaf=n2w 0))eqn:Z in End.
{ apply bool_decide_spec in Z;exfalso;exact(NZ leaf Valid Z). }
cbn in End;rewrite evaluate_eqn in End;cbn[evaluate_body]in End.
change(evaluate(Yr0,st0)=(Some(panSem.Return ret),last))in End.
assert(Adr:eval st0 Ypd=Some(ValWord(keys+leaf*n2w stride)%w)).
{ unfold Ypd,st0,lookup_end,before;cbn[eval extra.OPT_MMAP set_var set_locals locals];rewrite !FLOOKUP_UPDATE.
change(Some(ValWord(keys+(leaf*n2w stride+n2w 0))%w)=Some(ValWord(keys+leaf*n2w stride)%w));rewrite(proj1 WORD_ADD_0);reflexivity. }
assert(Mst:mapped st0)by(change(mapped(Yl st0));rewrite F0;exact M).
assert(Tg:tag leaf=(n2w size*n2w 8)%w)by(destruct Tag as[E|E];[exfalso;exact(NZ leaf Valid E)|exact E]).
assert(Ds0:memaddrs st0=memaddrs s)by(change(memaddrs(Yl st0)=memaddrs(Yl s));rewrite F0;reflexivity).
assert(Hp0:Yn st0 heap)by(unfold Yn;change(FLOOKUP(globals(Yl st0))(strlit "heap_ptr")=Some(ValWord heap));rewrite F0;exact Hp).
destruct(Yf5K st0 last tab keys nodes ord pos next root leaf b(keys+leaf*n2w stride)%w heap live tag size stride cap value ret ltac:(change(Ynt(Yl st0)tab keys nodes ord pos size stride cap);rewrite F0;exact Lay)ltac:(change(Ydt(Yl st0)tab(n2w 0)next cap stride);rewrite F0;exact Head)KN ltac:(intros j k Bj In;rewrite Ds0;exact(Mapped j k Bj In))Nx Cap1 Ps Small Bsz Hp0 Base Lim Hi An Place Fit Large Live ltac:(change(YqP(Yl st0)nodes(n2w size*n2w 8)%w live tag);rewrite F0;exact O)Lr ltac:(change(Yao(Yl st0)tab 56 root);rewrite F0;exact Rs)Valid Tg Mst ltac:(unfold st0,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact Tl)ltac:(unfold st0,lookup_end,before,Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;exact K)Adr ltac:(unfold st0,lookup_end,before,Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;reflexivity)Width Lf ltac:(unfold st0,lookup_end,before;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;exact V)End)as(Dl&Post).
split;[change(memaddrs last=memaddrs s);rewrite Dl;exact Ds0|exact Post].
Qed.
End Q7P.
Module QD2.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QT QN QU Qao Qab.
Open Scope N_scope.
Local Opaque Yi evaluate.
Import QdP QZ.
Import asm.
Import QlW QeU QQ QaR QfC Qqm QJ.
Import alignment.
Import Qad Qej Qn4 QbA3 Qbb QU Qao QaK Qar QZ QDs Qa6 Qaa QN QT Qnr QQ QeU.
Import Parameters SourceSemantics.
Import QaZ.
Import QQA QQ Qab.
Import Q7P Q2b QnF QaS Qb9s Qdg QDs QbA3 QlP QT7 Qac QCC QPh.
Import SourceAllocation.
  Definition Yf5M(cap:N):Prop:=exists k,cap=4*2^k.
Lemma Yf5N cap:Yf5M cap ->N.Even cap.
Proof. intros(k& ->);exists(2*2^k);lia. Qed.
Coercion Yf5N:Yf5M>->N.Even.
Lemma Yf5O cap:Yf5M cap ->Yf5M(2*cap).
Proof. intros(k& ->);exists(k+1);rewrite N.pow_add_r;change(2^1)with 2;lia. Qed.
Lemma Yf5P:Yf5M 4.
Proof. exists 0;reflexivity. Qed.
  Definition YnC {F}(s:state 64 F)(tab okeys onodes oord:word 64)ocap size stride:=exists keys nodes ord pos next root tag cap,Yf4x s tab keys nodes ord pos next root size stride cap(fun i=>0<w2n i<w2n next)tag/\ YU keys((cap+1)*stride)nodes((cap+1)*32) /\ (forall i k,w2n i<=cap ->List.In k[0;8;16;24] ->memaddrs s(YbZ nodes i(n2w k))) /\ ((w2n next=1/\root=n2w 0/\w2n pos=0) \/(0<w2n root<w2n next/\w2n next=2*w2n pos)) /\ w2n next<=cap/\Yf5M cap/\2<=cap/\cap<134217728/\stride<1048576/\size*8<dimword 64/\(size=20 \/size=52) /\ aligned 3 nodes/\w2n Yy<=w2n tab/\YaK sourceBase(globals s) /\ ((keys=okeys/\nodes=onodes/\ord=oord/\cap=ocap/\w2n Yy<=w2n nodes/\w2n nodes+(cap+1)*32<=dimword 64) \/ (sourceBase<=w2n keys/\w2n keys+(cap+1)*stride<=w2n nodes/\w2n nodes+(cap+1)*32<=w2n ord/\YaK(w2n ord+(cap+1)*8)(globals s))).
Lemma Yf5Q cap stride:cap<134217728 ->stride<1048576 ->Yj8 cap stride/\Ykk cap stride.
Proof.
intros C S;split;intros w[->|[->| ->]];change(dimword 64)with 18446744073709551616;nia.
Qed.
Lemma Yf5R(live:word 64->Prop)(next:word 64)i:0<w2n next ->w2n next+2<dimword 64 ->(forall j,live j<->0<w2n j<w2n next) ->YkP live(next+n2w 1)%w next i<->0<w2n i<w2n next+2.
Proof.
intros Z B L;unfold YkP;rewrite L.
assert(N1:w2n(next+n2w 1)%w=w2n next+1)by(apply Yf54 with(n:=dimword 64);lia).
split;[intros[H|[->| ->]];lia|intros H].
destruct(N.lt_ge_cases(w2n i)(w2n next))as[Lt|Ge];[left;lia|right].
destruct(N.eq_dec(w2n i)(w2n next))as[E|Ne];[right;exact(word_eq_w2n _ _ E)|left;apply word_eq_w2n;lia].
Qed.
  Theorem Yf5S {F}(s t:state 64 F)(tab okeys onodes oord b:word 64)ocap size stride value ret:YnC s tab okeys onodes oord ocap size stride ->mapped s ->Ya s(strlit "t")tab ->Ya s(strlit "key")b ->FLOOKUP(locals s)(strlit "value")=Some(Val value) ->evaluate(Yh guestFn_htab_set,s)=(Some(panSem.Return ret),t) ->YnC t tab okeys onodes oord ocap size stride/\memaddrs t=memaddrs s.
Proof.
intros(keys&nodes&ord&pos&next&root&tag&cap&Post&KN&Mapped&Shape&Nc&Ev&C2&Cb&Sb&Bsz&Width&An&Hi&Floor&Place)M T K V Run.
destruct(Yf5Q cap stride Cb Sb)as(Fit&Large).
assert(Small:cap<dimword 64)by(change(dimword 64)with 18446744073709551616;lia).
assert(Run':=Run).
pose proof(Y4z s t(Yh guestFn_htab_set)_ sourceBase ltac:(vm_compute;reflexivity)M Floor Run(or_intror(ex_intro _ _ eq_refl)))as Floor'.
assert(PlaceT:(keys=okeys/\nodes=onodes/\ord=oord/\cap=ocap/\w2n Yy<=w2n nodes/\w2n nodes+(cap+1)*32<=dimword 64) \/ (sourceBase<=w2n keys/\w2n keys+(cap+1)*stride<=w2n nodes/\w2n nodes+(cap+1)*32<=w2n ord/\YaK(w2n ord+(cap+1)*8)(globals t))).
{ destruct Place as[Orig|(Sk&KE&NO&Ford)];[left;exact Orig|right;split;[exact Sk|split;[exact KE|split;[exact NO|]]]].
exact(Y4z s t(Yh guestFn_htab_set)_ _ ltac:(vm_compute;reflexivity)M Ford Run(or_intror(ex_intro _ _ eq_refl))). }
assert(Mt:mapped t)by exact(YI _ _ _ _ Run M).
destruct(N.lt_ge_cases(w2n next)cap)as[Lt|Ge].
- destruct(Yf55 s t tab keys nodes ord pos next root b tag size stride cap value ret Post KN Mapped Shape Lt Ev Small Bsz Width M T K V Run)as(Dt& (pos' &next' &root' &tag' &Post' &KN' &Mapped' &Shape' &Nc' &Ev' &_&_&_)).
split;[|exact Dt].
exists keys,nodes,ord,pos',next',root',tag',cap.
repeat(split;[eassumption|]);exact PlaceT.
- assert(Eq:w2n next=cap)by lia.
destruct Shape as[(N1&_&_)|(Rr&Np)];[lia|].
destruct Post as(O&Head&Lay&Rs).
destruct Floor as(hp&Hpg&Lo&Up).
assert(PlaceX:(w2n Yy<=w2n nodes/\w2n nodes+(cap+1)*32<=dimword 64) \/w2n nodes+(cap+1)*32<=w2n hp).
{ destruct Place as[(_&_&_&_&P1&P2)|(_&_&NO& (hp2&Hpg2&L2&_))];[left;exact(conj P1 P2)|right].
rewrite Hpg in Hpg2;injection Hpg2 as<-;lia. }
assert(Small2:2*cap<dimword 64)by(change(dimword 64)with 18446744073709551616;lia).
destruct(Yf5L s t tab keys nodes ord pos next root b hp(fun i=>0<w2n i<w2n next)tag size stride cap value ret Lay Head KN Mapped Eq ltac:(lia)ltac:(lia)Small2 Bsz Width Hpg Lo Up Hi An PlaceX Fit Large ltac:(intros i L;exact L)O Rr Rs M T K V Run)as(Dt& [Same|(bit&root' &ns&os&hp' &Bb&Rr' &Arr&Post')]);split;try exact Dt.
+exists keys,nodes,ord,pos,next,root,tag,cap.
split;[exact Same|split;[exact KN|split;[intros i k Bi In;rewrite Dt;exact(Mapped i k Bi In)|split;[right;exact(conj Rr Np)|]]]].
repeat(split;[eassumption|]);exact PlaceT.
+pose proof Arr as(A32&A40&A48&B1&B2&B3&B4&Al1&Al2&Al3&Hpz).
assert(Lim:w2n Yy=2952790016)by exact YF0.
assert(N2:w2n(next+n2w 1+n2w 1)%w=w2n next+2)by(rewrite Yf54 with(n:=dimword 64);try rewrite Yf54 with(n:=dimword 64);lia).
assert(Px:w2n(pos+n2w 1)%w=w2n pos+1)by(apply Yf54 with(n:=dimword 64);lia).
exists hp,ns,os,(pos+n2w 1)%w,(next+n2w 1+n2w 1)%w,root',(Yl3 tag(next+n2w 1)%w next bit(n2w size*n2w 8)%w),(2*cap).
destruct Post' as(O' &H' &L' &R').
split;[split;[|exact(conj H'(conj L' R'))]|].
{ apply(Yf52 t ns _(YkP(fun i=>0<w2n i<w2n next)(next+n2w 1)%w next)_(Yl3 tag(next+n2w 1)%w next bit(n2w size*n2w 8)%w));[|reflexivity|exact O'].
intros i;rewrite N2;symmetry;apply Yf5R;[lia|lia|reflexivity]. }
split;[unfold YU;lia|].
split;[intros i k Bi In;rewrite(proj2 Mt);apply(Yf5C ns i(2*cap)k);[lia|lia|exact Al1|exact Bi|exact In]|].
split;[right;split;[destruct Rr' as[-> | ->];[lia|rewrite Yf54 with(n:=dimword 64);lia]|lia]|].
split;[lia|split;[exact(Yf5O cap Ev)|split;[lia|split;[lia|split;[exact Sb|split;[exact Bsz|split;[exact Width|split;[exact Al1|split;[exact Hi|split;[exact Floor'|]]]]]]]]]].
right;split;[lia|split;[lia|split;[lia|exists hp';split;[exact Hpz|lia]]]].
Qed.
  Theorem Yf5T {F}(s t:state 64 F)(tab okeys onodes oord b a:word 64)ocap size stride value ret:YnC s tab okeys onodes oord ocap size stride ->mapped s ->Ya s(strlit "t")tab ->Ya s(strlit "key")b ->FLOOKUP(locals s)(strlit "value")=Some(Val value) ->evaluate(Yh guestFn_htab_set,s)=(Some(panSem.Return ret),t) ->w2n Yy<=w2n a ->YGh a tab okeys onodes oord stride ocap ->memory t a=memory s a.
Proof.
intros(keys&nodes&ord&pos&next&root&tag&cap&Post&KN&Mapped&Shape&Nc&Ev&C2&Cb&Sb&Bsz&Width&An&Hi&Floor&Place)M T K V Run High Apart.
destruct(Yf5Q cap stride Cb Sb)as(Fit&Large).
destruct Post as(O&Head&Lay&Rs).
pose proof Lay as(Dist&KH&Pos0&Wd&Sz&Rk&_).
pose proof Dist as(Rt&Rn&Ro&_).
assert(Room:Y8M tab keys nodes ord stride cap)by(unfold Y8M;lia).
destruct Floor as(hp&Hpg&Lo&Up).
assert(Ap:YGh a tab keys nodes ord stride cap).
{ destruct Place as[(-> & -> & -> & -> &_)|(_&KE&NO& (hp2&Hpg2&L2&U2))];[exact Apart|].
rewrite Hpg in Hpg2;injection Hpg2 as<-.
destruct Apart as(St&_);unfold YGh,YtY;split;[exact St|lia]. }
destruct Shape as[(N1& -> &P0)|(Rr&Np)].
- assert(Empty:Yej s tab)by exact(proj2 Rs).
pose proof(Yf3o s t tab next size stride keys nodes ord pos cap value ret M T V Empty Head ltac:(lia)ltac:(lia)Lay Run)as W.
apply W;destruct Ap as(St&Sk&Sn&So);destruct Room as(R1&R2&R3&R4).
intros[Key|[Int|[Ord|(i&In&E)]]].
+unfold YtY in Sk;assert(Nm:w2n next*stride<=cap*stride)by(apply N.mul_le_mono_r;lia);nia.
+exact(Yf3x a nodes next cap ltac:(lia)R3 Sn Int).
+exact(Yf3y a ord pos cap ltac:(lia)R4 So Ord).
+cbn in In;subst a;apply(Yf3v _ tab i ltac:(lia)R1 St);reflexivity.
- apply(Yf4m s t tab keys nodes ord pos next root b hp a(fun i=>0<w2n i<w2n next)tag size stride cap value ret Room Ap Lay Head Nc ltac:(lia)ltac:(lia)ltac:(change(dimword 64)with 18446744073709551616;lia)Bsz Width Hpg Up Hi Fit Large High O Rr ltac:(intros i L;cbv beta in L;lia)ltac:(intros i L E;cbv beta in L;subst;change(w2n(n2w 0:word 64))with 0 in L;lia)Rs M T K V Run).
Qed.
Definition Yf5U {F}(start:state 64 F)tab okeys onodes oord ocap size stride(u:state 64 F):=YnC u tab okeys onodes oord ocap size stride/\memaddrs u=memaddrs start/\ forall a,w2n Yy<=w2n a ->YGh a tab okeys onodes oord stride ocap ->memory u a=memory start a.
  Theorem Yf5V {F}(start t:state 64 F)(tab okeys onodes oord:word 64)ocap size stride rv:mapped start ->Ya start(strlit "dst")tab ->YnC start tab okeys onodes oord ocap size stride ->evaluate(Yh guestFn_htab_union_into,start)=(Some(panSem.Return rv),t) ->Yf5U start tab okeys onodes oord ocap size stride t.
Proof.
intros M Dst Ready Run.
change(Yf5U start tab okeys onodes oord ocap size stride(Yl t)).
refine(YbkQ start(Yf5U start tab okeys onodes oord ocap size stride)(proj1 M)_ t rv Run _).
- intros entry finish v At Set_(R&D&Keep).
destruct(YbkW start entry tab(proj1 M)Dst At)as(caller&key&val&_&T&K&V&_&_).
assert(Me:mapped entry)by exact(path_mapped _ _ _ _ M At).
assert(Re:YnC entry tab okeys onodes oord ocap size stride)by exact R.
destruct(Yf5S entry finish tab okeys onodes oord key ocap size stride(Word val)v Re Me T K V Set_)as(R' &D').
split;[exact R'|split;[change(memaddrs finish=memaddrs start);rewrite D';exact D|]].
intros a High Ap;change(memory finish a=memory start a).
rewrite(Yf5T entry finish tab okeys onodes oord key a ocap size stride(Word val)v Re Me T K V Set_ High Ap);exact(Keep a High Ap).
- split;[exact Ready|split;[reflexivity|intros;reflexivity]].
Qed.
Lemma Yf5W(base:word 64)off:aligned 3 base=true ->off mod 8=0 ->scratchStart<=w2n base ->w2n base+off+8<=scratchEnd ->scratchEnd<=dimword 64 ->ordinaryDomain(base+n2w off)%w.
Proof.
intros Al O Lo Hi D.
apply aligned_iff in Al;change(w2n base mod 8=0)in Al.
assert(W:w2n(base+n2w off)%w=w2n base+off)by(apply Yo;lia).
apply scratch_in_ordinaryDomain;rewrite W;[rewrite N.Div0.add_mod,Al,O;reflexivity|lia].
Qed.
  Theorem Yf5X {F}(s:state 64 F)(tab keys nodes ord parent:word 64):mapped s ->YsN tab keys nodes ord parent 24 4 -> (forall i w,List.In(i,w)(Y47 keys nodes ord) ->Yj s tab i=panSem.Word w) ->aligned 3 tab=true ->aligned 3 nodes=true ->w2n parent<=scratchEnd ->YaK sourceBase(globals s) ->YnC s tab keys nodes ord 4 20 24.
Proof.
intros M Ord H At An Pe Floor.
pose proof Ord as(Lo&ON&NK&KT&TP).
destruct(Yf3p tab keys nodes ord parent 24 4 Ord)as(Dist&KH).
assert(SE:scratchEnd<=dimword 64)by(vm_compute;discriminate).
assert(SS:w2n Yy=scratchStart)by(rewrite YF0,YeU7;reflexivity).
assert(HD:forall off,off<88 ->off mod 8=0 ->memaddrs s(tab+n2w off)%w).
{ intros off O8 Om;rewrite(proj2 M);apply Yf5W;[exact At|exact Om|lia|lia|exact SE]. }
assert(Slot:forall off w,off<88 ->off mod 8=0 ->List.In(off,w)(Y47 keys nodes ord) ->Yao s tab off w).
{ intros off w O8 Om In;split;[exact(HD off O8 Om)|exact(H off w In)]. }
exists keys,nodes,ord,(n2w 0),(n2w 1),(n2w 0),(fun _=>n2w 0),4.
split;[split;[|split;[|split]]|].
- intros i L;cbv beta in L;change(w2n(n2w 1:word 64))with 1 in L;lia.
- intros off w Cases;destruct Cases as[E|[E|[E|E]]];injection E as -> ->; (split;[apply HD;reflexivity|apply H;cbn;tauto]).
- refine(conj Dist(conj KH(conj _(conj _(conj _(conj _(conj _(conj _(conj _(conj _(conj _ _)))))))))));try(apply Slot;[lia|reflexivity|cbn;tauto]);try lia;change(dimword 64)with 18446744073709551616;pose proof(w2n_lt parent);lia.
- apply Slot;[lia|reflexivity|cbn;tauto].
- split;[unfold YU;lia|].
split;[intros i k Bi In;rewrite(proj2 M);assert(Kb:k<32)by(cbn in In;lia);assert(Fw:w2n(YbZ nodes i(n2w k))=w2n nodes+w2n i*32+k)by(rewrite(Yr4 nodes i(n2w k)4);[rewrite w2n_n2w,N.mod_small;[reflexivity|change(k<18446744073709551616);cbn in In;lia]|pose proof(w2n_lt parent);lia|exact Bi|rewrite w2n_n2w,N.mod_small;[cbn in In;lia|change(k<18446744073709551616);cbn in In;lia]]);apply scratch_in_ordinaryDomain;rewrite Fw;[|lia];apply aligned_iff in An;change(w2n nodes mod 8=0)in An;assert(K8:k mod 8=0)by(cbn in In;destruct In as[<-|[<-|[<-|[<-|[]]]]];reflexivity);rewrite N.Div0.add_mod,(N.Div0.add_mod(w2n nodes)),An,K8,N.add_0_l;replace(w2n i*32)with((w2n i*4)*8)by lia;rewrite N.Div0.mod_mul;reflexivity|].
split;[left;split;[reflexivity|split;[reflexivity|reflexivity]]|].
split;[change(w2n(n2w 1:word 64))with 1;lia|split;[exact Yf5P|split;[lia|split;[lia|split;[lia|split;[change(dimword 64)with 18446744073709551616;lia|split;[left;reflexivity|split;[exact An|split;[lia|split;[exact Floor|]]]]]]]]]].
left;repeat split;try reflexivity;[lia|pose proof(w2n_lt parent);lia].
Qed.
      End QD2.
Module QbA4.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QT QaP Qao Qaa QZ QaG Qer QaI FrameIterationWork QJ Qab.
Open Scope N_scope.
Import Parameters.
Import Qbs QQ ProtectedGlobal Qae.
Import Qds QaU Qmn QmB QZ Qaa QDG Qi0 QgT QadJ Qs8 Qef Qao Qa6 QR9 QUA Qey QeR Q7x.
Lemma Yf5Y {F}(s t:state 64 F)ev bs pl rows n bo arr tx log builder msg fence first:Yy8 s ev bs pl rows n bo arr tx log builder msg fence first -> (forall k,List.In k YmO ->FLOOKUP(globals t)k=FLOOKUP(globals s)k) ->memaddrs t=memaddrs s ->be t=be s -> (forall a,w2n a+8<=scratchStart ->memory t a=memory s a) -> (forall i,List.In i[144;216] ->Yj t ev i=Yj s ev i) ->Yy8 t ev bs pl rows n bo arr tx log builder msg fence first.
Proof.
intros[Z|(hp&old&fresh&warm&dst&cap&Layout&Dst&Cap&Size&Sep)]Keys Dom Byte Words Slots.
- left;rewrite Slots by(cbn;auto);exact Z.
- right;exists hp,old,fresh,warm,dst,cap;split;[|rewrite(Slots 144 ltac:(cbn;auto)),(Slots 216 ltac:(cbn;auto));tauto].
pose proof(proj1 Layout)as(H&Al&Lim&_).
apply(YdeA s t _ _ _ _ _ _ _ _ _ _ _ _ hp hp old fresh warm Layout);try assumption.
+unfold Yn;rewrite Keys by(cbn;auto);exact H.
+lia.
+apply Keys;cbn;auto.
+apply Keys;cbn;auto.
+intros a Live;apply Words;pose proof(YtT s _ _ _ _ _ _ _ _ _ _ _ _ hp old fresh warm(proj1 Layout)a Live);change(w2n hp<=scratchStart)in Lim;lia.
Qed.
Theorem Yf5Z {F}(s t:state 64 F)ev r bs pl rows n bo arr tx log builder msg fence first:mapped s ->YH ev ->YE s ev ->Yg1 s ev -> (forall v,FLOOKUP(locals s)(strlit "v")=Some v ->N.of_nat(List.length(flatten v))<=4) ->Yy8 s ev bs pl rows n bo arr tx log builder msg fence first ->evaluate(Yh guestFn_stack_push,s)=(r,t) ->Yah r ->Yy8 t ev bs pl rows n bo arr tx log builder msg fence first.
Proof.
intros M Fr Ev Stack Width Valid Run Flow.
destruct Stack as(base&sp&cap&fp&top&B&Sp&Cap&Size&Limit&Low&Gap&High&Bottom&Floor&Ordered&Top).
pose proof(evaluate_invariants _ _ _ _ Run)as(Dom&_&Byte&_).
assert(Cells:forall addr,(w2n addr+8<=scratchStart \/w2n ev<=w2n addr) ->YdBJ ev addr ->memory t addr=memory s addr).
{ destruct r as[[| | | |rv|tag exn|evt]|];try contradiction Flow.
- intros addr Side Away;destruct(N.lt_ge_cases(w2n sp)(w2n cap))as[Room|Full].
+apply(Y0f s t ev base cap sp rv M Fr Ev B Sp Cap Room(proj2 Limit)ltac:(pose proof(w2n_lt ev);lia)Width Run addr);[destruct Side;[left|right];lia|apply Away;cbn;auto].
+destruct(N.lt_ge_cases(w2n cap)1024)as[Grow|Max].
*destruct Side as[L|H].
-- exact(Yd8a s t ev sp cap fp top rv M Fr Ev Sp Cap High Bottom Floor Ordered ltac:(lia)ltac:(lia)Width Run addr L).
-- exact(proj1(YdBO s t ev sp cap fp top rv M Fr Ev Sp Cap High Bottom Floor Ordered ltac:(lia)ltac:(lia)Width Run)addr ltac:(lia)Away).
*destruct(YbUb s t ev sp cap _ M Fr Ev Sp Cap Max Full Run)as([Bad|Bad] &_);discriminate Bad.
- change(tag=strlit "EvmErr")in Flow;subst tag;intros;destruct(YQ9 s t ev sp cap exn M Fr Ev Sp Cap Size(proj2 Limit)Run)as(_&_&Eq);now rewrite(f_equal fst Eq:memory t=memory s). }
apply(Yf5Y s t ev _ _ _ _ _ _ _ _ _ _ _ _ Valid);try assumption.
- intros k In;exact(globals_check_sound k _(YvL k 6)_((proj1(forallb_forall _ _))push_table_keys k In)s t _(proj1 M)Run).
- intros addr Small;apply Cells;[auto|intros i I;apply YqX;try exact Fr;destruct I as[<-|[<-|[<-|[]]]];lia].
- intros i I;apply Cells;pose proof(proj1(proj2 Fr))as Roof;change(w2n ev+280<=2965299200)in Roof;assert(Small:2965299200<dimword 64)by(vm_compute;reflexivity).
+right;destruct I as[<-|[<-|[]]];rewrite Yo by lia;lia.
+intros j J Eq;apply(f_equal w2n)in Eq;destruct I as[<-|[<-|[]]];destruct J as[<-|[<-|[<-|[]]]];rewrite !Yo in Eq by lia;lia.
Qed.
Import Qzs Quz Qye Q7x QC0 QWP QaY Qql Qcp QA9.
Lemma Yf5a {F}(s t:state 64 F)args ev rec r bs pl rows n bo arr tx log builder msg fence first:mapped s ->YH ev ->Ya6 s ev rec ->Yy8 s ev bs pl rows n bo arr tx log builder msg fence first ->evaluate(discard "stack_push" args,s)=(r,t) ->(r=None \/exists exn,r=Some(Exception(strlit "EvmErr")exn)) ->Yy8 t ev bs pl rows n bo arr tx log builder msg fence first.
Proof.
intros M Fr(Ev&Cur&Empty&Stack)Valid Run Flow;unfold discard in Run;rewrite evaluate_eqn in Run;cbn[evaluate_body]in Run.
destruct(extra.OPT_MMAP _ _)as[vs|]eqn:A in Run;try solve[injection Run as<- <-;destruct Flow as[Bad|(exn&Bad)];discriminate].
destruct(lookup_code _ _ _)as[[p[ls sh]]|]eqn:L in Run;try solve[injection Run as<- <-;destruct Flow as[Bad|(exn&Bad)];discriminate].
destruct(clock s=?0)eqn:Clock in Run;try solve[injection Run as<- <-;destruct Flow as[Bad|(exn&Bad)];discriminate].
assert(Enter:QJ.entry_call s(strlit "stack_push")args p ls sh)by(exists vs;split;[exact A|split;[exact L|now apply N.eqb_neq]]).
destruct(YEa s args p ls sh(proj1 M)Enter)as(-> &Width).
rewrite fix_clock_evaluate in Run;set(en:=set_locals ls(dec_clock s))in*.
assert(Ven:Yy8 en ev bs pl rows n bo arr tx log builder msg fence first).
{ apply(Yf5Y s en ev _ _ _ _ _ _ _ _ _ _ _ _ Valid);intros;reflexivity. }
destruct(evaluate(Yh guestFn_stack_push,en))as[[res|]z]eqn:Body in Run; [destruct res|];try solve[injection Run as<- <-;destruct Flow as[Bad|(exn&Bad)];discriminate].
- destruct(negb _)in Run;[injection Run as<- <-;destruct Flow as[Bad|(exn&Bad)];discriminate|injection Run as<- <-].
pose proof(Yf5Z en z ev _ _ _ _ _ _ _ _ _ _ _ _ _ M Fr Ev Stack Width Ven Body Logic.I)as Vz.
eapply(Yf5Y z _ ev _ _ _ _ _ _ _ _ _ _ _ _ Vz);intros;reflexivity.
- injection Run as<- <-;destruct Flow as[Bad|(exn&Eq)];[discriminate|injection Eq as -> ->].
pose proof(Yf5Z en z ev _ _ _ _ _ _ _ _ _ _ _ _ _ M Fr Ev Stack Width Ven Body eq_refl)as Vz.
eapply(Yf5Y z _ ev _ _ _ _ _ _ _ _ _ _ _ _ Vz);intros;reflexivity.
Qed.
Theorem Yf5b {F}(s t:state 64 F)p ev rec r bs pl rows n bo arr tx log builder msg fence first: (p=YA1 \/p=YuQ) ->mapped s ->YH ev ->Yer s ev rec bs pl rows n bo arr tx log builder msg fence first ->Yy8 s ev bs pl rows n bo arr tx log builder msg fence first ->evaluate(p,s)=(r,t) -> (r=None \/exists exn,r=Some(Exception(strlit "EvmErr")exn)) ->Yer t ev rec bs pl rows n bo arr tx log builder msg fence first/\Yy8 t ev bs pl rows n bo arr tx log builder msg fence first.
Proof.
intros Q M Fr I V E Flow;assert(Shape:p=Seq Ypv(Yz6 p))by(destruct Q as[->| ->];reflexivity).
rewrite Shape in E at 1;destruct(Yqs Ypv(Yz6 p)s t r ltac:(apply Yni;unfold Ym5;cbn[List.In];tauto) (proj1 M)E Flow)as(u&SetData&Push).
destruct(Yder s u ev rec _ _ _ _ _ _ _ _ _ _ _ _ M Fr I V SetData)as(Iu&Vu).
pose proof(YI _ _ _ _ SetData M)as Mu.
split.
- apply(YrG(Yz6 p)u t ev rec 1 r _ _ _ _ _ _ _ _ _ _ _ _(Ydea _ Q)Mu Fr Iu Push).
destruct Flow as[->|(exn& ->)];[exact Logic.I|reflexivity].
- destruct Q as[->| ->];[change(evaluate(discard "stack_push"[YZL 0],u)=(r,t))in Push|change(evaluate(discard "stack_push"[YZL 1],u)=(r,t))in Push];eapply(Yf5a u t _ ev rec r _ _ _ _ _ _ _ _ _ _ _ _ Mu Fr(proj1 Iu)Vu);eassumption.
Qed.
End QbA4.
Module QVa.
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
Import QT QN QQ QdP.
Import asm.
Import panLang.
Open Scope N_scope.
Import Qp5 Qa6 QlW.
Local Opaque evaluate.
Import Qaa QjF QfC.
Import alignment.
Local Opaque Yi.
Import Qao.
Import Qr6 QEN Qsu QJ Qcw Qab QP5 QaG Qds.
Import FrameIterationWork.
Import Qaa Qzs Qcd QTh Qa2 Qbz QC0 QbA4 QR9.
Definition Yf5c(offsets:list N):=forallb(fun i=>(i<?280) &&negb(i=?144) &&negb(i=?216))offsets.
Lemma Yf5d {F}(s t:state 64 F)p r ev names offsets bs pl rows n bo arr tx log builder msg fence first:mapped s ->YH ev ->YE s ev ->Yy8 s ev bs pl rows n bo arr tx log builder msg fence first ->forallb(YbNu(Ydx names)offsets)names=true ->forallb(preserves_key(strlit "ev")4)names=true ->bound_frame_writes(Ydx names)offsets p=true ->Yqk p=true ->Yf5c offsets=true ->forallb(fun k=>call_global_check k(preserves_key k 6)p)YmO=true ->evaluate(p,s)=(r,t) ->Yy8 t ev bs pl rows n bo arr tx log builder msg fence first.
Proof.
intros M(Low&Roof&_)Ev Valid Calls EvChecks Writes Check Off Keys Run.
change(w2n ev+280<=2965299200)in Roof;assert(Small:2965299200<dimword 64)by(vm_compute;reflexivity).
assert(Keep:forall a,(forall i,List.In i offsets ->a<>(ev+n2w i)%w) ->memory t a=memory s a).
{ intros a Dist;pose proof(YbNt _ _ _ _ _ _(proj1 M)Ev(YzP _ _ EvChecks)(YbNv _ _ Calls)Writes Dist)as Sep.
exact(YhB p s a(proj1 M)Sep(p,s)(reached_root _ _)Check r t Run). }
assert(Allowed:forall i,List.In i offsets ->i<280/\i<>144/\i<>216).
{ intros i I;pose proof(proj1(forallb_forall _ _)Off i I)as B;repeat rewrite andb_true_iff in B;destruct B as((A&B) &C);apply N.ltb_lt in A;apply Bool.negb_true_iff,N.eqb_neq in B,C;auto. }
destruct(evaluate_invariants _ _ _ _ Run)as(Dom&_&Byte&_).
apply(Yf5Y s t ev _ _ _ _ _ _ _ _ _ _ _ _ Valid);try assumption.
- intros k I;exact(YbP k _(YbL k 6)p(proj1(forallb_forall _ _)Keys k I)s t r(proj1 M)Run).
- intros a L;apply Keep;intros i I Eq;specialize(Allowed i I);subst a;rewrite Yo in L by lia;lia.
- intros i I;apply Keep;intros j J Eq;specialize(Allowed j J);apply(f_equal w2n)in Eq;destruct I as[<-|[<-|[]]];rewrite !Yo in Eq by lia;lia.
Qed.
Corollary Yf5e {F}(s t:state 64 F)r ev bs pl rows n bo arr tx log builder msg fence first:mapped s ->YH ev ->YE s ev ->Yy8 s ev bs pl rows n bo arr tx log builder msg fence first ->evaluate(YoL,s)=(r,t) ->Yy8 t ev bs pl rows n bo arr tx log builder msg fence first.
Proof.
intros M Fr Ev V Run;apply(Yf5d s t YoL r ev Ydeb accounting_slots _ _ _ _ _ _ _ _ _ _ _ _ M Fr Ev V);try exact Run;vm_compute;reflexivity.
Qed.
End QVa.
Module QbA5.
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
Import Qp5 Qap QaA Qa6 QlW.
Local Opaque evaluate.
Import QZ Qaa QjF QfC.
Import alignment.
Local Opaque Yi.
Import Qao.
Import Qr6 QEN Qsu QJ Qcw Qab QP5 QkD QaG.
Import FrameIterationWork.
Import Qql Qaa Qzs Ql8 QZ Q9E QaMi QaP Qlg QPw.
Theorem Yf5f {F}(s t:state 64 F)child ev rec logs tab bs pl rows n bo arr tx log builder msg fence first:mapped s ->Ya s(strlit "child")child ->YH ev ->w2n child+280<=w2n ev ->w2n logs+24<=w2n child ->w2n tab+88<=w2n child ->holds(YcNN child 88 logs 8)(memory s) ->holds(YcNN child 136 tab 24)(memory s) ->Yer s ev rec bs pl rows n bo arr tx log builder msg fence first ->evaluate(Ydl,s)=(None,t) ->Yer t ev rec bs pl rows n bo arr tx log builder msg fence first.
Proof.
intros M Ch(FloorEv&Limit&_)Gap LogFit TabFit Logs Table((Ev&Cur& (empty&Empty) &base&sp&cap&fp&top&A&B&C&Height&Cap&Floor&Roof&Top&Fp&Low&Ord&High) &Ix)Run.
change(w2n ev+280<=2965299200)in Limit;assert(Small:2965299200<dimword 64)by(vm_compute;reflexivity).
destruct(YaD YF Ydl s)as(k&W).
destruct(YCQ _ _ _ _ _ Run W)as(vs&body&ls&sh&rv&z&cost&Args&L&Call&Work&End&_).
cbn[extra.OPT_MMAP eval]in Args;rewrite Ch in Args;injection Args as<-.
assert(Fn:FLOOKUP Yi(strlit "incorporate_child_on_success")=Some([(strlit "child",One)],(Yh guestFn_incorporate_child_on_success,One)))by(vm_compute;reflexivity).
unfold lookup_code in L;rewrite(proj1 M),Fn in L;destruct(_&&_)%bool in L;[injection L as<- <- <-|discriminate L].
lazymatch type of Call with evaluate(_,?en)=_=>destruct(YetG en z ev child logs tab rv(proj1 M)Ev eq_refl ltac:(lia)Gap LogFit TabFit Logs Table Call)as(G&Frame)end.
assert(Keys:globals t=globals s)by(rewrite End;exact G).
assert(Keep:forall a,YBX ev a ->a<>(ev+n2w 96)%w ->memory t a=memory s a)by(rewrite End;exact Frame).
assert(Cells:forall i,List.In i[8;16;232] ->Yj t ev i=Yj s ev i).
{ intros i I;apply Keep;[intros j J Eq|intro Eq];apply(f_equal w2n)in Eq;destruct I as[<-|[<-|[<-|[]]]];try destruct J as[<-|[<-|[<-|[<-|[]]]]];rewrite !Yo in Eq by lia;lia. }
split.
- split;[unfold YE;now rewrite Keys|split;[now rewrite Keys|split;[exists empty;now rewrite Keys|]]].
exists base,sp,cap,fp,top;rewrite !Cells by(cbn;auto);rewrite Keys;tauto.
- destruct(evaluate_invariants _ _ _ _ Run)as(Dom&_&Byte&_).
apply(YUa s t _ _ _ _ _ _ _ _ _ _ _ _ Ix);try assumption.
+intros;now rewrite Keys.
+intros a Lo;apply Keep;[intros i I Eq|intro Eq];subst a;try destruct I as[<-|[<-|[<-|[<-|[]]]]];rewrite Yo in Lo by lia;lia.
Qed.
End QbA5.
Module QTA.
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
Import QT QN QdP.
Import asm.
Import panLang.
Open Scope N_scope.
Import Qp5 Qa6 QlW.
Local Opaque evaluate.
Import QjF QfC.
Import alignment.
Local Opaque Yi.
Import Qao.
Import Qr6 QEN Qsu QJ Qcw Qab QP5.
Import FrameIterationWork.
Import Qzs QCh QaP QaMi.
Definition Yf5g {F}(s:state 64 F)child:=YJn(memory s)child 168 264/\ YJn(memory s)child 176 272.
Definition Yf5h {F}(s:state 64 F) (child parent:word 64):=w2n child+280<=w2n parent/\ exists logs tab,w2n logs+24<=w2n child/\w2n tab+88<=w2n child/\ holds(YcNN child 88 logs 8)(memory s) /\holds(YcNN child 136 tab 24)(memory s).
End QTA.
Module QbA6.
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
Import Qp5 Qap QaA Qa6 QlW.
Local Opaque evaluate.
Import Qaa QjF QfC.
Import alignment.
Local Opaque Yi.
Import Qao.
Import Qr6 QEN Qsu QJ Qcw Qab QP5 QaG.
Import FrameIterationWork.
Import Qaa Qzs Quz Ql8 Q9E QaP Qlg QPw QR9 QbA4 QCh QTA.
Lemma Yf5i {F}(s t:state 64 F)ev child bs pl rows n bo arr tx log builder msg fence first:mapped s ->Ya s(strlit "child")child ->Yf5g s child ->Yy8 s ev bs pl rows n bo arr tx log builder msg fence first ->evaluate(Yir,s)=(None,t) ->Yy8 t ev bs pl rows n bo arr tx log builder msg fence first.
Proof.
intros M Ch(Ac&St)V Run;destruct(YaD YF Yir s)as(k&W).
destruct(YeWH s t child k M Ch Ac St Run W)as(_&Cells&Keys).
destruct(evaluate_invariants _ _ _ _ Run)as(Dom&_&Byte&_).
apply(Yf5Y s t ev _ _ _ _ _ _ _ _ _ _ _ _ V);auto;intros;apply Cells.
Qed.
Lemma Yf5j {F}(s t:state 64 F)ev child bs pl rows n bo arr tx log builder msg fence first:mapped s ->YH ev ->YE s ev ->Ya s(strlit "child")child ->Yf5h s child ev ->Yy8 s ev bs pl rows n bo arr tx log builder msg fence first ->evaluate(Ydl,s)=(None,t) ->Yy8 t ev bs pl rows n bo arr tx log builder msg fence first.
Proof.
intros M(FloorEv&Limit&_)Ev Ch(Gap&logs&tab&LogFit&TabFit&Logs&Table)V Run.
change(w2n ev+280<=2965299200)in Limit;assert(Small:2965299200<dimword 64)by(vm_compute;reflexivity).
destruct(YaD YF Ydl s)as(k&W).
destruct(YCQ _ _ _ _ _ Run W)as(vs&body&ls&sh&rv&z&cost&Args&L&Call&Work&End&_).
cbn[extra.OPT_MMAP eval]in Args;rewrite Ch in Args;injection Args as<-.
assert(Fn:FLOOKUP Yi(strlit "incorporate_child_on_success")=Some([(strlit "child",One)],(Yh guestFn_incorporate_child_on_success,One)))by(vm_compute;reflexivity).
unfold lookup_code in L;rewrite(proj1 M),Fn in L;destruct(_&&_)%bool in L;[injection L as<- <- <-|discriminate L].
lazymatch type of Call with evaluate(_,?en)=_=>destruct(YetG en z ev child logs tab rv(proj1 M)Ev eq_refl ltac:(lia)Gap LogFit TabFit Logs Table Call)as(G&Frame)end.
assert(Keys:globals t=globals s)by(rewrite End;exact G).
assert(Keep:forall a,YBX ev a ->a<>(ev+n2w 96)%w ->memory t a=memory s a)by(rewrite End;exact Frame).
destruct(evaluate_invariants _ _ _ _ Run)as(Dom&_&Byte&_).
apply(Yf5Y s t ev _ _ _ _ _ _ _ _ _ _ _ _ V);try assumption.
- intros;now rewrite Keys.
- intros a Lo;apply Keep;[intros i I Eq|intro Eq];subst a;try destruct I as[<-|[<-|[<-|[<-|[]]]]];rewrite Yo in Lo by lia;lia.
- intros i I;apply Keep;[intros j J Eq|intro Eq];apply(f_equal w2n)in Eq;destruct I as[<-|[<-|[]]];try destruct J as[<-|[<-|[<-|[<-|[]]]]];rewrite !Yo in Eq by lia;lia.
Qed.
End QbA6.
Module QbA7.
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
Import QT QN QZ Qao QQ Qap QaA Qbb.
Open Scope N_scope.
Local Opaque Yi evaluate.
Import asm.
Import QbY Qaa Q8p Qf1 Qad QA9 Qbs.
Import alignment.
Import Qql QaP Qau QSB QnV QJ QT8 QR9 QdY QbI QUk Qaki Q8p.
Lemma Yf5k {F}(s t:state 64 F)ev rec bs pl rows n bo arr tx log builder msg fence first:mapped s ->YH ev ->Yer s ev rec bs pl rows n bo arr tx log builder msg fence first ->Yy8 s ev bs pl rows n bo arr tx log builder msg fence first ->evaluate(Ypv,s)=(None,t) -> (forall i,Ynv i ->Yj t ev i=Yj s ev i) /\(Yad s ev ->Yad t ev).
Proof.
intros M Fr(Stack&Ix)Valid Run;pose proof Stack as(Ev&Cur& (empty&Empty) &Pl).
pose proof Fr as(Low&Roof&_);change(w2n ev+280<=2965299200)in Roof.
assert(Off:forall i,Ynv i ->w2n(ev+n2w i)%w=w2n ev+i).
{ intros i[->|[->| ->]];apply Yo;change(dimword 64)with 18446744073709551616;lia. }
assert(Away:forall i,Ynv i ->forall j,List.In j[144;152;216] ->(ev+n2w i)%w<>(ev+n2w j)%w).
{ intros i[->|[->| ->]]j[<-|[<-|[<-|[]]]]E;apply WORD_EQ_ADD_LCANCEL in E;discriminate. }
lazymatch goal with|- ?goal=>assert(Enough:(FLOOKUP(globals t)(strlit "frame_mem_ptr")=FLOOKUP(globals s)(strlit "frame_mem_ptr") /\(forall i,Ynv i ->Yj t ev i=Yj s ev i)) ->goal)end.
{ intros(Key&Fields);exact(conj Fields(Yjm s t ev Key Fields)). }
apply Enough;destruct(Ydeg s t M Run)as(len&Len&Limit).
assert(Fit:w2n len+32<dimword 64)by(change(w2n len<=33806089704+31)in Limit;change(dimword 64)with 18446744073709551616;lia).
destruct(decide(len=n2w 0))as[->|NZ].
- destruct(YcMw s t ev empty(proj1 M)Len Ev Empty Run)as(Gl&Keep);split;[now rewrite Gl|intros i I;apply Keep;exact(Away i I)].
- destruct(Yj s ev 216)as[cap]eqn:Capacity.
pose proof(YUs s ev 216 cap M Fr Ev ltac:(cbn;auto)Capacity)as Cap.
destruct(N.lt_ge_cases(w2n cap)(w2n len))as[Grow|Within].
+destruct Ix as(((hp&old&fresh&warm&Ptr&Al&Hi&_) &_) &_).
destruct(Yddx s t ev hp len cap(proj1 M)Ev Ptr Hi Low ltac:(change(dimword 64)with 18446744073709551616;lia)Len Cap Grow Fit Run)as(Keys&Span&_&_&_&Keep).
split;[rewrite Keys,FLOOKUP_UPDATE;reflexivity|].
intros i I;apply Keep;[right;rewrite(Off i I);change(w2n Yy)with scratchStart in Span;lia|exact(Away i I)].
+destruct(Ydeo _ _ _ _ _ _ _ _ _ _ _ _ _ _ Valid len cap Len Capacity NZ Within)as(hp&old&fresh&warm&dst&cap' &Layout&Dst&Cap' &Bound&_).
rewrite Capacity in Cap';injection Cap' as<-;pose proof(proj1 Layout)as(_&_&Hi&_);change(w2n hp<=scratchStart)in Hi.
destruct(YaD YF Ypv s)as(k&W).
destruct(Yddp s t ev dst cap len k(proj1 M)Ev Len Cap(YUs s ev 144 dst M Fr Ev ltac:(cbn;auto)Dst)NZ Within Fit ltac:(pose proof(w2n_lt hp);lia)Run W)as(_&Keys&_&Keep).
split;[apply Keys|intros i I;apply Keep;[right;rewrite(Off i I);lia|apply(Away i I);cbn;auto]].
Qed.
End QbA7.
Module QWn.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QT Qa2 QaP Qao Qaa QZ QaG Qer QaI FrameIterationWork QJ Qab.
Open Scope N_scope.
Import Parameters.
Import Qbs QQ ProtectedGlobal.
Import QaU Qmn QmB QZ Qaa QgT QadJ Qs8 Qef Qao Qa6 QbI Qzs Quz Qye QC0 QWP QaY Qql Qcp QA9 QeR QdY QbA7 QR9.
Lemma Yf5l {F}(s t:state 64 F)ev r:mapped s ->YH ev ->YE s ev ->Yg1 s ev -> (forall v,FLOOKUP(locals s)(strlit "v")=Some v ->N.of_nat(List.length(flatten v))<=4) ->evaluate(Yh guestFn_stack_push,s)=(r,t) ->Yah r -> (forall i,Ynv i ->Yj t ev i=Yj s ev i) /\(Yad s ev ->Yad t ev).
Proof.
intros M Fr Ev Stack Width Run Flow.
destruct Stack as(base&sp&cap&fp&top&B&Sp&Cap&Size&Limit&Low&Gap&High&Bottom&Floor&Ordered&Top).
assert(Off:forall i,Ynv i ->w2n(ev+n2w i)%w=w2n ev+i).
{ intros i I;unfold Ynv in I;rewrite Yo by(pose proof(proj1(proj2 Fr))as EndFr;change(w2n ev+280<=2965299200)in EndFr;change(dimword 64)with 18446744073709551616;lia);reflexivity. }
assert(Free:forall i,Ynv i ->YdBJ ev(ev+n2w i)%w).
{ intros i I j[<-|[<-|[<-|[]]]]E;unfold Ynv in I;apply Ydy in E;try reflexivity;try(change(dimword 64)with 18446744073709551616;lia);lia. }
assert(Key:FLOOKUP(globals t)(strlit "frame_mem_ptr")=FLOOKUP(globals s)(strlit "frame_mem_ptr")).
{ refine(YbP _ _(YbL _ 6) (Yh guestFn_stack_push)_ s t _(proj1 M)Run);vm_compute;reflexivity. }
enough(Fields:forall i,Ynv i ->Yj t ev i=Yj s ev i)by exact(conj Fields(Yjm s t ev Key Fields)).
destruct r as[[| | | |rv|tag exn|evt]|];try contradiction Flow.
- intros i I;unfold Yj;destruct(N.lt_ge_cases(w2n sp)(w2n cap))as[Room|Full].
+apply(Y0f s t ev base cap sp rv M Fr Ev B Sp Cap Room(proj2 Limit)ltac:(pose proof(w2n_lt ev);lia)Width Run);[right;rewrite Off by exact I;lia|apply(Free i I);cbn;auto].
+destruct(N.lt_ge_cases(w2n cap)1024)as[Grow|Max].
*exact(proj1(YdBO s t ev sp cap fp top rv M Fr Ev Sp Cap High Bottom Floor Ordered ltac:(lia)ltac:(lia)Width Run)_ ltac:(rewrite Off by exact I;lia) (Free i I)).
*destruct(YbUb s t ev sp cap _ M Fr Ev Sp Cap Max Full Run)as([Bad|Bad] &_);discriminate Bad.
- change(tag=strlit "EvmErr")in Flow;subst tag;intros;destruct(YQ9 s t ev sp cap exn M Fr Ev Sp Cap Size(proj2 Limit)Run)as(_&_&Eq);unfold Yj;now rewrite(f_equal fst Eq:memory t=memory s).
Qed.
Lemma Yf5m {F}(s t:state 64 F)args ev rec r:mapped s ->YH ev ->Ya6 s ev rec ->evaluate(discard "stack_push" args,s)=(r,t) ->(r=None \/exists exn,r=Some(Exception(strlit "EvmErr")exn)) -> (forall i,Ynv i ->Yj t ev i=Yj s ev i) /\(Yad s ev ->Yad t ev).
Proof.
intros M Fr(Ev&Cur&Empty&Stack)Run Flow;unfold discard in Run;rewrite evaluate_eqn in Run;cbn[evaluate_body]in Run.
destruct(extra.OPT_MMAP _ _)as[vs|]eqn:A in Run;try solve[injection Run as<- <-;destruct Flow as[Bad|(exn&Bad)];discriminate].
destruct(lookup_code _ _ _)as[[p[ls sh]]|]eqn:L in Run;try solve[injection Run as<- <-;destruct Flow as[Bad|(exn&Bad)];discriminate].
destruct(clock s=?0)eqn:Clock in Run;try solve[injection Run as<- <-;destruct Flow as[Bad|(exn&Bad)];discriminate].
assert(Enter:QJ.entry_call s(strlit "stack_push")args p ls sh)by(exists vs;split;[exact A|split;[exact L|now apply N.eqb_neq]]).
destruct(YEa s args p ls sh(proj1 M)Enter)as(-> &Width).
rewrite fix_clock_evaluate in Run;set(en:=set_locals ls(dec_clock s))in*.
destruct(evaluate(Yh guestFn_stack_push,en))as[[res|]z]eqn:Body in Run; [destruct res|];try solve[injection Run as<- <-;destruct Flow as[Bad|(exn&Bad)];discriminate].
- destruct(negb _)in Run;[injection Run as<- <-;destruct Flow as[Bad|(exn&Bad)];discriminate|injection Run as<- <-].
exact(Yf5l en z ev _ M Fr Ev Stack Width Body Logic.I).
- injection Run as<- <-;destruct Flow as[Bad|(exn&Eq)];[discriminate|injection Eq as -> ->].
exact(Yf5l en z ev _ M Fr Ev Stack Width Body eq_refl).
Qed.
Theorem Yf5n {F}(s t:state 64 F)p ev rec r bs pl rows n bo arr tx log builder msg fence first: (p=YA1 \/p=YuQ) ->mapped s ->YH ev ->Yer s ev rec bs pl rows n bo arr tx log builder msg fence first ->Yy8 s ev bs pl rows n bo arr tx log builder msg fence first ->evaluate(p,s)=(r,t) -> (r=None \/exists exn,r=Some(Exception(strlit "EvmErr")exn)) -> (forall i,Ynv i ->Yj t ev i=Yj s ev i) /\(Yad s ev ->Yad t ev).
Proof.
intros Q M Fr I V E Flow;assert(Shape:p=Seq Ypv(Yz6 p))by(destruct Q as[->| ->];reflexivity).
rewrite Shape in E at 1;destruct(Yqs Ypv(Yz6 p)s t r ltac:(apply Yni;unfold Ym5;cbn[List.In];tauto) (proj1 M)E Flow)as(u&SetData&Push).
destruct(Yder s u ev rec _ _ _ _ _ _ _ _ _ _ _ _ M Fr I V SetData)as(Iu&Vu).
pose proof(YI _ _ _ _ SetData M)as Mu.
destruct(Yf5k s u ev rec _ _ _ _ _ _ _ _ _ _ _ _ M Fr I V SetData)as(SetFields&SetBuffer).
enough(Pushed:(forall i,Ynv i ->Yj t ev i=Yj u ev i) /\(Yad u ev ->Yad t ev)).
{ destruct Pushed as(Fields&Pl);split;[intros i Off;rewrite(Fields i Off);apply SetFields;exact Off|auto]. }
destruct Q as[->| ->];[change(evaluate(discard "stack_push"[YZL 0],u)=(r,t))in Push|change(evaluate(discard "stack_push"[YZL 1],u)=(r,t))in Push];eapply(Yf5m u t _ ev rec r Mu Fr(proj1 Iu));eassumption.
Qed.
End QWn.
Module Qhr.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QT QN Qao Qfx QaG QaI QJ Qa5 FrameIterationWork QaR Qab.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import Qfd Qao FrameIterationWork QeR.
Import Parameters.
Import QL6 Qbr Qa5 QaG QaR Qfd QdN Qkd.
Section ActiveDriver.
Context {F:Type}.
Variables bs pl rows n bo arr tx log:word 64.
Variable builder:Qat.builder_region.
Variables msg fence first:word 64.
Definition YmJ(s:state 64 F):Prop:=exists ev rec a b,YH ev/\scratchStart<=w2n rec/\w2n rec+104<=w2n ev/\ YgH s ev rec bs pl rows n bo arr tx log builder msg fence first a b.
Lemma Yo5(s t:state 64 F):Yl t=Yl s ->YmJ s ->YmJ t.
Proof.
intros Eq(ev&rec&a&b&Fr&Lo&Gap&L);exists ev,rec,a,b;exact(conj Fr(conj Lo(conj Gap(Yhw s t ev rec bs pl rows n bo arr tx log builder msg fence first a b Eq L)))).
Qed.
Lemma Yf5o(s:state 64 F)child:YE s child ->YmJ s ->YDY s child.
Proof.
intros Active(ev&rec&a&b&Fr&Lo&Gap&Stack&Tables& (hp&Rows) &Links).
pose proof(proj1 Stack)as E;unfold YE in E,Active;rewrite Active in E;injection E as<-.
exists hp,a,b;split;[destruct Fr as(_&Max&_);change(w2n child+280<=2965299200)in Max;change(dimword 64)with 18446744073709551616;lia|exact Rows].
Qed.
Definition Yf5p(s:state 64 F)(op:word 8):Prop:=YdC3 s op \/Yxl YcP 3(w2w op)=true.
End ActiveDriver.
End Qhr.
Module QbA8.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QT QN Qao Qfx QaI QJ Qa5 FrameIterationWork QaR Qab.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import Qao FrameIterationWork.
Import Parameters.
Import Qbr QHQ Qhr.
Section Combined.
Context {F:Type}.
Variables bs pl rows n bo arr tx log:word 64.
Variable builder:Qat.builder_region.
Variables msg fence first:word 64.
Local Abbreviation W:= (@YmJ F bs pl rows n bo arr tx log builder msg fence first).
Definition Yf5q(x:state 64 F):=W x/\YGY x.
Lemma Yf5r(x y:state 64 F):Yl y=Yl x ->Yf5q x ->Yf5q y.
Proof.
intros E(A&B);exact(conj(Yo5 bs pl rows n bo arr tx log builder msg fence first x y E A) (YdcD x y E B)).
Qed.
End Combined.
End QbA8.
Module Qn2.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QT QN Qao Qfx QaI QJ Qa5 FrameIterationWork QaR Qab.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import Qao FrameIterationWork.
Import Parameters.
Import Qbr Qhr QbA8 QSl Qe8.
Section Joint.
Context {F:Type}.
Variables bs pl rows n bo arr tx log:word 64.
Variable builder:Qat.builder_region.
Variables msg fence first:word 64.
Local Abbreviation W:= (@YmJ F bs pl rows n bo arr tx log builder msg fence first).
Local Abbreviation WB:= (@Yf5q F bs pl rows n bo arr tx log builder msg fence first).
Local Abbreviation Ix:= (fun x:state 64 F=>YeT x bs pl rows n bo arr tx log builder msg fence first).
Definition Yfh(x:state 64 F):=Ix x/\WB x.
Lemma YpD(x y:state 64 F):Yl y=Yl x ->Yfh x ->Yfh y.
Proof.
intros E(I&B);split;[exact(YMq x y _ _ _ _ _ _ _ _ _ _ _ _ E I)|exact(Yf5r bs pl rows n bo arr tx log builder msg fence first x y E B)].
Qed.
End Joint.
End Qn2.
Module QbA9.
Import alignment.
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
Import QaX Qad.
Import SourceSemantics.
Import QaT.
Local Opaque guestAst Yi.
Import lemmas.
Import QgU QbX Qab Qau Qfq Qa7 Qbv Qad2 Qi5 Qao.
Lemma Yf5s {F}(s:state 64 F)hp msg child other:YdAT s hp msg other ->YH child ->w2n hp<=w2n Yy ->Y8(memory s)child 168=Y8(memory s)msg 152 ->Y8(memory s)child 176=Y8(memory s)msg 160 ->exists a b,Yfp s hp child a b.
Proof.
intros G Fr Limit A B;destruct(YdAU s hp msg child other G A B)as(a&b&Pa&Pb&Wa&Wb&Ra&Rb&Apart).
destruct Fr as(Low&_);change(w2n Yy<=w2n child)in Low.
exists a,b;exact(conj Pa(conj Pb(conj Wa(conj Wb(conj Ra(conj Rb(conj Apart(conj(YdAW s hp a child(proj1 Ra)ltac:(lia))(YdAW s hp b child(proj1 Rb)ltac:(lia)))))))))).
Qed.
End QbA9.
Module QhX.
Import alignment.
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
Import QZ QgU QbX Qab Qau Qfq Qa7 QrK QcI QaC QaL Qad2 Qao QbA9 Qcv Qb1 Qmf.
  Definition YbW {F}(s:state 64 F)msg off:=exists hp r,Yj s msg off=Word(Yq r) /\YaR s hp r.
Lemma Yf5t {F}(s:state 64 F)msg off hp r:YbW s msg off ->Yj s msg off=Word(Yq r) ->Ybj s hp r ->YDS s r.
Proof.
intros(top&a&WordA&Ready&Linked)WordR R.
rewrite WordR in WordA;injection WordA as E.
rewrite(Ya8 s hp top r a R Ready E);exact Linked.
Qed.
Lemma Yf5u {F}(s:state 64 F)ev bs pl rows n bo arr tx log builder msg fence first:Yam s bs pl rows n bo arr tx log builder msg fence first ->YH ev ->Ybi s ev msg ->YbW s msg 152 ->YbW s msg 160 ->Ykx s bs pl rows n bo arr tx log builder msg fence first ev.
Proof.
intros Tables Fr Links A B.
pose proof Tables as(hp&old&fresh&warm&H&_&Limit&_&_&_&_&_&_&_&_&_&W&Group&Unique&_).
assert(Access:YdAT s hp msg(old++fresh)).
{ unfold message_access_rows in W.
inversion W as[|a0 a l0 m0 R0 W1];subst;inversion W1 as[|a1 b l1 m1 R1 W2];subst;inversion W2;subst.
exists a,b;split;[exact W|split].
- apply(Yf5t s msg 152 hp a A(proj2(proj1 R0))).
apply(proj1(proj1 Group a ltac:(apply in_or_app;right;cbn;auto))).
- split.
+apply(Yf5t s msg 160 hp b B(proj2(proj1 R1))).
apply(proj1(proj1 Group b ltac:(apply in_or_app;right;cbn;auto))).
+eexists;exact(conj Group Unique). }
destruct(Yf5s s hp msg ev _ Access Fr Limit(proj1 Links)(proj2 Links))as(a&b&Pair).
exists a,b;exact(conj Tables(conj(ex_intro _ hp Pair)Links)).
Qed.
End QhX.
Module QbAA.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import QN QT QJ QQ QaT Qae Qab QU Qar Qaa QZ.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import Qh8 Qhl.
Import lemmas.
Import panLang.
Import Parameters.
Import alignment.
Import QaX.
Local Abbreviation code_row:=(Build_record_table 40 52 56 8).
Import Qfl Qar QPP QbJ.
Local Abbreviation getcode:=(Yh guestFn_get_code).
Import QQv Qmc Qbb QaYY QTy QDg Qha Qau Qa7 Q8w QtX QgN QTf Qbh Q7n QaL Qe8 Qaji Qbv QakI Qakj Qbs QaG QaP Qar Qakm Qaz3 Qi5 Qb1 QCh Quz Q7o QaA Qap Qcp Qao Qaz5 QUA QDO QhX Qn2 QrA QdY QbI Qcq.
  Theorem Yf5v {F}(s t:state 64 F)child floor account storage parent previous k bs pl rows n bo arr tx log builder msg fence first:mapped s ->Ya s(strlit "child")child ->YH child ->Yfp s floor child account storage ->Ybi s child msg ->YH parent ->scratchStart<=w2n previous ->w2n previous+104<=w2n parent ->Ybi s parent msg ->Yjj s parent previous ->YeT s bs pl rows n bo arr tx log builder msg fence first ->evaluate(Yir,s)=(None,t) ->source_work YF Yir s=Some k ->k<=2+YeW6(memory s)child/\Yfh bs pl rows n bo arr tx log builder msg fence first t/\ (forall a,scratchStart<=w2n a ->memory t a=memory s a) /\ (forall v,YH v ->Ybi s v msg ->Ybi t v msg).
Proof.
intros M Ch(Low&Roof&_)Access Links Fp Prev Gap Parent(Stack&Buffer)Ix E W.
destruct(YBT s bs pl rows n bo arr tx log builder msg fence first Ix)as(hp&old&fresh&warm&Layout& ((_&Cache&Idx) &Order)).
pose proof Layout as(H&Al&Hi&_&_&_&Msg&Top&_&_&_&_&Warm&Gr&_).
destruct(YVR s hp floor child msg old fresh warm account storage _ Warm Gr Access Links)as(-> &AR&SR).
destruct Access as(A&B&A20&S52&_&_&Away&_).
change(w2n child+280<=2965299200)in Roof;change(w2n hp<=scratchStart)in Hi.
destruct(YeWJ s t child hp account storage k M Ch ltac:(lia)ltac:(change(dimword 64)with 18446744073709551616;lia)A B A20 S52 AR SR Away E W)as(Price&AT&ST&Write).
pose proof(fun key=>YeWF s t None key(proj1 M)E)as Keys.
destruct(evaluate_invariants _ _ _ _ E)as(Dom&_&Byte&_).
destruct(YeWP s t bs pl rows n bo arr tx log builder msg fence first hp old fresh account storage Layout Keys Dom Byte Write AT ST)as(New&Keep).
assert(Ptr:Yn t hp)by(unfold Yn;rewrite Keys;exact H).
destruct(Yde6 s t bs pl rows n bo arr tx log builder msg fence first hp hp old fresh[account;storage]Layout H Ptr(N.le_refl _)Cache Idx Dom Byte Keep)as(Ct&It).
assert(Slots:forall i,i+8<=176 ->Y8(memory t)msg i=Y8(memory s)msg i).
{ intros i Fit;unfold Y8;rewrite Keep;[reflexivity|right;right;left;unfold YA;rewrite Yo by(pose proof(w2n_lt hp);lia);lia]. }
assert(High:forall addr,scratchStart<=w2n addr ->memory t addr=memory s addr).
{ intros addr Above;apply Write;intros[In|In];[apply(YeWK s hp account AR)in In|apply(YeWK s hp storage SR)in In];lia. }
assert(Fields:forall i,i<=272 ->Yj t parent i=Yj s parent i).
{ intros i Small;unfold Yj;apply High;destruct Fp as(Base&Fit&_).
change(w2n parent+280<=2965299200)in Fit;rewrite Yo by(change(dimword 64)with 18446744073709551616;lia);lia. }
assert(St:Ya6 t parent previous).
{ destruct Stack as(Ev&Cur& (e&Empty) &base&h&cap&fp&top&Facts).
split;[unfold YE;now rewrite Keys|split;[now rewrite Keys|split;[exists e;now rewrite Keys|]]].
exists base,h,cap,fp,top;rewrite(Fields 8 ltac:(lia)),(Fields 16 ltac:(lia)),(Fields 232 ltac:(lia)),!Keys;exact Facts. }
assert(Bt:Yad t parent).
{ apply(Yjm s t parent(Keys _));[intros i I;apply Fields;unfold Ynv in I;lia|exact Buffer]. }
assert(Pt:Ybi t parent msg).
{ destruct Parent as(PA&PK);unfold Ybi;rewrite !Slots by lia.
split;unfold Y8 in*;unfold Yj in Fields;rewrite Fields by lia;assumption. }
assert(T:Yam t bs pl rows n bo arr tx log builder msg fence first)by(exists hp,old,fresh,[account;storage];exact New).
destruct Links as(AA&AK).
assert(LA:YbW t msg 152).
{ exists hp,account;split;[rewrite Ybs,Slots by lia;now rewrite A,AA|exact AT]. }
assert(LK:YbW t msg 160).
{ exists hp,storage;split;[rewrite Ybs,Slots by lia;now rewrite B,AK|exact ST]. }
destruct(Yf5u t parent bs pl rows n bo arr tx log builder msg fence first T Fp Pt LA LK)as(a&b&G).
split;[exact Price|split].
2:{ split;[exact High|].
intros v(Base&Fit&_) (Va&Vk).
change(w2n v+280<=2965299200)in Fit.
unfold Ybi;rewrite !Slots by lia.
split;unfold Y8 in*;rewrite High by(rewrite Yo by(change(dimword 64)with 18446744073709551616;lia);lia);assumption. }
split;[split;[exact(conj T(conj Ct It))|unfold ordered_message_handles in*;now rewrite !Slots by lia]|split].
- exists parent,previous,a,b;exact(conj Fp(conj Prev(conj Gap(conj St G)))).
- exists parent,previous;exact(conj Fp(conj Gap(conj St Bt))).
Qed.
  End QbAA.
Module QUV.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import QN QT QJ QQ QaT Qab QU.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import Qh8 Qhl.
Import lemmas.
Import panLang.
Import Parameters.
Import alignment.
Import QaX.
Local Abbreviation code_row:=(Build_record_table 40 52 56 8).
Import Qfl QPP QbJ.
Local Abbreviation getcode:=(Yh guestFn_get_code).
Import QQv Qmc Qbb QaYY QTy QDg Qha Qau Qa7 Q8w QtX QgN QTf Qbh Q7n QakI Qakj Qbs Qql QaG QaP Qakm Qi5 Qb1 Quz Q7o QaA Qap Qao Qaz5 QUA QDO Qn2 QbI QbAA QR9 QcI.
  Theorem Yf5w {F}(s u z:state 64 F)child parent previous k bs pl rows n bo arr tx log builder msg fence first:Yfh bs pl rows n bo arr tx log builder msg fence first s ->YE s child ->YH parent ->scratchStart<=w2n previous ->w2n previous+104<=w2n parent ->Ybi s parent msg ->mapped u ->Ya u(strlit "child")child ->Yer u parent previous bs pl rows n bo arr tx log builder msg fence first ->Yad u parent ->Yy8 u parent bs pl rows n bo arr tx log builder msg fence first -> (memory u,memaddrs u,be u)=(memory s,memaddrs s,be s) ->evaluate(Yir,u)=(None,z) ->source_work YF Yir u=Some k ->k<=2+YeW6(memory u)child/\Yfh bs pl rows n bo arr tx log builder msg fence first z/\ Yer z parent previous bs pl rows n bo arr tx log builder msg fence first/\ Yy8 z parent bs pl rows n bo arr tx log builder msg fence first/\ (forall a,scratchStart<=w2n a ->memory z a=memory s a) /\ (forall v,YH v ->Ybi s v msg ->Ybi z v msg).
Proof.
intros(_& (ev&rec&a&b&Fc&_&_& (Ev&_) &_& (floor&Rows) &Links) &_)Ch Fp Low Gap Parent M Name Active Buf Valid View Call W.
unfold YE in Ev,Ch;rewrite Ch in Ev;injection Ev as<-.
assert(Mem:memory u=memory s)by exact(f_equal(fun x=>fst(fst x))View).
assert(Dom:memaddrs u=memaddrs s)by exact(f_equal(fun x=>snd(fst x))View).
assert(Byte:be u=be s)by exact(f_equal snd View).
assert(Ru:Yfp u floor child a b).
{ destruct Rows as(A&B&Wa&Wb&Ra&Rb&Sep).
unfold Yfp;rewrite Mem;exact(conj A(conj B(conj Wa(conj Wb(conj(Yid s u floor a Mem Dom Byte Ra)(conj(Yid s u floor b Mem Dom Byte Rb)Sep)))))). }
pose proof(Yoq s u child msg Mem Links)as Lu.
destruct(Yf5v u z child floor a b parent previous k bs pl rows n bo arr tx log builder msg fence first M Name Fc Ru Lu Fp Low Gap(Yoq s u parent msg Mem Parent) (conj(proj1 Active)Buf) (proj2 Active)Call W)as(Price&Joint&High&Frames).
destruct(YeWR u z child floor a b parent previous bs pl rows n bo arr tx log builder msg fence first M Name Fc Fp Ru Lu Active Valid Call)as(Post&Vz).
split;[exact Price|split;[exact Joint|split;[exact Post|split;[exact Vz|split]]]].
- intros addr Hi;rewrite High by exact Hi;now rewrite Mem.
- intros v Fr L;exact(Frames v Fr(Yoq s u v msg Mem L)).
Qed.
End QUV.
Module QbAB.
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
Import QT QN QQ QdP.
Import asm.
Import panLang.
Open Scope N_scope.
Import Qp5 Qa6 QlW.
Local Opaque evaluate.
Import QZ QjF QfC.
Import alignment.
Local Opaque Yi.
Import Qao.
Import Qr6 QEN Qsu QJ Qcw Qab QP5 QaG.
Import FrameIterationWork.
Import Qye Qql QA9 Qzs Quz Ql8 QZ QR9 QVa QC0 QdY QbI QWn.
Definition Yf5x {F}(s t:state 64 F)ev:= (forall i,Ynv i ->Yj t ev i=Yj s ev i) /\(Yad s ev ->Yad t ev).
Lemma Yf5y {F}(s u t:state 64 F)ev:Yf5x s u ev ->Yf5x u t ev ->Yf5x s t ev.
Proof. intros(A&P)(B&Q);split;[intros i I;now rewrite(B i I),(A i I)|auto]. Qed.
Lemma Yf5z {F}(s t:state 64 F)ev r:mapped s ->YE s ev ->evaluate(YoL,s)=(r,t) ->Yf5x s t ev.
Proof.
intros M Ev E;assert(Fields:forall i,Ynv i ->Yj t ev i=Yj s ev i).
{ intros i I;apply(YNn s t ev r(proj1 M)Ev E);intros j J Eq;apply WORD_EQ_ADD_LCANCEL in Eq;destruct I as[->|[->| ->]],J as[<-|[<-|[<-|[<-|[]]]]];discriminate Eq. }
split;[exact Fields|apply(Yjm s t ev);[apply(Y9I s t r _(proj1 M)E)|exact Fields]].
Qed.
Theorem Yf60 {F}(s t:state 64 F)p ev rec r bs pl rows n bo arr tx log builder msg fence first: (p=Yke \/p=YlQ) ->mapped s ->YH ev -> (forall f u,(f=Yir \/f=Ydl) ->evaluate(f,s)=(None,u) ->Yer u ev rec bs pl rows n bo arr tx log builder msg fence first/\Yy8 u ev bs pl rows n bo arr tx log builder msg fence first/\Yf5x s u ev) ->evaluate(p,s)=(r,t) ->(r=None \/exists exn,r=Some(Exception(strlit "EvmErr")exn)) ->Yf5x s t ev.
Proof.
intros Which M Fr Prefix Run Flow;destruct Which as[->| ->].
- rewrite failed_message_code in Run.
destruct(Yqs Yir _ _ _ _ ltac:(apply Yni;unfold Ym5;cbn[List.In];tauto) (proj1 M)Run Flow)as(a&Roll&After).
destruct(Prefix _ _(or_introl eq_refl)Roll)as(Ia&Va&Pa);pose proof(YI _ _ _ _ Roll M)as Ma.
destruct(Yqs YWw _ _ _ _ ltac:(apply Yni;unfold Ym5;cbn[List.In];tauto) (proj1 Ma)After Flow)as(b&Merge&Next).
destruct(Yqs Yqy _ _ _ _ ltac:(apply Yni;unfold Ym5;cbn[List.In];tauto) (eq_trans(evaluate_code_invariant _ _ _ _ Merge)(proj1 Ma))Next Flow)as(c&Refund&End).
assert(Account:evaluate(YoL,a)=(None,c)).
{ unfold YoL;rewrite evaluate_eqn;cbn[evaluate_body];rewrite fix_clock_evaluate,Merge;exact Refund. }
pose proof(Ydec a c ev rec None _ _ _ _ _ _ _ _ _ _ _ _ Ma Fr Ia Account)as Ic.
pose proof(Yf5e a c None ev _ _ _ _ _ _ _ _ _ _ _ _ Ma Fr(proj1(proj1 Ia))Va Account)as Vc.
apply(Yf5y s a t ev Pa);apply(Yf5y a c t ev(Yf5z a c ev None Ma(proj1(proj1 Ia))Account)).
exact(Yf5n c t YA1 ev rec r _ _ _ _ _ _ _ _ _ _ _ _(or_introl eq_refl)(YI _ _ _ _ Account Ma)Fr Ic Vc End Flow).
- destruct(Yqs Ydl _ _ _ _ ltac:(apply Yni;unfold Ym5;cbn[List.In];tauto) (proj1 M)Run Flow)as(a&Merge&End).
destruct(Prefix _ _(or_intror eq_refl)Merge)as(Ia&Va&Pa);apply(Yf5y s a t ev Pa).
exact(Yf5n a t YuQ ev rec r _ _ _ _ _ _ _ _ _ _ _ _(or_intror eq_refl)(YI _ _ _ _ Merge M)Fr Ia Va End Flow).
Qed.
End QbAB.
Module QbAC.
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
Import QT QN QdP.
Import asm.
Import panLang.
Open Scope N_scope.
Import Qp5 Qa6 QlW.
Local Opaque evaluate.
Import QjF QfC.
Import alignment.
Local Opaque Yi.
Import Qao.
Import Qr6 QEN Qsu QJ Qcw Qab QP5.
Import FrameIterationWork.
Import Qql Qzs Qn2 QdI Qb1.
Import QaP QFS Qi5 QcI.
Lemma Yf61 {F}(s u:state 64 F)parent previous bs pl rows n bo arr tx log builder msg fence first:Yfh bs pl rows n bo arr tx log builder msg fence first s ->YH parent ->Ybi s parent msg ->Yer u parent previous bs pl rows n bo arr tx log builder msg fence first -> (memory u,memaddrs u,be u)=(memory s,memaddrs s,be s) ->exists a b,Ydg u bs pl rows n bo arr tx log builder msg fence first parent a b.
Proof.
intros(_& (ev&rec&a&b&_&_&_&_&G) &_)Fr Links Active View.
destruct(YdCy s _ _ _ _ _ _ _ _ _ _ _ _ ev parent a b G Fr Links)as(_& (floor&A&B&Wa&Wb&Ra&Rb&Sep) &_).
assert(Mem:memory u=memory s)by exact(f_equal(fun x=>fst(fst x))View).
assert(Dom:memaddrs u=memaddrs s)by exact(f_equal(fun x=>snd(fst x))View).
assert(Byte:be u=be s)by exact(f_equal snd View).
exists a,b;split;[exact(proj1(proj1(proj2 Active)))|split;[|exact(Yoq s u parent msg Mem Links)]].
exists floor;unfold Yfp;rewrite Mem;exact(conj A(conj B(conj Wa(conj Wb(conj(Yid s u floor a Mem Dom Byte Ra)(conj(Yid s u floor b Mem Dom Byte Rb)Sep)))))).
Qed.
End QbAC.
Module QbAD.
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
Import QT QN QdP.
Import asm.
Import panLang.
Open Scope N_scope.
Import Qp5 Qa6 QlW.
Local Opaque evaluate.
Import Qa3 QJ Qao QaP.
Import ProtectedGlobal Ql8.
Import Qa2.
Lemma Yf62 {F}(s t:state 64 F)r key:List.In key(map strlit["bs";"ts";"ev";"cur_cont";"evm_empty";"scratch_ptr";"frame_mem_ptr"]) ->code s=Yi ->evaluate(Ydl,s)=(r,t) ->FLOOKUP(globals t)key=FLOOKUP(globals s)key.
Proof.
intro In;apply(YbP key _(YbL key 12)Ydl).
repeat destruct In as[<-|In];try contradiction;vm_compute;reflexivity.
Qed.
End QbAD.
Module QbAE.
Import Base Classical.
Import words.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import Ast.
Import QT Qbq Qdd QaS Qfz Qad Qjc Ql8 Qae QQ QJ.
Import alignment.
Import finite_map.
Open Scope N_scope.
Definition Yf63:=map strlit["incorporate_child_on_error";"memcpy";"lst_push";"log_append";"htab_item";"htab_find_leaf";"htab_grow";"htab_new_node";"htab_new_leaf";"memeq";"htab_first_diff";"htab_new_internal";"htab_set";"htab_union_into";"incorporate_child_on_success"].
Definition Yf64:=fold_left YqS Yf63 YM4.
Example success_heap_checked:arena_check Yf64 Ydl=true.
Proof. vm_compute;reflexivity. Qed.
Import QhC.
Lemma Yf65 {F} p(s t:state 64 F)hp r:arena_check Yf64 p=true ->mapped s ->Yn s hp ->aligned 3 hp ->w2n hp<=w2n Yy ->evaluate(p,s)=(r,t) ->successful r ->exists stop,Yn t stop/\aligned 3 stop/\w2n hp<=w2n stop<=w2n Yy.
Proof.
intros Checked M Ptr Al Limit E Good.
assert(Frontier:@Y7g(YaK(w2n hp))F p).
{ refine(Yql _(Ytj(w2n hp))_ _ _ Checked).
exact(Ypf YqS(@Yta(YaK(w2n hp))F) (@YDk(YaK(w2n hp))(Ytj(w2n hp))F)Yf63 YM4(YbJD(w2n hp))). }
assert(Alignment:@Y7g Yzy F p).
{ refine(Yql _ Y6C _ _ _ Checked).
exact(Ypf YqS(@Yta Yzy F) (@YDk Yzy Y6C F)Yf63 YM4 YbkB). }
destruct(Frontier s t r M(ex_intro _ hp(conj Ptr(conj(N.le_refl _)Limit)))E Good)as(stop&End&Span).
destruct(Alignment s t r M(ex_intro _ hp(conj Ptr Al))E Good)as(w&W&Alw);rewrite End in W;injection W as<-.
exists stop;auto.
Qed.
Lemma Yf66 {F}(s t:state 64 F)hp:mapped s ->Yn s hp ->aligned 3 hp ->w2n hp<=w2n Yy ->evaluate(Ydl,s)=(None,t) ->exists stop,Yn t stop/\aligned 3 stop/\w2n hp<=w2n stop<=w2n Yy.
Proof. intros M H A L E;exact(Yf65 _ s t hp None success_heap_checked M H A L E Logic.I). Qed.
End QbAE.
Module Q84.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import QN QT QJ QaT Qab Qaa.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import Qh8 Qhl.
Import lemmas.
Import panLang.
Import Parameters.
Import alignment.
Import QaX.
Local Abbreviation code_row:=(Build_record_table 40 52 56 8).
Import Qfl QPP QbJ.
Local Abbreviation getcode:=(Yh guestFn_get_code).
Import QQv Qmc Qbb QaYY QTy QDg Qha Qau Qa7 Q8w QtX QgN QTf Qbh Q7n QakI Qakj Qbs Qey QaP Qakm Qao Qaz5 QUA QPw Q9E.
Definition YBe:list N:=[8;16;24;32;40;144;216;232].
Definition Yf67 bs tx msg items parent a:=YiD bs tx msg items a \/exists i,List.In i YBe/\a=(parent+n2w i)%w.
Lemma Yf68 {F}(s:state 64 F)bs pl rows n bo arr tx log builder msg fence first hp old fresh warm parent:YgV s bs pl rows n bo arr tx log builder msg fence first hp old fresh warm ->YH parent ->forall a,Yf67 bs tx msg((old++fresh)++warm)parent a ->YBX parent a/\a<>(parent+n2w 96)%w.
Proof.
intros Layout(Floor&Roof&_)a[I|(i&In& ->)];change(w2n parent+280<=2965299200)in Roof.
- pose proof(YtT s bs pl rows n bo arr tx log builder msg fence first hp old fresh warm Layout a I)as Low.
pose proof Layout as(_&_&Limit&_);change(w2n hp<=scratchStart)in Limit.
split;[apply below_refund;[change(dimword 64)with 18446744073709551616;lia|lia]|].
intro E;subst a;rewrite Yo in Low by(change(dimword 64)with 18446744073709551616;lia);lia.
- unfold YBe in In;split.
+intros j J E;apply WORD_EQ_ADD_LCANCEL in E;repeat destruct In as[<-|In];try contradiction;repeat destruct J as[<-|J];try contradiction;discriminate E.
+intro E;apply WORD_EQ_ADD_LCANCEL in E;repeat destruct In as[<-|In];try contradiction;discriminate E.
Qed.
End Q84.
Module QPp.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import QN QT QJ QaT Qab.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import Qh8 Qhl.
Import lemmas.
Import panLang.
Import Parameters.
Import alignment.
Import QaX.
Local Abbreviation code_row:=(Build_record_table 40 52 56 8).
Import Qfl QPP QbJ.
Local Abbreviation getcode:=(Yh guestFn_get_code).
Import QQv Qmc Qbb QaYY QTy QDg Qha Qau Qa7 Q8w QtX QgN QTf Qbh Q7n QakI Qakj Qbs QaP Qakm Qao Qaz5 QUA Q84.
Definition YOj(l data:word 64)cap:footprint:=fun a=> (exists i,List.In i[0;8;16] /\a=(l+n2w i)%w) \/ (w2n data<=w2n a/\w2n a<w2n data+8*cap).
End QPp.
Module QbAF.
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
Import QN QT QU Qam QZ QaH QmX Qa6 QlW.
Open Scope N_scope.
Local Opaque Yi evaluate.
Import Qvs QQ Qae Qad Qbb QqB Qaa Qaz Qf4 Qax QaP.
Theorem Yf69 {F}(s t:state 64 F)ev entry l data hp count cap rv:mapped s ->Yn s hp ->w2n hp<=w2n Yy ->w2n Yy<=w2n l ->0<cap ->count<=cap ->w2n data+8*cap<=w2n l ->w2n l+24<=dimword 64 ->16*cap<dimword 64 ->Ya s(strlit "e")ev ->Ya s(strlit "log")entry ->Yj s ev 88=panSem.Word l ->Ye4 s l data count cap ->evaluate(Yh guestFn_log_append,s)=(Some(panSem.Return rv),t) ->let spare:=count<?cap in let base:=if spare then data else hp in let capacity:=if spare then cap else 2*cap in Ye4 t l base(count+1)capacity/\count+1<=capacity/\w2n base+8*capacity<=w2n l/\ Yj t base(count*8)=panSem.Word entry/\(spare=false ->w2n hp+16*cap<=w2n Yy).
Proof.
intros M H Limit Floor Pos Fit Old Room Size E Lg List Words Run;cbn zeta.
destruct(Ybd _ _ _ _ _ _ _ _ Run)as(args&b&ls&sh&slot&z&last&Args&Look&Call&Body& ->).
lazymatch type of Args with extra.OPT_MMAP _[?read;_] =_=>set(field:=read)in Args end.
cbn[extra.OPT_MMAP]in Args;destruct(eval s field)as[v|]eqn:R;[|discriminate Args].
pose proof(YtG s _ ev 88 _ v E List R)as ->;injection Args as<-.
assert(Fn:FLOOKUP Yi(strlit "lst_push")=Some([(strlit "l",One);(strlit "esz",One)],(Yh guestFn_lst_push,One)))by(vm_compute;reflexivity).
unfold lookup_code in Look;rewrite(proj1 M),Fn in Look;destruct(_&&_)%bool in Look;[injection Look as<- <- <-|discriminate Look].
change(evaluate(Yh guestFn_lst_push,YMv s l)=(Some(panSem.Return slot),z))in Call.
destruct(YdU4 s z l data hp count cap slot M H Limit Size Fit Words Call)as(-> &Header&Span).
set(base:=if count<?cap then data else hp)in*;set(capacity:=if count<?cap then cap else 2*cap)in*.
set(ptr:=(base+n2w count*n2w 8)%w)in*.
assert(Bounds:count+1<=capacity/\w2n base+8*capacity<=w2n l).
{ unfold base,capacity;destruct(count<?cap)eqn:Small;[apply N.ltb_lt in Small;lia|specialize(Span eq_refl);lia]. }
assert(Addr:w2n ptr=w2n base+count*8)by(unfold ptr;rewrite word_mul_n2w,Yo by lia;reflexivity).
destruct(YcY _ _ _ _ _ _ Body)as(u&Put&End);apply YpX in End;subst last.
lazymatch type of Put with evaluate(_,?st0)=_=>assert(S:Ya st0(strlit "slot")ptr)by(unfold Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity);assert(L:Ya st0(strlit "log")entry)by(unfold Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact Lg)end.
destruct(YbS _ u(Var Local(strlit "slot")) (Var Local(strlit "log"))_ _ S L Put)as(_&Stored&Frame).
split;[|split;[exact(proj1 Bounds)|split;[exact(proj2 Bounds)|]]].
- destruct Header as(B&N&Cap);unfold Ye4,Yj;change(memory u(l+n2w 0)%w=panSem.Word base/\memory u(l+n2w 8)%w=panSem.Word(n2w(count+1)) /\memory u(l+n2w 16)%w=panSem.Word(n2w capacity)).
rewrite !Frame;[auto| | |];intro Eq;apply(f_equal w2n)in Eq;rewrite Yo in Eq by lia;lia.
- split;[unfold Yj;change(memory u(base+n2w(count*8))%w=panSem.Word entry);rewrite<-word_mul_n2w;exact Stored|exact Span].
Qed.
End QbAF.
Module QBW.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import QN QT QJ QQ QaT Qae Qad Qab QU Qaa QZ.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import Qh8 Qhl.
Import lemmas.
Import panLang.
Import Parameters.
Import alignment.
Import QaX.
Local Abbreviation code_row:=(Build_record_table 40 52 56 8).
Import Qfl QPP QbJ.
Local Abbreviation getcode:=(Yh guestFn_get_code).
Import QQv Qmc Qbb QaYY QTy QDg Qha Qau Qa7 Q8w QtX QgN QTf Qbh Q7n QakI Qakj Qbs QaP Qakm Qao Qaz5 QUA Q84 Qad QPp QbAF Qf4 QQI Qvs.
Definition Yje {F}(s:state 64 F)parent(P:footprint):=exists l data count cap,Yj s parent 88=panSem.Word l/\Ye4 s l data count cap/\ scratchStart<=w2n l/\w2n l+24<=w2n parent/\0<cap/\count<=cap/\w2n data+8*cap<=w2n l/\ Yiy P(YOj l data cap).
Theorem Yf6A {F}(s t:state 64 F)parent entry cursor rv(P:footprint):mapped s ->YH parent ->Yn s cursor ->w2n cursor<=w2n Yy -> (forall a,P a ->w2n a+8<=w2n cursor \/w2n parent<=w2n a) ->P(parent+n2w 88)%w ->Yje s parent P ->Ya s(strlit "e")parent ->Ya s(strlit "log")entry ->evaluate(Yh guestFn_log_append,s)=(Some(panSem.Return rv),t) ->Yje t parent P/\forall a,P a ->memory t a=memory s a.
Proof.
intros M Fr H Hi Band PubP(l&data&count&cap&Pub&Words&Floor&Head&Pos&Fit&Top&Sep)E Log Run.
pose proof Fr as(Parent&Roof&_);change(w2n parent+280<=2965299200)in Roof.
assert(Size:16*cap<dimword 64)by(change(dimword 64)with 18446744073709551616;lia).
destruct(Yf69 s t parent entry l data cursor count cap rv M H Hi Floor Pos Fit Top ltac:(change(dimword 64)with 18446744073709551616;lia)Size E Log Pub Words Run)as(Header&Count&End&Stored&Grew).
destruct Words as(Base&N&Cap).
assert(Slot:YcMs s l P).
{ apply(YdU3 s l data cursor count cap P M H Hi Size Fit Base N Cap).
- intros Room a Read[A|A];apply(Sep a Read);[left;exists 8;split;[cbn;auto|exact A]|].
right;rewrite A,word_mul_n2w,Yo by(change(dimword 64)with 18446744073709551616;lia);lia.
- intros ->Span a Read[Hdr|[RL RH]];[apply(Sep a Read);now left|];destruct(Band a Read);change(w2n cursor+16*cap<=scratchStart)in Span;lia. }
pose proof(YcMt s t parent entry l rv P(proj1 M)E Log Pub Slot Run)as Keep.
split;[|exact Keep].
exists l,(if count<?cap then data else cursor),(count+1),(if count<?cap then cap else 2*cap).
split;[unfold Yj;rewrite Keep by exact PubP;exact Pub|split;[exact Header|]].
split;[exact Floor|split;[exact Head|split;[destruct(count<?cap);lia|split;[exact Count|split;[exact End|]]]]].
destruct(count<?cap)eqn:Room;[exact Sep|specialize(Grew eq_refl);change(w2n cursor+16*cap<=scratchStart)in Grew].
intros a Read[Hdr|Range];[apply(Sep a Read);now left|destruct(Band a Read);lia].
Qed.
End QBW.
Module QbAG.
Import Base Classical.
Import words.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import Ast.
Import QT Qad Ql8 Qae QQ QJ.
Import alignment.
Import finite_map.
Open Scope N_scope.
Import Qaq Qc4 QoF Qfm Qav QJ.
Definition Yf6B(p:prog 64):=match p with|DecCall _ _ f _ _=>bool_decide(f=strlit "lst_push") |Dec k _ _(Dec j _ _ _)=> (bool_decide(k=strlit "klen") &&bool_decide(j=strlit "stride")) || (bool_decide(k=strlit "cap") &&bool_decide(j=strlit "i")) |_=>false end.
Example collection_observers:Yf6B(Yh guestFn_log_append)=true/\Yf6B(Yh guestFn_htab_set)=true/\Yf6B(Yh guestFn_htab_union_into)=true/\ forallb(YaG Yf6B writer_family)(functions guestAst)=true.
Proof. vm_compute;repeat split;reflexivity. Qed.
Theorem Yf6C {F}(s u:state 64 F)p hp:mapped s ->Yn s hp ->w2n hp<=w2n Yy ->reached Ydl s p u ->Yf6B p=true ->exists cursor,Yn u cursor/\w2n hp<=w2n cursor<=w2n Yy.
Proof.
intros M Ptr Limit At Mark.
refine(YnV Ydl s(w2n hp) (proj1 M)_ Yf6B(proj2(proj2(proj2 collection_observers)))eq_refl eq_refl(ex_intro _ hp(conj Ptr(conj(N.le_refl _)Limit)))p u At Mark).
intros q z args Site Here;pose proof(YaS _ _(proj1 permanent_sponge_checks)Ydl s q z(proj1 M)eq_refl Site)as No.
destruct q;cbn[YN]in Here;try contradiction;destruct Here as[->_];discriminate No.
Qed.
End QbAG.
Module Q0O.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import QN QT QJ QQ QaT Qae Qad Qab QU QZ.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import Qh8 Qhl.
Import lemmas.
Import panLang.
Import Qag.
Import Parameters.
Import alignment.
Import QaX.
Local Abbreviation code_row:=(Build_record_table 40 52 56 8).
Import Qfl QPP Qaj Qaf Qac QbJ.
Local Abbreviation getcode:=(Yh guestFn_get_code).
Import QQv Qmc Qbb QaYY QTy QDg Qha Qau Qa7 Q8w QtX QgN QTf Qbh Q7n QakI Qakj Qbs QaG QaP Qakm Qao Qaz5 QUA QaMf Ql8 Q84 Qad QPp Qf4.
Import QBW QbAG QmX QbD QdM Qaj QlN QaMY Qag Qcl ProtectedGlobal.
Lemma Yf6D {F}(s t:state 64 F)parent P:memory t=memory s ->Yje s parent P ->Yje t parent P.
Proof. intro Same;unfold Yje,Ye4,Yj;now rewrite Same. Qed.
Theorem Yf6E {F}(start s t:state 64 F)parent hp(P:footprint):mapped start ->YH parent ->YE start parent ->Yn start hp ->w2n hp<=w2n Yy -> (forall a,P a ->w2n a+8<=w2n hp \/w2n parent<=w2n a) ->P(parent+n2w 88)%w ->reached Ydl start Yo0 s ->Yje s parent P ->evaluate(Yo0,s)=(None,t) ->Yje t parent P/\forall a,P a ->memory t a=memory s a.
Proof.
intros M Fr Ev Hp Limit Band Pub At Initial Run.
set(I:=fun u:state 64 F=>Yje u parent P/\forall a,P a ->memory u a=memory s a).
assert(Same:forall x y:state 64 F,Yx y=Yx x ->I x ->I y).
{ intros x y Data(Owned&Keep);pose proof(f_equal fst Data:memory y=memory x)as Mem;split;[exact(Yf6D x y parent P Mem Owned)|now rewrite Mem]. }
refine(YbMj Ydl start I Yaaj YKL Same eq_refl _ s None t At(conj Initial(fun _ _=>eq_refl))Run Logic.I).
unfold YKL,Yaai;cbn[fst snd];apply YbMc.
- apply YbMg;[exact Same|reflexivity|].
intros x body ls rt r z Site(Owned&Keep)Enter Body Flow;pose proof(path_mapped _ _ _ _ M Site)as Mx.
pose proof Enter as(vs&Args&Look&Tick).
assert(Check:keeps_key(strlit "ev")Ynd Ydl=true)by(vm_compute;reflexivity).
pose proof(eq_trans(proj2(Yaj _ _(proj1 active_writer_table)_ _ _ _(proj1 M)Check Site))Ev)as Ex.
lazymatch type of Args with extra.OPT_MMAP _[_;?arg]=_=>cbn[extra.OPT_MMAP]in Args;change(eval x(Var Global(strlit "ev"))=Some(ValWord parent))in Ex;rewrite Ex in Args;destruct(eval x arg)as[log|]eqn:Log in Args;[injection Args as<-|discriminate Args]end.
assert(Fn:FLOOKUP Yi(strlit "log_append")=Some([(strlit "e",One);(strlit "log",One)],(Yh guestFn_log_append,One)))by(vm_compute;reflexivity).
destruct(two_word_entry x(strlit "log_append")(strlit "e")(strlit "log")(Yh guestFn_log_append)_ body ls rt ltac:(discriminate)Fn(proj1 Mx)Enter)as(-> &e&entry&Arg&Lg).
assert(AtBody:reached Ydl start(Yh guestFn_log_append)(set_locals ls(dec_clock x))).
{ eapply reached_child;[exact Site|eapply called_run;exact Enter]. }
destruct(Yf6C start _ _ hp M Hp Limit AtBody(proj1 collection_observers))as(cursor&H&Ord&Hi).
destruct r as[[| | | |rv|tag exn|evt]|];try contradiction Flow.
+unfold lookup_code in Look;rewrite(proj1 Mx),Fn in Look;destruct(_&&_)%bool in Look;[injection Look as<- <-|discriminate Look].
lazymatch type of AtBody with reached _ _ _ ?u=>set(en:=u)in*end.
assert(Earg:Ya en(strlit "e")parent)by(unfold en,Ya;change(FLOOKUP((FEMPTY|+ (strlit "e",ValWord parent)) |+ (strlit "log",log))(strlit "e")=Some(ValWord parent));rewrite !FLOOKUP_UPDATE;reflexivity).
destruct(Yf6A en z parent entry cursor rv P Mx Fr H Hi ltac:(intros a Read;specialize(Band a Read);lia)Pub Owned Earg Lg Body)as(Post&Cells).
split;[exact Post|intros a Read;rewrite(Cells a Read);apply Keep;exact Read].
+change(tag=strlit "EvmErr")in Flow;subst tag;exfalso;destruct Enter as(v&_&Def&_);rewrite(proj1 Mx)in Def.
exact(YnQ 18(strlit "log_append")(proj2(proj2(proj2 repayment_syntax)))v _ _ _ Def(set_locals ls(dec_clock x))z exn(proj1 Mx)Body).
- intros x r z Site Before Step Flow;apply(Same x z);[|exact Before].
refine(@YDy F _ Yx(fun _=>false)_ _ _ x z r(YJ _ _(proj1 M)_ _ Site)Step);try reflexivity;intros f Bad;discriminate Bad.
Qed.
End Q0O.
Module Q85.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import QN QT QJ QaT Qab Qaa QZ.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import Qh8 Qhl.
Import lemmas.
Import panLang.
Import Parameters.
Import alignment.
Import QaX.
Local Abbreviation code_row:=(Build_record_table 40 52 56 8).
Import Qfl QPP QbJ.
Local Abbreviation getcode:=(Yh guestFn_get_code).
Import QQv Qmc Qbb QaYY QTy QDg Qha Qau Qa7 Q8w QtX QgN QTf Qbh Q7n QakI Qakj Qbs Qey QaP Qakm Qao Qaz5 QUA QPw Q84 QPp Qf4 QBW.
Definition Yf6F bs tx msg items parent:footprint:=fun a=>Yf67 bs tx msg items parent a \/a=(parent+n2w 88)%w.
Lemma Yf6G {F}(start:state 64 F)bs pl rows n bo arr tx log builder msg fence first hp old fresh warm parent:YgV start bs pl rows n bo arr tx log builder msg fence first hp old fresh warm ->YH parent ->forall a,Yf6F bs tx msg((old++fresh)++warm)parent a ->w2n a+8<=w2n hp \/w2n parent<=w2n a.
Proof.
intros Layout(_&Roof&_)a[[Low|(i&In& ->)]| ->];[left;exact(YtT start _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Layout a Low)| |];right;change(w2n parent+280<=2965299200)in Roof.
- assert(i<=232)by(unfold YBe in In;repeat destruct In as[<-|In];try contradiction;lia).
rewrite Yo by(change(dimword 64)with 18446744073709551616;lia);lia.
- rewrite Yo by(change(dimword 64)with 18446744073709551616;lia);lia.
Qed.
Lemma Yf6H {F}(s t:state 64 F)parent P:YH parent -> (forall a,YBX parent a ->memory t a=memory s a) ->Yje s parent P ->Yje t parent P.
Proof.
intros(_&Roof&_)Keep(l&data&count&cap&Pub& (B&N&C) &Floor&Head&Rest).
change(w2n parent+280<=2965299200)in Roof;assert(Big:2965299200<dimword 64)by(vm_compute;reflexivity).
assert(Fields:forall i,List.In i[0;8;16] ->Yj t l i=Yj s l i).
{ intros i In;apply Keep;intros j J Eq;apply(f_equal w2n)in Eq;destruct In as[<-|[<-|[<-|[]]]],J as[<-|[<-|[<-|[<-|[]]]]];rewrite !Yo in Eq by lia;lia. }
exists l,data,count,cap;split.
- unfold Yj;rewrite Keep;[exact Pub|intros j J Eq;apply WORD_EQ_ADD_LCANCEL in Eq;destruct J as[<-|[<-|[<-|[<-|[]]]]];discriminate].
- split;[unfold Ye4;rewrite !Fields by(cbn;auto);auto|tauto].
Qed.
End Q85.
Module QbAH.
Import Base Classical.
Import words.
Import finite_map.
Import extra.
Import string.
Import mlstring.
Import asm.
Import panLang.
Import panSem panProps.
Import Ast.
Import QT QN QU Qa1 QZ QmX Qaz.
Open Scope N_scope.
Local Opaque Yi evaluate.
Local Abbreviation union_body:=(Yh guestFn_htab_union_into).
Import QaDs QdB QaO QdM.
Definition Yf6I:exp 64:=Cmp Less(Var Local(strlit "i"))(Var Local(strlit "cap")).
Theorem Yf6J {F}(s t:state 64 F)src dst rv:Ya s(strlit "src")src ->Ya s(strlit "dst")dst ->Yj s src 24=panSem.Word(n2w 1) ->evaluate(union_body,s)=(Some(panSem.Return rv),t) ->exists x y:state 64 F,memory x=memory s/\code x=code s/\memaddrs x=memaddrs s/\Ya x(strlit "dst")dst/\ evaluate(YCU,x)=(None,y) /\memory t=memory y.
Proof.
intros Src Dst Count E.
destruct(returned_decl _ _ _ _ _ _ _ E)as(cap&z&Read&Body& ->).
pose proof(YtG s _ src 24 _ _ Src Count Read)as ->.
destruct(returned_decl _ _ _ _ _ _ _ Body)as(i&last& [= <-] &Run& ->).
lazymatch type of Run with evaluate(Seq(While ?g ?b)_,?en)=_=>set(entry:=en)in Run end.
change(evaluate(Seq(While Yf6I YCU)(panLang.Return(Const(n2w 0))),entry)=(Some(panSem.Return rv),last))in Run.
assert(J:Ya entry(strlit "i")(n2w 0))by(unfold entry,Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;reflexivity).
assert(C:Ya entry(strlit "cap")(n2w 1))by(unfold entry,Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;reflexivity).
assert(G:eval entry Yf6I=Some(ValWord(n2w 1)))by(unfold Yf6I;cbn[eval];rewrite J,C;reflexivity).
rewrite evaluate_eqn in Run;cbn[evaluate_body]in Run;rewrite fix_clock_evaluate in Run.
rewrite evaluate_eqn in Run;cbn[evaluate_body]in Run;rewrite G in Run;cbn[ValWord bool_decide]in Run.
destruct(clock entry=?0)eqn:Tick;[discriminate Run|];rewrite fix_clock_evaluate in Run.
destruct(evaluate(YCU,dec_clock entry))as[[r|]y]eqn:Row.
- pose proof(YfQ YCU eq_refl _ _ _ Row)as Flow;destruct r;try contradiction;discriminate Run.
- pose proof(YhZ(strlit "i")YCU 1 eq_refl(dec_clock entry)(n2w 0)J)as Next;rewrite Row in Next.
assert(Cy:Ya y(strlit "cap")(n2w 1))by(unfold Ya;rewrite(Ybf(strlit "cap")YCU eq_refl _ _ _ Row Logic.I);exact C).
assert(Gy:eval y Yf6I=Some(ValWord(n2w 0)))by(unfold Yf6I;cbn[eval];rewrite Next,Cy;reflexivity).
rewrite evaluate_eqn in Run;cbn[evaluate_body]in Run;rewrite Gy in Run;cbn iota in Run.
apply YpX in Run;subst last.
exists(dec_clock entry),y;repeat split;try reflexivity;try exact Row.
unfold entry,Ya;cbn[dec_clock set_clock set_var set_locals locals];rewrite !FLOOKUP_UPDATE;exact Dst.
Qed.
End QbAH.
Module QbAI.
Import Base Classical.
Import words.
Import finite_map.
Import extra.
Import string.
Import mlstring.
Import asm.
Import panLang.
Import panSem panProps.
Import Ast.
Import QT QN QU QZ Qaz QQ.
Open Scope N_scope.
Local Opaque Yi evaluate.
Local Abbreviation union_body:=(Yh guestFn_htab_union_into).
Import QaDs QaZ QbAH QaB Qjs Qeg QT7 QI4.
Import Parameters.
Definition Yf6K {F}(s t:state 64 F)dst:Prop:=memory t=memory s \/exists(en fin:state 64 F)key value rv,mapped en/\memory en=memory s/\Ya en(strlit "t")dst/\Ya en(strlit "key")key/\ Ya en(strlit "value")value/\evaluate(Yh guestFn_htab_set,en)=(Some(panSem.Return rv),fin) /\memory t=memory fin.
Lemma Yf6L {F}(s t x y:state 64 F)dst:memory s=memory x ->memory t=memory y ->Yf6K x y dst ->Yf6K s t dst.
Proof. intros A B;unfold Yf6K;now rewrite A,B. Qed.
Lemma Yf6M {F}(s t:state 64 F)dst:mapped s ->Ya s(strlit "dst")dst ->evaluate(YIe,s)=(None,t) ->Yf6K s t dst.
Proof.
intros M Dst Run.
destruct(YbM _ _ _ _ _ Run Logic.I)as(vs&b&ls&rt&rv&z&Args&Look&Exec&_& ->).
rewrite(proj1 M)in Look;lookup_merge_table_body Look(Yh guestFn_htab_set).
destruct(Y2p _ _ _ Look)as(tab&key&val& -> &T&K&V).
cbn[YbkR extra.OPT_MMAP]in Args;change(eval s(Var Local(strlit "dst"))=Some(ValWord dst))in Dst;rewrite Dst in Args.
destruct(eval s(RField 1(Var Local(strlit "s"))));[|discriminate Args].
destruct(eval s(RField 2(Var Local(strlit "s"))));[injection Args as<-|discriminate Args].
right;exists(set_locals ls(dec_clock s)),z,key,val,rv;split;[exact M|split;[reflexivity|split;[exact T|split;[exact K|split;[exact V|split;[exact Exec|reflexivity]]]]]].
Qed.
Theorem Yf6N {F}(x y:state 64 F)dst:mapped x ->Ya x(strlit "dst")dst ->evaluate(YCU,x)=(None,y) ->Yf6K x y dst.
Proof.
intros M D Body.
rewrite Ybkb in Body;destruct(Yhl _ _ _ _ _ _ _ Body)as(vs&b&ls&rt&item&z&u&Args&Look&Exec&Tail& ->).
rewrite(proj1 M)in Look;lookup_merge_table_body Look(Yh guestFn_htab_item).
assert(Mz:memory z=memory x).
{ extensionality a;exact(YbfO(Yh guestFn_htab_item) (set_locals ls(dec_clock x))z _ a(proj1 M)eq_refl(f_equal fst table_reader_effects)Exec). }
set(en:=set_var(strlit "s")item(set_locals(locals x)z))in Tail.
rewrite Ybkc in Tail;destruct(Ya1 _ _ _ _ Tail)as(mid&Guard&Advance).
pose proof(proj1(Yb8O Ybka eq_refl _ _ Advance))as Same.
apply(Yf6L x _ en mid dst);[exact(eq_sym Mz)|exact Same|].
rewrite guard_shape,evaluate_eqn in Guard;cbn[evaluate_body]in Guard.
destruct(eval en item_guard)as[[[w]| |]|]eqn:G;try discriminate Guard.
destruct(bool_decide(w=n2w 0))eqn:Zero;cbn[negb]in Guard.
- rewrite evaluate_eqn in Guard;injection Guard as<-;left;reflexivity.
- apply(Yf6M en mid dst);[exact(YI _ _ _ _ Exec M)| |exact Guard].
unfold en,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact D.
Qed.
Theorem Yf6O {F}(s t:state 64 F)src dst rv:mapped s ->Ya s(strlit "src")src ->Ya s(strlit "dst")dst ->Yj s src 24=panSem.Word(n2w 1) ->evaluate(union_body,s)=(Some(panSem.Return rv),t) ->Yf6K s t dst.
Proof.
intros M Src Dst One Run.
destruct(Yf6J s t src dst rv Src Dst One Run)as(x&y&Mx&Cx&Ax&D&Body&End).
apply(Yf6L s t x y dst(eq_sym Mx)End);apply(Yf6N x y dst);[split;[exact(eq_trans Cx(proj1 M))|exact(eq_trans Ax(proj2 M))]|exact D|exact Body].
Qed.
End QbAI.
Module QbAJ.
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
Import QhS QN QT Qa6 QaZ Qao Qbb Qgv QaK Qab QbJ QXj QaP.
Import Parameters.
Import QOg QPh QCC Qbn Qao.
Import alignment.
Import Q4X Qb9t.
Theorem Yf6P {F}(s t:state 64 F)parent tab key value ret:mapped s ->YH parent ->Yf4C s tab parent ->Ya s(strlit "t")tab ->Ya s(strlit "key")key ->Ya s(strlit "value")value ->evaluate(Yh guestFn_htab_set,s)=(Some(panSem.Return ret),t) ->exists keys nodes ord,YsN tab keys nodes ord parent 24 4/\ Yf3s t tab(n2w 1)20 24 keys nodes ord(n2w 0)4.
Proof.
intros M Fr(keys&nodes&ord&Layout&Cells)T K V Run.
exists keys,nodes,ord;split;[exact Layout|].
assert(Ftab:YH tab).
{ pose proof(Yf4D s t tab ret M T Run)as Al;destruct Fr as(_&Roof&_);destruct Layout as(Lo&A&B&C&End);split;[lia|split;[lia|exact Al]]. }
assert(Slots:forall i w,i<88 ->i mod 8=0 ->List.In(i,w)(Y47 keys nodes ord) ->Yao s tab i w).
{ intros i w Small Div In;exact(conj(Ycm s tab i M Ftab ltac:(lia)Div)(Cells i w In)). }
apply(Yf3u s t tab(n2w 1)20 24 keys nodes ord(n2w 0)4(panSem.Word value)ret M T V);try exact Run.
{ apply Cells;cbn;auto 12. }
{ intros off w[Eq|[Eq|[Eq|Eq]]];injection Eq as -> ->;apply Slots;try reflexivity;cbn;auto 12. }
all:try solve[change(1<=4);lia|change(0<4);lia].
destruct(Yf3p _ _ _ _ _ _ _ Layout)as(Ranges&Apart);pose proof Layout as(_&_&_&Kroom&_).
unfold Ynt;repeat first[exact Ranges|exact Apart|solve[apply Slots;try reflexivity;cbn;auto 12]|split|solve[change(dimword 64)with 18446744073709551616;lia]|solve[pose proof(w2n_lt tab);lia]|lia].
Qed.
End QbAJ.
Module QbAK.
Import QhR.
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
Import QT QN QQ QZ.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QhS QN QT Qa6 Qbc Qao Qbb Qgv Qem QaK Qab QbJ QXj QaP.
Import Parameters.
Import QOg QPh QCC Qao.
Import alignment.
Import Q4X Qb9t QbAI.
Definition Yf6Q {F}(s:state 64 F)tab parent:=exists keys nodes ord,YsN tab keys nodes ord parent 24 4/\ Yf3s s tab(n2w 1)20 24 keys nodes ord(n2w 0)4.
Lemma Yf6R {F}(s t:state 64 F)tab parent:memaddrs t=memaddrs s ->memory t=memory s ->Yf6Q s tab parent ->Yf6Q t tab parent.
Proof.
intros Dom Mem;unfold Yf6Q,Yf3s,Ynt,Ydt,Ylx,YfR,Yao,Yj;now rewrite Dom,Mem.
Qed.
Import QbAJ.
Theorem Yf6S {F}(s t:state 64 F)tab parent(P:footprint):mapped t ->YH parent ->Yf4C s tab parent ->Yf6K s t tab -> (forall a,P a ->w2n a+8<=scratchStart \/w2n parent<=w2n a) -> (Yf4C t tab parent \/Yf6Q t tab parent) /\ forall a,P a ->memory t a=memory s a.
Proof.
intros Mt Fr Fresh[Mem|(en&fin&key&value&rv&Map&Mem&T&K&V&Run&Out)]Region.
- split;[left;unfold Yf4C,Yj;now rewrite Mem|now rewrite Mem].
- assert(Fen:Yf4C en tab parent)by(unfold Yf4C,Yj;rewrite Mem;exact Fresh).
pose proof(YI _ _ _ _ Run Map)as Mf.
split;[right;eapply(Yf6R fin t);[exact(eq_trans(proj2 Mt)(eq_sym(proj2 Mf)))|exact Out|exact(Yf6P en fin parent tab key value rv Map Fr Fen T K V Run)]|].
destruct(Yf4E en fin parent tab key value rv P Map Fr Fen T K V Run Region)as(W&Sep&Write).
intros a A;rewrite Out,<-Mem;exact(Write a(Sep a A)).
Qed.
End QbAK.
Module QbAL.
Import lemmas.
Import Base Classical.
Import words.
Import finite_map.
Import extra.
Import string.
Import mlstring.
Import asm.
Import panLang.
Import panSem panProps.
Import Ast.
Import QT QN QU Qa1 QZ QmX Qaz QQ.
Open Scope N_scope.
Local Opaque Yi evaluate.
Local Abbreviation union_body:=(Yh guestFn_htab_union_into).
Import QaDs QdB QaO QdM QbAH QbAI QcZ.
Inductive union_rounds {F}(dst:word 64):nat->state 64 F->state 64 F->Prop:= |rounds_done(s t:state 64 F):memory t=memory s ->union_rounds dst O s t|rounds_more n(s u t:state 64 F):mapped u ->Yf6K s u dst ->union_rounds dst n u t ->union_rounds dst(S n)s t.
Lemma Yf6T {F} dst n(s t x y:state 64 F):union_rounds dst n s t ->memory x=memory s ->memory y=memory t ->union_rounds dst n x y.
Proof.
intros Path;revert x y;induction Path as[s t Same|n s u t Mu Step Tail IH];intros x y A B.
- constructor;rewrite B,Same,A;reflexivity.
- econstructor;[exact Mu|apply(Yf6L x u s u dst A eq_refl Step)|apply(IH u y eq_refl B)].
Qed.
Lemma Yf6U {F}(s t:state 64 F)dst i cap:mapped s ->Ya s(strlit "dst")dst ->Ya s(strlit "i")i ->Ya s(strlit "cap")cap ->evaluate(While Yf6I YCU,s)=(None,t) ->union_rounds dst(N.to_nat(Ye6 cap-Ye6 i))s t.
Proof.
remember(Ye6 cap-Ye6 i)as fuel;revert s i Heqfuel.
induction fuel as[fuel IH]using(well_founded_induction N.lt_wf_0);intros st i ->M D J C Run.
assert(G:eval st Yf6I=Some(ValWord(if Z.ltb(Zs i)(Zs cap)then n2w 1 else n2w 0))).
{ unfold Yf6I;cbn[eval];rewrite J,C;cbn[ValWord word_cmp];rewrite word_lt_Zs;destruct(Z.ltb _ _);reflexivity. }
rewrite evaluate_eqn in Run;cbn[evaluate_body]in Run;rewrite G in Run;destruct(Z.ltb_spec(Zs i)(Zs cap))as[Less|Ge].
- cbn[ValWord bool_decide]in Run;destruct(clock st=?0);[discriminate Run|];rewrite fix_clock_evaluate in Run.
destruct(evaluate(YCU,dec_clock st))as[[r|]u]eqn:Row.
+pose proof(YfQ YCU eq_refl _ _ _ Row)as Flow;destruct r;try contradiction;discriminate Run.
+assert(Lt:Ye6 i<Ye6 cap)by(pose proof(signed_index_Z i);pose proof(signed_index_Z cap);lia).
pose proof(YQT i 1(Ye6 cap)Lt ltac:(rewrite N.add_0_r;unfold Ye6;apply N.mod_lt;discriminate))as Step.
assert(Count:N.to_nat(Ye6 cap-Ye6 i)=S(N.to_nat(Ye6 cap-Ye6(i+n2w 1)%w)))by lia.
rewrite Count;econstructor;[exact(YI _ _ _ _ Row M)|exact(Yf6N(dec_clock st)u dst M D Row)|].
apply(IH(Ye6 cap-Ye6(i+n2w 1)%w)ltac:(lia)u(i+n2w 1)%w eq_refl(YI _ _ _ _ Row M));try exact Run.
*unfold Ya;rewrite(Ybf(strlit "dst")YCU eq_refl _ _ _ Row Logic.I);exact D.
*pose proof(YhZ(strlit "i")YCU 1 eq_refl(dec_clock st)i J)as Next;now rewrite Row in Next.
*unfold Ya;rewrite(Ybf(strlit "cap")YCU eq_refl _ _ _ Row Logic.I);exact C.
- injection Run as<-;replace(N.to_nat(Ye6 cap-Ye6 i))with O by(pose proof(signed_index_Z i);pose proof(signed_index_Z cap);lia);constructor;reflexivity.
Qed.
Theorem Yf6V {F}(s t:state 64 F)src dst cap rv:mapped s ->Ya s(strlit "src")src ->Ya s(strlit "dst")dst ->Yj s src 24=panSem.Word cap ->evaluate(union_body,s)=(Some(panSem.Return rv),t) ->union_rounds dst(N.to_nat(YGz cap))s t.
Proof.
intros M Src Dst Count E.
destruct(returned_decl _ _ _ _ _ _ _ E)as(v&z&Read&Body& ->).
pose proof(YtG s _ src 24 _ _ Src Count Read)as ->.
destruct(returned_decl _ _ _ _ _ _ _ Body)as(i&last& [= <-] &Run& ->).
lazymatch type of Run with evaluate(Seq(While ?g ?b)_,?en)=_=>set(entry:=en)in Run end.
change(evaluate(Seq(While Yf6I YCU)(panLang.Return(Const(n2w 0))),entry)=(Some(panSem.Return rv),last))in Run.
assert(J:Ya entry(strlit "i")(n2w 0))by(unfold entry,Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;reflexivity).
assert(C:Ya entry(strlit "cap")cap)by(unfold entry,Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;reflexivity).
destruct(YdE _ _ _ _ _ ltac:(intros a b v RunW;exact(YfQ(While Yf6I YCU)eq_refl a b _ RunW))Run)as(mid&Loop&End).
apply YpX in End;subst last.
assert(D:Ya entry(strlit "dst")dst)by(unfold entry,Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;exact Dst).
eapply(Yf6T dst _ entry mid);[exact(Yf6U entry mid dst(n2w 0)cap M D J C Loop)|reflexivity|reflexivity].
Qed.
End QbAL.
Module QbAM.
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
Import QT QU QN QQ QZ.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QhS QN QT Qa6 Qao Qbb Qgv Qab QbJ QaP.
Import Parameters.
Import QOg QPh Qao.
Import alignment.
Import QbAI QbA0 QbAK Qb9u QbAL.
Lemma Yf6W {F}(s t:state 64 F)tab parent(P:footprint):mapped s ->YH parent ->Yf6Q s tab parent ->Yf6K s t tab -> (forall a,P a ->Yf40 parent a) ->forall a,P a ->memory t a=memory s a.
Proof.
intros M Fr State[Mem|(en&fin&key&value&rv&Map&Mem&T&K&V&Run&Out)]Region a A;[now rewrite Mem|].
destruct(Yf6R s en tab parent(eq_trans(proj2 Map)(eq_sym(proj2 M)))Mem State)as(keys&nodes&ord&Layout&Cells).
rewrite Out,<-Mem;exact(Yf4I en fin tab keys nodes ord parent key(panSem.Word value)rv Layout Fr Cells Map T K V Run a(Region a A)).
Qed.
Theorem Yf6X {F}(s t:state 64 F)src dst parent rv(P:footprint):mapped s ->YH parent ->Yf4C s dst parent ->Ya s(strlit "src")src ->Ya s(strlit "dst")dst ->Yj s src 24=panSem.Word(n2w 2) -> (forall a,P a ->Yf40 parent a) ->evaluate(Yh guestFn_htab_union_into,s)=(Some(panSem.Return rv),t) ->forall a,P a ->memory t a=memory s a.
Proof.
intros M Fr Fresh Src Dst Count Region Run.
pose proof(Yf6V s t src dst(n2w 2)rv M Src Dst Count Run)as Path.
change(union_rounds dst 2%nat s t)in Path.
inversion Path as[|n st u last Mu I1 Tail];subst.
inversion Tail as[|n st z last Mz I2 End];subst.
inversion End as[st last Mem|];subst.
destruct(Yf6S s u dst parent P Mu Fr Fresh I1 Region)as([Empty|Singleton] &Keep).
- intros a A;rewrite Mem,(proj2(Yf6S u z dst parent P Mz Fr Empty I2 Region)a A);exact(Keep a A).
- intros a A;rewrite Mem,(Yf6W u z dst parent P Mu Fr Singleton I2 Region a A);exact(Keep a A).
Qed.
Definition Yf6Y {F}(s:state 64 F)dst src parent:= (Yj s src 24=panSem.Word(n2w 1) /\ (Yf4C s dst parent \/Yf6Q s dst parent)) \/ (Yj s src 24=panSem.Word(n2w 2) /\Yf4C s dst parent).
Theorem Yf6Z {F}(s t:state 64 F)src dst parent rv(P:footprint):mapped s ->YH parent ->Yf6Y s dst src parent ->Ya s(strlit "src")src ->Ya s(strlit "dst")dst -> (forall a,P a ->Yf40 parent a) ->evaluate(Yh guestFn_htab_union_into,s)=(Some(panSem.Return rv),t) ->forall a,P a ->memory t a=memory s a.
Proof.
intros M Fr[(One& [Fresh|Singleton])|(Two&Fresh)]Src Dst Band Run.
- exact(proj2(Yf6S s t dst parent P(YI _ _ _ _ Run M)Fr Fresh(Yf6O s t src dst rv M Src Dst One Run)Band)).
- exact(Yf6W s t dst parent P M Fr Singleton(Yf6O s t src dst rv M Src Dst One Run)Band).
- exact(Yf6X s t src dst parent rv P M Fr Fresh Src Dst Two Band Run).
Qed.
End QbAM.
Module QRs.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import QN QT QJ QG QQ QaT Qae Qad Qab QU QZ.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import Qh8 Qhl.
Import lemmas.
Import QaD.
Import panLang.
Import Qag.
Import Parameters.
Import alignment.
Import QaX.
Local Abbreviation code_row:=(Build_record_table 40 52 56 8).
Import Qfl QPP Qaf Qac QbJ.
Local Abbreviation getcode:=(Yh guestFn_get_code).
Import QQv Qmc Qbb QaYY QTy QDg Qha Qau Qa7 Q8w QtX QgN QTf Qbh Q7n QakI Qakj Qbs QaG QaP Qakm QaA Qao Qaz5 QUA QiN QaMf Ql8 Q84 Qad QPp.
Import QBW QmX QdM Qag Qcl ProtectedGlobal.
Import Qam Qap Q0O Q85 QsH QaMe Q4d Q9e QaD Qaz Qlg.
Import Parameters.
Import QbAM QD2 QDs.
Local Definition union_site:=match Yvg with Seq _(Seq p _)=>p|_=>panLang.Skip end.
Definition Yvy {F}(start:state 64 F)(P:footprint):=forall en dst src,reached Ydl start(Yh guestFn_htab_union_into)en ->Ya en(strlit "dst")dst ->Ya en(strlit "src")src ->Yj en src 24=panSem.Word(n2w 0) \/YcMo en dst P \/ (exists ceiling,YH ceiling/\Yf6Y en dst src ceiling/\ forall a,P a ->w2n a+8<=scratchStart \/w2n ceiling<=w2n a) \/ (exists okeys onodes oord ocap size stride,YnC en dst okeys onodes oord ocap size stride/\ forall a,P a ->w2n Yy<=w2n a/\YGh a dst okeys onodes oord stride ocap).
Local Lemma discard_clock_live {F}(b z:state 64 F)f args:evaluate(Call(Some(None,None))f args,b)=(None,z) ->clock b<>0.
Proof. intros E Zero;rewrite evaluate_eqn in E;cbn[evaluate_body]in E;destruct(extra.OPT_MMAP _ _)as[vs|]in E;try discriminate E;destruct(lookup_code _ _ _)as[[p[ls sh]]|]in E;try discriminate E;rewrite Zero in E;discriminate E. Qed.
Theorem Yf6a {F}(start s t:state 64 F)parent hp rv(P:footprint):mapped start ->YH parent ->YE start parent ->Yn start hp ->w2n hp<=w2n Yy -> (forall a,P a ->w2n a+8<=w2n hp \/w2n parent<=w2n a) ->P(parent+n2w 88)%w -> (forall a,P a ->a<>(parent+n2w 96)%w) ->Yvy start P ->reached Ydl start YWi s ->Yje s parent P ->evaluate(YWi,s)=(Some(panSem.Return rv),t) ->forall a,P a ->memory t a=memory s a.
Proof.
intros M Fr Ev Hp Hi Band Pub Away Union At Own Run.
destruct(YbNY _ _ _ _ _ _ _ _ _ At Run)as(v1&u1&_&A1&B1&Mt).
destruct(YbNY _ _ _ _ _ _ _ _ _ A1 B1)as(v2&u2&_&A2&B2&M1).
destruct(YbNY _ _ _ _ _ _ _ _ _ A2 B2)as(v3&u3&_&A3&B3&M2).
destruct(YbNY _ _ _ _ _ _ _ _ _ A3 B3)as(v4&u4&_&A4&B4&M3).
lazymatch type of B4 with evaluate(_,?st)=_=>set(entry:=st)in*end.
change(evaluate(Seq Yo0 Yvg,entry)=(Some(panSem.Return rv),u4))in B4.
change(reached Ydl start(Seq Yo0 Yvg)entry)in A4.
destruct(YdE Yo0 Yvg _ _ _ ltac:(intros a b v E;exact(YfQ Yo0 eq_refl a b _ E))B4)as(mid&Loop&Tail).
pose proof(reached_child _ _ _ _ _ _ A4(seq_left_run _ _ _))as ALoop.
destruct(Yf6E start entry mid parent hp P M Fr Ev Hp Hi Band Pub ALoop Own Loop)as(_&Keep).
pose proof(reached_child _ _ _ _ _ _ A4(seq_right_run _ _ _ _ Loop))as ATail.
destruct(YcY _ _ _ _ _ _ Tail)as(b&Store&Next).
assert(Check:keeps_key(strlit "ev")Ynd Ydl=true)by(vm_compute;reflexivity).
pose proof(eq_trans(proj2(Yaj _ _(proj1 active_writer_table)_ _ _ _(proj1 M)Check ATail))Ev)as Emid.
pose proof(YaL7 _ _ _ _ _ _(YdJ mid _ parent 96 Emid)Store)as Cell.
pose proof(reached_child _ _ _ _ _ _ ATail(seq_right_run _ _ _ _ Store))as ANext.
destruct(YaE union_site(panLang.Return(Const(n2w 0)))_ _ _ eq_refl Next)as(z&Call&End).
pose proof(reached_child _ _ _ _ _ _ ANext(seq_left_run _ _ _))as AU.
apply YpX in End;subst u4.
destruct(YaD YF union_site b)as(j&W).
destruct(YCQ _ _ _ _ _ Call W)as(vs&fn&ls&sh&val&fin&k&Args&Look&Body&_& -> &_).
assert(Enter:QJ.entry_call b(strlit "htab_union_into") (match union_site with Call _ _ es=>es|_=>[]end)fn ls sh).
{ exists vs;split;[exact Args|split;[exact Look|]];exact(discard_clock_live _ _ _ _ Call). }
assert(Fn:FLOOKUP Yi(strlit "htab_union_into")=Some([(strlit "dst",One);(strlit "src",One)],(Yh guestFn_htab_union_into,One)))by(vm_compute;reflexivity).
destruct(two_word_entry b(strlit "htab_union_into")(strlit "dst")(strlit "src")_ _ _ _ _ ltac:(discriminate)Fn(YJ _ _(proj1 M)_ _ AU)Enter)as(-> &dst&src&D&S).
set(en:=set_locals ls(dec_clock b))in*.
assert(AUbody:reached Ydl start(Yh guestFn_htab_union_into)en)by(eapply reached_child;[exact AU|eapply called_run;exact Enter]).
assert(Words:forall a,P a ->memory fin a=memory en a).
{ destruct(Union en dst src AUbody D S)as[Empty|[Sets|[(ceiling&Record&Small&Region)|(okeys&onodes&oord&ocap&size&stride&Ready&Inside)]]].
- rewrite(YcMX en fin src val S Empty Body);auto.
- exact(YcMp en fin dst val P(path_mapped _ _ _ _ M AUbody)D Sets Body).
- exact(Yf6Z en fin src dst ceiling val P(path_mapped _ _ _ _ M AUbody)Record Small S D Region Body).
- intros a Pa;destruct(Inside a Pa)as(High&Ap).
destruct(Yf5V en fin dst okeys onodes oord ocap size stride val(path_mapped _ _ _ _ M AUbody)D Ready Body)as(_&_&Keep').
exact(Keep' a High Ap). }
intros a Read;rewrite Mt,M1,M2,M3;change(memory fin a=memory s a);rewrite(Words a Read);change(memory b a=memory s a);rewrite Cell by exact(Away a Read);exact(Keep a Read).
Qed.
End QRs.
Module QbAN.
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
Import Qp5 Qap QaA Qa6 QlW.
Local Opaque evaluate.
Import QZ.
Import Qa3 QJ QY Qao Qaa QaP QPw.
Import Qlg Qac QBl Qbn ProtectedGlobal QaG Ql8.
Import Qae Qad QRs Q85 QBW.
Theorem Yf6b {F}(s en z:state 64 F)parent child hp rv(P:footprint):mapped s ->reached Ydl s(Yh guestFn_incorporate_child_on_success)en ->YH parent ->w2n child+280<=w2n parent ->YE s parent ->YE en parent ->Ya en(strlit "child")child ->Yn s hp ->w2n hp<=w2n Yy ->(forall a,P a ->w2n a+8<=w2n hp \/w2n parent<=w2n a) ->P(parent+n2w 88)%w ->(forall a,P a ->YBX parent a/\a<>(parent+n2w 96)%w) ->Yje en parent P ->Yvy s P ->evaluate(Yh guestFn_incorporate_child_on_success,en)=(Some(panSem.Return rv),z) ->forall a,P a ->memory z a=memory en a.
Proof.
intros M Visit Fr Gap Ev Evc Ch Hp Hi Band Pub Away Own Union Call.
pose proof(path_mapped _ _ _ _ M Visit)as Me.
pose proof(proj1(proj2 Fr))as Roof;change(w2n parent+280<=2965299200)in Roof.
assert(Sep:YaLH parent child).
{ intros i j I J Eq;apply(f_equal w2n)in Eq;destruct I as[<-|[<-|[<-|[]]]];destruct J as[<-|[<-|[<-|[]]]];rewrite !Yo in Eq by(change(dimword 64)with 18446744073709551616;lia);lia. }
destruct(YbNU en z parent child rv(proj1 Me)Evc Ch Sep)as(u&last&Cut&Back&Cu&Credit&At&Prefix).
- intros i I Eq;apply(f_equal w2n)in Eq;destruct I as[<-|[<-|[<-|[]]]];rewrite !Yo in Eq by(change(dimword 64)with 18446744073709551616;lia);lia.
- intros i I;apply(Ycm en parent i Me Fr);destruct I as[<-|[<-|[<-|[]]]];vm_compute;congruence.
- exact Call.
- pose proof(Yf6H en u parent P Fr Prefix Own)as Owned.
pose proof(Yf6a s u last parent hp rv P M Fr Ev Hp Hi Band Pub(fun a I=>proj2(Away a I))Union(reached_trans _ _ _ _ _ _ Visit At)Owned Cut)as Keep.
intros a A;rewrite Back,(Keep a A),(Prefix a(proj1(Away a A)));reflexivity.
Qed.
Theorem Yf6c {F}(s t:state 64 F)parent child hp(P:footprint):mapped s ->YH parent ->w2n child+280<=w2n parent ->YE s parent ->Ya s(strlit "child")child ->Yn s hp ->w2n hp<=w2n Yy ->(forall a,P a ->w2n a+8<=w2n hp \/w2n parent<=w2n a) ->P(parent+n2w 88)%w ->(forall a,P a ->YBX parent a/\a<>(parent+n2w 96)%w) ->Yje s parent P ->Yvy s P ->evaluate(Ydl,s)=(None,t) ->forall a,P a ->memory t a=memory s a.
Proof.
intros M Fr Gap Ev Ch Hp Hi Band Pub Away Own Union Run.
pose proof(YbNa Ydl s s t child None(proj1 M)Ch(reached_root _ _)Run(or_introl eq_refl))as Visit.
destruct(YaD YF Ydl s)as(k&W).
destruct(YCQ _ _ _ _ _ Run W)as(vs&body&ls&sh&rv&z&cost&Args&L&Call&Work& -> &_).
cbn[extra.OPT_MMAP eval]in Args;rewrite Ch in Args;injection Args as<-.
assert(Fn:FLOOKUP Yi(strlit "incorporate_child_on_success")=Some([(strlit "child",One)],(Yh guestFn_incorporate_child_on_success,One)))by(vm_compute;reflexivity).
unfold lookup_code in L;rewrite(proj1 M),Fn in L;destruct(_&&_)%bool in L;[injection L as<- <- <-|discriminate L].
set(en:=Yawz s child)in*;change(evaluate(Yh guestFn_incorporate_child_on_success,en)=(Some(panSem.Return rv),z))in Call.
exact(Yf6b s en z parent child hp rv P M Visit Fr Gap Ev Ev eq_refl Hp Hi Band Pub Away Own Union Call).
Qed.
End QbAN.
Module QbAO.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import QN QT QJ QQ QaT Qab QU QZ.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import Qh8 Qhl.
Import lemmas.
Import panLang.
Import Parameters.
Import alignment.
Import QaX.
Local Abbreviation code_row:=(Build_record_table 40 52 56 8).
Import Qfl QPP QbJ.
Local Abbreviation getcode:=(Yh guestFn_get_code).
Import QQv Qmc Qbb QaYY QTy QDg Qha Qau Qa7 Q8w QtX QgN QTf Qbh Q7n QakI Qakj Qbs QaG QaP Qakm Qcp Qao Qaz5 QUA QbAD QbAE QPw Ql8 QbI Q84 QbAN Q85 QBW QRs.
Definition Yf6d {F}(s:state 64 F)parent bs pl rows n bo arr tx log builder msg fence first:=forall hp old fresh warm,YYf s bs pl rows n bo arr tx log builder msg fence first hp old fresh warm ->let P:=Yf6F bs tx msg((old++fresh)++warm)parent in Yje s parent P/\Yvy s P.
Theorem Yf6e {F} (s t:state 64 F)child parent previous bs pl rows n bo arr tx log builder msg fence first hp old fresh warm:mapped s ->YH parent ->w2n child+280<=w2n parent ->Ya s(strlit "child")child ->Ya6 s parent previous ->YYf s bs pl rows n bo arr tx log builder msg fence first hp old fresh warm -> (Yje s parent(Yf6F bs tx msg((old++fresh)++warm)parent) /\Yvy s(Yf6F bs tx msg((old++fresh)++warm)parent)) ->evaluate(Ydl,s)=(None,t) ->exists stop,w2n hp<=w2n stop/\YYf t bs pl rows n bo arr tx log builder msg fence first stop old fresh warm/\ Ya6 t parent previous/\(forall i,List.In i YBe ->Yj t parent i=Yj s parent i) /\ (Yad s parent ->Yad t parent).
Proof.
intros M Fr Gap Ch Stack L(Own&Union)E;pose proof(proj1 L)as Layout;pose proof Layout as(Ptr&Al&Limit&_).
destruct(Yf66 s t hp M Ptr Al Limit E)as(stop&P&A&Span).
pose proof(Yf68 s bs pl rows n bo arr tx log builder msg fence first hp old fresh warm parent Layout Fr)as Apart.
assert(Away:forall a,Yf6F bs tx msg((old++fresh)++warm)parent a ->YBX parent a/\a<>(parent+n2w 96)%w).
{ intros a[Read| ->];[exact(Apart a Read)|split;[intros i I Eq|intro Eq];apply WORD_EQ_ADD_LCANCEL in Eq;try destruct I as[<-|[<-|[<-|[<-|[]]]]];discriminate]. }
pose proof(Yf6c s t parent child hp _ M Fr Gap(proj1 Stack)Ch Ptr Limit(Yf6G s bs pl rows n bo arr tx log builder msg fence first hp old fresh warm parent Layout Fr) (or_intror eq_refl)Away Own Union E)as All.
assert(Keep:forall a,Yf67 bs tx msg((old++fresh)++warm)parent a ->memory t a=memory s a)by(intros a Read;apply All;now left).
assert(Fields:forall i,List.In i YBe ->Yj t parent i=Yj s parent i)by(intros i I;apply Keep;right;exists i;auto).
pose proof(fun key I=>Yf62 s t None key I(proj1 M)E)as Keys.
destruct(evaluate_invariants _ _ _ _ E)as(Dom&_&Byte&_).
exists stop;split;[exact(proj1 Span)|split].
- apply(YdeA s t bs pl rows n bo arr tx log builder msg fence first hp stop old fresh warm L P A Span);try assumption;[apply Keys;cbn;auto|apply Keys;cbn;auto|intros a I;apply Keep;now left].
- split;[|split;[exact Fields|]].
+destruct Stack as(Ev&Cur& (e&Empty) &base&h&cap&fp&top&Facts).
split;[unfold YE;rewrite(Keys(strlit "ev")ltac:(cbn;auto));exact Ev|split;[rewrite(Keys(strlit "cur_cont")ltac:(cbn;auto));exact Cur|split;[exists e;rewrite(Keys(strlit "evm_empty")ltac:(cbn;auto 8));exact Empty|]]].
exists base,h,cap,fp,top;rewrite(Fields 8 ltac:(cbn;auto)),(Fields 16 ltac:(cbn;auto)),(Fields 232 ltac:(cbn;auto 10)),(Keys(strlit "scratch_ptr")ltac:(cbn;auto 10)),(Keys(strlit "frame_mem_ptr")ltac:(cbn;auto 10));exact Facts.
+unfold Yad;intros(fp&Fkey&Lo&Size&High);exists fp;rewrite(Keys(strlit "frame_mem_ptr")ltac:(cbn;auto 10));split;[exact Fkey|].
change(scratchStart<=w2n(theWord(Yj t parent 24)) /\w2n(theWord(Yj t parent 32))<=w2n(theWord(Yj t parent 40)) /\w2n(theWord(Yj t parent 24))+w2n(theWord(Yj t parent 40))<=w2n fp).
rewrite(Fields 24 ltac:(cbn;auto)),(Fields 32 ltac:(cbn;auto)),(Fields 40 ltac:(cbn;auto 8));auto.
Qed.
End QbAO.
Module QbAP.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import QN QT QJ QQ QaT Qae Qad Qab QU Qar Qaa QZ.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import Qh8 Qhl.
Import lemmas.
Import panLang.
Import Parameters.
Import alignment.
Import QaX.
Local Abbreviation code_row:=(Build_record_table 40 52 56 8).
Import Qfl Qar QPP QbJ.
Local Abbreviation getcode:=(Yh guestFn_get_code).
Import QQv Qmc Qbb QaYY QTy QDg Qha Qau Qa7 Q8w QtX QgN QTf Qbh Q7n Qbv QakI Qakj QdI Qbs Qql QaG Qey QaP Qar Qakm Qi5 Qb1 Qao Qaz5 QUA QPw Ql8 Q84 QbAN Q85 QBW QRs QbAO QPp QDO QcI Qfj.
Definition Yf6f(ev:word 64):footprint:=fun a=>exists i,List.In i[88;168;176] /\a=(ev+n2w i)%w.
Lemma Yf6g ev a:YH ev ->Yf6f ev a ->w2n ev<=w2n a.
Proof.
intros(_&Fit&_)(i&I& ->);change(w2n ev+280<=2965299200)in Fit.
destruct I as[<-|[<-|[<-|[]]]];rewrite Yo;change(dimword 64)with 18446744073709551616 in*;lia.
Qed.
Lemma Yf6h {F}(s:state 64 F)ev P:YH ev ->Yje s ev P ->Yje s ev(Yf6f ev).
Proof.
intros Fr(l&data&count&cap&L&V&Low&High&Pos&Fit&Room&_).
exists l,data,count,cap;split;[exact L|split;[exact V|split;[exact Low|split;[exact High|split;[exact Pos|split;[exact Fit|split;[exact Room|]]]]]]].
intros a Cell Hit;pose proof(Yf6g ev a Fr Cell)as Bound.
destruct Hit as[(i&I&Eq)|Range];[rewrite Eq in Bound|lia].
destruct I as[<-|[<-|[<-|[]]]];rewrite Yo in Bound by(pose proof(w2n_lt ev);lia);lia.
Qed.
Lemma Yf6i {F}(s t:state 64 F)ev child hp P:mapped s ->YH ev ->w2n child+280<=w2n ev ->YE s ev ->Ya s(strlit "child")child ->Yn s hp ->w2n hp<=w2n Yy ->Yje s ev P ->Yvy s(Yf6f ev) ->evaluate(Ydl,s)=(None,t) ->forall i,i=168 \/i=176 ->Yj t ev i=Yj s ev i.
Proof.
intros M Fr Gap Ev Ch Ptr Limit Own Sites Run.
assert(Band:forall a,Yf6f ev a ->w2n a+8<=w2n hp \/w2n ev<=w2n a).
{ intros a H;right;exact(Yf6g ev a Fr H). }
assert(Away:forall a,Yf6f ev a ->YBX ev a/\a<>(ev+n2w 96)%w).
{ intros a(i&I& ->);split;[intros j J Eq|intro Eq];apply WORD_EQ_ADD_LCANCEL in Eq;destruct I as[<-|[<-|[<-|[]]]];try destruct J as[<-|[<-|[<-|[<-|[]]]]];discriminate Eq. }
intros i I;apply(Yf6c s t ev child hp _ M Fr Gap Ev Ch Ptr Limit Band ltac:(exists 88;cbn;auto)Away(Yf6h s ev P Fr Own)Sites Run).
exists i;split;[cbn;intuition congruence|reflexivity].
Qed.
Lemma Yf6j {F}(s t:state 64 F)child parent previous bs pl rows n bo arr tx log builder msg fence first a b:mapped s ->YH parent ->w2n child+280<=w2n parent ->Ya s(strlit "child")child ->Yer s parent previous bs pl rows n bo arr tx log builder msg fence first ->Ydg s bs pl rows n bo arr tx log builder msg fence first parent a b ->Yf6d s parent bs pl rows n bo arr tx log builder msg fence first ->Yvy s(Yf6f parent) ->evaluate(Ydl,s)=(None,t) ->Ydg t bs pl rows n bo arr tx log builder msg fence first parent a b.
Proof.
intros M Fr Gap Ch(Stack&Ix) (_& (floor&R) &Links)Sites Extra E.
destruct(YBT s _ _ _ _ _ _ _ _ _ _ _ _ Ix)as(hp&old&fresh&warm&L).
destruct(Yf6e s t child parent previous bs pl rows n bo arr tx log builder msg fence first hp old fresh warm M Fr Gap Ch Stack L(Sites _ _ _ _ L)E)as(stop&_& (_&It) &_).
split;[exact(proj1(proj1 It))|].
destruct(Sites hp old fresh warm L)as(Own&Union).
pose proof(proj1 L)as Layout;pose proof Layout as(Ptr&Al&Limit&_).
pose proof(Yf6i s t parent child hp _ M Fr Gap(proj1 Stack)Ch Ptr Limit Own Extra E)as Slots.
pose proof(Yf68 s bs pl rows n bo arr tx log builder msg fence first hp old fresh warm parent Layout Fr)as Apart.
assert(Away:forall a,Yf6F bs tx msg((old++fresh)++warm)parent a ->YBX parent a/\a<>(parent+n2w 96)%w).
{ intros x[Read| ->];[exact(Apart x Read)|split;[intros i I Eq|intro Eq];apply WORD_EQ_ADD_LCANCEL in Eq;try destruct I as[<-|[<-|[<-|[<-|[]]]]];discriminate]. }
pose proof(Yf6c s t parent child hp _ M Fr Gap(proj1 Stack)Ch Ptr Limit(Yf6G s bs pl rows n bo arr tx log builder msg fence first hp old fresh warm parent Layout Fr) (or_intror eq_refl)Away Own Union E)as All.
assert(Keep:forall x,YiD bs tx msg((old++fresh)++warm)x ->memory t x=memory s x)by(intros x Read;apply All;left;now left).
destruct Layout as(_&_&_&_&_&_&Top&First&_&_&_&_&Warm&Group&_).
destruct(YVR s hp floor parent msg old fresh warm a b _ Warm Group R Links)as(-> &_).
destruct(evaluate_invariants _ _ _ _ E)as(Dom&_&Byte&_).
assert(P:forall r,List.In r[a;b] ->YaR s floor r ->YaR t floor r).
{ intros r Member Row;apply(YeM s t floor r Row Dom Byte);intros base len addr Seg Cell.
apply Keep;right;right;right;exists r,base,len;split;[apply in_or_app;right;exact Member|auto]. }
assert(C:forall i,i=168 \/i=176 ->Y8(memory t)parent i=Y8(memory s)parent i)by(intros i J;unfold Y8;f_equal;exact(Slots i J)).
assert(H:forall i,i=152 \/i=160 ->Y8(memory t)msg i=Y8(memory s)msg i).
{ intros i J;unfold Y8;f_equal;apply Keep;right;right;left;unfold YA;rewrite Yo by(pose proof(w2n_lt hp);lia);lia. }
destruct R as(Pa&Pb&Wa&Wb&Ra&Rb&Sep).
split;[exists floor;unfold Yfp;rewrite !C by auto;exact(conj Pa(conj Pb(conj Wa(conj Wb(conj(P a ltac:(cbn;auto)Ra)(conj(P b ltac:(cbn;auto)Rb)Sep))))))|].
unfold Ybi in*;rewrite !C,!H by auto;exact Links.
Qed.
End QbAP.
Module Q2c.
Import Base.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem.
Import Parameters.
Import QZ Qf4.
Open Scope N_scope.
Definition Y2l {F}(s:state 64 F)parent lower:=exists l data count cap,Yj s parent 88=panSem.Word l/\Ye4 s l data count cap/\ 0<cap/\count<=cap/\lower<=w2n data/\w2n data+8*cap<=w2n l/\w2n l+24<=w2n parent.
Lemma Yf6k {F}(s:state 64 F)parent lower smaller:smaller<=lower ->Y2l s parent lower ->Y2l s parent smaller.
Proof.
intros Le(l&data&n&cap&Slot&Vec&Pos&Fit&Low&Span&End).
exists l,data,n,cap;exact(conj Slot(conj Vec(conj Pos(conj Fit(conj(N.le_trans _ _ _ Le Low)(conj Span End)))))).
Qed.
Lemma Yf6l {F}(s t:state 64 F)parent lower:memory t=memory s ->Y2l s parent lower ->Y2l t parent lower.
Proof.
intros Same(l&data&n&cap&Field&Vec&Rest);exists l,data,n,cap.
unfold Ye4,Yj in Field,Vec|-*;rewrite Same;exact(conj Field(conj Vec Rest)).
Qed.
Definition Yf6m {F}(s:state 64 F)parent:=exists rec,FLOOKUP(globals s)(strlit "cur_cont")=Some(ValWord rec) /\scratchStart<=w2n rec/\ Y2l s parent(w2n rec+104).
End Q2c.
Module QbAQ.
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
Import QT QN QU QdP.
Import asm.
Import panLang.
Open Scope N_scope.
Import Qp5 Qa6 QlW.
Local Opaque evaluate.
Import QZ QjF QfC.
Import alignment.
Local Opaque Yi.
Import Qao.
Import Qr6 QEN Qsu QJ Qcw Qab QP5.
Import FrameIterationWork.
Import Qzs Ql8 QZ.
Import QaP QRs Q85 Qey QbAM QCC QaMe QD2.
Definition Yf6n {F}(en:state 64 F)dst(P:footprint):=forall u key val,reached(Yh guestFn_htab_union_into)en(Yh guestFn_htab_set)u ->Ya u(strlit "t")dst ->Ya u(strlit "key")key ->Ya u(strlit "value")val ->forall z rv,evaluate(Yh guestFn_htab_set,u)=(Some(panSem.Return rv),z) ->forall a,P a ->memory z a=memory u a.
Lemma Yf6o {F}(en:state 64 F)dst(P Q:footprint): (forall a,P a ->Q a) ->Yf6n en dst Q ->YcMo en dst P.
Proof.
intros Incl Keep u key val Visit T K V;right;intros z rv Run.
exists(fun a=>memory z a<>memory u a);split.
- intros a A Diff;exact(Diff(Keep u key val Visit T K V z rv Run a(Incl a A))).
- intros a H;destruct(classic(memory z a=memory u a));tauto.
Qed.
Definition parent_deletion_sites {F}(s:state 64 F)bs tx msg items parent:=forall en dst src,reached Ydl s(Yh guestFn_htab_union_into)en ->Ya en(strlit "dst")dst ->Ya en(strlit "src")src ->Yj en src 24=panSem.Word(n2w 0) \/Yf6Y en dst src parent \/ (Yf6n en dst(fun a=>YiD bs tx msg items a \/w2n parent<=w2n a)) \/ (YcMo en dst(Yf6F bs tx msg items parent) /\ exists keys nodes ord cap size stride,YnC en dst keys nodes ord cap size stride/\ YsN dst keys nodes ord parent stride cap).
End QbAQ.
Module Q37.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QT QN QU Qao Qab.
Open Scope N_scope.
Local Opaque Yi evaluate.
Import QdP QZ.
Import asm.
Import QlW QQ QaR QfC Qqm QJ.
Import alignment.
Import Qbb QU Qao QZ QDs Qa6 QN QT Qnr QQ.
Import Parameters SourceSemantics.
Import QQ Qab QbA2.
Import Q2b Qb9s Qdg QDs QlP QT7 Qac QCC QPh.
Import SourceAllocation.
Import QD2 QbAQ.
Definition YPg {F}(s:state 64 F)tab stride a:=forall keys nodes ord cap,Yj s tab 32=panSem.Word keys ->Yj s tab 40=panSem.Word nodes ->Yj s tab 48=panSem.Word ord ->Yj s tab 80=panSem.Word(n2w cap) ->cap<134217728 ->YtY a keys((cap+1)*stride) /\YtY a nodes((cap+1)*32) /\YtY a ord((cap+1)*8).
Theorem Yf6p {F}(s t:state 64 F)(tab okeys onodes oord b a:word 64)ocap size stride value ret:YnC s tab okeys onodes oord ocap size stride ->mapped s ->Ya s(strlit "t")tab ->Ya s(strlit "key")b ->FLOOKUP(locals s)(strlit "value")=Some(Val value) ->evaluate(Yh guestFn_htab_set,s)=(Some(panSem.Return ret),t) ->w2n a+8<=scratchStart ->YPg s tab stride a ->memory t a=memory s a \/Yj s tab 64=Yj s tab 80.
Proof.
intros(keys&nodes&ord&pos&next&root&tag&cap&Post&KN&Mapped&Shape&Nc&Ev&C2&Cb&Sb&Bsz&Width&An&Hi&Floor&Place)M T K V Run Low Clear.
destruct Post as(O&Head&Lay&Rs).
pose proof Lay as(Dist&KH&Pos0&Wd&Sz&Rk&_).
pose proof Dist as(Rt&Rn&Ro&_).
assert(Room:Y8M tab keys nodes ord stride cap)by(unfold Y8M;lia).
assert(Ap:YGh a tab keys nodes ord stride cap).
{ split;[left;change(scratchStart<=w2n tab)in Hi;lia|].
destruct Lay as(_&_&_&_&_&_&_&_&Ks&Ns&_&Os).
exact(Clear keys nodes ord cap(proj2 Ks)(proj2 Ns)(proj2 Os)(proj2(Head 80 _(or_intror(or_intror(or_introl eq_refl)))))Cb). }
destruct Shape as[(N1& -> &P0)|(Rr&Np)].
- left;assert(Empty:Yej s tab)by exact(proj2 Rs).
pose proof(Yf3o s t tab next size stride keys nodes ord pos cap value ret M T V Empty Head ltac:(lia)ltac:(lia)Lay Run)as W.
apply W;destruct Ap as(St&Sk&Sn&So);destruct Room as(R1&R2&R3&R4).
intros[Key|[Int|[Ord|(i&In&E)]]].
+unfold YtY in Sk;assert(Nm:w2n next*stride<=cap*stride)by(apply N.mul_le_mono_r;lia);nia.
+exact(Yf3x a nodes next cap ltac:(lia)R3 Sn Int).
+exact(Yf3y a ord pos cap ltac:(lia)R4 So Ord).
+cbn in In;subst a;apply(Yf3v _ tab i ltac:(lia)R1 St);reflexivity.
- destruct(Yf4S s t tab keys nodes ord pos next root b a(fun i=>0<w2n i<w2n next)tag size stride cap value ret Room Ap Lay Head ltac:(change(dimword 64)with 18446744073709551616;lia)Bsz Width O Rr ltac:(intros i L;cbv beta in L;lia)ltac:(intros i L E;cbv beta in L;subst;change(w2n(n2w 0:word 64))with 0 in L;lia)Rs M T K V Run)as[Keep|Full].
+now left.
+right;assert(N:w2n next=cap)by lia.
rewrite(proj2(Head 64 next ltac:(auto))),(proj2(Head 80(n2w cap)ltac:(auto))).
now rewrite<-N,n2w_w2n.
Qed.
Local Abbreviation union_body:= (Yh guestFn_htab_union_into).
Local Abbreviation set_body:= (Yh guestFn_htab_set).
Lemma Yf6q {F}(en u:state 64 F)tab keys nodes ord cap size stride:mapped en ->Ya en(strlit "dst")tab ->YnC en tab keys nodes ord cap size stride ->reached union_body en set_body u ->YnC u tab keys nodes ord cap size stride.
Proof.
intros M Dst Ready Hit.
destruct(YbkW en u tab(proj1 M)Dst Hit)as(c&k&v&Site&_&_&_&_&Eq).
change(YnC(Yl u)tab keys nodes ord cap size stride);rewrite Eq.
refine(YbkP en(fun st=>YnC st tab keys nodes ord cap size stride) (proj1 M)_ YIe c Ready Site eq_refl).
intros entry finish rv At Set_ R.
destruct(YbkW en entry tab(proj1 M)Dst At)as(caller&key&val&_&T&K&V&_).
exact(proj1(Yf5S entry finish tab keys nodes ord key cap size stride(Word val)rv R(path_mapped _ _ _ _ M At)T K V Set_)).
Qed.
Import QaP.
Definition Yf6r {F}(en:state 64 F)tab stride(P:footprint):=forall u key val,reached union_body en set_body u ->Ya u(strlit "t")tab ->Ya u(strlit "key")key ->Ya u(strlit "value")val ->forall a,P a ->YPg u tab stride a/\ (Yj u tab 64=Yj u tab 80 ->forall z rv,evaluate(set_body,u)=(Some(panSem.Return rv),z) ->memory z a=memory u a).
Theorem Yf6s {F}(en:state 64 F)tab keys nodes ord cap size stride parent(P:footprint):mapped en ->Ya en(strlit "dst")tab ->YnC en tab keys nodes ord cap size stride ->YsN tab keys nodes ord parent stride cap -> (forall a,P a ->w2n a+8<=scratchStart) ->Yf6r en tab stride P ->Yf6n en tab(fun a=>P a \/w2n parent<=w2n a).
Proof.
intros M Dst Ready Order Low Sites u key val At T K V z rv Run a[A|Above];pose proof(path_mapped _ _ _ _ M At)as Mu;pose proof(Yf6q en u tab keys nodes ord cap size stride M Dst Ready At)as R.
- destruct(Sites u key val At T K V a A)as(Clear&Crossing).
destruct(Yf6p u z tab keys nodes ord key a cap size stride(Word val)rv R Mu T K V Run(Low a A)Clear)as[Keep|Full].
+exact Keep.
+exact(Crossing Full z rv Run).
- destruct Order as(Lo&ON&NK&KT&TP).
apply(Yf5T u z tab keys nodes ord key a cap size stride(Word val)rv R Mu T K V Run).
+change(scratchStart<=w2n a);lia.
+unfold YGh,YtY;lia.
Qed.
End Q37.
Module QbAR.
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
Import QT QU QN Qrw Qej Qib QZ.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import Qae QhS Qad Qa1 Qaz QN QT Qr7 QaZ Qao Qbb Qab QpY QaK QoR QaDg Qem Qbc Qa6.
Import QaDh Qn4 Qbb.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QbA3 Q7P.
Definition Yf6t {F} cap stride(q:prog 64):=forall(s t:state 64 F)tab heap ret,w2n tab+88<=dimword 64 ->Yf4T s tab heap cap stride ->evaluate(q,s)=(Some(panSem.Return ret),t) ->forall a,w2n a+8<=w2n heap ->(forall off,YHb off ->a<>(tab+n2w off)%w) ->memory t a=memory s a.
Lemma Yf6u {F} key off width q cap stride d:key<>strlit "t" ->key<>strlit "stride" ->key<>strlit "ncap" ->key<>strlit "nodecap" ->off+8<=88 ->YHb off ->(forall s:state 64 F,Yx0 s cap stride ->eval s width=Some(ValWord(n2w d))) -> (2*cap+1)*d<dimword 64 ->(cap+1)*d+32<dimword 64 -> @Yf6t F cap stride q ->@Yf6t F cap stride(YaaP key off width q).
Proof.
intros Kt Ks Kn Kc Off Ho Width Large Small Rest s t tab heap ret Rt Entry E a High Apart.
destruct(Yf59 key off width q cap stride d s t tab heap ret Kt Ks Kn Kc Off Width Large Small Rt Entry E)as(next&u&v&w&fin&Ew&_&Space&Mu&_&_&_&_&_&Keep&_&Copy&_&_&End&Result&_).
rewrite<-Result,(Rest w fin tab next ret Rt Ew End a ltac:(lia)Apart),(Keep a(Apart off Ho)),(Copy a(or_introl High)),Mu;reflexivity.
Qed.
Lemma Yf6v {F} cap stride:@Yf6t F cap stride YaaQ.
Proof.
intros s t tab heap ret Rt Entry E a _ Apart.
apply(Yf4X s t tab heap cap stride ret Entry E a);apply Apart;unfold YHb;lia.
Qed.
Theorem Yf6w {F}(s t:state 64 F)tab heap cap stride ret:code s=Yi ->Ya s(strlit "t")tab ->Yn s heap ->w2n heap<=w2n Yy ->w2n tab+88<=dimword 64 ->memaddrs s(tab+n2w 80)%w ->Yj s tab 80=panSem.Word(n2w cap) ->memaddrs s(tab+n2w 8)%w ->Yj s tab 8=panSem.Word(n2w stride) ->Yj8 cap stride ->Ykk cap stride ->evaluate(Yh guestFn_htab_grow,s)=(Some(panSem.Return ret),t) ->forall a,w2n a+8<=w2n heap ->(forall off,YHb off ->a<>(tab+n2w off)%w) ->memory t a=memory s a.
Proof.
intros Code T Hp Lim Rt D C Ds S Fits Large E.
assert(Post:@Yf6t F cap stride YRq).
{ unfold YRq;apply(Yf6u _ _ _ _ _ _ stride);[discriminate|discriminate|discriminate|discriminate|lia|unfold YHb;lia|intros st H;exact(proj2 H)|apply Large;auto|apply Fits;auto|].
apply(Yf6u _ _ _ _ _ _ 32);[discriminate|discriminate|discriminate|discriminate|lia|unfold YHb;lia|intros;reflexivity|apply Large;auto|apply Fits;auto|].
apply(Yf6u _ _ _ _ _ _ 8);[discriminate|discriminate|discriminate|discriminate|lia|unfold YHb;lia|intros;reflexivity|apply Large;auto|apply Fits;auto|].
apply Yf6v. }
rewrite grow_shape in E;destruct(returned_decl _ _ _ _ _ _ _ E)as(old&z&R&Body& ->).
rewrite(Ydv _ _ _ _ T D C)in R;injection R as<-.
destruct(returned_decl _ _ _ _ _ _ _ Body)as(v&u&V&Tail& ->).
cbn[YaaR eval extra.OPT_MMAP set_var set_locals locals]in V;rewrite FLOOKUP_UPDATE in V.
change(Some(ValWord((n2w cap:word 64)*n2w 2)%w)=Some v)in V;rewrite word_mul_n2w,N.mul_comm in V;injection V as<-.
lazymatch type of Tail with evaluate(_,?st)=_=>set(pre:=st)in*end.
assert(Tp:Ya pre(strlit "t")tab)by(unfold pre,Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;exact T).
destruct(returned_decl _ _ _ _ _ _ _ Tail)as(v&last&R&End& ->).
rewrite(Ydv pre tab 8 _ Tp Ds S)in R;injection R as<-.
intros a High Apart.
lazymatch type of End with evaluate(_,?st)=_=>refine(Post st last tab heap ret Rt _ End a High Apart)end.
unfold Yf4T,Yx0,Ya,pre;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;repeat split;auto.
Qed.
Lemma Yf6x {F}(s t:state 64 F)tab heap cap stride next:code s=Yi ->Ya s(strlit "t")tab ->Yn s heap ->w2n heap<=w2n Yy ->w2n Yy<=w2n tab ->w2n tab+88<=dimword 64 ->Ydt s tab(n2w 0)next cap stride ->memaddrs s(tab+n2w 40)%w ->Yj8 cap stride ->Ykk cap stride ->evaluate(Yvb,s)=(None,t) ->Ya t(strlit "t")tab/\Ydt t tab(n2w 0)next(2*cap)stride/\ (exists ns,Yao t tab 40 ns/\w2n heap<=w2n ns/\w2n ns+(2*cap+1)*32<=w2n Yy) /\ (forall cell,w2n cell+8<=w2n heap ->(forall off,YHb off ->cell<>(tab+n2w off)%w) ->memory t cell=memory s cell).
Proof.
intros Code T Hp Lim Hi Rt Head D40 Fit Large E.
destruct(Head 80 _(or_intror(or_intror(or_introl eq_refl))))as(Dc&C).
destruct(Head 8 _(or_intror(or_intror(or_intror eq_refl))))as(Ds&S).
destruct(YbM _ _ _ _ _ E Logic.I)as(vs&pc&ls&rt&ret&mid&Args&Look&Body&_& ->).
cbn[extra.OPT_MMAP eval]in Args;rewrite T in Args;injection Args as<-.
assert(Fn:FLOOKUP Yi(strlit "htab_grow")=Some([(strlit "t",One)],(Yh guestFn_htab_grow,One)))by(vm_compute;reflexivity).
unfold lookup_code in Look;rewrite Code in Look;rewrite Fn in Look.
destruct(_&&_)%bool in Look;[|discriminate Look].
injection Look as BP LS RT;subst pc ls rt.
lazymatch type of Body with evaluate(_,?st)=_=>set(en:=st)in Body end.
pose proof(proj1(evaluate_invariants _ _ _ _ Body))as Dom.
destruct(Yf4e en mid tab heap cap stride ret Code eq_refl Hp Lim Hi Rt Dc C Ds S Fit Large Body)as(Cap&Keep).
destruct(Yf4d en mid tab heap cap stride ret Code eq_refl Hp Lim Hi Rt Dc C Ds S Fit Large Body)as(ns&Ns&Lo&Up).
split;[unfold Ya;exact T|split;[|split;[exists ns;split;[split;[change(memaddrs mid(tab+n2w 40)%w);rewrite Dom;exact D40|exact Ns]|split;[exact Lo|exact Up]]|exact(Yf6w en mid tab heap cap stride ret Code eq_refl Hp Lim Rt Dc C Ds S Fit Large Body)]]].
- intros off w Case;change(memaddrs mid(tab+n2w off)%w/\Yj mid tab off=panSem.Word w);rewrite Dom.
destruct Case as[[= -> ->]|[[= -> ->]|[[= -> ->]|[= -> ->]]]].
+rewrite(Keep 72 ltac:(lia));exact(Head 72 _(or_introl eq_refl)).
+rewrite(Keep 64 ltac:(lia));exact(Head 64 _(or_intror(or_introl eq_refl))).
+exact(conj Dc Cap).
+rewrite(Keep 8 ltac:(lia));exact(conj Ds S).
Qed.
Theorem Yf6y {F}(s t:state 64 F)tab heap cap stride next ret:code s=Yi ->Ya s(strlit "t")tab ->Ydt s tab(n2w 0)next cap stride ->memaddrs s(tab+n2w 40)%w ->Yn s heap ->w2n heap<=w2n Yy ->w2n Yy<=w2n tab ->w2n tab+88<=dimword 64 ->cap<dimword 64 ->cap<w2n next ->Yj8 cap stride ->Ykk cap stride ->evaluate(Yh guestFn_htab_new_node,s)=(Some(panSem.Return ret),t) ->ret=ValWord next/\Ydt t tab(n2w 0)(next+n2w 1)%w(2*cap)stride/\ (exists ns,Yao t tab 40 ns/\w2n heap<=w2n ns/\w2n ns+(2*cap+1)*32<=w2n Yy) /\ (forall cell,w2n cell+8<=w2n heap ->(forall off,(YHb off \/off=64) ->cell<>(tab+n2w off)%w) ->memory t cell=memory s cell).
Proof.
intros Code T Head D40 Hp Lim Hi Rt Small Grow Fit Large Run.
destruct(Head _ _(or_introl eq_refl))as(Df&F0).
destruct(Head _ _(or_intror(or_introl eq_refl)))as(Dn&Nv).
rewrite Yaba in Run;destruct(returned_decl _ _ _ _ _ _ _ Run)as(f&last&Read&Body& ->).
rewrite(Ydv _ _ _ _ T Df F0)in Read;injection Read as<-.
set(one:=set_var(strlit "f") (ValWord(n2w 0))s)in*.
assert(T1:Ya one(strlit "t")tab)by(apply Yat;[discriminate|exact T]).
assert(G:eval one YI8=Some(ValWord(n2w 0)))by(unfold one;cbn[YI8 eval set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity).
apply(YaZ5 _ _ _ _ _ _ G)in Body.
destruct(returned_decl _ _ _ _ _ _ _ Body)as(n&finish&Read&Tail& ->).
change(eval one(YeX 64)=Some n)in Read;rewrite(Ydv _ _ _ _ T1 Dn Nv)in Read;injection Read as<-.
set(two:=set_var(strlit "next") (ValWord next)one)in*.
assert(T2:Ya two(strlit "t")tab)by(apply Yat;[discriminate|exact T1]).
destruct(YdE _ _ _ _ _(fun a b r R=>QcE.YiI(If YA2 Yvb panLang.Skip)eq_refl a b _ R)Tail)as(u&Guard&End).
destruct(Head 80 _(or_intror(or_intror(or_introl eq_refl))))as(Dc&C).
assert(Test:eval two YA2=Some(ValWord(n2w 1))).
{ unfold YA2;cbn[eval];rewrite(Ydv two tab 80 _ T2 Dc C).
assert(I:Ya two(strlit "next")next)by apply YaT;rewrite I;cbn[ValWord word_cmp];rewrite word_lo_w2n,w2n_n2w,N.mod_small by exact Small.
destruct(N.ltb_spec cap(w2n next));[reflexivity|lia]. }
rewrite evaluate_eqn in Guard;cbn[evaluate_body]in Guard;rewrite Test in Guard.
change(evaluate(Yvb,two)=(None,u))in Guard.
destruct(Yf6x two u tab heap cap stride next Code T2 Hp Lim Hi Rt Head D40 Fit Large Guard)as(Tu&Hu& (ns& (Du&Su) &Lo&Up) &Frame).
destruct(Yac1 u finish tab next(2*cap)stride ret Tu Hu End)as(Ret&Hf).
pose proof(YbjY u finish tab next ret Tu(Hu 64 _(or_intror(or_introl eq_refl)))End)as Fin.
split;[exact Ret|split;[exact Hf|split]].
- exists ns;split;[split|split;[exact Lo|exact Up]].
+change(memaddrs finish(tab+n2w 40)%w);rewrite(proj1(evaluate_invariants _ _ _ _ End));exact Du.
+change(memory finish(tab+n2w 40)%w=panSem.Word ns);rewrite Fin;[exact Su|].
intro Eq;apply Ydy in Eq;[discriminate|reflexivity|reflexivity].
- intros cell Above Apart.
change(memory finish cell=memory s cell);rewrite Fin by(apply Apart;right;reflexivity).
exact(Frame cell Above(fun off H=>Apart off(or_introl H))).
Qed.
End QbAR.
Module QbAS.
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
Import QT QU QN Qax Qej QQ Qib.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import Qae QhS Qad Qa1 QN QT Qr7 QaZ Qao Qbb QbA2 QyN Qayr QXj QAh Qab QQd QNL QrI QxM QeL QbA1 QSu QaCC QDi QaK Qem Qbc Qa6 Qaa.
Import QaDh Qn4 QDs Qbb.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QbAR.
Theorem Yf6z {F}(s t:state 64 F)tab heap cap stride next bit ret:code s=Yi ->Ya s(strlit "t")tab ->Ya s(strlit "bit")bit ->Ydt s tab(n2w 0)next cap stride ->memaddrs s(tab+n2w 40)%w ->Yn s heap ->w2n heap<=w2n Yy ->w2n Yy<=w2n tab ->w2n tab+88<=dimword 64 ->cap<dimword 64 ->cap<w2n next ->w2n next<=2*cap ->Yj8 cap stride ->Ykk cap stride ->evaluate(Yh guestFn_htab_new_internal,s)=(Some(panSem.Return ret),t) ->ret=ValWord next/\(exists ns,Yao t tab 40 ns/\w2n heap<=w2n ns/\w2n ns+(2*cap+1)*32<=w2n Yy) /\ (forall cell,w2n cell+8<=w2n heap ->YtY cell tab 88 ->memory t cell=memory s cell).
Proof.
intros Code T Bit Head D40 Hp Lim Hi Rt Small Grow Bound Fit Large Run.
change(evaluate(DecCall(strlit "n")One(strlit "htab_new_node")[Var Local(strlit "t")]Y5t,s)=(Some(panSem.Return ret),t))in Run.
destruct(Ybd _ _ _ _ _ _ _ _ Run)as(vs&pc&ls&sh&id&z&fin&A&L&Node&Tail& ->).
cbn[extra.OPT_MMAP eval]in A;rewrite T in A;injection A as<-.
assert(Fn:FLOOKUP Yi(strlit "htab_new_node")=Some([(strlit "t",One)],(Yh guestFn_htab_new_node,One)))by(vm_compute;reflexivity).
unfold lookup_code in L;rewrite Code,Fn in L;destruct(_&&_)%bool in L;[injection L as<- <- <-|discriminate L].
lazymatch type of Node with evaluate(_,?st)=_=>set(entry:=st)in*end.
lazymatch type of Tail with evaluate(_,?st)=_=>set(pre:=st)in*end.
destruct(Yf6y entry z tab heap cap stride next id Code eq_refl Head D40 Hp Lim Hi Rt Small Grow Fit Large Node)as(-> &_& (ns&Ns&Lo&Up) &Keep).
assert(Tp:Ya pre(strlit "t")tab)by(apply Yat;[discriminate|exact T]).
assert(Bp:Ya pre(strlit "bit")bit)by(apply Yat;[discriminate|exact Bit]).
assert(Nsp:Yao pre tab 40 ns)by exact Ns.
destruct(YbbW pre fin tab ns next bit ret Tp(YaT _ _ _)Bp Nsp Tail)as(Id&_&Writes).
assert(Rn:w2n ns+(2*cap+1)*32<=dimword 64)by(pose proof(w2n_lt Yy);lia).
assert(Out:forall cell,w2n Yy<=w2n cell ->~YWQ ns next cell).
{ intros cell High;apply(Yf3x cell ns next(2*cap)Bound Rn);right;lia. }
assert(Hi40:w2n Yy<=w2n(tab+n2w 40)%w)by(rewrite Yo by lia;lia).
split;[exact Id|split].
- exists ns;split;[split|exact(conj Lo Up)].
+change(memaddrs fin(tab+n2w 40)%w);rewrite(proj1(evaluate_invariants _ _ _ _ Tail));exact(proj1 Ns).
+change(memory fin(tab+n2w 40)%w=panSem.Word ns);rewrite Writes,YVl by exact(Out _ Hi40);exact(proj2 Ns).
- intros cell Low Apart;change(memory fin cell=memory s cell).
rewrite Writes,YVl by(apply(Yf3x cell ns next(2*cap)Bound Rn);left;lia).
change(memory z cell=memory s cell);apply Keep;[exact Low|].
intros off O;apply Yf3v;[unfold YHb in O;lia|exact Rt|exact Apart].
Qed.
Theorem Yf70 {F}(s t:state 64 F)(tab heap ni nl n p bit a:word 64)cap stride ret:code s=Yi ->Ya s(strlit "t")tab ->Ya s(strlit "d")bit ->Ya s(strlit "nl")nl ->Ya s(strlit "n")n ->Ya s(strlit "p")p ->Ydt s tab(n2w 0)ni cap stride ->memaddrs s(tab+n2w 40)%w ->Yn s heap ->w2n heap<=w2n Yy ->w2n Yy<=w2n tab ->w2n tab+88<=dimword 64 ->cap<dimword 64 ->cap<w2n ni ->w2n ni<=2*cap ->w2n nl<=2*cap ->w2n n<=2*cap ->w2n p<=2*cap ->Yj8 cap stride ->Ykk cap stride ->evaluate(Ypm,s)=(Some(panSem.Return ret),t) ->w2n a+8<=w2n heap ->YtY a tab 88 ->memory t a=memory s a.
Proof.
intros Code T Bit L N P Head D40 Hp Lim Hi Rt Small Grow BI BL BN BP Fit Large Run Low Apart.
change Ypm with(DecCall(strlit "ni")One(strlit "htab_new_internal")[Var Local(strlit "t");Var Local(strlit "d")]Yvd)in Run.
destruct(Ybd _ _ _ _ _ _ _ _ Run)as(vs&pc&ls&sh&id&z&fin&Args&Look&Call&Tail& ->).
cbn[extra.OPT_MMAP eval]in Args;rewrite T,Bit in Args;injection Args as<-.
assert(Fn:FLOOKUP Yi(strlit "htab_new_internal")=Some([(strlit "t",One);(strlit "bit",One)],(Yh guestFn_htab_new_internal,One)))by(vm_compute;reflexivity).
unfold lookup_code in Look;rewrite Code,Fn in Look;destruct(_&&_)%bool in Look;[injection Look as<- <- <-|discriminate Look].
lazymatch type of Call with evaluate(_,?st)=_=>set(entry:=st)in*end.
destruct(Yf6z entry z tab heap cap stride ni bit id Code eq_refl eq_refl Head D40 Hp Lim Hi Rt Small Grow BI Fit Large Call)as(-> & (ns&Ns&Lo&Up) &Keep).
lazymatch type of Tail with evaluate(_,?st)=_=>set(pre:=st)in*end.
assert(Tp:Ya pre(strlit "t")tab)by(apply Yat;[discriminate|exact T]).
assert(Read:eval pre(YeX 40)=Some(ValWord ns))by exact(Ydv _ _ _ _ Tp(proj1 Ns)(proj2 Ns)).
assert(Rn:w2n ns+(2*cap+1)*32<=dimword 64)by(pose proof(w2n_lt Yy);lia).
assert(Room:Y8M tab ns ns ns 32(2*cap))by(unfold Y8M;repeat split;lia).
assert(Ap:YGh a tab ns ns ns 32(2*cap))by(unfold YGh,YtY;repeat split;[exact Apart|left;lia..]).
change(memory fin a=memory s a);transitivity(memory pre a).
- apply(Yf4N pre fin tab ns ns ns ni nl n p a 32(2*cap)ret Room Ap BI BL BN BP Tp Read(YaT _ _ _));try exact Tail;try(apply Yat;[discriminate|assumption]).
- exact(Keep a Low Apart).
Qed.
Theorem Yf71 {F}(s t:state 64 F)(tab keys nodes ord pos next n p bit heap a:word 64)size stride cap value ret:Y8M tab keys nodes ord stride cap ->YGh a tab keys nodes ord stride cap ->Ynt s tab keys nodes ord pos size stride cap ->Ydt s tab(n2w 0)next cap stride ->w2n next=cap ->w2n pos<cap ->1<=cap ->w2n n<=cap ->w2n p<=cap ->2*cap<dimword 64 ->Yn s heap ->w2n heap<=w2n Yy ->w2n Yy<=w2n tab ->Yj8 cap stride ->Ykk cap stride ->mapped s ->Ya s(strlit "t")tab ->Ya s(strlit "d")bit ->FLOOKUP(locals s)(strlit "value")=Some(Val value) ->Ya s(strlit "n")n ->Ya s(strlit "p")p ->evaluate(Ykg,s)=(Some(panSem.Return ret),t) ->w2n a+8<=w2n heap ->memory t a=memory s a.
Proof.
intros Room Ap Lay Head Nx Ps Pos1 Bn Bp Small Hp Lim Hi Fit Large M T Bit V N P Run Low.
change Ykg with(DecCall(strlit "nl")One(strlit "htab_new_leaf")[Var Local(strlit "t");Var Local(strlit "key");Var Local(strlit "value")]Ypm)in Run.
destruct(Ybd _ _ _ _ _ _ _ _ Run)as(vs&pc&ls&sh&id&z&fin&Args&Look&Call&Tail& ->).
cbn[extra.OPT_MMAP eval]in Args;rewrite T,V in Args;destruct(FLOOKUP(locals s)(strlit "key"));[injection Args as<-|discriminate Args].
assert(Fn:FLOOKUP Yi(strlit "htab_new_leaf")=Some([(strlit "t",One);(strlit "key",One);(strlit "value",One)],(Yh guestFn_htab_new_leaf,One)))by(vm_compute;reflexivity).
unfold lookup_code in Look;rewrite(proj1 M),Fn in Look;destruct(_&&_)%bool in Look;[injection Look as<- <- <-|discriminate Look].
lazymatch type of Call with evaluate(_,?st)=_=>set(entry:=st)in*end.
assert(B:w2n next<=cap)by lia.
destruct(YeU1 entry z tab next size stride keys nodes ord pos cap value id M eq_refl eq_refl Head B Ps Lay Call)as(_&_& -> &Gz&Next&Layout).
lazymatch type of Tail with evaluate(_,?st)=_=>set(pre:=st)in*end.
assert(Ni:w2n(next+n2w 1)%w=w2n next+1).
{ rewrite<-(n2w_w2n next)at 1;rewrite word_add_n2w,w2n_n2w,N.mod_small;[reflexivity|lia]. }
pose proof Layout as(_&_&_&_&_&_&_&_&_&Ns&_).
destruct Room as(Rt&Rk&Rn&Ro);destruct Ap as(St&Sk&Sn&So).
change(memory fin a=memory s a);transitivity(memory pre a).
- apply(Yf70 pre fin tab heap(next+n2w 1)%w next n p bit a cap stride ret);try exact Tail;try exact Low;try exact St;try exact Rt;try exact Fit;try exact Large;try exact Hi;try exact Lim;try(rewrite Ni;lia);try lia;try apply YaT;try(apply Yat;[discriminate|assumption]).
+exact(eq_trans(evaluate_code_invariant _ _ _ _ Call)(proj1 M)).
+exact Next.
+exact(proj1 Ns).
+unfold Yn;change(FLOOKUP(globals z)(strlit "heap_ptr")=Some(ValWord heap));rewrite Gz;exact Hp.
- exact(Yf3z entry z tab next keys nodes ord pos a size stride cap value _ M eq_refl eq_refl Head B Ps Lay Call(conj Rt(conj Rk(conj Rn Ro)))(conj St(conj Sk(conj Sn So)))).
Qed.
Lemma Yf72 {F}(s t:state 64 F)(tab keys nodes ord pos next root bits d bit heap a:word 64)live tag size stride cap value ret:Y8M tab keys nodes ord stride cap ->YGh a tab keys nodes ord stride cap ->Ynt s tab keys nodes ord pos size stride cap ->Ydt s tab(n2w 0)next cap stride ->w2n next=cap ->w2n pos<cap ->1<=cap ->2*cap<dimword 64 ->Yn s heap ->w2n heap<=w2n Yy ->w2n Yy<=w2n tab ->Yj8 cap stride ->Ykk cap stride ->YqP s nodes bits live tag ->live root ->(forall i,live i ->w2n i<=cap) ->w2n d<=w2n bits ->eval s(YxP 40)=Some(ValWord nodes) ->eval s(YxP 56)=Some(ValWord root) ->mapped s ->Ya s(strlit "t")tab ->Ya s(strlit "d")d ->FLOOKUP(locals s)(strlit "value")=Some(Val value) ->evaluate(YFY Ykg,s)=(Some(panSem.Return ret),t) ->w2n a+8<=w2n heap ->memory t a=memory s a.
Proof.
intros Room Ap Lay Head Nx Ps Pos1 Small Hp Lim Hi Fit Large O Live B Cut Nodes Root M T D V Run Low.
destruct(Yf4M s t Ykg nodes root bits live tag d ret O Live D Cut Nodes Root Run)as(u&fin& (i&p&I&Li&P&Lp) &Fr&Keep&Tail&End).
change(memory(Yl t)a=memory(Yl s)a);rewrite<-End,<-Fr.
assert(Mu:mapped u)by(change(mapped(Yl u));rewrite Fr;exact M).
assert(Layu:Ynt u tab keys nodes ord pos size stride cap)by(change(Ynt(Yl u)tab keys nodes ord pos size stride cap);rewrite Fr;exact Lay).
assert(Headu:Ydt u tab(n2w 0)next cap stride)by(change(Ydt(Yl u)tab(n2w 0)next cap stride);rewrite Fr;exact Head).
assert(Bp:w2n p<=cap)by(destruct Lp as[->|L];[change(0<=cap);lia|exact(B p L)]).
assert(Hpu:Yn u heap)by(unfold Yn;change(FLOOKUP(globals(Yl u))(strlit "heap_ptr")=Some(ValWord heap));rewrite Fr;exact Hp).
refine(Yf71 u fin tab keys nodes ord pos next i p d heap a size stride cap value ret Room Ap Layu Headu Nx Ps Pos1(B i Li)Bp Small Hpu Lim Hi Fit Large Mu _ _ _ I P Tail Low).
- unfold Ya;rewrite Keep;[exact T|vm_compute;reflexivity|discriminate|discriminate|discriminate].
- unfold Ya;rewrite Keep;[exact D|vm_compute;reflexivity|discriminate|discriminate|discriminate].
- rewrite Keep;[exact V|vm_compute;reflexivity|discriminate|discriminate|discriminate].
Qed.
Theorem Yf73 {F}(s t:state 64 F)(tab keys nodes ord pos next root leaf b ka heap a:word 64)live tag size stride cap value ret:Y8M tab keys nodes ord stride cap ->YGh a tab keys nodes ord stride cap ->Ynt s tab keys nodes ord pos size stride cap ->Ydt s tab(n2w 0)next cap stride ->w2n next<=cap ->w2n pos<cap ->1<=cap ->2*cap<dimword 64 ->size*8<dimword 64 ->Yn s heap ->w2n heap<=w2n Yy ->w2n Yy<=w2n tab ->Yj8 cap stride ->Ykk cap stride ->w2n a+8<=w2n heap ->YqP s nodes(n2w size*n2w 8)%w live tag ->live root ->(forall i,live i ->w2n i<=cap) ->Yao s tab 40 nodes ->Yao s tab 56 root ->mapped s ->Ya s(strlit "t")tab ->Ya s(strlit "key")b ->eval s Ypd=Some(ValWord ka) ->Ya s(strlit "klen")(n2w size) ->(size=20 \/size=52) ->Ya s(strlit "leaf")leaf ->w2n leaf<=cap ->FLOOKUP(locals s)(strlit "value")=Some(Val value) ->evaluate(Yr0,s)=(Some(panSem.Return ret),t) ->memory t a=memory s a.
Proof.
intros Room Ap Lay Head Nx Ps Pos1 Small Bsz Hp Lim Hi Fit Large Low O Live B Ns Rs M T K A Len Width L Bl V Run.
destruct(Yf4R s t tab keys nodes ord pos next root leaf b ka a live tag size stride cap value ret Room Ap Lay Head ltac:(lia)Bsz O Live B Ns Rs M T K A Len Width L Bl V Run)as[Kept|(No&f&g&d&fin&Dsm&New&Frame)];[exact Kept|].
assert(Eqc:w2n next=cap)by lia.
change(memory(Yl t)a=memory s a);rewrite Frame;change(memory fin a=memory s a).
lazymatch type of New with evaluate(_,?st)=_=>set(pre:=st)in New end.
assert(Fp:Yl pre=Yl s)by reflexivity.
assert(Tp:Ya pre(strlit "t")tab)by(unfold pre,Ya;cbn[set_clock set_var set_locals locals];rewrite !FLOOKUP_UPDATE;exact T).
assert(Mp:mapped pre)by exact M.
assert(Lay':Ynt pre tab keys nodes ord pos size stride cap)by(change(Ynt(Yl pre)tab keys nodes ord pos size stride cap);rewrite Fp;exact Lay).
assert(Head':Ydt pre tab(n2w 0)next cap stride)by(change(Ydt(Yl pre)tab(n2w 0)next cap stride);rewrite Fp;exact Head).
assert(O':YqP pre nodes(n2w size*n2w 8)%w live tag)by(change(YqP(Yl pre)nodes(n2w size*n2w 8)%w live tag);rewrite Fp;exact O).
assert(Hpp:Yn pre heap)by exact Hp.
assert(Bits:w2n(n2w size*n2w 8:word 64)=size*8)by(rewrite word_mul_n2w,w2n_n2w,N.mod_small;[reflexivity|exact Bsz]).
change(memory fin a=memory pre a).
refine(Yf72 pre fin tab keys nodes ord pos next root(n2w size*n2w 8)%w d d heap a live tag size stride cap value ret Room Ap Lay' Head' Eqc Ps Pos1 Small Hpp Lim Hi Fit Large O' Live B ltac:(rewrite Bits;lia)(Ydv _ _ _ _ Tp(proj1 Ns)(proj2 Ns)) (Ydv _ _ _ _ Tp(proj1 Rs)(proj2 Rs))Mp Tp _ _ New Low).
+unfold pre,Ya;cbn[set_clock set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity.
+unfold pre;cbn[set_clock set_var set_locals locals];rewrite !FLOOKUP_UPDATE;exact V.
Qed.
Theorem Yf74 {F}(s t:state 64 F)(tab keys nodes ord pos next root b heap a:word 64)live tag size stride cap value ret:Y8M tab keys nodes ord stride cap ->YGh a tab keys nodes ord stride cap ->Ynt s tab keys nodes ord pos size stride cap ->Ydt s tab(n2w 0)next cap stride ->w2n next<=cap ->w2n pos<cap ->1<=cap ->2*cap<dimword 64 ->size*8<dimword 64 ->(size=20 \/size=52) ->Yn s heap ->w2n heap<=w2n Yy ->w2n Yy<=w2n tab ->Yj8 cap stride ->Ykk cap stride ->w2n a+8<=w2n heap ->YqP s nodes(n2w size*n2w 8)%w live tag ->live root ->(forall i,live i ->w2n i<=cap) ->(forall i,live i ->i<>n2w 0) ->Yao s tab 56 root ->mapped s ->Ya s(strlit "t")tab ->Ya s(strlit "key")b ->FLOOKUP(locals s)(strlit "value")=Some(Val value) ->evaluate(Yh guestFn_htab_set,s)=(Some(panSem.Return ret),t) ->memory t a=memory s a.
Proof.
intros Room Ap Lay Head Nx Ps Pos1 Small Bsz Width Hp Lim Hi Fit Large Low O Live B NZ Rs M T K V Run.
pose proof Lay as(_&_&_&_&_&_&Len&Str&Ks&Ns&_).
destruct(returned_decl _ _ _ _ _ _ _ Run)as(len&last1&Read&R1& ->).
change(eval s(YeX 0)=Some len)in Read;rewrite(Ydv _ _ _ _ T(proj1 Len) (proj2 Len))in Read;injection Read as<-.
destruct(returned_decl _ _ _ _ _ _ _ R1)as(str&last2&ReadS&R2& ->).
assert(T1:Ya(set_var(strlit "klen")(ValWord(n2w size))s)(strlit "t")tab)by(apply Yat;[discriminate|exact T]).
change(eval(set_var(strlit "klen")(ValWord(n2w size))s)(YeX 8)=Some str)in ReadS.
rewrite(Ydv _ _ _ _ T1(proj1 Str)(proj2 Str))in ReadS;injection ReadS as<-.
lazymatch type of R2 with evaluate(_,?st)=_=>set(before:=st)in*end.
assert(Tb:Ya before(strlit "t")tab)by(unfold before,Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;exact T).
destruct(Ybd _ _ _ _ _ _ _ _ R2)as(vs&bd&ls&rt&val&z&u&A&L&Call&Tail& ->);clear Run R1 R2.
cbn[extra.OPT_MMAP eval]in A;rewrite Tb in A;destruct(FLOOKUP(locals before)(strlit "key"))eqn:Kb;[injection A as<-|discriminate A].
assert(Fn:FLOOKUP Yi(strlit "htab_find_leaf")=Some([(strlit "t",One);(strlit "key",One)],(Yh guestFn_htab_find_leaf,One)))by(vm_compute;reflexivity).
unfold lookup_code in L;change(code before)with(code s)in L;rewrite(proj1 M),Fn in L;destruct(_&&_)%bool in L;[|discriminate L].
injection L as Bd LS RT;subst bd ls rt.
lazymatch type of Call with evaluate(_,?st)=_=>set(entry:=st)in*end.
destruct(Yf4K entry z tab(n2w size)nodes root live tag val eq_refl Len Ns Rs O Live Call)as(leaf& -> &Valid&_).
pose proof(YzD entry z _(proj1 M)Call)as Frame.
destruct(returned_decl _ _ _ _ _ _ _ Tail)as(keyptr&last&KR&End& ->).
lazymatch type of KR with eval ?q _=_=>set(lookup_end:=q)in*end.
assert(Tl:Ya lookup_end(strlit "t")tab)by(unfold lookup_end,before,Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;exact T).
assert(KSlot:Yao lookup_end tab 32 keys)by(change(Yao(Yl z)tab 32 keys);rewrite Frame;exact Ks).
change(eval lookup_end(YeX 32)=Some keyptr)in KR;rewrite(Ydv _ _ _ _ Tl(proj1 KSlot)(proj2 KSlot))in KR;injection KR as<-.
lazymatch type of End with evaluate(_,?st)=_=>set(st0:=st)in*end.
assert(F0:Yl st0=Yl s)by exact Frame.
assert(Lf:Ya st0(strlit "leaf")leaf)by(unfold st0,lookup_end,Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;reflexivity).
change(evaluate(Seq(If Ynf Ysx panLang.Skip)Yr0,st0)=(Some(panSem.Return ret),last))in End.
rewrite evaluate_eqn in End;cbn[evaluate_body]in End;rewrite fix_clock_evaluate,(evaluate_eqn(If _ _ _))in End;cbn[evaluate_body Ynf eval]in End;rewrite Lf in End.
cbn[ValWord asm.word_cmp]in End.
destruct(bool_decide(leaf=n2w 0))eqn:Z in End.
{ apply bool_decide_spec in Z;exfalso;exact(NZ leaf Valid Z). }
cbn in End;rewrite evaluate_eqn in End;cbn[evaluate_body]in End.
change(evaluate(Yr0,st0)=(Some(panSem.Return ret),last))in End.
assert(Same:memory st0 a=memory s a)by(change(memory(Yl st0)a=memory(Yl s)a);rewrite F0;reflexivity).
change(memory last a=memory s a);rewrite<-Same.
assert(Hpst:Yn st0 heap)by(unfold Yn;change(FLOOKUP(globals(Yl st0))(strlit "heap_ptr")=Some(ValWord heap));rewrite F0;exact Hp).
assert(Adr:eval st0 Ypd=Some(ValWord(keys+leaf*n2w stride)%w)).
{ unfold Ypd,st0,lookup_end,before;cbn[eval extra.OPT_MMAP set_var set_locals locals];rewrite !FLOOKUP_UPDATE.
change(Some(ValWord(keys+(leaf*n2w stride+n2w 0))%w)=Some(ValWord(keys+leaf*n2w stride)%w));rewrite(proj1 WORD_ADD_0);reflexivity. }
assert(Mst:mapped st0)by(change(mapped(Yl st0));rewrite F0;exact M).
refine(Yf73 st0 last tab keys nodes ord pos next root leaf b(keys+leaf*n2w stride)%w heap a live tag size stride cap value ret Room Ap ltac:(change(Ynt(Yl st0)tab keys nodes ord pos size stride cap);rewrite F0;exact Lay)ltac:(change(Ydt(Yl st0)tab(n2w 0)next cap stride);rewrite F0;exact Head)Nx Ps Pos1 Small Bsz Hpst Lim Hi Fit Large Low ltac:(change(YqP(Yl st0)nodes(n2w size*n2w 8)%w live tag);rewrite F0;exact O)Live B ltac:(change(Yao(Yl st0)tab 40 nodes);rewrite F0;exact Ns)ltac:(change(Yao(Yl st0)tab 56 root);rewrite F0;exact Rs)Mst _ _ Adr _ Width Lf(B leaf Valid)_ End).
- unfold st0,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact Tl.
- unfold st0,lookup_end,before,Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;exact K.
- unfold st0,lookup_end,before,Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;reflexivity.
- unfold st0,lookup_end,before;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;exact V.
Qed.
End QbAS.
Module QbAT.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QT QN QU Qao Qab.
Open Scope N_scope.
Local Opaque Yi evaluate.
Import QdP.
Import asm.
Import QlW QQ QaR QfC Qqm QJ.
Import alignment.
Import Qbb QU Qao QDs Qa6 QN QT Qnr QQ.
Import Parameters SourceSemantics.
Import QQ Qab.
Import Q2b QnF QaS Qb9s Qdg QDs QlP QT7 Qac QPh.
Import SourceAllocation.
Import QD2 Q37 QbAS.
Theorem Yf75 {F}(s t:state 64 F)(tab okeys onodes oord b a:word 64)ocap size stride value ret:YnC s tab okeys onodes oord ocap size stride ->mapped s ->Ya s(strlit "t")tab ->Ya s(strlit "key")b ->FLOOKUP(locals s)(strlit "value")=Some(Val value) ->evaluate(Yh guestFn_htab_set,s)=(Some(panSem.Return ret),t) ->YaK(w2n a+8)(globals s) ->YPg s tab stride a ->memory t a=memory s a.
Proof.
intros(keys&nodes&ord&pos&next&root&tag&cap&Post&KN&Mapped&Shape&Nc&Ev&C2&Cb&Sb&Bsz&Width&An&Hi&Floor&Place)M T K V Run(hp&Hpg&Low&Up)Clear.
destruct(Yf5Q cap stride Cb Sb)as(Fit&Large).
destruct Post as(O&Head&Lay&Rs).
pose proof Lay as(Dist&KH&Pos0&Wd&Sz&Rk&_).
pose proof Dist as(Rt&Rn&Ro&_).
assert(Room:Y8M tab keys nodes ord stride cap)by(unfold Y8M;lia).
assert(Ap:YGh a tab keys nodes ord stride cap).
{ split;[left;lia|].
destruct Lay as(_&_&_&_&_&_&_&_&Ks&Ns&_&Os).
exact(Clear keys nodes ord cap(proj2 Ks)(proj2 Ns)(proj2 Os)(proj2(Head 80 _(or_intror(or_intror(or_introl eq_refl)))))Cb). }
destruct Shape as[(N1& -> &P0)|(Rr&Np)].
- assert(Empty:Yej s tab)by exact(proj2 Rs).
pose proof(Yf3o s t tab next size stride keys nodes ord pos cap value ret M T V Empty Head ltac:(lia)ltac:(lia)Lay Run)as W.
apply W;destruct Ap as(St&Sk&Sn&So);destruct Room as(R1&R2&R3&R4).
intros[Key|[Int|[Ord|(i&In&E)]]].
+unfold YtY in Sk;assert(Nm:w2n next*stride<=cap*stride)by(apply N.mul_le_mono_r;lia);nia.
+exact(Yf3x a nodes next cap ltac:(lia)R3 Sn Int).
+exact(Yf3y a ord pos cap ltac:(lia)R4 So Ord).
+cbn in In;subst a;apply(Yf3v _ tab i ltac:(lia)R1 St);reflexivity.
- apply(Yf74 s t tab keys nodes ord pos next root b hp a(fun i=>0<w2n i<w2n next)tag size stride cap value ret Room Ap Lay Head Nc ltac:(lia)ltac:(lia)ltac:(change(dimword 64)with 18446744073709551616;lia)Bsz Width Hpg Up Hi Fit Large Low O Rr ltac:(intros i L;cbv beta in L;lia)ltac:(intros i L E;cbv beta in L;subst;change(w2n(n2w 0:word 64))with 0 in L;lia)Rs M T K V Run).
Qed.
Local Abbreviation union_body:= (Yh guestFn_htab_union_into).
Local Abbreviation set_body:= (Yh guestFn_htab_set).
Lemma Yf76 {F}(en u:state 64 F)tab low:mapped en ->Ya en(strlit "dst")tab ->YaK low(globals en) ->reached union_body en set_body u ->YaK low(globals u).
Proof.
intros M Dst Floor Hit.
destruct(YbkW en u tab(proj1 M)Dst Hit)as(c&k&v&Site&_&_&_&_&Eq).
change(YaK low(globals(Yl u)));rewrite Eq.
refine(YbkP en(fun st=>YaK low(globals st)) (proj1 M)_ YIe c Floor Site eq_refl).
intros entry finish rv At Set_ R.
exact(Y4z entry finish set_body _ low ltac:(vm_compute;reflexivity) (path_mapped _ _ _ _ M At)R Set_(or_intror(ex_intro _ rv eq_refl))).
Qed.
Import QaP.
Lemma Yf77 {F}(en:state 64 F)tab keys nodes ord cap size stride(P:footprint):mapped en ->Ya en(strlit "dst")tab ->YnC en tab keys nodes ord cap size stride -> (forall a,P a ->YaK(w2n a+8)(globals en)) -> (forall u,reached union_body en set_body u ->forall a,P a ->YPg u tab stride a) ->Yf6r en tab stride P.
Proof.
intros M Dst Ready Floor Arrays u key val Hit T K V a A.
pose proof(Arrays u Hit a A)as Clear;split;[exact Clear|intros _ z rv Run].
exact(Yf75 u z tab keys nodes ord key a cap size stride(Word val)rv(Yf6q en u tab keys nodes ord cap size stride M Dst Ready Hit) (path_mapped _ _ _ _ M Hit)T K V Run(Yf76 en u tab _ M Dst(Floor a A)Hit)Clear).
Qed.
End QbAT.
Module QbAU.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QT QN QU Qao Qab.
Open Scope N_scope.
Local Opaque Yi evaluate.
Import QdP QZ.
Import asm.
Import QlW QQ QaR QfC Qqm QJ.
Import alignment.
Import Qad Qbb QU Qao QZ QDs Qa6 QN QT Qnr QQ.
Import Parameters SourceSemantics.
Import QQ Qab.
Import Q7P Q2b QaS QDs QlP QT7 Qac QCC QPh.
Import SourceAllocation.
Import QD2 Q37 QbAT.
Lemma Yf78 {F}(s:state 64 F)tab keys nodes ord pos next root size stride cap live tag a:Yf4x s tab keys nodes ord pos next root size stride cap live tag ->cap<dimword 64 ->YtY a keys((cap+1)*stride) /\YtY a nodes((cap+1)*32) /\YtY a ord((cap+1)*8) ->YPg s tab stride a.
Proof.
intros(_&Head& (_&_&_&_&_&_&_&_&Ks&Ns&_&Os) &_)Small Apart k n o c K N O C Limit.
rewrite(proj2 Ks)in K;rewrite(proj2 Ns)in N;rewrite(proj2 Os)in O.
rewrite(proj2(Head 80(n2w cap)ltac:(auto)))in C.
injection K as<-;injection N as<-;injection O as<-;injection C as Eq.
rewrite !N.mod_small in Eq by(change(dimword 64)with 18446744073709551616 in*;lia).
now subst c.
Qed.
Theorem Yf79 {F}(s t:state 64 F)(tab okeys onodes oord b a:word 64)ocap size stride value ret:YnC s tab okeys onodes oord ocap size stride ->mapped s ->Ya s(strlit "t")tab ->Ya s(strlit "key")b ->FLOOKUP(locals s)(strlit "value")=Some(Val value) ->evaluate(Yh guestFn_htab_set,s)=(Some(panSem.Return ret),t) ->YaK(w2n a+8)(globals s) ->YPg s tab stride a ->YPg t tab stride a.
Proof.
intros(keys&nodes&ord&pos&next&root&tag&cap&Post&KN&Mapped&Shape&Nc&Ev&C2&Cb&Sb&Bsz&Width&An&Hi&Floor&Place)M T K V Run(base&Base&Low&_)Clear.
destruct(Yf5Q cap stride Cb Sb)as(Fit&Large).
assert(Small:cap<dimword 64)by(change(dimword 64)with 18446744073709551616;lia).
assert(Apart:YtY a keys((cap+1)*stride) /\YtY a nodes((cap+1)*32) /\YtY a ord((cap+1)*8)).
{ destruct Post as(_&Head& (_&_&_&_&_&_&_&_&Ks&Ns&_&Os) &_).
exact(Clear keys nodes ord cap(proj2 Ks)(proj2 Ns)(proj2 Os)(proj2(Head 80 _(or_intror(or_intror(or_introl eq_refl)))))Cb). }
destruct(N.lt_ge_cases(w2n next)cap)as[Lt|Ge].
- destruct(Yf55 s t tab keys nodes ord pos next root b tag size stride cap value ret Post KN Mapped Shape Lt Ev Small Bsz Width M T K V Run)as(Dt& (pos' &next' &root' &tag' &Post' &KN' &Mapped' &Shape' &Nc' &Ev' &_&_&_)).
exact(Yf78 t tab keys nodes ord pos' next' root' size stride cap _ _ a Post' Small Apart).
- assert(Eq:w2n next=cap)by lia.
destruct Shape as[(N1&_&_)|(Rr&Np)];[lia|].
destruct Post as(O&Head&Lay&Rs).
destruct Floor as(hp&Hpg&Lo&Up).
assert(PlaceX:(w2n Yy<=w2n nodes/\w2n nodes+(cap+1)*32<=dimword 64) \/w2n nodes+(cap+1)*32<=w2n hp).
{ destruct Place as[(_&_&_&_&P1&P2)|(_&_&NO& (hp2&Hpg2&L2&_))];[left;exact(conj P1 P2)|right].
rewrite Hpg in Hpg2;injection Hpg2 as<-;lia. }
assert(Small2:2*cap<dimword 64)by(change(dimword 64)with 18446744073709551616;lia).
destruct(Yf5L s t tab keys nodes ord pos next root b hp(fun i=>0<w2n i<w2n next)tag size stride cap value ret Lay Head KN Mapped Eq ltac:(lia)ltac:(lia)Small2 Bsz Width Hpg Lo Up Hi An PlaceX Fit Large ltac:(intros i L;exact L)O Rr Rs M T K V Run)as(Dt& [Same|(bit&root' &ns&os&hp' &Bb&Rr' &Arr&Post')]).
+exact(Yf78 t tab keys nodes ord pos next root size stride cap _ _ a Same Small Apart).
+destruct Arr as(_&_&_&B1&B2&_).
rewrite Hpg in Base;injection Base as<-.
apply(Yf78 t tab hp ns os _ _ root' size stride(2*cap)_ _ a Post' Small2).
unfold YtY;repeat split;left;lia.
Qed.
Local Abbreviation union_body:= (Yh guestFn_htab_union_into).
Local Abbreviation set_body:= (Yh guestFn_htab_set).
Theorem Yf7A {F}(en u:state 64 F)tab keys nodes ord cap size stride a:mapped en ->Ya en(strlit "dst")tab ->YnC en tab keys nodes ord cap size stride ->YaK(w2n a+8)(globals en) ->YPg en tab stride a ->reached union_body en set_body u ->YPg u tab stride a.
Proof.
intros M Dst Ready Floor Init Hit.
destruct(YbkW en u tab(proj1 M)Dst Hit)as(c&k&v&Site&_&_&_&_&Eq).
change(YPg(Yl u)tab stride a);rewrite Eq.
refine(YbkP en(fun st=>YPg st tab stride a) (proj1 M)_ YIe c Init Site eq_refl).
intros entry finish rv At Set_ R.
destruct(YbkW en entry tab(proj1 M)Dst At)as(caller&key&val&_&T&K&V&_).
exact(Yf79 entry finish tab keys nodes ord key a cap size stride(Word val)rv(Yf6q en entry tab keys nodes ord cap size stride M Dst Ready At) (path_mapped _ _ _ _ M At)T K V Set_(Yf76 en entry tab _ M Dst Floor At)R).
Qed.
Lemma Yf7B {F}(en:state 64 F)tab keys nodes ord cap size stride parent a:YnC en tab keys nodes ord cap size stride ->YsN tab keys nodes ord parent stride cap ->w2n a+8<=scratchStart -> (forall ns,Yj en tab 40=panSem.Word ns ->w2n ns<scratchStart ->YPg en tab stride a) ->YPg en tab stride a.
Proof.
intros(k&n&o&pos&next&root&tag&c&Post&_&_&_&_&_&_&Cb&_&_&_&_&_&_&Place) (Lo&ON&NK&KT&TP)Low Heap.
destruct Place as[(-> & -> & -> & -> &_)|(_&_&NO& (hp&_&End&Hi))].
- apply(Yf78 en tab keys nodes ord pos next root size stride cap _ _ a Post ltac:(change(dimword 64)with 18446744073709551616;lia)).
unfold YtY;repeat split;left;lia.
- destruct Post as(_&_& (_&_&_&_&_&_&_&_&_&Ns&_) &_).
apply(Heap n(proj2 Ns));change(w2n hp<=scratchStart)in Hi;lia.
Qed.
End QbAU.
Module Q4O.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics.
Import asm.
Import panLang.
Import QT QN QU Qa1 Qax QpZ Qgv.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QRK QZ Qam.
Import Parameters.
Import QCC QaH QaM Qa6 QhS.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics.
Import asm.
Import panLang.
Import QN QU Qa1 QjM Qax Qgv QaH.
Import alignment.
Import QpZ QPh QjM.
Lemma Yf7C {F} name expr tail(s t:state 64 F)fp sp ret:code s=Yi ->FLOOKUP(globals s)YBv=Some(ValWord fp) ->FLOOKUP(globals s)scratch_key=Some(ValWord sp) ->w2n fp<=w2n sp ->Yav3 expr=true ->evaluate(DecCall name One(strlit "scratch_alloc") [expr]tail,s)=(Some(panSem.Return ret),t) ->exists(u last:state 64 F)ptr bytes,eval s expr=Some(ValWord bytes) /\ locals u=locals s|+ (name,ValWord ptr) /\ memory u=memory s/\ code u=Yi/\ globals u=globals s|+ (scratch_key,ValWord ptr) /\ w2n fp<=w2n ptr/\ w2n ptr+w2n bytes<=w2n sp/\ aligned 3 ptr=true/\ memory t=memory last/\ globals t=globals last/\ evaluate(tail,u)=(Some(panSem.Return ret),last).
Proof.
intros C Fp Sp Order Arg E.
destruct(Ybd _ _ _ _ _ _ _ _ E)as(vs&pc&ls&sh&rv&z&last&A&L&Alloc&Run& ->).
cbn[extra.OPT_MMAP]in A;destruct(eval s expr)as[v|]eqn:V in A;try discriminate A;injection A as<-.
destruct(Yav4 _ _ _ Arg V)as[bytes ->];unfold lookup_code in L;rewrite C,YzO in L;destruct(_&&_)%bool in L;[injection L as<- <- <-|discriminate L].
pose proof(evaluate_code_invariant _ _ _ _ Alloc)as Cz.
apply(Yy4 bytes _ _ _)in Alloc;[|exact C|reflexivity].
destruct Alloc as(p&low&S0&F0&Low&Room& -> &Mem&Gl).
change(FLOOKUP(globals s)scratch_key=Some(ValWord p))in S0;rewrite Sp in S0;injection S0 as<-.
change(FLOOKUP(globals s)YBv=Some(ValWord low))in F0;rewrite Fp in F0;injection F0 as<-.
lazymatch type of Run with evaluate(_,?st)=_=>exists st,last,(YqK bytes sp),bytes end.
repeat split;try assumption;try reflexivity;[exact(eq_trans Cz C)|apply Room,Order|].
unfold YqK;change(n2w 0-n2w 8:word 64)%w with((UINT_MAXw:word 64)<<3)%w;rewrite<-align_bitwise_and;apply aligned_align.
Qed.
Local Lemma effect_of_field {F}(s u:state 64 F)tab off rhs val:Ya s(strlit "t")tab ->eval s rhs=Some(ValWord val) ->evaluate(Store(increment(strlit "t")(n2w off))rhs,s)=(None,u) ->forall i,i<88 ->off<88 ->Yj u tab i=if N.eq_dec i off then panSem.Word val else Yj s tab i.
Proof.
intros T V E i Small Off;destruct(YbS _ _ _ _ _ _(Ybh _ _ _ _ T)V E)as(_&New&Rest).
destruct(N.eq_dec i off)as[->|Ne];[exact New|apply Rest;intro Eq;apply Ydy in Eq;[lia|change(dimword 64)with 18446744073709551616;lia|change(dimword 64)with 18446744073709551616;lia]].
Qed.
Local Ltac resolve_local:=unfold Ya in*;cbn[eval extra.OPT_MMAP];repeat first[progress rewrite FLOOKUP_UPDATE|match goal with H:locals ?a=_|-context[locals ?a]=>rewrite H end|match goal with H:FLOOKUP _ _=Some _|-context[FLOOKUP _ _]=>rewrite H end];reflexivity.
Local Ltac resolve_global:=repeat first[progress rewrite FLOOKUP_UPDATE|match goal with H:globals ?a=_|-context[globals ?a]=>rewrite H end|match goal with H:FLOOKUP _ _=Some _|-context[FLOOKUP _ _]=>rewrite H end];reflexivity.
Local Ltac record_field tab offset value run previous_code next tail new_code effect:=let put:=fresh "put" in let loc:=fresh "locals_after_store" in let gl:=fresh "globals_after_store" in destruct(YcY _ _ _ _ _ _ run)as(next&put&tail);lazymatch type of put with evaluate(Store _ ?rhs,?st)=_=>pose proof(effect_of_field st next tab offset rhs value ltac:(resolve_local)ltac:(resolve_local)put)as effect end;destruct(Ybl _ _ _ _ put)as(loc&gl);pose proof(eq_trans(evaluate_code_invariant _ _ _ _ put)previous_code)as new_code.
Theorem Yf7D {F}(s t:state 64 F)tab fp parent ret:code s=Yi ->scratchStart<=w2n fp ->w2n fp<=w2n tab ->w2n tab+88<=w2n parent ->FLOOKUP(globals s)YBv=Some(ValWord fp) ->FLOOKUP(globals s)scratch_key=Some(ValWord tab) ->Ya s(strlit "t")tab ->Ya s(strlit "key_len")(n2w 20) ->Ya s(strlit "stride")(n2w 24) ->Ya s(strlit "cap")(n2w 4) ->Ya s(strlit "ncap")(n2w 4) ->evaluate(QRK.table_fields,s)=(Some(panSem.Return ret),t) ->exists keys nodes ord,ret=ValWord tab/\YsN tab keys nodes ord parent 24 4/\aligned 3 nodes=true/\ (forall i w,List.In(i,w)(Y47 keys nodes ord) ->Yj t tab i=panSem.Word w) /\ FLOOKUP(globals t)scratch_key=Some(ValWord ord) /\w2n fp<=w2n ord.
Proof.
intros Code Floor Order Roof Fp Sp T KL Str Cap Ncap Run;cbv[QRK.table_fields Yavy Yh guestFn_htab_new_scratch body]in Run.
record_field tab 0(n2w 20:word 64)Run Code s0 R0 C0 Field0.
record_field tab 8(n2w 24:word 64)R0 C0 s1 R1 C1 Field1.
record_field tab 16(n2w 4:word 64)R1 C1 s2 R2 C2 Field2.
record_field tab 24(n2w 0:word 64)R2 C2 s3 R3 C3 Field3.
lazymatch type of R3 with evaluate(DecCall ?key One _[?e] ?tail,_)=_=>destruct(Yf7C key e tail s3 t fp tab ret C3 ltac:(resolve_global)ltac:(resolve_global)ltac:(lia)eq_refl R3)as(s4&last4&keys&bytes4&Value4&Loc4&Mem4&C4&Gl4&Low4&Span4&Al4&Back4&Gb4&R4);assert(E4:eval s3 e=Some(ValWord(n2w 120)))by resolve_local end.
rewrite E4 in Value4;injection Value4 as<-;change(w2n keys+120<=w2n tab)in Span4.
assert(Field4:forall i,Yj s4 tab i=Yj s3 tab i)by(unfold Yj;now rewrite Mem4).
record_field tab 32(keys)R4 C4 s5 R5 C5 Field5.
lazymatch type of R5 with evaluate(DecCall ?key One _[?e] ?tail,_)=_=>destruct(Yf7C key e tail s5 last4 fp keys ret C5 ltac:(resolve_global)ltac:(resolve_global)ltac:(lia)eq_refl R5)as(s6&last6&nodes&bytes6&Value6&Loc6&Mem6&C6&Gl6&Low6&Span6&Al6&Back6&Gb6&R6);assert(E6:eval s5 e=Some(ValWord(n2w 160)))by resolve_local end.
rewrite E6 in Value6;injection Value6 as<-;change(w2n nodes+160<=w2n keys)in Span6.
assert(Field6:forall i,Yj s6 tab i=Yj s5 tab i)by(unfold Yj;now rewrite Mem6).
record_field tab 40(nodes)R6 C6 s7 R7 C7 Field7.
lazymatch type of R7 with evaluate(DecCall ?key One _[?e] ?tail,_)=_=>destruct(Yf7C key e tail s7 last6 fp nodes ret C7 ltac:(resolve_global)ltac:(resolve_global)ltac:(lia)eq_refl R7)as(s8&last8&ord&bytes8&Value8&Loc8&Mem8&C8&Gl8&Low8&Span8&Al8&Back8&Gb8&R8);assert(E8:eval s7 e=Some(ValWord(n2w 40)))by resolve_local end.
rewrite E8 in Value8;injection Value8 as<-;change(w2n ord+40<=w2n nodes)in Span8.
assert(Field8:forall i,Yj s8 tab i=Yj s7 tab i)by(unfold Yj;now rewrite Mem8).
record_field tab 48(ord)R8 C8 s9 R9 C9 Field9.
record_field tab 56(n2w 0:word 64)R9 C9 s10 R10 C10 Field10.
record_field tab 64(n2w 1:word 64)R10 C10 s11 R11 C11 Field11.
record_field tab 72(n2w 0:word 64)R11 C11 s12 R12 C12 Field12.
record_field tab 80(n2w 4:word 64)R12 C12 s13 R13 C13 Field13.
assert(LastT:Ya s13(strlit "t")tab)by resolve_local.
rewrite evaluate_eqn in R13;cbn[evaluate_body eval]in R13;rewrite LastT in R13;destruct(_<=?_)in R13;[injection R13 as<- <-|discriminate R13].
exists keys,nodes,ord;split;[reflexivity|split;[unfold YsN;change((4+1)*8)with 40;change((4+1)*32)with 160;change((4+1)*24)with 120;lia|split;[exact Al6|]]].
split;[|split;[rewrite Gb4,Gb6,Gb8;change(FLOOKUP(globals s13)scratch_key=Some(ValWord ord));resolve_global|lia]].
intros i w In;unfold Yj;rewrite Back4,Back6,Back8;change(Yj s13 tab i=panSem.Word w).
assert(Small:i<88).
{ clear - In;unfold Y47 in In;repeat destruct In as[In|In]; [..|contradiction];injection In as<- <-;reflexivity. }
rewrite(Field13 i Small eq_refl),(Field12 i Small eq_refl),(Field11 i Small eq_refl), (Field10 i Small eq_refl),(Field9 i Small eq_refl),(Field8 i),(Field7 i Small eq_refl), (Field6 i),(Field5 i Small eq_refl),(Field4 i),(Field3 i Small eq_refl), (Field2 i Small eq_refl),(Field1 i Small eq_refl),(Field0 i Small eq_refl).
clear - In;unfold Y47 in In;repeat destruct In as[In|In]; [..|contradiction];injection In as<- <-;reflexivity.
Qed.
Theorem Yf7E {F}(s t:state 64 F)fp sp ret:code s=Yi ->scratchStart<=w2n fp ->w2n fp<=w2n sp ->FLOOKUP(globals s)YBv=Some(ValWord fp) ->FLOOKUP(globals s)scratch_key=Some(ValWord sp) ->Ya s(strlit "key_len")(n2w 20) ->Ya s(strlit "cap")(n2w 4) ->evaluate(Yh guestFn_htab_new_scratch,s)=(Some(panSem.Return ret),t) ->exists tab keys nodes ord,ret=ValWord tab/\aligned 3 tab=true/\aligned 3 nodes=true/\YsN tab keys nodes ord sp 24 4/\ (forall i w,List.In(i,w)(Y47 keys nodes ord) ->Yj t tab i=panSem.Word w) /\ FLOOKUP(globals t)scratch_key=Some(ValWord ord) /\w2n fp<=w2n ord.
Proof.
intros C Floor Order Fp Sp Key Cap Run.
destruct(Yf7C(strlit "t")(panLang.Const(n2w 88))Yavy s t fp sp ret C Fp Sp Order eq_refl Run)as(entry&last&tab&bytes&Val&L&_&Ce&G&Low&Ext&At&Mt&Gt&Tail).
injection Val as<-;change(w2n tab+88<=w2n sp)in Ext.
destruct(returned_decl _ _ _ _ _ _ _ Tail)as(stride&u&Str&T& ->).
assert(Str24:stride=ValWord(n2w 24)).
{ cbn[eval extra.OPT_MMAP]in Str;rewrite L,FLOOKUP_UPDATE,Key in Str;injection Str as<-;vm_compute;reflexivity. }
subst stride;destruct(returned_decl _ _ _ _ _ _ _ T)as(cap&z&Value&Guard& ->).
cbn[eval set_var set_locals locals]in Value;rewrite FLOOKUP_UPDATE,L,FLOOKUP_UPDATE,Cap in Value;injection Value as<-.
lazymatch type of Guard with evaluate(_,?en)=_=>set(st:=en)in Guard end.
assert(Ncap:Ya st(strlit "ncap")(n2w 4))by reflexivity.
rewrite evaluate_eqn in Guard;cbn[evaluate_body]in Guard;rewrite fix_clock_evaluate,(evaluate_eqn(If _ _ _))in Guard.
cbn[evaluate_body eval]in Guard;rewrite Ncap in Guard;cbn[ValWord word_cmp]in Guard.
change(negb(bool_decide((n2w 0:word 64)=n2w 0)))with false in Guard;rewrite(evaluate_eqn panLang.Skip)in Guard;cbn[evaluate_body]in Guard.
assert(Tb:Ya st(strlit "t")tab/\Ya st(strlit "key_len")(n2w 20) /\Ya st(strlit "stride")(n2w 24) /\Ya st(strlit "cap")(n2w 4)).
{ unfold st,Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE,L,!FLOOKUP_UPDATE;auto. }
destruct Tb as(Tb&K&S&P).
destruct(Yf7D st z tab fp sp ret Ce Floor Low Ext ltac:(change(FLOOKUP(globals entry)YBv=Some(ValWord fp));rewrite G,FLOOKUP_UPDATE;exact Fp)ltac:(change(FLOOKUP(globals entry)scratch_key=Some(ValWord tab));rewrite G,FLOOKUP_UPDATE;reflexivity)Tb K S P Ncap Guard)as(keys&nodes&ord& -> &Layout&An&Fields&Cur&Fo).
exists tab,keys,nodes,ord;split;[reflexivity|split;[exact At|split;[exact An|split;[exact Layout|split;[intros i w In;unfold Yj;rewrite Mt;exact(Fields i w In)|split;[rewrite Gt;exact Cur|exact Fo]]]]]].
Qed.
Theorem Yf7F {F}(s t:state 64 F)fp sp ret:code s=Yi ->scratchStart<=w2n fp ->w2n fp<=w2n sp ->FLOOKUP(globals s)YBv=Some(ValWord fp) ->FLOOKUP(globals s)scratch_key=Some(ValWord sp) ->Ya s(strlit "key_len")(n2w 20) ->Ya s(strlit "cap")(n2w 4) ->evaluate(Yh guestFn_htab_new_scratch,s)=(Some(panSem.Return ret),t) ->exists tab keys nodes ord,ret=ValWord tab/\aligned 3 tab=true/\aligned 3 nodes=true/\YsN tab keys nodes ord sp 24 4/\ (forall i w,List.In(i,w)(Y47 keys nodes ord) ->Yj t tab i=panSem.Word w).
Proof.
intros C Floor Order Fp Sp Key Cap Run.
destruct(Yf7E s t fp sp ret C Floor Order Fp Sp Key Cap Run)as(tab&keys&nodes&ord&Ret&At&An&Layout&Fields&_).
exists tab,keys,nodes,ord;exact(conj Ret(conj At(conj An(conj Layout Fields)))).
Qed.
End Q4O.
Module Q48.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics.
Import asm.
Import panLang.
Import QT QN QU Qa1 Qax QpZ Qgv.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QRK Qb9x QZ.
Theorem Yf7G {F} (s t:state 64 F)fp sp keylen cap ret:code s=Yi ->Ya s(strlit "key_len")keylen ->Ya s(strlit "cap")cap ->FLOOKUP(globals s)YBv=Some(ValWord fp) ->FLOOKUP(globals s)scratch_key=Some(ValWord sp) ->w2n fp<=w2n sp ->evaluate(Yh guestFn_htab_new_scratch,s)=(Some(panSem.Return ret),t) ->exists tab,ret=ValWord tab/\Yj t tab 24=panSem.Word(n2w 0).
Proof.
intros C Key Cap Fp Sp Ord E.
destruct(Yav5(strlit "t")(panLang.Const(n2w 88))Yavy s t fp sp ret C Fp Sp Ord eq_refl E)as(entry&last&base&bytes&Vbytes&L&M&Cu&Gu&Low&Ext&Mt&Gt&Tail).
injection Vbytes as<-.
assert(A:Yav2 entry(globals s)fp base)by exact(conj Gu(conj Fp Low)).
assert(Room:w2n base+88<=dimword 64)by(change(w2n base+88<=w2n sp)in Ext;pose proof(w2n_lt sp);lia).
unfold Yj;rewrite Mt.
destruct(returned_decl _ _ _ _ _ _ _ Tail)as(v&u&V&T& ->).
destruct(Yx1 _ _ _ _ V)as(stride& ->).
destruct(returned_decl _ _ _ _ _ _ _ T)as(v&z&Vc&Guard& ->).
cbn[eval set_var set_locals locals]in Vc;rewrite FLOOKUP_UPDATE,L,FLOOKUP_UPDATE,Cap in Vc;injection Vc as<-.
lazymatch type of Guard with evaluate(_,?st)=_=>set(before:=st)in Guard end.
assert(Ncap:Ya before(strlit "ncap")cap)by(unfold before,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity).
rewrite evaluate_eqn in Guard;cbn[evaluate_body]in Guard;rewrite fix_clock_evaluate,(evaluate_eqn(If _ _ _))in Guard.
cbn[evaluate_body eval]in Guard;rewrite Ncap in Guard;cbn[ValWord]in Guard.
assert(Fields:exists(st:state 64 F),code st=code entry/\ globals st=globals entry/\ memory st=memory entry/\ Ya st(strlit "t")base/\ Yzs table_names st/\ evaluate(table_fields,st)=(Some(panSem.Return ret),z)).
{ lazymatch type of Guard with context[if negb ?b then _ else _]=>destruct(negb b)in Guard end.
- rewrite(evaluate_eqn(Assign _ _ _))in Guard;cbn[evaluate_body eval]in Guard.
lazymatch type of Guard with context[is_valid_value ?x ?y ?z ?w]=>destruct(is_valid_value x y z w)in Guard end;try discriminate Guard.
lazymatch type of Guard with evaluate(_,?st)=_=>exists st end.
repeat split;try reflexivity;try exact Guard.
+unfold before,Ya;cbn[set_kvar set_var set_locals locals];rewrite !FLOOKUP_UPDATE,L,FLOOKUP_UPDATE;reflexivity.
+intros key In;cbn[table_names List.map List.In]in In;repeat destruct In as[<-|In];try contradiction;unfold before;cbn[set_kvar set_var set_locals locals];rewrite !FLOOKUP_UPDATE,?L,?FLOOKUP_UPDATE;eexists;first[reflexivity|exact Key|exact Cap].
- rewrite(evaluate_eqn panLang.Skip)in Guard.
exists before;repeat split;try reflexivity;try exact Guard.
+unfold before,Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE,L,FLOOKUP_UPDATE;reflexivity.
+intros key In;cbn[table_names List.map List.In]in In;repeat destruct In as[<-|In];try contradiction;unfold before;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE,?L,?FLOOKUP_UPDATE;eexists;first[reflexivity|exact Key|exact Cap]. }
destruct Fields as(st&Cst&Gst&Mst&Base&Scalars&Done).
assert(Ast:Yav2 st(globals s)fp base)by(unfold Yav2;rewrite Gst;exact A).
pose proof(Yav8 _ _ _ _ Yavz st z _ _ _ _ _(eq_trans Cst Cu)Ast Base Scalars Room Done)as(Ret&_).
exists base;split;[exact Ret|].
assert(Cursors:Yf45 st fp base).
{ unfold Yf45;rewrite Gst,Gu,!FLOOKUP_UPDATE;auto. }
exact(Yf4B st z base fp base ret(eq_trans Cst Cu)Cursors Base Scalars ltac:(discriminate)Done).
Qed.
End Q48.
Module Q1i.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QT QN QU QZ Q2w Qax QVU QaH QaM Qam QQ Qa6 Qao Qaa.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QRK Q48 Q3C QbL Qcc Q0W QcP ProtectedGlobal Qa2 Qab.
Import QPh QCC.
Import Parameters.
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
Import Qp5 Qax Qam QaH QaM Qa6 QlW.
Import QZ Qaa QjF QfC.
Import alignment.
Import Qao QGW Qcc QcP QbL Qax.
Import Qa2 ProtectedGlobal Q0W QVU.
Import QPh QCC Q4O QD2 QQ.
Definition Yf7H {F}(t:state 64 F)(child:word 64):=exists tab fp,scratch_below t fp tab/\w2n tab+88<=w2n child/\ (scratchStart<=w2n fp ->exists keys nodes ord,aligned 3 tab=true/\aligned 3 nodes=true/\YsN tab keys nodes ord child 24 4/\ forall i w,List.In(i,w)(Y47 keys nodes ord) ->Yj t tab i=panSem.Word w) /\ (empty_word t ->Yj t child 136=panSem.Word tab).
Lemma Yf7I {F}:YcNG(@Yf7H F)Ycyv.
Proof.
intros s t child msg ret M(fp&sp&Fp&Sp&Ord)E Msg Room Run.
destruct(Ybd _ _ _ _ _ _ _ _ Run)as(args&b&ls&sh&rv&z&last& [= <-] &Look&Call&Body& ->).
assert(Fn:FLOOKUP Yi(strlit "htab_new_scratch")=Some([(strlit "key_len",One);(strlit "cap",One)],(Yh guestFn_htab_new_scratch,One)))by(vm_compute;reflexivity).
unfold lookup_code in Look;rewrite(proj1 M),Fn in Look;destruct(_&&_)%bool in Look;[injection Look as<- <- <-|discriminate Look].
lazymatch type of Call with evaluate(_,?en)=_=>set(entry:=en)in Call end.
destruct(Yf7G entry z fp sp(n2w 20)(n2w 4)rv(proj1 M)eq_refl eq_refl Fp Sp(proj1 Ord)Call)as(tab& -> &Count).
destruct(Yaw0 entry z fp sp(n2w 20)(n2w 4)(ValWord tab) (proj1 M)eq_refl eq_refl Fp Sp(proj1 Ord)Call)as(base&low& [= <-] &Lo&Hi&Ext&G&_).
destruct(YcY _ _ _ _ _ _ Body)as(u&Put&Tail).
lazymatch type of Put with evaluate(_,?st)=_=>set(pre:=st)in Put end.
assert(Ew:Ya pre(strlit "e")child/\Ya pre(strlit "del")tab/\Ya pre(strlit "msg")msg)by(unfold pre,Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;auto).
destruct Ew as(Ew&Dw&Mw).
destruct(YbS pre u _(Var Local(strlit "del"))_ _(Ybh pre _ child(n2w 136)Ew)Dw Put)as(_&Pub&Other).
destruct(Ybl _ _ _ _ Put)as(L&Gu).
assert(Eu:Ya u(strlit "e")child)by(unfold Ya;rewrite L;exact Ew).
assert(Mu:mapped u)by exact(YI _ _ _ _ Put(YI _ _ _ _ Call M)).
assert(Au:scratch_below u fp tab).
{ exists low;rewrite Gu;change(globals pre)with(globals z);rewrite G,!FLOOKUP_UPDATE;auto. }
assert(Band:w2n tab<=w2n(tab+n2w 24)%w<w2n child+96)by(rewrite Yo by lia;lia).
destruct(Ycyy u last fp tab child(tab+n2w 24)%w ret Mu Au Eu Room Band Tail)as(Last&Kept).
exists tab,fp;split;[exact Last|split;[lia|split]].
- intro Floor;destruct(Yf7F entry z fp sp(ValWord tab) (proj1 M)Floor(proj1 Ord)Fp Sp eq_refl eq_refl Call)as(tab' &keys&nodes&ord& [= <-] &At&An&Layout&Fields).
exists keys,nodes,ord;split;[exact At|split;[exact An|]];split.
+unfold YsN in*;intuition lia.
+intros i w In;pose proof In as Bound;assert(i<=80)by(unfold Y47 in Bound;repeat destruct Bound as[Bound|Bound];try contradiction;injection Bound as<- <-;lia).
change(memory last(tab+n2w i)%w=panSem.Word w).
destruct(Ycyy u last fp tab child(tab+n2w i)%w ret Mu Au Eu Room ltac:(rewrite Yo by lia;lia)Tail)as(_&Keep).
rewrite Keep,Other;[exact(Fields i w In)|intro Eq;apply(f_equal w2n)in Eq;rewrite !Yo in Eq by lia;lia].
- intros(w&End).
assert(Gempty:FLOOKUP(globals last)(strlit "evm_empty")=FLOOKUP(globals u)(strlit "evm_empty")).
{ refine(YbP _ _(YbL _ 1)Ycyw _ u last _(proj1 Mu)Tail);vm_compute;reflexivity. }
change(FLOOKUP(globals last)(strlit "evm_empty")=Some(ValWord w))in End;rewrite Gempty in End.
assert(Ar:scratch_below u fp child)by(destruct Au as(x&X&Y&H);exists x;split;[exact X|split;[exact Y|lia]]).
change(memory last(child+n2w 136)%w=panSem.Word tab).
rewrite(Ycyx u last fp child(child+n2w 136)%w ret Mu Ar(ex_intro _ w End)Eu).
+exact Pub.
+intros k[<-|[]];exists msg;unfold Ya;rewrite L;exact Mw.
+split;[rewrite Yo by lia;lia|reflexivity].
+exact Tail.
Qed.
Theorem Yf7J {F}(s t:state 64 F)msg ret:mapped s ->Ya s(strlit "msg")msg ->evaluate(Yh guestFn_frame_new,s)=(Some(panSem.Return ret),t) ->exists child,ret=ValWord child/\Yek(w2n child)(globals t) /\Yd4 child/\Yf7H t child.
Proof.
apply(YcNI Yf7H).
apply(YcNH _ 4 after_bitmap eq_refl eq_refl).
exact Yf7I.
Qed.
  End Q1i.
Module Q5w.
Import Parameters.
Import Qao.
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
Import QaP QPh.
Definition Yf7K(tab keys nodes ord:word 64):heap_assertion.
Proof.
refine {|cells:=fun a=>exists i w,List.In(i,w)(Y47 keys nodes ord) /\a=(tab+n2w i)%w;holds:=fun m=>forall i w,List.In(i,w)(Y47 keys nodes ord) ->m(tab+n2w i)%w=panSem.Word w|}.
intros m n Same Read i w At;rewrite Same;[exact(Read i w At)|exists i,w;auto].
Defined.
End Q5w.
Module Q5k.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QT QN QU QZ Q2w Qax QVU QaH QaM QpZ Qam QQ Qa6 Qao Qaa QbL Q3C Q4u QSR QRK Qa2 Q0W Qcc.
Open Scope N_scope.
Local Opaque evaluate Yi.
  Definition Yf7L {F}(t:state 64 F)(e:word 64):=exists l data tab,Yj t e 88=panSem.Word l/\Yj t l 0=panSem.Word data/\w2n tab+88<=w2n data/\w2n data<=w2n l/\ (empty_word t ->Yj t e 136=panSem.Word tab).
Theorem Yf7M {F}(s t:state 64 F)fp e msg rv:mapped s ->scratch_below s fp e ->Ya s(strlit "e")e ->Ya s(strlit "msg")msg ->w2n e+280<=dimword 64 ->evaluate(after_bitmap,s)=(Some(panSem.Return rv),t) ->Yf7L t e.
Proof.
intros M(sp&Fp&Sp&Ord&Ceiling)Ev Mg Room Run.
destruct(Ybd _ _ _ _ _ _ _ _ Run)as(args&b&ls&sh&ret&z&last& [= <-] &Look&Call&Body& ->).
assert(Fn:FLOOKUP Yi(strlit "lst_new_scratch")=Some([(strlit "esz",One);(strlit "cap",One)],(Yh guestFn_lst_new_scratch,One)))by(vm_compute;reflexivity).
unfold lookup_code in Look;rewrite(proj1 M),Fn in Look;destruct(_&&_)%bool in Look;[injection Look as<- <- <-|discriminate Look].
lazymatch type of Call with evaluate(_,?en)=_=>destruct(YcN6 en z fp sp ret(proj1 M)eq_refl eq_refl Fp Sp Ord Call)as(l&data& -> &Floor&Buf&Header&Fz&Sz&D&N&Cap)end.
destruct(YcY _ _ _ _ _ _ Body)as(u&Store&Tail).
lazymatch type of Store with evaluate(_,?st)=_=>set(entry:=st)in Store end.
assert(Ptr:Ya entry(strlit "e")e/\Ya entry(strlit "logs")l/\Ya entry(strlit "msg")msg)by(unfold entry,Ya;cbn[locals set_var set_locals];rewrite !FLOOKUP_UPDATE;auto).
destruct Ptr as(Base&Logs&Mge).
destruct(YbS entry u _(Var Local(strlit "logs"))_ _(Ybh entry _ e(n2w 88)Base)Logs Store)as(_&Pub&Other).
destruct(Ybl _ _ _ _ Store)as(Loc&Gl).
assert(Eu:Ya u(strlit "e")e)by(unfold Ya;rewrite Loc;exact Base).
assert(Au:scratch_below u fp data)by(exists data;rewrite Gl;exact(conj Fz(conj Sz(conj Floor(N.le_refl _))))).
assert(Mu:mapped u)by(exact(YI _ _ _ _ Store(YI _ _ _ _ Call M))).
assert(Fr:forall a,w2n data<=w2n a<w2n e+96 ->memory last a=memory u a).
{ intros a Range;exact(proj2(YcND u last fp data e a rv Mu Au Eu Room Range Tail)). }
assert(Fields:forall i,i<=16 ->Yj last l i=Yj z l i).
{ intros i I;unfold Yj;rewrite Fr.
- apply Other;intro Eq;apply(f_equal w2n)in Eq;rewrite !Yo in Eq by lia;lia.
- rewrite Yo by lia;lia. }
  destruct(YcY _ _ _ _ _ _ Tail)as(u1&Put1&Tail1).
destruct(Ybl _ _ _ _ Put1)as(L1&G1).
destruct(YcY _ _ _ _ _ _ Tail1)as(u2&Put2&Tail2).
destruct(Ybl _ _ _ _ Put2)as(L2&G2).
assert(M2:mapped u2)by exact(YI _ _ _ _ Put2(YI _ _ _ _ Put1 Mu)).
assert(Fp2:FLOOKUP(globals u2)YBv=Some(ValWord fp))by(rewrite G2,G1,Gl;exact Fz).
assert(Sp2:FLOOKUP(globals u2)scratch_key=Some(ValWord data))by(rewrite G2,G1,Gl;exact Sz).
assert(E2:Ya u2(strlit "e")e)by(unfold Ya;rewrite L2,L1;exact Eu).
assert(Mg2:Ya u2(strlit "msg")msg)by(unfold Ya;rewrite L2,L1,Loc;exact Mge).
change(evaluate(Ycyv,u2)=(Some(panSem.Return rv),last))in Tail2.
destruct(Ybd _ _ _ _ _ _ _ _ Tail2)as(args2&b2&ls2&sh2&rv2&z2&last2& [= <-] &Look2&Call2&Body2&Elast).
assert(Fn2:FLOOKUP Yi(strlit "htab_new_scratch")=Some([(strlit "key_len",One);(strlit "cap",One)],(Yh guestFn_htab_new_scratch,One)))by(vm_compute;reflexivity).
unfold lookup_code in Look2;rewrite(proj1 M2),Fn2 in Look2;destruct(_&&_)%bool in Look2;[injection Look2 as<- <- <-|discriminate Look2].
lazymatch type of Call2 with evaluate(_,?en)=_=>set(entry2:=en)in Call2 end.
destruct(Yaw0 entry2 z2 fp data(n2w 20)(n2w 4)rv2(proj1 M2)eq_refl eq_refl Fp2 Sp2 Floor Call2)as(tab&low& -> &Lo&Hi&Ext&G&_).
destruct(YcY _ _ _ _ _ _ Body2)as(u3&Put3&Tail3).
lazymatch type of Put3 with evaluate(_,?st)=_=>set(pre:=st)in Put3 end.
assert(Ew:Ya pre(strlit "e")e/\Ya pre(strlit "del")tab/\Ya pre(strlit "msg")msg)by(unfold pre,Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;auto).
destruct Ew as(Ew&Dw&Mw).
destruct(YbS pre u3 _(Var Local(strlit "del"))_ _(Ybh pre _ e(n2w 136)Ew)Dw Put3)as(_&Pub3&_).
destruct(Ybl _ _ _ _ Put3)as(L3&G3).
assert(E3:Ya u3(strlit "e")e)by(unfold Ya;rewrite L3;exact Ew).
assert(M3:mapped u3)by exact(YI _ _ _ _ Put3(YI _ _ _ _ Call2 M2)).
assert(A3:scratch_below u3 fp e).
{ exists low;rewrite G3;change(globals pre)with(globals z2);rewrite G,!FLOOKUP_UPDATE;split;[exact Fp2|split;[reflexivity|lia]]. }
change(Yf7L last e).
exists l,data,tab;split;[|split;[|split;[lia|split;[lia|]]]].
- unfold Yj;rewrite Fr;[exact Pub|rewrite Yo by lia;lia].
- rewrite Fields by lia;exact D.
- intros(w&End).
assert(Gempty:FLOOKUP(globals last2)(strlit "evm_empty")=FLOOKUP(globals u3)(strlit "evm_empty")).
{ refine(YbP _ _(YbL _ 1)Ycyw _ u3 last2 _(proj1 M3)Tail3);vm_compute;reflexivity. }
subst last.
change(FLOOKUP(globals last2)(strlit "evm_empty")=Some(ValWord w))in End;rewrite Gempty in End.
change(memory last2(e+n2w 136)%w=panSem.Word tab).
rewrite(Ycyx u3 last2 fp e(e+n2w 136)%w rv M3 A3(ex_intro _ w End)E3).
+exact Pub3.
+intros k[<-|[]];exists msg;unfold Ya;rewrite L3;exact Mw.
+split;[rewrite Yo by lia;lia|reflexivity].
+exact Tail3.
Qed.
Lemma Yf7N {F}:YcNG(fun(t:state 64 F)e=>Yf7L t e)after_bitmap.
Proof.
intros s t child msg ret M(fp&sp&Fp&Sp&Ord)E Msg Room Run.
exact(Yf7M s t fp child msg ret M(ex_intro _ sp(conj Fp(conj Sp Ord)))E Msg Room Run).
Qed.
  Theorem Yf7O {F}(s t:state 64 F)msg ret:mapped s ->Ya s(strlit "msg")msg ->evaluate(Yh guestFn_frame_new,s)=(Some(panSem.Return ret),t) ->exists child,ret=ValWord child/\Yd4 child/\Yf7L t child.
Proof.
intros M Msg Run.
destruct(YcNI(fun(x:state 64 F)e=>Yf7L x e)s t msg ret Yf7N M Msg Run)as(child& -> &_&Cells&P).
exists child;split;[reflexivity|split;[exact Cells|exact P]].
Qed.
  Definition Yf7P {F}(s:state 64 F)(parent:word 64):=exists l data tab,Yj s parent 88=panSem.Word l/\Yj s l 0=panSem.Word data/\Yj s parent 136=panSem.Word tab/\w2n tab+88<=w2n data.
End Q5k.
Module QH4.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QT QN Qao Qab.
Open Scope N_scope.
Local Opaque Yi evaluate.
Import QdP QZ.
Import asm.
Import QlW QeU QaR QfC Qqm QJ.
Import alignment.
Import Qbb Qao QZ Qa6 Qaa QN QT Qnr QeU.
Import Parameters SourceSemantics.
Import QaZ.
Import Qab.
Import Q2b QaS QPh.
Import SourceAllocation.
Import QD2.
Definition YSc {F}(s:state 64 F)(tab a:word 64):= (w2n tab<=w2n a/\w2n a<w2n tab+88) \/exists nodes cap,cap<134217728/\Yj s tab 40=panSem.Word nodes/\Yj s tab 80=panSem.Word(n2w cap) /\w2n nodes<=w2n a/\w2n a<w2n nodes+(cap+1)*32.
  Theorem YWn {F}(s t:state 64 F)(tab okeys onodes oord:word 64)ocap size stride:YnC s tab okeys onodes oord ocap size stride ->memaddrs t=memaddrs s -> (forall low,YaK low(globals s) ->YaK low(globals t)) -> (forall a,YSc s tab a ->memory t a=memory s a) ->YnC t tab okeys onodes oord ocap size stride.
Proof.
intros(keys&nodes&ord&pos&next&root&tag&cap& (O&Head&Lay&Rs) &KN&Mapped&Shape&Nc&Ev&C2&Cb&Sb&Bsz&Width&An&Hi&Floor&Place)Dom Mono Keep.
pose proof Lay as(Dist&_&_&_&_&_&_&_&_& (D40&V40) &_).
pose proof Dist as(Rt&Rn&_).
assert(V80:Yj s tab 80=panSem.Word(n2w cap))by exact(proj2(Head 80 _(or_intror(or_intror(or_introl eq_refl))))).
assert(Hd:forall off,off<88 ->memory t(tab+n2w off)%w=memory s(tab+n2w off)%w).
{ intros off Oo;apply Keep;left;rewrite Yo by lia;lia. }
assert(Nd:forall j k,w2n j<=cap ->k<32 ->memory t(YbZ nodes j(n2w k))=memory s(YbZ nodes j(n2w k))).
{ intros j k Bj Kb;apply Keep;right;exists nodes,cap;split;[exact Cb|];split;[exact V40|split;[exact V80|]].
rewrite(Yr4 nodes j(n2w k)cap Rn Bj);[|rewrite w2n_n2w,N.mod_small;[exact Kb|change(k<18446744073709551616);lia]].
rewrite w2n_n2w,N.mod_small by(change(k<18446744073709551616);lia);lia. }
assert(Bd:forall i:word 64,0<w2n i<w2n next ->w2n i<=cap)by(intros i L;lia).
exists keys,nodes,ord,pos,next,root,tag,cap.
split;[split;[|split;[|split]]|].
- apply(Yf4q s t);[exact Dom| |exact O].
intros j k Lj K;apply Nd;[exact(Bd j Lj)|lia].
- apply(header_transfer s t);[exact Dom|intros off In;apply Hd;cbn in In;lia|exact Head].
- apply(Yf4u s t);[exact Dom|intros off In;apply Hd;cbn in In;lia|exact Lay].
- split;[rewrite Dom;exact(proj1 Rs)|unfold Yj;rewrite Hd by lia;exact(proj2 Rs)].
- split;[exact KN|split;[intros i k Bi In;rewrite Dom;exact(Mapped i k Bi In)|]].
repeat(split;[eassumption|]).
split;[exact(Mono _ Floor)|].
destruct Place as[Orig|(Sk&KE&NO&Fo)];[left;exact Orig|right;exact(conj Sk(conj KE(conj NO(Mono _ Fo))))].
Qed.
End QH4.
Module Q5B.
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
Import Qp5 Qa1 Qax Qa6 QlW.
Import QZ Qaa QjF QfC.
Import alignment.
Import Qao Qc1 QGW Qcc QbL Qax.
Import Qa2 ProtectedGlobal Q3f.
Import QPh QCC Q4O QD2 QaS QQ.
Import SourceSemantics Parameters.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QT QN QU QZ Qax QQ Qa6 Qao Qaa.
Import QbL Qcc ProtectedGlobal Qa2 Qab.
Import QPh QCC.
Import Parameters.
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
Import Qp5 Qa1 Qax Qa6 QlW.
Import QZ Qaa QjF QfC.
Import alignment.
Import Qao Qc1 QQ QGW Qcc QbL Qax.
Import Qa2 ProtectedGlobal Q3f.
Import QPh QCC Q1i QD2.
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
Import QyQ QZ QN QT QU.
Import FrameIterationWork Qer.
Import Qc1 Qvv Qa6 Qa3 Qa5 QJ.
Import Qa2 ProtectedGlobal.
Import QQ QbL Qaa Qab QaI.
Import SourceSemantics.
Import Qc1 Qcc QaP QbL QPh QaS Qnr Q1i Q5k QH4 QD2 QCC.
Open Scope N_scope.
Local Opaque Yi evaluate.
  Definition Yf7Q {F}(s:state 64 F)(p:word 64):=exists l data tab keys nodes ord cap size stride,Yj s p 88=panSem.Word l/\Yj s l 0=panSem.Word data/\Yj s p 136=panSem.Word tab/\ (scratchStart<=w2n data ->w2n tab+88<=w2n data) /\ YnC s tab keys nodes ord cap size stride/\YsN tab keys nodes ord p stride cap.
  Definition Yf7R {F}(s:state 64 F)(p a:word 64):=a=(p+n2w 88)%w \/a=(p+n2w 136)%w \/(exists l,Yj s p 88=panSem.Word l/\a=(l+n2w 0)%w) \/ (exists tab,Yj s p 136=panSem.Word tab/\YSc s tab a).
Theorem packet_frame {F}(s t:state 64 F)p:Yf7Q s p ->memaddrs t=memaddrs s -> (forall low,YaK low(globals s) ->YaK low(globals t)) -> (forall a,Yf7R s p a ->memory t a=memory s a) ->Yf7Q t p.
Proof.
intros(l&data&tab&keys&nodes&ord&cap&size&stride&P88&L0&P136&Ord&Ready&Order)Dom Mono Keep.
exists l,data,tab,keys,nodes,ord,cap,size,stride.
split;[unfold Yj;rewrite Keep by(left;reflexivity);exact P88|].
split;[unfold Yj;rewrite Keep by(right;right;left;exists l;split;[exact P88|reflexivity]);exact L0|].
split;[unfold Yj;rewrite Keep by(right;left;reflexivity);exact P136|].
split;[exact Ord|split;[|exact Order]].
apply(YWn s t tab keys nodes ord cap size stride Ready Dom Mono).
intros a A;apply Keep;right;right;right;exists tab;exact(conj P136 A).
Qed.
  Theorem Yf7S {F} (s t:state 64 F)parent kind msg ret:mapped s ->FLOOKUP(globals s) (strlit "ev")=Some(ValWord parent) ->Yq0 s ->Ya s(strlit "kind")kind ->Ya s(strlit "msg")msg ->evaluate(Yh guestFn_frame_open,s)=(Some(panSem.Return ret),t) ->empty_word t ->exists child,ret=ValWord child/\Yd4 child/\Yf7P t child.
Proof.
intros Map Ev Cont K Msg E Empty.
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
destruct(Yf7J entry u msg val Map eq_refl New)as(child& -> &Arena&Cells&tab&fp& (sp&Fp&Sp&Ord) &Head&Fresh&Pub).
destruct(Yf7O entry u msg(ValWord child)Map eq_refl New)as(c&Eq&_& (l&data&tab' &P88&L0&Ord' &Dl&P136)).
injection Eq as<-.
lazymatch type of Tail with evaluate(_,?st)=_=>set(v:=st)in Tail end.
assert(Ch:Ya v(strlit "child")child)by(unfold v,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity).
pose proof(Y0h _ _ checked_open_return v z child ret Ch Tail)as Result.
rewrite Result in Ret;injection Ret as<-.
assert(Cv:code v=Yi)by exact(eq_trans(evaluate_code_invariant _ _ _ _ New) (proj1 Map)).
assert(Post:(exists ptr,FLOOKUP(globals z) (strlit "cur_cont")=Some(ValWord ptr) /\ w2n ptr+104<=w2n tab) /\ (forall a,w2n tab<=w2n a ->memory z a=memory u a)).
{ apply(YcNK v z tab child parent kind msg ret Cv(ex_intro _ fp(ex_intro _ sp(conj Fp(conj Sp Ord)))) (YaXa _ _ _ _(Cont:Yq0 entry)New));try exact Ch;try exact Tail;unfold v,Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;assumption||reflexivity. }
destruct Post as(_&Keep).
destruct Empty as(w&End).
assert(G:FLOOKUP(globals z)(strlit "evm_empty")=FLOOKUP(globals v)(strlit "evm_empty")).
{ refine(YbP _ _(YbL _ 4)YaMg _ v z _ Cv Tail);vm_compute;reflexivity. }
change(FLOOKUP(globals z)(strlit "evm_empty")=Some(ValWord w))in End;rewrite G in End.
assert(Eu:empty_word u)by(exists w;exact End).
pose proof(Pub Eu)as T1;pose proof(P136 Eu)as T2;rewrite T1 in T2;injection T2 as<-.
pose proof(proj1 Cells)as Room.
assert(Lo:w2n tab<=w2n child)by lia.
exists child;split;[exact Result|split;[exact Cells|]].
exists l,data,tab;split;[|split;[|split;[|lia]]].
- change(memory z(child+n2w 88)%w=panSem.Word l);rewrite Keep;[exact P88|rewrite Yo by lia;lia].
- change(memory z(l+n2w 0)%w=panSem.Word data);rewrite Keep;[exact L0|rewrite Yo by(pose proof(w2n_lt l);lia);lia].
- change(memory z(child+n2w 136)%w=panSem.Word tab);rewrite Keep;[exact T1|rewrite Yo by lia;lia].
Qed.
Local Transparent Yi.
    End Q5B.
Module QXV.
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
Import QT QN QdP.
Import asm.
Import panLang.
Open Scope N_scope.
Import Qp5 Qa6 QlW.
Local Opaque evaluate.
Import QjF QfC.
Import alignment.
Local Opaque Yi.
Import Qao.
Import Qr6 QEN Qsu QJ Qcw Qab QP5.
Import FrameIterationWork.
Import Qzs.
Import QaP QRs QUA Q85 QBW QD2.
  Definition YJV {F}(s:state 64 F)parent bs pl rows n bo arr tx log builder msg fence first:=forall(x:state 64 F),memory x=memory s ->forall hp old fresh warm,YYf x bs pl rows n bo arr tx log builder msg fence first hp old fresh warm ->Yje x parent(Yf6F bs tx msg((old++fresh)++warm)parent).
Lemma YVC {F}(s u:state 64 F)parent bs pl rows n bo arr tx log builder msg fence first:memory u=memory s ->YJV s parent bs pl rows n bo arr tx log builder msg fence first ->YJV u parent bs pl rows n bo arr tx log builder msg fence first.
Proof. intros Mu Own x Mx;exact(Own x(eq_trans Mx Mu)). Qed.
End QXV.
Module QbAV.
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
Import QT QN QQ QdP.
Import asm.
Import panLang.
Open Scope N_scope.
Import Qp5 Qa6 QlW.
Local Opaque evaluate.
Import QjF QfC.
Import alignment.
Local Opaque Yi.
Import Qao.
Import Qr6 QEN Qsu QJ Qcw Qab QP5.
Import FrameIterationWork.
Import Qzs Ql8.
Import QaP QRs QUA QD2 QaS QbAG.
Lemma Yf7T {F}(s en:state 64 F)bs pl rows n bo arr tx log builder msg fence first hp old fresh warm:mapped s ->YYf s bs pl rows n bo arr tx log builder msg fence first hp old fresh warm ->reached Ydl s(Yh guestFn_htab_union_into)en ->YaK(w2n hp)(globals en).
Proof.
intros M((Ptr&_&Limit&_) &_)Visit.
exact(Yf6C s en _ hp M Ptr Limit Visit(proj1(proj2(proj2 collection_observers)))).
Qed.
End QbAV.
Module Q8Z.
Import Base Classical.
Import words.
Import finite_map.
Import list.
Import extra.
Import string.
Import mlstring.
Import asm.
Import panLang.
Import panSem.
Import Ast.
Import QN QT QJ Qaf Qaq Qav QcB QaV QsH QU QbJ Qab Qbv.
Open Scope N_scope.
Import Qam Ql8 Qcl Qag QaG.
Local Abbreviation root:=Ydl.
Local Abbreviation union:= (Yh guestFn_htab_union_into).
Definition Yf7U:=Call(Some(None,None)) (strlit "htab_union_into") [Ybb(strlit "ev")136;YlK 136].
Definition named_union(f:funname) :=bool_decide(f=strlit "htab_union_into").
Definition union_header(p:prog 64) :=match p with|Dec a One(panLang.Load One(Op Add[Var Local b;_])) (Dec i One _ _) =>bool_decide(a=strlit "cap" /\ b=strlit "src" /\ i=strlit "i") |_=>false end.
Definition Yf7V(p:prog 64) :=match p with|Call _ f _|DecCall _ _ f _ _=>named_union f|_=>false end.
Definition Yf7W(p:prog 64) :=match p with|Call _ f(panLang.Load One(Op Add[Var Global k;_])::_) =>named_union f&&bool_decide(k=strlit "ev") |_=>false end.
Definition Yf7X f:=Ynd f&&negb(bool_decide(f=strlit "merge_tx_into_block" \/f=strlit "incorporate_tx_into_block" \/f=strlit "process_withdrawals")).
Example deletion_checks:forallb(Yrh union_header named_union) (functions guestAst)=true/\ forallb(YaG(Yij union_header(fun _=>false)) (fun _=>true)) (functions guestAst)=true/\ forallb(YaG(fun p=>Yf7V p&&negb(Yf7W p))Yf7X) (functions guestAst)=true/\ YeI Yf7W root=[Yf7U] /\ keeps_key(strlit "ev")Ynd root=true/\ FLOOKUP Yi(strlit "htab_union_into")=Some([(strlit "dst",One);(strlit "src",One)],(union,One)).
Proof. vm_compute;repeat split;reflexivity. Qed.
Local Opaque Yi evaluate.
Theorem Yf7Y {F}(start en:state 64 F)parent dst:code start=Yi ->YE start parent ->reached root start union en ->Ya en(strlit "dst")dst ->exists caller,reached root start Yf7U caller/\ memory en=memory caller/\ memaddrs caller(parent+n2w 136)%w/\ dst=Y8(memory caller)parent 136.
Proof.
intros Code Ev R D. destruct deletion_checks as(Decl&Parents&Closed&Sites&Check&Fn).
destruct(Ygd union_header(fun _=>false)named_union Decl Parents root start en union Code eq_refl eq_refl R eq_refl)as(site&caller&At&Edge& [Bad|(f&args&ls&rt&Name&Here&Enter& ->)]).
{ discriminate Bad. }
unfold named_union in Name;apply bool_decide_spec in Name;subst f.
assert(Mark:Yf7V site=true).
{ destruct site;cbn[YN]in Here;try contradiction;destruct Here as[->_];reflexivity. }
pose proof(YaS _ _ Closed root start site caller Code eq_refl At)as No.
cbn beta in No;rewrite Mark in No;cbn in No;apply Bool.negb_false_iff in No.
pose proof(Yc3 _ _ _ _ _ Code At No)as Found.
rewrite Sites in Found;destruct Found as[<-|[]].
pose proof(eq_trans(proj2(Yaj _ _(proj1 active_writer_table)_ _ _ _ Code Check At))Ev)as E.
destruct Here as[_ ArgsEq];subst args. destruct Enter as(vals&Args&Lookup&_).
cbn[extra.OPT_MMAP]in Args.
destruct(eval caller(Ybb(strlit "ev")136))as[tab|]eqn:T;[|discriminate].
destruct(eval caller(YlK 136))as[src|]eqn:S;[|discriminate].
injection Args as<-.
unfold Ybb in T;cbn[eval]in T;rewrite(YdJ caller _ parent 136 E)in T.
cbn[mem_load mem_load_f ValWord is_wf_shape]in T.
destruct(classical_dec _)as[Dom|];[|discriminate T].
rewrite(loaded_word(memory caller)(parent+n2w 136)%w)in T;injection T as<-.
unfold lookup_code in Lookup;rewrite(YJ _ _ Code _ _ At),Fn in Lookup.
destruct(_&&_)%bool in Lookup;[injection Lookup as<- <-|discriminate].
exists caller;split;[exact At|split;[reflexivity|split;[exact Dom|]]].
unfold Ya in D;cbn[locals set_locals]in D.
change(Some(ValWord(Y8(memory caller)parent 136))=Some(ValWord dst))in D.
now injection D.
Qed.
End Q8Z.
Module QbAW.
Import Base Classical.
Import words.
Import finite_map.
Import list.
Import extra.
Import string.
Import mlstring.
Import asm.
Import panLang.
Import panSem.
Import Ast.
Import QN QT QJ Qav QcB QaV QsH QbJ Qab.
Open Scope N_scope.
Import Qam Ql8 Q8Z QmX.
Local Abbreviation root:=Ydl.
Definition Yf7Z:=Store(YfK(strlit "ev")96) (Op Add[Ybb(strlit "ev")96;YlK 96]).
Definition Yf7a:=Seq Yf7U(panLang.Return(Const(n2w 0))).
Definition Yf7b(p:prog 64):=match p with|Seq(Store _ _) (Seq c _) |Seq c(panLang.Return _) =>Yf7W c|_=>Yf7W p end.
Example deletion_tail_checks:forallb(Yrh Yf7b(fun _=>false)) (functions guestAst)=true/\ forallb(YaG(Yij Yf7b(Yjr Yf7b)) (fun _=>true)) (functions guestAst)=true/\ YeI(Yjr Yf7b)root=[Seq Yo0 Yvg;Yvg;Yf7a].
Proof. vm_compute;repeat split;reflexivity. Qed.
Local Opaque evaluate Yi.
Lemma Yf7c {F}(start s:state 64 F)p:code start=Yi ->reached root start p s ->Yf7b p=true ->exists q u,reached root start q u/\child_run q u p s/\ (q=Seq Yo0 Yvg \/q=Yvg \/q=Yf7a).
Proof.
intros Code R Part. destruct deletion_tail_checks as(Decl&Parents&Sites).
destruct(Ygd Yf7b(Yjr Yf7b) (fun _=>false)Decl Parents root start s p Code eq_refl eq_refl R Part)as(q&u&At&Edge& [Mark|(f&args&ls&rt&Bad&_)]).
2:discriminate Bad.
pose proof(Yc3 _ _ _ _ _ Code At Mark)as Found.
rewrite Sites in Found;exists q,u;split;[exact At|split;[exact Edge|]].
destruct Found as[<-|[<-|[<-|[]]]];auto.
Qed.
Theorem Yf7d {F}(start caller:state 64 F):code start=Yi ->reached root start Yf7U caller ->exists s mid,reached root start(Seq Yo0 Yvg)s/\ evaluate(Yo0,s)=(None,mid) /\evaluate(Yf7Z,mid)=(None,caller).
Proof.
intros C R.
assert(E:reached root start Yf7a caller).
{ destruct(Yf7c start caller _ C R eq_refl)as(q&u&A&Edge& [->|[->| ->]]);inversion Edge;subst;assumption. }
assert(T:exists mid,reached root start Yvg mid/\evaluate(Yf7Z,mid)=(None,caller)).
{ destruct(Yf7c start caller _ C E eq_refl)as(q&u&A&Edge& [->|[->| ->]]);inversion Edge;subst;exists u;split;assumption. }
destruct T as(mid&Tail&Store).
destruct(Yf7c start mid _ C Tail eq_refl)as(q&u&A&Edge& [->|[->| ->]]);inversion Edge;subst;exists u,mid;split;[exact A|split;assumption].
Qed.
End QbAW.
Module QbAX.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import QN QT QJ QQ QaT Qae Qad Qab QU Qaa QZ.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import Qh8 Qhl.
Import lemmas.
Import panLang.
Import Qag.
Import Parameters.
Import alignment.
Import QaX.
Local Abbreviation code_row:=(Build_record_table 40 52 56 8).
Import Qfl QPP Qaj Qaf Qac QbJ.
Local Abbreviation getcode:=(Yh guestFn_get_code).
Import QQv Qmc Qbb QaYY QTy QDg Qha Qau Qa7 Q8w QtX QgN QTf Qbh Q7n QakI Qakj Qbs QaG QaP Qakm Qao Qaz5 QUA QaMf Ql8 Q84 Qad QPp QbAF QQI Qvs.
Import QBW QbAG QmX QbD QdM Qaj QlN QaMY Qag Qcl ProtectedGlobal.
Import Q0O.
  Theorem Yf7e {F}(s t:state 64 F)parent entry cursor rv(P:footprint):mapped s ->YH parent ->Yn s cursor ->w2n cursor<=w2n Yy -> (forall a,P a ->w2n a+8<=w2n cursor \/scratchStart<=w2n a) ->P(parent+n2w 88)%w ->Yje s parent P ->Ya s(strlit "e")parent ->Ya s(strlit "log")entry ->evaluate(Yh guestFn_log_append,s)=(Some(panSem.Return rv),t) ->Yje t parent P/\forall a,P a ->memory t a=memory s a.
Proof.
intros M Fr H Hi Band PubP(l&data&count&cap&Pub&Words&Floor&Head&Pos&Fit&Top&Sep)E Log Run.
pose proof Fr as(Parent&Roof&_);change(w2n parent+280<=2965299200)in Roof.
assert(Size:16*cap<dimword 64)by(change(dimword 64)with 18446744073709551616;lia).
destruct(Yf69 s t parent entry l data cursor count cap rv M H Hi Floor Pos Fit Top ltac:(change(dimword 64)with 18446744073709551616;lia)Size E Log Pub Words Run)as(Header&Count&End&Stored&Grew).
destruct Words as(Base&N&Cap).
assert(Slot:YcMs s l P).
{ apply(YdU3 s l data cursor count cap P M H Hi Size Fit Base N Cap).
- intros Room a Read[A|A];apply(Sep a Read);[left;exists 8;split;[cbn;auto|exact A]|].
right;rewrite A,word_mul_n2w,Yo by(change(dimword 64)with 18446744073709551616;lia);lia.
- intros ->Span a Read[Hdr|[RL RH]];[apply(Sep a Read);now left|];destruct(Band a Read);change(w2n cursor+16*cap<=scratchStart)in Span;lia. }
pose proof(YcMt s t parent entry l rv P(proj1 M)E Log Pub Slot Run)as Keep.
split;[|exact Keep].
exists l,(if count<?cap then data else cursor),(count+1),(if count<?cap then cap else 2*cap).
split;[unfold Yj;rewrite Keep by exact PubP;exact Pub|split;[exact Header|]].
split;[exact Floor|split;[exact Head|split;[destruct(count<?cap);lia|split;[exact Count|split;[exact End|]]]]].
destruct(count<?cap)eqn:Room;[exact Sep|specialize(Grew eq_refl);change(w2n cursor+16*cap<=scratchStart)in Grew].
intros a Read[Hdr|Range];[apply(Sep a Read);now left|destruct(Band a Read);lia].
Qed.
Theorem Yf7f {F}(start s t:state 64 F)parent hp(P:footprint):mapped start ->YH parent ->YE start parent ->Yn start hp ->w2n hp<=w2n Yy -> (forall a,P a ->w2n a+8<=w2n hp \/scratchStart<=w2n a) ->P(parent+n2w 88)%w ->reached Ydl start Yo0 s ->Yje s parent P ->evaluate(Yo0,s)=(None,t) ->Yje t parent P/\forall a,P a ->memory t a=memory s a.
Proof.
intros M Fr Ev Hp Limit Band Pub At Initial Run.
set(I:=fun u:state 64 F=>Yje u parent P/\forall a,P a ->memory u a=memory s a).
assert(Same:forall x y:state 64 F,Yx y=Yx x ->I x ->I y).
{ intros x y Data(Owned&Keep);pose proof(f_equal fst Data:memory y=memory x)as Mem;split;[exact(Yf6D x y parent P Mem Owned)|now rewrite Mem]. }
refine(YbMj Ydl start I Yaaj YKL Same eq_refl _ s None t At(conj Initial(fun _ _=>eq_refl))Run Logic.I).
unfold YKL,Yaai;cbn[fst snd];apply YbMc.
- apply YbMg;[exact Same|reflexivity|].
intros x body ls rt r z Site(Owned&Keep)Enter Body Flow;pose proof(path_mapped _ _ _ _ M Site)as Mx.
pose proof Enter as(vs&Args&Look&Tick).
assert(Check:keeps_key(strlit "ev")Ynd Ydl=true)by(vm_compute;reflexivity).
pose proof(eq_trans(proj2(Yaj _ _(proj1 active_writer_table)_ _ _ _(proj1 M)Check Site))Ev)as Ex.
lazymatch type of Args with extra.OPT_MMAP _[_;?arg]=_=>cbn[extra.OPT_MMAP]in Args;change(eval x(Var Global(strlit "ev"))=Some(ValWord parent))in Ex;rewrite Ex in Args;destruct(eval x arg)as[log|]eqn:Log in Args;[injection Args as<-|discriminate Args]end.
assert(Fn:FLOOKUP Yi(strlit "log_append")=Some([(strlit "e",One);(strlit "log",One)],(Yh guestFn_log_append,One)))by(vm_compute;reflexivity).
destruct(two_word_entry x(strlit "log_append")(strlit "e")(strlit "log")(Yh guestFn_log_append)_ body ls rt ltac:(discriminate)Fn(proj1 Mx)Enter)as(-> &e&entry&Arg&Lg).
assert(AtBody:reached Ydl start(Yh guestFn_log_append)(set_locals ls(dec_clock x))).
{ eapply reached_child;[exact Site|eapply called_run;exact Enter]. }
destruct(Yf6C start _ _ hp M Hp Limit AtBody(proj1 collection_observers))as(cursor&H&Ord&Hi).
destruct r as[[| | | |rv|tag exn|evt]|];try contradiction Flow.
+unfold lookup_code in Look;rewrite(proj1 Mx),Fn in Look;destruct(_&&_)%bool in Look;[injection Look as<- <-|discriminate Look].
lazymatch type of AtBody with reached _ _ _ ?u=>set(en:=u)in*end.
assert(Earg:Ya en(strlit "e")parent)by(unfold en,Ya;change(FLOOKUP((FEMPTY|+ (strlit "e",ValWord parent)) |+ (strlit "log",log))(strlit "e")=Some(ValWord parent));rewrite !FLOOKUP_UPDATE;reflexivity).
destruct(Yf7e en z parent entry cursor rv P Mx Fr H Hi ltac:(intros a Read;specialize(Band a Read);lia)Pub Owned Earg Lg Body)as(Post&Cells).
split;[exact Post|intros a Read;rewrite(Cells a Read);apply Keep;exact Read].
+change(tag=strlit "EvmErr")in Flow;subst tag;exfalso;destruct Enter as(v&_&Def&_);rewrite(proj1 Mx)in Def.
exact(YnQ 18(strlit "log_append")(proj2(proj2(proj2 repayment_syntax)))v _ _ _ Def(set_locals ls(dec_clock x))z exn(proj1 Mx)Body).
- intros x r z Site Before Step Flow;apply(Same x z);[|exact Before].
refine(@YDy F _ Yx(fun _=>false)_ _ _ x z r(YJ _ _(proj1 M)_ _ Site)Step);try reflexivity;intros f Bad;discriminate Bad.
Qed.
End QbAX.
Module QGI.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import QN QT QJ QaT Qae Qad Qab QZ.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import Qh8 Qhl.
Import lemmas.
Import panLang.
Import Parameters.
Import alignment.
Import QaX.
Local Abbreviation code_row:=(Build_record_table 40 52 56 8).
Import Qfl QPP QbJ.
Local Abbreviation getcode:=(Yh guestFn_get_code).
Import QQv Qmc Qbb QaYY QTy QDg Qha Qau Qa7 Q8w QtX QgN QTf Qbh Q7n QakI Qakj Qbs QaP Qakm Qao Qaz5 QUA Q84 Qad QPp.
Import QBW ProtectedGlobal.
Import Q0O QbAX QH4 QD2 QCC.
Lemma Y7j {F}(s:state 64 F)parent hp tab ok onodes oo oc size stride:Yn s hp ->YnC s tab ok onodes oo oc size stride ->YsN tab ok onodes oo parent stride oc ->forall a,YSc s tab a ->w2n a+8<=w2n hp \/ (scratchStart<=w2n a/\ w2n a<w2n tab+88).
Proof.
intros Hp(keys&nodes&ord&pos&next&root&tag&cap& (O&Head&Lay&Rs) &KN&Mapped&Shape&Nc&Ev&C2&Cb&Sb&Bsz&Width&An&Hi&Floor&Place) (Low&OEnd&NEnd&KEnd&Tab)a[Header|(ns&c&Small&V&C&Range)].
- right;change(w2n Yy)with scratchStart in Hi;lia.
- pose proof Lay as(_&_&_&_&_&_&_&_&_& (_&V40) &_).
assert(V80:Yj s tab 80=panSem.Word(n2w cap))by exact(proj2(Head 80 _(or_intror(or_intror(or_introl eq_refl))))).
rewrite V80 in C;injection C as Eq.
rewrite !N.mod_small in Eq by(change(dimword 64)with 18446744073709551616;lia).
assert(VN:Yj s tab 40=panSem.Word nodes)by exact V40.
rewrite VN in V;injection V as<-;subst c.
destruct Place as[(_& -> &_& -> &L&_)|(_&_&End&h&H&Bound&_)].
+right;change(w2n Yy)with scratchStart in L;lia.
+left;change(FLOOKUP(globals s)(strlit "heap_ptr")=Some(ValWord hp))in Hp.
rewrite Hp in H;injection H as<-;lia.
Qed.
Definition YyM {F}(s:state 64 F)(tab parent:word 64):footprint:=fun a=>a=(parent+n2w 88)%w \/a=(parent+n2w 136)%w \/YSc s tab a.
End QGI.
Module QbAY.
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
Import QT QN QdP.
Import asm.
Import panLang.
Open Scope N_scope.
Import Qp5 Qa6 QlW.
Local Opaque evaluate.
Import QZ QjF QfC.
Import alignment.
Local Opaque Yi.
Import Qao.
Import Qr6 QEN Qsu QJ Qcw Qab QP5.
Import FrameIterationWork.
Import Qzs Ql8 QZ Qbv.
Import QaP QRs Qey QCC QD2 QbAQ Q37 QH4 Q8Z.
Definition parent_deletion_sites {F}(s:state 64 F)bs tx msg items parent:=let dst:=Y8(memory s)parent 136 in forall caller,reached Ydl s Yf7U caller ->memaddrs caller(parent+n2w 136)%w ->memory caller(parent+n2w 136)%w=memory s(parent+n2w 136)%w/\ exists keys nodes ord cap size stride,YnC s dst keys nodes ord cap size stride/\ YsN dst keys nodes ord parent stride cap/\ (forall a,YSc s dst a ->memory caller a=memory s a) /\ (forall ns,Yj s dst 40=panSem.Word ns ->w2n ns<scratchStart ->forall a,YiD bs tx msg items a ->YPg s dst stride a).
End QbAY.
Module Q3E.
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
Import QT QN QQ QdP.
Import asm.
Import panLang.
Open Scope N_scope.
Import Qp5 Qam Qa6 QlW.
Local Opaque evaluate.
Import QsH.
Import QZ Qaa QjF QfC.
Import alignment.
Local Opaque Yi.
Import Qao.
Import Qr6 Qcl QEN Qsu QJ Qcw Qab QP5 QaG.
Import FrameIterationWork.
Import Qaa Qzs Qag Ql8 QZ Qbv.
Import QaP QPw QRs Q85 QBW Qey QCC QD2 QbAQ Q37 QH4 Q8Z QbAW QGI QbAY QmX Qae Qad QbAX.
  Definition Yf7g {F}(s:state 64 F)bs tx msg items parent:=let dst:=Y8(memory s)parent 136 in Yje s parent(YyM s dst parent) /\ (forall entry,reached Ydl s(Seq Yo0 Yvg)entry ->forall a,YBX parent a ->memory entry a=memory s a) /\ exists keys nodes ord cap size stride,YnC s dst keys nodes ord cap size stride/\ YsN dst keys nodes ord parent stride cap/\ (forall ns,Yj s dst 40=panSem.Word ns ->w2n ns<scratchStart ->forall a,YiD bs tx msg items a ->YPg s dst stride a).
Lemma Yf7h {F}(start:state 64 F)parent hp bs tx msg items:mapped start ->YH parent ->YE start parent ->Yn start hp ->w2n hp<=w2n Yy ->Yf7g start bs tx msg items parent ->parent_deletion_sites start bs tx msg items parent.
Proof.
intros M Fr Ev Hp Lim(Own&Pre&keys&nodes&ord&cap&size&stride&R&Order&Arrays);unfold parent_deletion_sites;intros caller Call Dom.
set(dst:=Y8(memory start)parent 136)in*.
set(P:=YyM start dst parent).
destruct(Yf7d start caller(proj1 M)Call)as(entry&mid&At&Loop&Store).
pose proof(Pre entry At)as Before.
pose proof(reached_child _ _ _ _ _ _ At(seq_left_run _ _ _))as AL.
pose proof(reached_child _ _ _ _ _ _ At(seq_right_run _ _ _ _ Loop))as AT.
pose proof Fr as(Parent&Roof&_);change scratchEnd with 2965299200 in Roof.
change(scratchStart<=w2n parent)in Parent.
assert(Off:forall i,i<=232 ->w2n(parent+n2w i)%w=w2n parent+i).
{ intros i B;apply Yo;change(dimword 64)with 18446744073709551616;lia. }
pose proof(Y7j start parent hp dst keys nodes ord cap size stride Hp R Order)as Band.
change(w2n Yy)with scratchStart in Lim.
pose proof Order as(_&_&_&_&Top).
assert(Low:forall a,YSc start dst a ->w2n a<w2n parent).
{ intros a B;destruct(Band a B)as[H|H];lia. }
assert(Owned:Yje entry parent P)by exact(Yf6H start entry parent P Fr Before Own).
assert(Bp:forall a,P a ->w2n a+8<=w2n hp \/scratchStart<=w2n a).
{ intros a[->|[->|B]];[right;rewrite Off by lia;lia|right;rewrite Off by lia;lia|].
destruct(Band a B)as[H|H];[left;exact H|right;exact(proj1 H)]. }
destruct(Yf7f start entry mid parent hp P M Fr Ev Hp ltac:(change(w2n hp<=w2n Yy);exact Lim)Bp ltac:(left;reflexivity)AL Owned Loop)as(_&Keep).
assert(Out:forall a,P a ->YBX parent a).
{ intros a A i I E;cbn in I;assert(Ei:w2n a=w2n parent+i)by(rewrite E,Off by(intuition lia);reflexivity).
destruct A as[->|[->|B]];[rewrite Off in Ei by lia;intuition lia|rewrite Off in Ei by lia;intuition lia|].
pose proof(Low a B);lia. }
destruct deletion_checks as(_&_&_&_&Check&_).
pose proof(eq_trans(proj2(Yaj _ _(proj1 active_writer_table)_ _ _ _(proj1 M)Check AT))Ev)as Emid.
pose proof(YaL7 _ _ _ _ _ _(YdJ mid _ parent 96 Emid)Store)as Cell.
assert(All:forall a,P a ->memory caller a=memory start a).
{ intros a A;rewrite Cell,Keep,Before;try reflexivity;try exact A;try exact(Out a A).
destruct A as[->|[->|B]].
- intro E;apply(f_equal(@w2n 64))in E;rewrite !Off in E by lia;lia.
- intro E;apply(f_equal(@w2n 64))in E;rewrite !Off in E by lia;lia.
- pose proof(Low a B);intro E;rewrite E,Off in H by lia;lia. }
split;[apply All;right;left;reflexivity|].
exists keys,nodes,ord,cap,size,stride;split;[exact R|split;[exact Order|split;[|exact Arrays]]].
intros a A;apply All;now right;right.
Qed.
End Q3E.
Module Qwk.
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
Import QT QdP.
Import asm.
Import panLang.
Import Qp5 Qa6 QlW.
Import QZ Qaa QjF QfC.
Import alignment.
Import Qao QGW.
Import ProtectedGlobal.
Import QPh QCC Q4O QD2 QaS.
Import SourceSemantics Parameters.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QT QZ Qa6 Qao Qaa.
Import ProtectedGlobal Qab.
Import QPh QCC.
Import Parameters.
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
Import QT QdP.
Import asm.
Import panLang.
Import Qp5 Qa6 QlW.
Import QZ Qaa QjF QfC.
Import alignment.
Import Qao QGW.
Import ProtectedGlobal.
Import QPh QCC QD2.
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
Import QyQ QZ QT.
Import FrameIterationWork Qer.
Import Qvv Qa6 Qa3 Qa5 QJ.
Import ProtectedGlobal.
Import Qaa Qab QaI.
Import SourceSemantics.
Import QPh QaS Qnr QH4 QD2 QCC Qbv.
Import Q0O QGI QBW QaP Qf4.
Open Scope N_scope.
Local Opaque evaluate.
  Definition owned_packet {F}(s:state 64 F)(p:word 64):=exists tab keys nodes ord cap size stride,Yj s p 136=panSem.Word tab/\YnC s tab keys nodes ord cap size stride/\ YsN tab keys nodes ord p stride cap/\Yje s p(YyM s tab p).
  Theorem Yf7i {F}(s u:state 64 F)parent:owned_packet s parent ->memory u=memory s ->memaddrs u=memaddrs s -> (forall low,YaK low(globals s) ->YaK low(globals u)) ->let dst:=Y8(memory u)parent 136 in Yje u parent(YyM u dst parent) /\ exists keys nodes ord cap size stride,YnC u dst keys nodes ord cap size stride/\ YsN dst keys nodes ord parent stride cap.
Proof.
intros(tab&keys&nodes&ord&cap&size&stride&P136&R&Order&Own)Mem Dom Mono dst.
assert(Dst:dst=tab)by(unfold dst,Y8;rewrite Mem;change(theWord(Yj s parent 136)=tab);rewrite P136;reflexivity).
rewrite Dst;split.
- assert(Cells:YyM u tab parent=YyM s tab parent)by(unfold YyM,YSc,Yj;rewrite Mem;reflexivity).
rewrite Cells;exact(Yf6D s u parent _ Mem Own).
- exists keys,nodes,ord,cap,size,stride;split;[|exact Order].
apply(YWn s u tab keys nodes ord cap size stride R Dom Mono).
intros a _;rewrite Mem;reflexivity.
Qed.
  Definition Yep {F}(s:state 64 F)(p a:word 64):= (exists tab,Yj s p 136=panSem.Word tab/\YyM s tab p a) \/ (exists l,Yj s p 88=panSem.Word l/\exists i,List.In i[0;8;16] /\a=(l+n2w i)%w).
Lemma Yf7j {F}(s t:state 64 F)tab p:w2n tab+88<=dimword 64 ->(forall a,YSc s tab a ->memory t a=memory s a) ->forall a,YyM t tab p a<->YyM s tab p a.
Proof.
intros Room Keep.
assert(H40:Yj t tab 40=Yj s tab 40)by(unfold Yj;apply Keep;left;rewrite Yo by lia;lia).
assert(H80:Yj t tab 80=Yj s tab 80)by(unfold Yj;apply Keep;left;rewrite Yo by lia;lia).
intros a;unfold YyM,YSc;rewrite H40,H80;tauto.
Qed.
Theorem owned_packet_frame {F}(s t:state 64 F)p:owned_packet s p ->memaddrs t=memaddrs s -> (forall low,YaK low(globals s) ->YaK low(globals t)) -> (forall a,Yep s p a ->memory t a=memory s a) ->owned_packet t p.
Proof.
intros(tab&keys&nodes&ord&cap&size&stride&P136&R&Order& (l&data&count&c&P88& (V0&V8&V16) &Rest))Dom Mono Keep.
pose proof Order as(_&_&_&_&Top).
assert(Room:w2n tab+88<=dimword 64)by(pose proof(w2n_lt p);lia).
assert(Del:forall a,YyM s tab p a ->memory t a=memory s a)by(intros a A;apply Keep;left;exists tab;exact(conj P136 A)).
assert(Bd:forall a,YSc s tab a ->memory t a=memory s a)by(intros a A;apply Del;right;right;exact A).
assert(Hd:forall i,List.In i[0;8;16] ->Yj t l i=Yj s l i)by(intros i I;unfold Yj;apply Keep;right;exists l;split;[exact P88|exists i;split;[exact I|reflexivity]]).
exists tab,keys,nodes,ord,cap,size,stride.
split;[unfold Yj;rewrite Del by(right;left;reflexivity);exact P136|].
split;[exact(YWn s t tab keys nodes ord cap size stride R Dom Mono Bd)|split;[exact Order|]].
exists l,data,count,c;split;[unfold Yj;rewrite Del by(left;reflexivity);exact P88|].
split;[unfold Ye4;rewrite !Hd by(cbn;auto);exact(conj V0(conj V8 V16))|].
destruct Rest as(Sl&Lp&Pos&Fit&Span&Disj).
repeat(split;[assumption|]).
intros x Px Wx;apply(Disj x);[apply(proj1(Yf7j s t tab p Room Bd x));exact Px|exact Wx].
Qed.
End Qwk.
Module QbAZ.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics.
Import asm.
Import panLang.
Import QT QN QU QpZ Qgv.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QZ.
Import Parameters.
Import QCC Qa6 QhS.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics.
Import asm.
Import panLang.
Import QN QU Qgv.
Import alignment.
Import QpZ QPh.
Import Q4O.
Theorem Yf7k {F}(s t:state 64 F)fp sp ret:code s=Yi ->scratchStart<=w2n fp ->w2n fp<=w2n sp ->FLOOKUP(globals s)YBv=Some(ValWord fp) ->FLOOKUP(globals s)scratch_key=Some(ValWord sp) ->Ya s(strlit "key_len")(n2w 20) ->Ya s(strlit "cap")(n2w 4) ->evaluate(Yh guestFn_htab_new_scratch,s)=(Some(panSem.Return ret),t) ->exists tab keys nodes ord,ret=ValWord tab/\aligned 3 tab=true/\aligned 3 nodes=true/\YsN tab keys nodes ord sp 24 4/\ (forall i w,List.In(i,w)(Y47 keys nodes ord) ->Yj t tab i=panSem.Word w) /\ FLOOKUP(globals t)scratch_key=Some(ValWord ord) /\w2n fp<=w2n ord.
Proof. exact(Yf7E s t fp sp ret). Qed.
End QbAZ.
Module Q3F.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QT QN QU QZ Q2w Qax QVU QaH QaM QpZ Qam QQ Qa6 Qao Qaa.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QRK Q48 Q3C QbL Qcc Q0W QcP ProtectedGlobal Qa2 Qab.
Import QPh QCC.
Import Parameters.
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
Import Qp5 Qa1 Qax Qam QaH QaM Qa6 QlW.
Import QZ Qaa QjF QfC.
Import alignment.
Import Qao Qc1 QpZ QGW Qcc QcP QbL Qax.
Import Qa2 ProtectedGlobal Q0W Q3f Qpj QVU.
Import QPh QCC Q4O QD2 QQ QbAZ.
  Definition Yf7l {F}(t:state 64 F)(child:word 64):=exists tab fp,scratch_below t fp tab/\w2n tab+88<=w2n child/\ (scratchStart<=w2n fp ->exists keys nodes ord,aligned 3 tab=true/\aligned 3 nodes=true/\YsN tab keys nodes ord child 24 4/\ (forall i w,List.In(i,w)(Y47 keys nodes ord) ->Yj t tab i=panSem.Word w) /\scratch_below t fp ord) /\ (empty_word t ->Yj t child 136=panSem.Word tab).
Lemma Yf7m {F}:YcNG(@Yf7l F)Ycyv.
Proof.
intros s t child msg ret M(fp&sp&Fp&Sp&Ord)E Msg Room Run.
destruct(Ybd _ _ _ _ _ _ _ _ Run)as(args&b&ls&sh&rv&z&last& [= <-] &Look&Call&Body& ->).
assert(Fn:FLOOKUP Yi(strlit "htab_new_scratch")=Some([(strlit "key_len",One);(strlit "cap",One)],(Yh guestFn_htab_new_scratch,One)))by(vm_compute;reflexivity).
unfold lookup_code in Look;rewrite(proj1 M),Fn in Look;destruct(_&&_)%bool in Look;[injection Look as<- <- <-|discriminate Look].
lazymatch type of Call with evaluate(_,?en)=_=>set(entry:=en)in Call end.
destruct(Yf7G entry z fp sp(n2w 20)(n2w 4)rv(proj1 M)eq_refl eq_refl Fp Sp(proj1 Ord)Call)as(tab& -> &Count).
destruct(Yaw0 entry z fp sp(n2w 20)(n2w 4)(ValWord tab) (proj1 M)eq_refl eq_refl Fp Sp(proj1 Ord)Call)as(base&low& [= <-] &Lo&Hi&Ext&G&_).
destruct(YcY _ _ _ _ _ _ Body)as(u&Put&Tail).
lazymatch type of Put with evaluate(_,?st)=_=>set(pre:=st)in Put end.
assert(Ew:Ya pre(strlit "e")child/\Ya pre(strlit "del")tab/\Ya pre(strlit "msg")msg)by(unfold pre,Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;auto).
destruct Ew as(Ew&Dw&Mw).
destruct(YbS pre u _(Var Local(strlit "del"))_ _(Ybh pre _ child(n2w 136)Ew)Dw Put)as(_&Pub&Other).
destruct(Ybl _ _ _ _ Put)as(L&Gu).
assert(Eu:Ya u(strlit "e")child)by(unfold Ya;rewrite L;exact Ew).
assert(Mu:mapped u)by exact(YI _ _ _ _ Put(YI _ _ _ _ Call M)).
assert(Au:scratch_below u fp tab).
{ exists low;rewrite Gu;change(globals pre)with(globals z);rewrite G,!FLOOKUP_UPDATE;auto. }
assert(Band:w2n tab<=w2n(tab+n2w 24)%w<w2n child+96)by(rewrite Yo by lia;lia).
destruct(Ycyy u last fp tab child(tab+n2w 24)%w ret Mu Au Eu Room Band Tail)as(Last&Kept).
exists tab,fp;split;[exact Last|split;[lia|split]].
- intro Floor;destruct(Yf7k entry z fp sp(ValWord tab) (proj1 M)Floor(proj1 Ord)Fp Sp eq_refl eq_refl Call)as(tab' &keys&nodes&ord& [= <-] &At&An&Layout&Fields&Cur&Fo).
exists keys,nodes,ord;split;[exact At|split;[exact An|]];split;[unfold YsN in*;intuition lia|split].
+intros i w In;pose proof In as Bound;assert(i<=80)by(unfold Y47 in Bound;repeat destruct Bound as[Bound|Bound];try contradiction;injection Bound as<- <-;lia).
change(memory last(tab+n2w i)%w=panSem.Word w).
destruct(Ycyy u last fp tab child(tab+n2w i)%w ret Mu Au Eu Room ltac:(rewrite Yo by lia;lia)Tail)as(_&Keep).
rewrite Keep,Other;[exact(Fields i w In)|intro Eq;apply(f_equal w2n)in Eq;rewrite !Yo in Eq by lia;lia].
+pose proof Layout as(L1&L2&L3&L4&L5);pose proof Ord as(O1&O2);cbn in L2,L3,L4.
assert(Au2:scratch_below u fp ord).
{ exists ord;rewrite Gu;change(globals pre)with(globals z);split;[rewrite G,!FLOOKUP_UPDATE;auto|split;[exact Cur|lia]]. }
destruct(Ycyy u last fp ord child tab ret Mu Au2 Eu Room ltac:(lia)Tail)as(Last2&_).
exact Last2.
- intros(w&End).
assert(Gempty:FLOOKUP(globals last)(strlit "evm_empty")=FLOOKUP(globals u)(strlit "evm_empty")).
{ refine(YbP _ _(YbL _ 1)Ycyw _ u last _(proj1 Mu)Tail);vm_compute;reflexivity. }
change(FLOOKUP(globals last)(strlit "evm_empty")=Some(ValWord w))in End;rewrite Gempty in End.
assert(Ar:scratch_below u fp child)by(destruct Au as(x&X&Y&H);exists x;split;[exact X|split;[exact Y|lia]]).
change(memory last(child+n2w 136)%w=panSem.Word tab).
rewrite(Ycyx u last fp child(child+n2w 136)%w ret Mu Ar(ex_intro _ w End)Eu).
+exact Pub.
+intros k[<-|[]];exists msg;unfold Ya;rewrite L;exact Mw.
+split;[rewrite Yo by lia;lia|reflexivity].
+exact Tail.
Qed.
Theorem Yf7n {F}(s t:state 64 F)msg ret:mapped s ->Ya s(strlit "msg")msg ->evaluate(Yh guestFn_frame_new,s)=(Some(panSem.Return ret),t) ->exists child,ret=ValWord child/\Yek(w2n child)(globals t) /\Yd4 child/\Yf7l t child.
Proof.
apply(YcNI Yf7l).
apply(YcNH _ 4 after_bitmap eq_refl eq_refl).
exact Yf7m.
Qed.
  Theorem Yf7o {F} (s t:state 64 F)parent kind msg ret:mapped s ->FLOOKUP(globals s) (strlit "ev")=Some(ValWord parent) ->Yq0 s ->Ya s(strlit "kind")kind ->Ya s(strlit "msg")msg ->evaluate(Yh guestFn_frame_open,s)=(Some(panSem.Return ret),t) ->exists child rec tab fp,ret=ValWord child/\ FLOOKUP(globals t)(strlit "ev")=Some(ValWord child) /\ FLOOKUP(globals t)(strlit "cur_cont")=Some(ValWord rec) /\ w2n rec+104<=w2n child/\ Yd4 child/\ FLOOKUP(globals t)YBv=Some(ValWord fp) /\w2n tab+88<=w2n child/\(empty_word t ->Yj t child 136=panSem.Word tab) /\ (scratchStart<=w2n fp ->exists keys nodes ord,aligned 3 tab=true/\aligned 3 nodes=true/\YsN tab keys nodes ord child 24 4/\ (forall i w,List.In(i,w)(Y47 keys nodes ord) ->Yj t tab i=panSem.Word w) /\w2n rec+104<=w2n ord).
Proof.
intros Map Ev Cont K Msg E.
destruct(Ybph s t ret(proj1 Map)E)as(_&saved&CurSaved&EndOrder).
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
destruct(Yf7n entry u msg val Map eq_refl New)as(child& -> &Arena&Cells&tab&fp& (sp&Fp&Sp&Ord) &Head&Fresh&Pub).
lazymatch type of Tail with evaluate(_,?st)=_=>set(v:=st)in Tail end.
assert(Ch:Ya v(strlit "child")child)by(unfold v,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity).
pose proof(Y0h _ _ checked_open_return v z child ret Ch Tail)as Result.
rewrite Result in Ret;injection Ret as<-.
assert(Cv:code v=Yi)by exact(eq_trans(evaluate_code_invariant _ _ _ _ New) (proj1 Map)).
assert(Fl:exists fl,(exists sp',FLOOKUP(globals u)YBv=Some(ValWord fp) /\FLOOKUP(globals u)scratch_key=Some(ValWord sp') /\w2n fp<=w2n sp'<=w2n fl) /\ w2n fl<=w2n tab/\(scratchStart<=w2n fp ->exists keys nodes ord,fl=ord/\aligned 3 tab=true/\aligned 3 nodes=true/\YsN tab keys nodes ord child 24 4/\ (forall i w,List.In(i,w)(Y47 keys nodes ord) ->Yj u tab i=panSem.Word w))).
{ destruct(N.le_gt_cases scratchStart(w2n fp))as[Floor|No].
- destruct(Fresh Floor)as(keys&nodes&ord&At&An&Geom&Fields& (sp2&Fp2&Sp2&Ord2)).
exists ord;split;[exists sp2;exact(conj Fp2(conj Sp2 Ord2))|split;[unfold YsN in Geom;cbn in Geom;lia|]].
intros _;exists keys,nodes,ord;auto.
- exists tab;split;[exists sp;exact(conj Fp(conj Sp Ord))|split;[lia|intros H;lia]]. }
destruct Fl as(fl& (sp' &Fpu&Spu&Ordu) &FlTab&FlFresh).
assert(Post:(exists ptr,FLOOKUP(globals z) (strlit "cur_cont")=Some(ValWord ptr) /\ w2n ptr+104<=w2n fl) /\ (forall a,w2n fl<=w2n a ->memory z a=memory u a)).
{ apply(YcNK v z fl child parent kind msg ret Cv(ex_intro _ fp(ex_intro _ sp' (conj Fpu(conj Spu Ordu)))) (YaXa _ _ _ _(Cont:Yq0 entry)New));try exact Ch;try exact Tail;unfold v,Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;assumption||reflexivity. }
destruct Post as((ptr&Cur&Gap) &Keep).
change(FLOOKUP(globals z)(strlit "cur_cont")=Some(ValWord saved))in CurSaved.
rewrite Cur in CurSaved;injection CurSaved as<-.
pose proof(proj1 Cells)as Room.
assert(Gfp:FLOOKUP(globals z)YBv=FLOOKUP(globals v)YBv).
{ refine(YbP _ _(YbL _ 4)YaMg _ v z _ Cv Tail);vm_compute;reflexivity. }
exists child,ptr,tab,fp;split;[exact Result|split;[exact Global|split;[exact Cur|split;[lia|split;[exact Cells|]]]]].
split;[exact(eq_trans Gfp Fp)|split;[exact Head|split]].
- intros(w&End).
assert(G:FLOOKUP(globals z)(strlit "evm_empty")=FLOOKUP(globals v)(strlit "evm_empty")).
{ refine(YbP _ _(YbL _ 4)YaMg _ v z _ Cv Tail);vm_compute;reflexivity. }
change(FLOOKUP(globals z)(strlit "evm_empty")=Some(ValWord w))in End;rewrite G in End.
change(memory z(child+n2w 136)%w=panSem.Word tab);rewrite Keep;[apply Pub;exists w;exact End|rewrite Yo by lia;lia].
- intros Floor;destruct(FlFresh Floor)as(keys&nodes&ord& -> &At&An&Geom&Fields).
exists keys,nodes,ord;split;[exact At|split;[exact An|split;[exact Geom|split;[|exact Gap]]]].
intros i w In;pose proof In as Bound;assert(i<=80)by(unfold Y47 in Bound;repeat destruct Bound as[Bound|Bound];try contradiction;injection Bound as<- <-;lia).
change(memory z(tab+n2w i)%w=panSem.Word w);rewrite Keep;[exact(Fields i w In)|rewrite Yo by lia;lia].
Qed.
End Q3F.
Module QgR.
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
Import Qp5 Qa6 QlW.
Import QZ Qaa Qas QjF QfC.
Import alignment.
Import Qao Qc1 QGW Qcc QbL.
Import ProtectedGlobal.
Import QPh QCC Q4O QD2 QaS QQ.
Import SourceSemantics Parameters.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QT QN QU QZ QQ Qa6 Qao Qaa.
Import QbL Qcc ProtectedGlobal Qab.
Import QPh QCC.
Import Parameters.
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
Import Qp5 Qa6 QlW.
Import QZ Qaa Qas QjF QfC.
Import alignment.
Import Qao Qc1 QQ QGW Qcc QbL.
Import ProtectedGlobal.
Import QPh QCC QD2.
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
Import QyQ QZ QN QT QU.
Import FrameIterationWork Qer.
Import Qc1 Qvv Qa6 Qa3 Qa5 QJ.
Import ProtectedGlobal.
Import QQ QbL Qaa Qab QbK QaI Qba Qaf QG.
Import SourceSemantics.
Import Qah Qc1 Qcc QbL QbK QPh Qas QaS Qnr QH4 QD2 QCC.
Import Q5B QNp QGI QBW QaP Qae.
Import Qwk Q3F.
Open Scope N_scope.
Local Opaque evaluate.
  Definition YCZ {F}(s:state 64 F)(p r:word 64):=exists tab keys nodes ord cap size stride,Yj s p 136=panSem.Word tab/\YnC s tab keys nodes ord cap size stride/\ YsN tab keys nodes ord p stride cap/\Yje s p(YyM s tab p) /\ w2n r+104<=w2n ord/\(forall l,Yj s p 88=panSem.Word l ->w2n tab+88<=w2n l).
Lemma Yf7p {F}(s:state 64 F)p r:YCZ s p r ->owned_packet s p.
Proof. intros(tab&keys&nodes&ord&cap&size&stride&A&B&C&D&_&_);exists tab,keys,nodes,ord,cap,size,stride;auto. Qed.
  Local Transparent Yi.
Theorem Yf7q input ctxt s0 k s t kind msg ret:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->reached QG.entry_call(set_clock k s0)(Yh guestFn_frame_open)s ->Ya s(strlit "kind")kind ->Ya s(strlit "msg")msg ->evaluate(Yh guestFn_frame_open,s)=(Some(panSem.Return ret),t) ->Y7 t ->empty_word t ->exists child rec,ret=ValWord child/\FLOOKUP(globals t)(strlit "cur_cont")=Some(ValWord rec) /\Yd4 child/\ (w2n child<=scratchEnd ->YCZ t child rec).
Proof.
intros D At Kind Msg Run Arena Empty.
assert(Code:code(set_clock k s0)=Yi)by(change(code s0=Yi);exact(evaluate_decls_functions _ _ _ D)).
assert(M:mapped s)by(split;[exact(YJ _ _ Code _ _ At)|rewrite(YbJ _ _ _ _ At);exact(YQ _ _ _ D)]).
assert(Prev:Yq0 s)by(apply(YeQ input ctxt s0 k _ _ _ _ D At);cbn;auto).
destruct(YeQ input ctxt s0 k _ _ _(strlit "ev")D At ltac:(cbn;auto))as(parent&Ev).
destruct(Yf7o s t parent kind msg ret M Ev Prev Kind Msg Run)as(child&rec&tab&f& -> &_&Cur&_&Cells&Key&Ext&Pub&Fresh).
destruct(Yf7S s t parent kind msg(ValWord child)M Ev Prev Kind Msg Run Empty)as(c&Eq&_& (l&data&tab' &L88&L0&L136&Ord)).
injection Eq as<-.
rewrite(Pub Empty)in L136;injection L136 as<-.
destruct(YcNM s t parent kind msg(ValWord child)M Ev Prev Kind Msg Run)as(c&rec' &Eq&_&_&_&_& (l' &data' & (fp' &Below) &D32&L24&G88&G0&G8&G16)).
injection Eq as<-.
rewrite G88 in L88;injection L88 as<-;rewrite G0 in L0;injection L0 as<-.
pose proof Arena as(hp&fp&sp& (Hpg&Fp&Sp) & (Lo&HpHi&Low&_)).
change(FLOOKUP(globals t)(strlit "frame_mem_ptr")=Some(ValWord f))in Key;rewrite Fp in Key;injection Key as<-.
destruct Below as(sp' &Fp' &Sp' &Le);change(FLOOKUP(globals t)(strlit "frame_mem_ptr")=Some(ValWord fp'))in Fp';rewrite Fp in Fp';injection Fp' as<-.
assert(Heap:YaK sourceBase(globals t))by(exists hp;split;[exact Hpg|split;[exact Lo|rewrite YF0,<-YeU7;exact HpHi]]).
assert(Mt:mapped t)by exact(YI _ _ _ _ Run M).
exists child,rec;split;[reflexivity|split;[exact Cur|split;[exact Cells|]]].
intros Hi.
destruct(Fresh Low)as(keys&nodes&ord&Al&An&Order&Fields&Rb).
pose proof(Yf5X t tab keys nodes ord child Mt Order Fields Al An Hi Heap)as R.
pose proof(proj1 Cells)as Room.
pose proof(Y7j t child hp tab keys nodes ord 4 20 24 Hpg R Order)as Band.
exists tab,keys,nodes,ord,4,20,24;split;[exact(Pub Empty)|split;[exact R|split;[exact Order|split;[|split;[exact Rb|]]]]].
2:{ intros l2 L2;rewrite G88 in L2;injection L2 as<-;lia. }
exists l',data',0,4;split;[exact G88|split;[exact(conj G0(conj G8 G16))|]].
split;[lia|split;[exact L24|split;[lia|split;[lia|split;[lia|]]]]].
pose proof Ord as Tab.
intros x Px Wx.
assert(Wl:w2n data'<=w2n x).
{ destruct Wx as[(i&I& ->)|(Wl&_)];[|exact Wl].
destruct I as[<-|[<-|[<-|[]]]];rewrite Yo by lia;lia. }
destruct Px as[->|[->|B]].
- rewrite Yo in Wl by lia;destruct Wx as[(i&I&E)|(_&Wh)].
+apply(f_equal(@w2n 64))in E;destruct I as[<-|[<-|[<-|[]]]];rewrite !Yo in E by lia;lia.
+rewrite Yo in Wh by lia;lia.
- rewrite Yo in Wl by lia;destruct Wx as[(i&I&E)|(_&Wh)].
+apply(f_equal(@w2n 64))in E;destruct I as[<-|[<-|[<-|[]]]];rewrite !Yo in E by lia;lia.
+rewrite Yo in Wh by lia;lia.
- destruct(Band x B)as[H|H];lia.
Qed.
  Lemma Yf7r {F}(s:state 64 F)parent hp tab ok onodes oo oc size stride:Yn s hp ->YnC s tab ok onodes oo oc size stride ->YsN tab ok onodes oo parent stride oc ->forall a,YSc s tab a ->w2n a+8<=w2n hp \/w2n oo<=w2n a.
Proof.
intros Hp(keys&nodes&ord&pos&next&root&tag&cap& (O&Head&Lay&Rs) &KN&Mapped&Shape&Nc&Ev&C2&Cb&Sb&Bsz&Width&An&Hi&Floor&Place) (Low&OEnd&NEnd&KEnd&Tab)a[Header|(ns&c&Small&V&C&Range)].
- right;lia.
- pose proof Lay as(_&_&_&_&_&_&_&_&_& (_&V40) &_).
assert(V80:Yj s tab 80=panSem.Word(n2w cap))by exact(proj2(Head 80 _(or_intror(or_intror(or_introl eq_refl))))).
rewrite V80 in C;injection C as Eq.
rewrite !N.mod_small in Eq by(change(dimword 64)with 18446744073709551616;lia).
assert(VN:Yj s tab 40=panSem.Word nodes)by exact V40.
rewrite VN in V;injection V as<-;subst c.
destruct Place as[(_& -> &_& -> &L&_)|(_&_&End&h&H&Bound&_)].
+right;lia.
+left;change(FLOOKUP(globals s)(strlit "heap_ptr")=Some(ValWord hp))in Hp.
rewrite Hp in H;injection H as<-;lia.
Qed.
Theorem Yf7s {F}(s:state 64 F)p r hp:YCZ s p r ->Yn s hp ->YH p ->forall a,Yep s p a ->w2n a+8<=w2n hp \/w2n r+104<=w2n a.
Proof.
intros(tab&keys&nodes&ord&cap&size&stride&P136&R&Order&Own&Rb&Lh)Hp(Pf&Roof&_)a A.
change scratchEnd with 2965299200 in Roof.
pose proof Order as(O1&O2&O3&O4&O5).
assert(Off:forall i,i<=136 ->w2n(p+n2w i)%w=w2n p+i)by(intros i B;apply Yo;change(dimword 64)with 18446744073709551616;lia).
destruct A as[(t' &T' &D)|(l&L&i&I& ->)].
- rewrite P136 in T';injection T' as<-.
destruct D as[->|[->|B]];[right;rewrite Off by lia;lia|right;rewrite Off by lia;lia|].
destruct(Yf7r s p hp tab keys nodes ord cap size stride Hp R Order a B)as[H|H];[left;exact H|right;lia].
- pose proof(Lh l L)as Tl.
destruct Own as(l' &data&count&c&L' &_&Sl&Lp&_).
rewrite L in L';injection L' as<-.
right;destruct I as[<-|[<-|[<-|[]]]];rewrite Yo by(change(dimword 64)with 18446744073709551616;lia);lia.
Qed.
End QgR.
Module QbAa.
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
Import QT QU QQ QdP.
Import asm.
Import panLang.
Import Qbq Qp5 Qa6 QlW.
Import QZ Qaa QjF QfC.
Import alignment.
Import Qao QGW Qbq.
Import ProtectedGlobal.
Import QPh Q4O QD2 QaS QQ.
Import SourceSemantics Parameters.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QT QU QZ QQ Qa6 Qao Qaa.
Import Qbq ProtectedGlobal Qab.
Import QPh.
Import Parameters.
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
Import QT QU QQ QdP.
Import asm.
Import panLang.
Import Qbq Qp5 Qa6 QlW.
Import QZ Qaa QjF QfC.
Import alignment.
Import Qao QQ QGW Qbq.
Import ProtectedGlobal.
Import QPh QD2.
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
Import QyQ QZ QT QU.
Import FrameIterationWork Qer.
Import Qvv Qa6 Qa3 Qa5 QJ.
Import ProtectedGlobal.
Import QQ Qaa Qab QaI.
Import SourceSemantics.
Import QPh Qnr QD2.
Import QaP.
Import Qwk QgR QbAX Qad Qae QGI QH4 QBW Qbq Qdd QaS Qfz.
Open Scope N_scope.
Local Opaque evaluate.
Definition Yf7t:=map strlit["memcpy";"lst_push"].
Definition Yf7u:=fold_left YqS Yf7t YM4.
Example log_heap_checked:arena_check Yf7u(Yh guestFn_log_append)=true.
Proof. vm_compute;reflexivity. Qed.
Theorem Yf7v {F} low:@Y7g(YaK low)F(Yh guestFn_log_append).
Proof.
refine(Yql _(Ytj low)_ _ _ log_heap_checked).
exact(Ypf YqS(@Yta(YaK low)F) (@YDk(YaK low)(Ytj low)F)Yf7t YM4(YbJD low)).
Qed.
Lemma Yf7w {F}(s:state 64 F)p(P Q:footprint): (forall a,Q a ->P a) ->Yje s p P ->Yje s p Q.
Proof.
intros Sub(l&data&count&cap&A&B&C&D&E&G&H&Disj);exists l,data,count,cap.
repeat(split;[assumption|]);intros x Qx W;exact(Disj x(Sub x Qx)W).
Qed.
  Theorem active_log_packet {F}(s t:state 64 F)ev rec entry cursor rv:YCZ s ev rec ->mapped s ->YH ev ->Yn s cursor ->w2n cursor<=w2n Yy ->Ya s(strlit "e")ev ->Ya s(strlit "log")entry ->evaluate(Yh guestFn_log_append,s)=(Some(panSem.Return rv),t) ->YCZ t ev rec.
Proof.
intros(tab&keys&nodes&ord&cap&size&stride&P136&R&Order&Own&Rb&Lh)M Fr Hp Lim E Log Run.
set(P:=YyM s tab ev).
pose proof Fr as(Pf&Roof&_);change scratchEnd with 2965299200 in Roof;change(scratchStart<=w2n ev)in Pf.
assert(Off:forall i,i<=136 ->w2n(ev+n2w i)%w=w2n ev+i)by(intros i B;apply Yo;change(dimword 64)with 18446744073709551616;lia).
assert(Band:forall a,P a ->w2n a+8<=w2n cursor \/scratchStart<=w2n a).
{ intros a[->|[->|B]];[right;rewrite Off by lia;lia|right;rewrite Off by lia;lia|].
destruct(Y7j s ev cursor tab keys nodes ord cap size stride Hp R Order a B)as[H|H];[left;exact H|right;exact(proj1 H)]. }
destruct(Yf7e s t ev entry cursor rv P M Fr Hp Lim Band ltac:(left;reflexivity)Own E Log Run)as(Own' &Keep).
destruct(evaluate_invariants _ _ _ _ Run)as(Dom&_).
assert(Mono:forall low,YaK low(globals s) ->YaK low(globals t))by(intros low A;exact(Yf7v low s t _ M A Run I)).
assert(Bd:forall a,YSc s tab a ->memory t a=memory s a)by(intros a A;apply Keep;right;right;exact A).
pose proof Order as(_&_&_&_&Top).
assert(Room:w2n tab+88<=dimword 64)by(pose proof(w2n_lt ev);lia).
exists tab,keys,nodes,ord,cap,size,stride.
split;[unfold Yj;rewrite Keep by(right;left;reflexivity);exact P136|].
split;[exact(YWn s t tab keys nodes ord cap size stride R Dom Mono Bd)|split;[exact Order|split;[|split;[exact Rb|]]]].
- apply(Yf7w t ev P);[|exact Own'].
intros a A;exact(proj1(Yf7j s t tab ev Room Bd a)A).
- intros l L;apply Lh;unfold Yj in L|-*;rewrite Keep in L by(left;reflexivity);exact L.
Qed.
End QbAa.
Module QLz.
Import lemmas.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qf4 QRZ QQI Qvs QaP Qae Qad QQ Qaa QaM QaH QZ QT QN Qbc.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi.
Definition YDa {F}(s:state 64 F)l(P:footprint):=exists hp data n cap,Yn s hp/\Ye4 s l data n cap/\0<cap/\n<=cap/\w2n l+24<=w2n data/\ w2n data+8*cap<=w2n hp<=w2n Yy/\forall a,P a ->w2n a+8<=w2n hp/\(w2n a+8<=w2n l \/w2n l+24<=w2n a) /\ (w2n a+8<=w2n data \/w2n data+8*cap<=w2n a).
Theorem Yf7x {F}(s z t:state 64 F)l P key e rv value:mapped s ->YDa s l P ->evaluate(Yh guestFn_lst_push,YMv s l)=(Some(panSem.Return rv),z) ->let writer:=set_var key rv(set_locals(locals s)z)in eval writer e=Some(ValWord value) ->evaluate(Store(Var Local key)e,writer)=(None,t) ->YDa t l P/\forall a,P a ->memory t a=memory s a.
Proof.
intros M(hp&data&n&cap&Heap&Words&Pos&Size&Header& (End&Limit) &Sep)Run.
assert(Fit:16*cap<dimword 64)by(change(w2n Yy)with 2952790016 in Limit;change(dimword 64)with 18446744073709551616;lia).
destruct Words as(B&Len&K).
assert(Protected:YcMs s l P).
{ apply(YdU3 s l data hp n cap P M Heap Limit Fit Size B Len K).
- intros Spare a A[Eq|Eq];destruct(Sep a A)as(_&Head&Buffer);apply(f_equal w2n)in Eq.
+rewrite Yo in Eq by(pose proof(w2n_lt hp);lia);lia.
+rewrite word_mul_n2w,Yo in Eq by(pose proof(w2n_lt hp);lia);lia.
- intros Full Span a A[(off&In&Eq)|(Over&_)];destruct(Sep a A)as(Old&Head&_);[|lia].
destruct In as[<-|[<-|[<-|[]]]];apply(f_equal w2n)in Eq;rewrite Yo in Eq by(pose proof(w2n_lt hp);lia);lia. }
destruct(Protected z rv Run)as(slot&Value&Other).
destruct(Ye8W(YMv s l)z l hp n cap 8 rv M Heap Limit ltac:(lia)Size ltac:(lia)eq_refl eq_refl Len K Run)as(Frontier&Gain).
destruct(YdU4 s z l data hp n cap rv M Heap Limit Fit Size(conj B(conj Len K))Run)as(-> &New&Span).
set(base:=if n<?cap then data else hp)in*;set(capacity:=if n<?cap then cap else 2*cap)in*.
injection Value as<-.
intros writer Val Write.
destruct(YbS writer t(Var Local key)e _ value(YaT _ _ _)Val Write)as(_&_&Keep).
assert(Shape:0<capacity/\n+1<=capacity/\w2n l+24<=w2n base/\w2n base+8*capacity<=w2n(if n<?cap then hp else Yac hp(n2w(8*cap*2)))).
{ unfold base,capacity;destruct(n<?cap)eqn:Test; [apply N.ltb_lt in Test|apply N.ltb_ge in Test];repeat split;lia. }
destruct Shape as(Pos' &Size' &Head' &End').
assert(Index:w2n(base+n2w n*n2w 8)%w=w2n base+n*8)by(rewrite word_mul_n2w,Yo by(pose proof(w2n_lt(if n<?cap then hp else Yac hp(n2w(8*cap*2))));lia);reflexivity).
split.
- exists(if n<?cap then hp else Yac hp(n2w(8*cap*2))),base,(n+1),capacity;split.
+unfold Yn;rewrite(proj2(Ybl _ _ _ _ Write));exact Frontier.
+split.
*destruct New as(B' &N' &K');unfold Ye4,Yj in*.
split;[|split];rewrite Keep;try assumption;intro Clash;apply(f_equal w2n)in Clash;rewrite Index,Yo in Clash by(pose proof(w2n_lt base);lia);lia.
*split;[exact Pos'|split;[exact Size'|split;[exact Head'|split;[lia|]]]].
intros a A;destruct(Sep a A)as(Old&HD&DB);unfold base,capacity;destruct(n<?cap);intuition lia.
- intros a A;destruct(Other a A)as(Away&Before);rewrite(Keep a Away);exact Before.
Qed.
End QLz.
Module QOh.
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
Import QT QU QQ QdP.
Import asm.
Import panLang.
Import Qp5 Qa6 QlW.
Import QZ Qaa QjF QfC.
Import alignment.
Import Qao QGW.
Import ProtectedGlobal.
Import QPh QCC Q4O QD2 QaS QQ.
Import SourceSemantics Parameters.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QT QU QZ QQ Qa6 Qao Qaa.
Import ProtectedGlobal Qab.
Import QPh QCC.
Import Parameters.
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
Import QT QU QQ QdP.
Import asm.
Import panLang.
Import Qp5 Qa6 QlW.
Import QZ Qaa QjF QfC.
Import alignment.
Import Qao QQ QGW.
Import ProtectedGlobal.
Import QPh QCC QD2.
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
Import QyQ QZ QT QU.
Import FrameIterationWork Qer.
Import Qvv Qa6 Qa3 Qa5 QJ.
Import ProtectedGlobal.
Import QQ Qaa Qab QaI.
Import SourceSemantics.
Import QPh QCC.
Import QaP Qf4.
Import Qad Qae QGI QBW QaS Qjc.
Import Q37 QbAU QD2 QDs Qnr.
Open Scope N_scope.
Local Opaque evaluate.
  Definition Yf7y {F}(s:state 64 F)(p tab:word 64)stride:=forall l data c,Yj s p 88=panSem.Word l ->Yj s l 0=panSem.Word data ->Yj s l 16=panSem.Word(n2w c) ->c<dimword 64 -> (scratchStart<=w2n data ->w2n tab+88<=w2n data) /\ (w2n data<scratchStart ->forall i,i<c ->YaK(w2n data+8*i+8)(globals s) /\YPg s tab stride(n2w(w2n data+8*i))).
Lemma Yf7z {F}(s:state 64 F)tab ok on oo oc size stride(a x ns:word 64)c:YnC s tab ok on oo oc size stride ->YPg s tab stride a ->w2n a<=w2n x<w2n a+8 ->c<134217728 ->Yj s tab 40=panSem.Word ns ->Yj s tab 80=panSem.Word(n2w c) ->w2n ns<=w2n x ->w2n x<w2n ns+(c+1)*32 ->False.
Proof.
intros(keys&nodes&ord&pos&next&root&tag&cap& (O&Head&Lay&Rs) &_)Clear Ax Small N40 C80 Lo Hi.
pose proof Lay as(_&_&_&_&_&_&_&_&Ks&_&_&Os).
destruct(Clear keys ns ord c(proj2 Ks)N40(proj2 Os)C80 Small)as(_&Apart&_).
unfold YtY in Apart;lia.
Qed.
Lemma ready_heap {F}(s:state 64 F)tab ok on oo oc size stride:YnC s tab ok on oo oc size stride ->exists hp,Yn s hp/\w2n hp<=w2n Yy.
Proof.
intros(keys&nodes&ord&pos&next&root&tag&cap&_&_&_&_&_&_&_&_&_&_&_&_&_& (hp&H&_&B) &_).
exists hp;split;[exact H|exact B].
Qed.
Theorem Yf80 {F}(s t:state 64 F)ev tab keys nodes ord cap size stride b value ret:Yj s ev 136=panSem.Word tab ->YnC s tab keys nodes ord cap size stride ->YsN tab keys nodes ord ev stride cap ->Yje s ev(YyM s tab ev) ->(forall l,Yj s ev 88=panSem.Word l ->w2n tab+88<=w2n l) ->Yf7y s ev tab stride ->mapped s ->YH ev ->Ya s(strlit "t")tab ->Ya s(strlit "key")b ->FLOOKUP(locals s)(strlit "value")=Some(Val value) ->evaluate(Yh guestFn_htab_set,s)=(Some(panSem.Return ret),t) ->Yj t ev 136=panSem.Word tab/\YnC t tab keys nodes ord cap size stride/\ Yje t ev(YyM t tab ev) /\(forall l,Yj t ev 88=panSem.Word l ->w2n tab+88<=w2n l) /\ Yf7y t ev tab stride.
Proof.
intros P136 R Order Own Lh Clear M Fr T K V Run.
pose proof Fr as(_&Roof&_);change scratchEnd with 2965299200 in Roof.
destruct(Yf5S s t tab keys nodes ord b cap size stride value ret R M T K V Run)as(Rt&Dom).
pose proof Order as(O1&O2&O3&O4&O5).
pose proof(w2n_lt ev)as Evb.
change(w2n Yy)with scratchStart in*.
assert(Keep:forall a,w2n tab+88<=w2n a ->memory t a=memory s a).
{ intros a A;apply(Yf5T s t tab keys nodes ord b a cap size stride value ret R M T K V Run).
- change(w2n Yy)with scratchStart;lia.
- unfold YGh,YtY;repeat split;right;lia. }
assert(Off:forall i,i<=136 ->w2n(ev+n2w i)%w=w2n ev+i)by(intros i B;apply Yo;change(dimword 64)with 18446744073709551616;lia).
assert(K88:Yj t ev 88=Yj s ev 88)by(unfold Yj;apply Keep;rewrite Off by lia;lia).
assert(K136:Yj t ev 136=Yj s ev 136)by(unfold Yj;apply Keep;rewrite Off by lia;lia).
assert(Mono:forall low,YaK low(globals s) ->YaK low(globals t))by(intros low A;exact(YHv low s t _ M A Run I)).
destruct Own as(l&data&count&c&L88& (V0&V8&V16) &Sl&Lp&Pos&Fit&Span&Disj).
pose proof(Lh l L88)as Tl.
assert(KL:forall i,i<=16 ->Yj t l i=Yj s l i)by(intros i I;unfold Yj;apply Keep;rewrite Yo by lia;lia).
assert(ClearT:Yf7y t ev tab stride).
{ intros l' d' c' A88 A0 A16 Cb;rewrite K88 in A88;rewrite L88 in A88;injection A88 as<-.
rewrite KL in A0,A16 by lia.
destruct(Clear l d' c' L88 A0 A16 Cb)as(Sc&Hp);split;[exact Sc|].
intros Low i Ri;destruct(Hp Low i Ri)as(Al&Cl);split;[exact(Mono _ Al)|].
apply(Yf79 s t tab keys nodes ord b _ cap size stride value ret R M T K V Run);[|exact Cl].
rewrite w2n_n2w,N.mod_small;[exact Al|destruct Al as(h&_&Hb&Hl);change(w2n Yy)with 2952790016 in Hl;change(dimword 64)with 18446744073709551616;lia]. }
destruct(ready_heap t tab keys nodes ord cap size stride Rt)as(hp2&Hp2&HpHi).
change(w2n Yy)with scratchStart in HpHi.
split;[unfold Yj in*;rewrite K136;exact P136|split;[exact Rt|split;[|split;[|exact ClearT]]]].
- exists l,data,count,c;split;[rewrite K88;exact L88|split;[unfold Ye4;rewrite !KL by lia;exact(conj V0(conj V8 V16))|]].
repeat(split;[assumption|]).
intros x Px Wx.
destruct Px as[->|[->|B]];[exact(Disj _(or_introl eq_refl)Wx)|exact(Disj _(or_intror(or_introl eq_refl))Wx)|].
assert(Lx:w2n tab+88<=w2n x \/(w2n data<scratchStart/\w2n data<=w2n x<w2n data+8*c)).
{ destruct Wx as[(i&I& ->)|(Wl&Wh)].
- left;destruct I as[<-|[<-|[<-|[]]]];rewrite Yo by lia;lia.
- destruct(N.le_gt_cases scratchStart(w2n data))as[Sd|Hd].
+left;pose proof(proj1(Clear l data c L88 V0 V16 ltac:(change(dimword 64)with 18446744073709551616;lia))Sd);lia.
+right;lia. }
destruct Lx as[Hi|(Hd&Lo&Hi)].
+destruct(Y7j t ev hp2 tab keys nodes ord cap size stride Hp2 Rt Order x B)as[H|H];lia.
+set(i:=(w2n x-w2n data)/8).
assert(Ix:8*i<=w2n x-w2n data<8*i+8)by(unfold i;pose proof(N.div_mod(w2n x-w2n data)8 ltac:(lia));pose proof(N.mod_lt(w2n x-w2n data)8 ltac:(lia));lia).
assert(Ic:i<c)by(unfold i in*;lia).
destruct(proj2(ClearT l data c ltac:(rewrite K88;exact L88)ltac:(rewrite KL by lia;exact V0)ltac:(rewrite KL by lia;exact V16)ltac:(change(dimword 64)with 18446744073709551616;lia))Hd i Ic)as((h&Hh&Hb) &Cl).
change(w2n Yy)with scratchStart in Hb.
assert(Aw:w2n(n2w(w2n data+8*i):word 64)=w2n data+8*i)by(rewrite w2n_n2w,N.mod_small;[reflexivity|change(dimword 64)with 18446744073709551616;lia]).
destruct B as[Hdr|(ns&c2&Small&N40&C80&Rlo&Rhi)].
*lia.
*apply(Yf7z t tab keys nodes ord cap size stride _ x ns c2 Rt Cl ltac:(rewrite Aw;lia)Small N40 C80 Rlo Rhi).
- intros l' A;rewrite K88 in A;exact(Lh l' A).
Qed.
End QOh.
Module QbAb.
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
Import Qp5 Qax Qam QaM Qa6 QlW.
Import QZ Qaa QjF QfC.
Import alignment.
Import Qao QGW Qax.
Import ProtectedGlobal.
Import QPh QCC Q4O QD2 QaS QQ.
Import SourceSemantics Parameters.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QT QN QU QZ Qax QaM Qam QQ Qa6 Qao Qaa.
Import ProtectedGlobal Qab.
Import QPh QCC.
Import Parameters.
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
Import Qp5 Qax Qam QaM Qa6 QlW.
Import QZ Qaa QjF QfC.
Import alignment.
Import Qao QQ QGW Qax.
Import ProtectedGlobal.
Import QPh QCC QD2.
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
Import QyQ Qam QZ QN QT QU.
Import FrameIterationWork Qer.
Import Qvv Qa6 Qa3 Qa5 QJ.
Import ProtectedGlobal.
Import QQ Qaa Qab QaI Qaz.
Import SourceSemantics.
Import QPh QCC.
Import QaP.
Import QbAX QGI QBW QaS.
Import QbAa Q37 QD2 QDs Qnr.
Import QN QT QU Qam QZ QaM Qa6 QlW Qvs Qaz QQ Qax QRZ Qae Qad Qaa Qau QOh QbAF QmX.
Open Scope N_scope.
Local Opaque evaluate.
  Theorem Yf81 {F}(s t:state 64 F)ev l hp n cap rv:mapped s ->Ya s(strlit "e")ev ->Yj s ev 88=panSem.Word l ->Yj s l 8=panSem.Word(n2w n) ->Yj s l 16=panSem.Word(n2w cap) ->n<=cap ->16*cap<dimword 64 ->Yn s hp ->w2n hp<=w2n Yy ->evaluate(Yh guestFn_log_append,s)=(Some(panSem.Return rv),t) ->exists stop,Yn t stop/\w2n hp+(if n<?cap then 0 else 16*cap)<=w2n stop<=w2n Yy.
Proof.
intros M E List Len K Fit Size H Limit Run.
pose proof(proj1 M:code s=Yi)as C.
destruct(Ybd _ _ _ _ _ _ _ _ Run)as(args&b&ls&sh&slot&z&last&Args&Look&Call&Body& ->).
lazymatch type of Args with extra.OPT_MMAP _[?read;_] =_=>set(field:=read)in Args end.
cbn[extra.OPT_MMAP]in Args;destruct(eval s field)as[v|]eqn:R;[|discriminate Args].
pose proof(YtG s _ ev 88 _ v E List R)as ->;injection Args as<-.
assert(Fn:FLOOKUP Yi(strlit "lst_push")=Some([(strlit "l",One);(strlit "esz",One)],(Yh guestFn_lst_push,One)))by(vm_compute;reflexivity).
unfold lookup_code in Look;rewrite C,Fn in Look;destruct(_&&_)%bool in Look;[injection Look as<- <- <-|discriminate Look].
destruct(YcY _ _ _ _ _ _ Body)as(u&Put&End);apply YpX in End;subst last.
destruct(Ye8W(YMv s l)z l hp n cap 8 slot M H Limit ltac:(change(dimword 64)with 18446744073709551616 in*;lia)Fit ltac:(change(dimword 64)with 18446744073709551616 in*;lia)eq_refl eq_refl Len K Call)as(Frontier&Gain).
exists(if n<?cap then hp else Yac hp(n2w(8*cap*2)));split.
- unfold Yn in*;change(FLOOKUP(globals u)(strlit "heap_ptr")=Some(ValWord(if n<?cap then hp else Yac hp(n2w(8*cap*2))))).
rewrite(proj2(Ybl _ _ _ _ Put));exact Frontier.
- destruct(n<?cap);lia.
Qed.
  Lemma Yf82 {F}(s:state 64 F)tab ok on oo oc size stride p hp a:YnC s tab ok on oo oc size stride ->YsN tab ok on oo p stride oc ->Yn s hp ->w2n hp<=w2n a ->w2n a+8<=scratchStart ->YPg s tab stride a.
Proof.
intros(keys&nodes&ord&pos&next&root&tag&cap& (O&Head&Lay&Rs) &KN&Mapped&Shape&Nc&Ev&C2&Cb&Sb&Bsz&Width&An&Hi&Floor&Place) (S1&S2&S3&S4&S5)Hp Lo Up k n o c Kc Nc' Oc Cc Small.
pose proof Lay as(_&_&_&_&_&_&_&_&Ks&Ns&_&Os).
rewrite(proj2 Ks)in Kc;rewrite(proj2 Ns)in Nc';rewrite(proj2 Os)in Oc.
rewrite(proj2(Head 80 _(or_intror(or_intror(or_introl eq_refl)))))in Cc.
injection Kc as<-;injection Nc' as<-;injection Oc as<-;injection Cc as Eq.
rewrite !N.mod_small in Eq by(change(dimword 64)with 18446744073709551616 in*;lia).
subst c;unfold YtY.
destruct Place as[(Ek&En&Eo&Ec&_&_)|(Sk&KE&NO&h&H&Bound&_)].
- subst;lia.
- change(FLOOKUP(globals s)(strlit "heap_ptr")=Some(ValWord hp))in Hp.
rewrite Hp in H;injection H as<-;lia.
Qed.
Theorem Yf83 {F}(s t:state 64 F)ev tab keys nodes ord cap size stride entry cursor rv:Yj s ev 136=panSem.Word tab ->YnC s tab keys nodes ord cap size stride ->YsN tab keys nodes ord ev stride cap ->Yje s ev(YyM s tab ev) ->Yf7y s ev tab stride ->mapped s ->YH ev ->Yn s cursor ->w2n cursor<=w2n Yy ->Ya s(strlit "e")ev ->Ya s(strlit "log")entry ->evaluate(Yh guestFn_log_append,s)=(Some(panSem.Return rv),t) ->Yf7y t ev tab stride.
Proof.
intros P136 R Order Own Clear M Fr Hp Lim E Log Run.
set(P:=YyM s tab ev).
pose proof Fr as(Pf&Roof&_);change scratchEnd with 2965299200 in Roof;change(scratchStart<=w2n ev)in Pf.
pose proof Order as(O1&O2&O3&O4&O5).
assert(Off:forall i,i<=136 ->w2n(ev+n2w i)%w=w2n ev+i)by(intros i B;apply Yo;change(dimword 64)with 18446744073709551616;lia).
assert(Band:forall a,P a ->w2n a+8<=w2n cursor \/scratchStart<=w2n a).
{ intros a[->|[->|B]];[right;rewrite Off by lia;lia|right;rewrite Off by lia;lia|].
destruct(Y7j s ev cursor tab keys nodes ord cap size stride Hp R Order a B)as[H|H];[left;exact H|right;exact(proj1 H)]. }
destruct(Yf7e s t ev entry cursor rv P M Fr Hp Lim Band ltac:(left;reflexivity)Own E Log Run)as(_&Keep).
assert(Hdr:forall i,i<88 ->Yj t tab i=Yj s tab i).
{ intros i I;unfold Yj;apply Keep;right;right;left;rewrite Yo by(change(dimword 64)with 18446744073709551616;lia);lia. }
assert(Tr:forall a,YPg s tab stride a ->YPg t tab stride a).
{ intros a C k n o c K N O Cc Small;rewrite !Hdr in K,N,O,Cc by lia;exact(C k n o c K N O Cc Small). }
assert(Mono:forall low,YaK low(globals s) ->YaK low(globals t))by(intros low A;exact(Yf7v low s t _ M A Run I)).
destruct Own as(l&data&count&c&L88& (V0&V8&V16) &Sl&Lp&Pos&Fit&Span&Disj).
assert(Size:16*c<dimword 64)by(change(dimword 64)with 18446744073709551616;lia).
destruct(Yf69 s t ev entry l data cursor count c rv M Hp Lim ltac:(change(w2n Yy)with scratchStart;exact Sl)Pos Fit Span ltac:(change(dimword 64)with 18446744073709551616;lia)Size E Log L88(conj V0(conj V8 V16))Run)as(Header&Count&End&Stored&Grew).
destruct(Yf81 s t ev l cursor count c rv M E L88 V8 V16 Fit Size Hp Lim Run)as(stop&Hs&Gain).
intros l' d' c' A88 A0 A16 Cb.
assert(Ll:l'=l).
{ unfold Yj in A88;rewrite Keep in A88 by(left;reflexivity);change(Yj s ev 88=panSem.Word l')in A88;rewrite L88 in A88;injection A88 as<-;reflexivity. }
subst l'.
destruct Header as(H0&H8&H16).
rewrite H0 in A0;injection A0 as<-.
change(w2n Yy)with scratchStart in*.
destruct(count<?c)eqn:Room.
- assert(H16':Yj t l 16=panSem.Word(n2w c))by exact H16;rewrite H16' in A16.
assert(Ec:(n2w c:word 64)=n2w c')by congruence;apply(f_equal(@w2n 64))in Ec;rewrite !w2n_n2w,!N.mod_small in Ec by(change(dimword 64)with 18446744073709551616 in*;lia);subst c'.
destruct(Clear l data c L88 V0 V16 ltac:(change(dimword 64)with 18446744073709551616;lia))as(Sc&Hc);split;[exact Sc|].
intros Low i Ri;destruct(Hc Low i Ri)as(Al&Cl);exact(conj(Mono _ Al)(Tr _ Cl)).
- assert(H16':Yj t l 16=panSem.Word(n2w(2*c)))by exact H16;rewrite H16' in A16.
specialize(Grew eq_refl);change(w2n Yy)with scratchStart in Grew.
assert(Ec:(n2w(2*c):word 64)=n2w c')by congruence;apply(f_equal(@w2n 64))in Ec;rewrite !w2n_n2w,!N.mod_small in Ec by(change(dimword 64)with 18446744073709551616 in*;lia);subst c'.
split;[intros Bad;lia|intros _ i Ri].
split.
+exists stop;split;[exact Hs|split;[lia|change(w2n Yy)with scratchStart;lia]].
+apply Tr;apply(Yf82 s tab keys nodes ord cap size stride ev cursor _ R Order Hp);rewrite w2n_n2w,N.mod_small by(change(dimword 64)with 18446744073709551616;lia);lia.
Qed.
End QbAb.
Module Qru.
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
Import QT QdP.
Import asm.
Import panLang.
Import Qp5 Qa6 QlW.
Import QjF QfC.
Import alignment.
Import Qao QGW.
Import ProtectedGlobal.
Import QPh Q4O QD2.
Import SourceSemantics Parameters.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QT Qa6 Qao.
Import ProtectedGlobal Qab.
Import QPh.
Import Parameters.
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
Import QT QdP.
Import asm.
Import panLang.
Import Qp5 Qa6 QlW.
Import QjF QfC.
Import alignment.
Import Qao QGW.
Import ProtectedGlobal.
Import QPh QD2.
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
Import QyQ QT.
Import FrameIterationWork Qer.
Import Qvv Qa6 Qa3 Qa5 QJ.
Import ProtectedGlobal.
Import Qab QaI.
Import SourceSemantics.
Import QPh Qnr QD2.
Import QaP.
Import QbF.
Open Scope N_scope.
Local Opaque evaluate.
  Lemma Ymt root stack ev rec tail:nested_frames root stack((ev,rec)::tail) ->forall p r,List.In(p,r)tail ->w2n ev+280<=w2n r/\YH p.
Proof.
intros N;remember((ev,rec)::tail)as fs eqn:E;revert ev rec tail E.
induction N as[ev0 root Frame Gap|root stack parent prev tail0 child rec0 Old IH Frame Below Gap];intros ev rec tail E;injection E as E1 E2 E3;subst;[intros p r[]|].
pose proof(YaM _ _ _ Old)as((Fp&Pg&_) &_).
intros p r[Eq|In];[injection Eq as<- <-;split;[exact Below|exact Fp]|].
destruct(IH parent prev tail0 eq_refl p r In)as(Hi&Fr);split;[lia|exact Fr].
Qed.
  End Qru.
Module QfI.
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
Import Qp5 Qa6 QlW.
Import QZ Qaa Qas QjF QfC.
Import alignment.
Import Qao Qc1 QGW Qcc QbL.
Import ProtectedGlobal.
Import QPh QCC Q4O QD2 QaS QQ.
Import SourceSemantics Parameters.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QT QN QU QZ QQ Qa6 Qao Qaa.
Import QbL Qcc ProtectedGlobal Qab.
Import QPh QCC.
Import Parameters.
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
Import Qp5 Qa6 QlW.
Import QZ Qaa Qas QjF QfC.
Import alignment.
Import Qao Qc1 QQ QGW Qcc QbL.
Import ProtectedGlobal.
Import QPh QCC QD2.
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
Import QyQ QZ QN QT QU.
Import FrameIterationWork Qer.
Import Qc1 Qvv Qa6 Qa3 Qa5 QJ.
Import ProtectedGlobal.
Import QQ QbL Qaa Qab QbK QaI Qba Qaf QG.
Import SourceSemantics.
Import Qah Qc1 Qcc QbL QbK QPh Qas QCC Qbv.
Import Q5B QNp QaP Qf4.
Import Qwk QgR QbAX QGI QH4 QBW QaS.
Import QbAa Q37 QD2 Qnr.
Import QN QT QU QZ Qa6 QlW QQ Qae Qad Qaa Qau.
Import QOh QbAb Qru QbF.
Open Scope N_scope.
Local Opaque evaluate.
  Definition YcC {F}(s:state 64 F)(p r:word 64):=exists tab keys nodes ord cap size stride,Yj s p 136=panSem.Word tab/\YnC s tab keys nodes ord cap size stride/\ YsN tab keys nodes ord p stride cap/\Yje s p(YyM s tab p) /\ w2n r+104<=w2n ord/\(forall l,Yj s p 88=panSem.Word l ->w2n tab+88<=w2n l) /\Yf7y s p tab stride.
Lemma Yfg {F}(s:state 64 F)p r:YcC s p r ->YCZ s p r.
Proof. intros(tab&keys&nodes&ord&cap&size&stride&A&B&C&D&E&G&_);exists tab,keys,nodes,ord,cap,size,stride;auto 8. Qed.
Lemma Yf84 {F}(s t:state 64 F)tab stride a: (forall i,i<88 ->Yj t tab i=Yj s tab i) ->YPg s tab stride a ->YPg t tab stride a.
Proof. intros Hdr C k n o c K N O Cc Small;rewrite !Hdr in K,N,O,Cc by lia;exact(C k n o c K N O Cc Small). Qed.
Theorem Yoi {F}(s t:state 64 F)p r:YcC s p r ->memaddrs t=memaddrs s -> (forall low,YaK low(globals s) ->YaK low(globals t)) -> (forall a,Yep s p a ->memory t a=memory s a) ->YcC t p r.
Proof.
intros(tab&keys&nodes&ord&cap&size&stride&P136&R&Order& (l&data&count&c&P88& (V0&V8&V16) &Rest) &Rb&Lh&Clear)Dom Mono Keep.
pose proof Order as(_&_&_&_&Top).
assert(Room:w2n tab+88<=dimword 64)by(pose proof(w2n_lt p);lia).
assert(Del:forall a,YyM s tab p a ->memory t a=memory s a)by(intros a A;apply Keep;left;exists tab;exact(conj P136 A)).
assert(Bd:forall a,YSc s tab a ->memory t a=memory s a)by(intros a A;apply Del;right;right;exact A).
assert(Hd:forall i,List.In i[0;8;16] ->Yj t l i=Yj s l i)by(intros i I;unfold Yj;apply Keep;right;exists l;split;[exact P88|exists i;split;[exact I|reflexivity]]).
assert(Hdr:forall i,i<88 ->Yj t tab i=Yj s tab i)by(intros i I;unfold Yj;apply Bd;left;rewrite Yo by lia;lia).
assert(K88:Yj t p 88=Yj s p 88)by(unfold Yj;apply Del;left;reflexivity).
exists tab,keys,nodes,ord,cap,size,stride.
split;[unfold Yj;rewrite Del by(right;left;reflexivity);exact P136|].
split;[exact(YWn s t tab keys nodes ord cap size stride R Dom Mono Bd)|split;[exact Order|split;[|split;[exact Rb|split]]]].
- exists l,data,count,c;split;[rewrite K88;exact P88|].
split;[unfold Ye4;rewrite !Hd by(cbn;auto);exact(conj V0(conj V8 V16))|].
destruct Rest as(Sl&Lp&Pos&Fit&Span&Disj).
repeat(split;[assumption|]).
intros x Px Wx;apply(Disj x);[apply(proj1(Yf7j s t tab p Room Bd x));exact Px|exact Wx].
- intros l' L;rewrite K88 in L;exact(Lh l' L).
- intros l' d' c' A88 A0 A16 Cb;rewrite K88,P88 in A88;injection A88 as<-.
rewrite Hd in A0,A16 by(cbn;auto).
destruct(Clear l d' c' P88 A0 A16 Cb)as(Sc&Hc);split;[exact Sc|].
intros Lo i Ri;destruct(Hc Lo i Ri)as(Al&Cl);exact(conj(Mono _ Al)(Yf84 s t tab stride _ Hdr Cl)).
Qed.
  Theorem Yf85 {F}(s t:state 64 F)ev rec entry cursor rv:YcC s ev rec ->mapped s ->YH ev ->Yn s cursor ->w2n cursor<=w2n Yy ->Ya s(strlit "e")ev ->Ya s(strlit "log")entry ->evaluate(Yh guestFn_log_append,s)=(Some(panSem.Return rv),t) ->YcC t ev rec.
Proof.
intros(tab&keys&nodes&ord&cap&size&stride&P136&R&Order&Own&Rb&Lh&Clear)M Fr Hp Lim E Log Run.
pose proof(Yf83 s t ev tab keys nodes ord cap size stride entry cursor rv P136 R Order Own Clear M Fr Hp Lim E Log Run)as ClearT.
set(P:=YyM s tab ev).
pose proof Fr as(Pf&Roof&_);change scratchEnd with 2965299200 in Roof;change(scratchStart<=w2n ev)in Pf.
assert(Off:forall i,i<=136 ->w2n(ev+n2w i)%w=w2n ev+i)by(intros i B;apply Yo;change(dimword 64)with 18446744073709551616;lia).
assert(Band:forall a,P a ->w2n a+8<=w2n cursor \/scratchStart<=w2n a).
{ intros a[->|[->|B]];[right;rewrite Off by lia;lia|right;rewrite Off by lia;lia|].
destruct(Y7j s ev cursor tab keys nodes ord cap size stride Hp R Order a B)as[H|H];[left;exact H|right;exact(proj1 H)]. }
destruct(Yf7e s t ev entry cursor rv P M Fr Hp Lim Band ltac:(left;reflexivity)Own E Log Run)as(Own' &Keep).
destruct(evaluate_invariants _ _ _ _ Run)as(Dom&_).
assert(Mono:forall low,YaK low(globals s) ->YaK low(globals t))by(intros low A;exact(Yf7v low s t _ M A Run I)).
assert(Bd:forall a,YSc s tab a ->memory t a=memory s a)by(intros a A;apply Keep;right;right;exact A).
pose proof Order as(_&_&_&_&Top).
assert(Room:w2n tab+88<=dimword 64)by(pose proof(w2n_lt ev);lia).
exists tab,keys,nodes,ord,cap,size,stride.
split;[unfold Yj;rewrite Keep by(right;left;reflexivity);exact P136|].
split;[exact(YWn s t tab keys nodes ord cap size stride R Dom Mono Bd)|split;[exact Order|split;[|split;[exact Rb|split;[|exact ClearT]]]]].
- apply(Yf7w t ev P);[|exact Own'].
intros a A;exact(proj1(Yf7j s t tab ev Room Bd a)A).
- intros l L;apply Lh;unfold Yj in L|-*;rewrite Keep in L by(left;reflexivity);exact L.
Qed.
Theorem Yf86 {F}(s t:state 64 F)ev rec b value ret:YcC s ev rec ->mapped s ->YH ev ->Ya s(strlit "t")(Y8(memory s)ev 136) ->Ya s(strlit "key")b ->FLOOKUP(locals s)(strlit "value")=Some(Val value) ->evaluate(Yh guestFn_htab_set,s)=(Some(panSem.Return ret),t) ->YcC t ev rec.
Proof.
intros(tab&keys&nodes&ord&cap&size&stride&P136&R&Order&Own&Rb&Lh&Clear)M Fr T K V Run.
assert(Tt:Ya s(strlit "t")tab)by(unfold Y8 in T;change(theWord(Yj s ev 136))with(Y8(memory s)ev 136)in T;unfold Y8 in T;change(memory s(ev+n2w 136)%w)with(Yj s ev 136)in T;rewrite P136 in T;exact T).
destruct(Yf80 s t ev tab keys nodes ord cap size stride b value ret P136 R Order Own Lh Clear M Fr Tt K V Run)as(P' &R' &Own' &Lh' &Clear').
exists tab,keys,nodes,ord,cap,size,stride;auto 8.
Qed.
  Local Transparent Yi.
Theorem Yf87 input ctxt s0 k s t kind msg ret:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->reached QG.entry_call(set_clock k s0)(Yh guestFn_frame_open)s ->Ya s(strlit "kind")kind ->Ya s(strlit "msg")msg ->evaluate(Yh guestFn_frame_open,s)=(Some(panSem.Return ret),t) ->Y7 t ->empty_word t ->exists child rec,ret=ValWord child/\FLOOKUP(globals t)(strlit "cur_cont")=Some(ValWord rec) /\Yd4 child/\ (w2n child<=scratchEnd ->YcC t child rec).
Proof.
intros D At Kind Msg Run Arena Empty.
assert(Code:code(set_clock k s0)=Yi)by(change(code s0=Yi);exact(evaluate_decls_functions _ _ _ D)).
assert(M:mapped s)by(split;[exact(YJ _ _ Code _ _ At)|rewrite(YbJ _ _ _ _ At);exact(YQ _ _ _ D)]).
assert(Prev:Yq0 s)by(apply(YeQ input ctxt s0 k _ _ _ _ D At);cbn;auto).
destruct(YeQ input ctxt s0 k _ _ _(strlit "ev")D At ltac:(cbn;auto))as(parent&Ev).
destruct(Yf7q input ctxt s0 k s t kind msg ret D At Kind Msg Run Arena Empty)as(child&rec& -> &Cur&Cells&Pk).
destruct(Yf7S s t parent kind msg(ValWord child)M Ev Prev Kind Msg Run Empty)as(c&Eq&_& (l&data&tab' &L88&L0&L136&Ord)).
injection Eq as<-.
destruct(YcNM s t parent kind msg(ValWord child)M Ev Prev Kind Msg Run)as(c&rec' &Eq&_&_&_&_& (l' &data' & (fp' &Below) &D32&L24&G88&G0&G8&G16)).
injection Eq as<-.
rewrite G88 in L88;injection L88 as<-;rewrite G0 in L0;injection L0 as<-.
pose proof Arena as(hp&fp&sp& (Hpg&Fp&Sp) & (Lo&HpHi&Low&_)).
destruct Below as(sp' &Fp' &Sp' &Le);change(FLOOKUP(globals t)(strlit "frame_mem_ptr")=Some(ValWord fp'))in Fp';rewrite Fp in Fp';injection Fp' as<-.
exists child,rec;split;[reflexivity|split;[exact Cur|split;[exact Cells|]]].
intros Hi;destruct(Pk Hi)as(tab&keys&nodes&ord&cap&size&stride&P136&R&Order&Own&Rb&Lh).
rewrite P136 in L136;injection L136 as<-.
exists tab,keys,nodes,ord,cap,size,stride;split;[exact P136|split;[exact R|split;[exact Order|split;[exact Own|split;[exact Rb|split;[exact Lh|]]]]]].
intros l2 d2 c2 A88 A0 A16 Cb;rewrite G88 in A88;injection A88 as<-;rewrite G0 in A0;injection A0 as<-.
split;[intros _;exact Ord|intros Bad;lia].
Qed.
  Definition Yzu {F}(s:state 64 F)(tail:list(word 64*word 64)):=forall p r,List.In(p,r)tail ->YcC s p r.
Theorem Yf88 {F}(s t:state 64 F)root stack ev rec tail hp:nested_frames root stack((ev,rec)::tail) ->Yzu s tail ->Yn s hp ->memaddrs t=memaddrs s ->(forall low,YaK low(globals s) ->YaK low(globals t)) -> (forall a,w2n ev+280<=w2n a ->memory t a=memory s a) -> (forall p r a,List.In(p,r)tail ->Yep s p a ->w2n a+8<=w2n hp ->memory t a=memory s a) ->Yzu t tail.
Proof.
intros N Pk Hp Dom Mono High Heap p r In.
destruct(Ymt _ _ _ _ _ N p r In)as(Above&Fr).
apply(Yoi s t p r(Pk p r In)Dom Mono).
intros a A;destruct(Yf7s s p r hp(Yfg s p r(Pk p r In))Hp Fr a A)as[H|H].
- exact(Heap p r a In A H).
- apply High;lia.
Qed.
  Lemma Yf89 {F}(s:state 64 F)ev rec tail:YcC s ev rec ->Yzu s tail ->Yzu s((ev,rec)::tail).
Proof. intros A T p r[E|In];[injection E as<- <-;exact A|exact(T p r In)]. Qed.
End QfI.
Module QlS.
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
Import QT QdP.
Import asm.
Import panLang.
Import Qp5 Qa6 QlW.
Import QZ Qaa QjF QfC.
Import alignment.
Import Qao QGW.
Import ProtectedGlobal.
Import QPh Q4O QD2 QaS.
Import SourceSemantics Parameters.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QT QZ Qa6 Qao Qaa.
Import ProtectedGlobal Qab.
Import QPh.
Import Parameters.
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
Import QT QdP.
Import asm.
Import panLang.
Import Qp5 Qa6 QlW.
Import QZ Qaa QjF QfC.
Import alignment.
Import Qao QGW.
Import ProtectedGlobal.
Import QPh QD2.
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
Import QyQ QZ QT.
Import FrameIterationWork Qer.
Import Qvv Qa6 Qa3 Qa5 QJ.
Import ProtectedGlobal.
Import Qaa Qab QaI.
Import SourceSemantics.
Import QPh.
Import QaP.
Import Qwk QgR QaS.
Import QD2 Qnr.
Import QT QZ Qa6 QlW Qae Qad Qaa Qau.
Import QOh Qru QbF.
Import QfI Qar.
Open Scope N_scope.
Local Opaque evaluate.
  Definition YeP {F}(s:state 64 F)(p b:word 64)(len:N):=exists tab keys nodes ord cap,Yj s p 136=panSem.Word tab/\Yj s tab 32=panSem.Word keys/\Yj s tab 40=panSem.Word nodes/\ Yj s tab 48=panSem.Word ord/\Yj s tab 80=panSem.Word(n2w cap) /\cap<134217728/\w2n nodes<scratchStart/\ b=keys/\w2n keys+len=w2n ord+(cap+1)*8.
  Theorem YKS {F}(s:state 64 F)p r hp a:YCZ s p r ->YH p ->Yn s hp ->Yep s p a ->w2n a+8<=w2n hp ->exists b len,YeP s p b len/\YA b len a.
Proof.
intros(tab&ok&on&oo&oc&size&stride&P136&R&Order&Own&Rb&Lh)Fr Hp A Below.
pose proof Fr as(_&Roof&_);change scratchEnd with 2965299200 in Roof.
pose proof R as(keys&nodes&ord&pos&next&root&tag&cap& (O&Head&Lay&Rs) &KN&Mapped&Shape&Nc&Ev&C2&Cb&Sb&Bsz&Width&An&Hi&Floor&Place).
pose proof Order as(S1&S2&S3&S4&S5).
pose proof(ready_heap s tab ok on oo oc size stride R)as(h&Hh&HhLim).
unfold Yn in Hp,Hh;rewrite Hp in Hh;injection Hh as<-.
change(w2n Yy)with scratchStart in*.
pose proof(w2n_lt p)as Pb.
destruct A as[(t' &T' &D)|(l&L&i&I& ->)].
- rewrite P136 in T';injection T' as<-.
destruct D as[->|[->|[Hdr|(ns&c&Small&V&C&Lo&Up)]]].
+exfalso;assert(w2n(p+n2w 88)%w=w2n p+88)by(apply Yo;change(dimword 64)with 18446744073709551616;lia);lia.
+exfalso;assert(w2n(p+n2w 136)%w=w2n p+136)by(apply Yo;change(dimword 64)with 18446744073709551616;lia);lia.
+exfalso;lia.
+pose proof Lay as(_&_&_&_&_&_&_&_&Ks&Ns&_&Os).
assert(V80:Yj s tab 80=panSem.Word(n2w cap))by exact(proj2(Head 80 _(or_intror(or_intror(or_introl eq_refl))))).
rewrite V80 in C;injection C as Eq.
rewrite !N.mod_small in Eq by(change(dimword 64)with 18446744073709551616 in*;lia).
rewrite(proj2 Ns)in V;injection V as<-;subst c.
destruct Place as[(Ek&En&Eo&Ec&_&_)|(Sk&KE&NO&h2&H2&Bound&_)].
*exfalso;subst;lia.
*unfold Yn in Hp;rewrite Hp in H2;injection H2 as<-.
exists keys,(w2n ord+(cap+1)*8-w2n keys);split.
-- exists tab,keys,nodes,ord,cap;split;[exact P136|split;[exact(proj2 Ks)|split;[exact(proj2 Ns)|split;[exact(proj2 Os)|split;[exact V80|split;[exact Cb|split;[lia|split;[reflexivity|lia]]]]]]]].
-- unfold YA;lia.
- exfalso;destruct Own as(l' &data&count&c&L' &_&Sl&Lp&_).
rewrite L in L';injection L' as<-.
destruct I as[<-|[<-|[<-|[]]]];rewrite Yo in Below by(change(dimword 64)with 18446744073709551616;lia);lia.
Qed.
  Theorem Yf8A {F}(s t:state 64 F)root stack ev rec tail hp:nested_frames root stack((ev,rec)::tail) ->Yzu s tail ->Yn s hp ->memaddrs t=memaddrs s ->(forall low,YaK low(globals s) ->YaK low(globals t)) -> (forall a,w2n ev+280<=w2n a ->memory t a=memory s a) -> (forall p r b len,List.In(p,r)tail ->YeP s p b len ->forall a,YA b len a ->memory t a=memory s a) ->Yzu t tail.
Proof.
intros N Pk Hp Dom Mono High Seg.
apply(Yf88 s t root stack ev rec tail hp N Pk Hp Dom Mono High).
intros p r a In A Below.
destruct(Ymt _ _ _ _ _ N p r In)as(_&Fr).
destruct(YKS s p r hp a(Yfg s p r(Pk p r In))Fr Hp A Below)as(b&len&Rs&Cw).
exact(Seg p r b len In Rs a Cw).
Qed.
End QlS.
Module QbAc.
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
Import QT QdP.
Import asm.
Import panLang.
Import Qp5 Qa6 QlW.
Import QZ QjF QfC.
Import alignment.
Import Qao QGW.
Import ProtectedGlobal.
Import QPh QCC Q4O QD2 QaS.
Import SourceSemantics Parameters.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QT QZ Qa6 Qao.
Import ProtectedGlobal Qab.
Import QPh QCC.
Import Parameters.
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
Import QT QdP.
Import asm.
Import panLang.
Import Qp5 Qa6 QlW.
Import QZ QjF QfC.
Import alignment.
Import Qao QGW.
Import ProtectedGlobal.
Import QPh QCC QD2.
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
Import QyQ QZ QT.
Import FrameIterationWork Qer.
Import Qvv Qa6 Qa3 Qa5 QJ.
Import ProtectedGlobal.
Import Qab QaI.
Import SourceSemantics.
Import QPh QCC.
Import QaP.
Import QaS.
Import QD2 QDs Qnr.
Import QT QZ Qa6 QlW Qae Qad.
Import QbF.
Import Qar Qau.
Import Q37 Qey QaL.
Import QlS QbAU Qbi.
Open Scope N_scope.
Local Opaque evaluate.
  Theorem Yf8B {F}(s:state 64 F)(bs tx msg fence first hp:word 64)rows owns(p tab ok on oo:word 64)oc size stride:Ydc s hp owns rows ->Yn s hp ->w2n hp<=w2n Yy ->w2n bs+80<=w2n tx ->w2n tx+72<=w2n fence ->w2n fence<=w2n msg ->w2n msg+176<=w2n first ->w2n first+88<=w2n hp ->Yj s p 136=panSem.Word tab ->YnC s tab ok on oo oc size stride ->YsN tab ok on oo p stride oc -> (forall b len,YeP s p b len ->owns b len/\w2n msg+176<=w2n b) ->forall a,YiD bs tx msg rows a ->YaK(w2n a+8)(globals s) /\YPg s tab stride a.
Proof.
intros Gr Hp Lim B1 B2 B3 B4 B5 P136 R Order Res a A.
assert(Below:w2n a+8<=w2n hp).
{ destruct A as[Bc|[Tc|[Mc|(r&b&len&I&Seg&W)]]];unfold YA in*;try lia.
destruct(proj1(proj1 Gr r I))as(Base&Width&Stride&Rep).
destruct(YcF s hp _ _ _ _ Rep Base Stride b len Seg)as(_&_&Limit);lia. }
split;[exists hp;split;[exact Hp|split;[lia|exact Lim]]|].
change(w2n Yy)with scratchStart in Lim.
apply(Yf7B s tab ok on oo oc size stride p a R Order ltac:(lia)).
intros ns N40 Low k n o c K N O C Small.
pose proof R as(keys&nodes&ord&pos&next&root&tag&cap& (O0&Head&Lay&Rs) &KN&Mapped&Shape&Nc&Ev&C2&Cb&Sb&Bsz&Width&An&Hi&Floor&Place).
pose proof Lay as(_&_&_&_&_&_&_&_&Ks&Ns&_&Os).
assert(V80:Yj s tab 80=panSem.Word(n2w cap))by exact(proj2(Head 80 _(or_intror(or_intror(or_introl eq_refl))))).
rewrite(proj2 Ks)in K;rewrite(proj2 Ns)in N;rewrite(proj2 Os)in O;rewrite V80 in C.
injection K as<-;injection N as<-;injection O as<-;injection C as Eq.
rewrite !N.mod_small in Eq by(change(dimword 64)with 18446744073709551616 in*;lia);subst c.
rewrite(proj2 Ns)in N40;injection N40 as<-.
destruct Place as[(Ek&En&Eo&Ec&Hl&_)|(Sk&KE&NO&h&H&Bound&_)].
- exfalso;change(w2n Yy)with scratchStart in Hl;lia.
- assert(Seg0:YeP s p keys(w2n ord+(cap+1)*8-w2n keys)).
{ exists tab,keys,nodes,ord,cap;split;[exact P136|split;[exact(proj2 Ks)|split;[exact(proj2 Ns)|split;[exact(proj2 Os)|split;[exact V80|split;[exact Cb|split;[exact Low|split;[reflexivity|lia]]]]]]]]. }
destruct(Res _ _ Seg0)as(Own&Mlow).
destruct A as[Bc|[Tc|[Mc|(r&b&len&I&Seg&W)]]];unfold YA in*;unfold YtY.
+lia.
+lia.
+lia.
+pose proof(proj2(proj1 Gr r I)keys _ b len Own Seg)as Ap;unfold YU in Ap;lia.
Qed.
  End QbAc.
Module QbAd.
Import Base Classical.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panSem.
Import QaL Qbi QaQ Qau Qar Qa7 Qey Qbk QbA Qde Qa0 Qae Qad QaT.
Open Scope N_scope.
Theorem Y8u {F}(s t:state 64 F)bs tx msg fence first hp stop owns(after:word 64->N->Prop): (forall b len,after b len ->owns b len \/(w2n hp<=w2n b/\88<=w2n b/\24<=len/\w2n b+len<=w2n stop)) ->YZ s bs tx msg fence first owns ->Yn s hp ->Yn t stop ->aligned 3 stop ->w2n hp<=w2n stop<=w2n Yy ->FLOOKUP(globals t)(strlit "bs")=FLOOKUP(globals s)(strlit "bs") ->FLOOKUP(globals t)(strlit "ts")=FLOOKUP(globals s)(strlit "ts") ->memaddrs t=memaddrs s ->be t=be s -> (forall a,w2n a+8<=w2n hp ->memory t a=memory s a) ->YZ t bs tx msg fence first after.
Proof.
intros Cover(h&old&fresh&warm&H&Ah&Hi&BsFit&TxFit&Floor&Top&First&Bs&Ts&Block&Tx&Warm&Gr&Unique&Bounds)Ptr Stop Al Span BG TG Dom Byte Write.
unfold Yn in Ptr,H;rewrite Ptr in H;injection H as<-.
assert(Keep:forall a,YiD bs tx msg((old++fresh)++warm)a ->memory t a=memory s a).
{ intros a[B|[T|[Msg| (r&b&n&I&Seg&Cell)]]];apply Write;unfold YA in*;try lia.
- destruct(proj1(proj1 Gr r I))as(Base&Width&Wide&Live).
destruct(YcF s hp _ _ _ _ Live Base Wide b n Seg)as(_&_&End);lia.
}
exists stop,old,fresh,warm.
split;[exact Stop|split;[exact Al|split;[lia|split;[exact BsFit|split;[exact TxFit|split;[exact Floor|split;[exact Top|split;[lia|]]]]]]]].
split;[rewrite BG;exact Bs|split;[rewrite TG;exact Ts|]].
split.
- apply(transfer_table_bindings s t bs _ _ 80 ltac:(pose proof(w2n_lt hp);lia));[|split;[exact Dom|intros x V;apply Keep;left;exact V]|exact Block].
intros row I;apply in_app_or in I as[I|[<-|[]]];[exact(Yi9 _ _ block_rows_checked _ I)|reflexivity].
- split.
+apply(transfer_table_bindings s t tx _ _ 72 ltac:(pose proof(w2n_lt hp);lia));[|split;[exact Dom|intros x V;apply Keep;right;left;exact V]|exact Tx].
intros row I;unfold tx_rows in I;cbn[List.In]in I;repeat destruct I as[<-|I];try contradiction;reflexivity|| (vm_compute;discriminate).
+split.
*apply(transfer_table_bindings s t msg _ _ 176 ltac:(pose proof(w2n_lt hp);lia));[|split;[exact Dom|intros x V;apply Keep;right;right;left;exact V]|exact Warm].
intros row[<-|[<-|[]]];vm_compute;discriminate.
*split;[|split;[exact Unique|intros b len O;destruct(Cover b len O)as[Old|New];[specialize(Bounds b len Old);lia|lia]]].
assert(Owned:Ydc s hp after((old++fresh)++warm)).
{ split;[|exact(proj2 Gr)];intros r I;destruct(proj1 Gr r I)as(Ready&Places);split;[exact Ready|].
intros b len d size Added Segment;destruct(Cover b len Added)as[Old|Fresh];[now apply Places|].
destruct Ready as(Base&Width&Wide&Live).
destruct(YcF s hp _ _ _ _ Live Base Wide d size Segment)as(_&_&End).
unfold YU;right;lia. }
apply(Yls s t hp stop _ _ Owned(proj1 Span)Dom Byte);intros r b len a I Seg Word.
apply Keep;right;right;right;exists r,b,len;auto.
Qed.
End QbAd.
Module QbAe.
Import Base Classical.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panSem.
Import QaL Qbi QaQ Qau Qar Qa7 Qey Qbh Qbk QbA Qde Qa0 Qae Qad QaT.
Open Scope N_scope.
Import Qbk QaC Qacg Qbh Qa0 QaQ QaL Qey.
  Theorem Yf8C {F}(s t:state 64 F)bs tx msg fence first hp stop owns(after:word 64->N->Prop): (forall b len,after b len ->owns b len \/(w2n hp<=w2n b/\88<=w2n b/\24<=len/\w2n b+len<=w2n stop)) ->YZ s bs tx msg fence first owns ->Yn s hp ->Yn t stop ->aligned 3 stop ->w2n hp<=w2n stop<=w2n Yy ->FLOOKUP(globals t)(strlit "bs")=FLOOKUP(globals s)(strlit "bs") ->FLOOKUP(globals t)(strlit "ts")=FLOOKUP(globals s)(strlit "ts") ->memaddrs t=memaddrs s ->be t=be s -> (forall old fresh warm,List.Forall2(YaU s bs)(block_rows++[YaJ])old ->List.Forall2(YaU s tx)tx_rows fresh ->List.Forall2(YaU s msg)message_access_rows warm ->Ydc s hp owns((old++fresh)++warm) ->forall a,YiD bs tx msg((old++fresh)++warm)a ->memory t a=memory s a) ->YZ t bs tx msg fence first after.
Proof.
intros Cover(h&old&fresh&warm&H&Ah&Hi&BsFit&TxFit&Floor&Top&First&Bs&Ts&Block&Tx&Warm&Gr&Unique&Bounds)Ptr Stop Al Span BG TG Dom Byte Write.
unfold Yn in Ptr,H;rewrite Ptr in H;injection H as<-.
pose proof(Write old fresh warm Block Tx Warm Gr)as Keep.
exists stop,old,fresh,warm.
split;[exact Stop|split;[exact Al|split;[lia|split;[exact BsFit|split;[exact TxFit|split;[exact Floor|split;[exact Top|split;[lia|]]]]]]]].
split;[rewrite BG;exact Bs|split;[rewrite TG;exact Ts|]].
split.
- apply(transfer_table_bindings s t bs _ _ 80 ltac:(pose proof(w2n_lt hp);lia));[|split;[exact Dom|intros x V;apply Keep;left;exact V]|exact Block].
intros row I;apply in_app_or in I as[I|[<-|[]]];[exact(Yi9 _ _ block_rows_checked _ I)|reflexivity].
- split.
+apply(transfer_table_bindings s t tx _ _ 72 ltac:(pose proof(w2n_lt hp);lia));[|split;[exact Dom|intros x V;apply Keep;right;left;exact V]|exact Tx].
intros row I;unfold tx_rows in I;cbn[List.In]in I;repeat destruct I as[<-|I];try contradiction;reflexivity|| (vm_compute;discriminate).
+split.
*apply(transfer_table_bindings s t msg _ _ 176 ltac:(pose proof(w2n_lt hp);lia));[|split;[exact Dom|intros x V;apply Keep;right;right;left;exact V]|exact Warm].
intros row[<-|[<-|[]]];vm_compute;discriminate.
*split;[|split;[exact Unique|intros b len O;destruct(Cover b len O)as[Old|New];[specialize(Bounds b len Old);lia|lia]]].
assert(Owned:Ydc s hp after((old++fresh)++warm)).
{ split;[|exact(proj2 Gr)];intros r I;destruct(proj1 Gr r I)as(Ready&Places);split;[exact Ready|].
intros b len d size Added Segment;destruct(Cover b len Added)as[Old|Fresh];[now apply Places|].
destruct Ready as(Base&Width&Wide&Live).
destruct(YcF s hp _ _ _ _ Live Base Wide d size Segment)as(_&_&End).
unfold YU;right;lia. }
apply(Yls s t hp stop _ _ Owned(proj1 Span)Dom Byte);intros r b len a I Seg Word.
apply Keep;right;right;right;exists r,b,len;auto.
Qed.
End QbAe.
Module QbAf.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QT QN QU Qao Qab.
Open Scope N_scope.
Local Opaque Yi evaluate.
Import QdP QZ.
Import asm.
Import QlW QQ QaR QfC Qqm QJ.
Import alignment.
Import Qae Qad Qbb QU Qao QZ QDs Qa6 Qaa QN QT Qnr QQ.
Import Parameters SourceSemantics.
Import QQ Qab.
Import Q7P Q2b QDs QCC QPh.
Import SourceAllocation.
Import QD2 QbAT Q7P.
Open Scope N_scope.
Local Opaque evaluate.
  Theorem Yf8D {F}(s t:state 64 F)(tab okeys onodes oord b:word 64)ocap size stride value ret hp:YnC s tab okeys onodes oord ocap size stride ->mapped s ->Yn s hp ->Ya s(strlit "t")tab ->Ya s(strlit "key")b ->FLOOKUP(locals s)(strlit "value")=Some(Val value) ->evaluate(Yh guestFn_htab_set,s)=(Some(panSem.Return ret),t) -> (forall i,List.In i[32;40;48;80] ->Yj t tab i=Yj s tab i) \/exists ns os stop cap,2<=cap/\cap<134217728/\Yj s tab 80=panSem.Word(n2w cap) /\Yf5E t tab hp ns os stop cap stride/\ Yj t tab 80=panSem.Word(n2w(2*cap)).
Proof.
intros(keys&nodes&ord&pos&next&root&tag&cap&Post&KN&Mapped&Shape&Nc&Ev&C2&Cb&Sb&Bsz&Width&An&Hi&Floor&Place)M Hp T K V Run.
destruct(Yf5Q cap stride Cb Sb)as(Fit&Large).
assert(Small:cap<dimword 64)by(change(dimword 64)with 18446744073709551616;lia).
assert(Same:forall pos' next' root' live' tag',Yf4x t tab keys nodes ord pos' next' root' size stride cap live' tag' ->forall i,List.In i[32;40;48;80] ->Yj t tab i=Yj s tab i).
{ intros pos' next' root' live' tag' Post' i I.
destruct Post as(_&Head& (_&_&_&_&_&_&_&_&Ks&Ns&_&Os) &_).
destruct Post' as(_&Head' & (_&_&_&_&_&_&_&_&Ks' &Ns' &_&Os') &_).
destruct I as[<-|[<-|[<-|[<-|[]]]]].
- rewrite(proj2 Ks),(proj2 Ks');reflexivity.
- rewrite(proj2 Ns),(proj2 Ns');reflexivity.
- rewrite(proj2 Os),(proj2 Os');reflexivity.
- rewrite(proj2(Head 80 _(or_intror(or_intror(or_introl eq_refl))))),(proj2(Head' 80 _(or_intror(or_intror(or_introl eq_refl)))));reflexivity. }
destruct(N.lt_ge_cases(w2n next)cap)as[Lt|Ge].
- destruct(Yf55 s t tab keys nodes ord pos next root b tag size stride cap value ret Post KN Mapped Shape Lt Ev Small Bsz Width M T K V Run)as(Dt& (pos' &next' &root' &tag' &Post' &_)).
left;exact(Same _ _ _ _ _ Post').
- assert(Eq:w2n next=cap)by lia.
destruct Shape as[(N1&_&_)|(Rr&Np)];[lia|].
pose proof Post as(O&Head&Lay&Rs).
destruct Floor as(h&Hpg&Lo&Up).
unfold Yn in Hp;rewrite Hp in Hpg;injection Hpg as<-.
assert(PlaceX:(w2n Yy<=w2n nodes/\w2n nodes+(cap+1)*32<=dimword 64) \/w2n nodes+(cap+1)*32<=w2n hp).
{ destruct Place as[(_&_&_&_&P1&P2)|(_&_&NO& (hp2&Hpg2&L2&_))];[left;exact(conj P1 P2)|right].
rewrite Hp in Hpg2;injection Hpg2 as<-;lia. }
assert(Small2:2*cap<dimword 64)by(change(dimword 64)with 18446744073709551616;lia).
destruct(Yf5L s t tab keys nodes ord pos next root b hp(fun i=>0<w2n i<w2n next)tag size stride cap value ret Lay Head KN Mapped Eq ltac:(lia)ltac:(lia)Small2 Bsz Width Hp Lo Up Hi An PlaceX Fit Large ltac:(intros i L;exact L)O Rr Rs M T K V Run)as(Dt& [Post'|(bit&root' &ns&os&hp' &Bb&Rr' &Arr&Post')]).
+left;exact(Same _ _ _ _ _ Post').
+right;exists ns,os,hp',cap;split;[exact C2|split;[exact Cb|]];split;[exact(proj2(Head 80 _(or_intror(or_intror(or_introl eq_refl)))))|split;[exact Arr|]].
destruct Post' as(_&Head' &_).
exact(proj2(Head' 80 _(or_intror(or_intror(or_introl eq_refl))))).
Qed.
Import QbAc QbAe QqV QlS QaQ QDs.
  Theorem Yf8E {F}(s t:state 64 F)bs tx msg fence first owns p tab keys nodes ord cap size stride b value ret:YZ s bs tx msg fence first owns ->YH p ->Yj s p 136=panSem.Word tab ->YnC s tab keys nodes ord cap size stride ->YsN tab keys nodes ord p stride cap -> (forall b len,YeP s p b len ->owns b len/\w2n msg+176<=w2n b) ->mapped s ->Ya s(strlit "t")tab ->Ya s(strlit "key")b ->FLOOKUP(locals s)(strlit "value")=Some(Val value) ->evaluate(Yh guestFn_htab_set,s)=(Some(panSem.Return ret),t) ->let after:=fun b len=>owns b len \/YeP t p b len in YZ t bs tx msg fence first after/\ (forall b len,YeP t p b len ->after b len/\w2n msg+176<=w2n b).
Proof.
intros Rt Fr P136 R Order Res M T K V Run after.
pose proof Rt as(hp&_&_&_&H&Ah&Hi&B1&B2&B3&B4&B5&_).
destruct(YpM s t hp ret M H Ah Hi Run)as(G&stop&Hs&As&Span).
pose proof Fr as(_&Roof&_);change scratchEnd with 2965299200 in Roof.
pose proof Order as(O1&O2&O3&O4&O5).
assert(K136:Yj t p 136=Yj s p 136).
{ unfold Yj;apply(Yf5T s t tab keys nodes ord b _ cap size stride value ret R M T K V Run).
- change(w2n Yy)with scratchStart;rewrite Yo by(change(dimword 64)with 18446744073709551616;lia);lia.
- unfold YGh,YtY;rewrite Yo by(change(dimword 64)with 18446744073709551616;lia);repeat split;right;lia. }
pose proof(Yf8D s t tab keys nodes ord b cap size stride value ret hp R M H T K V Run)as Cls.
assert(Cover:(forall b len,YeP t p b len ->owns b len \/(w2n hp<=w2n b/\88<=w2n b/\24<=len/\w2n b+len<=w2n stop)) /\ (forall b len,YeP t p b len ->w2n msg+176<=w2n b)).
{ split;intros b0 len(tab' &k&n&o&c&Q136&K32&N40&O48&C80&Cb&Low& -> &Len);rewrite K136,P136 in Q136;injection Q136 as<-; (destruct Cls as[Same|(ns&os&st&c0&C2&Cb0&C80s&Arr&C80t)]; [assert(Rs:YeP s p k len)by(exists tab,k,n,o,c;rewrite<-!Same by(cbn;auto);auto 12);destruct(Res _ _ Rs)as(Ow&Ml)|]).
- left;exact Ow.
- destruct Arr as(A32&A40&A48&L1&L2&L3&L4&_&_&_&Hst).
change(Yj t tab 32=panSem.Word hp)in A32;change(Yj t tab 48=panSem.Word os)in A48.
rewrite K32 in A32;injection A32 as ->;rewrite O48 in A48;injection A48 as ->.
rewrite C80 in C80t;assert(Ec:(n2w(2*c0):word 64)=n2w c)by congruence;apply(f_equal(@w2n 64))in Ec;rewrite !w2n_n2w,!N.mod_small in Ec by(change(dimword 64)with 18446744073709551616 in*;lia);subst c.
unfold Yn in Hst,Hs;rewrite Hs in Hst;injection Hst as<-.
right;lia.
- exact Ml.
- destruct Arr as(A32&_).
change(Yj t tab 32=panSem.Word hp)in A32;rewrite K32 in A32;injection A32 as ->;lia. }
destruct Cover as(Cover&Msg).
split.
- apply(Yf8C s t bs tx msg fence first hp stop owns after); [intros b0 len[Old|New];[now left|exact(Cover b0 len New)]|exact Rt|exact H|exact Hs|exact As|exact Span|exact(G(strlit "bs")(or_introl eq_refl))|exact(G(strlit "ts")(or_intror(or_introl eq_refl))) |exact(proj1(evaluate_invariants _ _ _ _ Run))|exact(proj1(proj2(proj2(evaluate_invariants _ _ _ _ Run))))|].
intros o f w Bo Fo Wo Gr a A.
destruct(Yf8B s bs tx msg fence first hp _ owns p tab keys nodes ord cap size stride Gr H Hi B1 B2 B3 B4 B5 P136 R Order Res a A)as(Al&Cl).
exact(Yf75 s t tab keys nodes ord b a cap size stride value ret R M T K V Run Al Cl).
- intros b0 len S;split;[right;exact S|exact(Msg b0 len S)].
Qed.
End QbAf.
Module QTM.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QT QN QU Qao Qab.
Open Scope N_scope.
Local Opaque Yi evaluate.
Import QdP QZ.
Import asm.
Import QlW QQ QaR QfC Qqm QJ.
Import alignment.
Import Qae Qad Qbb QU Qao Qar QZ QDs Qa6 Qaa QN QT Qnr QQ.
Import Parameters SourceSemantics.
Import QQ Qab.
Import Q2b QaS QDs QlP QT7 Qac QCC QPh.
Import SourceAllocation.
Import QD2 Q37 QbAT.
Import QbAU QlS QfI QgR Qru QbF Qar Qjc QDs.
Open Scope N_scope.
Local Opaque evaluate.
  Lemma YH7 {F}(s:state 64 F)p r b len a:YCZ s p r ->YeP s p b len ->YA b len a ->YaK(w2n a+8)(globals s).
Proof.
intros(tab&ok&on&oo&oc&size&stride&P136&R&Order&_)(tab' &k&n&o&c&Q136&K32&N40&O48&C80&Cb&Low& -> &Len) (Lo&Hi).
rewrite P136 in Q136;injection Q136 as<-.
destruct R as(keys&nodes&ord&pos&next&root&tag&cap& (O0&Head&Lay&Rs) &_&_&_&_&_&_&Cb' &_&_&_&_&_&_&Place).
pose proof Lay as(_&_&_&_&_&_&_&_&Ks&Ns&_&Os).
rewrite(proj2 Ns)in N40;injection N40 as<-;rewrite(proj2 Os)in O48;injection O48 as<-.
rewrite(proj2(Head 80 _(or_intror(or_intror(or_introl eq_refl)))))in C80;injection C80 as Eq.
rewrite !N.mod_small in Eq by(change(dimword 64)with 18446744073709551616 in*;lia);subst c.
destruct Place as[(_&_&_&_&Hl&_)|(_&_&_&h&H&Bound&Top)].
- exfalso;change(w2n Yy)with scratchStart in Hl;lia.
- exists h;split;[exact H|split;[lia|exact Top]].
Qed.
  Theorem Yf8F {F}(s t:state 64 F)root stack ev rec tail tab keys nodes ord cap size stride b value ret hp:nested_frames root stack((ev,rec)::tail) ->Yzu s tail ->Yn s hp ->YnC s tab keys nodes ord cap size stride ->YsN tab keys nodes ord ev stride cap ->mapped s ->Ya s(strlit "t")tab ->Ya s(strlit "key")b ->FLOOKUP(locals s)(strlit "value")=Some(Val value) -> (forall p r b len,List.In(p,r)tail ->YeP s p b len ->forall a,YA b len a ->YPg s tab stride a) ->evaluate(Yh guestFn_htab_set,s)=(Some(panSem.Return ret),t) ->Yzu t tail.
Proof.
intros N Pk Hp R Order M T K V Sep Run.
destruct(Yf5S s t tab keys nodes ord b cap size stride value ret R M T K V Run)as(_&Dom).
pose proof Order as(O1&O2&O3&O4&O5).
apply(Yf8A s t root stack ev rec tail hp N Pk Hp Dom).
- intros low A;exact(YHv low s t _ M A Run I).
- intros a A;apply(Yf5T s t tab keys nodes ord b a cap size stride value ret R M T K V Run).
+destruct(YaM _ _ _ N)as((Fe&_) &_);pose proof Fe as(Pf&_);change(w2n Yy)with scratchStart;change(scratchStart<=w2n ev)in Pf;lia.
+unfold YGh,YtY;repeat split;right;lia.
- intros p r b0 len In Rs a Cw.
exact(Yf75 s t tab keys nodes ord b a cap size stride value ret R M T K V Run(YH7 s p r b0 len a(Yfg s p r(Pk p r In))Rs Cw) (Sep p r b0 len In Rs a Cw)).
Qed.
  Theorem Yf8G {F}(s t:state 64 F)root stack ev rec tail tab keys nodes ord cap size stride b value ret:nested_frames root stack((ev,rec)::tail) ->Yzu s tail ->YnC s tab keys nodes ord cap size stride ->YsN tab keys nodes ord ev stride cap ->mapped s ->Ya s(strlit "t")tab ->Ya s(strlit "key")b ->FLOOKUP(locals s)(strlit "value")=Some(Val value) -> (forall p r b len,List.In(p,r)tail ->YeP s p b len ->forall a,YA b len a ->YPg s tab stride a) ->evaluate(Yh guestFn_htab_set,s)=(Some(panSem.Return ret),t) ->forall p r b0 len,List.In(p,r)tail ->YeP t p b0 len ->forall a,YA b0 len a ->YPg t tab stride a.
Proof.
intros N Pk R Order M T K V Sep Run p r b0 len In Rt a Cw.
pose proof Order as(O1&O2&O3&O4&O5).
destruct(Ymt _ _ _ _ _ N p r In)as(Above&Fr).
pose proof(Yfg s p r(Pk p r In))as(tab' &ok&on&oo&oc&size' &stride' &P136&R' &Order' &_&Rb&_).
pose proof Order' as(Q1&Q2&Q3&Q4&Q5).
pose proof Fr as(_&Roof&_);change scratchEnd with 2965299200 in Roof.
destruct(YaM _ _ _ N)as((Fe0&Gap0&_) &_).
assert(Keep:forall x,w2n ev+280<=w2n x ->w2n x<w2n p+280 ->memory t x=memory s x).
{ intros x A B;apply(Yf5T s t tab keys nodes ord b x cap size stride value ret R M T K V Run).
- destruct(YaM _ _ _ N)as((Fe&_) &_);pose proof Fe as(Pf&_);change(w2n Yy)with scratchStart;change(scratchStart<=w2n ev)in Pf;lia.
- destruct(YaM _ _ _ N)as((Fe&Gap&_) &_).
unfold YGh,YtY;repeat split;right;lia. }
assert(Hdr:forall i,i<=136 ->Yj t tab' i=Yj s tab' i/\Yj t p i=Yj s p i).
{ intros i I;unfold Yj;split;apply Keep;rewrite Yo by(change(dimword 64)with 18446744073709551616;lia);lia. }
assert(Rs:YeP s p b0 len).
{ destruct Rt as(tb&k&n&o&c&Q136&K32&N40&O48&C80&Cb&Low& -> &Len).
rewrite(proj2(Hdr 136 ltac:(lia)))in Q136;rewrite P136 in Q136;injection Q136 as<-.
rewrite(proj1(Hdr 32 ltac:(lia)))in K32;rewrite(proj1(Hdr 40 ltac:(lia)))in N40;rewrite(proj1(Hdr 48 ltac:(lia)))in O48;rewrite(proj1(Hdr 80 ltac:(lia)))in C80.
exists tab',k,n,o,c;repeat split;first[assumption|reflexivity|lia]. }
exact(Yf79 s t tab keys nodes ord b a cap size stride value ret R M T K V Run(YH7 s p r b0 len a(Yfg s p r(Pk p r In))Rs Cw) (Sep p r b0 len In Rs a Cw)).
Qed.
Import QlP QT7 Q37 Qbv.
    Theorem Yf8H {F}(s t:state 64 F)ev rec tab rv:mapped s ->YH ev ->Ya s(strlit "dst")tab ->Yj s ev 136=panSem.Word tab ->YcC s ev rec ->evaluate(Yh guestFn_htab_union_into,s)=(Some(panSem.Return rv),t) ->YcC t ev rec.
Proof.
intros M Fr Dst P136 Pk Run.
set(P:=fun st:state 64 F=>YcC st ev rec/\Yj st ev 136=panSem.Word tab).
enough(H:P(Yl t))by exact(proj1 H).
refine(YbkQ s P(proj1 M)_ t rv Run(conj Pk P136)).
intros entry finish v At Set_(Pe&Q136).
destruct(YbkW s entry tab(proj1 M)Dst At)as(caller&key&val&_&T&K&V&_).
pose proof(path_mapped _ _ _ _ M At)as Me.
assert(Tl:Ya entry(strlit "t")(Y8(memory entry)ev 136)).
{ unfold Y8;change(memory entry(ev+n2w 136)%w)with(Yj(Yl entry)ev 136);rewrite Q136;exact T. }
pose proof(Yf86 entry finish ev rec key(Word val)v Pe Me Fr Tl K V Set_)as Pf.
split;[exact Pf|].
destruct Pf as(tab' &_&_&_&_&_&_&P' &_).
destruct Pe as(tab0&k0&n0&o0&c0&z0&st0&P0&R0&O0&_).
change(Yj entry ev 136=panSem.Word tab)in Q136;change(Yj entry ev 136=panSem.Word tab0)in P0;rewrite Q136 in P0;injection P0 as E0;subst tab0.
destruct(Yf5S entry finish tab _ _ _ key _ _ _(Word val)v R0 Me T K V Set_)as(_&_).
pose proof O0 as(_&_&_&_&Top).
pose proof Fr as(_&Roof&_);change scratchEnd with 2965299200 in Roof.
change(memory finish(ev+n2w 136)%w=panSem.Word tab);rewrite(Yf5T entry finish tab _ _ _ key _ _ _ _(Word val)v R0 Me T K V Set_);[exact Q136| |].
- change(w2n Yy)with scratchStart;rewrite Yo by(change(dimword 64)with 18446744073709551616;lia);pose proof O0 as(L1&L2&L3&L4&L5);lia.
- unfold YGh,YtY;rewrite Yo by(change(dimword 64)with 18446744073709551616;lia);pose proof O0 as(_&A1&A2&A3&A4);repeat split;right;lia.
Qed.
End QTM.
Module QAk.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QT QN QU Qao Qab.
Open Scope N_scope.
Local Opaque Yi evaluate.
Import QdP QZ.
Import asm.
Import QlW QQ QaR QfC Qqm QJ.
Import alignment.
Import Qae Qad Qbb QU Qao Qar QZ Qa6 Qaa QN QT Qnr QQ.
Import Parameters SourceSemantics.
Import QQ Qab.
Import Q2b QaS QPh.
Import SourceAllocation.
Import QD2 Q37.
Import QlS QfI QgR Qru QbF Qar.
Import QTM Qa3 Qwk QGI.
Open Scope N_scope.
Local Opaque evaluate.
Lemma Yf8I {F}(s:state 64 F)tab ok on oo oc size stride:YnC s tab ok on oo oc size stride ->Yj s tab 8=panSem.Word(n2w stride) /\stride<1048576.
Proof.
intros(keys&nodes&ord&pos&next&root&tag&cap& (O&Head&_) &_&_&_&_&_&_&_&Sb&_).
split;[exact(proj2(Head 8 _(or_intror(or_intror(or_intror eq_refl)))))|exact Sb].
Qed.
  Definition Yf8J {F}(s:state 64 F)(ev:word 64)(tail:list(word 64*word 64)):=forall tab stride,Yj s ev 136=panSem.Word tab ->Yj s tab 8=panSem.Word(n2w stride) ->stride<1048576 ->forall p r b len,List.In(p,r)tail ->YeP s p b len ->forall a,YA b len a ->YPg s tab stride a.
Definition YuS {F}(s:state 64 F)(ev rec:word 64)(tail:list(word 64*word 64)):=YcC s ev rec/\Yzu s tail/\Yf8J s ev tail.
Lemma Yf8K {F}(s:state 64 F)ev tail tab keys nodes ord cap size stride:Yf8J s ev tail ->Yj s ev 136=panSem.Word tab ->YnC s tab keys nodes ord cap size stride ->forall p r b len,List.In(p,r)tail ->YeP s p b len ->forall a,YA b len a ->YPg s tab stride a.
Proof. intros Sep P136 R;destruct(Yf8I s tab keys nodes ord cap size stride R)as(S8&Sb);exact(Sep tab stride P136 S8 Sb). Qed.
  Theorem Yf8L {F}(s t:state 64 F)root stack ev rec tail hp:nested_frames root stack((ev,rec)::tail) ->YuS s ev rec tail ->Yn s hp ->memaddrs t=memaddrs s ->(forall low,YaK low(globals s) ->YaK low(globals t)) -> (forall a,w2n rec+104<=w2n a ->memory t a=memory s a) -> (forall p r b len,List.In(p,r)((ev,rec)::tail) ->YeP s p b len ->forall a,YA b len a ->memory t a=memory s a) ->YuS t ev rec tail.
Proof.
intros N(Act&Tl&Sep)Hp Dom Mono High Seg.
destruct(YaM _ _ _ N)as((Fe&Gap&_) &_).
split;[|split].
- apply(Yoi s t ev rec Act Dom Mono).
intros a A;destruct(Yf7s s ev rec hp(Yfg s ev rec Act)Hp Fe a A)as[H|H].
+destruct(YKS s ev rec hp a(Yfg s ev rec Act)Fe Hp A H)as(b&len&Rs&Cw).
exact(Seg ev rec b len(or_introl eq_refl)Rs a Cw).
+exact(High a H).
- apply(Yf8A s t root stack ev rec tail hp N Tl Hp Dom Mono).
+intros a A;apply High;lia.
+intros p r b len In;exact(Seg p r b len(or_intror In)).
- intros tab stride T136 T8 Sb p r b len In Rt a Cw.
destruct(Ymt _ _ _ _ _ N p r In)as(Above&Fr).
pose proof Act as(tab0&k0&n0&o0&c0&z0&st0&P136&R0&O0&_&Rb&_).
pose proof O0 as(O1&O2&O3&O4&O5).
pose proof Fe as(_&Roof&_);change scratchEnd with 2965299200 in Roof.
assert(E136:Yj t ev 136=Yj s ev 136)by(unfold Yj;apply High;rewrite Yo by(change(dimword 64)with 18446744073709551616;lia);lia).
rewrite E136,P136 in T136;injection T136 as<-.
assert(Hdr:forall i,i<88 ->Yj t tab0 i=Yj s tab0 i)by(intros i I;unfold Yj;apply High;rewrite Yo by(change(dimword 64)with 18446744073709551616;lia);lia).
rewrite Hdr in T8 by lia.
pose proof(Yfg s p r(Tl p r In))as(tab' &ok&on&oo&oc&size' &stride' &Q136&R' &Order' &_&Rb' &_).
pose proof Order' as(Q1&Q2&Q3&Q4&Q5).
pose proof Fr as(_&Roof' &_);change scratchEnd with 2965299200 in Roof'.
assert(KH:forall i,i<=136 ->Yj t tab' i=Yj s tab' i/\Yj t p i=Yj s p i).
{ intros i I;unfold Yj;split;apply High;rewrite Yo by(change(dimword 64)with 18446744073709551616;lia);lia. }
assert(Rs:YeP s p b len).
{ destruct Rt as(tb&k&n&o&c&R136&K32&N40&O48&C80&Cb&Low& -> &Len).
rewrite(proj2(KH 136 ltac:(lia)))in R136;rewrite Q136 in R136;injection R136 as<-.
rewrite(proj1(KH 32 ltac:(lia)))in K32;rewrite(proj1(KH 40 ltac:(lia)))in N40;rewrite(proj1(KH 48 ltac:(lia)))in O48;rewrite(proj1(KH 80 ltac:(lia)))in C80.
exists tab',k,n,o,c;repeat split;first[assumption|reflexivity|lia]. }
exact(Yf84 s t tab0 stride a Hdr(Sep tab0 stride P136 T8 Sb p r b len In Rs a Cw)).
Qed.
  Theorem YUg {F}(s t:state 64 F)root stack ev rec tail hp:nested_frames root stack((ev,rec)::tail) ->YuS s ev rec tail ->Yn s hp ->memaddrs t=memaddrs s ->(forall low,YaK low(globals s) ->YaK low(globals t)) -> (forall a,Yep s ev a ->memory t a=memory s a) -> (forall a,w2n ev+280<=w2n a ->memory t a=memory s a) -> (forall p r b len,List.In(p,r)tail ->YeP s p b len ->forall a,YA b len a ->memory t a=memory s a) ->YuS t ev rec tail.
Proof.
intros N(Act&Tl&Sep)Hp Dom Mono Own High Seg.
destruct(YaM _ _ _ N)as((Fe&Gap&_) &_).
split;[exact(Yoi s t ev rec Act Dom Mono Own)|split].
- exact(Yf8A s t root stack ev rec tail hp N Tl Hp Dom Mono High Seg).
- intros tab stride T136 T8 Sb p r b len In Rt a Cw.
destruct(Ymt _ _ _ _ _ N p r In)as(Above&Fr).
pose proof Act as(tab0&k0&n0&o0&c0&z0&st0&P136&R0&O0&_&Rb&_).
pose proof O0 as(O1&O2&O3&O4&O5).
pose proof Fe as(_&Roof&_);change scratchEnd with 2965299200 in Roof.
assert(E136:Yj t ev 136=Yj s ev 136)by(unfold Yj;apply Own;left;exists tab0;split;[exact P136|right;left;reflexivity]).
rewrite E136,P136 in T136;injection T136 as<-.
assert(Hdr:forall i,i<88 ->Yj t tab0 i=Yj s tab0 i).
{ intros i I;unfold Yj;apply Own;left;exists tab0;split;[exact P136|right;right;left].
rewrite Yo by(change(dimword 64)with 18446744073709551616;lia);lia. }
rewrite Hdr in T8 by lia.
pose proof(Yfg s p r(Tl p r In))as(tab' &ok&on&oo&oc&size' &stride' &Q136&R' &Order' &_&Rb' &_).
pose proof Order' as(Q1&Q2&Q3&Q4&Q5).
pose proof Fr as(_&Roof' &_);change scratchEnd with 2965299200 in Roof'.
assert(KH:forall i,i<=136 ->Yj t tab' i=Yj s tab' i/\Yj t p i=Yj s p i).
{ intros i I;unfold Yj;split;apply High;rewrite Yo by(change(dimword 64)with 18446744073709551616;lia);lia. }
assert(Rs:YeP s p b len).
{ destruct Rt as(tb&k&n&o&c&R136&K32&N40&O48&C80&Cb&Low& -> &Len).
rewrite(proj2(KH 136 ltac:(lia)))in R136;rewrite Q136 in R136;injection R136 as<-.
rewrite(proj1(KH 32 ltac:(lia)))in K32;rewrite(proj1(KH 40 ltac:(lia)))in N40;rewrite(proj1(KH 48 ltac:(lia)))in O48;rewrite(proj1(KH 80 ltac:(lia)))in C80.
exists tab',k,n,o,c;repeat split;first[assumption|reflexivity|lia]. }
exact(Yf84 s t tab0 stride a Hdr(Sep tab0 stride P136 T8 Sb p r b len In Rs a Cw)).
Qed.
Import QGI QOh QgR.
  Theorem YTt {F}(s:state 64 F)(ev rec base:word 64)cap(hp:word 64):YCZ s ev rec ->YH ev ->Yn s hp ->scratchStart<=w2n base ->w2n base+32*cap<=w2n ev -> (forall l,Yj s ev 88=panSem.Word l ->w2n l+24<=w2n base) \/w2n base+32*cap<=w2n rec+104 ->forall a,Yep s ev a ->w2n a+8<=w2n base \/w2n base+32*cap<=w2n a.
Proof.
intros(tab&keys&nodes&ord&c&size&stride&P136&R&Order&Own&Rb&Lh)Fr Hp Lo Hi Place a A.
pose proof Fr as(_&Roof&_);change scratchEnd with 2965299200 in Roof.
pose proof Order as(O1&O2&O3&O4&O5).
destruct Own as(l&data&count&cp&L88&_&Sl&Lp&_).
pose proof(Lh l L88)as Tl.
assert(Pl:w2n l+24<=w2n base \/w2n base+32*cap<=w2n rec+104)by(destruct Place as[P|P];[left;exact(P l L88)|right;exact P]).
assert(Off:forall i,i<=136 ->w2n(ev+n2w i)%w=w2n ev+i)by(intros i B;apply Yo;change(dimword 64)with 18446744073709551616;lia).
pose proof(ready_heap s tab keys nodes ord c size stride R)as(h&Hh&Hl).
unfold Yn in Hh,Hp;rewrite Hp in Hh;injection Hh as<-;change(w2n Yy)with scratchStart in Hl.
destruct A as[(t' &T' &D)|(l' &L' &i&I& ->)].
- rewrite P136 in T';injection T' as<-.
destruct D as[->|[->|B]];[right;rewrite Off by lia;lia|right;rewrite Off by lia;lia|].
destruct(Y7j s ev hp tab keys nodes ord c size stride Hp R Order a B)as[H|H].
+left;lia.
+destruct(Yf7r s ev hp tab keys nodes ord c size stride Hp R Order a B)as[H2|H2];lia.
- rewrite L88 in L';injection L' as<-.
destruct I as[<-|[<-|[<-|[]]]];rewrite Yo by(change(dimword 64)with 18446744073709551616;lia);lia.
Qed.
Import QLw QdO QbZ.
  Theorem Yf8M {F}(s t:state 64 F)root stack ev rec tail i j sp hp rv:nested_frames root stack((ev,rec)::tail) ->YuS s ev rec tail ->Yn s hp ->mapped s ->Ya s(strlit "i")i ->Ya s(strlit "j")j ->Yj s ev 16=panSem.Word sp ->w2n i<w2n sp ->w2n j<w2n sp ->YaB s ev rec -> (forall base cap,Yj s ev 8=panSem.Word base ->Yj s ev 232=panSem.Word cap -> (forall l,Yj s ev 88=panSem.Word l ->w2n l+24<=w2n base) \/w2n base+32*w2n cap<=w2n rec+104) ->evaluate(Yh guestFn_stack_swap_positions,s)=(Some(panSem.Return rv),t) ->YuS t ev rec tail.
Proof.
intros N Ps Hp M I J Height Li Lj((Ev&R&Empty&Placed) &Bank&Record)Place Run.
destruct(YaM _ _ _ N)as((Fe&Gap&_) &_).
destruct Placed as(b&h&c&fp&top&B&H&C&Size&Limit&Floor&Fit&Top&Fpt&Lo&Order&End).
rewrite Height in H;injection H as<-.
destruct(Ye08 s t ev i j sp b c rv M Fe Ev I J Height B Fit Size Li Lj Run)as(G&Keep).
pose proof Ps as(Act&Tl&_).
apply(YUg s t root stack ev rec tail hp N Ps Hp).
- exact(proj1(evaluate_invariants _ _ _ _ Run)).
- intros low A;unfold YaK in*;rewrite G;exact A.
- intros a A;apply Keep;unfold Ymu.
destruct(YTt s ev rec b(w2n c)hp(Yfg s ev rec Act)Fe Hp Floor Fit(Place b c B C)a A)as[X|X];lia.
- intros a A;apply Keep;unfold Ymu;lia.
- intros p r b0 len In Rs a Cw;apply Keep;unfold Ymu.
destruct(YH7 s p r b0 len a(Yfg s p r(Tl p r In))Rs Cw)as(h2&H2&Lo2&Hi2).
change(w2n Yy)with scratchStart in Hi2;left;lia.
Qed.
End QAk.
Module QbAg.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QT QN QU QZ Q2w Qax QVU QaH QaM QpZ Qam QQ Qa6 Qao Qaa QbL Q4u QSR Qcc.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics.
Import asm.
Import panLang.
Import QT QN QU Qa1 Qam Qax QjF QbJ QdA QZ QrT Qc1 QaM QaH QlW Qao Qa6.
Import MessageFields QjM Qaa.
Import alignment.
Import QGW.
Import QQ QbL QVU QaAI QaAL Qa5s QaAM.
Open Scope N_scope.
Local Opaque evaluate Yi.
  Theorem Yf8N {F}(s t:state 64 F)fp sp e msg rv:mapped s ->FLOOKUP(globals s)YBv=Some(ValWord fp) ->FLOOKUP(globals s)scratch_key=Some(ValWord sp) ->w2n fp<=w2n sp ->w2n sp<=w2n e ->Ya s(strlit "e")e ->Ya s(strlit "msg")msg ->w2n e+280<=dimword 64 ->evaluate(after_bitmap,s)=(Some(panSem.Return rv),t) ->exists l,Yj t e 88=panSem.Word l/\w2n l+24<=w2n sp.
Proof.
intros M Fp Sp Ord Ceiling Ev Mg Room Run.
destruct(Ybd _ _ _ _ _ _ _ _ Run)as(args&b&ls&sh&ret&z&last& [= <-] &Look&Call&Body& ->).
assert(Fn:FLOOKUP Yi(strlit "lst_new_scratch")=Some([(strlit "esz",One);(strlit "cap",One)],(Yh guestFn_lst_new_scratch,One)))by(vm_compute;reflexivity).
unfold lookup_code in Look;rewrite(proj1 M),Fn in Look;destruct(_&&_)%bool in Look;[injection Look as<- <- <-|discriminate Look].
lazymatch type of Call with evaluate(_,?en)=_=>destruct(YcN6 en z fp sp ret(proj1 M)eq_refl eq_refl Fp Sp Ord Call)as(l&data& -> &Floor&Buf&Header&Fz&Sz&D&N&Cap)end.
destruct(YcY _ _ _ _ _ _ Body)as(u&Store&Tail).
lazymatch type of Store with evaluate(_,?st)=_=>set(entry:=st)in Store end.
assert(Ptr:Ya entry(strlit "e")e/\Ya entry(strlit "logs")l/\Ya entry(strlit "msg")msg)by(unfold entry,Ya;cbn[locals set_var set_locals];rewrite !FLOOKUP_UPDATE;auto).
destruct Ptr as(Base&Logs&Mge).
destruct(YbS entry u _(Var Local(strlit "logs"))_ _(Ybh entry _ e(n2w 88)Base)Logs Store)as(_&Pub&Other).
destruct(Ybl _ _ _ _ Store)as(Loc&Gl).
assert(Eu:Ya u(strlit "e")e)by(unfold Ya;rewrite Loc;exact Base).
assert(Au:scratch_below u fp data)by(exists data;rewrite Gl;exact(conj Fz(conj Sz(conj Floor(N.le_refl _))))).
assert(Mu:mapped u)by(exact(YI _ _ _ _ Store(YI _ _ _ _ Call M))).
exists l;split;[|lia].
change(memory last(e+n2w 88)%w=panSem.Word l);rewrite(proj2(YcND u last fp data e(e+n2w 88)%w rv Mu Au Eu Room ltac:(rewrite Yo by lia;lia)Tail)).
exact Pub.
Qed.
  Theorem Yf8O {F}(s t:state 64 F)e msg fp sp ret:mapped s ->Ya s(strlit "e")e ->Ya s(strlit "msg")msg ->FLOOKUP(globals s)(strlit "frame_mem_ptr")=Some(ValWord fp) ->FLOOKUP(globals s)(strlit "scratch_ptr")=Some(ValWord sp) ->w2n fp<=w2n sp ->w2n sp<=w2n e ->w2n e+280<=dimword 64 ->evaluate(after_header,s)=(Some(panSem.Return ret),t) ->exists l,Yj t e 88=panSem.Word l/\w2n l+24<=w2n sp.
Proof.
intros Map De Sr Fp Sp Order Below Room E;pose proof(proj1 Map)as C.
destruct(Ybd _ _ _ _ _ _ _ _ E)as(vs&pc&ls&sh&rv&z&last&Args&L&Call&Tail& ->).
change(extra.OPT_MMAP(eval s) [panLang.Load One(source_slot 112);panLang.Load One(source_slot 120)]=Some vs)in Args.
cbn[extra.OPT_MMAP]in Args;destruct(eval s(panLang.Load One(source_slot 112)))as[codeval|]in Args;try discriminate Args.
cbn[eval]in Args;unfold source_slot in Args;rewrite(Ybh s _ _(n2w 120)Sr)in Args;cbn[ValWord mem_load mem_load_f is_wf_shape]in Args.
destruct(classical_dec _)as[Accessible|]in Args;try discriminate Args;destruct(memory s(msg+n2w 120)%w)as[len]in Args;injection Args as<-.
assert(Fn:FLOOKUP Yi(strlit "compute_jumpdests")=Some([(strlit "code",One);(strlit "n",One)],(Yh guestFn_compute_jumpdests,One)))by(vm_compute;reflexivity).
unfold lookup_code in L;rewrite C,Fn in L;destruct(_&&_)%bool in L;[injection L as<- <- <-|discriminate L].
lazymatch type of Call with evaluate(_,?st)=_=>set(entry:=st)in Call end.
pose proof(YbUw entry z len rv Map eq_refl Call)as Fit.
destruct(Y2Y entry z len fp sp rv C ltac:(reflexivity)Fit Fp Sp Order Call)as(bm& -> &Low&Size&Gl&Mem).
lazymatch type of Tail with evaluate(_,?st)=_=>set(next:=st)in Tail end.
assert(Ptrs:Ya next(strlit "e")e/\ Ya next(strlit "msg")msg/\ Ya next(strlit "jd")bm)by(unfold next,Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;repeat split;auto).
destruct Ptrs as[En[Mn Jd]];destruct(YcY _ _ _ _ _ _ Tail)as(u&Put&End).
destruct(Ybl _ _ _ _ Put)as(Lu&Gu).
assert(Eu:Ya u(strlit "e")e)by(unfold Ya;rewrite Lu;exact En).
assert(Mu:Ya u(strlit "msg")msg)by(unfold Ya;rewrite Lu;exact Mn).
assert(MapU:mapped u)by(exact(YI _ _ _ _ Put(YI _ _ _ _ Call Map:mapped next))).
assert(Fu:FLOOKUP(globals u)YBv=Some(ValWord fp)).
{ rewrite Gu;change(globals next)with(globals z);rewrite Gl,FLOOKUP_UPDATE;exact Fp. }
assert(Su:FLOOKUP(globals u)scratch_key=Some(ValWord bm)).
{ rewrite Gu;change(globals next)with(globals z);rewrite Gl,FLOOKUP_UPDATE;reflexivity. }
destruct(Yf8N u last fp bm e msg ret MapU Fu Su Low ltac:(lia)Eu Mu Room End)as(l&Pl&Hl).
exists l;split;[exact Pl|lia].
Qed.
Import QT QN QU Qa1 Qam Qax QjF QbJ QdA QZ QrT Qc1 QaM QaH QlW Qao Qa6.
Import MessageFields QjM Qaa.
Import QGW QTx QQ Ql5 Qa64 QbL QaAM QaAI QaAN QaAJ.
  Theorem Yf8P {F} (s t:state 64 F)e msg sm fm ret:mapped s ->empty_word s ->child_arena s e ->Ya s(strlit "e")e ->Ya s(strlit "msg")msg ->Ya s(strlit "stack_mark")sm ->Ya s(strlit "mem_mark")fm ->aligned 3 e ->w2n e+280<=dimword 64 ->evaluate(YaMb,s)=(Some(panSem.Return ret),t) ->exists base,w2n base+1024<=w2n e/\child_arena t base/\Yj t e 8=panSem.Word base/\Yj t e 16=panSem.Word(n2w 0) /\Yj t e 232=panSem.Word(n2w 32) /\Yj t e 128=panSem.Word(n2w 0) /\ exists l,Yj t e 88=panSem.Word l/\w2n l+24<=w2n base.
Proof.
intros Map Empty Arena De Sr Sm Fm Align Bounds E;pose proof(proj1 Map)as C.
destruct(Yre _ _ _ _ _ _ E)as(vs&pc&ls&sh&rv&z&A&L&Clear&Body).
cbn[extra.OPT_MMAP eval]in A;rewrite De in A;injection A as<-.
pose proof(fresh_frame_zero_words _ _ _ _ _ _ _ C L Align Bounds Clear)as Cleared.
pose proof(Cleared 2 ltac:(lia))as Fresh;pose proof(Cleared 16 ltac:(lia))as FreshOutput.
destruct(Y65 s z 280 e _ _ _ _ ltac:(vm_compute;reflexivity)eq_refl C L Align ltac:(lia)Clear)as(Gz&Clean).
pose proof(evaluate_code_invariant _ _ _ _ Clear)as Cz.
change(code z=code s)in Cz.
destruct(Ybd _ _ _ _ _ _ _ _ Body)as(args&pc2&ls2&sh2&ptr&v&endstate&A2&L2&Alloc&Stores& ->).
change(Some[ValWord(n2w 1024)]=Some args)in A2;injection A2 as<-.
unfold lookup_code in L2;change(code(set_locals(locals s)z))with(code z)in L2;rewrite Cz,C,YzO in L2.
destruct(_&&_)%bool in L2;[injection L2 as<- <- <-|discriminate L2].
pose proof(evaluate_code_invariant _ _ _ _ Alloc)as Cv.
apply(Yy4(n2w 1024)_ _ _)in Alloc;[|exact(eq_trans Cz C)|reflexivity].
destruct Alloc as(hi&low&Hi&Low&Avail&Cap& -> &Mem&Gl).
set(stack:=YqK(n2w 1024)hi)in*.
lazymatch type of Stores with evaluate(_,?st)=_=>set(entry:=st)in Stores end.
assert(Keys:Ya entry(strlit "e")e/\ Ya entry(strlit "msg")msg/\ Ya entry(strlit "mem_mark")fm/\ Ya entry(strlit "stack_mark")sm/\ Ya entry(strlit "stk")stack)by(unfold entry,Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;repeat split;auto).
destruct Keys as(De0&Sr0&Fm0&Sm0&Stk).
destruct(YcY _ _ _ _ _ _ Stores)as(x&Put&T1).
destruct(Ybl _ _ _ _ Put)as[Lx Gx].
destruct(YbS entry x _(local_arg "stack_mark")_ sm(Ybh _ _ _(n2w 208)De0)Sm0 Put)as(_&W208&Ox).
assert(Kx:Ya x(strlit "e")e/\ Ya x(strlit "stk")stack)by(unfold Ya;rewrite Lx;auto).
destruct Kx as[Ex Sx].
destruct(YcY _ _ _ _ _ _ T1)as(y&Put8&T2).
destruct(Ybl _ _ _ _ Put8)as(Ly&Gy).
destruct(YbS x y _(local_arg "stk")_ stack(Ybh _ _ _(n2w 8)Ex)Sx Put8)as(_&W8&Oy).
assert(Ey:Ya y(strlit "e")e)by(unfold Ya;rewrite Ly;exact Ex).
destruct(YcY _ _ _ _ _ _ T2)as(w&Put232&Tail).
destruct(Ybl _ _ _ _ Put232)as(Lw&Gw).
destruct(YbS y w _(panLang.Const(n2w 32))_(n2w 32) (Ybh _ _ _(n2w 232)Ey)eq_refl Put232)as(_&W232&Ow).
assert(Keys:Ya w(strlit "e")e/\ Ya w(strlit "msg")msg/\ Ya w(strlit "mem_mark")fm)by(unfold Ya;rewrite Lw,Ly,Lx;auto).
destruct Keys as(Ew&Sw&Fw).
assert(Cell:Yj w e 208=panSem.Word sm).
{ unfold Yj;rewrite Ow,Oy;[exact W208|..];intro Eq;apply(f_equal w2n)in Eq;rewrite !Yo in Eq by lia;lia. }
assert(Cw:code w=Yi).
{ pose proof(evaluate_code_invariant _ _ _ _ Tail)as Last.
pose proof(evaluate_code_invariant _ _ _ _ Stores)as Earlier.
rewrite Last in Earlier;exact(eq_trans Earlier(eq_trans Cv(eq_trans Cz C))). }
assert(Mw:mapped w)by(exact(YawK _ _ _ _ Tail(YI _ _ _ _ E Map))).
destruct(YbUp _ _ _ _ _ _ _ Cw Ew Sw Fw Cell Bounds Tail)as(u&last&R208&R224&Keep&MapU&Eu&Mu& (q&sp&Gu&Spw&Order) &Out& -> &End).
assert(Size:w2n stack+1024<=w2n e).
{ destruct Arena as(f&p&Fp&Sp&Ord&Bnd);change(FLOOKUP(globals z)(strlit "scratch_ptr")=Some(ValWord hi))in Hi;change(FLOOKUP(globals z)(strlit "frame_mem_ptr")=Some(ValWord low))in Low;rewrite Gz,Sp in Hi;rewrite Gz,Fp in Low;injection Hi as<-;injection Low as<-;specialize(Cap Ord);change(w2n stack+1024<=w2n p)in Cap;lia. }
assert(Au:child_arena u e).
{ destruct Arena as(oldfp&oldsp&Gfp&Gsp&Ordered&Below).
change(FLOOKUP(globals z) (strlit "scratch_ptr")=Some(ValWord hi))in Hi.
change(FLOOKUP(globals z) (strlit "frame_mem_ptr")=Some(ValWord low))in Low.
rewrite Gz,Gsp in Hi;injection Hi as<-;rewrite Gz,Gfp in Low;injection Low as<-.
specialize(Cap Ordered);change(w2n stack+1024<=w2n oldsp)in Cap.
assert(Gs:globals w=globals z|+ (strlit "scratch_ptr",ValWord stack))by(rewrite Gw,Gy,Gx;exact Gl).
rewrite Gs,FLOOKUP_UPDATE in Spw;injection Spw as<-.
exists q,stack;rewrite Gu,!FLOOKUP_UPDATE,Gs,FLOOKUP_UPDATE;repeat split;try reflexivity;lia. }
assert(EmptyU:empty_word u).
{ destruct Empty as[v0 V0];exists v0;rewrite Gu,FLOOKUP_UPDATE,Gw,Gy,Gx;change(globals entry)with(globals v);rewrite Gl,FLOOKUP_UPDATE;change(globals(set_locals _(dec_clock _)))with(globals z);rewrite Gz;exact V0. }
destruct Au as(lowF&hiF&Fptr&Sptr&Ord&Bound).
assert(W16:Yj w e 16=panSem.Word(n2w 0)).
{ unfold Yj;rewrite Ow,Oy,Ox;[change(memory v(e+n2w 16)%w=panSem.Word(n2w 0));rewrite Mem;exact Fresh|..];intro Eq;apply WORD_EQ_ADD_LCANCEL in Eq;discriminate Eq. }
assert(W128:Yj w e 128=panSem.Word(n2w 0)).
{ unfold Yj;rewrite Ow,Oy,Ox;[change(memory v(e+n2w 128)%w=panSem.Word(n2w 0));rewrite Mem;exact FreshOutput|..];intro Eq;apply WORD_EQ_ADD_LCANCEL in Eq;discriminate Eq. }
pose proof(YbUy _ _ _ _ _ _ _(MapU Mw)EmptyU Eu Mu Fptr Sptr Ord Bound Bounds End)as[FinalArena K].
assert(SpStack:FLOOKUP(globals u)(strlit "scratch_ptr")=Some(ValWord stack)).
{ rewrite Gu,FLOOKUP_UPDATE,Gw,Gy,Gx;change(globals entry)with(globals v);rewrite Gl,FLOOKUP_UPDATE;reflexivity. }
rewrite Sptr in SpStack;injection SpStack as ->.
destruct(Yf8O u last e msg lowF stack ret(MapU Mw)Eu Mu Fptr Sptr Ord Bound Bounds End)as(l&L88&Lb).
exists stack;split;[exact Size|];split;[exists lowF;exact FinalArena|].
change(Yj last e 8=panSem.Word stack/\Yj last e 16=panSem.Word(n2w 0) /\Yj last e 232=panSem.Word(n2w 32) /\Yj last e 128=panSem.Word(n2w 0) /\ exists l,Yj last e 88=panSem.Word l/\w2n l+24<=w2n stack).
cut(Yj last e 8=panSem.Word stack/\Yj last e 16=panSem.Word(n2w 0) /\Yj last e 232=panSem.Word(n2w 32) /\Yj last e 128=panSem.Word(n2w 0)); [intros(A1&A2&A3&A4);exact(conj A1(conj A2(conj A3(conj A4(ex_intro _ l(conj L88 Lb))))))|].
rewrite !K,!Keep by(unfold YbUn;auto).
repeat split;[unfold Yj;rewrite Ow;[exact W8|intro Eq;apply WORD_EQ_ADD_LCANCEL in Eq;discriminate Eq]|exact W16|exact W232|exact W128].
Qed.
Import QT QN QU Qa1 Qam Qax QjF QbJ QdA QZ QrT Qc1 QaM QaH QlW Qao Qa6.
Import MessageFields QjM Qaa.
Import QGW QTx QQ Ql5 QbL QaAN Qcc QZo.
  Theorem Yf8Q {F} (s t:state 64 F)msg ret:mapped s ->empty_word s ->Ya s(strlit "msg")msg ->evaluate(Yh guestFn_frame_new,s)=(Some(panSem.Return ret),t) ->exists fp sp child base,FLOOKUP(globals s)(strlit "frame_mem_ptr")=Some(ValWord fp) /\FLOOKUP(globals s)(strlit "scratch_ptr")=Some(ValWord sp) /\ret=ValWord child/\w2n child+280<=dimword 64/\w2n fp<=w2n child/\(w2n fp<=w2n sp ->w2n child+280<=w2n sp) /\ w2n base+1024<=w2n child/\child_arena t base/\Yj t child 8=panSem.Word base/\Yj t child 16=panSem.Word(n2w 0) /\Yj t child 232=panSem.Word(n2w 32) /\Yj t child 128=panSem.Word(n2w 0) /\ exists l,Yj t child 88=panSem.Word l/\w2n l+24<=w2n base.
Proof.
intros Map Empty Msg E;pose proof(proj1 Map)as C.
assert(SM:FLOOKUP(code s) (strlit "scratch_mark")=Some([],(panLang.Return(Var Global(strlit "scratch_ptr")),One)))by(rewrite C;vm_compute;reflexivity).
destruct(Ybd _ _ _ _ _ _ _ _ E)as(vs&pc&ls&sh&m&u&last&Args&Look&M&Tail& ->).
injection Args as<-;destruct(YbV0 _ _ _ _ _ _ _ _ SM Look M)as(Gu&Cu&Smark).
destruct(Ybd _ _ _ _ _ _ _ _ Tail)as(vs&pc' &ls' &sh' &m' &v&last' &Args&Look' &M' &Tail' & ->).
injection Args as<-.
lazymatch type of Look' with lookup_code(code ?st)_ _=_=>set(mid:=st)in Look' end.
assert(FM:FLOOKUP(code mid) (strlit "frame_mem_mark")=Some([],(panLang.Return(Var Global(strlit "frame_mem_ptr")),One)))by(change(code mid)with(code u);rewrite Cu,C;vm_compute;reflexivity).
destruct(YbV0 mid _ _ _ _ _ _ _ FM Look' M')as(Gv&Cv&Fmark).
destruct(Ybd _ _ _ _ _ _ _ _ Tail')as(vs&pc'' &ls'' &sh'' &ptr&z&last'' &Args&Look'' &Alloc&Rest& ->).
injection Args as<-;change(code v=code u)in Cv.
unfold lookup_code in Look'';change(code(set_var _ _ _))with(code v)in Look'';rewrite Cv,Cu,C,YzO in Look''.
destruct(_&&_)%bool in Look'';[injection Look'' as<- <- <-|discriminate Look''].
pose proof(evaluate_code_invariant _ _ _ _ Alloc)as Cz.
apply(Yy4(n2w 280)_ _ _)in Alloc;[|exact(eq_trans Cv(eq_trans Cu C))|reflexivity].
destruct Alloc as(sp&fp&S0&F0&Above&Room& -> &Mz&Gz).
change(globals v=globals u)in Gv.
cbn[set_var set_locals globals dec_clock set_clock]in S0,F0;rewrite Gv,Gu in S0,F0.
change(FLOOKUP(globals u)(strlit "frame_mem_ptr")=Some m')in Fmark;rewrite Gu,F0 in Fmark;rewrite S0 in Smark;injection Fmark as<-;injection Smark as<-.
set(e:=YqK(n2w 280)sp)in*;change(w2n fp<=w2n sp ->w2n e+280<=w2n sp)in Room.
lazymatch type of Rest with evaluate(_,?st)=_=>set(entry:=st)in Rest end.
assert(Keys:Ya entry(strlit "e")e/\ Ya entry(strlit "msg")msg/\ Ya entry(strlit "stack_mark")sp/\ Ya entry(strlit "mem_mark")fp)by(unfold entry,Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;repeat split;auto).
destruct Keys as(De&Sr&Stack&Mark).
assert(Al:aligned 3 e=true)by(unfold e,YqK;change(n2w 0-n2w 8:word 64)%w with((UINT_MAXw:word 64)<<3)%w;rewrite<-align_bitwise_and;apply aligned_align).
assert(Ret:ret=ValWord e)by(eapply(Y0h _ _ frame_constructor_returns_allocation);[exact De|exact Rest]).
assert(A0:child_arena entry e).
{ exists fp,e;change(globals entry)with(globals z);rewrite Gz,!FLOOKUP_UPDATE;change(globals(set_locals _(dec_clock _)))with(globals v);rewrite Gv,Gu;repeat split;try reflexivity;assumption||lia. }
assert(Ma:mapped entry)by(exact(YawK _ _ _ _ Rest(YI _ _ _ _ E Map))).
assert(Em:empty_word entry).
{ destruct Empty as[w W];exists w;change(globals entry)with(globals z);rewrite Gz,FLOOKUP_UPDATE;change(globals(set_locals _(dec_clock _)))with(globals v);rewrite Gv,Gu;exact W. }
assert(Cells:Yd4 e).
{ apply Ylw.
- exact(YbPZ _ _ _(proj1 constructor_required_stores)entry last'' e ret Ma De Rest).
- exact(YbPZ _ _ _(proj2 constructor_required_stores)entry last'' e ret Ma De Rest). }
destruct(Yf8P entry last'' e msg sp fp ret Ma Em A0 De Sr Stack Mark Al(proj1 Cells)Rest)as(base&Limit&FinalArena&Slot&Height&Cap&Output&Logs).
pose proof(proj1 Cells)as End;exists fp,sp,e,base.
cut(FLOOKUP(globals s)(strlit "frame_mem_ptr")=Some(ValWord fp) /\FLOOKUP(globals s)(strlit "scratch_ptr")=Some(ValWord sp) /\ret=ValWord e/\w2n e+280<=dimword 64/\w2n fp<=w2n e/\(w2n fp<=w2n sp ->w2n e+280<=w2n sp) /\ w2n base+1024<=w2n e/\child_arena last'' base/\Yj last'' e 8=panSem.Word base/\Yj last'' e 16=panSem.Word(n2w 0) /\Yj last'' e 232=panSem.Word(n2w 32) /\Yj last'' e 128=panSem.Word(n2w 0)); [intros(A1&A2&A3&A4&A5&A6&A7&A8&A9&A10&A11&A12);exact(conj A1(conj A2(conj A3(conj A4(conj A5(conj A6(conj A7(conj A8(conj A9(conj A10(conj A11(conj A12 Logs))))))))))))|].
repeat split;assumption||reflexivity.
Qed.
Import QT QN QU Qa1 Qam Qax QjF QbJ QdA QZ QrT QaM QaH QlW Qao Qa6.
Import MessageFields QjM Qaa.
Import QGW QTx QQ Ql5 QbL QpZ Qc1 QZo QaAO.
  Theorem Yf8R {F} (s t:state 64 F)parent kind msg ret:mapped s ->empty_word s ->FLOOKUP(globals s) (strlit "ev")=Some(ValWord parent) ->Yq0 s ->Ya s(strlit "kind")kind ->Ya s(strlit "msg")msg ->evaluate(Yh guestFn_frame_open,s)=(Some(panSem.Return ret),t) ->exists child rec base l,ret=ValWord child/\ FLOOKUP(globals t)(strlit "cur_cont")=Some(ValWord rec) /\w2n rec+104<=w2n base/\ w2n base+1024<=w2n child/\Yj t child 8=panSem.Word base/\Yj t child 88=panSem.Word l/\w2n l+24<=w2n base.
Proof.
intros Map Empty Ev Cont K Msg E.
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
destruct(Yf8Q entry u msg val Map Empty eq_refl New)as(fp&sp&child&base&Fp&Sp& -> &Room&Low&Gap&Size&Arena&Base&Height&Cap&Output& (l&L88&Lb)).
lazymatch type of Tail with evaluate(_,?st)=_=>set(v:=st)in Tail end.
assert(Ch:Ya v(strlit "child")child)by(unfold v,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity).
pose proof(Y0h _ _ checked_open_return v z child ret Ch Tail)as Result.
rewrite Result in Ret;injection Ret as<-.
assert(Cv:code v=Yi)by exact(eq_trans(evaluate_code_invariant _ _ _ _ New) (proj1 Map)).
assert(Post:(exists ptr,FLOOKUP(globals z) (strlit "cur_cont")=Some(ValWord ptr) /\ w2n ptr+104<=w2n base/\child_arena z ptr) /\ (forall a,w2n base<=w2n a ->memory z a=memory u a)).
{ apply(YbV2 v z child parent kind msg base ret Cv Arena(YaXa _ _ _ _(Cont:Yq0 entry)New));try exact Ch;try exact Tail;unfold v,Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;assumption||reflexivity. }
destruct Post as((ptr&Cur&Below&NewArena) &Keep).
exists child,ptr,base,l;split;[exact Result|split;[exact Cur|split;[exact Below|split;[exact Size|split;[|split;[|exact Lb]]]]]].
- change(memory z(child+n2w 8)%w=panSem.Word base);rewrite Keep;[exact Base|rewrite Yo by lia;lia].
- change(memory z(child+n2w 88)%w=panSem.Word l);rewrite Keep;[exact L88|rewrite Yo by lia;lia].
Qed.
End QbAg.
Module QX2.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QT QU QaP Qao QZ QaG Qer QaI FrameIterationWork QJ Qab.
Open Scope N_scope.
Import Parameters.
Import Qbs QQ ProtectedGlobal.
Import QbL QmB QZ QaU Qc1 QgT QSN Qef Qtn Qs8.
  Definition YDI {F}(s:state 64 F)(ev rec l:word 64):=forall base cap,Yj s ev 8=panSem.Word base ->Yj s ev 232=panSem.Word cap ->w2n l+24<=w2n base \/w2n base+32*w2n cap<=w2n rec+104.
Lemma Yf8S {F}(s t:state 64 F)child rec l r:mapped s ->YH child ->YE s child ->Yg1 s child ->Yu8 s child rec -> (forall v,FLOOKUP(locals s)(strlit "v")=Some v ->N.of_nat(List.length(flatten v))<=4) ->YDI s child rec l ->evaluate(Yh guestFn_stack_push,s)=(r,t) ->Yah r ->YDI t child rec l.
Proof.
intros M Fc Ev(base&sp&cap&fp&top&B&S&C&Size&Limit&Low&Gap&Hi&Lo&Floor&Ordered&Top) (base' &cap' &top' &B' &C' &Hi' &Below&Apart)Width Place Run Flow.
rewrite B in B';injection B' as<-;rewrite C in C';injection C' as<-;rewrite Hi in Hi';injection Hi' as<-.
destruct r as[[| | | |rv|tag ex|evt]|];try contradiction Flow.
- destruct(N.lt_ge_cases(w2n sp)(w2n cap))as[Room|Full].
+destruct(Ydex s t child base sp cap fp top rv M Fc Ev B S C Room(proj2 Limit)Low Gap Hi Lo Floor Ordered Top Width Run)as(Gl&Bt&Ct).
intros b c Bb Cc;rewrite Bt in Bb;injection Bb as<-;rewrite Ct in Cc;injection Cc as<-;exact(Place base cap B C).
+destruct(N.lt_ge_cases(w2n cap)1024)as[Grow|Max].
*destruct(YdBO s t child sp cap fp top rv M Fc Ev S C Hi Lo Floor Ordered ltac:(lia)ltac:(lia)Width Run)as(_&New).
destruct(New Top)as(ns&Bn&Height&Cn&NewLow&Span&Fpn&Topn&NewOrder).
assert(Sz:w2n(n2w(Yz4 cap):word 64)=Yz4 cap)by(rewrite w2n_n2w,N.mod_small;[reflexivity|unfold Yz4;change(dimword 64)with 18446744073709551616;lia]).
intros b c Bb Cc;rewrite Bn in Bb;injection Bb as<-;rewrite Cn in Cc;injection Cc as<-;rewrite Sz;right;lia.
*destruct(YbUb s t child sp cap _ M Fc Ev S C Max Full Run)as([Bad|Bad] &_);discriminate Bad.
- change(tag=strlit "EvmErr")in Flow;subst tag;destruct(YQ9 s t child sp cap ex M Fc Ev S C Size(proj2 Limit)Run)as(_&_&Eq).
intros b c Bb Cc;unfold Yj in Bb,Cc;rewrite(f_equal fst Eq:memory t=memory s)in Bb,Cc;exact(Place b c Bb Cc).
Qed.
Import QbAg.
Theorem Yf8T {F} (s t:state 64 F)parent kind msg ret:mapped s ->empty_word s ->FLOOKUP(globals s) (strlit "ev")=Some(ValWord parent) ->Yq0 s ->Ya s(strlit "kind")kind ->Ya s(strlit "msg")msg ->evaluate(Yh guestFn_frame_open,s)=(Some(panSem.Return ret),t) ->exists child rec l,ret=ValWord child/\FLOOKUP(globals t)(strlit "cur_cont")=Some(ValWord rec) /\ Yj t child 88=panSem.Word l/\YDI t child rec l.
Proof.
intros M Em Ev Cont K Msg E.
destruct(Yf8R s t parent kind msg ret M Em Ev Cont K Msg E)as(child&rec&base&l&R&Cur&_&_&B8&L88&Lb).
exists child,rec,l;split;[exact R|split;[exact Cur|split;[exact L88|]]].
intros b c Bb Cc;rewrite B8 in Bb;injection Bb as<-;left;exact Lb.
Qed.
End QX2.
Module QbAh.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QT QU QaP Qao Qaa Qer QaI FrameIterationWork QJ Qab.
Open Scope N_scope.
Import Parameters.
Import Qbs QQ ProtectedGlobal.
Import QbL Qhj Qaa.
Import QAk QTM QfI QgR QbF Qwk Qae Qad QGI QOh.
Lemma Yf8U {F}(s:state 64 F)ev rec hp a:YCZ s ev rec ->YH ev ->Yn s hp ->Yep s ev a ->w2n a+8<=scratchStart \/(w2n rec+104<=w2n a/\forall i,List.In i[8;16;232] ->a<>(ev+n2w i)%w).
Proof.
intros(tab&keys&nodes&ord&c&size&stride&P136&R&Order&Own&Rb&Lh)Fr Hp A.
pose proof Fr as(_&Roof&_);change scratchEnd with 2965299200 in Roof.
pose proof Order as(O1&O2&O3&O4&O5).
pose proof(ready_heap s tab keys nodes ord c size stride R)as(h&Hh&Hl).
unfold Yn in Hh,Hp;rewrite Hp in Hh;injection Hh as<-;change(w2n Yy)with scratchStart in Hl.
assert(Off:forall i,i<=232 ->w2n(ev+n2w i)%w=w2n ev+i)by(intros i I;apply Yo;change(dimword 64)with 18446744073709551616;lia).
assert(Below:forall a,w2n a<w2n ev ->forall i,List.In i[8;16;232] ->a<>(ev+n2w i)%w).
{ intros x X i I E;subst x;rewrite Off in X by(destruct I as[<-|[<-|[<-|[]]]];lia);lia. }
destruct A as[(t' &T' &D)|(l' &L' &i&I& ->)].
- rewrite P136 in T';injection T' as<-.
destruct D as[->|[->|B]].
+right;rewrite Off by lia;split;[lia|].
intros i I E;apply(f_equal(@w2n 64))in E;rewrite !Off in E by(destruct I as[<-|[<-|[<-|[]]]];lia);destruct I as[<-|[<-|[<-|[]]]];lia.
+right;rewrite Off by lia;split;[lia|].
intros i I E;apply(f_equal(@w2n 64))in E;rewrite !Off in E by(destruct I as[<-|[<-|[<-|[]]]];lia);destruct I as[<-|[<-|[<-|[]]]];lia.
+destruct(Y7j s ev hp tab keys nodes ord c size stride Hp R Order a B)as[H|H];[left;lia|].
destruct(Yf7r s ev hp tab keys nodes ord c size stride Hp R Order a B)as[H2|H2];[left;lia|].
right;split;[lia|apply Below;lia].
- destruct Own as(l&data&count&cp&L88&_&Sl&Lp&_).
rewrite L88 in L';injection L' as<-;pose proof(Lh l L88)as Tl.
assert(Li:w2n(l+n2w i)%w=w2n l+i)by(apply Yo;destruct I as[<-|[<-|[<-|[]]]];change(dimword 64)with 18446744073709551616;lia).
right;rewrite Li;split;[destruct I as[<-|[<-|[<-|[]]]];lia|apply Below;rewrite Li;destruct I as[<-|[<-|[<-|[]]]];lia].
Qed.
    Import Qf0 Qd3 Qgi.
Lemma Yf8V {F}(s:state 64 F)ev rec hp a:YCZ s ev rec ->YH ev ->Yn s hp ->scratchStart<=w2n rec ->Yep s ev a ->Ye3 ev rec a.
Proof.
intros(tab&keys&nodes&ord&c&size&stride&P136&R&Order&Own&Rb&Lh)Fr Hp Rlow A.
pose proof Fr as(_&Roof&_);change scratchEnd with 2965299200 in Roof.
pose proof Order as(O1&O2&O3&O4&O5).
pose proof(ready_heap s tab keys nodes ord c size stride R)as(h&Hh&Hl).
unfold Yn in Hh,Hp;rewrite Hp in Hh;injection Hh as<-;change(w2n Yy)with scratchStart in Hl.
assert(Off:forall i,i<=232 ->w2n(ev+n2w i)%w=w2n ev+i)by(intros i I;apply Yo;change(dimword 64)with 18446744073709551616;lia).
assert(R32:w2n(rec+n2w 32)%w=w2n rec+32)by(apply Yo;change(dimword 64)with 18446744073709551616;lia).
assert(Gen:forall x,(w2n x<w2n rec \/(w2n rec+104<=w2n x/\w2n x<w2n ev)) ->Ye3 ev rec x).
{ intros x X;split;[intros i I E;subst x;rewrite Off in X by(destruct I as[<-|[<-|[<-|[<-|[<-|[<-|[<-|[]]]]]]]];lia);lia|intro E;subst x;rewrite R32 in X;lia]. }
destruct A as[(t' &T' &D)|(l' &L' &i&I& ->)].
- rewrite P136 in T';injection T' as<-.
destruct D as[->|[->|B]].
+split;[intros i I E;apply(f_equal(@w2n 64))in E;rewrite !Off in E by(destruct I as[<-|[<-|[<-|[<-|[<-|[<-|[<-|[]]]]]]]];lia);destruct I as[<-|[<-|[<-|[<-|[<-|[<-|[<-|[]]]]]]]];lia|].
intro E;apply(f_equal(@w2n 64))in E;rewrite Off,R32 in E by lia;lia.
+split;[intros i I E;apply(f_equal(@w2n 64))in E;rewrite !Off in E by(destruct I as[<-|[<-|[<-|[<-|[<-|[<-|[<-|[]]]]]]]];lia);destruct I as[<-|[<-|[<-|[<-|[<-|[<-|[<-|[]]]]]]]];lia|].
intro E;apply(f_equal(@w2n 64))in E;rewrite Off,R32 in E by lia;lia.
+apply Gen;destruct(Y7j s ev hp tab keys nodes ord c size stride Hp R Order a B)as[H|H];[left;lia|].
destruct(Yf7r s ev hp tab keys nodes ord c size stride Hp R Order a B)as[H2|H2];[left;lia|right;lia].
- destruct Own as(l&data&count&cp&L88&_&Sl&Lp&_).
rewrite L88 in L';injection L' as<-;pose proof(Lh l L88)as Tl.
assert(Li:w2n(l+n2w i)%w=w2n l+i)by(apply Yo;destruct I as[<-|[<-|[<-|[]]]];change(dimword 64)with 18446744073709551616;lia).
apply Gen;right;rewrite Li;destruct I as[<-|[<-|[<-|[]]]];lia.
Qed.
  Theorem Yf8W {F}(s t:state 64 F)root stack ev rec tail hp err rv:nested_frames root stack((ev,rec)::tail) ->YuS s ev rec tail ->Yn s hp ->mapped s ->empty_word s ->FLOOKUP(globals s)(strlit "ev")=Some(ValWord ev) ->FLOOKUP(globals s)(strlit "cur_cont")=Some(ValWord rec) ->scratchStart<=w2n rec ->Ya s(strlit "err")err ->evaluate(Ynl,s)=(Some(panSem.Return rv),t) ->YuS t ev rec tail.
Proof.
intros N Ps Hp M Em Ev Cur Rlow Err Run.
destruct(YaM _ _ _ N)as((Fe&Gap&_) &_).
pose proof Ps as(Act&Tl&_).
destruct(YoS s t ev rec err rv[strlit "heap_ptr"]ltac:(vm_compute;reflexivity)M Em Ev Cur Fe Gap Err Run)as(Keys&Keep).
pose proof Fe as(Pf&Roof&_);change scratchEnd with 2965299200 in Roof;change(scratchStart<=w2n ev)in Pf.
assert(Off:forall i,i<=232 ->w2n(ev+n2w i)%w=w2n ev+i)by(intros i I;apply Yo;change(dimword 64)with 18446744073709551616;lia).
assert(R32:w2n(rec+n2w 32)%w=w2n rec+32)by(apply Yo;change(dimword 64)with 18446744073709551616;lia).
assert(Gen:forall x,(w2n x<w2n rec \/w2n ev+280<=w2n x) ->Ye3 ev rec x).
{ intros x X;split;[intros i I E;subst x;destruct I as[<-|[<-|[<-|[<-|[<-|[<-|[<-|[]]]]]]]];rewrite Off in X by lia;lia|intro E;subst x;rewrite R32 in X;lia]. }
apply(YUg s t root stack ev rec tail hp N Ps Hp).
- exact(proj1(evaluate_invariants _ _ _ _ Run)).
- intros low(h&H&Bd);exists h;rewrite(Keys _(or_introl eq_refl));exact(conj H Bd).
- intros a A;exact(Keep a(Yf8V s ev rec hp a(Yfg s ev rec Act)Fe Hp Rlow A)).
- intros a A;apply Keep,Gen;right;exact A.
- intros p q b len In Rs a Cw;apply Keep,Gen;left.
destruct(YH7 s p q b len a(Yfg s p q(Tl p q In))Rs Cw)as(h&_&Lo2&Hb).
change(w2n Yy)with scratchStart in Hb;lia.
Qed.
End QbAh.
Module QkI.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QT QN Qcd Qbz Qbd QaP Qao Qaa QZ QaG Qer QaI FrameIterationWork QJ Qab.
Open Scope N_scope.
Import Parameters.
Import QmE Qbs QQ ProtectedGlobal Qae Qad.
Import Qds Qe0 QlD Qmn QmB QdO QZ Qaa Qfd QfK Qak QbD Qaq Qac QeR Qmd Qbm Qaj.
Local Opaque Yi guestAst evaluate dispatcher.
Import Qcp Qtn QDw QbF Qa3.
Import QSN QtQ Qwf Qs8 QDG QgT.
Open Scope N_scope.
Local Opaque evaluate Yi.
Definition YuM {F}(s:state 64 F)(ev a:word 64):=forall base cap,Yj s ev 8=panSem.Word base ->Yj s ev 232=panSem.Word cap ->w2n a+8<=w2n base \/w2n base+32*w2n cap<=w2n a.
Definition YmL(ev rec a:word 64):=(w2n a+8<=scratchStart \/w2n rec+104<=w2n a) /\ forall i,List.In i[0;8;16;64;104;184;232] ->a<>(ev+n2w i)%w.
  Lemma YDv {F} stmt(s:state 64 F)ev rec a value:mapped s ->YH ev ->w2n rec+104<=w2n ev ->YmL ev rec a ->forall site f args,YcP f=true ->YN site f args ->YcQ stmt s(fun x=>Y3e x ev rec/\YuM x ev a/\memory x a=value)site f args.
Proof.
intros M Fr Gap(Lev&Away)site f args Check Here x p ls rt o z At(Words&Ba&Old)Enter Body Good.
split;[exact(Ydye stmt s ev rec M Fr site f args Check Here x p ls rt o z At Words Enter Body Good)|].
rewrite<-Old;destruct Words as((Ex&Cur&Empty&St) &Bank&Rx).
pose proof(path_mapped _ _ _ _ M At)as Mx.
pose proof(proj1(proj2 Fr))as Hi;change(w2n ev+280<=2965299200)in Hi.
assert(Off:forall i,i<280 ->w2n(ev+n2w i)%w=w2n ev+i)by(intros i I;apply Yo;change(dimword 64)with 18446744073709551616;lia).
assert(Fd:forall j,List.In j[8;232] ->forall i,List.In i[0;16;64;104;184] ->(ev+n2w j)%w<>(ev+n2w i)%w).
{ intros j J i I E;apply(f_equal(@w2n 64))in E;rewrite !Off in E by(destruct J as[<-|[<-|[]]];destruct I as[<-|[<-|[<-|[<-|[<-|[]]]]]];lia);destruct J as[<-|[<-|[]]];destruct I as[<-|[<-|[<-|[<-|[<-|[]]]]]];lia. }
assert(Transfer:forall y:state 64 F,memory y(ev+n2w 8)%w=memory x(ev+n2w 8)%w ->memory y(ev+n2w 232)%w=memory x(ev+n2w 232)%w ->YuM y ev a).
{ intros y K8 K232 base cap B C;unfold Yj in B,C;rewrite K8 in B;rewrite K232 in C;exact(Ba base cap B C). }
unfold YcP in Check;repeat rewrite orb_true_iff in Check;destruct Check as[[Slot|Pop]|Push].
- destruct mark_slot_programs as(Calls&Globals);pose proof Enter as(vs&_&L&_);rewrite(proj1 Mx)in L.
pose proof(Yw9 _ _ Calls f vs p ls rt Slot L)as Foot.
set(en:=set_locals ls(dec_clock x))in*.
assert(Keep:forall addr,(forall i,List.In i Y7U ->addr<>(ev+n2w i)%w) ->memory z addr=memory x addr).
{ intros addr Ap.
pose proof(YCR p en ev _ _ addr(proj1 Mx)Ex(YzP _ _ Globals) (Yw9 _ _ Calls)Foot Ap)as Safe.
exact(YhB p en addr(proj1 Mx)Safe(p,en)(reached_root _ _)(Qbz.checked_callee _ _ _ _ _ _(proj1 Mx)Enter)o z Body). }
split.
+apply Transfer;apply Keep;intros i I;apply Fd;[cbn;auto|cbn in I|-*;tauto|cbn;auto|cbn in I|-*;tauto].
+apply Keep;intros i I;apply Away;cbn in I|-*;tauto.
- apply bool_decide_spec in Pop;subst f;pose proof Enter as(vs&_&L&_).
pose proof(Yak _ _ _ _ _ _ _ _ _(proj1 Mx)QHV.YGf L)as ->.
set(en:=set_locals ls(dec_clock x))in*;destruct o as[[| | | |rv|tag ex|evt]|];try contradiction Good.
+destruct(YDF en ev 16 Mx Fr Ex ltac:(lia)eq_refl)as(sp&Read).
destruct(YFC en z ev sp rv Ex Read Body)as(_&_&K).
split;[apply Transfer;apply K;[apply(Fd 8 ltac:(cbn;auto)16 ltac:(cbn;auto))|apply(Fd 232 ltac:(cbn;auto)16 ltac:(cbn;auto))]|apply K,Away;cbn;auto 8].
+pose proof(YQF en z tag ex(proj1 Mx)Body)as Eq.
pose proof(f_equal fst Eq:memory z=memory en)as Mem.
split;[apply Transfer;rewrite Mem;reflexivity|rewrite Mem;reflexivity].
- apply bool_decide_spec in Push;subst f;destruct(YEa x args p ls rt(proj1 Mx)Enter)as(-> &Width).
set(en:=set_locals ls(dec_clock x))in*.
pose proof St as(base&sp&cap&fp&top&B&S&C&Size&Limit&Low&Fit&Hp&Lo&Floor&Ordered&Top).
destruct Bank as(base' &cap' &top' &B' &C' &Hp' &Below&Apart).
rewrite B in B';injection B' as<-;rewrite C in C';injection C' as<-;rewrite Hp in Hp';injection Hp' as<-.
pose proof(Ba base cap B C)as Bb.
destruct o as[[| | | |rv|tag ex|evt]|];try contradiction Good.
+destruct(N.lt_ge_cases(w2n sp)(w2n cap))as[Room|Full].
*destruct(Ydex en z ev base sp cap fp top rv Mx Fr Ex B S C Room(proj2 Limit)Low Fit Hp Lo Floor Ordered Top Width Body)as(_&Bt&Ct).
pose proof(Y0f en z ev base cap sp rv Mx Fr Ex B S C Room(proj2 Limit)ltac:(change(dimword 64)with 18446744073709551616;lia)Width Body)as Keep.
split.
-- intros b c Bz Cz;rewrite Bt in Bz;injection Bz as<-;rewrite Ct in Cz;injection Cz as<-;exact Bb.
-- apply Keep;[unfold Ymu;lia|apply Away;cbn;auto].
*destruct(N.lt_ge_cases(w2n cap)1024)as[Grow|Max].
-- destruct(YdBO en z ev sp cap fp top rv Mx Fr Ex S C Hp Lo Floor Ordered ltac:(lia)ltac:(lia)Width Body)as(Above&New).
pose proof(Yd8a en z ev sp cap fp top rv Mx Fr Ex S C Hp Lo Floor Ordered ltac:(lia)ltac:(lia)Width Body)as Heap.
destruct(New Top)as(ns&Bn&Height&Cn&NewLow&Span&Fpn&Topn&NewOrder).
split.
++intros b c Bz Cz;rewrite Bn in Bz;injection Bz as<-;rewrite Cn in Cz;injection Cz as<-.
assert(Sz:w2n(n2w(Yz4 cap):word 64)=Yz4 cap)by(rewrite w2n_n2w,N.mod_small;[reflexivity|unfold Yz4;change(dimword 64)with 18446744073709551616;lia]).
rewrite Sz;destruct Lev;lia.
++destruct Lev as[H|H];[exact(Heap a H)|apply Above;[lia|intros i I;apply Away;destruct I as[<-|[<-|[<-|[]]]];cbn;auto 8]].
-- destruct(YbUb en z ev sp cap _ Mx Fr Ex S C Max Full Body)as([Bad|Bad] &_);discriminate Bad.
+change(tag=strlit "EvmErr")in Good;subst tag;destruct(YQ9 en z ev sp cap ex Mx Fr Ex S C Size(proj2 Limit)Body)as(_&_&Eq).
pose proof(f_equal fst Eq:memory z=memory en)as Mem.
split;[apply Transfer;rewrite Mem;reflexivity|rewrite Mem;reflexivity].
Qed.
Theorem Yf8X {F}stmt(s t:state 64 F)ev rec fuel r a:Yel(effect_function YcP fuel)stmt=true ->mapped s ->YH ev ->w2n rec+104<=w2n ev ->Y3e s ev rec ->YuM s ev a ->YmL ev rec a ->evaluate(stmt,s)=(r,t) ->YaZ r ->memory t a=memory s a.
Proof.
intros Check M Fr Gap Live Ba Cls Run Flow.
set(P:=fun x:state 64 F=>Y3e x ev rec/\YuM x ev a/\memory x a=memory s a).
assert(Transfer:forall x y,Yx y=Yx x ->memaddrs y=memaddrs x ->be y=be x ->P x ->P y).
{ intros x y Eq D B((Stack&Bank&Record) &Bx&Old);pose proof(f_equal fst Eq:memory y=memory x)as Mem.
split;[split;[exact(YiC x y ev rec Eq Stack)|split;[exact(Ydev x y ev rec Eq Bank)|exact(ProofBatch0067.QDw.YdyU x y Eq Record)]]|].
split;[intros base cap Bb Cc;unfold Yj in Bb,Cc;rewrite Mem in Bb,Cc;exact(Bx base cap Bb Cc)|now rewrite Mem]. }
exact(proj2(proj2(Yu9 stmt s P Transfer _(YpQ stmt s P Transfer YcP(YDv stmt s ev rec a(memory s a)M Fr Gap Cls)M fuel)M stmt Check s r t(reached_root _ _) (conj Live(conj Ba eq_refl))Run Flow))).
Qed.
Import QAk QX2 QfI QgR QTM Qwk QbF QKH QrL Qds Qmd QGI QOh.
Lemma Yf8Y {F}(s:state 64 F)ev rec hp a:YCZ s ev rec ->YH ev ->Yn s hp ->Yep s ev a ->w2n a+8<=scratchStart \/(w2n rec+104<=w2n a/\w2n a<w2n ev) \/a=(ev+n2w 88)%w \/a=(ev+n2w 136)%w.
Proof.
intros(tab&keys&nodes&ord&c&size&stride&P136&R&Order&Own&Rb&Lh)Fr Hp A.
pose proof Fr as(_&Roof&_);change scratchEnd with 2965299200 in Roof.
pose proof Order as(O1&O2&O3&O4&O5).
pose proof(ready_heap s tab keys nodes ord c size stride R)as(h&Hh&Hl).
unfold Yn in Hh,Hp;rewrite Hp in Hh;injection Hh as<-;change(w2n Yy)with scratchStart in Hl.
destruct A as[(t' &T' &D)|(l' &L' &i&I& ->)].
- rewrite P136 in T';injection T' as<-.
destruct D as[->|[->|B]];[right;right;left;reflexivity|right;right;right;reflexivity|].
destruct(Y7j s ev hp tab keys nodes ord c size stride Hp R Order a B)as[H|H];[left;lia|].
destruct(Yf7r s ev hp tab keys nodes ord c size stride Hp R Order a B)as[H2|H2];[left;lia|right;left;lia].
- destruct Own as(l&data&count&cp&L88&_&Sl&Lp&_).
rewrite L88 in L';injection L' as<-;pose proof(Lh l L88)as Tl.
assert(Li:w2n(l+n2w i)%w=w2n l+i)by(apply Yo;destruct I as[<-|[<-|[<-|[]]]];change(dimword 64)with 18446744073709551616;lia).
right;left;rewrite Li;destruct I as[<-|[<-|[<-|[]]]];lia.
Qed.
  Theorem Yf8Z {F}stmt(s t:state 64 F)root stack ev rec tail l hp fuel r:Yel(effect_function YcP fuel)stmt=true ->mapped s ->nested_frames root stack((ev,rec)::tail) ->YuS s ev rec tail ->Yn s hp ->Y3e s ev rec ->Yj s ev 88=panSem.Word l ->YDI s ev rec l ->evaluate(stmt,s)=(r,t) ->YaZ r ->YuS t ev rec tail.
Proof.
intros Check M N Ps Hp Live L88 Place Run Flow.
destruct(YaM _ _ _ N)as((Fe&Gap&_) &_).
pose proof Ps as(Act&Tl&_).
pose proof Live as((Ev&Cur&Empty&St) &Bank&Rx).
pose proof St as(base&sp&cap&fp&top&B&S&C&Size&Limit&Low&Fit&Hpt&Lo&Floor&Ordered&Top).
pose proof Fe as(Pf&Roof&_);change scratchEnd with 2965299200 in Roof;change(scratchStart<=w2n ev)in Pf.
destruct(Yt1 stmt s t ev rec fuel r Check M Fe(proj1 Live)Run Flow)as(_&Keys&_).
assert(Off:forall i,i<=232 ->w2n(ev+n2w i)%w=w2n ev+i)by(intros i I;apply Yo;change(dimword 64)with 18446744073709551616;lia).
assert(Ba:forall a,(w2n a+8<=w2n base \/w2n base+32*w2n cap<=w2n a) ->YuM s ev a).
{ intros a X b c Bb Cc;rewrite B in Bb;injection Bb as<-;rewrite C in Cc;injection Cc as<-;exact X. }
assert(KeepC:forall a,YmL ev rec a ->YuM s ev a ->memory t a=memory s a)by(intros a K A;exact(Yf8X stmt s t ev rec fuel r a Check M Fe Gap Live A K Run Flow)).
assert(Kc:forall a,(w2n a+8<=scratchStart \/(w2n rec+104<=w2n a/\(w2n a<w2n ev \/w2n ev+280<=w2n a))) ->YmL ev rec a).
{ intros a[X|(X&Y)];split;[left;exact X| |right;exact X|];intros i I E;subst a;destruct I as[<-|[<-|[<-|[<-|[<-|[<-|[<-|[]]]]]]]];rewrite Off in*by lia;lia. }
apply(YUg s t root stack ev rec tail hp N Ps Hp).
- exact(proj1(evaluate_invariants _ _ _ _ Run)).
- intros low(h&H&Bd);exists h;rewrite(Keys(strlit "heap_ptr")ltac:(cbv[YSe Yd8U Yi7 YmO];cbn;auto 8));exact(conj H Bd).
- intros a A.
pose proof(YTt s ev rec base(w2n cap)hp(Yfg s ev rec Act)Fe Hp Low Fit ltac:(destruct(Place base cap B C)as[P|P];[left;intros l' L';rewrite L88 in L';injection L' as<-;exact P|right;exact P])a A)as Bm.
apply KeepC;[|exact(Ba a Bm)].
destruct(Yf8Y s ev rec hp a(Yfg s ev rec Act)Fe Hp A)as[X|[X|[->| ->]]].
+apply Kc;left;exact X.
+apply Kc;right;split;[exact(proj1 X)|left;exact(proj2 X)].
+split;[right;rewrite Off by lia;lia|intros i I E;apply(f_equal(@w2n 64))in E;destruct I as[<-|[<-|[<-|[<-|[<-|[<-|[<-|[]]]]]]]];rewrite !Off in E by lia;lia].
+split;[right;rewrite Off by lia;lia|intros i I E;apply(f_equal(@w2n 64))in E;destruct I as[<-|[<-|[<-|[<-|[<-|[<-|[<-|[]]]]]]]];rewrite !Off in E by lia;lia].
- intros a A;apply KeepC;[apply Kc;right;split;[lia|right;exact A]|apply Ba;right;lia].
- intros p q b len In Rs a Cw.
destruct(YH7 s p q b len a(Yfg s p q(Tl p q In))Rs Cw)as(h&_&Lo2&Hb).
change(w2n Yy)with scratchStart in Hb.
apply KeepC;[apply Kc;left;lia|apply Ba;left;lia].
Qed.
  Lemma Y5Y {F} stmt(s:state 64 F)ev rec l:mapped s ->YH ev ->w2n rec+104<=w2n ev ->forall site f args,YcP f=true ->YN site f args ->YcQ stmt s(fun x=>Y3e x ev rec/\YDI x ev rec l/\Yj x ev 88=panSem.Word l)site f args.
Proof.
intros M Fr Gap site f args Check Here x p ls rt o z At(Words&Pl&L88)Enter Body Good.
split;[exact(Ydye stmt s ev rec M Fr site f args Check Here x p ls rt o z At Words Enter Body Good)|].
pose proof Words as((Ex&Cur&Empty&St) &Bank&Rx).
pose proof(path_mapped _ _ _ _ M At)as Mx.
pose proof(proj1(proj2 Fr))as Hi;change(w2n ev+280<=2965299200)in Hi.
assert(Off:forall i,i<280 ->w2n(ev+n2w i)%w=w2n ev+i)by(intros i I;apply Yo;change(dimword 64)with 18446744073709551616;lia).
assert(Fd:forall j,List.In j[8;88;232] ->forall i,List.In i[0;16;64;104;184] ->(ev+n2w j)%w<>(ev+n2w i)%w).
{ intros j J i I E;apply(f_equal(@w2n 64))in E;destruct J as[<-|[<-|[<-|[]]]];destruct I as[<-|[<-|[<-|[<-|[<-|[]]]]]];rewrite !Off in E by lia;lia. }
assert(Transfer:forall y:state 64 F,(forall j,List.In j[8;88;232] ->memory y(ev+n2w j)%w=memory x(ev+n2w j)%w) ->YDI y ev rec l/\Yj y ev 88=panSem.Word l).
{ intros y K;split;[intros b c Bb Cc;unfold Yj in Bb,Cc;rewrite K in Bb,Cc by(cbn;auto);exact(Pl b c Bb Cc)|unfold Yj;rewrite K by(cbn;auto);exact L88]. }
unfold YcP in Check;repeat rewrite orb_true_iff in Check;destruct Check as[[Slot|Pop]|Push].
- destruct mark_slot_programs as(Calls&Globals);pose proof Enter as(vs&_&L&_);rewrite(proj1 Mx)in L.
pose proof(Yw9 _ _ Calls f vs p ls rt Slot L)as Foot.
set(en:=set_locals ls(dec_clock x))in*.
apply Transfer;intros j J.
pose proof(YCR p en ev _ _(ev+n2w j)%w(proj1 Mx)Ex(YzP _ _ Globals) (Yw9 _ _ Calls)Foot ltac:(intros i I;apply Fd;[exact J|cbn in I|-*;tauto]))as Safe.
exact(YhB p en _(proj1 Mx)Safe(p,en)(reached_root _ _)(Qbz.checked_callee _ _ _ _ _ _(proj1 Mx)Enter)o z Body).
- apply bool_decide_spec in Pop;subst f;pose proof Enter as(vs&_&L&_).
pose proof(Yak _ _ _ _ _ _ _ _ _(proj1 Mx)QHV.YGf L)as ->.
set(en:=set_locals ls(dec_clock x))in*;destruct o as[[| | | |rv|tag ex|evt]|];try contradiction Good.
+destruct(YDF en ev 16 Mx Fr Ex ltac:(lia)eq_refl)as(sp&Read).
destruct(YFC en z ev sp rv Ex Read Body)as(_&_&K).
apply Transfer;intros j J;apply K;apply(Fd j J 16 ltac:(cbn;auto)).
+pose proof(f_equal fst(YQF en z tag ex(proj1 Mx)Body):memory z=memory en)as Mem.
apply Transfer;intros j J;rewrite Mem;reflexivity.
- apply bool_decide_spec in Push;subst f;destruct(YEa x args p ls rt(proj1 Mx)Enter)as(-> &Width).
set(en:=set_locals ls(dec_clock x))in*.
pose proof(Yf8S en z ev rec l o Mx Fr Ex St Bank Width Pl Body Good)as Pz.
pose proof St as(base&sp&cap&fp&top&B&S&C&Size&Limit&Low&Fit&Hp&Lo&Floor&Ordered&Top).
split;[exact Pz|].
destruct o as[[| | | |rv|tag ex|evt]|];try contradiction Good.
+destruct(N.lt_ge_cases(w2n sp)(w2n cap))as[Room|Full].
*pose proof(Y0f en z ev base cap sp rv Mx Fr Ex B S C Room(proj2 Limit)ltac:(change(dimword 64)with 18446744073709551616;lia)Width Body)as Keep.
unfold Yj;rewrite Keep;[exact L88|unfold Ymu;rewrite Off by lia;lia|intro E;apply(f_equal(@w2n 64))in E;rewrite !Off in E by lia;lia].
*destruct(N.lt_ge_cases(w2n cap)1024)as[Grow|Max].
-- destruct(YdBO en z ev sp cap fp top rv Mx Fr Ex S C Hp Lo Floor Ordered ltac:(lia)ltac:(lia)Width Body)as(Above&_).
unfold Yj;rewrite Above;[exact L88|rewrite Off by lia;lia|intros i I E;apply(f_equal(@w2n 64))in E;destruct I as[<-|[<-|[<-|[]]]];rewrite !Off in E by lia;lia].
-- destruct(YbUb en z ev sp cap _ Mx Fr Ex S C Max Full Body)as([Bad|Bad] &_);discriminate Bad.
+change(tag=strlit "EvmErr")in Good;subst tag;destruct(YQ9 en z ev sp cap ex Mx Fr Ex S C Size(proj2 Limit)Body)as(_&_&Eq).
unfold Yj;rewrite(f_equal fst Eq:memory z=memory en);exact L88.
Qed.
Theorem Yf8a {F}stmt(s t:state 64 F)ev rec l fuel r:Yel(effect_function YcP fuel)stmt=true ->mapped s ->YH ev ->w2n rec+104<=w2n ev ->Y3e s ev rec ->YDI s ev rec l ->Yj s ev 88=panSem.Word l ->evaluate(stmt,s)=(r,t) ->YaZ r ->YDI t ev rec l/\Yj t ev 88=panSem.Word l.
Proof.
intros Check M Fr Gap Live Pl L88 Run Flow.
set(P:=fun x:state 64 F=>Y3e x ev rec/\YDI x ev rec l/\Yj x ev 88=panSem.Word l).
assert(Transfer:forall x y,Yx y=Yx x ->memaddrs y=memaddrs x ->be y=be x ->P x ->P y).
{ intros x y Eq D B((Stack&Bank&Record) &Px&Lx);pose proof(f_equal fst Eq:memory y=memory x)as Mem.
split;[split;[exact(YiC x y ev rec Eq Stack)|split;[exact(Ydev x y ev rec Eq Bank)|exact(ProofBatch0067.QDw.YdyU x y Eq Record)]]|].
split;[intros b c Bb Cc;unfold Yj in Bb,Cc;rewrite Mem in Bb,Cc;exact(Px b c Bb Cc)|unfold Yj in*;now rewrite Mem]. }
exact(proj2(Yu9 stmt s P Transfer _(YpQ stmt s P Transfer YcP(Y5Y stmt s ev rec l M Fr Gap)M fuel)M stmt Check s r t(reached_root _ _) (conj Live(conj Pl L88))Run Flow)).
Qed.
End QkI.
Module QbAi.
Import Base Classical.
Import words.
Import finite_map.
Import list.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import Ast.
Import Parameters.
Import Qc4 QJ QN QT Qad.
Import Qr6 FrameIterationWork.
Open Scope N_scope.
Local Opaque evaluate Yi.
  Import QD2 Q37 QDs QZ.
  Lemma Yf8b {F}(s:state 64 F)tab ok on oo oc size stride a:YnC s tab ok on oo oc size stride -> (forall keys ord cap,Yj s tab 32=panSem.Word keys ->Yj s tab 48=panSem.Word ord ->Yj s tab 80=panSem.Word(n2w cap) ->cap<134217728 ->w2n keys<=w2n ord ->w2n a+8<=w2n keys \/w2n ord+(cap+1)*8<=w2n a) ->forall ns,Yj s tab 40=panSem.Word ns ->w2n ns<scratchStart ->YPg s tab stride a.
Proof.
intros R Apart ns N40 Heap keys nodes ord cap K N O C Small.
pose proof R as(keys' &nodes' &ord' &pos&next&root&tag&cap' & (O' &Head&Lay&Rs) &KN&Mapped&Shape&Nc&Ev&C2&Cb&Sb&Bsz&Width&An&Hi&Floor&Place).
pose proof Lay as(_&_&_&_&_&_&_&_&Ks&Ns&_&Os).
assert(V80:Yj s tab 80=panSem.Word(n2w cap'))by exact(proj2(Head 80 _(or_intror(or_intror(or_introl eq_refl))))).
rewrite V80 in C;injection C as Eq.
rewrite !N.mod_small in Eq by(change(dimword 64)with 18446744073709551616 in*;lia);subst cap.
rewrite(proj2 Ks)in K;injection K as<-.
rewrite(proj2 Ns)in N;injection N as<-.
rewrite(proj2 Os)in O;injection O as<-.
rewrite(proj2 Ns)in N40;injection N40 as<-.
change(w2n Yy)with scratchStart in*.
destruct Place as[(Ek&En&Eo&Ec&Hn&_)|(Sk&KE&NO&_)];[lia|].
destruct(Apart keys' ord' cap'(proj2 Ks)(proj2 Os)V80 Cb ltac:(nia))as[Lo|Hi'];unfold YtY;repeat split;lia.
Qed.
End QbAi.
Module QbAj.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QT QN QU Qbd QaP Qao QZ Qer QaI FrameIterationWork QJ Qab.
Open Scope N_scope.
Import Parameters.
Import Qbs QQ ProtectedGlobal.
Import Qam QZ Qfd QfK QaU QeR Qbm Qaj.
Local Opaque Yi guestAst evaluate dispatcher.
Import Qa6 QlW QjF Qbb.
Import asm.
Import lemmas.
Import QlN QeR QKE QaY Qc2 Qbn.
Import asm.
Import lemmas.
Import QTJ Qad5 Qcp.
Section SwapInvariantMem.
Context {F:Type} (ev rec:word 64)(P:state 64 F->Prop).
Hypothesis data:forall s t,Yx t=Yx s ->memaddrs t=memaddrs s ->P s ->P t.
Hypothesis stack:forall s,P s ->Ya6 s ev rec.
Hypothesis phrase:forall stmt s t fuel r,Yel(effect_function YcP fuel)stmt=true ->mapped s ->YH ev ->P s ->evaluate(stmt,s)=(r,t) ->YaZ r ->P t.
Hypothesis positions:forall s t i j sp rv,mapped s ->YH ev ->Ya s(strlit "i")i ->Ya s(strlit "j")j ->Yj s ev 16=panSem.Word sp ->w2n i<w2n sp ->w2n j<w2n sp ->P s ->evaluate(Yh guestFn_stack_swap_positions,s)=(Some(panSem.Return rv),t) ->P t.
Lemma Yf8c(s t:state 64 F)item sp r:mapped s ->YH ev ->Ya s(strlit "item")item ->Yj s ev 16=panSem.Word sp ->w2n item<w2n sp ->P s ->evaluate(swap_call,s)=(r,t) ->YaZ r ->P t.
Proof.
intros M Fr Item Height Fits Live E Flow;unfold swap_call in E;rewrite evaluate_eqn in E;cbn[evaluate_body swap_args extra.OPT_MMAP eval]in E;rewrite Item in E;cbn[option.OPTION_BIND]in E.
assert(Fn:FLOOKUP Yi(strlit "stack_swap_positions")=Some([(strlit "i",One);(strlit "j",One)],(Yh guestFn_stack_swap_positions,One)))by(vm_compute;reflexivity).
unfold lookup_code in E;rewrite(proj1 M),Fn in E;destruct(_&&_)%bool in E;[|injection E as<- <-;contradiction].
destruct(clock s=?0)in E;[injection E as<- <-;contradiction|];rewrite fix_clock_evaluate in E.
lazymatch type of E with context[evaluate(Yh guestFn_stack_swap_positions,?st)]=>set(en:=st)in E end.
destruct(evaluate(Yh guestFn_stack_swap_positions,en))as[[res|]u]eqn:Body;try rewrite Body in E.
2:{ injection E as<- <-;contradiction. }
destruct res as[| | | |v|tag ex|evt];try solve[injection E as<- <-;contradiction].
- destruct(negb _)in E;injection E as<- <-;[contradiction|].
apply(data u(set_locals(locals s)u)eq_refl eq_refl);exact(positions en u(n2w 0)item sp _ M Fr eq_refl eq_refl Height ltac:(change(0<w2n sp);lia)Fits(data s en eq_refl eq_refl Live)Body).
- injection E as<- <-;change(tag=strlit "EvmErr")in Flow;subst tag.
exfalso;exact(YA0(fun _=>false)(fun _ Bad=>False_rect _ ltac:(discriminate Bad)) (Yh guestFn_stack_swap_positions)eq_refl en u _(proj1 M)Body).
Qed.
Theorem Yf8d(s t:state 64 F)item r:mapped s ->YH ev ->Ya s(strlit "item")item ->P s ->evaluate(Yh guestFn_op_swap,s)=(r,t) ->Yah r ->P t.
Proof.
intros M Fr Item Live Run Flow;rewrite swap_shape,evaluate_eqn in Run;cbn[evaluate_body]in Run;rewrite fix_clock_evaluate in Run.
destruct(evaluate(push_charge(n2w 1),s))as[[err|]x]eqn:Charge in Run.
- injection Run as<- <-;exact(phrase _ s x 1 _(push_charge_checked _)M Fr Live Charge Flow).
- pose proof(phrase _ s x 1 _(push_charge_checked _)M Fr Live Charge Logic.I)as Lx.
pose proof(YI _ _ _ _ Charge M)as Mx.
pose proof(stack x Lx)as(V&_&_& (_base&sp&_cap&_fp&_top&_&Height&_)).
assert(It:Ya x(strlit "item")item)by(unfold Ya;rewrite(Yh8 _ _ _ _ Charge);exact Item).
assert(H:eval x(Ybb(strlit "ev")16)=Some(ValWord sp))by(apply(Ye1 x ev _ _ V);[apply(Ycm x ev _ Mx Fr);[lia|reflexivity]|exact Height]).
assert(Guard:eval x swap_guard=Some(@ValWord 64(if w2n sp<=?w2n item then n2w 1 else n2w 0))).
{ unfold swap_guard;change(match FLOOKUP(locals x)(strlit "item")with Some(Val(panSem.Word a))=>match eval x(Ybb(strlit "ev")16)with Some(Val(panSem.Word b))=>Some(@ValWord 64(if word_cmp NotLower a b then n2w 1 else n2w 0))|_=>None end|_=>None end=Some(@ValWord 64(if w2n sp<=?w2n item then n2w 1 else n2w 0))).
rewrite It,H;cbn[ValWord word_cmp];rewrite word_lo_w2n;destruct(w2n item<?w2n sp)eqn:L, (w2n sp<=?w2n item)eqn:R;try reflexivity;apply N.ltb_lt in L||apply N.ltb_ge in L;apply N.leb_le in R||apply N.leb_gt in R;lia. }
rewrite evaluate_eqn in Run;cbn[evaluate_body]in Run;rewrite fix_clock_evaluate,(evaluate_eqn(If _ _ _))in Run;cbn[evaluate_body]in Run;rewrite Guard in Run.
destruct(w2n sp<=?w2n item)eqn:Test;cbn[ValWord]in Run.
+change(negb(bool_decide(n2w 1=n2w 0:>word 64)))with true in Run;cbn iota in Run;rewrite evaluate_eqn in Run;cbn[evaluate_body eval]in Run;destruct(FLOOKUP(eshapes x)(strlit "EvmErr"))in Run;[destruct(_&&_)%bool in Run|];injection Run as<- <-;first[exact Lx|exact(data x(empty_locals x)eq_refl eq_refl Lx)].
+change(negb(bool_decide(n2w 0=n2w 0:>word 64)))with false in Run;cbn iota in Run;rewrite evaluate_eqn in Run;cbn[evaluate_body]in Run.
rewrite evaluate_eqn in Run;cbn[evaluate_body]in Run;rewrite fix_clock_evaluate in Run.
apply N.leb_gt in Test;destruct(evaluate(swap_call,x))as[[err|]u]eqn:Swap in Run.
*injection Run as<- <-;exact(Yf8c x u item sp _ Mx Fr It Height Test Lx Swap Flow).
*pose proof(Yf8c x u item sp _ Mx Fr It Height Test Lx Swap Logic.I)as Lu.
exact(phrase swap_end u t 1 r eq_refl(YI _ _ _ _ Swap Mx)Fr Lu Run ltac:(destruct r as[[| | | |v|tag ex|evt]|];exact Flow||contradiction)).
Qed.
Theorem Yf8e b(s t:state 64 F)r:144<=b<=159 ->Ya s(strlit "op")(n2w b) ->mapped s ->YH ev ->P s ->evaluate(dispatcher,s)=(r,t) ->Yah r ->P t.
Proof.
intros Range O M Fr Live Run Good;pose proof(YdAl b Range)as L.
unfold QTJ.routed_leaf in L;destruct(Yf6 _ _)as[[cost[leaf|]]|]eqn:R;try discriminate L;injection L as ->.
destruct(Yly _ _ _ R s O)as(_&Path&_);rewrite Path in Run.
set(en:=set_locals(YdAn(n2w(b-143)))(dec_clock s)).
assert(A:Ya en(strlit "item")(n2w(b-143)))by(unfold Ya,en,YdAn;cbn[locals set_locals];rewrite FLOOKUP_UPDATE;reflexivity).
assert(Exit:exists result u,evaluate(Yh guestFn_op_swap,en)=(result,u) /\Yah result/\Yx t=Yx u).
{ destruct r as[[| | | |v|tag ex|evt]|];try contradiction.
- destruct(YdAp b s t v Range(proj1 M)O Run)as(value&u&Body&End);exists(Some(panSem.Return value)),u;auto.
- change(tag=strlit "EvmErr")in Good;subst tag;destruct(YdAq b s t ex Range(proj1 M)O Run)as(u&Body&End);exists(Some(Exception(strlit "EvmErr")ex)),u;exact(conj Body(conj eq_refl End)). }
destruct Exit as(result&u&Body&G&End).
pose proof(Yf8d en u _ result M Fr A(data s en eq_refl eq_refl Live)Body G)as Lu.
apply(data u t End);[|exact Lu].
rewrite(proj1(evaluate_invariants _ _ _ _ Run)).
exact(eq_sym(proj1(evaluate_invariants _ _ _ _ Body))).
Qed.
End SwapInvariantMem.
End QbAj.
Module QU4.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QT QN QU Qbd QaP Qao Qaa QZ Qer QaI QaF FrameIterationWork QJ Qab.
Open Scope N_scope.
Import Parameters.
Import Qbs QQ ProtectedGlobal Qae.
Import QdO QZ Qaa QaU QfX QaF QaA Qap Qaj.
Local Opaque Yi guestAst evaluate dispatcher.
Import QDw Qa3.
Import QkI QbAj QRx QLw QAk QbAh QX2 QOh QbF QbZ QdO QaS Qae Qwf QtQ.
Open Scope N_scope.
Local Opaque evaluate Yi.
Lemma YSX {F}(x:state 64 F)ev rec tail:YuS x ev rec tail ->exists hp,Yn x hp.
Proof.
intros((tab&keys&nodes&ord&cap&size&stride&_&R&_) &_).
destruct(ready_heap x tab keys nodes ord cap size stride R)as(hp&H&_);exists hp;exact H.
Qed.
Lemma Yf8f {F}(x y:state 64 F)root stack ev rec tail:nested_frames root stack((ev,rec)::tail) ->Yx y=Yx x ->memaddrs y=memaddrs x ->YuS x ev rec tail ->YuS y ev rec tail.
Proof.
intros N D A Px;destruct(YSX x ev rec tail Px)as(hp&Hp).
pose proof(f_equal fst D:memory y=memory x)as Mem;pose proof(f_equal snd D:globals y=globals x)as Gl.
apply(Yf8L x y root stack ev rec tail hp N Px Hp A);[intros low L;unfold YaK in*;rewrite Gl;exact L|intros;rewrite Mem;reflexivity|intros;rewrite Mem;reflexivity].
Qed.
  Theorem Yf8g {F} b(s t:state 64 F)root stack ev rec tail l r:144<=b<=159 ->Ya s(strlit "op")(n2w b) ->mapped s ->nested_frames root stack((ev,rec)::tail) ->YaB s ev rec ->YuS s ev rec tail ->YDI s ev rec l ->Yj s ev 88=panSem.Word l ->evaluate(dispatcher,s)=(r,t) ->Yah r ->YaB t ev rec/\YuS t ev rec tail/\YDI t ev rec l/\Yj t ev 88=panSem.Word l.
Proof.
intros Range O M N Live Ps Pl L88 Run Flow.
destruct(YaM _ _ _ N)as((Fe&Gap&_) &_).
pose proof Fe as(_&Roof&_);change scratchEnd with 2965299200 in Roof.
set(P:=fun x:state 64 F=>YaB x ev rec/\YuS x ev rec tail/\YDI x ev rec l/\Yj x ev 88=panSem.Word l).
change(P t).
refine(Yf8e ev rec P _ _ _ _ b s t r Range O M Fe _ Run Flow).
- intros x y D A(Sx&Px&Plx&Lx);pose proof(f_equal fst D:memory y=memory x)as Mem.
split;[exact(Yey x y ev rec D Sx)|split;[exact(Yf8f x y root stack ev rec tail N D A Px)|]].
split;[intros b0 c Bb Cc;unfold Yj in Bb,Cc;rewrite Mem in Bb,Cc;exact(Plx b0 c Bb Cc)|unfold Yj in*;rewrite Mem;exact Lx].
- intros x(Sx&_);exact(proj1 Sx).
- intros stmt x y fuel rr Checked Mx Fx(Sx&Px&Plx&Lx)E Good.
destruct(YSX x ev rec tail Px)as(hp&Hp).
pose proof Sx as(St&Bk&R).
split;[exact(Y09 stmt x y ev rec fuel rr Checked Mx Fx St Bk R E Good)|].
split;[exact(Yf8Z stmt x y root stack ev rec tail l hp fuel rr Checked Mx N Px Hp Sx Lx Plx E Good)|].
exact(Yf8a stmt x y ev rec l fuel rr Checked Mx Fx Gap Sx Plx Lx E Good).
- intros x y i j sp rv Mx Fx I J H Li Lj(Sx&Px&Plx&Lx)E.
destruct(YSX x ev rec tail Px)as(hp&Hp).
destruct(Ye0C x y ev rec i j sp rv Mx Fx Gap I J H Li Lj Sx E)as(Sy&_).
pose proof Sx as((Ev&Cur&Empty&Placed) &_&_).
pose proof Placed as(b0&h&c&fp&top&B&Hh&C&Size&Limit&Floor&Fit&Top&Fpt&Lo&Order&End).
rewrite H in Hh;injection Hh as<-.
destruct(Ye08 x y ev i j sp b0 c rv Mx Fx Ev I J H B Fit Size Li Lj E)as(G&Keep).
assert(Off:forall k,k<=232 ->w2n(ev+n2w k)%w=w2n ev+k)by(intros k K;apply Yo;change(dimword 64)with 18446744073709551616;lia).
assert(Fk:forall k,k<=232 ->memory y(ev+n2w k)%w=memory x(ev+n2w k)%w)by(intros k K;apply Keep;unfold Ymu;rewrite Off by lia;lia).
split;[exact Sy|split].
+apply(Yf8M x y root stack ev rec tail i j sp hp rv N Px Hp Mx I J H Li Lj Sx);[|exact E].
intros b1 c1 Bb Cc;destruct(Plx b1 c1 Bb Cc)as[P1|P1];[left;intros l' L';rewrite Lx in L';injection L' as<-;exact P1|right;exact P1].
+split;[intros b1 c1 Bb Cc;unfold Yj in Bb,Cc;rewrite Fk in Bb,Cc by lia;exact(Plx b1 c1 Bb Cc)|unfold Yj in*;rewrite Fk by lia;exact Lx].
- exact(conj Live(conj Ps(conj Pl L88))).
Qed.
Import Qfb QfX Qf0 QaF Qap QaA.
  Theorem Yf8h {F}(s t:state 64 F)root stack ev rec tail l b:144<=b<=159 ->eval s Yar=Some(ValWord(n2w b)) ->mapped s ->nested_frames root stack((ev,rec)::tail) ->YaB s ev rec ->YuS s ev rec tail ->YDI s ev rec l ->Yj s ev 88=panSem.Word l ->evaluate(Yz,s)=(None,t) ->YaB t ev rec/\YuS t ev rec tail/\YDI t ev rec l/\Yj t ev 88=panSem.Word l.
Proof.
intros Range Fetch M N Live Ps Pl L88 Call.
destruct(YaM _ _ _ N)as((Fe&Gap&_) &_).
pose proof Fe as(_&Roof&_);change scratchEnd with 2965299200 in Roof.
set(en:=YaY s(n2w b)).
assert(Action:forall z r,evaluate(dispatcher,en)=(r,z) ->Yah r ->YaB z ev rec/\YuS z ev rec tail/\YDI z ev rec l/\Yj z ev 88=panSem.Word l).
{ intros z r Run Good;exact(Yf8g b en z root stack ev rec tail l r Range eq_refl M N Live Ps Pl L88 Run Good). }
destruct(YaD YF Yz s)as(k&W).
destruct(YgS s t(n2w b)k(proj1 M)Fetch Call W)as(z&j&J& [(rv&Run& -> &_)|(exn&h&Run&Handler&H&_)]).
- exact(Action z _ Run Logic.I).
- destruct(Action z _ Run eq_refl)as(Lz&Pz&Plz&Lxz);pose proof(YI _ en _ _ Run M)as Mz.
lazymatch type of Handler with evaluate(_,?st)=_=>set(caught:=st)in*end.
destruct(Yh5 caught t exn(proj1 Mz)eq_refl Handler)as(err&ls&u&v&_&Arg&Body&End).
set(entry:=set_locals ls(dec_clock caught))in*.
pose proof Lz as((Ev&Cur&Empty&_) &_&_).
pose proof(YcS z ev rec Lz)as Rlow.
assert(Mem:memory t=memory u)by exact(f_equal(@memory 64 F)End).
assert(Gl:globals t=globals u)by exact(f_equal(@globals 64 F)End).
assert(Ad:memaddrs t=memaddrs u)by exact(f_equal(@memaddrs 64 F)End).
destruct(YSX z ev rec tail Pz)as(hpz&Hpz).
assert(Pu:YuS u ev rec tail)by exact(Yf8W entry u root stack ev rec tail hpz err v N Pz Hpz Mz Empty Ev Cur Rlow Arg Body).
destruct(YoS entry u ev rec err v[]eq_refl Mz Empty Ev Cur Fe Gap Arg Body)as(_&Keep).
assert(Off:forall i,i<=232 ->w2n(ev+n2w i)%w=w2n ev+i)by(intros i I;apply Yo;change(dimword 64)with 18446744073709551616;lia).
assert(R32:w2n(rec+n2w 32)%w=w2n rec+32)by(apply Yo;change(dimword 64)with 18446744073709551616;lia).
assert(Fk:forall q,List.In q[8;88;232] ->memory u(ev+n2w q)%w=memory entry(ev+n2w q)%w).
{ intros q K;apply Keep;split.
- intros i I E;apply(f_equal(@w2n 64))in E;destruct K as[<-|[<-|[<-|[]]]];destruct I as[<-|[<-|[<-|[<-|[<-|[<-|[<-|[]]]]]]]];rewrite !Off in E by lia;lia.
- intro E;apply(f_equal(@w2n 64))in E;rewrite Off,R32 in E by(destruct K as[<-|[<-|[<-|[]]]];lia);destruct K as[<-|[<-|[<-|[]]]];lia. }
split;[exact(Yey u t ev rec(f_equal(@Yx _)End)(Y9G entry u ev rec err v Mz Fe Gap Lz Arg Body))|].
split;[exact(Yf8f u t root stack ev rec tail N(f_equal(@Yx _)End)Ad Pu)|].
split.
+intros b1 c1 Bb Cc;unfold Yj in Bb,Cc;rewrite Mem,Fk in Bb,Cc by(cbn;auto);exact(Plz b1 c1 Bb Cc).
+unfold Yj;rewrite Mem,Fk by(cbn;auto);exact Lxz.
Qed.
End QU4.
Module QbAk.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import lemmas.
Import asm.
Import Qcp Qab Qaj QQ Qbf QT QN Qao QZ Qbm QaU Qfd QfK QeR QU QJ QarC QarF QarE QarL QarH QarK QarJ QarI QarG QarD Qa3D Qbd QKE Qam Qc2 QbJ QarN Qbn.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QT QN QU Qbd QaP Qao QZ Qer QaI FrameIterationWork QJ Qab.
Import Parameters.
Import extra.
Import QQ QaU Qaj QarP Qcp Qfr.
Section ExtendedSwapsMem.
Context {F:Type}(ev rec:word 64)(P:state 64 F->Prop).
Hypothesis Stack:forall s,P s ->Ya6 s ev rec.
Hypothesis Data:forall s t,Yx t=Yx s ->memaddrs t=memaddrs s ->P s ->P t.
Hypothesis Checked:forall stmt s t r,In stmt[Ye0J;Ye0e;Ye0n] ->mapped s ->YH ev ->P s ->evaluate(stmt,s)=(r,t) ->YaZ r ->P t.
Hypothesis Positions:forall x u a b i j sp r,mapped x ->YH ev ->eval x a=Some(ValWord i) ->eval x b=Some(ValWord j) ->Yj x ev 16=panSem.Word sp ->w2n i<w2n sp ->w2n j<w2n sp ->P x ->evaluate(Ye0I a b,x)=(r,u) ->YaZ r ->P u.
Local Lemma Same_mem(s t:state 64 F):Yl t=Yl s ->P s ->P t.
Proof. intros E;exact(Data s t(f_equal(@Yx F)E)(f_equal(@memaddrs 64 F)E)). Qed.
Theorem Yf8i(x t:state 64 F)key a b i j mx r:mapped x ->YH ev ->Ya x key mx ->w2n mx+1<dimword 64 ->w2n i<=w2n mx ->w2n j<=w2n mx ->eval x a=Some(ValWord i) ->eval x b=Some(ValWord j) ->P x ->evaluate(Ye0K key a b,x)=(r,t) ->Yah r ->P t.
Proof.
intros Mx Fr Max Fit I J A B Lx Run Flow.
pose proof(Stack x Lx)as(V&_&_& (_base&sp&_cap&_fp&_top&_&Height&_)).
assert(H:eval x(Ybb(strlit "ev")16)=Some(ValWord sp))by(apply(Ye1 x ev _ _ V);[apply(Ycm x ev _ Mx Fr);[lia|reflexivity]|exact Height]).
assert(Lim:eval x(Ye0G key)=Some(ValWord(n2w(w2n mx+1)))).
{ cbn[Ye0G eval extra.OPT_MMAP];rewrite Max;change(Some(ValWord(mx+(n2w 1+n2w 0))%w)=Some(ValWord(n2w(w2n mx+1))));rewrite(proj1 WORD_ADD_0);rewrite<-(n2w_w2n mx)at 1;now rewrite word_add_n2w. }
assert(Guard:eval x(Ye0H key)=Some(@ValWord 64(if w2n sp<?w2n mx+1 then n2w 1 else n2w 0))).
{ unfold Ye0H;change(match eval x(Ybb(strlit "ev")16)with Some(Val(panSem.Word h))=>match eval x(Ye0G key)with Some(Val(panSem.Word l))=>Some(@ValWord 64(if word_cmp Lower h l then n2w 1 else n2w 0))|_=>None end|_=>None end=Some(@ValWord 64(if w2n sp<?w2n mx+1 then n2w 1 else n2w 0))).
rewrite H,Lim;cbn[ValWord word_cmp];rewrite word_lo_w2n,w2n_n2w,N.mod_small by exact Fit;reflexivity. }
unfold Ye0K in Run;rewrite evaluate_eqn in Run;cbn[evaluate_body]in Run;rewrite fix_clock_evaluate,(evaluate_eqn(If _ _ _))in Run;cbn[evaluate_body]in Run;rewrite Guard in Run.
destruct(w2n sp<?w2n mx+1)eqn:Test;cbn[ValWord]in Run.
+change(negb(bool_decide(n2w 1=n2w 0:>word 64)))with true in Run;cbn iota in Run;rewrite evaluate_eqn in Run;cbn[evaluate_body eval]in Run;destruct(FLOOKUP(eshapes x)(strlit "EvmErr"))in Run;[destruct(_&&_)%bool in Run|];injection Run as<- <-;first[exact Lx|exact(Same_mem x(empty_locals x)eq_refl Lx)].
+change(negb(bool_decide(n2w 0=n2w 0:>word 64)))with false in Run;cbn iota in Run;rewrite evaluate_eqn in Run;cbn[evaluate_body]in Run.
rewrite evaluate_eqn in Run;cbn[evaluate_body]in Run;rewrite fix_clock_evaluate in Run.
apply N.ltb_ge in Test;destruct(evaluate(Ye0I a b,x))as[[err|]u]eqn:Swap in Run.
*injection Run as<- <-;exact(Positions x u a b i j sp _ Mx Fr A B Height ltac:(lia)ltac:(lia)Lx Swap Flow).
*pose proof(Positions x u a b i j sp _ Mx Fr A B Height ltac:(lia)ltac:(lia)Lx Swap Logic.I)as Lu.
exact(Checked Ye0J u t r(or_introl eq_refl) (YI _ _ _ _ Swap Mx)Fr Lu Run ltac:(destruct r as[[| | | |v|tag ex|evt]|];exact Flow||contradiction)).
Qed.
Theorem Yf8j(s t:state 64 F)imm r:mapped s ->YH ev ->Ya s(strlit "imm")imm ->P s ->evaluate(Ye0Q,s)=(r,t) ->Yah r ->P t.
Proof.
intros M Fr Imm Live E Flow.
assert(Fn:FLOOKUP Yi(strlit "decode_single")=Some([(strlit "x",One)],(Yh guestFn_decode_single,One)))by(vm_compute;reflexivity).
unfold Ye0Q in E;rewrite evaluate_eqn in E;cbn[evaluate_body extra.OPT_MMAP eval]in E;rewrite Imm in E;cbn[option.OPTION_BIND]in E.
unfold lookup_code in E;rewrite(proj1 M),Fn in E;destruct(_&&_)%bool in E;[|injection E as<- <-;contradiction].
destruct(clock s=?0)in E;[injection E as<- <-;contradiction|];rewrite fix_clock_evaluate in E.
lazymatch type of E with context[evaluate(Yh guestFn_decode_single,?st)]=>set(en:=st)in E end.
destruct(evaluate(Yh guestFn_decode_single,en))as[o u]eqn:Body.
assert(Mu:mapped u)by(exact(YI _ _ _ _ Body M)).
assert(Eq:Yx u=Yx en).
{ apply(YdA(arithmetic_reader 1)(Yb2 1)(Yh guestFn_decode_single)ltac:(vm_compute;reflexivity)en u o(proj1 M)Body). }
assert(Lu:P u).
{ exact(Data s u Eq(proj1(evaluate_invariants _ _ _ _ Body))Live). }
destruct o as[[| | | |v|tag ex|evt]|];try solve[injection E as<- <-;contradiction].
- destruct(_&&_)%bool in E;[|injection E as<- <-;contradiction].
destruct(Ye0O en u imm v eq_refl Body)as(idx& -> &Small).
lazymatch type of E with context[evaluate(Ye0P,?st)]=>set(x:=st)in E end.
destruct(evaluate(Ye0P,x))as[res last]eqn:Tail;injection E as<- <-.
assert(Nval:Ya x(strlit "n")idx)by(reflexivity).
match goal with|- P ?dst=>apply(Same_mem last dst eq_refl)end.
exact(Yf8i x last(strlit "n")(panLang.Const(n2w 0))(Var Local(strlit "n")) (n2w 0)idx idx res Mu Fr Nval ltac:(change(dimword 64)with 18446744073709551616;lia) (N.le_0_l _) (N.le_refl _)eq_refl Nval(Same_mem u x eq_refl Lu)Tail Flow).
- injection E as<- <-;match goal with|- P ?dst=>exact(Same_mem u dst eq_refl Lu)end.
Qed.
Theorem Yf8k(s t:state 64 F)r:mapped s ->YH ev ->P s ->evaluate(Ye0S,s)=(r,t) ->Yah r ->P t.
Proof.
intros M Fr Live E Flow.
assert(Fn:FLOOKUP Yi(strlit "code_imm")=Some([],(Yh guestFn_code_imm,One)))by(vm_compute;reflexivity).
unfold Ye0S in E;rewrite evaluate_eqn in E;cbn[evaluate_body extra.OPT_MMAP eval]in E.
unfold lookup_code in E;rewrite(proj1 M),Fn in E;destruct(_&&_)%bool in E;[|injection E as<- <-;contradiction].
destruct(clock s=?0)in E;[injection E as<- <-;contradiction|];rewrite fix_clock_evaluate in E.
lazymatch type of E with context[evaluate(Yh guestFn_code_imm,?st)]=>set(en:=st)in E end.
destruct(evaluate(Yh guestFn_code_imm,en))as[o u]eqn:Body.
assert(Mu:mapped u)by(exact(YI _ _ _ _ Body M)).
assert(Eq:Yx u=Yx en).
{ apply(YdA(arithmetic_reader 1)(Yb2 1)(Yh guestFn_code_imm)ltac:(vm_compute;reflexivity)en u o(proj1 M)Body). }
assert(Lu:P u).
{ exact(Data s u Eq(proj1(evaluate_invariants _ _ _ _ Body))Live). }
destruct o as[[| | | |v|tag ex|evt]|];try solve[injection E as<- <-;contradiction].
- destruct(_&&_)%bool eqn:Shapes in E;[|injection E as<- <-;contradiction].
apply andb_true_iff in Shapes as(S&T);apply bool_decide_spec in S,T.
destruct(YfC v ltac:(congruence))as[imm ->].
lazymatch type of E with context[evaluate(Ye0Q,?st)]=>set(x:=st)in E end.
destruct(evaluate(Ye0Q,x))as[res last]eqn:Tail;injection E as<- <-.
assert(Nval:Ya x(strlit "imm")imm)by(reflexivity).
match goal with|- P ?dst=>apply(Same_mem last dst eq_refl)end.
exact(Yf8j x last imm res Mu Fr Nval(Same_mem u x eq_refl Lu)Tail Flow).
- injection E as<- <-;match goal with|- P ?dst=>exact(Same_mem u dst eq_refl Lu)end.
Qed.
Theorem Yf8l(s t:state 64 F)i j r:mapped s ->YH ev ->Ya s(strlit "n")i ->Ya s(strlit "m")j ->w2n i<=16 ->w2n j<=29 ->P s ->evaluate(Ye0b,s)=(r,t) ->Yah r ->P t.
Proof.
intros M Fr I J Bi Bj Live E Flow.
assert(Fn:FLOOKUP Yi(strlit "max")=Some([(strlit "a",One);(strlit "b",One)],(Yh guestFn_max,One)))by(vm_compute;reflexivity).
unfold Ye0b in E;rewrite evaluate_eqn in E;cbn[evaluate_body extra.OPT_MMAP eval]in E;rewrite I,J in E;cbn[option.OPTION_BIND]in E.
unfold lookup_code in E;rewrite(proj1 M),Fn in E;destruct(_&&_)%bool in E;[|injection E as<- <-;contradiction].
destruct(clock s=?0)in E;[injection E as<- <-;contradiction|];rewrite fix_clock_evaluate in E.
lazymatch type of E with context[evaluate(Yh guestFn_max,?st)]=>set(en:=st)in E end.
destruct(evaluate(Yh guestFn_max,en))as[o u]eqn:Body.
assert(Mu:mapped u)by(exact(YI _ _ _ _ Body M)).
assert(Eq:Yx u=Yx en).
{ apply(YdA(arithmetic_reader 1)(Yb2 1)(Yh guestFn_max)ltac:(vm_compute;reflexivity)en u o(proj1 M)Body). }
assert(Lu:P u).
{ exact(Data s u Eq(proj1(evaluate_invariants _ _ _ _ Body))Live). }
destruct o as[[| | | |v|tag ex|evt]|];try solve[injection E as<- <-;contradiction].
- destruct(_&&_)%bool in E;[|injection E as<- <-;contradiction].
pose proof(YadB false en i j eq_refl eq_refl _ _ Body)as ->.
lazymatch type of E with context[evaluate(Ye0a,?st)]=>set(x:=st)in E end.
destruct(evaluate(Ye0a,x))as[res last]eqn:Tail;injection E as<- <-.
assert(Nval:Ya x(strlit "mx")(YTc false i j))by(reflexivity).
assert(L:Ya x(strlit "n")i)by(unfold Ya,x;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact I).
assert(R:Ya x(strlit "m")j)by(unfold Ya,x;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact J).
pose proof(YadF false i j)as Bound;cbn iota in Bound.
match goal with|- P ?dst=>apply(Same_mem last dst eq_refl)end.
exact(Yf8i x last(strlit "mx")(Var Local(strlit "n"))(Var Local(strlit "m"))i j(YTc false i j)res Mu Fr Nval ltac:(change(dimword 64)with 18446744073709551616;lia)ltac:(lia)ltac:(lia)L R(Same_mem u x eq_refl Lu)Tail Flow).
- injection E as<- <-;match goal with|- P ?dst=>exact(Same_mem u dst eq_refl Lu)end.
Qed.
Theorem Yf8m(s t:state 64 F)imm r:mapped s ->YH ev ->w2n imm<256 ->let k:=word_xor imm(n2w 143)in Ya s(strlit "q")(word_lsr k 4) ->Ya s(strlit "r")(word_and k(n2w 15)) ->P s ->evaluate(Ye0i,s)=(r,t) ->Yah r ->P t.
Proof.
intros M Fr Small k Q R Live Run Flow;unfold Ye0i in Run;rewrite evaluate_eqn in Run;cbn[evaluate_body]in Run;rewrite fix_clock_evaluate in Run.
destruct(evaluate(Ye0e,s))as[[err|]x]eqn:Branch in Run.
- injection Run as<- <-;exact(Checked Ye0e s x _(or_intror(or_introl eq_refl))M Fr Live Branch Flow).
- pose proof(Ye0h s x _ _ Q R Branch)as Facts.
pose proof(Ye0Z imm Small)as Fit;unfold Ye0X in Fit;fold k in Fit.
destruct(w2n(word_lsr k 4)<?w2n(word_and k(n2w 15)))eqn:Choose;cbn iota in Facts,Fit;destruct Facts as(E&I&J);destruct Fit as(Bi&Bj);exact(Yf8l x t _ _ r(YI _ _ _ _ Branch M)Fr I J Bi Bj(Same_mem s x E Live)Run Flow).
Qed.
Theorem Yf8n(s t:state 64 F)imm r:mapped s ->YH ev ->Ya s(strlit "imm")imm ->w2n imm<256 ->P s ->evaluate(Ye0k,s)=(r,t) ->Yah r ->P t.
Proof.
intros M Fr Imm Small Live Run Flow.
set(k:=word_xor imm(n2w 143)).
assert(K:eval s exk=Some(ValWord k))by(cbn[exk exlocal eval extra.OPT_MMAP];rewrite Imm;reflexivity).
unfold Ye0k in Run;destruct(Ye0l _ _ _ _ _ _ _ K Run)as(t1&E1&F1).
lazymatch type of E1 with evaluate(_,?st)=_=>set(s1:=st)in E1 end.
assert(Q:eval s1 exq=Some(ValWord(word_lsr k 4)))by reflexivity.
destruct(Ye0l _ _ _ _ _ _ _ Q E1)as(t2&E2&F2).
lazymatch type of E2 with evaluate(_,?st)=_=>set(s2:=st)in E2 end.
assert(R:eval s2 exr=Some(ValWord(word_and k(n2w 15))))by reflexivity.
destruct(Ye0l _ _ _ _ _ _ _ R E2)as(t3&E3&F3).
destruct(Ye0l _ _ _(panLang.Const(n2w 0))_(n2w 0)_ eq_refl E3)as(t4&E4&F4).
destruct(Ye0l _ _ _(panLang.Const(n2w 0))_(n2w 0)_ eq_refl E4)as(t5&E5&F5).
lazymatch type of E5 with evaluate(_,?st)=_=>set(s5:=st)in E5 end.
apply(Same_mem t5 t ltac:(congruence)).
exact(Yf8m s5 t5 imm r M Fr Small eq_refl eq_refl(Same_mem s s5 eq_refl Live)E5 Flow).
Qed.
Lemma Yf8o(s t:state 64 F)imm r:mapped s ->YH ev ->Ya s(strlit "imm")imm ->w2n imm<256 ->P s ->evaluate(Ye0o,s)=(r,t) ->Yah r ->P t.
Proof.
intros M Fr Imm Small Live E Good;unfold Ye0o in E;rewrite evaluate_eqn in E;cbn[evaluate_body]in E;rewrite fix_clock_evaluate in E.
destruct(evaluate(Ye0n,s))as[[err|]x]eqn:G in E.
- injection E as<- <-;exact(Checked Ye0n s x _(or_intror(or_intror(or_introl eq_refl)))M Fr Live G Good).
- assert(x=s)as ->.
{ rewrite evaluate_eqn in G;cbn[Ye0n Yh guestFn_op_exchange body evaluate_body]in G.
lazymatch type of G with context[eval s ?e]=>destruct(eval s e)as[[[w]| | ]|]in G end;try discriminate.
destruct(negb _)in G;rewrite evaluate_eqn in G;cbn[evaluate_body eval]in G.
- destruct(FLOOKUP _ _)in G;[destruct(_&&_)%bool in G|];discriminate.
- now injection G. }
exact(Yf8n s t imm r M Fr Imm Small Live E Good).
Qed.
Theorem Yf8p(s t:state 64 F)r:mapped s ->YH ev ->P s ->evaluate(Ye0q,s)=(r,t) ->Yah r ->P t.
Proof.
intros M Fr Live E Flow.
assert(Fn:FLOOKUP Yi(strlit "code_imm")=Some([],(Yh guestFn_code_imm,One)))by(vm_compute;reflexivity).
unfold Ye0q in E;rewrite evaluate_eqn in E;cbn[evaluate_body extra.OPT_MMAP eval]in E.
unfold lookup_code in E;rewrite(proj1 M),Fn in E;destruct(_&&_)%bool in E;[|injection E as<- <-;contradiction].
destruct(clock s=?0)in E;[injection E as<- <-;contradiction|];rewrite fix_clock_evaluate in E.
lazymatch type of E with context[evaluate(Yh guestFn_code_imm,?st)]=>set(en:=st)in E end.
destruct(evaluate(Yh guestFn_code_imm,en))as[o u]eqn:Body.
assert(Mu:mapped u)by(exact(YI _ _ _ _ Body M)).
assert(Eq:Yx u=Yx en).
{ apply(YdA(arithmetic_reader 1)(Yb2 1)(Yh guestFn_code_imm)ltac:(vm_compute;reflexivity)en u o(proj1 M)Body). }
assert(Lu:P u).
{ exact(Data s u Eq(proj1(evaluate_invariants _ _ _ _ Body))Live). }
destruct o as[[| | | |v|tag ex|evt]|];try solve[injection E as<- <-;contradiction].
- destruct(_&&_)%bool eqn:Shapes in E;[|injection E as<- <-;contradiction].
apply andb_true_iff in Shapes as(S&T);apply bool_decide_spec in S,T.
destruct(Ye0W en u v Body)as(imm& -> &Small).
lazymatch type of E with context[evaluate(Ye0o,?st)]=>set(x:=st)in E end.
destruct(evaluate(Ye0o,x))as[res last]eqn:Tail;injection E as<- <-.
assert(Nval:Ya x(strlit "imm")imm)by(reflexivity).
match goal with|- P ?dst=>apply(Same_mem last dst eq_refl)end.
exact(Yf8o x last imm res Mu Fr Nval Small(Same_mem u x eq_refl Lu)Tail Flow).
- injection E as<- <-;match goal with|- P ?dst=>exact(Same_mem u dst eq_refl Lu)end.
Qed.
End ExtendedSwapsMem.
Section ChargedExtendedSwapsMem.
Context {F:Type}(ev rec:word 64)(P:state 64 F->Prop).
Hypothesis Stack:forall s,P s ->Ya6 s ev rec.
Hypothesis Data:forall s t,Yx t=Yx s ->memaddrs t=memaddrs s ->P s ->P t.
Hypothesis Checked:forall stmt s t fuel r,Yel(effect_function YcP fuel)stmt=true ->mapped s ->YH ev ->P s ->evaluate(stmt,s)=(r,t) ->YaZ r ->P t.
Hypothesis Positions:forall x u a b i j sp r,mapped x ->YH ev ->eval x a=Some(ValWord i) ->eval x b=Some(ValWord j) ->Yj x ev 16=panSem.Word sp ->w2n i<w2n sp ->w2n j<w2n sp ->P x ->evaluate(Ye0I a b,x)=(r,u) ->YaZ r ->P u.
Local Lemma Yf8q stmt s t r:In stmt[Ye0J;Ye0e;Ye0n] ->mapped s ->YH ev ->P s ->evaluate(stmt,s)=(r,t) ->YaZ r ->P t.
Proof. intros[<-|[<-|[<-|[]]]];apply(Checked _ s t 1 r);reflexivity. Qed.
Theorem Yf8r(s t:state 64 F)r:mapped s ->YH ev ->P s ->evaluate(Yh guestFn_op_swapn,s)=(r,t) ->Yah r ->P t.
Proof.
intros M Fr Live Run Flow;change(evaluate(Seq(push_charge(n2w 1))Ye0S,s)=(r,t))in Run.
rewrite evaluate_eqn in Run;cbn[evaluate_body]in Run;rewrite fix_clock_evaluate in Run.
destruct(evaluate(push_charge(n2w 1),s))as[[err|]x]eqn:Charge in Run.
- injection Run as<- <-;exact(Checked _ s x 1 _(push_charge_checked _)M Fr Live Charge Flow).
- exact(Yf8k ev rec P Stack Data Yf8q Positions x t r(YI _ _ _ _ Charge M)Fr(Checked _ s x 1 _(push_charge_checked _)M Fr Live Charge Logic.I)Run Flow).
Qed.
Theorem Yf8s(s t:state 64 F)r:mapped s ->YH ev ->P s ->evaluate(Yh guestFn_op_exchange,s)=(r,t) ->Yah r ->P t.
Proof.
intros M Fr Live Run Flow;change(evaluate(Seq(push_charge(n2w 1))Ye0q,s)=(r,t))in Run.
rewrite evaluate_eqn in Run;cbn[evaluate_body]in Run;rewrite fix_clock_evaluate in Run.
destruct(evaluate(push_charge(n2w 1),s))as[[err|]x]eqn:Charge in Run.
- injection Run as<- <-;exact(Checked _ s x 1 _(push_charge_checked _)M Fr Live Charge Flow).
- exact(Yf8p ev rec P Stack Data Yf8q Positions x t r(YI _ _ _ _ Charge M)Fr(Checked _ s x 1 _(push_charge_checked _)M Fr Live Charge Logic.I)Run Flow).
Qed.
End ChargedExtendedSwapsMem.
Lemma Yf8t {F}(s t:state 64 F)op f p(P:state 64 F->Prop)r: (exists cost,Yf6 op dispatcher=Some(cost,Some(Yki f))) ->lookup_code Yi f(@nil(panSem.v 64))=Some(p,(FEMPTY,One)) ->Ya s(strlit "op")op ->mapped s -> (forall x y,Yx y=Yx x ->memaddrs y=memaddrs x ->P x ->P y) -> (forall z out,evaluate(p,set_locals FEMPTY(dec_clock s))=(out,z) ->Yah out ->P z) ->evaluate(dispatcher,s)=(r,t) ->Yah r ->P t.
Proof.
intros(cost&Route)Look Op M Move Body Run Flow.
destruct(Yly _ _ _ Route s Op)as(_&Eq&_);rewrite Eq in Run.
unfold Yki in Run;rewrite(evaluate_eqn(Seq _ _))in Run;cbn[evaluate_body]in Run;rewrite fix_clock_evaluate,(evaluate_eqn(panLang.Call _ _ _))in Run;cbn[evaluate_body extra.OPT_MMAP]in Run.
rewrite(proj1 M),Look in Run;destruct(clock s=?0);[injection Run as<- <-;contradiction|];rewrite fix_clock_evaluate in Run.
destruct(evaluate(p,set_locals FEMPTY(dec_clock s)))as[[o|]u]eqn:Inner.
2:{ injection Run as<- <-;contradiction. }
destruct o;try solve[injection Run as<- <-;contradiction].
- destruct(negb _)in Run;[injection Run as<- <-;contradiction|].
rewrite evaluate_eqn in Run;cbn[evaluate_body eval]in Run;destruct(_<=?_)in Run;injection Run as<- <-;[|contradiction].
eapply(Move u);[reflexivity|reflexivity|exact(Body u _ eq_refl Logic.I)].
- injection Run as<- <-;eapply(Move u);[reflexivity|reflexivity|exact(Body u _ eq_refl Flow)].
Qed.
End QbAk.
Module Qd5.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QT QN QU Qbd QaP Qao Qaa QZ Qer QaI QaF FrameIterationWork QJ Qab.
Open Scope N_scope.
Import Parameters.
Import Qbs QQ ProtectedGlobal.
Import QdO QZ Qaa Qfd QfK QaU QeR QfX QaF QaA Qap Qbm Qaj.
Local Opaque Yi guestAst evaluate dispatcher.
Import QkI QAk QbAh QX2.
Import QT QN QU Qbd QaP Qao Qer QaI FrameIterationWork QJ Qab.
Import Qbs QQ ProtectedGlobal.
Import QdO QZ Qaa Qfd QfK QaU QeR Qbm Qaj Qa6 QDw QtQ QbZ Qwf Qj5 Qa3 QbF QPa Qgi Qkh Qbr QaR Qa5 QLw QRx QlN QU4 QbAk QEy Qfb QfX Qf0 QaF Qap QaA.
Open Scope N_scope.
Local Opaque evaluate Yi.
Definition xinv {F}(ev rec:word 64)tail l(x:state 64 F):=YaB x ev rec/\YuS x ev rec tail/\YDI x ev rec l/\Yj x ev 88=panSem.Word l.
Lemma Ygw {F}(x y:state 64 F)root stack ev rec tail l:nested_frames root stack((ev,rec)::tail) ->Yx y=Yx x ->memaddrs y=memaddrs x ->xinv ev rec tail l x ->xinv ev rec tail l y.
Proof.
intros N D A(Sx&Px&Plx&Lx);pose proof(f_equal fst D:memory y=memory x)as Mem.
split;[exact(Yey x y ev rec D Sx)|split;[exact(Yf8f x y root stack ev rec tail N D A Px)|]].
split;[intros b0 c Bb Cc;unfold Yj in Bb,Cc;rewrite Mem in Bb,Cc;exact(Plx b0 c Bb Cc)|unfold Yj in*;rewrite Mem;exact Lx].
Qed.
Lemma Yf8u {F}stmt(x y:state 64 F)root stack ev rec tail l fuel rr:nested_frames root stack((ev,rec)::tail) ->Yel(effect_function YcP fuel)stmt=true ->mapped x ->xinv ev rec tail l x ->evaluate(stmt,x)=(rr,y) ->YaZ rr ->xinv ev rec tail l y.
Proof.
intros N Checked Mx(Sx&Px&Plx&Lx)E Good.
destruct(YaM _ _ _ N)as((Fx&Gap&_) &_).
destruct(YSX x ev rec tail Px)as(hp&Hp).
pose proof Sx as(St&Bk&R).
split;[exact(Y09 stmt x y ev rec fuel rr Checked Mx Fx St Bk R E Good)|].
split;[exact(Yf8Z stmt x y root stack ev rec tail l hp fuel rr Checked Mx N Px Hp Sx Lx Plx E Good)|].
exact(Yf8a stmt x y ev rec l fuel rr Checked Mx Fx Gap Sx Plx Lx E Good).
Qed.
Lemma Yf8v {F}(x y:state 64 F)root stack ev rec tail l i j sp rv:nested_frames root stack((ev,rec)::tail) ->mapped x ->Ya x(strlit "i")i ->Ya x(strlit "j")j ->Yj x ev 16=panSem.Word sp ->w2n i<w2n sp ->w2n j<w2n sp ->xinv ev rec tail l x ->evaluate(Yh guestFn_stack_swap_positions,x)=(Some(panSem.Return rv),y) ->xinv ev rec tail l y.
Proof.
intros N Mx I J H Li Lj(Sx&Px&Plx&Lx)E.
destruct(YaM _ _ _ N)as((Fx&Gap&_) &_).
pose proof Fx as(_&Roof&_);change scratchEnd with 2965299200 in Roof.
destruct(YSX x ev rec tail Px)as(hp&Hp).
destruct(Ye0C x y ev rec i j sp rv Mx Fx Gap I J H Li Lj Sx E)as(Sy&_).
pose proof Sx as((Ev&Cur&Empty&Placed) &_&_).
pose proof Placed as(b0&h&c&fp&top&B&Hh&C&Size&Limit&Floor&Fit&Top&Fpt&Lo&Order&End).
rewrite H in Hh;injection Hh as<-.
destruct(Ye08 x y ev i j sp b0 c rv Mx Fx Ev I J H B Fit Size Li Lj E)as(G&Keep).
assert(Off:forall k,k<=232 ->w2n(ev+n2w k)%w=w2n ev+k)by(intros k K;apply Yo;change(dimword 64)with 18446744073709551616;lia).
assert(Fk:forall k,k<=232 ->memory y(ev+n2w k)%w=memory x(ev+n2w k)%w)by(intros k K;apply Keep;unfold Ymu;rewrite Off by lia;lia).
split;[exact Sy|split].
+apply(Yf8M x y root stack ev rec tail i j sp hp rv N Px Hp Mx I J H Li Lj Sx);[|exact E].
intros b1 c1 Bb Cc;destruct(Plx b1 c1 Bb Cc)as[P1|P1];[left;intros l' L';rewrite Lx in L';injection L' as<-;exact P1|right;exact P1].
+split;[intros b1 c1 Bb Cc;unfold Yj in Bb,Cc;rewrite Fk in Bb,Cc by lia;exact(Plx b1 c1 Bb Cc)|unfold Yj in*;rewrite Fk by lia;exact Lx].
Qed.
  Lemma Yf8w {F}(s t:state 64 F)root stack ev rec tail l left_arg right_arg i j sp r:nested_frames root stack((ev,rec)::tail) ->mapped s ->eval s left_arg=Some(ValWord i) ->eval s right_arg=Some(ValWord j) ->Yj s ev 16=panSem.Word sp ->w2n i<w2n sp ->w2n j<w2n sp ->xinv ev rec tail l s ->evaluate(panLang.Call(Some(None,None))(strlit "stack_swap_positions")[left_arg;right_arg],s)=(r,t) ->YaZ r ->xinv ev rec tail l t.
Proof.
intros N M Left Right Height FitsI FitsJ Live E Flow;rewrite evaluate_eqn in E;cbn[evaluate_body extra.OPT_MMAP]in E;rewrite Left,Right in E;cbn[option.OPTION_BIND]in E.
assert(Fn:FLOOKUP Yi(strlit "stack_swap_positions")=Some([(strlit "i",One);(strlit "j",One)],(Yh guestFn_stack_swap_positions,One)))by(vm_compute;reflexivity).
unfold lookup_code in E;rewrite(proj1 M),Fn in E;destruct(_&&_)%bool in E;[|injection E as<- <-;contradiction].
destruct(clock s=?0)in E;[injection E as<- <-;contradiction|];rewrite fix_clock_evaluate in E.
lazymatch type of E with context[evaluate(Yh guestFn_stack_swap_positions,?st)]=>set(en:=st)in E end.
destruct(evaluate(Yh guestFn_stack_swap_positions,en))as[[res|]u]eqn:Body;try rewrite Body in E.
2:{ injection E as<- <-;contradiction. }
destruct res as[| | | |v|tag ex|evt];try solve[injection E as<- <-;contradiction].
- destruct(negb _)in E;injection E as<- <-;[contradiction|].
apply(Ygw u(set_locals(locals s)u)root stack ev rec tail l N eq_refl eq_refl).
exact(Yf8v en u root stack ev rec tail l i j sp v N M eq_refl eq_refl Height FitsI FitsJ Live Body).
- injection E as<- <-;change(tag=strlit "EvmErr")in Flow;subst tag.
exfalso;exact(YA0(fun _=>false)(fun _ Bad=>False_rect _ ltac:(discriminate Bad)) (Yh guestFn_stack_swap_positions)eq_refl en u _(proj1 M)Body).
Qed.
  Theorem Yf8x {F} exchange(s t:state 64 F)root stack ev rec tail l:eval s Yar=Some(ValWord(n2w(YMk exchange))) ->mapped s ->nested_frames root stack((ev,rec)::tail) ->xinv ev rec tail l s ->evaluate(Yz,s)=(None,t) ->xinv ev rec tail l t.
Proof.
intros Fetch M N Live Call.
destruct(YaM _ _ _ N)as((Fe&Gap&_) &_).
pose proof Fe as(_&Roof&_);change scratchEnd with 2965299200 in Roof.
set(en:=YaY s(n2w(YMk exchange))).
assert(Action:forall z r,evaluate(dispatcher,en)=(r,z) ->Yah r ->xinv ev rec tail l z).
{ intros z r Run Good;destruct(Ye1R exchange)as(Route&Look).
apply(Yf8t en z _ _ _(xinv ev rec tail l)r Route Look eq_refl M(fun x y D A=>Ygw x y root stack ev rec tail l N D A));[|exact Run|exact Good].
intros u out Body Flow;set(entry:=set_locals FEMPTY(dec_clock en))in*.
assert(S:xinv ev rec tail l entry)by exact Live.
destruct exchange; [refine(Yf8s ev rec(xinv ev rec tail l)_ _ _ _ entry u out M Fe S Body Flow)|refine(Yf8r ev rec(xinv ev rec tail l)_ _ _ _ entry u out M Fe S Body Flow)].
all:first[exact(fun x(w:xinv ev rec tail l x)=>proj1(proj1 w)) |exact(fun x y D A=>Ygw x y root stack ev rec tail l N D A) |exact(fun x y a b i j sp r Mx _ Le Ri H Li Lj Lx E Fl=>Yf8w x y root stack ev rec tail l a b i j sp r N Mx Le Ri H Li Lj Lx E Fl) |exact(fun stmt x y fuel rr Checked Mx _ Lx E Fw=>Yf8u stmt x y root stack ev rec tail l fuel rr N Checked Mx Lx E Fw) |idtac].
}
destruct(YaD YF Yz s)as(k&W).
destruct(YgS s t(n2w(YMk exchange))k(proj1 M)Fetch Call W)as(z&j&J& [(rv&Run& -> &_)|(exn&h&Run&Handler&H&_)]).
- exact(Action z _ Run Logic.I).
- pose proof(Action z _ Run eq_refl)as(Lz&Pz&Plz&Lxz);pose proof(YI _ en _ _ Run M)as Mz.
lazymatch type of Handler with evaluate(_,?st)=_=>set(caught:=st)in*end.
destruct(Yh5 caught t exn(proj1 Mz)eq_refl Handler)as(err&ls&u&v&_&Arg&Body&End).
set(entry:=set_locals ls(dec_clock caught))in*.
pose proof Lz as((Ev&Cur&Empty&_) &_&_).
pose proof(YcS z ev rec Lz)as Rlow.
assert(Mem:memory t=memory u)by exact(f_equal(@memory 64 F)End).
assert(Ad:memaddrs t=memaddrs u)by exact(f_equal(@memaddrs 64 F)End).
destruct(YSX z ev rec tail Pz)as(hpz&Hpz).
assert(Pu:YuS u ev rec tail)by exact(Yf8W entry u root stack ev rec tail hpz err v N Pz Hpz Mz Empty Ev Cur Rlow Arg Body).
destruct(YoS entry u ev rec err v[]eq_refl Mz Empty Ev Cur Fe Gap Arg Body)as(_&Keep).
assert(Off:forall i,i<=232 ->w2n(ev+n2w i)%w=w2n ev+i)by(intros i I;apply Yo;change(dimword 64)with 18446744073709551616;lia).
assert(R32:w2n(rec+n2w 32)%w=w2n rec+32)by(apply Yo;change(dimword 64)with 18446744073709551616;lia).
assert(Fk:forall q,List.In q[8;88;232] ->memory u(ev+n2w q)%w=memory entry(ev+n2w q)%w).
{ intros q K;apply Keep;split.
- intros i I E;apply(f_equal(@w2n 64))in E;destruct K as[<-|[<-|[<-|[]]]];destruct I as[<-|[<-|[<-|[<-|[<-|[<-|[<-|[]]]]]]]];rewrite !Off in E by lia;lia.
- intro E;apply(f_equal(@w2n 64))in E;rewrite Off,R32 in E by(destruct K as[<-|[<-|[<-|[]]]];lia);destruct K as[<-|[<-|[<-|[]]]];lia. }
split;[exact(Yey u t ev rec(f_equal(@Yx _)End)(Y9G entry u ev rec err v Mz Fe Gap Lz Arg Body))|].
split;[exact(Yf8f u t root stack ev rec tail N(f_equal(@Yx _)End)Ad Pu)|].
split.
+intros b1 c1 Bb Cc;unfold Yj in Bb,Cc;rewrite Mem,Fk in Bb,Cc by(cbn;auto);exact(Plz b1 c1 Bb Cc).
+unfold Yj;rewrite Mem,Fk by(cbn;auto);exact Lxz.
Qed.
End Qd5.
Module Q2m.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QT QN QU Qbd QaP Qao Qaa QZ Qer QaI QaF FrameIterationWork QJ Qab.
Open Scope N_scope.
Import Parameters.
Import Qbs QQ Qag ProtectedGlobal Qad.
Import QZ Qaa Qfd QaU QeR QfX QaF QaA Qap Qbm Qaj.
Local Opaque Yi guestAst evaluate dispatcher.
Import QkI QbAh.
Import QKE QDw Qj5 Qa3 QPa Qkh Qbr QaR Qa5 QRx QvN QU4 QlQ Qf0.
Import QT QN QU Qbd QaP Qao Qer QaI FrameIterationWork QJ Qab.
Import Qbs Qag ProtectedGlobal Qad.
Import QZ Qaa Qfd QaU QeR QfX QaF QaA Qap Qbm Qaj QMI QMP QMj QOz Qa6 Qn3 Qwf Qgi QtQ Qd5 Qfb Qbb QQ QlS Qar QAk QfI QgR QTM QbF QaS QbZ.
Open Scope N_scope.
Local Opaque evaluate Yi.
Lemma YA3 {F}(x y:state 64 F):mapped x ->mapped y ->memaddrs y=memaddrs x.
Proof. intros(_&A)(_&B);rewrite A,B;reflexivity. Qed.
  Theorem Yf8y {F}(s t:state 64 F)root stack ev rec tail l hp nbytes r:mapped s ->nested_frames root stack((ev,rec)::tail) ->FLOOKUP(globals s)(strlit "heap_ptr")=Some(ValWord hp) ->w2n hp<=w2n Yy ->Ya s(strlit "nbytes")nbytes ->w2n nbytes<=32 ->xinv ev rec tail l s ->evaluate(YRs,s)=(r,t) ->Yah r ->xinv ev rec tail l t.
Proof.
intros M N Hp Hi Arg Size Live Run Good.
destruct(YaM _ _ _ N)as((Fr&Gap&_) &_).
pose proof Live as(Ls&Ps&Pl&L88).
pose proof(YcS s ev rec Ls)as Low.
assert(Buf:exists(x last:state 64 F),be x=be s/\mapped x/\memory x=memory s/\globals x=globals s|+ (strlit "heap_ptr",ValWord(Yac hp(n2w 32))) /\ Ya x(strlit "mark")hp/\Ya x(strlit "tmp")hp/\Ya x(strlit "nbytes")nbytes/\ w2n hp+32<=w2n Yy/\evaluate(Y5m,x)=(r,last) /\Yx t=Yx last).
{ destruct r as[[| | | |v|tag ex|evt]|];try contradiction;[exact(YdAa s t hp nbytes v M Hp Hi Arg Run)|change(tag=strlit "EvmErr")in Good;subst tag;exact(YdAc s t hp nbytes ex M Hp Hi Arg Run)]. }
destruct Buf as(x&last&Bx&Mx&Mem&Gx&Mk&Tmp&Nbytes&Fit&Buf&End).
assert(Tail:exists u z,be u=be x/\mapped u/\globals u=globals x|+ (strlit "heap_ptr",ValWord hp) /\YdS x u(w2n hp)(w2n nbytes) /\evaluate(YSF,u)=(r,z) /\Yx last=Yx z).
{ destruct r as[[| | | |v|tag ex|evt]|];try contradiction;[exact(YdAb x last hp nbytes hp v Mx Tmp Nbytes Mk Size ltac:(pose proof(w2n_lt Yy);lia)Buf)|change(tag=strlit "EvmErr")in Good;subst tag;exact(YdAd x last hp nbytes hp ex Mx Tmp Nbytes Mk Size ltac:(pose proof(w2n_lt Yy);lia)Buf)]. }
destruct Tail as(u&z&Bu&Mu&Gu&Outside&Tail&Last).
assert(Gl:globals u=globals s)by(rewrite Gu,Gx,FUPDATE_EQ;apply fmap_eq_flookup;intro key;rewrite FLOOKUP_UPDATE;destruct(decide _)as[E|];[subst key;symmetry;exact Hp|reflexivity]).
change(w2n Yy)with scratchStart in Fit.
assert(KeepU:forall a,(w2n a+8<=w2n hp \/scratchStart<=w2n a) ->memory u a=memory s a).
{ intros a A;rewrite Outside;[now rewrite Mem|destruct A;[left;lia|right;lia]]. }
pose proof Fr as(Pf&Roof&_);change scratchEnd with 2965299200 in Roof;change(scratchStart<=w2n ev)in Pf.
assert(Lu:xinv ev rec tail l u).
{ assert(Su:YaB u ev rec).
{ apply(Ydz0 s u ev rec Fr Gap Gl);[|exact Ls].
intros addr High;apply KeepU;right;lia. }
pose proof Ps as(Act&Tl&_).
assert(Seg:forall p q b len,List.In(p,q)((ev,rec)::tail) ->YeP s p b len ->forall a,YA b len a ->memory u a=memory s a).
{ intros p q b len In Rs a Cw;apply KeepU;left.
assert(Pp:YCZ s p q)by(destruct In as[E|In];[injection E as<- <-;exact(Yfg s ev rec Act)|exact(Yfg s p q(Tl p q In))]).
destruct(YH7 s p q b len a Pp Rs Cw)as(h&H&Lo2&_).
rewrite Hp in H;injection H as<-;exact Lo2. }
assert(Off:forall i,i<=232 ->w2n(ev+n2w i)%w=w2n ev+i)by(intros i I;apply Yo;change(dimword 64)with 18446744073709551616;lia).
assert(Fk:forall i,i<=232 ->memory u(ev+n2w i)%w=memory s(ev+n2w i)%w)by(intros i I;apply KeepU;right;rewrite Off by lia;lia).
split;[exact Su|split;[|split]].
- apply(Yf8L s u root stack ev rec tail hp N Ps Hp(YA3 s u M Mu)).
+intros low L;unfold YaK in*;rewrite Gl;exact L.
+intros a A;apply KeepU;right;lia.
+exact Seg.
- intros b0 c Bb Cc;unfold Yj in Bb,Cc;rewrite Fk in Bb,Cc by lia;exact(Pl b0 c Bb Cc).
- unfold Yj;rewrite Fk by lia;exact L88. }
assert(Flow:YaZ r)by(destruct r;exact Good||exact Logic.I).
pose proof(Yf8u YSF u z root stack ev rec tail l 2 r N immediate_tail_checked Mu Lu Tail Flow)as Lz.
apply(Ygw z t root stack ev rec tail l N(eq_trans End Last));[|exact Lz].
apply YA3;[exact(YI _ _ _ _ Tail Mu)|exact(YI _ _ _ _ Run M)].
Qed.
Import QaY Q0A Q2y Q2L Qag QKE QfX Qf0 QaF Qap QaA QbAh.
Lemma Yf8z {F}(s t:state 64 F)root stack ev rec tail l hp nbytes r:mapped s ->nested_frames root stack((ev,rec)::tail) ->FLOOKUP(globals s)(strlit "heap_ptr")=Some(ValWord hp) ->w2n hp<=w2n Yy ->Ya s(strlit "nbytes")nbytes ->w2n nbytes<=32 ->xinv ev rec tail l s ->evaluate(Yh guestFn_op_push,s)=(r,t) ->Yah r ->xinv ev rec tail l t.
Proof.
intros M N Hp Hi Arg Size Live Run Good;rewrite(YbVD s nbytes Arg)in Run.
change(evaluate(Seq(push_charge nbytes)YRs,s)=(r,t))in Run.
rewrite evaluate_eqn in Run;cbn[evaluate_body]in Run;rewrite fix_clock_evaluate in Run.
destruct(evaluate(push_charge nbytes,s))as[[ex|]u]eqn:E in Run.
- injection Run as<- <-;exact(Yf8u(push_charge nbytes)s u root stack ev rec tail l 1 _ N(push_charge_checked nbytes)M Live E Good).
- pose proof(Yf8u(push_charge nbytes)s u root stack ev rec tail l 1 _ N(push_charge_checked nbytes)M Live E Logic.I)as Lu.
assert(A:Ya u(strlit "nbytes")nbytes)by(unfold Ya;rewrite(Yh8 s u _ _ E);exact Arg).
assert(Ptr:FLOOKUP(globals u)(strlit "heap_ptr")=FLOOKUP(globals s)(strlit "heap_ptr")).
{ refine(Yap _(fun f=>bool_decide(f=strlit "charge_gas"))_(push_charge nbytes,s)(proj1 M)_ _ _ E);vm_compute;reflexivity. }
exact(Yf8y u t root stack ev rec tail l hp nbytes r(YI _ _ _ _ E M)N(eq_trans Ptr Hp)Hi A Size Lu Run Good).
Qed.
Theorem Yf90 {F} b(s t:state 64 F)root stack ev rec tail l hp r:95<=b<=127 ->Ya s(strlit "op")(n2w b) ->mapped s ->nested_frames root stack((ev,rec)::tail) ->FLOOKUP(globals s)(strlit "heap_ptr")=Some(ValWord hp) ->w2n hp<=w2n Yy ->xinv ev rec tail l s ->evaluate(dispatcher,s)=(r,t) ->Yah r ->xinv ev rec tail l t.
Proof.
intros Range O M N Hp Hi Live Run Good;pose proof(YbtM b Range)as L.
unfold routed_leaf in L;destruct(Yf6 _ _)as[[cost[leaf|]]|]eqn:R;try discriminate L;injection L as ->.
destruct(Yly _ _ _ R s O)as(_&Path&_);rewrite Path in Run.
set(en:=set_locals(push_locals(n2w(b-95)))(dec_clock s)).
assert(A:Ya en(strlit "nbytes")(n2w(b-95)))by(unfold Ya,en,push_locals;cbn[locals set_locals];rewrite FLOOKUP_UPDATE;reflexivity).
assert(Size:w2n(n2w(b-95):word 64)<=32)by(rewrite w2n_n2w,N.mod_small;[lia|change(b-95<18446744073709551616);lia]).
assert(Exit:exists result u,evaluate(Yh guestFn_op_push,en)=(result,u) /\Yah result/\Yx t=Yx u).
{ destruct r as[[| | | |v|tag ex|evt]|];try contradiction.
- destruct(YbtP b s t v Range(proj1 M)O Run)as(value&u&Body&End);exists(Some(panSem.Return value)),u;auto.
- change(tag=strlit "EvmErr")in Good;subst tag;destruct(Ybti b s t ex Range(proj1 M)O Run)as(u&Body&End);exists(Some(Exception(strlit "EvmErr")ex)),u;exact(conj Body(conj eq_refl End)). }
destruct Exit as(result&u&Body&G&End).
pose proof(Yf8z en u root stack ev rec tail l hp _ result M N Hp Hi A Size Live Body G)as Lu.
apply(Ygw u t root stack ev rec tail l N End);[|exact Lu].
apply YA3;[exact(YI _ _ _ _ Body M)|exact(YI _ _ _ _ Run M)].
Qed.
  Lemma Yf91 {F}(z t:state 64 F)root stack ev rec tail l exn:mapped z ->nested_frames root stack((ev,rec)::tail) ->xinv ev rec tail l z ->FLOOKUP(locals z)(strlit "err")=Some exn ->evaluate(YwF,z)=(None,t) ->xinv ev rec tail l t.
Proof.
intros Mz N(Lz&Pz&Plz&Lxz)Er Handler.
destruct(YaM _ _ _ N)as((Fe&Gap&_) &_).
pose proof Fe as(_&Roof&_);change scratchEnd with 2965299200 in Roof.
destruct(Yh5 z t exn(proj1 Mz)Er Handler)as(err&ls&u&v&_&Arg&Body&End).
set(entry:=set_locals ls(dec_clock z))in*.
pose proof Lz as((Ev&Cur&Empty&_) &_&_).
pose proof(YcS z ev rec Lz)as Rlow.
assert(Mem:memory t=memory u)by exact(f_equal(@memory 64 F)End).
assert(Ad:memaddrs t=memaddrs u)by exact(f_equal(@memaddrs 64 F)End).
destruct(YSX z ev rec tail Pz)as(hpz&Hpz).
assert(Pu:YuS u ev rec tail)by exact(Yf8W entry u root stack ev rec tail hpz err v N Pz Hpz Mz Empty Ev Cur Rlow Arg Body).
destruct(YoS entry u ev rec err v[]eq_refl Mz Empty Ev Cur Fe Gap Arg Body)as(_&Keep).
assert(Off:forall i,i<=232 ->w2n(ev+n2w i)%w=w2n ev+i)by(intros i I;apply Yo;change(dimword 64)with 18446744073709551616;lia).
assert(R32:w2n(rec+n2w 32)%w=w2n rec+32)by(apply Yo;change(dimword 64)with 18446744073709551616;lia).
assert(Fk:forall q,List.In q[8;88;232] ->memory u(ev+n2w q)%w=memory entry(ev+n2w q)%w).
{ intros q K;apply Keep;split.
- intros i I E;apply(f_equal(@w2n 64))in E;destruct K as[<-|[<-|[<-|[]]]];destruct I as[<-|[<-|[<-|[<-|[<-|[<-|[<-|[]]]]]]]];rewrite !Off in E by lia;lia.
- intro E;apply(f_equal(@w2n 64))in E;rewrite Off,R32 in E by(destruct K as[<-|[<-|[<-|[]]]];lia);destruct K as[<-|[<-|[<-|[]]]];lia. }
split;[exact(Yey u t ev rec(f_equal(@Yx _)End)(Y9G entry u ev rec err v Mz Fe Gap Lz Arg Body))|].
split;[exact(Yf8f u t root stack ev rec tail N(f_equal(@Yx _)End)Ad Pu)|].
split.
- intros b1 c1 Bb Cc;unfold Yj in Bb,Cc;rewrite Mem,Fk in Bb,Cc by(cbn;auto);exact(Plz b1 c1 Bb Cc).
- unfold Yj;rewrite Mem,Fk by(cbn;auto);exact Lxz.
Qed.
Theorem Yf92 {F}(s t:state 64 F)root stack ev rec tail l hp b:95<=b<=127 ->eval s Yar=Some(ValWord(n2w b)) ->mapped s ->nested_frames root stack((ev,rec)::tail) ->FLOOKUP(globals s)(strlit "heap_ptr")=Some(ValWord hp) ->w2n hp<=w2n Yy ->xinv ev rec tail l s ->evaluate(Yz,s)=(None,t) ->xinv ev rec tail l t.
Proof.
intros Range Fetch M N Hp Hi Live Call.
set(en:=YaY s(n2w b)).
assert(Transfer:forall z r,evaluate(dispatcher,en)=(r,z) ->Yah r ->xinv ev rec tail l z).
{ intros z r Run Good;exact(Yf90 b en z root stack ev rec tail l hp r Range eq_refl M N Hp Hi Live Run Good). }
destruct(YaD YF Yz s)as(k&W).
destruct(YgS s t(n2w b)k(proj1 M)Fetch Call W)as(z&j&J& [(rv&Run& -> &_)|(exn&h&Run&Handler&H&_)]).
- exact(Transfer z _ Run Logic.I).
- pose proof(Transfer z _ Run eq_refl)as Lz;pose proof(YI _ en _ _ Run M)as Mz.
lazymatch type of Handler with evaluate(_,?st)=_=>set(caught:=st)in*end.
exact(Yf91 caught t root stack ev rec tail l exn Mz N Lz eq_refl Handler).
Qed.
Import QbZ Qfd QU4 QlQ QRx.
  Theorem Yf93 {F}(s t:state 64 F)root stack ev rec tail l op fuel:Yxl YcP fuel op=true ->eval s Yar=Some(ValWord op) ->mapped s ->nested_frames root stack((ev,rec)::tail) ->xinv ev rec tail l s ->evaluate(Yz,s)=(None,t) ->xinv ev rec tail l t.
Proof.
intros Check Fetch M N Live Call;set(en:=YaY s op).
assert(Action:forall z r,evaluate(dispatcher,en)=(r,z) ->Yah r ->xinv ev rec tail l z).
{ intros z r Run Flow;unfold Yxl in Check;destruct(Yf6 op dispatcher)as[[cost[leaf|]]|]eqn:R;try discriminate Check.
destruct(Yly _ _ _ R en eq_refl)as(_&Same&_);rewrite Same in Run.
apply(Yf8u leaf en z root stack ev rec tail l fuel r N Check M Live Run);destruct r as[[| | | |rv|tag ex|evt]|];exact Flow||contradiction. }
destruct(YaD YF Yz s)as(k&W).
destruct(YgS s t op k(proj1 M)Fetch Call W)as(z&j&J& [(rv&Run& -> &_)|(exn&h&Run&Handler&H&_)]).
- exact(Action z _ Run Logic.I).
- pose proof(Action z _ Run eq_refl)as Lz;pose proof(YI _ en _ _ Run M)as Mz.
lazymatch type of Handler with evaluate(_,?st)=_=>set(caught:=st)in*end.
exact(Yf91 caught t root stack ev rec tail l exn Mz N Lz eq_refl Handler).
Qed.
  Theorem Yf94 {F}(s t:state 64 F)root stack ev rec tail l hp b:YqV b=true ->eval s Yar=Some(ValWord(n2w b)) ->mapped s ->nested_frames root stack((ev,rec)::tail) ->FLOOKUP(globals s)(strlit "heap_ptr")=Some(ValWord hp) ->w2n hp<=w2n Yy ->xinv ev rec tail l s ->evaluate(Yz,s)=(None,t) ->xinv ev rec tail l t.
Proof.
intros Check Fetch M N Hp Hi Live Call;apply orb_true_iff in Check as[Ext|Old].
- apply orb_true_iff in Ext as[A|A];apply N.eqb_eq in A;subst b.
+exact(Yf8x false s t root stack ev rec tail l Fetch M N Live Call).
+exact(Yf8x true s t root stack ev rec tail l Fetch M N Live Call).
- apply orb_true_iff in Old as[Swap|Placed].
+apply andb_true_iff in Swap as(Lo&Up);apply N.leb_le in Lo,Up.
pose proof Live as(Ls&Ps&Pl&L88).
exact(Yf8h s t root stack ev rec tail l b(conj Lo Up)Fetch M N Ls Ps Pl L88 Call).
+apply orb_true_iff in Placed as[Imm|Static].
*apply andb_true_iff in Imm as(A&B);apply N.leb_le in A,B.
exact(Yf92 s t root stack ev rec tail l hp b(conj A B)Fetch M N Hp Hi Live Call).
*exact(Yf93 s t root stack ev rec tail l _ 3 Static Fetch M N Live Call).
Qed.
End Q2m.
Module QbAl.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics.
Import asm.
Import panLang.
Import QT QN Qa1 QjF QbJ QcE.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QrT QlW Qao Qa6.
Import MessageFields.
Import alignment.
Import QzL QdD Qab QCd QaMV QJ.
Theorem YVb {F} (s t:state 64 F)ret:code s=Yi ->evaluate(Yh guestFn_frame_start,s)=(Some(panSem.Return ret),t) ->exists(entry z before last:state 64 F),Yl entry=Yl s/\code entry=Yi/\ reached(Yh guestFn_frame_start)s prologue entry/\ ((exists v,evaluate(prologue,entry)=(Some(panSem.Return v),z) /\FLOOKUP(locals before)(strlit "done")=Some v/\Yl before=Yl z) \/ (exists err(handler:state 64 F),evaluate(prologue,entry)=(Some(panSem.Exception(strlit "EvmErr")err),z) /\ FLOOKUP(locals handler)(strlit "err")=Some err/\Yl handler=Yl z/\code handler=Yi/\evaluate(Y2w,handler)=(None,before))) /\ evaluate(Y6u,before)=(Some(panSem.Return ret),last) /\Yl t=Yl last.
Proof.
intros C E.
destruct(returned_decl _ _ _ _ _ _ _ E)as(err&z1&V&B1& ->);injection V as<-.
destruct(returned_decl _ _ _ _ _ _ _ B1)as(done&last&V&B2& ->);injection V as<-.
rewrite evaluate_eqn in B2;cbn[evaluate_body]in B2;rewrite fix_clock_evaluate in B2.
lazymatch type of B2 with context[evaluate(?call,?st)]=>rewrite(evaluate_eqn call st)in B2 end.
cbn[evaluate_body extra.OPT_MMAP]in B2;unfold lookup_code in B2;cbn[set_var set_locals code]in B2.
assert(Fn:FLOOKUP Yi(strlit "frame_prologue")=Some([],(prologue,One)))by(vm_compute;reflexivity).
rewrite C,Fn in B2.
destruct(_&&_)%bool in B2;[|discriminate B2].
destruct(clock _=?0)eqn:Tick in B2;[discriminate B2|];apply N.eqb_neq in Tick.
rewrite fix_clock_evaluate in B2.
lazymatch type of B2 with context[evaluate(prologue,?st)]=>set(entry:=st)in B2 end.
assert(Inside:reached(Yh guestFn_frame_start)s prologue entry)by(exact(YcLS s C Tick)).
destruct(evaluate(prologue,entry))as[r z]eqn:Run in B2.
destruct r as[res|];[destruct res|];try discriminate B2.
all:try(lazymatch type of B2 with context[if bool_decide(?tag=strlit "EvmErr")then _ else _] =>destruct(bool_decide(tag=strlit "EvmErr"))eqn:Tag in B2;[apply bool_decide_spec in Tag;subst tag|discriminate B2]end).
all:repeat match type of B2 with context[match FLOOKUP ?m ?k with _=>_ end] =>destruct(FLOOKUP m k)in B2;try discriminate B2 end.
all:repeat match type of B2 with context[if ?b then _ else _]=>destruct b in B2;try discriminate B2 end.
all:try solve[lazymatch type of B2 with evaluate(_,?before)=_=>exists entry,z,before,last;split;[reflexivity|split;[exact C|split;[exact Inside|split;[left;exists v;split;[exact Run|split;reflexivity]|auto]]] ]end].
lazymatch type of B2 with context[evaluate(?p,?st)]=>set(handler:=st)in B2;change p with Y2w in B2 end.
destruct(evaluate(Y2w,handler))as[[o|]before]eqn:Catch in B2.
- injection B2 as ->_;exact(False_rect _(YiI Y2w eq_refl _ _ _ Catch)).
- exists entry,z,before,last;split;[reflexivity|split;[exact C|split;[exact Inside|split;[right|auto]]]].
exists v,handler;split;[exact Run|split;[reflexivity|split;[reflexivity|split;[|exact Catch]]]].
exact(eq_trans(evaluate_code_invariant _ _ _ _ Run)C).
Qed.
End QbAl.
Module QRV.
Import Base.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem.
Import Parameters.
Import Ast.
Import QkA Qef Qaij QkV QYK QYq QcP Qdj Qa2 ProtectedGlobal QhF QN QJ QZ Qao Qaa.
Open Scope N_scope.
Lemma Yf95 {F}(s t:state 64 F)ev:Yg1 s ev -> (forall a,YetJ ev a ->memory t a=memory s a) -> (exists fp top,FLOOKUP(globals t)(strlit "frame_mem_ptr")=Some(ValWord fp) /\ FLOOKUP(globals t)(strlit "scratch_ptr")=Some(ValWord top) /\scratchStart<=w2n fp/\w2n fp<=w2n top<=w2n ev) ->Yg1 t ev.
Proof.
intros(base&sp&cap&oldfp&oldtop&B&S&C&Size&Limit&Floor&Fit&_)Cells(fp&top&Fp&Top&Lower&Order&Upper).
assert(W:forall i,List.In i[8;16;232] ->Yj t ev i=Yj s ev i)by(intros i I;apply Cells;exists i;auto).
exists base,sp,cap,fp,top;rewrite !W by(cbn;auto);repeat split;try assumption;lia.
Qed.
Lemma Yf96 {F}(s t:state 64 F)ev rec:YH ev ->w2n rec+104<=w2n ev ->Yg1 s ev ->globals t=globals s -> (forall a,a<>(rec+n2w 24)%w ->memory t a=memory s a) ->Yg1 t ev.
Proof.
intros Fr Gap St G Keep;apply(Yf95 s t ev St).
- intros a W;apply Keep;pose proof(proj2(YetK ev rec a Fr Gap W))as Above.
intro E;subst a;rewrite Yo in Above by(pose proof(w2n_lt ev);lia);lia.
- destruct St as(b&h&cap&fp&top&_&_&_&_&_&_&_&T&Fp&Lo&Ord&Hi).
exists fp,top;rewrite G;auto.
Qed.
Lemma Yf97 {F}(s t:state 64 F)ev raised v:code s=Yi ->Yg1 s ev ->evaluate(Ya0,s)=(YdK raised v,t) -> (forall a,YetJ ev a ->memory t a=memory s a) ->Yg1 t ev.
Proof.
intros C Stack Run Cells;apply(Yf95 s t ev Stack Cells).
destruct Stack as(b&h&cap&fp&top&_&_&_&_&_&_&_&Top&Fp&Floor&Order&Hi).
assert(Initial:Yek(w2n ev)(globals s))by(exists fp,top;auto).
assert(Marks:YbqB s(w2n ev)0)by(intros st sh tail R _;exact(YbqI s st _ _ C Initial R eq_refl)).
destruct(YbqE s(w2n ev)0 C Marks(Ya0,s)(reached_root _ _)depth_locally_safe _ _ Run ltac:(destruct raised;exact Logic.I)(N.le_0_l _)Initial)as(f&p&Fz&Tz&Bounds).
pose proof(YbP _ _(@YnB _ _)_ depth_keeps_frame_floor s t _ C Run)as K.
rewrite K,Fp in Fz;injection Fz as<-;exists fp,p;rewrite K;auto.
Qed.
End QRV.
Module QRm.
Import Base Classical.
Import panLang.
Import panSem panProps.
Import ffi.
Import Ast.
Import finite_map.
Import string.
Import mlstring.
Import words.
Import SourceSemantics Parameters.
Import QJ QT QN Qao QaI Qab Qa5 FrameIterationWork.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import QaR Qbr Qkh QkA QhK.
Definition Yf98 {F}(s t:state 64 F)ev:=forall a,YetJ ev a ->memory t a=memory s a.
End QRm.
Module Q21.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics.
Import asm.
Import panLang.
Import QT QN Qam QjF QbJ QcE.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QrT QaM QaH QlW Qao Qa6.
Import MessageFields.
Import alignment.
Import QzL Qab QcX QJ.
Lemma Yf99 {F}(s t:state 64 F)ret:evaluate(Y6u,s)=(Some(panSem.Return ret),t) ->YTX t \/ (FLOOKUP(locals s)(strlit "done")=Some(ValWord(n2w 0)) /\ Yl t=Yl s).
Proof.
intro E;cbv[Y6u Yh guestFn_frame_start body]in E.
rewrite evaluate_eqn in E;cbn[evaluate_body]in E;rewrite fix_clock_evaluate,(evaluate_eqn(If _ _ _))in E.
cbn[evaluate_body eval]in E.
destruct(FLOOKUP(locals s)(strlit "done"))as[[[w]| |]|]eqn:D in E;try discriminate E.
destruct(bool_decide(w=n2w 0))eqn:Z in E;cbn in E.
- apply bool_decide_spec in Z;subst w;right;split;[exact D|].
change(match evaluate(panLang.Skip,s)with(Some a,u)=>(Some a,u)|(None,u)=>evaluate(panLang.Return(panLang.Const(n2w 0)),u)end=(Some(panSem.Return ret),t))in E.
rewrite(evaluate_eqn panLang.Skip)in E;cbn[evaluate_body]in E;rewrite evaluate_eqn in E;cbn[evaluate_body eval]in E;destruct(_<=?_)in E;try discriminate E;injection E as _<-;reflexivity.
- rewrite Z in E;cbn in E;left;lazymatch type of E with context[evaluate(?p,s)]=>destruct(evaluate(p,s))as[r u]eqn:Put end.
assert(Fall:r=None).
{ destruct r as[out|];[injection E as ->_;lazymatch type of Put with evaluate(?p,_)=_=>exact(False_rect _(YiI p eq_refl _ _ _ Put))end|reflexivity]. }
subst r;rewrite evaluate_eqn in E;cbn[evaluate_body eval]in E;destruct(_<=?_)in E;try discriminate E;injection E as _<-.
assert(Rec:exists rec,FLOOKUP(globals s)(strlit "cur_cont")=Some(ValWord rec)).
{ pose proof Put as Check;rewrite evaluate_eqn in Check;cbn[evaluate_body eval extra.OPT_MMAP]in Check;destruct(FLOOKUP(globals s)(strlit "cur_cont"))as[[[rec]| |]|]eqn:R;try discriminate Check;eexists;reflexivity. }
destruct Rec as(rec&R).
destruct(YbS s u(YfK(strlit "cur_cont")32)(panLang.Const(n2w 1))_(n2w 1)(YdJ _ _ _ _ R)eq_refl Put)as(Dom&Cell&_).
destruct(Ybl _ _ _ _ Put)as(_&G).
change(YTX u);unfold YTX,Ybb;apply(YMI u _(rec+n2w 32)%w _);[apply YdJ;rewrite G;exact R|rewrite(proj1(evaluate_invariants _ _ _ _ Put));exact Dom|exact Cell].
Qed.
End Q21.
Module QbAm.
Import Base Classical.
Import words.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import QT QN Qaj QQ QdD QZn.
Open Scope N_scope.
Local Opaque evaluate Yi.
Section Continuation.
Context {F:Type}.
Definition Yf9A(r:option(result 64)) :=match r with|None=>True|Some(panSem.Return v) =>v=ValWord(n2w 0) |_=>False end.
Definition Yf9B(p:prog 64):=forall(s t:state 64 F)r,mapped s ->evaluate(p,s)=(r,t) ->Yf9A r ->Yx t=Yx s.
Lemma Yf9C p:Ymo YbSc p=true ->Yf9B p.
Proof. intros A s t r M E _;exact(Ygj _ YbSe p A s t r(proj1 M)E). Qed.
Lemma zero_seq a b:Yf9B a ->Yf9B b ->Yf9B(Seq a b).
Proof.
intros A B s t r M E Z;rewrite evaluate_eqn in E;cbn[evaluate_body]in E;rewrite fix_clock_evaluate in E.
destruct(evaluate(a,s))as[[x|]u]eqn:H;[injection E as<- <-;exact(A _ _ _ M H Z)|].
exact(eq_trans(B u t r(YI _ _ _ _ H M)E Z)(A s u None M H Logic.I)).
Qed.
Lemma zero_if g a b:Yf9B a ->Yf9B b ->Yf9B(If g a b).
Proof.
intros A B s t r M E Z;rewrite evaluate_eqn in E;cbn[evaluate_body]in E.
destruct(eval s g)as[[[w]| |]|];try solve[injection E as _<-;reflexivity].
destruct(negb _);[exact(A _ _ _ M E Z)|exact(B _ _ _ M E Z)].
Qed.
Lemma zero_dec x sh e p:Yf9B p ->Yf9B(Dec x sh e p).
Proof.
intros P s t r M E Z;rewrite evaluate_eqn in E;cbn[evaluate_body]in E.
destruct(eval s e);[destruct(bool_decide _)|];try solve[injection E as _<-;reflexivity].
destruct(evaluate(p,_))as[o u]eqn:B;injection E as<- <-;lazymatch type of B with evaluate(_,?st)=_=>exact(P st u o M B Z)end.
Qed.
Lemma zero_bind key sh f args p:YbSc f=true ->Yf9B p ->Yf9B(DecCall key sh f args p).
Proof.
intros A P s t r M E Z;rewrite evaluate_eqn in E;cbn[evaluate_body]in E.
destruct(extra.OPT_MMAP _ _)as[vs|];[|injection E as _<-;reflexivity].
rewrite(proj1 M)in E;destruct(lookup_code _ _ _)as[[b[ls rt]]|]eqn:L;[|injection E as _<-;reflexivity].
destruct(clock s=?0);[injection E as _<-;reflexivity|];rewrite fix_clock_evaluate in E.
destruct(evaluate(b,_))as[o u]eqn:B.
pose proof(YbSe _ A _ _ _ _ L(set_locals ls(dec_clock s))u o(proj1 M)B)as Eq.
destruct o as[res|];[destruct res|];try solve[injection E as _<-;exact Eq].
destruct(_&&_)%bool;[|injection E as _<-;exact Eq].
destruct(evaluate(p,_))as[z y]eqn:Y;injection E as<- <-.
lazymatch type of Y with evaluate(_,?st)=_=>exact(eq_trans(P st y z(YI _ _ _ _ B M)Y Z)Eq)end.
Qed.
Lemma Yf9D f args(s t:state 64 F)v:evaluate(Call(Some(None,None))f args,s)<>(Some(panSem.Return v),t).
Proof.
intro E;rewrite evaluate_eqn in E;cbn[evaluate_body]in E.
destruct(extra.OPT_MMAP _ _);[|discriminate];destruct(lookup_code _ _ _)as[[b[ls sh]]|];[|discriminate].
destruct(clock s=?0);[discriminate|];rewrite fix_clock_evaluate in E.
destruct(evaluate(b,_))as[[x|]u];[destruct x|];try discriminate;destruct(negb _);discriminate.
Qed.
Lemma Yf9E g f args:Yf9B(Seq(If g(Call(Some(None,None))f args)Skip)(panLang.Return(Const(n2w 1)))).
Proof.
intros s t r M E Z;rewrite evaluate_eqn in E;cbn[evaluate_body]in E;rewrite fix_clock_evaluate in E.
destruct(evaluate(If g _ _,s))as[[o|]u]eqn:H.
- injection E as<- <-;destruct o;try contradiction;rewrite evaluate_eqn in H;cbn[evaluate_body]in H.
destruct(eval s g)as[[[w]| |]|];try discriminate;destruct(negb _);[exfalso;eapply Yf9D;exact H|].
rewrite evaluate_eqn in H;discriminate.
- rewrite evaluate_eqn in E;injection E as<- <-;discriminate Z.
Qed.
Theorem Yf9F:Yf9B Yk5.
Proof.
apply zero_dec;apply zero_seq;[apply zero_if;[apply zero_bind;[reflexivity|apply zero_if;[apply Yf9E|apply Yf9C;reflexivity]]|apply Yf9C;reflexivity]|apply Yf9C;reflexivity].
Qed.
End Continuation.
End QbAm.
Module QbAn.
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
Import Qdu.
Definition transfer_writer f:=bool_decide(f=strlit "move_ether") ||bool_decide(f=strlit "emit_transfer_log").
End QbAn.
Module QbAo.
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
Import QbJ QhK.
Local Opaque evaluate Yi guestAst.
Import QZ Qag QdX Qo0 QdD.
Definition Yf9G:=let fs:=call_closure 5000[] [strlit "run_precompile";strlit "precompile_index"]in fun f=>memb f fs.
Example dispatch_journal_check:List.forallb(entry_ok(strlit "journal_n")Yf9G)(functions guestAst)=true/\ keeps_key(strlit "journal_n")Yf9G Yk5=true.
Proof. vm_compute;split;reflexivity. Qed.
Theorem Yf9H {F}(s t:state 64 F)ev msg r:code s=Yi ->FLOOKUP(globals s)(strlit "ev")=Some(ValWord ev) ->Yj s ev 112=panSem.Word msg ->Yj s msg 136=panSem.Word(n2w 0) ->evaluate(prologue,s)=(r,t) ->r<>Some Error ->FLOOKUP(globals t)(strlit "journal_n")=FLOOKUP(globals s)(strlit "journal_n").
Proof.
intros C Ev Ptr NoTransfer Run Good.
destruct(Yayr s t ev msg r Ev Ptr Run Good)as(Dp&Dm).
destruct(Yayp s t ev msg r Ev Dp Ptr Dm NoTransfer Run)as(u&Tail&End).
rewrite(f_equal snd End:globals t=globals u).
exact(Yap _ _(proj1 dispatch_journal_check)(Yk5,YD1 s msg)C(proj2 dispatch_journal_check)r u Tail).
Qed.
End QbAo.
Module QbAp.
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
Import QbJ QhK.
Local Opaque evaluate Yi guestAst.
Import QZ Qag QdX Qo0 QdD QbAl QbAo QzL QCd Qab.
Definition Yf9I:=let fs:=call_closure 5000[] [strlit "frame_exception"]in fun f=>memb f fs.
Example catch_journal_checked:List.forallb(entry_ok(strlit "journal_n")Yf9I)(functions guestAst)=true/\ keeps_key(strlit "journal_n")Yf9I Y2w=true/\ keeps_key(strlit "journal_n")Yf9I Y6u=true.
Proof. vm_compute;repeat split;reflexivity. Qed.
Theorem Yf9J {F}(s t:state 64 F)ev msg ret:code s=Yi ->FLOOKUP(globals s)(strlit "ev")=Some(ValWord ev) ->Yj s ev 112=panSem.Word msg ->Yj s msg 136=panSem.Word(n2w 0) ->evaluate(Yh guestFn_frame_start,s)=(Some(panSem.Return ret),t) ->FLOOKUP(globals t)(strlit "journal_n")=FLOOKUP(globals s)(strlit "journal_n").
Proof.
intros C Ev Ptr NoTransfer Run.
destruct(YVb _ _ _ C Run)as(en&z&before&last&Entry&Code&Inside&Path&Tail&End).
set(J:=fun u:state 64 F=>FLOOKUP(globals u)(strlit "journal_n")).
assert(Same:forall u v,Yl u=Yl v ->J u=J v)by(intros u v E;exact(f_equal J E)).
assert(Body:forall r,evaluate(prologue,en)=(r,z) ->r<>Some Error ->J z=J s).
{ intros r B Good;rewrite<-(Same _ _ Entry);apply(Yf9H en z ev msg r Code);try assumption.
- rewrite(f_equal globals Entry:globals en=globals s);exact Ev.
- unfold Yj;rewrite(f_equal memory Entry:memory en=memory s);exact Ptr.
- unfold Yj;rewrite(f_equal memory Entry:memory en=memory s);exact NoTransfer. }
assert(Cb:code before=Yi).
{ rewrite<-(evaluate_code_invariant _ _ _ _ Tail),<-(f_equal code End:code t=code last),(evaluate_code_invariant _ _ _ _ Run);exact C. }
change(J t=J s);rewrite(Same _ _ End).
unfold J at 1;rewrite(Yap _ _(proj1 catch_journal_checked)(Y6u,before)Cb(proj2(proj2 catch_journal_checked))_ _ Tail).
change(J before=J s).
destruct Path as[(v&B&_&S)|(err&handler&B&_&S&Ch&H)].
- rewrite(Same _ _ S);apply(Body _ B);discriminate.
- unfold J at 1;rewrite(Yap _ _(proj1 catch_journal_checked)(Y2w,handler)Ch(proj1(proj2 catch_journal_checked))_ _ H).
change(J handler=J s);rewrite(Same _ _ S);apply(Body _ B);discriminate.
Qed.
End QbAp.
Module QbAq.
Import Base Classical.
Import words.
Import finite_map alist.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ Qaf QcB Qcf QaI QG Qak Qaj.
Open Scope N_scope.
Import asm.
Import panLang.
Import Qhx Qam QbJ Qaf QU QhK QaM QaH QcX Qep.
Local Opaque evaluate Yi guestAst.
Theorem Yf9K {F}(start x:state 64 F):code start=Yi ->reached QG.entry_call start Yce x ->exists w,eval x(Ybb(strlit "cur_cont")24)=Some(ValWord w) /\FLOOKUP(globals x)(strlit "journal_n")=Some(ValWord w).
Proof.
intros Code X;destruct snapshot_origins as((D&P) & (D1&P1) & (D2&P2)).
destruct(Ygd _ _ _ D P QG.entry_call start x Yce Code eq_refl eq_refl X eq_refl)as(p&z&At&Edge& [Mark|(f&a&ls&sh&Bad&_)]);[|discriminate Bad].
apply YbN0 in Mark;subst p;unfold YbMr in Edge;inversion Edge;subst.
destruct(Ygd _ _ _ D1 P1 QG.entry_call start z YbMr Code eq_refl eq_refl At eq_refl)as(p&v&R&Step& [Mark|(f&a&ls&sh&Bad&_)]);[|discriminate Bad].
apply YbN1 in Mark;subst p.
assert(Mem:exists w,Ya z(strlit "snapshot")w/\FLOOKUP(globals z)(strlit "journal_n")=Some(ValWord w)).
{ unfold YbMs in Step;inversion Step;subst.
- match goal with E:QJ.entry_call _ _ _ _ _ _|- _=>destruct E as(args&_&L&_);assert(Fn:FLOOKUP Yi(strlit "state_snapshot")=Some([],(panLang.Return(Var Global(strlit "journal_n")),One)))by(vm_compute;reflexivity);pose proof(Yak _ _ _ _ _ _ _ _ _(YJ _ _ Code _ _ R)Fn L)as Bad;discriminate Bad end.
- match goal with E:QJ.entry_call _ _ _ _ _ _|- _=>destruct E as(args&_&L&_);assert(Fn:FLOOKUP Yi(strlit "state_snapshot")=Some([],(panLang.Return(Var Global(strlit "journal_n")),One)))by(vm_compute;reflexivity);pose proof(Yak _ _ _ _ _ _ _ _ _(YJ _ _ Code _ _ R)Fn L)as Eq;match goal with B:evaluate(_,_)=(Some(panSem.Return _),_) |- _=>rewrite Eq in B end end.
match goal with H:shape_of ?a=One|- _=>destruct(YfC a H)as[w ->];exists w end.
split;[unfold Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity|].
lazymatch goal with B:evaluate(panLang.Return _,?st)=(_,?last) |- _=>pose proof(Yuw _ _ _ _ B)as Val;pose proof(Ygj(fun _=>false)ltac:(intros f Bad;discriminate Bad) (panLang.Return(Var Global(strlit "journal_n")))eq_refl st last _(YJ _ _ Code _ _ R)B)as Data;change(FLOOKUP(globals last)(strlit "journal_n")=Some(ValWord w));rewrite(f_equal snd Data:globals last=globals st);exact Val end. }
destruct Mem as(w&Val&Journal);exists w.
assert(Store:evaluate(Yq9,z)=(None,x))by assumption.
assert(G:=proj2(Ybl _ _ _ _ Store)).
split;[|rewrite G;exact Journal].
assert(Rec:exists rec,FLOOKUP(globals z)(strlit "cur_cont")=Some(ValWord rec)).
{ pose proof Store as E;rewrite evaluate_eqn in E;cbn[Yq9 evaluate_body YfK eval extra.OPT_MMAP]in E;destruct(FLOOKUP(globals z)(strlit "cur_cont"))as[[[rec]| |]|]eqn:H;try discriminate E;eexists;reflexivity. }
destruct Rec as(rec&Cur).
destruct(YbS z x(YfK(strlit "cur_cont")24)(Var Local(strlit "snapshot"))_ w(YdJ z _ rec 24 Cur)Val Store)as(Domain&W&_).
apply(YMI x _(rec+n2w 24)%w _);[apply YdJ;now rewrite G|rewrite(proj1(evaluate_invariants _ _ _ _ Store));exact Domain|exact W].
Qed.
End QbAq.
Module QbAr.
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
Import Qa2 ProtectedGlobal.
Import Qhj QQ QbL Qaa QCd QzL QfX Qaj Qab Qao.
Local Opaque guestAst Yi evaluate.
Import Qee ProtectedGlobal QQ.
Import Parameters.
Import Qf0 Qa5B Qee.
Lemma Yf9L {F}(s t:state 64 F)child rec ret:mapped s ->FLOOKUP(globals s)(strlit "ev")=Some(ValWord child) ->FLOOKUP(globals s)(strlit "cur_cont")=Some(ValWord rec) ->Yko s child ->evaluate(Yh guestFn_frame_start,s)=(Some(panSem.Return ret),t) ->FLOOKUP(globals t)(strlit "journal_n")=FLOOKUP(globals s)(strlit "journal_n").
Proof.
intros M Ev Cur Quiet Run.
destruct(Yays _ _ _(proj1 M)Run)as(en&z&before&last&Entry&C&Path&Tail&End).
assert(Pre:FLOOKUP(globals before)(strlit "cur_cont")=Some(ValWord rec) /\ FLOOKUP(globals before)(strlit "journal_n")=FLOOKUP(globals s)(strlit "journal_n")).
{ destruct Path as[(v&Body&Eq)|(v&handler&Body&Err&Eq&Hcode&Catch)].
- pose proof(eq_trans Eq(Yd8L s en z child(Some(panSem.Return v))M Ev Quiet Entry ltac:(discriminate)Body))as Same.
pose proof(f_equal snd Same:globals before=globals s)as Gt;split.
+exact(eq_trans(f_equal(fun g=>FLOOKUP g(strlit "cur_cont"))Gt)Cur).
+exact(f_equal(fun g=>FLOOKUP g(strlit "journal_n"))Gt).
- pose proof(Yd8L s en z child(Some(panSem.Exception(strlit "EvmErr")v))M Ev Quiet Entry ltac:(discriminate)Body)as Same.
destruct(Yh5 handler before v Hcode Err Catch)as(err&ls&u&rv&_&Loc&Hand&Res).
set(st:=set_locals ls(dec_clock handler))in Hand.
assert(Hst:Yl st=Yl z)by exact Eq.
assert(Men:mapped en)by(change(mapped(Yl en));rewrite Entry;exact M).
assert(Mst:mapped st)by(change(mapped(Yl st));rewrite Hst;exact(YI _ _ _ _ Body Men)).
pose proof(eq_trans(f_equal(@Yx F)Hst)Same)as St;pose proof(f_equal snd St:globals st=globals s)as Gt.
assert(V:FLOOKUP(globals st)(strlit "ev")=Some(ValWord child))by now rewrite Gt.
assert(R:FLOOKUP(globals st)(strlit "cur_cont")=Some(ValWord rec))by now rewrite Gt.
destruct(YMp st u child rec rv(proj1 Mst)V R Hand)as(_&Cu&_).
assert(K:FLOOKUP(globals u)(strlit "journal_n")=FLOOKUP(globals st)(strlit "journal_n")).
{ refine(YbP _ _(YbL _ 5)Ynl _ st u _(proj1 Mst)Hand);vm_compute;reflexivity. }
pose proof(f_equal(@Yx F)Res)as Before;change(Yx before=Yx u)in Before;injection Before as Bm Bg.
rewrite Bg;split;[exact Cu|exact(eq_trans K(f_equal(fun g=>FLOOKUP g(strlit "journal_n"))Gt))]. }
destruct Pre as(R&K);destruct(YK6 _ _ _ _ R Tail)as(Gl&Writes).
injection End as Mt Gt;now rewrite Gt,Gl.
Qed.
Definition Yf9M {F}(s:state 64 F)rec:=exists w,Yj s rec 24=panSem.Word w/\ FLOOKUP(globals s)(strlit "journal_n")=Some(ValWord w).
Theorem Yf9N {F}(s t:state 64 F)child rec ret:mapped s ->empty_word s ->FLOOKUP(globals s)(strlit "ev")=Some(ValWord child) ->FLOOKUP(globals s)(strlit "cur_cont")=Some(ValWord rec) ->YH child ->w2n rec+104<=w2n child ->Yko s child ->evaluate(Yh guestFn_frame_start,s)=(Some(panSem.Return ret),t) ->Yf9M s rec ->Yf9M t rec.
Proof.
intros M Empty Ev Cur Fr Gap Q Run(w&At&Key).
destruct(Yd8N _ _ _ _ _ M Empty Ev Cur Fr Gap Q Run)as(_&Keep).
pose proof(Yf9L _ _ _ _ _ M Ev Cur Q Run)as Journal.
exists w;split;[|exact(eq_trans Journal Key)].
unfold Yj in*;rewrite Keep;[exact At|].
pose proof(proj1(proj2 Fr))as Top;change(w2n child+280<=2965299200)in Top.
split.
- intros i In Eq;assert(i<=192)by(repeat destruct In as[<-|In];try contradiction;lia).
apply(f_equal w2n)in Eq;rewrite !Yo in Eq by(change(dimword 64)with 18446744073709551616;lia);lia.
- intro Eq;apply(f_equal w2n)in Eq;rewrite !Yo in Eq by(change(dimword 64)with 18446744073709551616;lia);lia.
Qed.
End QbAr.
Module Qlw.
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
Import Qhj Qd3 QQ QbL QzL QdD QfX Qab QbK.
Local Opaque evaluate.
Import QaI.
Import SourceSemantics.
Import QbO Qf0 Qa5B QdD Qab.
Local Opaque evaluate Yi guestAst.
Import QaU Qao QbAl Qf0 Qcl Qag.
Example prologue_keeps_active_pair:keeps_key(strlit "ev")Ynd prologue=true/\keeps_key(strlit "cur_cont")Ynd prologue=true.
Proof. vm_compute;split;reflexivity. Qed.
Theorem Y2x {F}(s t:state 64 F)ev rec a ret:mapped s ->empty_word s ->FLOOKUP(globals s)(strlit "ev")=Some(ValWord ev) ->FLOOKUP(globals s)(strlit "cur_cont")=Some(ValWord rec) ->YH ev ->w2n rec+104<=w2n ev ->Ye3 ev rec a -> (forall en z r,reached(Yh guestFn_frame_start)s prologue en ->Yl en=Yl s ->evaluate(prologue,en)=(r,z) ->Yah r ->memory z a=memory en a) ->evaluate(Yh guestFn_frame_start,s)=(Some(panSem.Return ret),t) ->FLOOKUP(globals t)(strlit "cur_cont")=Some(ValWord rec) /\memory t a=memory s a.
Proof.
intros M Empty Ev Cur Fr Gap Away Keep Run.
destruct(YVb _ _ _(proj1 M)Run)as(en&z&before&last&Entry&C&Site&Path&Tail&End).
assert(Men:mapped en)by(change(mapped(Yl en));rewrite Entry;exact M).
assert(Bind:forall r,evaluate(prologue,en)=(r,z) ->FLOOKUP(globals z)(strlit "ev")=Some(ValWord ev) /\ FLOOKUP(globals z)(strlit "cur_cont")=Some(ValWord rec)).
{ intros r B;split.
- transitivity(FLOOKUP(globals en)(strlit "ev"));[exact(Yap _ _(proj1 active_writer_table)(prologue,en)C(proj1 prologue_keeps_active_pair)r z B)|].
rewrite(f_equal globals Entry:globals en=globals s);exact Ev.
- transitivity(FLOOKUP(globals en)(strlit "cur_cont"));[exact(Yap _ _(proj2 active_writer_table)(prologue,en)C(proj2 prologue_keeps_active_pair)r z B)|].
rewrite(f_equal globals Entry:globals en=globals s);exact Cur. }
assert(Pre:FLOOKUP(globals before)(strlit "cur_cont")=Some(ValWord rec) /\memory before a=memory s a).
{ destruct Path as[(v&B&_&S)|(v&handler&B&Err&S&Ch&Catch)].
- rewrite(f_equal globals S:globals before=globals z),(f_equal memory S:memory before=memory z), (Keep en z _ Site Entry B Logic.I),(f_equal memory Entry:memory en=memory s);exact(conj(proj2(Bind _ B))eq_refl).
- destruct(Yh5 handler before v Ch Err Catch)as(err&ls&u&rv&_&Loc&Hand&Res).
set(st:=set_locals ls(dec_clock handler))in Hand.
assert(Hst:Yl st=Yl z)by exact S.
assert(Mst:mapped st)by(change(mapped(Yl st));rewrite Hst;exact(YI _ _ _ _ B Men)).
assert(Em:empty_word st).
{ change(empty_word(Yl st));rewrite Hst;change(Yil z(strlit "evm_empty")).
refine(YtF _ en z _ _ _ B);change(empty_word(Yl en));rewrite Entry;exact Empty. }
destruct(Bind _ B)as(Ez&Cz).
assert(Gs:=f_equal globals Hst:globals st=globals z).
assert(V:FLOOKUP(globals st)(strlit "ev")=Some(ValWord ev))by(now rewrite Gs).
assert(R:FLOOKUP(globals st)(strlit "cur_cont")=Some(ValWord rec))by(now rewrite Gs).
destruct(YoS st u ev rec err rv[]eq_refl Mst Em V R Fr Gap Loc Hand)as(_&Safe).
destruct(YMp st u ev rec rv(proj1 Mst)V R Hand)as(_&Cu&_).
rewrite(f_equal globals Res:globals before=globals u),(f_equal memory Res:memory before=memory u), (Safe a Away),(f_equal memory Hst:memory st=memory z),(Keep en z _ Site Entry B eq_refl),(f_equal memory Entry:memory en=memory s);auto. }
destruct Pre as(R&Word);destruct(YK6 _ _ _ _ R Tail)as(G&W).
rewrite(f_equal globals End:globals t=globals last),(f_equal memory End:memory t=memory last),G.
split;[exact R|];destruct W as[->|(_&Safe)];[exact Word|rewrite Safe by exact(proj2 Away);exact Word].
Qed.
End Qlw.
Module Ql0.
Import Base Classical.
Import panLang.
Import panSem panProps.
Import ffi.
Import Ast.
Import finite_map.
Import string.
Import mlstring.
Import words.
Import SourceSemantics Parameters.
Import QG QJ QT QN Qao QaI QaG Qab Qa5 FrameIterationWork.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import QaR Qbr Qkh QhK QRm Qdj Qaj QbO.
Definition Yf9O {F}(start:state 64 F)lower:=forall s en fin ev rec v,reached QG.entry_call start preparation s ->YE s ev ->FLOOKUP(globals s)(strlit "cur_cont")=Some(ValWord rec) ->YH ev ->w2n rec+104<=w2n ev ->reached preparation s Ya0 en ->Yx en=Yx s ->evaluate(Ya0,en)=(Some(panSem.Return v),fin) ->lower<=clock fin ->Yf98 en fin ev.
Import Qdu.
End Ql0.
Module Q1X.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import QVP QaEk QuA Qbf QcY Qdj Qdu QbD QWs Qcc Qao Qea QaH Qam QZ QU Qcl Qag QJ Qaf Qac QQ QN QT Qc2 Qak.
Open Scope N_scope.
Local Opaque evaluate.
Local Example gas_used_decl:FLOOKUP Yi(strlit "frame_state_gas_used")=Some([(strlit "e",One)],(Yh guestFn_frame_state_gas_used,One)).
Proof. vm_compute;reflexivity. Qed.
Local Opaque Yi guestAst.
Import Qaqu Qacy Qaa QaG Qacz QdO QkA QbO.
Definition Yf9P(ev a:word 64):=exists i,List.In i[24;32;40] /\ a=(ev+n2w i)%w.
Definition Yf9Q(ev a:word 64):=YetJ ev a \/Yf9P ev a.
Lemma Yf9R ev a:Yf9Q ev a ->exists i,List.In i[8;16;232;24;32;40] /\ a=(ev+n2w i)%w.
Proof. intros[(i&I& ->)|(i&I& ->)];exists i;split;auto;cbn in*;tauto. Qed.
Lemma Yf9S {F}(s t:state 64 F)ev a e off:YH ev ->YE s ev ->Yf9Q ev a ->(off=192 \/off=200) ->Qacy.word_locals s ->word_value e=true ->evaluate(Store(YfK(strlit "ev")off)e,s)=(None,t) ->memory t a=memory s a.
Proof.
intros(_&Bound&_)Current Field O Loc One Run.
destruct(Yf9R _ _ Field)as(i&I& ->).
change(w2n ev+280<=2965299200)in Bound.
assert(Roof:w2n ev+280<dimword 64)by(change(dimword 64)with 18446744073709551616;lia).
assert(Addr:w2n(ev+n2w off)%w=w2n ev+off)by(rewrite Yo by lia;reflexivity).
destruct(YM8 _ e s t None(ev+n2w off)%w 8(YdJ s _ ev off Current)ltac:(rewrite Addr;lia)ltac:(intros v V;rewrite(Yd98 s e v Loc One V);reflexivity)Run)as(_&Keep).
apply Keep;unfold Ymu;rewrite Addr;rewrite Yo by(cbn in I;intuition lia);cbn in I;intuition lia.
Qed.
Theorem Yf9T {F}(en t:state 64 F)ev msg ret a:mapped en ->YE en ev ->Yj en ev 112=panSem.Word msg ->Yd4 ev ->YH ev ->w2n msg+176<=scratchStart ->Yf9Q ev a -> (forall p s,reached Ya0 en p s ->Qacy.word_locals s) ->Ydxl en a ->evaluate(Ya0,en)=(Some(panSem.Return ret),t) ->memory t a=memory en a.
Proof.
intros Map Active Message Cells Fr MsgFit Field Loc Calls Run.
assert(Above:scratchStart<=w2n a).
{ destruct(Yf9R _ _ Field)as(i&I& ->);destruct Fr as(Lo&Hi&_);change(w2n ev+280<=2965299200)in Hi;rewrite Yo by(change(dimword 64)with 18446744073709551616;cbn in I;intuition lia);lia. }
set(P:=@Ynj F a(memory en a)).
assert(Plan:Yea Ya0 en P Ya0).
{ refine(Yzj Ya0 en P(YxQ a(memory en a))Y02 YbQd _ _ Ya0 direct_prepare_plan).
- intros p Checked s outcome z Visit Prior Eval Flow.
pose proof(path_mapped _ _ _ _ Map Visit)as Ms.
unfold Y02 in Checked;apply orb_true_iff in Checked as[Pure|Stores].
+apply(YxQ _ _ s z);[|exact Prior].
exact(YdA no_reads YhD p Pure s z outcome(proj1 Ms)Eval).
+apply YbQc in Stores;unfold P,Ynj in*.
pose proof(proj2(Yaj _ _(proj1 active_writer_table)Ya0 en p s(proj1 Map)depth_keeps_active Visit))as Current.
rewrite Active in Current.
destruct Stores as[->|[->| ->]];pose proof(YLH _ _ _ _ _ Eval Flow)as ->.
*rewrite(Yf9S s z ev a(Var Local(strlit "used"))200 Fr Current Field(or_intror eq_refl)(Loc _ _ Visit)eq_refl Eval);exact Prior.
*rewrite(Yf9S s z ev a(panLang.Const(n2w 0))192 Fr Current Field(or_introl eq_refl)(Loc _ _ Visit)eq_refl Eval);exact Prior.
*assert(EnSlot:memaddrs en(ev+n2w 112)%w).
{ rewrite(proj2 Map);apply(proj2 Cells);try lia;reflexivity. }
pose proof(YboY en s ev msg(proj1 Map)Active EnSlot Message Visit)as LocalMsg.
destruct(Yj s ev 72)as[w]eqn:Read.
assert(Slot:memaddrs s(ev+n2w 72)%w).
{ rewrite(proj2 Ms);apply(proj2 Cells);try lia;reflexivity. }
pose proof(Ye1 s ev 72 w Current Slot Read)as Value.
destruct(YbS s z _ _ _ _(Ybh s _ msg(n2w 48)LocalMsg)Value Eval)as(_&_&Keep).
rewrite Keep;[exact Prior|].
intro Eq;apply(f_equal w2n)in Eq;rewrite YwE in Eq by(unfold scratchStart in MsgFit;change(dimword 64)with 18446744073709551616;lia);lia.
- intros p f args Checked Here s body ls rt outcome z Visit Prior Enter Eval Flow.
pose proof(YJ _ _(proj1 Map)_ _ Visit)as Code.
apply orb_true_iff in Checked as[Helper|Reader].
+unfold P,Ynj in*.
rewrite(Calls p f args s body ls rt outcome z Helper Here Visit Enter Eval Flow);exact Prior.
+apply bool_decide_spec in Reader;subst f;pose proof Enter as(vs&Args&Lookup&Tick).
pose proof(Yak s _ _ _ _ _ _ _ _ Code gas_used_decl Lookup)as ->.
apply(YxQ _ _ s z);[|exact Prior].
exact(YdA _ YhD(Yh guestFn_frame_state_gas_used)eq_refl(set_locals ls(dec_clock s))z outcome Code Eval). }
exact(Plan en _ t(reached_root _ _)eq_refl Run Logic.I).
Qed.
Lemma Yf9U {F} ds(s t:state 64 F):evaluate_decls s ds=Some t ->Qacy.word_locals s ->Qacy.word_locals t.
Proof.
revert s t;induction ds as[|d ds IH];intros s t E W;[injection E as<-;exact W|].
destruct d;rewrite evaluate_decls_cons_cases in E;repeat match type of E with context[match ?x with _=>_ end]=>destruct x eqn:?;cbn beta iota zeta in E end;try discriminate E;exact(IH _ _ E W).
Qed.
End Q1X.
Module QbAs.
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
Import Qam QZ QT.
Import FrameIterationWork Qer.
Import Qvv Qa6 Qa3 Qa5 QJ.
Import ProtectedGlobal.
Import QQ Qab.
Local Opaque evaluate.
Import QaI Qaf QG.
Import SourceSemantics.
Import Qah Qag Qcl Qbz Qco QbD Qaq QaU QhK Qac Qdu Qbf QcY Qao Qcc Qav.
Import asm.
Import panLang.
Import Qhk Q1z.
Import Parameters.
Import QEj Qxi QY QNA QTl Qah Qaw.
Import SourceSemantics Parameters.
Import QFK Qxe QWs QaP QaEn.
Lemma Yf9V {F}(en s t:state 64 F)ev msg addr a e r:mapped en ->FLOOKUP(globals en)(strlit "ev")=Some(ValWord ev) ->Yd4 ev ->Yj en ev 112=panSem.Word msg ->w2n msg+176<=scratchStart ->scratchStart<=w2n addr -> (forall i,List.In i[48;56;80] ->addr<>(ev+n2w i)%w) ->reached YaL en(Store a e)s ->YbRM a e=true ->evaluate(Store a e,s)=(r,t) ->memory t addr=memory s addr.
Proof.
intros M Ev Cells V Extent Floor Away At Q E;pose proof(proj1 M)as C.
assert(Sep:forall dst v,eval s a=Some(ValWord dst) ->eval s e=Some v ->misses_words addr dst(flatten v)).
{ intros dst v Dest Val;unfold YbRM in Q;apply Bool.orb_true_iff in Q as[Message|Frame].
+apply(YbRD en s ev msg addr a e dst v C Ev);try assumption.
rewrite(proj2 M);apply(proj2 Cells);try lia;reflexivity.
+destruct(YL0 Y5b Yo7 dispatch_frame_nested YaL FEMPTY dispatch_frame_shapes en s a e C ltac:(intros k sh Bad;discriminate Bad)At Frame v Val)as(w& ->).
destruct(YbRI a e Frame)as(i&Inside& ->).
pose proof(proj2(Yaj _ _(proj1 active_writer_table)_ en _ _ C dispatch_keeps_ev At))as G.
change(eval s(YfK(strlit "ev")i)=Some(ValWord dst))in Dest;rewrite(YdJ s _ ev i(eq_trans G Ev))in Dest;injection Dest as<-;split;[|exact Logic.I].
exact(Away i Inside). }
rewrite evaluate_eqn in E;cbn[evaluate_body]in E.
destruct(eval s a)as[[[dst]| | ]|]eqn:A in E;try solve[injection E as<- <-;reflexivity].
destruct(eval s e)as[v|]eqn:Val in E;[|injection E as<- <-;reflexivity].
destruct(mem_stores _ _ _ _)as[m|]eqn:Put in E;injection E as<- <-;[|reflexivity].
exact(YDs _ _ _ _ _ _(Sep dst v A Val)Put).
Qed.
Theorem Yf9W input ctxt s0 k en ev msg addr r t:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in reached QG.entry_call start YaL en ->FLOOKUP(globals en)(strlit "ev")=Some(ValWord ev) ->Yd4 ev ->Yj en ev 112=panSem.Word msg ->w2n msg+176<=scratchStart ->scratchStart<=w2n addr ->(forall i,List.In i[48;56;80;64;72;184;192] ->addr<>(ev+n2w i)%w) -> (forall p args,YN p(strlit "compute_jumpdests")args ->YcQ YaL en(Ynj addr(memory en addr))p(strlit "compute_jumpdests")args) -> (forall p f args,List.In f Ybec ->YN p f args ->YcQ YaL en(Ynj addr(memory en addr))p f args) ->evaluate(YaL,en)=(r,t) ->Yah r ->memory t addr=memory en addr.
Proof.
intros D start Root Ev Cells Value Ext Floor Away Bitmap Data Run Flow.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YQ guestAst _ s0 D)]).
pose proof(path_mapped _ _ _ _ M Root)as Me;pose proof(proj1 Me)as C.
lazymatch type of en with state 64 ?F=>set(P:=@Ynj F addr(memory en addr))end.
assert(Keep:Yea YaL en P YaL).
{ refine(Yzj _ _ P(YxQ addr(memory en addr))YbpU YbpW _ _ _ semantic_dispatch_check).
- intros p H s o z Visit Val E Good;unfold YbpU in H;repeat rewrite Bool.orb_true_iff in H;destruct H as[[Pure|Copy]|Direct].
+exact(YxQ _ _ _ _(YdA _(@YhD _)p Pure s z o(YJ _ _ C _ _ Visit)E)Val).
+apply YbeZ in Copy;subst p.
refine(YbMg YaL en P(YxQ addr(memory en addr))None _ _ eq_refl _ s o z Visit Val E Good).
intros u b ls rt rr v At Prior Enter Body _;pose proof(YbeW start u b ls rt addr M(Yab _ _ _ D)(reached_trans _ _ _ _ _ _ Root At)Enter Floor)as Foot.
pose proof(YJ _ _ C _ _ At)as Cu;unfold P,Ynj in*;rewrite(YhB b(set_locals ls(dec_clock u))addr Cu Foot(_,_) (reached_root _ _) (Qbz.checked_callee _ _ _ _ _ _ Cu Enter)rr v Body);exact Prior.
+destruct p;try discriminate Direct;unfold P,Ynj in*;rewrite(Yf9V en s z ev msg addr _ _ o Me Ev Cells Value Ext Floor(fun i H=>Away i(in_or_app[48;56;80] [64;72;184;192]i(or_introl H)))Visit Direct E);exact Val.
- intros p f args H Here;unfold YbpW in H;repeat rewrite Bool.orb_true_iff in H;destruct H as[[[Read|Fee]|Bit]|Query].
+intros s b ls rt o z At Prior Enter E _;pose proof(YJ _ _ C _ _ At)as Cu.
pose proof(YeL Y2O YbRL dispatch_readers_closed s f args b ls rt Cu Enter Read)as Safe.
assert(Foot:Yfs b(set_locals ls(dec_clock s))addr).
{ split;intros a e st dst;[intros v Visit|intro Visit];pose proof(YaS Y2O YbRL dispatch_readers_closed _(set_locals ls(dec_clock s))_ st Cu Safe Visit)as Bad;discriminate Bad. }
unfold P,Ynj in*;rewrite(YhB b(set_locals ls(dec_clock s))addr Cu Foot(_,_) (reached_root _ _) (Qbz.checked_callee _ _ _ _ _ _ Cu Enter)o z E);exact Prior.
+intros s b ls rt o z At Prior Enter E _;pose proof(YJ _ _ C _ _ At)as Cu.
pose proof(proj2(Yaj _ _(proj1 active_writer_table)_ en _ _ C dispatch_keeps_ev At))as G.
assert(AwayFee:forall i,List.In i[64;72;184;192] ->addr<>(ev+n2w i)%w).
{ intros i H;apply Away;exact(in_or_app[48;56;80] [64;72;184;192]i(or_intror H)). }
pose proof(YTd s f args b ls rt ev addr Cu(eq_trans G Ev)AwayFee Fee Enter)as Foot.
unfold P,Ynj in*;rewrite(YhB b(set_locals ls(dec_clock s))addr Cu Foot(_,_) (reached_root _ _) (Qbz.checked_callee _ _ _ _ _ _ Cu Enter)o z E);exact Prior.
+apply bool_decide_spec in Bit;subst f;exact(Bitmap p args Here).
+unfold YbpV in Query;apply existsb_exists in Query as(g&In&Eq);apply bool_decide_spec in Eq;subst g;exact(Data p f args In Here). }
apply(Keep _ r _(reached_root _ _)eq_refl Run);destruct r as[[| | | |v|tag ex|event]|];exact Flow||contradiction.
Qed.
End QbAs.
Module Q6C.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import Ast.
Import Qdj QJ QT QQ QZ Qxe Qcc QFK.
Open Scope N_scope.
Local Opaque evaluate guestAst.
Import QBT Qbg.
Definition Yf9X(p:prog 64):=match p with|Dec a _ _(Dec b _ _(Dec c _ _(DecCall d _ _ _ _)))=>bool_decide(a=strlit "msg") &&bool_decide(b=strlit "te") &&bool_decide(c=strlit "benv") &&bool_decide(d=strlit "written") |_=>false end.
Definition Yf9Y f:=negb(bool_decide(f=strlit "set_delegation")).
Example delegation_body_cut:forallb(cut_entry Yd1h Yf9X Yf9Y)(functions guestAst)=true/\ Yft Yd1h Yf9X Yf9Y Ya0=true/\ Yft Yd1h Yf9X Yf9Y Ycy=false.
Proof. vm_compute;repeat split;reflexivity. Qed.
Theorem Yf9Z {F}(en entry:state 64 F)ev msg:mapped en ->FLOOKUP(globals en)(strlit "ev")=Some(ValWord ev) ->Yd4 ev ->Yj en ev 112=panSem.Word msg ->reached Ya0 en Ycy entry ->exists te count,Yj en msg 8=panSem.Word te/\Yj en te 152=panSem.Word count/\count<>n2w 0.
Proof.
intros M E Cells Message At.
destruct delegation_body_cut as(Closed&Init&End).
destruct(Yfz _ _ _ Closed _ _ _ _(proj1 M)Init End At)as(q&x&Call&Site&_).
destruct(Yj en msg 8)as[te]eqn:T;destruct(Yj en te 152)as[count]eqn:N.
exists te,count;split;[reflexivity|split;[exact N|]].
intros ->;assert(Dom:memaddrs en(ev+n2w 112)%w)by(rewrite(proj2 M);apply(proj2 Cells);[lia|reflexivity]).
pose proof(Yd1n en x ev msg te q(proj1 M)E Dom Message T N Site);congruence.
Qed.
End Q6C.
Module Q0l.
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
Import QQ Qab.
Local Opaque evaluate.
Import QaI Qaf QG.
Import SourceSemantics.
Import Qah Qak Qag Qcl Qco Qaq QhK Qac Qdu Qao Qdj Qcc.
Import asm.
Import panLang.
Import Parameters.
Import QY Qah Qaw.
Import SourceSemantics Parameters.
Import QuA QFK QRt QRI Qxe.
Import QZE Q6C.
Definition Yf9a {F}(en:state 64 F)msg addr:=forall te count,Yj en msg 8=panSem.Word te ->Yj en te 152=panSem.Word count ->count<>n2w 0 ->forall entry,reached Ya0 en Ycy entry ->forall site s f args b ls rt,reached Ycy entry site s ->YN site f args ->YbpE f=true ->QJ.entry_call s f args b ls rt ->Yfs b(set_locals ls(dec_clock s))addr.
Theorem Yf9b input ctxt s0 k en ev msg addr:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in reached QG.entry_call start Ya0 en ->FLOOKUP(globals en)(strlit "ev")=Some(ValWord ev) ->Yd4 ev ->Yj en ev 112=panSem.Word msg ->scratchStart<=w2n addr -> (forall i,List.In i[64;72;184;192] ->addr<>(ev+n2w i)%w) ->Yf9a en msg addr ->forall site s args b ls rt,reached Ya0 en site s ->YN site(strlit "set_delegation")args ->QJ.entry_call s(strlit "set_delegation")args b ls rt ->Yfs b(set_locals ls(dec_clock s))addr.
Proof.
intros D start Root Ev Cells Msg Floor Away Data site s args b ls rt At Here Enter.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YQ guestAst _ s0 D)]).
pose proof(path_mapped _ _ _ _ M Root)as Me;pose proof(proj1 Me)as C.
pose proof(YJ _ _ C _ _ At)as Cs.
assert(Fn:FLOOKUP Yi(strlit "set_delegation")=Some([],(Ycy,One)))by(vm_compute;reflexivity).
pose proof Enter as(vs&Args&Look&Tick);pose proof(Yak _ _ _ _ _ _ _ _ _ Cs Fn Look)as ->.
set(entry:=set_locals ls(dec_clock s))in*.
assert(Body:reached Ya0 en Ycy entry).
{ eapply reached_child;[exact At|];destruct site;cbn[YN]in Here;try contradiction;destruct Here as[-> ->];first[exact(called_run _ _ _ _ _ _ _ Enter)|exact(bound_run _ _ _ _ _ _ _ _ _ Enter)]. }
destruct(Yf9Z en entry ev msg Me Ev Cells Msg Body)as(te&count&Te&N&Pos).
pose proof(reached_trans _ _ _ _ _ _ Root Body)as Hit.
pose proof(proj2(Yaj _ _(proj1 active_writer_table)_ en _ _ C depth_keeps_active At))as G.
apply(Ybp3 input ctxt s0 k entry ev addr D Hit(eq_trans G Ev)Floor Away).
intros p u f xs q loc sh V Call Sel H;destruct(YbpF f Sel)as[Id|[Id|Other]];[subst f|subst f|exact(Data te count Te N Pos entry Body p u f xs q loc sh V Call Other H)].
- exact(YbpB start u p xs q loc sh addr M(Yab _ _ _ D)(reached_trans _ _ _ _ _ _ Hit V)Call H Floor).
- exact(YbpD input ctxt s0 k entry p u xs q loc sh addr D Hit V Call H Floor).
Qed.
End Q0l.
Module Qc9.
Import Base.
Import string.
Import mlstring.
Import panSem.
Import QG QJ Qhk Qaq QaN6 Q1n Qdo.
Definition Yf9c {F}(start:state 64 F):Prop:=forall en site s xs b ls rt,reached QG.entry_call start YaL en ->reached YaL en site s ->YN site(strlit "htab_set")xs ->QJ.entry_call s(strlit "htab_set")xs b ls rt ->forall field h tab key,YEK(set_locals ls(dec_clock s))field h tab key ->YcPV(set_locals ls(dec_clock s))tab \/Yd5Q(set_locals ls(dec_clock s))tab.
End Qc9.
Module QbAt.
Import Base Classical.
Import words.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import Ast.
Import QT QcT QanU Qaf QJ QaS QanV QY QN SiteTracker.
Open Scope N_scope.
Local Opaque evaluate Yi.
Local Abbreviation log_body:=(Yh guestFn_op_log).
Import Qav Qc4 Qcg QoF QbH Qfa Qfm Qaq.
Local Example log_floor_checks:check_marks[]log_body=true/\Yg2 log_body=true/\ excludes_site YmN YmT log_body=true.
Proof. vm_compute;repeat split;reflexivity. Qed.
Theorem Yf9d {F}(en s:state 64 F)floor p:code en=Yi ->YaK floor(globals en) ->reached log_body en p s ->YdqB p=true ->YaK floor(globals s).
Proof.
intros Code Alloc Site Observer;destruct log_floor_checks as(Marks&Pure&NoInit).
assert(NoReset:forall q y args,reached log_body en q y ->YN q(strlit "mem_init")args ->False).
{ intros q y args Visit Here;destruct permanent_sponge_checks as(Closed&_).
pose proof(YaS _ _ Closed _ _ _ _ Code NoInit Visit)as Off.
destruct q;cbn[YN]in Here;try contradiction;destruct Here as[->_];discriminate Off. }
exact(YnV log_body en floor Code NoReset YdqB(proj2(proj2(proj2 ProofBatch0065.QanV.replay_heap_observers_checked)))Marks Pure Alloc p s Site Observer).
Qed.
Local Lemma Yf9e {F}(en entry caller:state 64 F)root p floor span key target:code en=Yi ->YaK floor(globals en) ->reached log_body en root entry ->keeps_local key root=true ->retains_allocated_buffer key span target false root=true ->lreach root entry p caller ->target p=true ->YPA caller key span floor.
Proof.
intros Code Alloc From Keep Check Site Mark.
pose proof(YJ _ _ Code _ _ From)as EntryCode.
refine(YdqA root entry key span floor target p caller EntryCode Keep Check _ Site Mark).
intros alloc state At;destruct alloc;try exact Logic.I.
intros _ Fixed;apply andb_true_iff in Fixed as(Name&_);apply bool_decide_spec in Name;subst m0.
refine(Yf9d en state floor _ Code Alloc(reached_trans _ _ _ _ _ _ From(Yaa _ _ _ _ At))_).
vm_compute;reflexivity.
Qed.
Definition Yf9f(p:prog 64):=match p with|Store(Op asm.Add[Var Local k;panLang.Const off])_=>bool_decide(k=strlit "log") && (w2n off<=?32) |_=>false end.
Definition Yf9g(p:prog 64):=match p with|panLang.Call _ f[Var Local k;_;panLang.Const n]=>bool_decide(f=strlit "memcpy") &&bool_decide(k=strlit "log_address") &&(w2n n=?20) |_=>false end.
Theorem Yf9h {F}(en caller:state 64 F)floor p:code en=Yi ->YaK floor(globals en) ->lreach log_body en p caller ->Yf9f p=true ->YPA caller(strlit "log")40 floor.
Proof. intros C A At Hit;exact(Yf9e en en caller _ p floor 40(strlit "log")Yf9f C A(reached_root _ _)ltac:(vm_compute;reflexivity)ltac:(vm_compute;reflexivity)At Hit). Qed.
Theorem Yf9i {F}(en caller:state 64 F)floor p:code en=Yi ->YaK floor(globals en) ->lreach log_body en p caller ->Yf9g p=true ->YPA caller(strlit "log_address")24 floor.
Proof. intros C A At Hit;exact(Yf9e en en caller _ p floor 24(strlit "log_address")Yf9g C A(reached_root _ _)ltac:(vm_compute;reflexivity)ltac:(vm_compute;reflexivity)At Hit). Qed.
Import QU Qaa.
Import Parameters.
Theorem Yf9j {F}(en caller:state 64 F)floor off value dst:code en=Yi ->YaK floor(globals en) ->lreach log_body en(Store(increment(strlit "log")off)value)caller ->w2n off<=32 ->eval caller(increment(strlit "log")off)=Some(ValWord dst) ->floor<=w2n dst/\w2n dst+8<=scratchStart.
Proof.
intros C A At Small Address.
assert(Test:Yf9f(Store(increment(strlit "log")off)value)=true).
{ change((true&& (w2n off<=?32))%bool=true);cbn;apply N.leb_le;exact Small. }
destruct(Yf9h en caller floor _ C A At Test)as(base&Ptr&Low&High).
rewrite(Ybh caller _ base off Ptr)in Address;injection Address as<-.
replace(w2n(base+off)%w)with(w2n base+w2n off);[change(w2n Qad.Yy)with scratchStart in High;lia|].
symmetry;rewrite<-(n2w_w2n off)at 1;rewrite Yo by(change(w2n Qad.Yy)with 2952790016 in High;change(dimword 64)with 18446744073709551616;lia);reflexivity.
Qed.
Import extra.
Theorem Yf9k {F}(en caller:state 64 F)floor src dst from len:code en=Yi ->YaK floor(globals en) ->lreach log_body en(panLang.Call(Some(None,None))(strlit "memcpy")[Var Local(strlit "log_address");src;panLang.Const(n2w 20)])caller ->extra.OPT_MMAP(eval caller)[Var Local(strlit "log_address");src;panLang.Const(n2w 20)]=Some[ValWord dst;ValWord from;ValWord len] ->floor<=w2n dst/\w2n dst+w2n len<=scratchStart.
Proof.
intros C A At Args;destruct(Yf9i en caller floor _ C A At eq_refl)as(base&Ptr&Low&High).
cbn[extra.OPT_MMAP eval]in Args;unfold Ya in Ptr;rewrite Ptr in Args;destruct(eval caller src);[|discriminate];injection Args as<- _<-.
change(w2n(n2w 20:word 64))with 20;change(w2n Qad.Yy)with scratchStart in High;lia.
Qed.
End QbAt.
Module QbAu.
Import Base Classical.
Import words.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import Ast.
Import QT QcT QanU Qaf QJ QaS QanV QY QN SiteTracker.
Open Scope N_scope.
Local Opaque evaluate Yi.
Local Abbreviation YMi:=(Yh guestFn_emit_transfer_log).
Import Qav Qc4 Qcg QoF QbH Qfa Qfm Qaq.
Local Example emitter_floor_checks:check_marks[]YMi=true/\Yg2 YMi=true/\ excludes_site YmN YmT YMi=true.
Proof. vm_compute;repeat split;reflexivity. Qed.
Theorem Yf9l {F}(en s:state 64 F)floor p:code en=Yi ->YaK floor(globals en) ->reached YMi en p s ->YdqB p=true ->YaK floor(globals s).
Proof.
intros Code Alloc Site Observer;destruct emitter_floor_checks as(Marks&Pure&NoInit).
assert(NoReset:forall q y args,reached YMi en q y ->YN q(strlit "mem_init")args ->False).
{ intros q y args Visit Here;destruct permanent_sponge_checks as(Closed&_).
pose proof(YaS _ _ Closed _ _ _ _ Code NoInit Visit)as Off.
destruct q;cbn[YN]in Here;try contradiction;destruct Here as[->_];discriminate Off. }
exact(YnV YMi en floor Code NoReset YdqB(proj2(proj2(proj2 ProofBatch0065.QanV.replay_heap_observers_checked)))Marks Pure Alloc p s Site Observer).
Qed.
Local Lemma Yf9m {F}(en entry caller:state 64 F)root p floor span key target:code en=Yi ->YaK floor(globals en) ->reached YMi en root entry ->keeps_local key root=true ->retains_allocated_buffer key span target false root=true ->lreach root entry p caller ->target p=true ->YPA caller key span floor.
Proof.
intros Code Alloc From Keep Check Site Mark.
pose proof(YJ _ _ Code _ _ From)as EntryCode.
refine(YdqA root entry key span floor target p caller EntryCode Keep Check _ Site Mark).
intros alloc state At;destruct alloc;try exact Logic.I.
intros _ Fixed;apply andb_true_iff in Fixed as(Name&_);apply bool_decide_spec in Name;subst m0.
refine(Yf9l en state floor _ Code Alloc(reached_trans _ _ _ _ _ _ From(Yaa _ _ _ _ At))_).
vm_compute;reflexivity.
Qed.
Import QbAt.
Definition Yf9n(p:prog 64):=match p with|panLang.Call _ f _|DecCall _ _ f _ _=>bool_decide(f=strlit "memcpy") ||bool_decide(f=strlit "memzero") |_=>false end.
Definition Yf9o(p:prog 64):=match p with|panLang.Call _ f _|DecCall _ _ f _ _=>bool_decide(f=strlit "u256_to_be32") |_=>false end.
Theorem Yf9p {F}(en caller:state 64 F)floor p:code en=Yi ->YaK floor(globals en) ->lreach YMi en p caller -> (Yf9f p=true ->YPA caller(strlit "log")40 floor) /\ (Yf9n p=true ->YPA caller(strlit "topics")96 floor) /\ (Yf9o p=true ->YPA caller(strlit "data")32 floor).
Proof.
intros C A At;repeat split;intros Hit.
- exact(Yf9m en en caller _ p floor 40(strlit "log")Yf9f C A(reached_root _ _)ltac:(vm_compute;reflexivity)ltac:(vm_compute;reflexivity)At Hit).
- exact(Yf9m en en caller _ p floor 96(strlit "topics")Yf9n C A(reached_root _ _)ltac:(vm_compute;reflexivity)ltac:(vm_compute;reflexivity)At Hit).
- exact(Yf9m en en caller _ p floor 32(strlit "data")Yf9o C A(reached_root _ _)ltac:(vm_compute;reflexivity)ltac:(vm_compute;reflexivity)At Hit).
Qed.
Definition Yf9q(k:varname)(p:prog 64):=match p with|Store _(Var Local name)=>bool_decide(name=k)|_=>false end.
Lemma Yf9r {F}(en caller:state 64 F)floor p:code en=Yi ->YaK floor(globals en) ->lreach YMi en p caller -> (Yf9q(strlit "topics")p=true ->YPA caller(strlit "topics")96 floor) /\ (Yf9q(strlit "data")p=true ->YPA caller(strlit "data")32 floor).
Proof.
intros C A At;split;intros Hit.
- exact(Yf9m en en caller _ p floor 96(strlit "topics") (Yf9q(strlit "topics"))C A(reached_root _ _)ltac:(vm_compute;reflexivity)ltac:(change(retains_allocated_buffer(strlit "topics")96(Yf9q(strlit "topics"))false YMi=true);vm_compute;reflexivity)At Hit).
- exact(Yf9m en en caller _ p floor 32(strlit "data") (Yf9q(strlit "data"))C A(reached_root _ _)ltac:(vm_compute;reflexivity)ltac:(change(retains_allocated_buffer(strlit "data")32(Yf9q(strlit "data"))false YMi=true);vm_compute;reflexivity)At Hit).
Qed.
End QbAu.
Module QbAv.
Import Base Classical.
Import words.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import Ast.
Import QT QJ QaS QN SiteTracker.
Open Scope N_scope.
Local Opaque evaluate Yi.
Local Abbreviation YMi:=(Yh guestFn_emit_transfer_log).
Import Qc4 QbAu QbAt QI1 QaV Qbb QqB Qaa QU Qad.
Import finite_map.
Import lemmas.
Import QVP QaH QbK Qdu Qbm.
Local Definition put off value:prog 64:=Store(increment(strlit "log")(n2w off))value.
Local Example record_stores:collect_sites Yf9f YMi= [put 0(Var Global(strlit "vm_system_address"));put 8(Var Local(strlit "topics"));put 16(Const(n2w 3));put 24(Var Local(strlit "data"));put 32(Const(n2w 32))].
Proof. reflexivity. Qed.
Theorem Yf9s {F}(en x t:state 64 F)floor q r a:code en=Yi ->Yil en(strlit "vm_system_address") ->YaK floor(globals en) ->lreach YMi en q x ->Yf9f q=true ->evaluate(q,x)=(r,t) ->YaZ r ->w2n a+8<=floor ->memory t a=memory x a.
Proof.
intros C Sys Floor Site Mark Run Flow Low.
destruct(proj1(Yf9p en x floor q C Floor Site)Mark)as(base&Log&Bound&High).
assert(Put:forall off val w,off<=32 ->eval x val=Some(ValWord w) ->q=put off val ->memory t a=memory x a).
{ intros off val w Lim Value ->;unfold put in Run.
pose proof(YLH _ _ _ _ _ Run Flow)as Normal;subst r.
apply(proj2(proj2(YbS x t _ _ _ w(Ybh _ _ base(n2w off)Log)Value Run))).
intro Bad;apply(f_equal w2n)in Bad;rewrite Yo in Bad by(change(w2n Yy)with 2952790016 in High;change(dimword 64)with 18446744073709551616;lia);lia. }
pose proof(Yf9r en x floor q C Floor Site)as(Topics&Data).
destruct(YrK _ _ _ _ _(Yaa _ _ _ _ Site)Sys)as(address&Addr).
pose proof(ProofBatch0073.QI1.selected_lexical_site _ _ _ _ _ Site Mark)as Places;rewrite record_stores in Places.
destruct Places as[<-|[<-|[<-|[<-|[<-|[]]]]]].
- exact(Put 0(Var Global(strlit "vm_system_address"))address ltac:(lia)Addr eq_refl).
- destruct(Topics eq_refl)as(w&V&_);exact(Put 8(Var Local(strlit "topics"))w ltac:(lia)V eq_refl).
- exact(Put 16(Const(n2w 3)) (n2w 3)ltac:(lia)eq_refl eq_refl).
- destruct(Data eq_refl)as(w&V&_);exact(Put 24(Var Local(strlit "data"))w ltac:(lia)V eq_refl).
- exact(Put 32(Const(n2w 32)) (n2w 32)ltac:(lia)eq_refl eq_refl).
Qed.
End QbAv.
Module QbAw.
Import Base Classical.
Import words.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import Ast.
Import QT QJ QaS QN SiteTracker.
Open Scope N_scope.
Local Opaque evaluate Yi.
Local Abbreviation YMi:=(Yh guestFn_emit_transfer_log).
Import Qc4 Qaq QbAu QI1 QaV Qp6 Qbb Qad1 QqB Qbz Qaa QU Qad.
Import finite_map.
Import lemmas.
Local Definition Yf9t(off:N):exp 64:=if off=?0 then Var Local(strlit "topics")else increment(strlit "topics")(n2w off).
Local Definition copy_at off src len:prog 64:=panLang.Call(Some(None,None))(strlit "memcpy")[Yf9t off;src;Const(n2w len)].
Local Definition zero_at off len:prog 64:=panLang.Call(Some(None,None))(strlit "memzero")[Yf9t off;Const(n2w len)].
Local Example topic_calls:collect_sites Yf9n YMi=[copy_at 0(Var Global(strlit "transfer_topic"))32;zero_at 32 12;copy_at 44(Var Local(strlit "sender"))20;zero_at 64 12;copy_at 76(Var Local(strlit "recipient"))20].
Proof. reflexivity. Qed.
Local Lemma Yf9u {F}(s:state 64 F)base off:Ya s(strlit "topics")base ->eval s(Yf9t off)=Some(ValWord(base+n2w off)%w).
Proof. intros Ptr;unfold Yf9t;destruct(N.eqb_spec off 0)as[->|Diff];[rewrite(proj1 WORD_ADD_0);exact Ptr|exact(Ybh _ _ _ _ Ptr)]. Qed.
Local Example topic_decls:FLOOKUP Yi(strlit "memcpy")=Some([(strlit "dst",One);(strlit "src",One);(strlit "n",One)],(Yh guestFn_memcpy,One)) /\ FLOOKUP Yi(strlit "memzero")=Some([(strlit "dst",One);(strlit "n",One)],(Yh guestFn_memzero,One)).
Proof. vm_compute;split;reflexivity. Qed.
Local Lemma Yf9v {F}(x z:state 64 F)src off size body ls rt v a base:code x=Yi ->Ya x(strlit "topics")base ->w2n a+8<=w2n base ->w2n base+96<=w2n Yy ->off+size<=96 ->entry_call x(strlit "memcpy")[Yf9t off;src;Const(n2w size)]body ls rt ->evaluate(body,set_locals ls(dec_clock x))=(Some(panSem.Return v),z) ->memory z a=memory x a.
Proof.
intros C Ptr Low High Fit Enter Run.
destruct(Yds x _ _ _ _ _ _ _ _ 0%nat _ _ C Enter(proj1 topic_decls)eq_refl eq_refl)as(dst& -> &Addr&D).
destruct(Yds x _ _ _ _ _ _ _ _ 2%nat _ _ C Enter(proj1 topic_decls)eq_refl eq_refl)as(n&_&Len&Nw).
rewrite(Yf9u x base off Ptr)in Addr;injection Addr as<-.
change(Some(ValWord(n2w size))=Some(ValWord n))in Len;injection Len as<-.
change(w2n Yy)with 2952790016 in High.
assert(Off:w2n(base+n2w off)%w=w2n base+off)by(apply Yo;change(dimword 64)with 18446744073709551616;lia).
apply(YXV _ z _ size v D Nw ltac:(change(dimword 64)with 18446744073709551616;lia)ltac:(change(dimword 64)with 18446744073709551616;lia)Run);left;lia.
Qed.
Local Lemma Yf9w {F}(x z:state 64 F)off size body ls rt v a base:code x=Yi ->Ya x(strlit "topics")base ->w2n a+8<=w2n base ->w2n base+96<=w2n Yy ->off+size<=96 ->entry_call x(strlit "memzero")[Yf9t off;Const(n2w size)]body ls rt ->evaluate(body,set_locals ls(dec_clock x))=(Some(panSem.Return v),z) ->memory z a=memory x a.
Proof.
intros C Ptr Low High Fit Enter Run.
destruct(Yds x _ _ _ _ _ _ _ _ 0%nat _ _ C Enter(proj2 topic_decls)eq_refl eq_refl)as(dst& -> &Addr&D).
destruct(Yds x _ _ _ _ _ _ _ _ 1%nat _ _ C Enter(proj2 topic_decls)eq_refl eq_refl)as(n&_&Len&Nw).
rewrite(Yf9u x base off Ptr)in Addr;injection Addr as<-.
change(Some(ValWord(n2w size))=Some(ValWord n))in Len;injection Len as<-.
change(w2n Yy)with 2952790016 in High.
assert(Off:w2n(base+n2w off)%w=w2n base+off)by(apply Yo;change(dimword 64)with 18446744073709551616;lia).
set(en:=set_locals ls(dec_clock x))in*.
assert(Below:w2n a+8<=w2n(base+n2w off)%w)by lia.
pose proof(YdA4 en(base+n2w off)%w size a D Nw ltac:(change(dimword 64)with 18446744073709551616;lia)ltac:(change(dimword 64)with 18446744073709551616;lia) (or_introl Below))as Sep.
exact(YhB(Yh guestFn_memzero)en a C Sep(_,en)(reached_root _ _)eq_refl _ _ Run).
Qed.
Theorem Yf9x {F}(en x z:state 64 F)floor q f args body ls rt v a:code en=Yi ->YaK floor(globals en) ->lreach YMi en q x ->Yf9n q=true ->YN q f args ->entry_call x f args body ls rt ->evaluate(body,set_locals ls(dec_clock x))=(Some(panSem.Return v),z) ->w2n a+8<=floor ->memory z a=memory x a.
Proof.
intros C Floor Site Mark Here Enter Run Low.
destruct(proj1(proj2(Yf9p en x floor q C Floor Site))Mark)as(base&Ptr&Bound&High).
pose proof(Yda _ _ _ _ C Site)as Cx.
pose proof(ProofBatch0073.QI1.selected_lexical_site _ _ _ _ _ Site Mark)as Places;rewrite topic_calls in Places.
destruct Places as[<-|[<-|[<-|[<-|[<-|[]]]]]];destruct Here as[Fname Arg];subst f args.
all:first[refine(Yf9v x z _ _ _ body ls rt v a base Cx Ptr ltac:(lia)High _ Enter Run);lia|refine(Yf9w x z _ _ body ls rt v a base Cx Ptr ltac:(lia)High _ Enter Run);lia].
Qed.
End QbAw.
