From Candidate Require Import ProofBatch0012 ProofBatch0000 ProofBatch0007 ProofBatch0036 ProofBatch0035 ProofBatch0044 ProofBatch0003 ProofBatch0001 ProofBatch0029 ProofBatch0010 ProofBatch0026 ProofBatch0028 ProofBatch0039 ProofBatch0005 ProofBatch0024 ProofBatch0004 ProofBatch0025 ProofBatch0034 ProofBatch0032 ProofBatch0002 ProofBatch0030 ProofBatch0006 ProofBatch0021 ProofBatch0040 ProofBatch0041 ProofBatch0045 ProofBatch0013 ProofBatch0037 ProofBatch0047 ProofBatch0023 ProofBatch0017 ProofBatch0042 ProofBatch0043 ProofBatch0009 ProofBatch0027 ProofBatch0011 ProofBatch0014 ProofBatch0033 ProofBatch0046 ProofBatch0022 ProofBatch0008 ProofBatch0018 ProofBatch0031 ProofBatch0038.
From Galette Require Base Classical.
From Galette.HOL.src.n_bit Require words byte alignment.
From Galette.HOL.src.finite_maps Require finite_map alist.
From Galette.HOL.src.list.src.list Require extra.
From Galette.HOL.src.string Require string.
From Galette.cakeml.basis.pure Require mlstring.
From Galette.cakeml.pancake Require panLang.
From Galette.cakeml.pancake.semantics Require panSem panProps.
From InitE.Guest Require Ast.
From Galette.HOL.src.n_bit.words Require lemmas.
From InitE.InitE Require Parameters SourceSemantics.
From Galette.cakeml.compiler.encoders.asm Require asm.
From Galette.HOL.src.list.src Require list.
Module QaP4.
Import Base Classical.
Import words.
Import finite_map alist.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qaf QG QN QT QU QbX QJ QaX.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QQ.
Import lemmas.
Import Qlv Qd0 QoR Qpt Qjb.
Import Parameters.
Import QNL QvA Qvb QaQ QgX QgM QaP Qnm QdH Qa1 Qgh.
Import QR5.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QaA Qak QaM1 Qax QaB Q8T QaM0 QaM5 QAT QaP3 QcN.
Lemma YcX7 {F}(s mid:state 64 F)h node hdr:code s=Yi ->w2n hdr<=w2n h ->YcO s hdr ->path_returned_root s h node ->node<>n2w 0 ->theWord(memory s node)=n2w 1 ->Ya s(strlit "node")node ->evaluate(While Yd1 YiF,delete_start s)=(None,mid) ->exists r,Ya mid(strlit "res")r/\YcO mid hdr/\eval mid Yig=Some(ValWord(n2w 0)).
Proof.
intros C Low Table Own Nz Tag N Run;set(entry:=delete_start s)in*.
assert(Top:Ya entry YbB(n2w 0))by reflexivity.
assert(Node:Ya(dec_clock entry)(strlit "node")node)by(unfold entry,delete_start,Ya;cbn[dec_clock set_clock locals set_var set_locals];rewrite !FLOOKUP_UPDATE;exact N).
rewrite evaluate_eqn in Run;cbn[evaluate_body]in Run;rewrite fix_clock_evaluate in Run.
assert(Go:eval entry Yd1=Some(ValWord(n2w 1)))by reflexivity;rewrite Go in Run;cbn[bool_decide]in Run.
destruct(clock entry=?0);[discriminate Run|].
destruct(evaluate(YiF,dec_clock entry))as[[v|]u]eqn:Row.
- pose proof(YfU YiF eq_refl _ _ _ Row)as Ord;destruct v;try contradiction;discriminate Run.
- destruct(YcX6(dec_clock entry)u h node hdr C Own Nz Tag Node Top Low Table Row)as(r&R&Ready&Off&Stack).
rewrite evaluate_eqn in Run;cbn[evaluate_body]in Run.
assert(Stop:eval u Yd1=Some(ValWord(n2w 0)))by(cbn[Yd1 Yvt eval];rewrite Off;reflexivity).
rewrite Stop in Run;injection Run as<-;exists r;split;[exact R|split;[exact Ready|cbn[Yig Yvt eval];rewrite Stack;reflexivity]].
Qed.
Theorem YcX8 {F}(s t:state 64 F)h node hdr ret:code s=Yi ->w2n hdr<=w2n h ->YcO s hdr ->path_returned_root s h node ->node<>n2w 0 ->theWord(memory s node)=n2w 1 ->Ya s(strlit "node")node ->evaluate(Yh guestFn__mpt_delete_node_body,s)=(Some(panSem.Return ret),t) ->exists r,ret=ValWord r/\YcO t hdr.
Proof.
intros C Low Table Own Nz Tag Nd E;do 3(let fin:=fresh "after" in destruct(returned_decl _ _ _ _ _ _ _ E)as(v&fin&Read&Next& ->);injection Read as<-;clear E;rename Next into E).
lazymatch type of E with _=(_,?fin)=>change(evaluate(Seq(While Yd1 YiF)(Seq(While Yig YoJ)(panLang.Return(Var Local(strlit "res")))),delete_start s)=(Some(panSem.Return ret),fin))in E end.
rewrite evaluate_eqn in E;cbn[evaluate_body]in E;rewrite fix_clock_evaluate in E.
destruct(evaluate(While Yd1 YiF,delete_start s))as[[o|]u]eqn:D.
- injection E as ->_;exact(False_rect _(YfU(While Yd1 YiF)eq_refl _ _ _ D)).
- destruct(YcX7 s u h node hdr C Low Table Own Nz Tag Nd D)as(r&Res&Ready&Off).
rewrite evaluate_eqn in E;cbn[evaluate_body]in E;rewrite fix_clock_evaluate in E.
lazymatch type of E with context[evaluate(While ?g ?p,u)]=>rewrite(evaluate_eqn(While g p))in E end;cbn[evaluate_body]in E;rewrite Off in E.
lazymatch type of E with _=(_,?fin)=>change(evaluate(panLang.Return(Var Local(strlit "res")),u)=(Some(panSem.Return ret),fin))in E end.
destruct(YmR u _(Var Local(strlit "res"))r ret Res E)as(-> & ->);exists r;auto.
Qed.
Theorem YcX9 {F}(s t:state 64 F)h node hdr ret:code s=Yi ->w2n hdr<=w2n h ->YcO s hdr ->path_returned_root s h node ->node<>n2w 0 ->theWord(memory s node)=n2w 1 ->Ya s(strlit "node")node ->evaluate(Y9R,s)=(Some(panSem.Return ret),t) ->exists r,ret=ValWord r/\YcO t hdr.
Proof.
intros C Low Table Own Nz Tag Node E;destruct(Ybd _ _ _ _ _ _ _ _ E)as(vs&pc&ls&rt&mark&z&last& [= <-] &Look&Mark&Tail& ->).
pose proof(Yal _ _ _ _ _ _ _ _ _ C mark_lookup Look)as ->.
apply return_state in Mark;subst z.
do 2(let fin:=fresh "after" in destruct(returned_decl _ _ _ _ _ _ _ Tail)as(v&fin&Read&Body& ->);injection Read as<-;clear Tail;rename Body into Tail).
lazymatch type of Tail with evaluate(Seq ?a ?b,?entry)=(Some(panSem.Return ret),?end_)=>set(caller:=entry)in*;destruct(YdO a b caller end_ ret ltac:(intros x y v R;destruct(YcKj _ _ _ _ _ _ _ x y _ R I)as(_&_&_&_&_&_&_&_&_&Bad&_);discriminate Bad)Tail)as(mid&Try&End)end.
destruct(YcKj _ _ _ _ _ _ _ caller mid _ Try I)as(values&body&pars&sh&rv&finish&A&L&Inner&_& ->).
assert(Nd:Ya caller(strlit "node")node)by(unfold caller,Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;exact Node).
cbn[OPT_MMAP eval]in A;rewrite Nd in A;destruct(FLOOKUP(locals caller)(strlit "key")),(FLOOKUP(locals caller)(strlit "klen")),(FLOOKUP(locals caller)(strlit "level"));try discriminate A;injection A as<-.
assert(D:FLOOKUP Yi(strlit "_mpt_delete_node_body")=Some(YPB,(Yh guestFn__mpt_delete_node_body,One)))by(vm_compute;reflexivity).
change(code caller=Yi)in C.
unfold lookup_code in L;rewrite C,D in L;destruct(_&&_)%bool in L;[injection L as<- <- <-|discriminate L].
lazymatch type of Inner with evaluate(_,?en)=_=>set(entry:=en)in*end.
assert(N:Ya entry(strlit "node")node)by(unfold entry,Ya;cbn[YPB set_locals locals list.ZIP list.MAP List.map];rewrite FLOOKUP_FUPDATE_LIST;reflexivity).
destruct(YcX8 entry finish h node hdr rv C Low Table Own Nz Tag N Inner)as(r& -> &Ready).
lazymatch type of End with evaluate(Seq ?a ?b,?en)=(Some(panSem.Return ret),?last)=>set(done_:=en)in*;destruct(YaG a b done_ last ret eq_refl End)as(u&Release&Return)end.
assert(Cf:code done_=Yi)by(change(code finish=Yi);rewrite(evaluate_code_invariant _ _ _ _ Inner);exact C).
destruct(YcKk done_ u _ Cf Release)as(Loc&Memory&Globals).
assert(Res:Ya u(strlit "res")r)by(unfold Ya;rewrite Loc;unfold done_;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity).
destruct(YmR u _(Var Local(strlit "res"))r ret Res Return)as(-> & ->).
exists r;split;[reflexivity|change(YcO u hdr)].
apply(YqT done_ u hdr hdr Ready(N.le_refl _));[exact(Globals(strlit "bs")ltac:(discriminate))|exact(proj1(evaluate_invariants _ _ _ _ Release))|intros;rewrite Memory;reflexivity].
Qed.
Theorem YcXA {F}(start s t:state 64 F)h node hdr:mapped start ->base_addr start=n2w sourceBase ->reached QG.entry_call start YzH s ->Ya s(strlit "m")h ->Ya s(strlit "root")node ->YL7 s h ->memory s h=Word node ->node<>n2w 0 ->theWord(memory s node)=n2w 1 ->w2n hdr<=w2n h ->YcO s hdr ->evaluate(YzH,s)=(None,t) ->YcO t hdr.
Proof.
intros M B At H Old Forest Cell Nz Tag Low Table E;assert(Own:path_returned_root s h node).
{ destruct(YcKr s h Forest)as(k&len&_&hp&out&dst&root&sec&live&kinds& (Ptr&Hash&Idx&Room&GLo&KLow&Above& (R&Secure) &Blocks&Graph&Valid&Paths&High) &_);rewrite Cell in R;injection R as<-;exists hp,out,dst,sec,live,kinds;repeat first[assumption|split]. }
destruct(YqI _ _ _ _ _ E)as(vs&pc&ls&rt&v&z&Args&Look&Run& ->).
assert(Visit:reached QG.entry_call start pc(set_locals ls(dec_clock s))).
{ eapply reached_child;[exact At|apply called_run with(rt:=rt);exists vs;split;[exact Args|split;[exact Look|eapply YB6;exact E]]]. }
change(OPT_MMAP(eval s)Y49=Some vs)in Args;unfold Y49 in Args.
lazymatch type of Args with OPT_MMAP _[?r;?a;?b;?c]=_=>cbn[OPT_MMAP]in Args;change(eval s r)with(FLOOKUP(locals s)(strlit "root"))in Args;rewrite Old in Args;destruct(eval s a),(eval s b),(eval s c);try discriminate Args;injection Args as<- end.
unfold lookup_code in Look;rewrite(YN _ _(proj1 M)_ _ At),delete_wrapper_decl in Look;destruct(_&&_)%bool in Look;[injection Look as<- <- <-|discriminate Look].
lazymatch type of Run with evaluate(_,?en)=_=>set(entry:=en)in*end.
assert(N:Ya entry(strlit "node")node)by(unfold entry,Ya;cbn[YPB set_locals locals list.ZIP list.MAP List.map];rewrite FLOOKUP_FUPDATE_LIST;reflexivity).
destruct(YcX9 entry z h node hdr v(YN _ _(proj1 M)_ _ Visit)Low Table Own Nz Tag N Run)as(r& -> &Ready).
exact Ready.
Qed.
End QaP4.
Module QaP5.
Import Base Classical.
Import words.
Import finite_map alist.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QU QbX QJ QaX.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import lemmas.
Import QoR.
Import Parameters.
Import QoR QaQ Qr9 Qaa.
Import Parameters.
Import Qr9 QoR QgM.
Import QaX QAT QbX QGF.
Import QaM Q0k QaL9 QAr QWU QZs.
Definition path_returned_root {F}(s:state 64 F)h root:=exists hp out dst sec live kinds,FLOOKUP(globals s)(strlit "heap_ptr")=Some(ValWord hp) /\FLOOKUP(globals s)(strlit "mpt_hash_scratch")=Some(ValWord out) /\ FLOOKUP(globals s)(strlit "mpt_key_scratch")=Some(ValWord dst) /\w2n h+16<=w2n hp/\ Yg2 out<=w2n h/\w2n dst+16<=w2n h/\(forall n,live n ->w2n h+16<=w2n n) /\ memory s(h+n2w 8)%w=Word sec/\YjO(w2n hp)live kinds/\holds(Ylx kinds live)(memory s) /\YfX live root/\Yxa s(w2n hp)live kinds/\Yx5 s(w2n h+16)live kinds.
Definition path_replacement {F}(s:state 64 F)h:=exists r,Ya s(strlit "m")h/\Ya s(strlit "root")r/\path_returned_root s h r.
Lemma path_store_result {F}(s t:state 64 F)h ret:path_replacement s h ->evaluate(YcIn,s)=(Some(panSem.Return ret),t) ->Y98 t h.
Proof.
intros(r&H&R&hp&out&dst&sec&live&kinds&Ptr&Hash&Key&Room&Low&Idx&Above&Secure&Blocks&Graph&Valid&Paths&Keys)E.
destruct(YcIo s t h r ret H R E)as(G&_&Cells).
assert(Away:forall a,w2n h+16<=w2n a ->memory t a=memory s a).
{ intros a Lo;rewrite Cells;destruct(decide _)as[->|Ne];[lia|reflexivity]. }
destruct(YcKe s t(w2n h+16)(w2n hp)kinds live YcIn(Some(panSem.Return ret))ltac:(pose proof(w2n_lt hp);lia)Blocks Above Paths Keys E Away)as(New&High).
exists hp,out,dst,r,sec,live,kinds;rewrite G;split;[exact Ptr|split;[exact Hash|split;[exact Key|split;[exact Room|split;[exact Low|split;[exact Idx|split;[exact Above|]]]]]]].
split;[split;rewrite Cells;destruct(decide _)as[Eq|Ne];try congruence;exfalso;apply(f_equal w2n)in Eq;rewrite Yq in Eq by(pose proof(w2n_lt hp);lia);lia|].
split;[exact Blocks|split;[|exact(conj Valid(conj New High))]].
eapply(holds_local(Ylx kinds live));[|exact Graph].
intros a(n&In&Edge);rewrite Cells;destruct(decide _)as[->|];[|reflexivity].
pose proof(proj1 Blocks n In)as Fit;pose proof(Above n In)as A.
destruct(YcIu(kinds n)n h ltac:(pose proof(w2n_lt hp);lia)Edge);exfalso;lia.
Qed.
Import QAr Q8T QaOz.
End QaP5.
Module QaP6.
Import Base Classical.
Import words.
Import finite_map alist.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QbX QJ QaX QIh.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import lemmas.
Import QoR.
Import Parameters.
Import QoR QaQ Qaa.
Import Parameters.
Import QoR QgM.
Import QaX QAT QbX QAr Q84 Q61 QaMF QRE QcN QaL9.
Theorem YcXB {F}(s t:state 64 F)h hp live kinds hdr p res:YdA s h hp live kinds ->YcO s hdr ->w2n hdr<=w2n h ->evaluate(p,s)=(res,t) -> (forall k,List.In k(List.map strlit["heap_ptr";"mpt_hash_scratch";"mpt_key_scratch";"bs"]) ->FLOOKUP(globals t)k=FLOOKUP(globals s)k) ->Ywz(fun a=>w2n hp<=w2n a)(memory s)(memory t) ->YdA t h hp live kinds/\YcO t hdr/\ forall key len,YeC s h hp live kinds key len ->YeC t h hp live kinds key len.
Proof.
intros(out&dst&sec&Ptr&Hash&Idx&Room&Low&KLow&Above&Secure&Blocks&Graph&Paths&High)Table Order E G W.
pose proof(w2n_lt hp)as Lim.
assert(Keep:forall key len,YzV s key len(w2n hp) ->YzV t key len(w2n hp)).
{ intros key len S;apply(YcFv s t p res key len(w2n hp)_ E S W).
intros a Byte Touch;pose proof(YcFw key len(w2n hp)a(proj1 S)Lim Byte);lia. }
assert(Header:forall n,live n ->Yu4(kinds n) ->~(w2n hp<=w2n(n+n2w 32)%w) /\~(w2n hp<=w2n(n+n2w 40)%w)).
{ intros n In Kind;pose proof(proj1 Blocks n In)as Fit;destruct Kind as[K|K];rewrite K in Fit;cbn[Yc6]in Fit;split;rewrite Yq by lia;lia. }
split.
- exists out,dst,sec;rewrite(G(strlit "heap_ptr")ltac:(cbn;tauto)),(G(strlit "mpt_hash_scratch")ltac:(cbn;tauto)),(G(strlit "mpt_key_scratch")ltac:(cbn;tauto)).
split;[exact Ptr|split;[exact Hash|split;[exact Idx|split;[exact Room|split;[exact Low|split;[exact KLow|split;[exact Above|]]]]]]].
split;[rewrite W;[exact Secure|rewrite Yq by lia;lia]|split;[exact Blocks|split]].
+apply(Y7K(Ylx kinds live)_ _ _ W);[|exact Graph].
intros a(n&In&Edge);pose proof(proj1 Blocks n In)as Fit.
destruct(YcIu(kinds n)n a ltac:(lia)Edge);lia.
+split;[|exact(YcLH s t(w2n h+16)live kinds _ W Header High)].
intros n In K;destruct(Paths n In K)as(key&len&P&L&S&Away).
destruct(Header n In K)as(A&B);exists key,len;rewrite(W _ A),(W _ B);split;[exact P|split;[exact L|split;[|exact Away]]].
destruct S as[Z|S];[left;exact Z|right;exact(Keep _ _ S)].
- split.
+apply(YqT s t hdr hdr Table(N.le_refl _));[apply G;cbn;tauto|exact(proj1(evaluate_invariants _ _ _ _ E))|intros a _ Bound;apply W;lia].
+intros key len((S&Away) &Floor);split;[split;[|exact Away]|exact Floor];destruct S as[Z|S];[left;exact Z|right;exact(Keep _ _ S)].
Qed.
End QaP6.
Module QaP7.
Import Base Classical.
Import words.
Import finite_map alist.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QU QbX QJ QaX.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QgS.
Import lemmas.
Import QoR.
Import Parameters.
Import QoR QaQ.
Import Parameters.
Import QoR QgX QQB QgS QgM.
Import QaX QAT QbX QAr QRE QcN Qa4 QaP6 QQB.
Theorem YcXC {F} ext(s t:state 64 F)h hp live kinds hdr fp sp parent:code s=Yi ->FLOOKUP(globals s)(strlit "scratch_ptr")=Some(ValWord sp) ->FLOOKUP(globals s)(strlit "frame_mem_ptr")=Some(ValWord fp) ->w2n hp<=w2n fp ->w2n fp<=w2n sp ->Ya s YbB parent ->push_locals s ext ->YdA s h hp live kinds ->YcO s hdr ->w2n hdr<=w2n h ->evaluate(YuC ext,s)=(None,t) ->YdA t h hp live kinds/\YcO t hdr/\ forall key len,YeC s h hp live kinds key len ->YeC t h hp live kinds key len.
Proof.
intros C Sp Fp Low Order Top Fields Pool Table H E.
pose proof(YcFx ext s t fp sp parent C Sp Fp Order Top Fields E)as W.
apply(YcXB s t h hp live kinds hdr _ None Pool Table H E).
- intros k Member;refine(YbU k _(YbM k 6)_ _ s t _ C E).
destruct Member as[<-|[<-|[<-|[<-|[]]]]];destruct ext;vm_compute;reflexivity.
- intros a Away;apply W;lia.
Qed.
End QaP7.
Module QaP8.
Import Base Classical.
Import words.
Import finite_map alist.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qaf QG QN QT QU QbX QJ QaX QbN.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QQ QgS QQe.
Import lemmas.
Import QoR.
Import Parameters.
Import QoR QaQ.
Import Parameters.
Import QoR Qar QgS QgM.
Import QSg QaX QAT QbX QAr QRE QcN QaOW QaKq QaP7.
Example ext_arm_push_route:unique_route[declaration_tail;declaration_tail;binding_tail;conditional_no]YcEo ext_delete_arm(YuC true).
Proof. vm_compute;repeat split;reflexivity. Qed.
Lemma YcXD {F}(start u:state 64 F)node:code start=Yi ->reached QG.entry_call start(YuC true)u ->Ya u(strlit "node")node ->push_locals u true.
Proof.
intros C At N;split;[exists node;exact N|].
destruct(YeX _ _ _ _ _ _ ext_arm_push_route C At)as(s&Site&Path).
destruct Path as(p&a& [= <-] &First&q&b& [= <-] &Second&r&mid& [= <-] &Bind&v&last& [= <-] &Cond&_& <-).
assert(Cb:code b=Yi)by(exact(YfE _ _ _ _(YfE _ _ _ _(YN _ _ C _ _ Site)First)Second)).
destruct(Ymq _ _ _ _ _ _ _ _ _ _ delete_extension_route Cb Bind)as(pc&ls&rt&val&z&_&_& ->).
apply YcHH in Cond;[|discriminate];destruct Cond as(-> &_).
inversion First;subst;inversion Second;subst.
repeat match goal with Sh:One=shape_of ?v|- _=>let w:=fresh "word" in destruct(YfI v(eq_sym Sh))as(w& ->);clear Sh end.
do 2 eexists;unfold Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;split;reflexivity.
Qed.
Theorem YcXE {F}(start u z:state 64 F)h hp live kinds hdr node:mapped start ->YZ u ->reached QG.entry_call start(YuC true)u ->Ya u(strlit "node")node ->YdA u h hp live kinds ->YcO u hdr ->w2n hdr<=w2n h ->evaluate(YuC true,u)=(None,z) ->YdA z h hp live kinds/\YcO z hdr/\ forall key len,YeC u h hp live kinds key len ->YeC z h hp live kinds key len.
Proof.
intros M Arenas At N Pool Table Low Run.
destruct Arenas as(base&fp&sp& (Heap&Fp&Sp) &_&Bound&Floor&Order&_).
pose proof Pool as(out&dst&sec&Hp&_);rewrite Hp in Heap;injection Heap as<-.
destruct(YcHv start u true M At)as(parent&Top).
exact(YcXC true u z h hp live kinds hdr fp sp parent(YN _ _(proj1 M)_ _ At)Sp Fp ltac:(lia)Order Top(YcXD start u node(proj1 M)At N)Pool Table Low Run).
Qed.
End QaP8.
Module QaP9.
Import Base Classical.
Import words.
Import finite_map alist.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QU QbX QJ QaX.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import lemmas.
Import Qlv QoR.
Import Parameters.
Import QoR Qlv QaQ.
Import Parameters.
Import QoR QgM.
Import QSG QaX QAT QbX QgM QdH QSg Qlv Q8T QaP3 QaMZ QRE QcN.
Theorem YcXF {F}(s t:state 64 F)h hp live kinds hdr node:code s=Yi ->Ya s(strlit "node")node ->YdA s h hp live kinds ->live node ->w2n hdr<=w2n h ->YcO s hdr ->follows_route YbpU YiF s YcHE t ->let tag:=theWord(memory s node)in Ya t(strlit "k")tag/\Ya t(strlit "go")(n2w 0) /\ YdA t h hp live kinds/\YcO t hdr/\ (forall key len,YeC s h hp live kinds key len ->YeC t h hp live kinds key len) /\ (forall k w,k<>strlit "go" ->k<>strlit "k" ->Ya s k w ->Ya t k w).
Proof.
intros C N Pool In Low Table Path tag.
destruct(YcHJ s t node C N Path)as(Nz&_&Run).
set(pre:=YcHI s tag)in*.
assert(Np:Ya pre(strlit "node")node)by exact N.
assert(Own:path_returned_root pre h node)by(apply Y3Y;exists hp,live,kinds;exact(conj Pool(or_intror In))).
destruct(YcLz pre t h hp live kinds node C Pool In Np Run)as(P&Loc&Key).
pose proof(YcX5 pre t hdr h node C Own Nz Np Low Table Run)as T.
split;[unfold Ya;rewrite Loc;reflexivity|split;[unfold Ya;rewrite Loc;reflexivity|]].
split;[exact P|split;[exact T|split;[exact Key|]]].
intros k w Ng Nk W;unfold Ya;rewrite Loc;exact(YcHK s tag k w Nk Ng W).
Qed.
End QaP9.
Module QaPA.
Import Base Classical.
Import words.
Import finite_map alist.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qaf QN QT QU QbX QJ QaX.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QaZ QaC Qk6.
Import lemmas.
Import Qlv Quu QoR.
Import Parameters.
Import QoR Qlv QaQ.
Import Parameters.
Import QoR QgX QaC QgM.
Import QSg QaX QAT Qlv QbX QAr QbC.
Theorem YcXG {F}{origin:prog 64}(start s t:state 64 F)node:code start=Yi ->reached origin start YiF s ->Ya s(strlit "node")node ->node<>n2w 0 ->evaluate(YiF,s)=(None,t) ->exists u z,reached origin start YcHE u/\ follows_route YbpU YiF s YcHE u/\evaluate(YcHE,u)=(None,z) /\ t=YcX(set_var(strlit "go")(ValWord(n2w 0))s)z(strlit "k").
Proof.
intros C Site N Nz E;pose proof(YN _ _ C _ _ Site)as Cs.
destruct(Ya5 _ _ _ _ E)as(mid&Reset&Choice).
lazymatch type of Choice with evaluate(?q,_)=_=>pose proof(seq_right_run _ q _ _ Reset)as Edge1 end.
destruct(Yc5 _ _ _ _ Reset)as(v& [= <-] & ->).
lazymatch type of Choice with evaluate(_,?x)=_=>set(entry:=x)in*end.
assert(Nd:Ya entry(strlit "node")node)by exact N.
pose proof(branch_guard entry _ node(n2w 0)Nd)as G;destruct(bool_decide(node=n2w 0))eqn:Z;[apply bool_decide_spec in Z;contradiction|].
lazymatch type of Edge1 with child_run _ _ ?q _=>let p:=eval hnf in q in lazymatch p with If ?g ?y ?n=>pose proof(branch_run g y n entry _ G)as Edge2 end end.
rewrite(Ynk _ _ _ _ G)in Choice.
pose proof(reached_child _ _ _ _ _ _(reached_child _ _ _ _ _ _ Site Edge1)Edge2)as Next.
destruct(YwI _ _ _ _ _ _ _ _ Next Choice)as(val&fin&Read&Inner&Body& ->).
set(tag:=theWord(memory s node)).
assert(Cell:memory entry(node+n2w 0)%w=Word tag)by(rewrite(proj1 WORD_ADD_0);unfold tag;change(memory s node=Word(theWord(memory s node)));destruct(memory s node);reflexivity).
pose proof(YxK entry node 0 tag val Nd Cell Read)as ->.
lazymatch type of Body with evaluate(?p,?x)=_=>set(pre:=x)in*;pose proof(dec_run(strlit "k")One _ p entry(ValWord tag)Read eq_refl)as Edge3 end.
destruct(Ya5 _ _ _ _ Body)as(x&Reject&Rest);lazymatch type of Rest with evaluate(?q,_)=_=>pose proof(seq_right_run _ q _ _ Reject)as Edge4 end.
destruct(YcHD pre x tag Cs ltac:(reflexivity)Reject)as(_& ->).
destruct(Ya5 _ _ _ _ Rest)as(u&W&Arm);lazymatch type of Arm with evaluate(?q,_)=_=>pose proof(seq_right_run _ q _ _ W)as Edge5 end.
exists u,fin;split;[eapply reached_child;[eapply reached_child;[exact Inner|exact Edge4]|exact Edge5]|].
split;[|split;reflexivity||exact Arm].
unfold YbpU;cbn[follows_route].
do 5(eexists;eexists;split;[reflexivity|split;[eassumption|]]);split;reflexivity.
Qed.
End QaPA.
Module QaPB.
Import Base Classical.
Import words.
Import finite_map alist.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QU QbX QJ QaX.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QgS.
Import lemmas.
Import Qlv QoR.
Import Parameters.
Import QoR Qlv QaQ.
Import Parameters.
Import QoR QgX QgS QgM.
Import QSg QaX QAT Qlv QbX QAr QRE QcN QaOV QaP9 QaOW.
Theorem YcXH {F}{origin:prog 64}(start row s t:state 64 F)h hp live kinds hdr node key level len top:code start=Yi ->reached origin start YcHE s ->follows_route YbpU YiF row YcHE s ->code row=Yi ->Ya row(strlit "node")node ->theWord(memory row node)=n2w 2 ->Ya row(strlit "key")key ->Ya row(strlit "level")level ->Ya row(strlit "klen")len ->Ya row(strlit "top")top ->YdA row h hp live kinds ->live node ->w2n hdr<=w2n h ->YcO row hdr ->evaluate(YcHE,s)=(None,t) -> (Ya t(strlit "res")node/\YdA t h hp live kinds/\YcO t hdr/\Ya t(strlit "go")(n2w 0) /\Ya t(strlit "top")top) \/ (exists u z,reached origin start(YuC true)u/\ YdA u h hp live kinds/\YcO u hdr/\Ya u(strlit "node")node/\ w2n(theWord(memory s(node+n2w 40)%w))<=w2n(len-level)%w/\YcWI u top key level len/\evaluate(YuC true,u)=(None,z)).
Proof.
intros C At Path Cr Nd Tag K Lv Len Top Pool In Low Table E.
destruct(YcXF row s h hp live kinds hdr node Cr Nd Pool In Low Table Path)as(Kind&Off&P&T&_&Keep).
rewrite Tag in Kind.
pose proof(branch_guard s _(n2w 2)(n2w 1)Kind)as G1.
pose proof(branch_guard s _(n2w 2)(n2w 2)Kind)as G2.
let q:=eval hnf in YcHE in lazymatch q with If ?g ?p ?n=>change(evaluate(If g p n,s)=(None,t))in E;pose proof(reached_child _ _ _ _ _ _ At(branch_run g p n s _ G1))as Next end.
rewrite(Ynk _ _ _ _ G1)in E.
lazymatch type of E with evaluate(If ?g ?yes ?no,_)=_=>pose proof(reached_child _ _ _ _ _ _ Next(branch_run g yes no s _ G2))as Arm end.
rewrite(Yrw _ _ _ _ G2)in E.
destruct(memory s(node+n2w 32)%w)as[seg]eqn:Seg;destruct(memory s(node+n2w 40)%w)as[sl]eqn:Sl.
change(reached origin start ext_delete_arm s)in Arm.
change(evaluate(ext_delete_arm,s)=(None,t))in E.
destruct(YcWK start s t h hp live kinds hdr node seg sl key level len top C Arm P T(Keep(strlit "node")_ ltac:(discriminate)ltac:(discriminate)Nd)Seg Sl(Keep(strlit "key")_ ltac:(discriminate)ltac:(discriminate)K)(Keep(strlit "level")_ ltac:(discriminate)ltac:(discriminate)Lv) (Keep(strlit "klen")_ ltac:(discriminate)ltac:(discriminate)Len) (Keep(strlit "top")_ ltac:(discriminate)ltac:(discriminate)Top)E)as[(R&Post&Tab&Loc)|(Fit&u&z&A&Post&Tab&N&Cursor&Run)].
- left;split;[exact R|split;[exact Post|split;[exact Tab|split;apply Loc;[left;reflexivity|exact Off|right;left;reflexivity|exact(Keep(strlit "top")_ ltac:(discriminate)ltac:(discriminate)Top)]]]].
- right;exists u,z;auto 10.
Qed.
End QaPB.
Module QaPC.
Import Base Classical.
Import words.
Import finite_map alist.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qaf QN QT QU QbX QJ QaX.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QaC QgS.
Import lemmas.
Import Qlv QoR.
Import Parameters.
Import QoR Qlv QaQ.
Import Parameters.
Import QoR QaC QgS QI2 QgM.
Import QSg QaX QAT Qlv QbX QAr QRE QcN QaOV QSG QaPA QaPB.
Theorem YcXI {F}{origin:prog 64}(start s t:state 64 F)h hp live kinds hdr node key level len top:code start=Yi ->reached origin start YiF s ->Ya s(strlit "node")node ->node<>n2w 0 ->theWord(memory s node)=n2w 2 ->Ya s(strlit "key")key ->Ya s(strlit "level")level ->Ya s(strlit "klen")len ->Ya s(strlit "top")top ->YdA s h hp live kinds ->live node ->w2n hdr<=w2n h ->YcO s hdr ->evaluate(YiF,s)=(None,t) -> (Ya t(strlit "res")node/\YdA t h hp live kinds/\YcO t hdr/\Ya t(strlit "go")(n2w 0) /\Ya t(strlit "top")top) \/ (exists u z,reached origin start(YuC true)u/\ YdA u h hp live kinds/\YcO u hdr/\Ya u(strlit "node")node/\ w2n(theWord(memory s(node+n2w 40)%w))<=w2n(len-level)%w/\YcWI u top key level len/\evaluate(YuC true,u)=(None,z)).
Proof.
intros C At N Nz Tag K Lv Len Top Pool In Low Table E.
pose proof(YN _ _ C _ _ At)as Cs.
destruct(YcXG start s t node C At N Nz E)as(u&z&Site&Path&Run& ->).
destruct(YcXH start s u z h hp live kinds hdr node key level len top C Site Path Cs N Tag K Lv Len Top Pool In Low Table Run)as[(R&P&T&Off&End)|(x&y&Next&P&T&Nx&Fit&Cursor&Push)].
- left;set(pre:=set_var(strlit "go")(ValWord(n2w 0))s).
split;[exact(YcJ pre z(strlit "k")(strlit "res")node ltac:(discriminate)R)|].
split;[exact P|split;[exact T|split;[exact(YcJ pre z(strlit "k")(strlit "go")(n2w 0)ltac:(discriminate)Off)|exact(YcJ pre z(strlit "k")(strlit "top")top ltac:(discriminate)End)]]].
- destruct(YcHJ s u node Cs N Path)as(_&_&W).
destruct(Ybiu(YcHI s(theWord(memory s node)))u node Cs(YcHK s _(strlit "node")node ltac:(discriminate)ltac:(discriminate)N)W)as(_&Away).
assert(Same:memory u(node+n2w 40)%w=memory s(node+n2w 40)%w).
{ apply Away;intro Eq;apply WORD_EQ_ADD_LCANCEL in Eq;discriminate. }
rewrite Same in Fit;right;exists x,y;auto 10.
Qed.
End QaPC.
Module QaPD.
Import Base Classical.
Import words.
Import finite_map alist.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QU QbX QJ QaX.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QgS.
Import lemmas.
Import Qlv Qd0 QoR Qjb.
Import Parameters.
Import QaQ QgX QgM QaP QdH.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QRE QAT QcN QaOV QaPC.
Definition YcXJ {F}{origin:prog 64}(start:state 64 F)h hp live kinds hdr node key level len:=exists u z,reached origin start(YuC true)u/\YdA u h hp live kinds/\ YcO u hdr/\Ya u(strlit "node")node/\YcWI u(n2w 0)key level len/\evaluate(YuC true,u)=(None,z).
Theorem YcXK {F}{origin:prog 64}(start s mid:state 64 F)h hp live kinds node hdr key level len:code start=Yi ->reached origin start(While Yd1 YiF)(delete_start s) ->w2n hdr<=w2n h ->YcO s hdr ->YdA s h hp live kinds ->live node ->node<>n2w 0 ->theWord(memory s node)=n2w 2 ->Ya s(strlit "node")node ->Ya s(strlit "key")key ->Ya s(strlit "level")level ->Ya s(strlit "klen")len ->evaluate(While Yd1 YiF,delete_start s)=(None,mid) -> (Ya mid(strlit "res")node/\YdA mid h hp live kinds/\YcO mid hdr/\eval mid Yig=Some(ValWord(n2w 0))) \/ (w2n(theWord(memory s(node+n2w 40)%w))<=w2n(len-level)%w/\YcXJ(origin:=origin)start h hp live kinds hdr node key level len).
Proof.
intros C At Low Table Pool In Nz Tag N K Lv Len Run;set(entry:=delete_start s)in*.
assert(Top:Ya entry YbB(n2w 0))by reflexivity.
assert(Args:Ya(dec_clock entry)(strlit "node")node/\Ya(dec_clock entry)(strlit "key")key/\Ya(dec_clock entry)(strlit "level")level/\Ya(dec_clock entry)(strlit "klen")len).
{ unfold entry,delete_start,Ya;cbn[dec_clock set_clock locals set_var set_locals];rewrite !FLOOKUP_UPDATE;auto. }
destruct Args as(Nd&Ky&Lvl&Ln).
rewrite evaluate_eqn in Run;cbn[evaluate_body]in Run;rewrite fix_clock_evaluate in Run.
assert(Go:eval entry Yd1=Some(ValWord(n2w 1)))by reflexivity;rewrite Go in Run;cbn[bool_decide]in Run.
destruct(clock entry=?0)eqn:B;[discriminate Run|apply N.eqb_neq in B].
destruct(evaluate(YiF,dec_clock entry))as[[v|]u]eqn:Row.
- pose proof(YfU YiF eq_refl _ _ _ Row)as Ord;destruct v;try contradiction;discriminate Run.
- pose proof(reached_child _ _ _ _ _ _ At(while_body_run _ _ _ _ Go ltac:(discriminate)B))as Site.
destruct(YcXI start(dec_clock entry)u h hp live kinds hdr node key level len(n2w 0)C Site Nd Nz Tag Ky Lvl Ln Top Pool In Low Table Row)as[(R&P&T&Off&Stack)|(x&y&Next&P&T&Nx&Fit&Cursor&Push)].
+rewrite evaluate_eqn in Run;cbn[evaluate_body]in Run.
assert(Stop:eval u Yd1=Some(ValWord(n2w 0)))by(cbn[Yd1 Yvt eval];rewrite Off;reflexivity).
rewrite Stop in Run;injection Run as<-;left;split;[exact R|split;[exact P|split;[exact T|cbn[Yig Yvt eval];rewrite Stack;reflexivity]]].
+right;split;[exact Fit|exists x,y;auto 8].
Qed.
End QaPD.
Module QaPE.
Import Base Classical.
Import words.
Import finite_map alist.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QU QbX QJ QaX.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import lemmas.
Import Qlv Qd0 QoR Qjb.
Import Parameters.
Import QaQ QgM QaP Qnm QdH Qgh.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QRE QAT QcN QB3 QaPD.
Theorem YcXL {F}{origin:prog 64}(start s t:state 64 F)h hp live kinds node hdr key level len ret:code start=Yi ->reached origin start(Yh guestFn__mpt_delete_node_body)s ->w2n hdr<=w2n h ->YcO s hdr ->YdA s h hp live kinds ->live node ->node<>n2w 0 ->theWord(memory s node)=n2w 2 ->Ya s(strlit "node")node ->Ya s(strlit "key")key ->Ya s(strlit "level")level ->Ya s(strlit "klen")len ->evaluate(Yh guestFn__mpt_delete_node_body,s)=(Some(panSem.Return ret),t) -> (ret=ValWord node/\YdA t h hp live kinds/\YcO t hdr) \/ (w2n(theWord(memory s(node+n2w 40)%w))<=w2n(len-level)%w/\YcXJ(origin:=origin)start h hp live kinds hdr node key level len).
Proof.
intros C At Low Table Pool In Nz Tag Nd K Lv Len E.
do 3(let val:=fresh "v" in let fin:=fresh "after" in let Inner:=fresh "Inner" in let Tail:=fresh "Tail" in destruct(declaration_return_frame _ _ _ _ _ _ _ _ _ At E)as(val&fin&Read&_&Inner&Tail& ->);injection Read as<-;clear At E;rename Inner into At;rename Tail into E).
lazymatch type of E with _=(_,?fin)=>change(evaluate(Seq(While Yd1 YiF)(Seq(While Yig YoJ)(panLang.Return(Var Local(strlit "res")))),delete_start s)=(Some(panSem.Return ret),fin))in E end.
pose proof(reached_child _ _ _ _ _ _ At(seq_left_run _ _ _))as Visit.
rewrite evaluate_eqn in E;cbn[evaluate_body]in E;rewrite fix_clock_evaluate in E.
destruct(evaluate(While Yd1 YiF,delete_start s))as[[o|]u]eqn:D.
- injection E as ->_;exact(False_rect _(YfU(While Yd1 YiF)eq_refl _ _ _ D)).
- destruct(YcXK start s u h hp live kinds node hdr key level len C Visit Low Table Pool In Nz Tag Nd K Lv Len D)as[(Res&P&T&Off)|Push];[|right;exact Push].
rewrite evaluate_eqn in E;cbn[evaluate_body]in E;rewrite fix_clock_evaluate in E.
lazymatch type of E with context[evaluate(While ?g ?p,u)]=>rewrite(evaluate_eqn(While g p))in E end;cbn[evaluate_body]in E;rewrite Off in E.
lazymatch type of E with _=(_,?fin)=>change(evaluate(panLang.Return(Var Local(strlit "res")),u)=(Some(panSem.Return ret),fin))in E end.
destruct(YmR u _(Var Local(strlit "res"))node ret Res E)as(-> & ->);left;auto.
Qed.
End QaPE.
Module QaPF.
Import Base Classical.
Import words.
Import finite_map alist.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qaf QN QT QU QbX QJ QaX QIh.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import lemmas.
Import QoR Qpt.
Import Parameters.
Import QNL Qvb QaQ QgM QaP QdH Qgh.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QaA Qak QaM1 QaB Q8T QRE QWU QlV QVU QAT QZs QcN QLW QB3 QaPE QaPD.
Lemma YcXM {F} kind f args(s t:state 64 F):evaluate(panLang.Call kind f args,s)=(None,t) ->clock s<>0.
Proof.
intros E Z;rewrite evaluate_eqn in E;cbn[evaluate_body]in E;destruct(OPT_MMAP _ _);[|discriminate];destruct(lookup_code _ _ _)as[[p[ls sh]]|];[rewrite Z in E|];discriminate.
Qed.
Theorem YcXN {F}{origin:prog 64}(start s t:state 64 F)h hp live kinds node hdr key level len ret:code start=Yi ->reached origin start Y9R s ->w2n hdr<=w2n h ->YcO s hdr ->YdA s h hp live kinds ->live node ->node<>n2w 0 ->theWord(memory s node)=n2w 2 ->Ya s(strlit "node")node ->Ya s(strlit "key")key ->Ya s(strlit "level")level ->Ya s(strlit "klen")len ->evaluate(Y9R,s)=(Some(panSem.Return ret),t) -> (ret=ValWord node/\path_returned_root t h node/\YcO t hdr) \/ (w2n(theWord(memory s(node+n2w 40)%w))<=w2n(len-level)%w/\YcXJ(origin:=origin)start h hp live kinds hdr node key level len).
Proof.
intros Cstart At Low Table Pool In Nz Tag Node K Lv Len E;pose proof(YN _ _ Cstart _ _ At)as C.
destruct(Ysj _ _ _ _ _ _ _ _ _ _ At E)as(vs&pc&ls&rt&mark&z&last& [= <-] &Look&_&Mark&_&Site&Tail& ->).
pose proof(Yal _ _ _ _ _ _ _ _ _ C mark_lookup Look)as ->;apply return_state in Mark;subst z.
do 2(let fin:=fresh "after" in destruct(declaration_return_frame _ _ _ _ _ _ _ _ _ Site Tail)as(v&fin&Read&_&Next&Body& ->);injection Read as<-;clear Tail Site;rename Body into Tail;rename Next into Site).
lazymatch type of Tail with evaluate(Seq ?a ?b,?entry)=(Some(panSem.Return ret),?end_)=>set(caller:=entry)in*;pose proof(reached_child _ _ _ _ _ _ Site(seq_left_run a b caller))as BodySite;destruct(YdO a b caller end_ ret ltac:(intros x y v R;destruct(YcKj _ _ _ _ _ _ _ x y _ R I)as(_&_&_&_&_&_&_&_&_&Bad&_);discriminate Bad)Tail)as(mid&Try&End)end.
destruct(YcKj _ _ _ _ _ _ _ caller mid _ Try I)as(values&body&pars&sh&rv&finish&A&L&Inner&_& ->).
assert(Visit:reached origin start body(set_locals pars(dec_clock caller))).
{ eapply reached_child;[exact BodySite|apply called_run with(rt:=sh);exists values;split;[exact A|split;[exact L|exact(YcXM _ _ _ caller _ Try)]]]. }
assert(Nd:Ya caller(strlit "node")node)by(unfold caller,Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;exact Node).
assert(Args:Ya caller(strlit "key")key/\Ya caller(strlit "klen")len/\Ya caller(strlit "level")level).
{ unfold caller,Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;auto. }
destruct Args as(Kc&Lc&Vc).
cbn[OPT_MMAP eval]in A;rewrite Nd,Kc,Lc,Vc in A;injection A as<-.
assert(D:FLOOKUP Yi(strlit "_mpt_delete_node_body")=Some(YPB,(Yh guestFn__mpt_delete_node_body,One)))by(vm_compute;reflexivity).
change(code caller=Yi)in C.
unfold lookup_code in L;rewrite C,D in L;destruct(_&&_)%bool in L;[injection L as<- <- <-|discriminate L].
lazymatch type of Inner with evaluate(_,?en)=_=>set(entry:=en)in*end.
assert(N:Ya entry(strlit "node")node)by(unfold entry,Ya;cbn[YPB set_locals locals list.ZIP list.MAP List.map];rewrite FLOOKUP_FUPDATE_LIST;reflexivity).
assert(Key:Ya entry(strlit "key")key/\Ya entry(strlit "level")level/\Ya entry(strlit "klen")len).
{ unfold entry,Ya;cbn[YPB set_locals locals list.ZIP list.MAP List.map];rewrite !FLOOKUP_FUPDATE_LIST;auto. }
destruct Key as(Ky&Lvl&Ln).
destruct(YcXL start entry finish h hp live kinds node hdr key level len rv Cstart Visit Low Table Pool In Nz Tag N Ky Lvl Ln Inner)as[(-> &P&Ready)|Push];[|right;exact Push].
lazymatch type of End with evaluate(Seq ?a ?b,?en)=(Some(panSem.Return ret),?last)=>set(done_:=en)in*;destruct(YaG a b done_ last ret eq_refl End)as(u&Release&Return)end.
assert(Cf:code done_=Yi)by(change(code finish=Yi);rewrite(evaluate_code_invariant _ _ _ _ Inner);exact C).
destruct(YcKk done_ u _ Cf Release)as(Loc&Memory&Globals).
assert(Res:Ya u(strlit "res")node)by(unfold Ya;rewrite Loc;unfold done_;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity).
destruct(YmR u _(Var Local(strlit "res"))node ret Res Return)as(-> & ->).
left;split;[reflexivity|split].
- change(path_returned_root u h node);pose proof(evaluate_invariants _ _ _ _ Release)as(Dom&_&Endian&_).
assert(Own:path_returned_root done_ h node)by(apply Y3Y;exists hp,live,kinds;exact(conj P(or_intror In))).
unfold path_returned_root,Yxa,Yx5,YzV,YzC,Ybp4,Yio;rewrite Dom,Endian,Memory,(Globals(strlit "heap_ptr")ltac:(discriminate)),(Globals(strlit "mpt_hash_scratch")ltac:(discriminate)),(Globals(strlit "mpt_key_scratch")ltac:(discriminate));exact Own.
- change(YcO u hdr).
apply(YqT done_ u hdr hdr Ready(N.le_refl _));[exact(Globals(strlit "bs")ltac:(discriminate))|exact(proj1(evaluate_invariants _ _ _ _ Release))|intros;rewrite Memory;reflexivity].
Qed.
End QaPF.
Module QaPG.
Import Base Classical.
Import words.
Import finite_map alist.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qaf QG QN QT QU QbX QJ QaX.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QQ.
Import lemmas.
Import QoR Qpt.
Import Parameters.
Import QvA QaQ QgM QaP QdH.
Import QR5.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import Q8T QRE QaM0 QaM4 QaM5 QAT QcN QAr QaPF QaPD.
Definition YcXO {F}(s:state 64 F)h hdr node:=exists key len hp live kinds,FLOOKUP(locals s)(strlit "nk")=Some(RStruct[ValWord key;ValWord len]) /\ w2n(theWord(memory s(node+n2w 40)%w))<=w2n len/\live node/\kinds node=extension_block/\YcXJ(origin:=YzH)s h hp live kinds hdr node key(n2w 0)len.
Theorem YcXP {F}(start s t:state 64 F)h node hdr:mapped start ->base_addr start=n2w sourceBase ->reached QG.entry_call start YzH s ->Ya s(strlit "m")h ->Ya s(strlit "root")node ->YL7 s h ->memory s h=Word node ->node<>n2w 0 ->theWord(memory s node)=n2w 2 ->w2n hdr<=w2n h ->YcO s hdr ->evaluate(YzH,s)=(None,t) ->(path_replacement t h/\YcO t hdr) \/YcXO s h hdr node.
Proof.
intros M B At H Old Forest Cell Nz Tag Low Table E;destruct(YcKr s h Forest)as(key&len&Pair&hp&out&dst&root&sec&live&kinds& (Ptr&Hash&Idx&Room&GLo&KLow&Above& (R&Secure) &Blocks&Graph&Valid&Paths&High) &_).
rewrite Cell in R;injection R as<-;destruct Valid as[Bad|In];[contradiction|].
assert(Pool:YdA s h hp live kinds)by(exists out,dst,sec;repeat first[assumption|split]).
destruct(YqI _ _ _ _ _ E)as(vs&pc&ls&rt&v&z&Args&Look&Run& ->).
assert(Visit:reached YzH s pc(set_locals ls(dec_clock s))).
{ eapply reached_child;[exact(reached_root _ _)|apply called_run with(rt:=rt);exists vs;split;[exact Args|split;[exact Look|eapply YB6;exact E]]]. }
change(OPT_MMAP(eval s)Y49=Some vs)in Args;unfold Y49 in Args.
cbn[OPT_MMAP eval]in Args;rewrite Old,Pair in Args;injection Args as<-.
unfold lookup_code in Look;rewrite(YN _ _(proj1 M)_ _ At),delete_wrapper_decl in Look;destruct(_&&_)%bool in Look;[injection Look as<- <- <-|discriminate Look].
lazymatch type of Run with evaluate(_,?en)=_=>set(entry:=en)in*end.
assert(N:Ya entry(strlit "node")node)by(unfold entry,Ya;cbn[YPB set_locals locals list.ZIP list.MAP List.map];rewrite FLOOKUP_FUPDATE_LIST;reflexivity).
assert(Keys:Ya entry(strlit "key")key/\Ya entry(strlit "level")(n2w 0) /\Ya entry(strlit "klen")len).
{ unfold entry,Ya;cbn[YPB set_locals locals list.ZIP list.MAP List.map];rewrite !FLOOKUP_FUPDATE_LIST;auto. }
destruct Keys as(Ky&Lv&Ln).
destruct(YcXN s entry z h hp live kinds node hdr key(n2w 0)len v(YN _ _(proj1 M)_ _ At)Visit Low Table Pool In Nz Tag N Ky Lv Ln Run)as[(-> &Ready&T)|(Fit&Push)].
- left;split;[|exact T];eapply(YcKo _ h node);[| |exact Ready];unfold Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;[exact H|reflexivity].
- assert(Kind:kinds node=extension_block)by(pose proof(proj1(Graph node In))as T;rewrite Tag in T;destruct(kinds node);first[reflexivity|discriminate T]).
right;exists key,len,hp,live,kinds;replace(len-n2w 0)%w with len in Fit by word_ring;auto 8.
Qed.
End QaPG.
Module QaPH.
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
Import QT QU QN Qbe.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QgS QgX.
Import Parameters.
Import alist.
Import QaC QJ QU QgM.
Import Parameters.
Import QaQ.
Import extra.
Import QLZ QkU Qa7.
Definition YcXQ(q parent node seg len:word 64):heap_assertion.
Proof.
refine {|cells:=fun a=>exists i w,List.In(i,w)(Yb8v parent node seg len) /\a=(q+n2w i)%w;holds:=fun m=>forall i w,List.In(i,w)(Yb8v parent node seg len) ->m(q+n2w i)%w=panSem.Word w|}.
intros m m' Same Old i w Member;rewrite Same;[apply Old;exact Member|exists i,w;auto].
Defined.
Theorem YcXR {F}(s t:state 64 F)fp sp parent node seg len:code s=Yi ->FLOOKUP(globals s)(strlit "scratch_ptr")=Some(ValWord sp) ->FLOOKUP(globals s)(strlit "frame_mem_ptr")=Some(ValWord fp) ->w2n fp<=w2n sp ->Ya s YbB parent ->Ya s(strlit "node")node ->Ya s(strlit "seg")seg ->Ya s(strlit "sl")len ->evaluate(YuC true,s)=(None,t) ->exists q,Ya t YbB q/\globals t=globals s|+ (strlit "scratch_ptr",ValWord q) /\ w2n fp<=w2n q/\w2n q+40<=w2n sp/\holds(YcXQ q parent node seg len)(memory t).
Proof.
intros C Sp Fp Range Top N S L E.
destruct(Yhn _ _ _ _ _ _ _ E)as(vs&pc&ls&sh&v&z&u& [= <-] &Look&Alloc&Fill& ->).
unfold lookup_code in Look;rewrite C,YAx in Look;destruct(_&&_)%bool;[injection Look as<- <- <-|discriminate Look].
apply(YzG(n2w 40)_ _ _)in Alloc;[|exact C|reflexivity].
destruct Alloc as(p&low&P&F0&Above&Room& -> &Mem&Gl).
change(FLOOKUP(globals s)(strlit "scratch_ptr")=Some(ValWord p))in P;rewrite Sp in P;injection P as<-.
change(FLOOKUP(globals s)(strlit "frame_mem_ptr")=Some(ValWord low))in F0;rewrite Fp in F0;injection F0 as<-.
set(q:=Yp9(n2w 40)sp)in*;specialize(Room Range);change(w2n q+40<=w2n sp)in Room.
lazymatch type of Fill with evaluate(_,?st)=_=>set(entry:=st)in*end.
assert(Q:Ya entry(strlit "fr")q)by reflexivity.
assert(Other:forall k w,k<>strlit "fr" ->Ya s k w ->Ya entry k w).
{ intros k w Ne W;unfold entry,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide _)as[Eq|];[change(strlit "fr"=k)in Eq;congruence|exact W]. }
destruct(Yb92 entry u q parent node seg len Q(Other YbB parent ltac:(discriminate)Top) (Other(strlit "node")node ltac:(discriminate)N) (Other(strlit "seg")seg ltac:(discriminate)S) (Other(strlit "sl")len ltac:(discriminate)L)Fill)as(G&New&Par&Stores).
exists q;split;[apply YcJ;[discriminate|exact New]|split;[exact(eq_trans G Gl)|split;[exact Above|split;[exact Room|]]]].
intros i w Member;change(memory u(q+n2w i)%w=panSem.Word w);rewrite Stores.
destruct Member as[Eq|[Eq|[Eq|[Eq|[Eq|[]]]]]];injection Eq as<- <-;rewrite YXF;try reflexivity;repeat constructor.
Qed.
End QaPH.
Module QaPI.
Import Base Classical.
Import words.
Import finite_map alist.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qaf QG QN QT QU QbX QJ QaX.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QQ QgS QKc.
Import lemmas.
Import QoR.
Import Parameters.
Import QoR QvA QaQ Qr9.
Import Parameters.
Import Qr9 QoR QgX QgS QgM.
Import QaX QAT QbX QY QvA QAr QRE QcN QaOV QaM0 Q8T Qai QaP8 QaPG QaKq QaKr QaKh QgV QaPH QKc.
Definition YcXS {F}(u z:state 64 F) (hp node:word 64):=exists parent q sp seg sl,Ya u YbB parent/\Ya u(strlit "seg")seg/\Ya u(strlit "sl")sl/\ FLOOKUP(globals u)(strlit "scratch_ptr")=Some(ValWord sp) /\Ya z YbB q/\ FLOOKUP(globals z)(strlit "scratch_ptr")=Some(ValWord q) /\w2n hp<=w2n q/\w2n q+40<=w2n sp/\ holds(YcXQ q parent node seg sl)(memory z) /\ (forall lvl,Ya u(strlit "level")lvl ->Ya z(strlit "level")(lvl+sl)%w).
Definition YcXT {F}(s:state 64 F)h hdr node:=exists key len hp live kinds u z child,FLOOKUP(locals s)(strlit "nk")=Some(RStruct[ValWord key;ValWord len]) /\ w2n(theWord(memory s(node+n2w 40)%w))<=w2n len/\ reached YzH s(YuC true)u/\evaluate(YuC true,u)=(None,z) /\ Ya u(strlit "node")node/\live node/\kinds node=extension_block/\ child=theWord(memory u(node+n2w 48)%w) /\Ya z(strlit "node")child/\YfX live child/\ YdA z h hp live kinds/\YcO z hdr/\ (forall k l,YeC u h hp live kinds k l ->YeC z h hp live kinds k l) /\YcXS u z hp node/\YcWI u(n2w 0)key(n2w 0)len.
Theorem YcXU {F}(start s t:state 64 F)h hdr node lower:mapped start ->base_addr start=n2w sourceBase ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->reached QG.entry_call start YzH s ->w2n hdr<=w2n h ->evaluate(YzH,s)=(None,t) ->lower<=clock t ->YcXO s h hdr node ->YcXT s h hdr node.
Proof.
intros M B Prior Saved Site Low E End(k&l&hp&live&kinds&Pair&Fit&In&Kind&u&z&At&Pool&Table&N&Cursor&Run).
pose proof(reached_trans _ _ _ _ _ _ Site At)as Reach.
pose proof(Yxt _ _ _ _ At)as Bound;rewrite E in Bound;cbn[snd]in Bound.
pose proof(YcHx start u(YuC true)lower M B Prior Saved eq_refl Reach ltac:(lia))as Arenas.
destruct(YcXE start u z h hp live kinds hdr node M Arenas Reach N Pool Table Low Run)as(Post&T&Keep).
destruct Arenas as(base&fp&sp& (Heap&Fp&Sp) &_&BoundHP&Floor&Order&_).
destruct Pool as(out&dst&sec&Hp&_&_&_&_&_&_&_&Blocks&Graph&_);rewrite Hp in Heap;injection Heap as<-.
destruct(YcHv start u true M Reach)as(parent&Top).
destruct(YcXD start u node(proj1 M)Reach N)as(_&seg&sl&S&L).
pose proof(proj1 Blocks node In)as Room;rewrite Kind in Room;cbn[Yc6]in Room.
pose proof(YcGb u z node seg sl parent sp fp(YN _ _(proj1 M)_ _ Reach)Sp Fp Order Top N S L ltac:(lia)Run)as Child.
pose proof(proj2(Graph node In))as Edge;rewrite Kind in Edge.
destruct(YcXR u z fp sp parent node seg sl(YN _ _(proj1 M)_ _ Reach)Sp Fp Order Top N S L Run)as(q&TopZ&Gz&Lo&Hi&Words).
assert(Rec:YcXS u z hp node).
{ exists parent,q,sp,seg,sl;split;[exact Top|split;[exact S|split;[exact L|split;[exact Sp|split;[exact TopZ|]]]]].
split;[rewrite Gz,FLOOKUP_UPDATE;reflexivity|split;[lia|split;[exact Hi|split;[exact Words|]]]].
intros lvl Lev;exact(YcEw u z lvl sl Lev L Run). }
exists k,l,hp,live,kinds,u,z,(theWord(memory u(node+n2w 48)%w)).
repeat first[assumption|reflexivity|split].
Qed.
Theorem YcXV {F}(start s t:state 64 F)h hdr node lower:mapped start ->base_addr start=n2w sourceBase ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->reached QG.entry_call start YzH s ->Ya s(strlit "m")h ->Ya s(strlit "root")node ->YL7 s h ->memory s h=Word node ->node<>n2w 0 ->theWord(memory s node)=n2w 2 ->w2n hdr<=w2n h ->YcO s hdr ->evaluate(YzH,s)=(None,t) ->lower<=clock t -> (path_replacement t h/\YcO t hdr) \/YcXT s h hdr node.
Proof.
intros M B Prior Saved At H R Forest Cell Nz Tag Low Table E Time.
destruct(YcXP start s t h node hdr M B At H R Forest Cell Nz Tag Low Table E)as[Done|Push];[left;exact Done|].
right;exact(YcXU start s t h hdr node lower M B Prior Saved At Low E Time Push).
Qed.
End QaPI.
Module QaPJ.
Import QaOO.
Import Base Classical.
Import words.
Import finite_map alist.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QU QbX QJ QaX.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import lemmas.
Import QoR.
Import Parameters.
Import QoR QaQ Qaa.
Import Parameters.
Import QoR QgM.
Import QaX QAT QbX QAr QaLC Qwu Q8T QaMW.
Theorem YcXW(track:bool) {F}(s t:state 64 F)hdr h n ptr len ret:code s=Yi ->path_returned_root s h n ->n<>n2w 0 ->theWord(memory s n)=n2w 1 ->Ya s(strlit "node")n ->Ya s(strlit "vptr")ptr ->Ya s(strlit "vlen")len ->w2n hdr<=w2n h ->(YkA track)s hdr ->evaluate(YQI,s)=(Some(panSem.Return ret),t) ->ret=ValWord n/\path_returned_root t h n/\(YkA track)t hdr.
Proof.
intros C Own Nz Tag Nd P L Low Table E.
destruct(YcLw s t h n ptr len ret C Own Nz Tag Nd P L E)as(R&After).
split;[exact R|split;[exact After|]].
destruct Own as(hp&out&dst&sec&live&kinds&Ptr&Hash&Key&Room&Lo&Idx&Above&Sec&Blocks&Graph& [Z|In] &_);[contradiction|].
pose proof(proj1(Graph n In))as T;rewrite Tag in T.
assert(K:kinds n=leaf_block)by(destruct(kinds n);first[reflexivity|discriminate T]).
pose proof(proj1 Blocks n In)as Fit;rewrite K in Fit;cbn[Yc6]in Fit.
specialize(Above n In);pose proof(w2n_lt hp)as Limit.
destruct(YcJ4 s t n ptr len ret C Nd P L E)as(_&G&Away).
apply((Y84 track)s t hdr hdr Table(N.le_refl _));[rewrite G;reflexivity|exact(proj1(evaluate_invariants _ _ _ _ E))|].
intros a _ Bound;apply Away;intro Eq;apply(f_equal w2n)in Eq;rewrite Yq in Eq by lia;lia.
Qed.
End QaPJ.
Module QaPK.
Import QaOO.
Import Base Classical.
Import words.
Import finite_map alist.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qaf QG QN QT QU QbX QJ QaX.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QQ.
Import lemmas.
Import Qs0 QoR.
Import Parameters.
Import QoR QaQ.
Import Parameters.
Import QoR QgM.
Import QaX QAT QbX QAr QRE QLW QaMQ Qa6H Qa6G QaMR QaOU.
Theorem YcXX(track:bool) {F}(start s t:state 64 F)h hp live kinds ek el rk rl ptr size ret hdr:mapped start ->base_addr start=n2w sourceBase ->reached QG.entry_call start Y3A s ->YdA s h hp live kinds ->YeC s h hp live kinds ek el ->YeC s h hp live kinds rk rl ->Ya s(strlit "ek")ek ->Ya s(strlit "el")el ->Ya s(strlit "rk")rk ->Ya s(strlit "rl")rl ->Ya s(strlit "vptr")ptr ->Ya s(strlit "vlen")size ->w2n hdr<=w2n h ->(YkA track)s hdr ->evaluate(Y3A,s)=(Some(panSem.Return ret),t) ->(YkA track)t hdr.
Proof.
intros M B At Pool Old Incoming Ek El Rk Rl V VL Low Table E.
destruct(Ysj _ _ _ _ _ _ _ _ _ _ At E)as(vs&pc&ls&rt&val&z&u&Args&Look&Enter&Run&_&Site&End& ->).
pose proof(YN _ _(proj1 M)_ _ At)as C;rewrite C in Look.
pose proof(YPG(strlit "common_prefix_length")eq_refl vs pc ls rt Look(set_locals ls(dec_clock s))z _ C Run)as Obs.
change(extra.OPT_MMAP(eval s)[Var Local(strlit "ek");Var Local(strlit "el");Var Local(strlit "rk");Var Local(strlit "rl")]=Some vs)in Args.
cbn[extra.OPT_MMAP eval]in Args;rewrite Ek,El,Rk,Rl in Args;injection Args as<-.
unfold lookup_code in Look;rewrite Qa6H.prefix_decl in Look;destruct(_&&_)%bool in Look;[injection Look as<- <- <-|discriminate Look].
lazymatch type of Run with evaluate(_,?st)=_=>set(en:=st)in*end.
assert(Al:Ya en(strlit "al")el/\Ya en(strlit "bl")rl)by(unfold en,Ya;cbn[set_locals locals list.ZIP list.MAP List.map];rewrite !FLOOKUP_FUPDATE_LIST;auto).
destruct(Yb1O en z el rl val C(proj1 Al)(proj2 Al)Run)as(pl& -> &B1&B2).
lazymatch type of End with evaluate(_,?st)=_=>set(after:=st)in*end.
pose proof(evaluate_invariants _ _ _ _ Run)as(D&_&BE&_).
destruct(YSo s after h hp live kinds(f_equal fst Obs)(f_equal snd Obs)D BE)as(P&K).
assert(Tz:(YkA track)after hdr).
{ apply((Y84 track)s after hdr hdr Table(N.le_refl _));[change(FLOOKUP(globals z)(strlit "bs")=FLOOKUP(globals s)(strlit "bs"));rewrite(f_equal snd Obs:globals z=globals s);reflexivity|exact D|intros a _ _;change(memory z a=memory s a);rewrite(f_equal fst Obs:memory z=memory s);reflexivity]. }
apply((YcWH track)start after u h hp live kinds ek el rk rl pl ptr size ret hdr M B Site(P Pool)(K _ _ Old)(K _ _ Incoming));try assumption.
all:unfold after,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;auto.
Qed.
End QaPK.
Module QaPL.
Import QaOO.
Import Base Classical.
Import words.
Import finite_map alist.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qaf QG QN QT QU QbX QJ QaX.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QQ.
Import lemmas.
Import Quu QoR.
Import Parameters.
Import QoR QaQ.
Import Parameters.
Import QoR QgM.
Import QaX QAT QbX QAr Q8T Q61 QaLx QRE QaMQ QaMR QB3 QaMX Qwu QaPJ QaPK.
Theorem YcXY(track:bool) {F}(start s t:state 64 F)h hp live kinds node rk rl ptr size ret hdr:mapped start ->base_addr start=n2w sourceBase ->reached QG.entry_call start(Yh guestFn__insert_into_leaf)s ->YdA s h hp live kinds ->live node ->kinds node=leaf_block ->node<>n2w 0 ->YeC s h hp live kinds rk rl ->Ya s(strlit "node")node ->Ya s(strlit "rk")rk ->Ya s(strlit "rl")rl ->Ya s(strlit "vptr")ptr ->Ya s(strlit "vlen")size ->w2n hdr<=w2n h ->(YkA track)s hdr ->evaluate(Yh guestFn__insert_into_leaf,s)=(Some(panSem.Return ret),t) ->(YkA track)t hdr.
Proof.
intros M B At Pool In Kind Nz Incoming N Rk Rl V VL Low Table E.
pose proof Pool as(out&dst&sec&_&_&_&_&_&_&_&_&_&Graph&Paths&High).
pose proof(proj1(Graph node In))as Tag;rewrite Kind in Tag.
destruct(memory s(node+n2w 32)%w)as[ek]eqn:K;destruct(memory s(node+n2w 40)%w)as[el]eqn:L.
assert(Path:Yu4(kinds node))by(left;exact Kind).
assert(Old:YeC s h hp live kinds ek el)by(split;[eapply YcKa;eassumption|exact(High node In Path ek el K L)]).
destruct(declaration_return_frame _ _ _ _ _ _ _ _ _ At E)as(v&u&A&_&At1&E1& ->).
pose proof(YxK s node 32 ek v N K A)as ->.
set(a:=set_var(strlit "ek")(ValWord ek)s)in*.
assert(Na:Ya a(strlit "node")node)by(unfold a,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact N).
destruct(declaration_return_frame _ _ _ _ _ _ _ _ _ At1 E1)as(v&z&A2&_&Site&Run& ->).
pose proof(YxK a node 40 el v Na L A2)as ->.
lazymatch type of Run with evaluate(_,?x)=_=>set(en:=x)in*end.
assert(Ls:Ya en(strlit "node")node/\Ya en(strlit "ek")ek/\Ya en(strlit "el")el/\Ya en(strlit "rk")rk/\Ya en(strlit "rl")rl/\Ya en(strlit "vptr")ptr/\Ya en(strlit "vlen")size).
{ unfold en,a,Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;auto 9. }
destruct Ls as(Nd&Ek&El&X&Y&P&Ln).
change(evaluate(Seq YQI Y3A,en)=(Some(panSem.Return ret),z))in Run.
change(reached QG.entry_call start(Seq YQI Y3A)en)in Site.
pose proof(YN _ _(proj1 M)_ _ Site)as C.
rewrite evaluate_eqn in Run;cbn[evaluate_body]in Run;rewrite fix_clock_evaluate in Run.
destruct(evaluate(YQI,en))as[[r|]mid]eqn:Probe.
- injection Run as -> <-;assert(Own:path_returned_root en h node)by(apply Y3Y;exists hp,live,kinds;exact(conj Pool(or_intror In))).
exact(proj2(proj2((YcXW track)en mid hdr h node ptr size ret C Own Nz Tag Nd P Ln Low Table Probe))).
- destruct(YcLx en mid C Probe)as(Mem&G&Loc).
pose proof(evaluate_invariants _ _ _ _ Probe)as(D&_&BE&_).
destruct(YSo en mid h hp live kinds Mem G D BE)as(PoolAfter&KeyAfter).
pose proof(reached_child _ _ _ _ _ _ Site(seq_right_run _ _ _ _ Probe))as Next.
assert(Tm:(YkA track)mid hdr).
{ apply((Y84 track)en mid hdr hdr Table(N.le_refl _));[rewrite G;reflexivity|exact D|intros addr _ _;rewrite Mem;reflexivity]. }
apply((YcXX track)start mid z h hp live kinds ek el rk rl ptr size ret hdr M B Next(PoolAfter Pool)(KeyAfter _ _ Old)(KeyAfter _ _ Incoming));try assumption.
all:unfold Ya;rewrite Loc;assumption.
Qed.
End QaPL.
Module QaPM.
Import QaOO.
Import Base Classical.
Import words.
Import finite_map alist.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qaf QG QN QT QU QbX QJ QaX.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QaZ Qk6 QQ.
Import lemmas.
Import Quu QoR.
Import Parameters.
Import QoR QaQ.
Import Parameters.
Import QoR QgX QgM.
Import QaX QAT QbX QAr Q8T QRE QR5 QgM Qa6E QSg Quu QaPL QaP3 QaMZ.
Lemma YcXZ(track:bool) {F}(start s t:state 64 F)h hp live kinds node dst x y vp vl rk rl ptr size hdr:let args:=[Var Local(strlit "node");x;y;vp;vl]in let call:=panLang.Call(Some(Some(Local,dst),None))(strlit "_insert_into_leaf")args in mapped start ->base_addr start=n2w sourceBase ->reached QG.entry_call start call s ->YdA s h hp live kinds ->live node ->kinds node=leaf_block ->node<>n2w 0 ->Ya s(strlit "node")node ->YeC s h hp live kinds rk rl ->eval s x=Some(ValWord rk) ->eval s y=Some(ValWord rl) ->eval s vp=Some(ValWord ptr) ->eval s vl=Some(ValWord size) ->w2n hdr<=w2n h ->(YkA track)s hdr ->evaluate(call,s)=(None,t) ->(YkA track)t hdr.
Proof.
intros args call M B At Pool In Kind Nz N Buf X Y V VL Low Table E.
destruct(YqI _ _ _ _ _ E)as(vs&pc&ls&rt&v&z&Args&L&Run& ->).
assert(Site:reached QG.entry_call start pc(set_locals ls(dec_clock s))).
{ eapply reached_child;[exact At|apply called_run with(rt:=rt);exists vs;split;[exact Args|split;[exact L|eapply YB6;exact E]]]. }
unfold args in Args;cbn[extra.OPT_MMAP]in Args;change(eval s(Var Local(strlit "node")))with(FLOOKUP(locals s)(strlit "node"))in Args;rewrite N in Args.
rewrite X,Y,V,VL in Args;injection Args as<-.
assert(D:FLOOKUP Yi(strlit "_insert_into_leaf")=Some(List.map(fun k=>(strlit k,One))["node";"rk";"rl";"vptr";"vlen"],(Yh guestFn__insert_into_leaf,One)))by(vm_compute;reflexivity).
unfold lookup_code in L;rewrite(YN _ _(proj1 M)_ _ At),D in L;destruct(_&&_)%bool eqn:Sh in L;[injection L as<- <- <-|discriminate L].
lazymatch type of Run with evaluate(_,?st)=_=>set(en:=st)in*end.
assert(Params:Ya en(strlit "node")node/\Ya en(strlit "rk")rk/\Ya en(strlit "rl")rl/\Ya en(strlit "vptr")ptr/\Ya en(strlit "vlen")size).
{ unfold en,Ya;cbn[set_locals locals list.ZIP list.MAP List.map];rewrite !FLOOKUP_FUPDATE_LIST;auto. }
destruct Params as(Nd&K&Ln&P&Sz).
exact((YcXY track)start en z h hp live kinds node rk rl ptr size v hdr M B Site Pool In Kind Nz Buf Nd K Ln P Sz Low Table Run).
Qed.
Theorem YcXa(track:bool) {F}(start s t:state 64 F)h hp live kinds node key len level ptr size hdr:mapped start ->base_addr start=n2w sourceBase ->reached QG.entry_call start Yqt s ->YdA s h hp live kinds ->live node ->kinds node=leaf_block ->node<>n2w 0 ->Ya s(strlit "node")node ->YeC s h hp live kinds(key+level)%w(len-level)%w ->Yk0 s key len level ptr size ->w2n hdr<=w2n h ->(YkA track)s hdr ->evaluate(Yqt,s)=(None,t) ->(YkA track)t hdr.
Proof.
intros M B At Pool In Kind Nz N Buf(Ky&Ln&Le&V&VL)Low Table E;pose proof Pool as(out&dst&sec&_&_&_&_&_&_&_&_&_&Graph&_);pose proof(proj1(Graph node In))as Tag;rewrite Kind in Tag;change(theWord(memory s node)=n2w 1)in Tag;pose proof(YN _ _(proj1 M)_ _ At)as C.
pose proof(branch_guard s _ node(n2w 0)N)as G;destruct(bool_decide(node=n2w 0))eqn:Eq;[apply bool_decide_spec in Eq;contradiction|].
let p:=eval hnf in Yqt in lazymatch p with If ?g ?yes ?no=>change(evaluate(If g yes no,s)=(None,t))in E;pose proof(reached_child _ _ _ _ _ _ At(branch_run g yes no s _ G))as AtK end.
rewrite(Ynk _ _ _ _ G)in E;destruct(YwI _ _ _ _ _ _ _ _ AtK E)as(val&z&Read&Inner&Run& ->).
assert(Cell:memory s(node+n2w 0)%w=Word(n2w 1)).
{ rewrite(proj1 WORD_ADD_0),<-Tag;destruct(memory s node);reflexivity. }
pose proof(YxK s node 0(n2w 1)val N Cell Read)as ->.
lazymatch type of Run with evaluate(_,?st)=_=>set(en:=st)in*end.
destruct(Ya5 _ _ _ _ Run)as(x&Reject&Rest).
assert(K:Ya en(strlit "k")(n2w 1))by reflexivity.
destruct(YcHD en x(n2w 1)C K Reject)as(_& ->).
pose proof(reached_child _ _ _ _ _ _ Inner(seq_right_run _ _ _ _ Reject))as AtSeq.
destruct(Ya5 _ _ _ _ Rest)as(u&W&Choice).
pose proof(reached_child _ _ _ _ _ _ AtSeq(seq_right_run _ _ _ _ W))as AtIf.
assert(Ne:Ya en(strlit "node")node)by(unfold en,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact N).
assert(Own:path_returned_root en h node)by(apply Y3Y;exists hp,live,kinds;exact(conj Pool(or_intror In))).
pose proof((YcX4 track)en u hdr h node C Own Nz Ne Low Table W)as Tu.
destruct(YcLz en u h hp live kinds node C Pool In Ne W)as(Post&Loc&KeepBuf).
assert(Nu:Ya u(strlit "node")node)by(unfold Ya;rewrite Loc;exact Ne).
assert(Ku:Ya u(strlit "k")(n2w 1))by(unfold Ya;rewrite Loc;exact K).
pose proof(branch_guard u _(n2w 1)(n2w 1)Ku)as Test;rewrite(Yrw _ _ _ _ Test)in Choice.
pose proof(reached_child _ _ _ _ _ _ AtIf(branch_run _ _ _ u _ Test))as Call.
assert(Args:Yk0 u key len level ptr size).
{ unfold Yk0,Ya;rewrite Loc;unfold en;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;auto. }
destruct Args as(Uk&Ul&Ue&Uv&Uvl).
assert(X:eval u(Op asm.Add[Var Local(strlit "key");Var Local(strlit "level")])=Some(ValWord(key+level)%w))by(cbn[eval extra.OPT_MMAP];rewrite Uk,Ue;cbn;rewrite(proj1 WORD_ADD_0);reflexivity).
assert(Y:eval u(Op asm.Sub[Var Local(strlit "klen");Var Local(strlit "level")])=Some(ValWord(len-level)%w))by(cbn[eval extra.OPT_MMAP];rewrite Ul,Ue;reflexivity).
exact((YcXZ track)start u z h hp live kinds node(strlit "r")_ _ _ _ _ _ ptr size hdr M B Call Post In Kind Nz Nu(KeepBuf _ _ Buf)X Y Uv Uvl Low Tu Choice).
Qed.
Definition YcXb {F} := @YcXa true F.
End QaPM.
Module QaPN.
Import Base Classical.
Import words.
Import finite_map alist.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qaf QG QN QT QU QbX QJ QaX.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QaZ QaC Qk6 QQ.
Import lemmas.
Import QoR.
Import Parameters.
Import QoR QaQ.
Import Parameters.
Import QoR QaC QgM.
Import QaX QAT QbX QAr QRE QgM QaMZ Qns Qnm QdH QoM QbC QaPM QcN QaOq.
Theorem YcXc {F}(start s t:state 64 F)h hp live kinds node key len level ptr size hdr:mapped start ->base_addr start=n2w sourceBase ->reached QG.entry_call start Ydi s ->Ya s(strlit "node")node ->Ya s(strlit "slot")(n2w 0) ->YdA s h hp live kinds ->live node ->kinds node=leaf_block ->node<>n2w 0 ->YeC s h hp live kinds(key+level)%w(len-level)%w ->Yk0 s key len level ptr size ->w2n hdr<=w2n h ->YcO s hdr ->evaluate(Ydi,s)=(None,t) ->YcWo t hdr.
Proof.
intros M B At N Sl Pool In Kind Nz Buf(K&L&Lv&V&VL)Low Table E.
unfold Ydi,outer_step in At,E;cbn[first_loop Yh guestFn__mpt_insert_node body]in At,E.
do 4(let v:=fresh "v" in let u:=fresh "u" in let Next:=fresh "Next" in let Body:=fresh "Body" in destruct(YwI _ _ _ _ _ _ _ _ At E)as(v&u&_&Next&Body& ->);clear At E;rename Next into At;rename Body into E).
destruct(Ya5 _ _ _ _ E)as(mid&Reset&Rest);destruct(Ya5 _ _ _ _ Rest)as(last&Choice&Tail).
pose proof(reached_child _ _ _ _ _ _ At(seq_right_run _ _ _ _ Reset))as SeqSite.
pose proof(reached_child _ _ _ _ _ _ SeqSite(seq_left_run _ _ _))as ChoSite.
destruct(Yc5 _ _ _ _ Reset)as(vr& [= <-] & ->).
lazymatch type of Choice with evaluate(_,?entry)=_=>set(en:=entry)in*end.
assert(Params:Ya en(strlit "node")node/\Ya en(strlit "slot")(n2w 0) /\Yk0 en key len level ptr size).
{ unfold en,Yk0,Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;auto 8. }
destruct Params as(Nd&Slot&Keys).
pose proof(YcXb start en last h hp live kinds node key len level ptr size hdr M B ChoSite Pool In Kind Nz Nd Buf Keys Low Table Choice)as Tab.
destruct(YcM1 start en last h hp live kinds node key len level ptr size M B ChoSite Pool In Kind Nz Nd Buf Keys Choice)as(r&R&Ready&Keep).
pose proof(evaluate_code_invariant _ _ _ _ Choice)as Code.
destruct(YcWp last _ hdr r ltac:(rewrite Code;exact(YN _ _(proj1 M)_ _ ChoSite)) (Keep(strlit "slot") (n2w 0)ltac:(discriminate)ltac:(discriminate)Slot)R Tab(Keep(strlit "go") (n2w 0)ltac:(discriminate)ltac:(discriminate)eq_refl)Tail)as(root&Res&Post&Off).
exists root;split;[repeat apply YcJ;try discriminate;exact Res|split;[exact Post|unfold inactive in*;repeat apply YcJ;try discriminate;exact Off]].
Qed.
End QaPN.
Module QaPO.
Import Base Classical.
Import words.
Import finite_map alist.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QG QN QT QU QbX QJ QaX.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QQ.
Import lemmas.
Import Qd0 QoR Qjb.
Import Parameters.
Import QoR QaQ.
Import Parameters.
Import QoR QgM.
Import QaX QAT QbX QAr QRE QgM QaMZ Qns QdH QoM Qa6Q Qd0 Qa1 Qgh QaPN QaOq QcN.
Lemma YcXd {F}(start s t:state 64 F)h hp live kinds node key len level ptr size hdr:mapped start ->base_addr start=n2w sourceBase ->reached QG.entry_call start(While Yd1 Ydi)s ->Ya s(strlit "node")node ->Ya s(strlit "slot")(n2w 0) ->Ya s(strlit "go")(n2w 1) ->YdA s h hp live kinds ->live node ->kinds node=leaf_block ->node<>n2w 0 ->YeC s h hp live kinds(key+level)%w(len-level)%w ->Yk0 s key len level ptr size ->w2n hdr<=w2n h ->YcO s hdr ->evaluate(While Yd1 Ydi,s)=(None,t) ->YcWo t hdr.
Proof.
intros M B At Nd Slot Go Pool In Kind Nz Buf Keys Low Table E;assert(G:eval s Yd1=Some(ValWord(n2w 1)))by(cbn[Yd1 Yvt eval];rewrite Go;reflexivity).
rewrite evaluate_eqn in E;cbn[evaluate_body]in E;rewrite G in E;cbn[bool_decide]in E.
destruct(clock s=?0)eqn:C;[discriminate E|apply N.eqb_neq in C];rewrite fix_clock_evaluate in E.
destruct(evaluate(Ydi,dec_clock s))as[[o|]u]eqn:Row.
- pose proof(YfU Ydi eq_refl _ _ _ Row)as Q;destruct o;try contradiction;discriminate E.
- assert(Site:reached QG.entry_call start Ydi(dec_clock s))by(eapply reached_child;[exact At|eapply while_body_run;[exact G|discriminate|exact C]]).
destruct(YcXc start(dec_clock s)u h hp live kinds node key len level ptr size hdr M B Site Nd Slot Pool In Kind Nz Buf Keys Low Table Row)as(r&R&Ready&Off).
assert(Stop:eval u Yd1=Some(ValWord(n2w 0)))by(unfold inactive,Ya in Off;cbn[Yd1 Yvt eval];rewrite Off;reflexivity).
rewrite evaluate_eqn in E;cbn[evaluate_body]in E;rewrite Stop in E;injection E as<-;exists r;auto.
Qed.
Theorem YcXe {F}(start s t:state 64 F)h hp live kinds node key len level ptr size ret hdr:mapped start ->base_addr start=n2w sourceBase ->reached QG.entry_call start(Yh guestFn__mpt_insert_node)s ->Ya s(strlit "node")node ->YdA s h hp live kinds ->live node ->kinds node=leaf_block ->node<>n2w 0 ->YeC s h hp live kinds(key+level)%w(len-level)%w ->Yk0 s key len level ptr size ->w2n hdr<=w2n h ->YcO s hdr ->evaluate(Yh guestFn__mpt_insert_node,s)=(Some(panSem.Return ret),t) ->YcO t hdr.
Proof.
intros M B At Nd Pool In Kind Nz Buf Keys Low Table Run;rewrite insertion_prologue_checked in Run,At;unfold Yb2B,Yb2A in Run,At.
do 3(lazymatch type of Run with evaluate(Dec ?k _ ?e ?q,?en)=_=>let fin:=fresh "after" in destruct(returned_decl _ _ _ _ _ _ _ Run)as(v&fin&Read&BodyRun& ->);injection Read as<-;pose proof(reached_child _ _ _ _ _ _ At(dec_run k One e q en _ eq_refl eq_refl))as Next;clear Run At;rename BodyRun into Run;rename Next into At end).
lazymatch type of Run with evaluate(_,?st)=_=>set(entry:=st)in*end.
unfold Yb29 in Run;rewrite evaluate_eqn in Run;cbn[evaluate_body]in Run;rewrite fix_clock_evaluate in Run.
destruct(evaluate(While Yd1 Ydi,entry))as[[o|]u]eqn:Loop.
- injection Run as ->_;exact(False_rect _(YfU(While Yd1 Ydi)eq_refl _ _ _ Loop)).
- pose proof(reached_child _ _ _ _ _ _ At(seq_left_run _ _ _))as Site.
assert(N:Ya entry(strlit "node")node)by(unfold entry,Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;exact Nd).
assert(Args:Yk0 entry key len level ptr size)by(unfold entry,Yk0,Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;exact Keys).
destruct(YcXd start entry u h hp live kinds node key len level ptr size hdr M B Site N ltac:(reflexivity)ltac:(reflexivity)Pool In Kind Nz Buf Args Low Table Loop)as(r&R&Ready&Off).
destruct(YmR u _(Var Local(strlit "result"))r ret R Run)as(-> & ->);exact Ready.
Qed.
End QaPO.
Module QaPP.
Import Base Classical.
Import words.
Import finite_map alist.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qaf QG QN QT QU QbX QJ QaX.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QQ.
Import lemmas.
Import QoR.
Import Parameters.
Import QoR QaQ.
Import Parameters.
Import QoR QgM.
Import QaX QAT QbX QAr QRE QaMZ QR5 QgM QdH QaL8 QaM5 QaM0 QaPO QcN.
Theorem YcXf {F}(start s t:state 64 F)h node hdr:mapped start ->base_addr start=n2w sourceBase ->reached QG.entry_call start Ys5 s ->Ya s(strlit "m")h ->Ya s(strlit "root")node ->YL7 s h ->memory s h=Word node ->node<>n2w 0 ->theWord(memory s node)=n2w 1 ->w2n hdr<=w2n h ->YcO s hdr ->evaluate(Ys5,s)=(None,t) ->YcO t hdr.
Proof.
intros M B At H Old Own Cell Nz Tag Floor Table E;destruct(YqI _ _ _ _ _ E)as(vs&pc&ls&rt&v&z&Args&Look&Run& ->).
assert(Visit:reached QG.entry_call start pc(set_locals ls(dec_clock s))).
{ eapply reached_child;[exact At|apply called_run with(rt:=rt);exists vs;split;[exact Args|split;[exact Look|eapply YB6;exact E]]]. }
assert(D:FLOOKUP Yi(strlit "_mpt_insert_node")=Some([(strlit "node",One);(strlit "key",One);(strlit "klen",One);(strlit "level",One);(strlit "vptr",One);(strlit "vlen",One)],(Yh guestFn__mpt_insert_node,One)))by(vm_compute;reflexivity).
destruct(YcKr s h Own)as(key&len&Pair&hp&out&dst&root&sec&live&kinds&Layout&Data&Upper).
destruct Layout as(Ptr&Hash&Idx&Room&Low&KLow&Above& (Root&Secure) &Blocks&Graph&Valid&Paths&High).
rewrite Cell in Root;injection Root as<-;destruct Valid as[Bad|In];[contradiction|].
assert(Kind:kinds node=leaf_block)by(pose proof(proj1(Graph node In))as T;rewrite Tag in T;destruct(kinds node);first[reflexivity|discriminate T]).
assert(Pool:YdA s h hp live kinds)by(exists out,dst,sec;repeat first[assumption|split]).
assert(Buf:YeC s h hp live kinds key len)by(exact(conj Data Upper)).
change(OPT_MMAP(eval s)[Var Local(strlit "root");RField 0(Var Local(strlit "nk"));RField 1(Var Local(strlit "nk"));panLang.Const(n2w 0);Var Local(strlit "vptr");Var Local(strlit "vlen")]=Some vs)in Args.
cbn[OPT_MMAP eval]in Args;rewrite Old,Pair in Args.
destruct(FLOOKUP(locals s)(strlit "vptr"))as[p|],(FLOOKUP(locals s)(strlit "vlen"))as[l|];try discriminate Args;injection Args as<-.
unfold lookup_code in Look;rewrite(YN _ _(proj1 M)_ _ At),D in Look;destruct(_&&_)%bool eqn:Sh in Look;[injection Look as<- <- <-|discriminate Look].
lazymatch type of Run with evaluate(_,?en)=_=>set(entry:=en)in*end.
apply Bool.andb_true_iff in Sh as[_ Shapes];apply bool_decide_spec in Shapes;cbn[List.map]in Shapes.
repeat match goal with H:list.LIST_REL _(_::_)_|- _=>inversion H;subst;clear H|H:list.LIST_REL _[]_|- _=>inversion H;subst;clear H end.
repeat match goal with H:snd _=shape_of _|- _=>cbn[snd]in H end.
destruct(YfI p ltac:(congruence))as(ptr& ->);destruct(YfI l ltac:(congruence))as(size& ->).
assert(N:Ya entry(strlit "node")node)by(unfold entry,Ya;cbn[set_locals locals list.ZIP list.MAP List.map];rewrite FLOOKUP_FUPDATE_LIST;reflexivity).
assert(Keys:Yk0 entry key len(n2w 0)ptr size)by(unfold entry,Yk0,Ya;cbn[set_locals locals list.ZIP list.MAP List.map];rewrite !FLOOKUP_FUPDATE_LIST;auto).
assert(Buf0:YeC entry h hp live kinds(key+n2w 0)%w(len-n2w 0)%w)by(rewrite(proj1 WORD_ADD_0);replace(len-n2w 0)%w with len by word_ring;exact Buf).
exact(YcXe start entry z h hp live kinds node key len(n2w 0)ptr size v hdr M B Visit N Pool In Kind Nz Buf0 Keys Floor Table Run).
Qed.
End QaPP.
Module QaPQ.
Import Base Classical.
Import words.
Import finite_map alist.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QG QN QT QU QbX QJ QaX.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QQ.
Import lemmas.
Import QoR.
Import Parameters.
Import QoR QvA QaQ QaS.
Import Parameters.
Import QoR QgM.
Import QaX QAT QbX.
Import QaM QaOu QcN QaS QaMC QvA QaL8 QaMS QAr QaM5 QaMc QaM0 Q8T QZr QaP4 QaOz QaMV QaP5 QaPI QaPP Qai.
Definition YcXg {F}(start:state 64 F)h hdr lower:=forall del s t old,let p:=if del:bool then YzH else Ys5 in reached QG.entry_call start p s ->Ya s(strlit "m")h ->Ya s(strlit "root")old ->old<>n2w 0 ->memory s h=Word old ->YL7 s h -> ((theWord(memory s old)=n2w 2/\(del=false \/YcXT s h hdr old)) \/theWord(memory s old)=n2w 3) ->YaJ(w2n hdr)(globals s) ->YcO s hdr ->evaluate(p,s)=(None,t) ->lower<=clock t ->path_replacement t h/\YcO t hdr.
Theorem YcXh {F}(start s t:state 64 F)h hdr old lower:mapped start ->base_addr start=n2w sourceBase ->w2n hdr<=w2n h ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->YcXg start h hdr lower ->reached QG.entry_call start YxP s ->Ya s(strlit "m")h ->Ya s(strlit "root")old ->memory s h=Word old ->YL7 s h ->YaJ(w2n hdr)(globals s) ->YcO s hdr ->evaluate(YxP,s)=(None,t) ->lower<=clock t ->path_replacement t h/\YcO t hdr.
Proof.
intros M B Low Prior Saved Remaining Site H Root Cell Forest Floor Table E Time.
destruct(decide(old=n2w 0))as[->|Nz].
{ split;[exact(YcLA start s t h M B Site H Root Forest E)|].
destruct(YcWx start s t hdr M B Site Root Floor Table E)as(r&R&T);exact T. }
assert(Cases:forall del,reached QG.entry_call start(if del:bool then YzH else Ys5)s ->evaluate((if del then YzH else Ys5),s)=(None,t) ->path_replacement t h/\YcO t hdr).
{ intros del At Run;destruct(decide(theWord(memory s old)=n2w 1))as[Leaf|Other].
- destruct del;split.
+exact(YcLk start s t h old M B At H Root Forest Cell Nz Leaf Run).
+exact(YcXA start s t h old hdr M B At H Root Forest Cell Nz Leaf Low Table Run).
+exact(YcM5 start s t h old M B At H Root Forest Cell Nz Leaf Run).
+exact(YcXf start s t h old hdr M B At H Root Forest Cell Nz Leaf Low Table Run).
- assert(Internal:theWord(memory s old)=n2w 2 \/theWord(memory s old)=n2w 3).
{ assert(NH:theWord(memory s old)<>n2w 0)by(destruct del;[exact(YcLv start s t old M B At Root Nz Run)|exact(YcLu start s t old M B At Root Nz Run)]).
destruct(YcKr s h Forest)as(key&len&_&hp&out&dst&root&sec&live&kinds& (_&_&_&_&_&_&_& (R&_) &_&Tags&Valid&_) &_).
rewrite Cell in R;injection R as<-;destruct Valid as[Zero|In];[contradiction|].
pose proof(proj1(Tags old In))as K;destruct(kinds old);[exfalso;apply NH|exfalso;apply Other|left|right];exact K. }
destruct Internal as[Ext|Br].
+destruct del.
*destruct(YcXV start s t h hdr old lower M B Prior Saved At H Root Forest Cell Nz Ext Low Table Run Time)as[Done|Push];[exact Done|].
exact(Remaining true s t old At H Root Nz Cell Forest(or_introl(conj Ext(or_intror Push)))Floor Table Run Time).
*exact(Remaining false s t old At H Root Nz Cell Forest(or_introl(conj Ext(or_introl eq_refl)))Floor Table Run Time).
+exact(Remaining del s t old At H Root Nz Cell Forest(or_intror Br)Floor Table Run Time). }
let g:=eval hnf in YxP in lazymatch g with If ?guard _ _=>change(evaluate(If guard YzH Ys5,s)=(None,t))in E end.
rewrite evaluate_eqn in E;cbn[evaluate_body]in E.
lazymatch type of E with context[eval s ?g]=>set(guard:=g)in*end.
destruct(eval s guard)as[[[w]| |]|]eqn:G;try discriminate E.
assert(Parent:reached QG.entry_call start(If guard YzH Ys5)s)by(exact Site).
pose proof(reached_child _ _ _ _ _ _ Parent(branch_run guard YzH Ys5 s w G))as At.
destruct(negb _)eqn:Side;[exact(Cases true At E)|exact(Cases false At E)].
Qed.
End QaPQ.
Module QaPR.
Import Base Classical.
Import words.
Import finite_map alist.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QG QN QT QU QbX QJ QaX.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QQ.
Import lemmas.
Import QoR.
Import Parameters.
Import QoR QvA QMe QaQ QaS QKX.
Import Parameters.
Import QoR QgM.
Import QaX QAT QbX QvA.
Import Qa1 QaB QaM QZr QAr QWU QaM0.
Import QaOy QaOx QaOt QaOo QcN QaS QaOz QaPQ Qai.
Theorem YcXi {F}(start s t:state 64 F)h hdr ret lower:mapped start ->base_addr start=n2w sourceBase ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->reached QG.entry_call start setter_body s ->Ya s(strlit "m")h ->Y98 s h ->w2n hdr<=w2n h ->YcX0 s ->YcO s hdr ->YcXg start h hdr lower ->evaluate(setter_body,s)=(Some(panSem.Return ret),t) ->lower<=clock t ->YcO t hdr/\Y98 t h.
Proof.
intros M B Prior Saved At H Own Below Order Table Writes E Time;destruct(YcIr _ _ _ _ _ _ _ _ E)as(en&last&Edge&Tail& ->).
pose proof(YcKi start s en h M B At H Own Edge)as(Hm&Data).
destruct(YcFV start s M B At)as(hp&n&P&Cap&_).
assert(Credit:YaJ(w2n hdr)(globals s)).
{ destruct Own as(p&out&dst&root&sec&live&kinds&Ptr&_&_&Room&_);rewrite P in Ptr;injection Ptr as<-;exists hp;split;[exact P|lia]. }
pose proof(YcX2 start s en h hdr M B At H Order Credit Table Edge)as T.
pose proof(YcWw start s en h hdr M B At H Credit Edge)as Floor.
pose proof(reached_child _ _ _ _ _ _ At Edge)as RootSite.
destruct(returned_decl _ _ _ _ _ _ _ Tail)as(v&end_&Read&Rest& ->).
destruct(YDA _ _ _ _ _ _ _ _ _ RootSite Tail)as(v2&z&Read2&_&Parent&_).
rewrite Read in Read2;injection Read2 as<-.
destruct(YcGL en v Read)as(handle&old&Handle&Cell& ->).
unfold Ya in Handle;rewrite Hm in Handle;injection Handle as<-.
lazymatch type of Rest with evaluate(Seq ?p ?q,?st)=_=>destruct(YaG p q st end_ ret eq_refl Rest)as(before&Step&Store)end.
pose proof(reached_child _ _ _ _ _ _ Parent(seq_left_run _ _ _))as Site.
assert(Data':YL7(set_var(strlit "root")(ValWord old)en)h).
{ destruct Data as(hpv&out&dst&root&sec&live&kinds&key&len&Graph&Pair&More).
exists hpv,out,dst,root,sec,live,kinds,key,len;split;[exact Graph|split;[|exact More]].
cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact Pair. }
assert(HH:Ya(set_var(strlit "root")(ValWord old)en)(strlit "m")h)by(unfold Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact Hm).
assert(RR:Ya(set_var(strlit "root")(ValWord old)en)(strlit "root")old)by reflexivity.
assert(Bound:lower<=clock before).
{ pose proof(evaluate_clock _ _ _ _ Store)as After;change(lower<=clock end_)in Time;lia. }
destruct(YcXh start _ before h hdr old lower M B Below Prior Saved Writes Site HH RR Cell Data' Floor T Step Bound)as(Ready&Keep).
split;[|exact(path_store_result before end_ h ret Ready Store)].
destruct Ready as(r&Hafter&Rafter&_);exact(YcWm before end_ hdr h r ret Hafter Rafter Below Keep Store).
Qed.
End QaPR.
Module QaPS.
Import Base Classical.
Import words.
Import finite_map alist.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qaf QG QN QT QU QbX QJ QaX.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QaZ QaN QQ.
Import lemmas.
Import QoR.
Import Parameters.
Import QoR QvA QaQ.
Import Parameters.
Import QoR QaN QgM.
Import QaX QAT QbX QvA Quz QaL3 QaOn QaOm QcN Qah QG Qaw QaKu.
Import SourceSemantics.
Local Opaque guestAst Yi evaluate.
Import Qdi QaA Qa6P Qak QaOx QaOl QWU QaL5 QaZ QbC.
Local Opaque guestAst Yi evaluate.
Import QaPR QaPQ Qai QaP0.
Theorem YcXj input ctxt s0 k row t hdr h i lower:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in YC QG.entry_call start lower ->YB QG.entry_call start lower ->YcXg start h hdr lower ->reached QG.entry_call start YhA row ->Ya row(strlit "m")h ->Ya row(strlit "i")i ->w2n hdr<=w2n h ->Y98 row h ->YcO row hdr ->evaluate(YhA,row)=(None,t) ->lower<=clock t ->Y98 t h/\YcO t hdr/\Ya t(strlit "m")h.
Proof.
intros D start Prior Saved Writes Seen Hr Ix Low Graph Tr Run Time.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YQ guestAst _ s0 D)]).
pose proof(Yaa _ _ _ D)as Base.
assert(EndH:Ya t(strlit "m")h)by(unfold Ya;rewrite(Ybg(strlit "m")YhA eq_refl _ _ _ Run Logic.I);exact Hr).
destruct(YcIg _ _ _ _ _ _ _ Run)as(st&last&Bind&Tail& ->).
destruct(Ya5 _ _ _ _ Tail)as(done_&Step&Inc).
assert(Path:follows_route[binding_tail;seq_first]YhA row indexed_set_call st).
{ do 2 eexists;split;[reflexivity|split;[exact Bind|]];do 2 eexists;split;[reflexivity|split;[apply seq_left_run|split;reflexivity]]. }
pose proof(YcIE _ _ _ _ _ _ _ Seen Path)as At.
pose proof(YcWj input ctxt s0 k row st hdr i D Seen Ix Tr Path)as T.
pose proof(YcX1 input ctxt s0 k row st i D Seen Ix Path)as Order.
destruct(YcWi start row st h i M Base Seen Hr Ix Graph Path)as(H&Owned).
destruct(YbP _ _ _ _ _ Step Logic.I)as(vs&pc&ls&rt&v&mid&Args&Look&Call&_&EndState).
pose proof(YN _ _(proj1 M)_ _ At)as C.
pose proof(Yal _ _ _ _ _ _ _ _ _ C Yb27 Look)as ->.
assert(Enter:QJ.entry_call st(strlit "mpt_set")YcIa setter_body ls rt)by(exists vs;split;[exact Args|split;[exact Look|eapply YkD;exact Step]]).
assert(Visit:reached QG.entry_call start setter_body(set_locals ls(dec_clock st)))by(eapply reached_child;[exact At|eapply called_run;exact Enter]).
pose proof(YcWk st h(strlit "m")_ _ _ _ ls rt C H Enter)as Hin.
subst done_;destruct(Yc5 _ _ _ _ Inc)as(val&_& ->).
destruct(YcXi start _ mid h hdr v lower M Base Prior Saved Visit Hin Owned Low Order T Writes Call Time)as(Keep&Next).
exact(conj Next(conj Keep EndH)).
Qed.
End QaPS.
Module QaPT.
Import Base Classical.
Import words.
Import finite_map alist.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QG QN QT QU QbX QJ QaX.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import lemmas.
Import Qd0 QoR.
Import Parameters.
Import QoR QaQ.
Import Parameters.
Import QoR QgM.
Import QaX QAT QbX QY Quz QaL3.
Import SourceSemantics.
Local Opaque guestAst Yi evaluate.
Import Qd0 QaP1 QaPS QaPQ Qai.
Theorem YcXk input ctxt s0 k head t hdr h lower:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in YC QG.entry_call start lower ->YB QG.entry_call start lower ->YcXg start h hdr lower ->w2n hdr<=w2n h ->reached QG.entry_call start YtR head ->YcX3 head hdr h ->evaluate(YtR,head)=(None,t) ->lower<=clock t ->YcX3 t hdr h.
Proof.
intros D start Prior Saved Writes Low Site Initial Run Time.
assert(All:forall n s,clock s=n ->reached YtR head YtR s ->YcX3 s hdr h ->evaluate(YtR,s)=(None,t) ->YcX3 t hdr h).
{ induction n as[n IH]using(well_founded_induction N.lt_wf_0);intros s<- Path Inv E.
change(evaluate(While(Cmp asm.Lower(Var Local(strlit "i"))(Var Local(strlit "n")))YhA,s)=(None,t))in E.
rewrite evaluate_eqn in E;cbn[evaluate_body]in E.
destruct(eval s(Cmp asm.Lower(Var Local(strlit "i"))(Var Local(strlit "n"))))as[[[w]| |]|]eqn:G;try discriminate E.
destruct(negb _)eqn:On in E;[|injection E as<-;exact Inv].
destruct(clock s=?0)eqn:Tick in E;[discriminate|apply N.eqb_neq in Tick].
assert(Nz:w<>n2w 0)by(intro Eq;subst w;discriminate On).
assert(Row:reached YtR head YhA(dec_clock s))by(eapply reached_child;[exact Path|eapply while_body_run;[exact G|exact Nz|exact Tick]]).
rewrite fix_clock_evaluate in E;destruct(evaluate(YhA,dec_clock s))as[[r|]u]eqn:B in E.
- pose proof(YfU YhA eq_refl _ _ _ B)as Ord;destruct r;try discriminate;contradiction.
- assert(Ix:exists i,Ya s(strlit "i")i).
{ cbn[eval]in G;destruct(FLOOKUP(locals s)(strlit "i"))as[[[i]| |]|]eqn:I;try discriminate G;exists i;exact I. }
destruct Ix as(i&Iv).
destruct Inv as(Graph&T&Hm).
pose proof(evaluate_clock _ _ _ _ E)as RowEnd.
pose proof(YcXj input ctxt s0 k(dec_clock s)u hdr h i lower D Prior Saved Writes(reached_trans _ _ _ _ _ _ Site Row)Hm Iv Low Graph T B ltac:(lia))as Kept.
pose proof(evaluate_clock _ _ _ _ B)as Drop;change(clock u<=clock s-1)in Drop.
refine(IH(clock u)ltac:(lia)u eq_refl _ Kept E).
exact(reached_child _ _ _ _ _ _ Path(while_next_run _ _ _ _ _ _ G Nz Tick B(or_introl eq_refl))). }
exact(All _ head eq_refl(reached_root _ _)Initial Run).
Qed.
End QaPT.
Module QaPU.
Import Base Classical.
Import words.
Import finite_map alist.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QU QbX QJ QaX.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import lemmas.
Import QaZ QgS QLZ QaC QbC QU.
Lemma YcXl {F} ext(s t:state 64 F):evaluate(YuC ext,s)=(None,t) ->Ya t(strlit "go")(n2w 1).
Proof.
intros E;destruct(Yhn _ _ _ _ _ _ _ E)as(vs&pc&ls&rt&v&z&u&_&_&_&Run& ->).
apply YcJ;[destruct ext;discriminate|].
destruct ext;cbv[Yb8t Yb96]in Run;repeat(let mid:=fresh "mid" in let Tail:=fresh "Tail" in destruct(Ya5 _ _ _ _ Run)as(mid&_&Tail);clear Run;rename Tail into Run).
all:destruct(Yc5 _ _ _ _ Run)as(value& [= <-] & ->);unfold Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity.
Qed.
End QaPU.
Module QaPV.
Import Base Classical.
Import words.
Import finite_map alist.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ Qaf Qav QcT QaH QG.
Open Scope N_scope.
Import asm.
Import panLang.
Import Qaf QiB QaW QbX QaM QbW QaX QY.
Lemma scoped_sole_parent {F} origin mark parent(start initial s:state 64 F)q:Yq5 mark parent ->code start=Yi ->reached QG.entry_call start origin initial ->excludes_site(Yiw mark(YjT mark))(fun _=>true)origin=true ->mark origin=false ->reached origin initial q s ->mark q=true ->exists x,reached origin initial parent x/\child_run parent x q s.
Proof.
intros((D&P) &Only&_&_)C Begin Good Off At M.
destruct(Ygm mark _ _ D P origin initial s q(YN _ _ C _ _ Begin)Good Off At M)as(p&x&R&Edge& [Matched|(f&args&ls&rt&Bad&_)]);[|discriminate Bad].
pose proof(Yc7 _ _ _ _ _ C(reached_trans _ _ _ _ _ _ Begin R)Matched)as Member.
rewrite Only in Member;destruct Member as[<-|[]];exists x;auto.
Qed.
Fixpoint scoped_route_check origin ds mark:=match ds with[]=>true|_::tail=>let m:=YLk tail mark in negb(m origin) &&excludes_site(Yiw m(YjT m))(fun _=>true)origin&&scoped_route_check origin tail mark end.
End QaPV.
Module QaPW.
Import Base Classical.
Import words.
Import finite_map alist.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QT QJ QaH.
Open Scope N_scope.
Import asm.
Import panLang.
Import QiB QbX QaM QaX QaC.
Definition YcXm:=List.map strlit["k";"seg";"sl";"pl"].
Definition YcXn {F}(z t:state 64 F):=t=set_locals(locals t)z/\ forall k,~List.In k YcXm ->FLOOKUP(locals t)k=FLOOKUP(locals z)k.
Lemma YcXo {F}(z:state 64 F):YcXn z z.
Proof. split;[destruct z;reflexivity|reflexivity]. Qed.
Lemma YcXp {F}(s z t:state 64 F)k:List.In k YcXm ->YcXn z t ->YcXn z(YcX s t k).
Proof.
intros Member(State&Loc);split.
- rewrite State at 1;reflexivity.
- intros key Away;rewrite<-Loc by exact Away;unfold YcX;cbn[set_locals locals];unfold res_var.
destruct(FLOOKUP(locals s)k);rewrite FLOOKUP_UPDATE||rewrite DOMSUB_FLOOKUP_THM;destruct(decide _)as[Eq|];[subst;contradiction|reflexivity|subst;contradiction|reflexivity].
Qed.
End QaPW.
Module QaPX.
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
Import QaM Qar Qwt Qav QG Qlc QiZ QCF Quj QAR Qf7.
Import FrameIterationWork Qa3.
Import QCl Qai Qcc QyC.
Definition YcXq(p:prog 64):bool:=YcGj p||match p with DecCall k _ f _(Seq(panLang.Call _ g _)_) =>bool_decide(k=strlit "out") &&bool_decide(f=strlit "alloc") &&bool_decide(g=strlit "memcpy")|_=>false end.
Example delete_concat_sites:YcXq YOM=true/\YcXq(Yh guestFn_nibbles_concat)=true.
Proof. split;reflexivity. Qed.
Example delete_concat_excludes_writers:forallb(YaD YcXq Ynx)(functions guestAst)=true.
Proof. vm_compute;reflexivity. Qed.
Example delete_concat_excludes_initializers:forallb(YaD YcXq Ykd)(functions guestAst)=true.
Proof. vm_compute;reflexivity. Qed.
Theorem YcXr {F}(s u:state 64 F)p lower:mapped s ->base_addr s=n2w sourceBase ->YC QG.entry_call s lower ->YB QG.entry_call s lower ->YcXq p=true ->reached QG.entry_call s p u ->lower<=clock u ->YZ u.
Proof.
apply(Yld YcXq s u p lower delete_concat_excludes_writers delete_concat_excludes_initializers).
- reflexivity.
- reflexivity.
- vm_compute;reflexivity.
- destruct tag;reflexivity.
- intros tag tail;destruct tag;destruct tail;reflexivity.
Qed.
End QaPX.
Module QaPY.
Import Base Classical.
Import words.
Import lemmas.
Import panSem.
Import Q7T QVU QAT.
Open Scope N_scope.
Lemma YcXs {F}(s t:state 64 F)dst src n a:copy_prefix s t dst src n ->(forall i,i<n ->a<>byte_offset dst i) ->Ybp4 s a ->Ybp4 t a.
Proof. intros(_&Keep)Away(v&Read&Bound);exists v;rewrite(Keep a Away);auto. Qed.
Lemma YcXt {F}(s t:state 64 F)dst src n:copy_prefix s t dst src n ->YzC s src n ->YzC t dst n.
Proof.
intros(Reads&_)Source i B;destruct(Source i B)as(v&R&Small);exists v;split;[exact(eq_trans(Reads i B)R)|exact Small].
Qed.
Theorem YcXu {F}(s u t:state 64 F)dst a b al bl:w2n dst+al+bl<=dimword 64 ->(bl=0 \/w2n b+bl<=w2n dst) ->YzC s a al ->YzC s b bl ->copy_prefix s u dst a al ->copy_prefix u t(byte_offset dst al)b bl ->YzC t dst(al+bl).
Proof.
intros Cap Below Left Right First Second.
pose proof(YcXt s u dst a al First Left)as Prefix.
assert(Suffix:YzC u b bl).
{ intros j B;apply(YcXs s u dst a al _ First);[|exact(Right j B)].
intros i I Eq;apply(f_equal w2n)in Eq;change(w2n(byte_offset b j)=w2n(byte_offset dst i))in Eq.
destruct Below as[->|L];[lia|];rewrite !YA7 in Eq by(pose proof(w2n_lt dst);lia);lia. }
pose proof(YcXt u t(byte_offset dst al)b bl Second Suffix)as Copied.
intros j J;destruct(N.lt_ge_cases j al)as[Prior|Later].
- apply(YcXs u t(byte_offset dst al)b bl _ Second);[|exact(Prefix j Prior)].
intros i I Eq;assert(A:w2n dst+al<dimword 64)by lia.
apply(f_equal w2n)in Eq;change(w2n(byte_offset dst j)=w2n(byte_offset(byte_offset dst al)i))in Eq.
rewrite(YA7 dst j)in Eq by lia.
rewrite YA7 in Eq by(rewrite YA7 by lia;lia).
rewrite YA7 in Eq by lia;lia.
- specialize(Copied(j-al)ltac:(lia)).
replace(dst+n2w j)%w with(byte_offset dst al+n2w(j-al))%w;[exact Copied|].
unfold byte_offset;rewrite<-WORD_ADD_ASSOC,word_add_n2w;replace(al+(j-al))with j by lia;reflexivity.
Qed.
End QaPY.
Module QaPZ.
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
Import QT QU QN Qbe Qaa QaA.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import Qix Qax Qiw Qar Qad QcL Qa7N QmU QnD QaPY Q7T QlV QAT QVU QIh.
Lemma YcXv {F} dst src len tail(s t:state 64 F)v out ptr n:code s=Yi ->eval s dst=Some(ValWord out) ->eval s src=Some(ValWord ptr) ->eval s len=Some(ValWord(n2w n)) ->n+32<dimword 64 ->w2n out+n<=dimword 64 ->w2n ptr+n<=dimword 64 ->(w2n out+n<=w2n ptr \/w2n ptr+n<=w2n out) ->evaluate(Seq(copy_call dst src len)tail,s)=(Some(panSem.Return v),t) ->exists u,locals u=locals s/\code u=Yi/\copy_prefix s u out ptr n/\evaluate(tail,u)=(Some(panSem.Return v),t).
Proof.
intros C D S N Fit DR SR Sep E;destruct(YdO _ _ _ _ _ ltac:(intros a b w R;exact(YiM(copy_call dst src len)eq_refl _ _ _ R))E)as(u&Copy&Run).
exists u;split;[exact(proj1(copy_call_range s u dst src len out n C D N Fit DR Copy))|split;[exact(eq_trans(evaluate_code_invariant _ _ _ _ Copy)C)|split;[exact(Ybbf s u dst src len out ptr n C D S N Fit DR SR Sep Copy)|exact Run]]].
Qed.
Theorem YcXw {F}(s t:state 64 F)hp fp sp a b al bl v:code s=Yi ->YaH s hp fp sp ->YbD hp fp sp ->Ya s(strlit "a")a ->Ya s(strlit "b")b ->Ya s(strlit "al")(n2w al) ->Ya s(strlit "bl")(n2w bl) -> (al=0 \/w2n a+al<=w2n hp) ->(bl=0 \/w2n b+bl<=w2n hp) ->YzC s a al ->YzC s b bl ->al+bl+32<dimword 64 ->evaluate(Yh guestFn_nibbles_concat,s)=(Some(panSem.Return v),t) ->v=ValWord hp/\YzV t hp(n2w(al+bl))(w2n(Yac hp(n2w(al+bl)))).
Proof.
intros C P O PA PB A B Left Right NA NB Fit E.
destruct(Ybd _ _ _ _ _ _ _ _ E)as(args&pc&ls&rt&ptr&allocated&last&Args&L&Run&Copies& ->).
change(extra.OPT_MMAP(eval s) [Y9n "al" "bl"]=Some args)in Args.
cbn[extra.OPT_MMAP]in Args;rewrite(Y4R _ _ _ _ _ A B),word_add_n2w in Args;injection Args as<-.
rewrite C in L;destruct(YAE _ _ _ _(dec_clock s)allocated hp fp sp ptr C P O L Run)as(-> &Room&Pt&Ot&Mem).
rewrite w2n_n2w,N.mod_small in Room by lia.
set(entry:=set_var(strlit "out") (ValWord hp) (set_locals(locals s)allocated))in*.
assert(H:Ya entry(strlit "out")hp/\ Ya entry(strlit "al") (n2w al) /\ Ya entry(strlit "bl") (n2w bl))by(unfold entry,Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;auto).
destruct H as(HP&Al&Bl).
assert(Ce:code entry=Yi)by exact(eq_trans(evaluate_code_invariant _ _ _ _ Run)C).
pose proof(w2n_lt(Yac hp(n2w(al+bl))))as Max.
assert(Ap:Ya entry(strlit "a")a/\Ya entry(strlit "b")b)by(unfold entry,Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;auto).
destruct Ap as(Aptr&Bptr).
assert(SeparatedRanges:forall(ptr:word 64)(n:N)(base:word 64),w2n hp<=w2n base ->(n=0 \/w2n ptr+n<=w2n hp) ->w2n ptr+n<=dimword 64/\(w2n base+n<=w2n ptr \/w2n ptr+n<=w2n base)).
{ intros ptr n base OrderBase[->|Earlier];pose proof(w2n_lt ptr);pose proof(w2n_lt hp);split;lia. }
destruct(SeparatedRanges a al hp(N.le_refl _)Left)as(Ra&Sa).
destruct(YcXv(named "out")(named "a")(named "al")_ entry last v hp a al Ce HP Aptr Al ltac:(lia)ltac:(lia)Ra Sa Copies)as(mid&L1&C1&First&Tail).
assert(Hm:Ya mid(strlit "out")hp/\Ya mid(strlit "al")(n2w al) /\Ya mid(strlit "bl")(n2w bl) /\Ya mid(strlit "b")b)by(unfold Ya;rewrite L1;auto).
destruct Hm as(Hp1&Al1&Bl1&Bp).
assert(Base:w2n(hp+n2w al)%w=w2n hp+al)by(apply Yq;lia).
destruct(SeparatedRanges b bl(hp+n2w al)%w ltac:(lia)Right)as(Rb&Sb).
destruct(YcXv(Y9n "out" "al")(named "b")(named "bl")_ mid last v _ b bl C1(Y4R _ _ _ _ _ Hp1 Al1)Bp Bl1 ltac:(lia)ltac:(lia)Rb Sb Tail)as(done0&L2&C2&Second&Ret).
assert(Hd:Ya done0(strlit "out")hp)by(unfold Ya;rewrite L2;exact Hp1).
destruct(Yb8m done0 last(strlit "out")hp v Hd Ret)as(-> & ->).
pose proof(evaluate_invariants _ _ _ _ Run)as(Dom&_&End&_).
assert(Carry:forall ptr n,YzC s ptr n ->YzC entry ptr n).
{ unfold entry,YzC,Ybp4,Yio;cbn[set_var set_locals memory memaddrs be];rewrite Mem,Dom,End;auto. }
split;[reflexivity|unfold YzV;rewrite w2n_n2w,N.mod_small by lia;split;[exact Room|]].
exact(YcXu entry mid done0 hp a b al bl ltac:(lia)Right(Carry _ _ NA)(Carry _ _ NB)First Second).
Qed.
End QaPZ.
Module QaPa.
Import Base Classical.
Import words.
Import finite_map alist.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QbX QJ QaX QIh.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import lemmas.
Import QoR.
Import Parameters.
Import QoR QaQ Qaa.
Import Parameters.
Import QoR QgM.
Import QaX QAT QbX QAr QaLx QRE QgV.
Import byte alignment.
Import QaLz QaLA Qbe QIh.
Lemma YcXx {F}(s t:state 64 F)h hp next live kinds p res:YdA s h hp live kinds ->aligned 3 hp ->w2n hp<=w2n next ->evaluate(p,s)=(res,t) ->FLOOKUP(globals t)(strlit "heap_ptr")=Some(ValWord next) -> (forall k,List.In k[strlit "mpt_hash_scratch";strlit "mpt_key_scratch"] ->FLOOKUP(globals t)k=FLOOKUP(globals s)k) -> (forall a,w2n a+8<=w2n hp ->memory t a=memory s a) ->YdA t h next live kinds.
Proof.
intros(out&dst&sec&Hp&O&D&Room&Low&Idx&Above&Cell&Blocks&Graph&Paths&Keys)Al Grow Run H G Mem.
destruct(YcKg s t(w2n h+16)hp(w2n next)kinds live p res Al Grow Blocks Above Paths Keys Run ltac:(auto))as(New&High).
destruct(YcJ0 hp kinds live out Blocks ltac:(intros n In;specialize(Above n In);lia))as(Foot&_).
exists out,dst,sec;split;[exact H|split;[rewrite G by(cbn;tauto);exact O|split;[rewrite G by(cbn;tauto);exact D|split;[lia|split;[exact Low|split;[exact Idx|split;[exact Above|]]]]]]].
split;[rewrite Mem;[exact Cell|rewrite Yq by(pose proof(w2n_lt hp);lia);lia]|].
destruct Blocks as(Fit&Apart);split;[split;[intros n In;specialize(Fit n In);lia|exact Apart]|].
split;[exact(YbCO _ hp _ _ Mem Foot Graph)|exact(conj New High)].
Qed.
Lemma YcXy {F}(t:state 64 F)h hp next live kinds len:w2n h+16<=w2n hp ->aligned 3 hp ->YjO(w2n hp)live kinds ->YzV t hp len(w2n next) ->YeC t h next live kinds hp len.
Proof.
intros Low Al Blocks Slice;split.
- apply(YcKY t(w2n hp)(w2n next)live kinds hp len(N.le_refl _)Al(w2n_lt next)Blocks Slice).
- intros a(j&B& ->);unfold byte_align;rewrite w2n_align.
change(w2n h+16<=w2n(hp+n2w j)%w/8*8).
destruct Slice as(Fit&_);rewrite Yq by(pose proof(w2n_lt next);lia).
apply aligned_iff in Al;change(w2n hp mod 8=0)in Al;lia.
Qed.
End QaPa.
Module QaPb.
Import Base Classical.
Import words.
Import finite_map alist.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QU QbX QJ QaX Qad.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import lemmas.
Import QoR.
Import Parameters.
Import QoR QaQ.
Import Parameters.
Import QoR Qar QgM.
Import QaX QAT QbX QAr QRE QcN QgV.
Import Qa4 QaPa QaPZ QmU Qbe ProtectedGlobal.
Lemma YcXz {F}(s:state 64 F)h hp live kinds k l:YeC s h hp live kinds k l -> (w2n l=0 \/w2n k+w2n l<=w2n hp) /\YzC s k(w2n l).
Proof. intros(([->|(Fit&Bytes)] &_) &_);[split;[left;reflexivity|intros j J;change(j<0)in J;lia]|auto]. Qed.
Theorem YcY0 {F}(s t:state 64 F)h hp fp sp live kinds hdr a b al bl v:code s=Yi ->YaH s hp fp sp ->YbD hp fp sp ->YdA s h hp live kinds ->YcO s hdr ->w2n hdr<=w2n h ->YeC s h hp live kinds a al ->YeC s h hp live kinds b bl ->Ya s(strlit "a")a ->Ya s(strlit "b")b ->Ya s(strlit "al")al ->Ya s(strlit "bl")bl ->evaluate(Yh guestFn_nibbles_concat,s)=(Some(panSem.Return v),t) ->let len:=n2w(w2n al+w2n bl)in let next:=Yac hp len in v=ValWord hp/\YaH t next fp sp/\YbD next fp sp/\ YdA t h next live kinds/\YcO t hdr/\YeC t h next live kinds hp len/\ (forall addr,scratchStart<=w2n addr ->memory t addr=memory s addr) /\ (forall addr,w2n addr+8<=w2n hp ->memory t addr=memory s addr).
Proof.
cbv zeta;intros C P O Pool Table Low A B Ap Bp Al Bl Run.
destruct(YcXz s h hp live kinds a al A)as(LA&NA).
destruct(YcXz s h hp live kinds b bl B)as(LB&NB).
assert(Fit:w2n al+w2n bl+32<dimword 64).
{ destruct O as(_&Cap&_);unfold scratchStart in Cap;change(dimword 64)with 18446744073709551616;destruct LA,LB;lia. }
assert(Aw:Ya s(strlit "al")(n2w(w2n al)))by(rewrite n2w_w2n;exact Al).
assert(Bw:Ya s(strlit "bl")(n2w(w2n bl)))by(rewrite n2w_w2n;exact Bl).
destruct(YcXw s t hp fp sp a b(w2n al)(w2n bl)v C P O Ap Bp Aw Bw LA LB NA NB Fit Run)as(Val&Slice).
destruct(Yb9B s t hp fp sp(w2n al)(w2n bl)v C P O Aw Bw Fit Run)as(_&Pt&Ot&Room&Changed).
pose proof Pool as(out&dst&sec&_&_&_&Hroom&_&_&_&_&Blocks&_).
destruct O as(_&_&_&_&_&Align&_).
assert(G:forall k,List.In k[strlit "mpt_hash_scratch";strlit "mpt_key_scratch";strlit "bs"] ->FLOOKUP(globals t)k=FLOOKUP(globals s)k).
{ intros k Member;refine(YbU k _(YbM k 6)_ _ s t _ C Run).
destruct Member as[<-|[<-|[<-|[]]]];vm_compute;reflexivity. }
split;[exact Val|split;[exact Pt|split;[exact Ot|split]]].
- apply(YcXx s t h hp(Yac hp(n2w(w2n al+w2n bl)))live kinds _ _ Pool Align ltac:(lia)Run(proj1 Pt));[intros k[<-|[<-|[]]];apply G;cbn;tauto|intros;apply Changed;left;assumption].
- split;[apply(YqT s t hdr hdr Table(N.le_refl _));[apply G;cbn;tauto|exact(proj1(evaluate_invariants _ _ _ _ Run))|intros;apply Changed;left;lia]|split].
+exact(YcXy t h hp _ live kinds _ Hroom Align Blocks Slice).
+split;[|intros;apply Changed;left;assumption]. intros addr Above;apply Changed;right;destruct Ot as(_&Limit&Fp&_);lia.
Qed.
End QaPb.
Module QaPc.
Import Base Classical.
Import words.
Import finite_map alist.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qaf QG QN QT QU QbX QJ QaX Qad.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QQ.
Import lemmas.
Import QoR.
Import Parameters.
Import QoR QaQ.
Import Parameters.
Import QoR QgM.
Import QaX QAT QbX QAr QRE QcN Qai QgV.
Import QaPX QaPb.
Theorem YcY1 {F}(start s t:state 64 F)h hp live kinds hdr a b al bl v lower:mapped start ->base_addr start=n2w sourceBase ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->reached QG.entry_call start(Yh guestFn_nibbles_concat)s ->YdA s h hp live kinds ->YcO s hdr ->w2n hdr<=w2n h ->YeC s h hp live kinds a al ->YeC s h hp live kinds b bl ->Ya s(strlit "a")a ->Ya s(strlit "b")b ->Ya s(strlit "al")al ->Ya s(strlit "bl")bl ->evaluate(Yh guestFn_nibbles_concat,s)=(Some(panSem.Return v),t) ->lower<=clock t ->let len:=n2w(w2n al+w2n bl)in let next:=Yac hp len in v=ValWord hp/\YdA t h next live kinds/\YcO t hdr/\YeC t h next live kinds hp len/\ (forall addr,scratchStart<=w2n addr ->memory t addr=memory s addr) /\ (forall addr,w2n addr+8<=w2n hp ->memory t addr=memory s addr).
Proof.
cbv zeta;intros M B Prior Saved At P T Low A D Pa Pb La Lb Run Time.
pose proof(evaluate_clock _ _ _ _ Run)as Bound.
destruct(YcXr start s _ lower M B Prior Saved(proj2 delete_concat_sites)At ltac:(lia))as(base&fp&sp&Pointers&Order).
pose proof P as(out&dst&sec&H&_);pose proof(proj1 Pointers)as H0;rewrite H in H0;injection H0 as<-.
destruct(YcY0 s t h hp fp sp live kinds hdr a b al bl v(YN _ _(proj1 M)_ _ At)Pointers Order P T Low A D Pa Pb La Lb Run)as(V&_&_&Pool&Table&Buf&Keep).
exact(conj V(conj Pool(conj Table(conj Buf Keep)))).
Qed.
End QaPc.
Module QaPd.
Import QaOO.
Import Base Classical.
Import words.
Import finite_map alist.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qaf QG QN QT QU QbX QJ QaX Qad.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QQ.
Import lemmas.
Import QoR.
Import Parameters.
Import QoR QaQ.
Import Parameters.
Import QoR QgM.
Import QaX QAT QbX Q0W Qax QAr QRE Q8T QgV.
Import QaMJ.
Theorem YcY2(track:bool) {F}(start s t:state 64 F)h hp live kinds hdr nib len ptr size ret:mapped start ->base_addr start=n2w sourceBase ->reached QG.entry_call start(Yh guestFn_node_new_leaf)s ->YdA s h hp live kinds ->YeC s h hp live kinds nib len ->w2n hdr<=w2n h ->(YkA track)s hdr ->Ya s(strlit "nib")nib ->Ya s(strlit "nlen")len ->Ya s(strlit "vptr")ptr ->Ya s(strlit "vlen")size ->evaluate(Yh guestFn_node_new_leaf,s)=(Some(panSem.Return ret),t) ->ret=ValWord hp/\path_returned_root t h hp/\(YkA track)t hdr/\(forall addr,scratchStart<=w2n addr ->memory t addr=memory s addr).
Proof.
intros M B Site Pool Buf Low Table K L V S Run.
destruct(YcLO start s t h hp live kinds nib len ptr size ret M B Site Pool Buf K L V S Run)as(R&P&_).
pose proof Pool as(out&dst&sec&Hp&_&_&Room&_).
destruct(YN3 start s(Yh guestFn_node_new_leaf)M B eq_refl Site)as(base&Ptr&_&Cap&_);rewrite Hp in Ptr;injection Ptr as<-.
assert(Sc:YAw(List.map strlit["nib";"nlen";"vptr";"vlen"])s)by(intros k[<-|[<-|[<-|[<-|[]]]]];eexists;eassumption).
destruct(Y5G s t hp ret(YN _ _(proj1 M)_ _ Site)Hp Cap Sc Run)as(_&Size&Limit&G&Mem).
split;[exact R|split].
- apply Y3Y;do 3 eexists;split;[exact P|right;right;reflexivity].
- split;[apply((Y84 track)s t hdr hdr Table(N.le_refl _));[rewrite G,FLOOKUP_UPDATE;reflexivity|exact(proj1(evaluate_invariants _ _ _ _ Run))|intros;apply Mem;left;lia]|].
intros addr Bound;apply Mem;right;change(w2n(Yac hp(n2w 64))<=scratchStart)in Limit;lia.
Qed.
Definition YcY3 {F} := @YcY2 true F.
End QaPd.
Module QaPe.
Import Base Classical.
Import words.
Import finite_map alist.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qaf QG QN QT QU QbX QJ QaX.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QQ.
Import lemmas.
Import QoR.
Import Parameters.
Import QoR QaQ.
Import Parameters.
Import QoR QgM.
Import QaX QAT QbX QAr QRE QcN Q8T QgV.
Import QaLa QaPd.
Theorem YcY4 {F}(start s t:state 64 F)h hp live kinds hdr x y payload size nib len ret:let args:=[x;y;payload;size]in let p:=panLang.Call None(strlit "node_new_leaf")args in mapped start ->base_addr start=n2w sourceBase ->reached QG.entry_call start p s ->YdA s h hp live kinds ->YeC s h hp live kinds nib len ->w2n hdr<=w2n h ->YcO s hdr ->eval s x=Some(ValWord nib) ->eval s y=Some(ValWord len) ->evaluate(p,s)=(Some(panSem.Return ret),t) ->ret=ValWord hp/\path_returned_root t h hp/\YcO t hdr/\(forall addr,scratchStart<=w2n addr ->memory t addr=memory s addr).
Proof.
intros args p M B At Pool Buf Low Table X Y E.
destruct(YcJx s t _ args ret E)as(vs&pc&ls&rt&u&A&L&Run&_).
assert(Tick:clock s<>0)by(intro Z;unfold p in E;rewrite evaluate_eqn in E;cbn[evaluate_body]in E;rewrite A,L,Z in E;discriminate).
assert(Site:reached QG.entry_call start pc(set_locals ls(dec_clock s)))by(eapply reached_child;[exact At|apply called_run with(rt:=rt);exists vs;tauto]).
assert(End:t=set_locals(locals t)u).
{ unfold p in E;rewrite evaluate_eqn in E;cbn[evaluate_body]in E;rewrite A,L,(proj2(N.eqb_neq _ _)Tick),fix_clock_evaluate,Run in E.
destruct(negb _)in E;[discriminate|];injection E as<-;reflexivity. }
unfold args in A;cbn[extra.OPT_MMAP]in A;rewrite X,Y in A;destruct(eval s payload)as[v|],(eval s size)as[n|];try discriminate A;injection A as<-.
assert(D:FLOOKUP Yi(strlit "node_new_leaf")=Some([(strlit "nib",One);(strlit "nlen",One);(strlit "vptr",One);(strlit "vlen",One)],(Yh guestFn_node_new_leaf,One)))by(vm_compute;reflexivity).
unfold lookup_code in L;rewrite(YN _ _(proj1 M)_ _ At),D in L;destruct(_&&_)%bool eqn:Sh in L;[injection L as<- <- <-|discriminate L].
apply andb_true_iff in Sh as(_&Rel);apply bool_decide_spec in Rel.
inversion Rel as[|? ? ? ? _ R1];subst;inversion R1 as[|? ? ? ? _ R2];subst.
inversion R2 as[|? ? ? ? Sv R3];subst;inversion R3 as[|? ? ? ? Sn _];subst.
destruct v as[[ptr]| |],n as[[sizew]| |];try discriminate Sv;try discriminate Sn.
lazymatch type of Run with evaluate(_,?en)=_=>set(entry:=en)in*end.
assert(Args:Ya entry(strlit "nib")nib/\Ya entry(strlit "nlen")len/\Ya entry(strlit "vptr")ptr/\Ya entry(strlit "vlen")sizew).
{ unfold entry,Ya;cbn[set_locals locals list.ZIP list.MAP List.map];rewrite !FLOOKUP_FUPDATE_LIST;repeat split. }
destruct Args as(N&Len&Ptr&Size).
destruct(YcY3 start entry u h hp live kinds hdr nib len ptr sizew ret M B Site Pool Buf Low Table N Len Ptr Size Run)as(R&P&T&Mem).
rewrite End;exact(conj R(conj P(conj T Mem))).
Qed.
End QaPe.
Module QaPf.
Import Base Classical.
Import words.
Import finite_map alist.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QG QN QT QU QbX QJ QaX.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QQ.
Import lemmas.
Import QoR.
Import Parameters.
Import QoR QaQ.
Import Parameters.
Import QoR QgX QLS QgM.
Import QaX QAT QbX QAr QRE QcN Q8T QgV.
Import QmU QLS QaPe QB3.
Definition YcY5:=match concat_finish with DecCall _ _ _ _ tail=>tail|_=>panLang.Skip end.
Lemma YcY6 {F}(s:state 64 F)child len:Ya s(strlit "nc")child ->memaddrs s(child+n2w 40)%w ->memory s(child+n2w 40)%w=panSem.Word len ->eval s child_len=Some(ValWord len).
Proof.
intros N Domain Cell;unfold child_len;cbn[eval];rewrite(Ybj s _ _ _ N);cbn[ValWord mem_load mem_load_f is_wf_shape].
destruct(classical_dec _);[change(Some(Val(memory s(child+n2w 40)%w))=Some(ValWord len));rewrite Cell;reflexivity|contradiction].
Qed.
Theorem YcY7 {F}(start s t:state 64 F)h hp live kinds hdr cat al bl ret:mapped start ->base_addr start=n2w sourceBase ->reached QG.entry_call start YcY5 s ->YdA s h hp live kinds ->YeC s h hp live kinds cat(al+bl)%w ->w2n hdr<=w2n h ->YcO s hdr ->Ya s(strlit "cat")cat ->Ya s(strlit "ck")(n2w 1) ->Ya s(strlit "sl")al ->eval s child_len=Some(ValWord bl) ->evaluate(YcY5,s)=(Some(panSem.Return ret),t) ->ret=ValWord hp/\path_returned_root t h hp/\YcO t hdr/\(forall addr,scratchStart<=w2n addr ->memory t addr=memory s addr).
Proof.
intros M B Site Pool Buf Low Table Cat Ck Sl Read E.
destruct(declaration_return_frame _ _ _ _ _ _ _ _ _ Site E)as(v&last&Sum&_&At&Choose& ->).
change(eval s(Op asm.Add[named "sl";child_len])=Some v)in Sum.
cbn[eval]in Sum;fold child_len in Sum;cbn[extra.OPT_MMAP]in Sum;rewrite Sl,Read in Sum;change(Some(ValWord(al+(bl+n2w 0))%w)=Some v)in Sum;rewrite(proj1 WORD_ADD_0)in Sum;injection Sum as<-.
set(en:=set_var(strlit "cl")(ValWord(al+bl)%w)s)in*.
assert(K:Ya en(strlit "ck")(n2w 1))by(unfold en,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact Ck).
assert(G:eval en(Cmp asm.Equal(named "ck")(Const(n2w 2)))=Some(ValWord(n2w 0)))by(cbn[eval];rewrite K;reflexivity).
lazymatch type of Choose with evaluate(Seq ?cond ?leaf,_)=_=>assert(Skip:evaluate(cond,en)=(None,en))by(rewrite(Ynk _ _ _ _ G),evaluate_eqn;reflexivity);pose proof(reached_child _ _ _ _ _ _ At(seq_right_run cond leaf en en Skip))as Called;rewrite evaluate_eqn in Choose;cbn[evaluate_body]in Choose;rewrite fix_clock_evaluate,Skip in Choose end.
assert(Ptr:Ya en(strlit "cat")cat)by(unfold en,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact Cat).
assert(Ln:Ya en(strlit "cl")(al+bl)%w)by(unfold en,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity).
lazymatch type of Choose with evaluate(panLang.Call None _[?x;?y;?p;?n],_)=_=>exact(YcY4 start en last h hp live kinds hdr x y p n cat(al+bl)%w ret M B Called Pool Buf Low Table Ptr Ln Choose)end.
Qed.
End QaPf.
Module QaPg.
Import Base Classical.
Import words.
Import finite_map alist.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QbX QJ QaX.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import lemmas.
Import QoR.
Import Parameters.
Import QoR QaQ.
Import Parameters.
Import QoR QgM.
Import QaX QAT QbX QAr Q61 QRE QgV.
Lemma YcY8 {F}(s:state 64 F)h hp live kinds node key len:YdA s h hp live kinds ->live node ->Yu4(kinds node) ->memory s(node+n2w 32)%w=panSem.Word key ->memory s(node+n2w 40)%w=panSem.Word len ->YeC s h hp live kinds key len.
Proof.
intros(out&dst&sec&_&_&_&_&_&_&_&_&_&_&Paths&Above)In Kind Ptr Len.
destruct(Paths node In Kind)as(p&l&P&L&Slice&Disjoint).
rewrite Ptr in P;injection P as<-;rewrite Len in L;injection L as<-.
split;[exact(conj Slice Disjoint)|exact(Above node In Kind key len Ptr Len)].
Qed.
End QaPg.
Module QaPh.
Import Base Classical.
Import words.
Import finite_map alist.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qaf QG QN QT QU QbX QJ QaX Qad.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QaC QQ.
Import lemmas.
Import QoR.
Import Parameters.
Import QoR QaQ Qaa.
Import Parameters.
Import QoR QaC QLS QgM.
Import QaX QAT QbX QAr QRE QLW QcN Q8T Qai QgV.
Import QaPc QaPf QmU QLS Qny Qa6o QaPg.
Theorem YcY9 {F}(start s t:state 64 F)h hp live kinds hdr seg sl child ret lower:mapped start ->base_addr start=n2w sourceBase ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->reached QG.entry_call start concat_finish s ->YdA s h hp live kinds ->YeC s h hp live kinds seg sl ->live child ->kinds child=leaf_block ->w2n hdr<=w2n h ->YcO s hdr ->Ya s(strlit "seg")seg ->Ya s(strlit "sl")sl ->Ya s(strlit "nc")child ->Ya s(strlit "ck")(n2w 1) ->evaluate(concat_finish,s)=(Some(panSem.Return ret),t) ->lower<=clock t ->exists r,ret=ValWord r/\path_returned_root t h r/\YcO t hdr/\(forall addr,scratchStart<=w2n addr ->memory t addr=memory s addr).
Proof.
intros M B Prior Saved At Pool Segment In Kind Low Table S L N K Run Time.
destruct(Ysj _ _ _ _ _ _ _ _ _ _ At Run)as(vs&pc&ls&rt&v&z&last&Args&Look&Site&Cat&_&Next&Tail& ->).
change(extra.OPT_MMAP(eval s)[named "seg";named "sl";panLang.Load One(increment(strlit "nc")(n2w 32));child_len]=Some vs)in Args.
cbn[extra.OPT_MMAP]in Args;change(eval s(named "seg")=Some(ValWord seg))in S;change(eval s(named "sl")=Some(ValWord sl))in L;rewrite S,L in Args.
destruct(eval s(panLang.Load One _))as[rv|]eqn:Ptr;try discriminate Args;destruct(eval s child_len)as[sz|]eqn:Len;try discriminate Args;injection Args as<-.
destruct(memory s(child+n2w 32)%w)as[key]eqn:Key;destruct(memory s(child+n2w 40)%w)as[bl]eqn:Bl.
pose proof(YsQ s(strlit "nc")child 32 key rv N Key Ptr)as ->.
pose proof(YsQ s(strlit "nc")child 40 bl sz N Bl Len)as ->.
assert(D:FLOOKUP Yi(strlit "nibbles_concat")=Some([(strlit "a",One);(strlit "al",One);(strlit "b",One);(strlit "bl",One)],(Yh guestFn_nibbles_concat,One)))by(vm_compute;reflexivity).
unfold lookup_code in Look;rewrite(YN _ _(proj1 M)_ _ At),D in Look;destruct(_&&_)%bool in Look;[injection Look as<- <- <-|discriminate Look].
lazymatch type of Cat with evaluate(_,?en)=_=>set(entry:=en)in*end.
assert(Inputs:Ya entry(strlit "a")seg/\Ya entry(strlit "al")sl/\Ya entry(strlit "b")key/\Ya entry(strlit "bl")bl).
{ unfold entry,Ya;cbn[set_locals locals list.ZIP list.MAP List.map];rewrite !FLOOKUP_FUPDATE_LIST;repeat split. }
destruct Inputs as(A&Al&Bp&Bw).
pose proof(YcY8 s h hp live kinds child key bl Pool In(or_introl Kind)Key Bl)as Buf.
pose proof(evaluate_clock _ _ _ _ Tail)as End;change(clock last<=clock z)in End;cbn[YcX set_locals clock]in Time.
destruct(YcY1 start entry z h hp live kinds hdr seg key sl bl v lower M B Prior Saved Site Pool Table Low Segment Buf A Bp Al Bw Cat ltac:(lia))as(-> &Pz&Tz&New&High&Below).
lazymatch type of Tail with evaluate(_,?after)=_=>set(en:=after)in*end.
pose proof Pool as(out&dst&sec&_&_&_&_&_&_&_&_&Blocks&_).
pose proof(proj1 Blocks child In)as Room;rewrite Kind in Room;cbn[Yc6]in Room.
assert(Sum:n2w(w2n sl+w2n bl)=(sl+bl)%w)by(rewrite<-word_add_n2w,!n2w_w2n;reflexivity).
rewrite Sum in New,Pz.
assert(Loc:Ya en(strlit "cat")hp/\Ya en(strlit "ck")(n2w 1) /\Ya en(strlit "sl")sl/\Ya en(strlit "nc")child).
{ unfold en,Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;auto 6. }
destruct Loc as(Out&Ck&Sc&Nc).
pose proof(evaluate_invariants _ _ _ _ Cat)as(Dom&_).
assert(Domain:memaddrs en(child+n2w 40)%w)by(change(memaddrs z(child+n2w 40)%w);rewrite Dom;exact(YMf s _ _ _(Ybj s _ _ _ N)Len)).
assert(Cell:memory en(child+n2w 40)%w=panSem.Word bl).
{ change(memory z(child+n2w 40)%w=panSem.Word bl);rewrite Below;[exact Bl|rewrite Yq by(pose proof(w2n_lt hp);lia);lia]. }
pose proof(YcY6 en child bl Nc Domain Cell)as Read.
destruct(YcY7 start en last h(Yac hp(sl+bl)%w)live kinds hdr hp sl bl ret M B Next Pz New Low Tz Out Ck Sc Read Tail)as(V&Own&T&Final).
exists(Yac hp(sl+bl)%w);split;[exact V|split;[exact Own|split;[exact T|]]].
intros addr Up;change(memory last addr=memory s addr);rewrite Final by exact Up;exact(High addr Up).
Qed.
End QaPh.
Module QaPi.
Import Base Classical.
Import words.
Import finite_map alist.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QG QN QT QU QbX QJ QaX.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QQ.
Import lemmas.
Import QoR.
Import Parameters.
Import QoR QaQ.
Import Parameters.
Import QoR QgX QgM.
Import QaX QAT QbX QAr QRE QcN Q8T Qai QgV.
Import QZ QaPh Qa7P QB3 Qny.
Lemma YcYA {F}root(start s:state 64 F)g yes tail:reached root start(Seq(If g yes panLang.Skip)tail)s ->eval s g=Some(ValWord(n2w 0)) ->reached root start tail s.
Proof. intros At G;eapply reached_child;[exact At|apply seq_right_run;rewrite(Ynk _ _ _ _ G),evaluate_eqn;reflexivity]. Qed.
Theorem YcYB {F}(start s t:state 64 F)h hp live kinds hdr seg sl child ret lower:mapped start ->base_addr start=n2w sourceBase ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->reached QG.entry_call start(Yh guestFn__delete_ext_finish)s ->YdA s h hp live kinds ->YeC s h hp live kinds seg sl ->live child ->kinds child=leaf_block ->child<>n2w 0 ->w2n hdr<=w2n h ->YcO s hdr ->Ya s(strlit "seg")seg ->Ya s(strlit "sl")sl ->Ya s(strlit "nc")child ->evaluate(Yh guestFn__delete_ext_finish,s)=(Some(panSem.Return ret),t) ->lower<=clock t ->exists r,ret=ValWord r/\path_returned_root t h r/\YcO t hdr/\(forall addr,scratchStart<=w2n addr ->memory t addr=memory s addr).
Proof.
intros M B Prior Saved At Pool Buf In Kind Nz Low Table S L N E Time.
assert(G:eval s(Cmp asm.Equal(Var Local(strlit "nc"))(Const(n2w 0)))=Some(ValWord(n2w 0))).
{ rewrite(branch_guard _ _ _ _ N);destruct(bool_decide _)eqn:Eq;[apply bool_decide_spec in Eq;contradiction|reflexivity]. }
unfold Yh in E,At;cbn[guestFn__delete_ext_finish body]in E,At.
pose proof(YcYA _ _ _ _ _ _ At G)as At1;rewrite(Yb9D _ _ _ _ G)in E.
destruct(declaration_return_frame _ _ _ _ _ _ _ _ _ At1 E)as(v&u&Read&_&Site&Run& ->).
pose proof Pool as(out&dst&sec&_&_&_&_&_&_&_&_&_&Graph&_).
pose proof(proj1(Graph child In))as Tag;rewrite Kind in Tag.
assert(Cell:Yl s child 0=panSem.Word(n2w 1)).
{ unfold Yl;rewrite(proj1 WORD_ADD_0);destruct(memory s child)as[w];cbn[theWord]in Tag;subst w;reflexivity. }
pose proof(YsQ s(strlit "nc")child 0(n2w 1)v N Cell Read)as ->.
set(en:=set_var(strlit "ck")(ValWord(n2w 1))s)in*.
assert(Fields:Ya en(strlit "ck")(n2w 1) /\Ya en(strlit "nc")child/\Ya en(strlit "seg")seg/\Ya en(strlit "sl")sl).
{ unfold en,Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;auto. }
destruct Fields as(K&Ch&Sg&Sl).
assert(G3:eval en(Cmp asm.Equal(Var Local(strlit "ck"))(Const(n2w 3)))=Some(ValWord(n2w 0)))by(exact(branch_guard _ _ _ _ K)).
assert(G0:eval en(Cmp asm.Equal(Var Local(strlit "ck"))(Const(n2w 0)))=Some(ValWord(n2w 0)))by(exact(branch_guard _ _ _ _ K)).
pose proof(YcYA _ _ _ _ _ _ Site G3)as Skip3;pose proof(YcYA _ _ _ _ _ _ Skip3 G0)as Arm.
rewrite(Yb9D _ _ _ _ G3),(Yb9D _ _ _ _ G0)in Run.
exact(YcY9 start en u h hp live kinds hdr seg sl child ret lower M B Prior Saved Arm Pool Buf In Kind Low Table Sg Sl Ch K Run Time).
Qed.
End QaPi.
Module QaPj.
Import Base Classical.
Import words.
Import finite_map alist.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QU QbX QJ QaX.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import lemmas.
Import QoR.
Import Parameters.
Import QoR QaQ.
Import Parameters.
Import QoR QgX QgM.
Import QaX QAT QbX QAr QgV.
Import Qgh Qa7S Qsg.
Lemma YcYC {F}root(start s t:state 64 F)g p q v:reached root start(Seq(If g p panLang.Skip)q)s ->exits_or_tail p=true ->evaluate(Seq(If g p panLang.Skip)q,s)=(Some(panSem.Return v),t) -> (reached root start p s/\evaluate(p,s)=(Some(panSem.Return v),t)) \/ (reached root start q s/\evaluate(q,s)=(Some(panSem.Return v),t)).
Proof.
intros At End E;pose proof(reached_child _ _ _ _ _ _ At(seq_left_run _ _ _))as Test.
rewrite evaluate_eqn in E;cbn[evaluate_body]in E;rewrite fix_clock_evaluate,(evaluate_eqn(If _ _ _))in E;cbn[evaluate_body]in E.
destruct(eval s g)as[[[w]| |]|]eqn:G;try discriminate E.
pose proof(reached_child _ _ _ _ _ _ Test(branch_run _ _ _ _ _ G))as Arm.
destruct(negb _)eqn:On.
- destruct(evaluate(p,s))as[[r|]last]eqn:R;[injection E as -> ->;left;auto|exfalso;exact(Yb9q p End s last R)].
- rewrite(evaluate_eqn panLang.Skip)in E;right;split;[eapply reached_child;[exact At|apply seq_right_run;rewrite evaluate_eqn;cbn[evaluate_body];rewrite G;cbn[ValWord];rewrite On,evaluate_eqn;reflexivity]|exact E].
Qed.
Theorem YcYD {F}root(start s t:state 64 F)node v:code s=Yi ->reached root start Yb9s s ->Ya s(strlit "vl")(n2w 0) ->Ya s(strlit "node")node ->evaluate(Yb9s,s)=(Some(panSem.Return v),t) -> (v=ValWord node/\t=empty_locals s) \/ (reached root start Yb9t s/\evaluate(Yb9t,s)=(Some(panSem.Return v),t)).
Proof.
intros C At Vl N E;let p:=eval hnf in Yb9s in change(reached root start p s)in At;change(evaluate(p,s)=(Some(panSem.Return v),t))in E.
destruct(YcYC _ _ _ _ _ _ _ _ At eq_refl E)as[(_&Zero)|(Next&Rest)].
- assert(G:eval s(Cmp asm.Equal(Var Local(strlit "vl"))(Const(n2w 0)))=Some(ValWord(n2w 1)))by(exact(branch_guard _ _ _ _ Vl)).
rewrite evaluate_eqn in Zero;cbn[evaluate_body]in Zero;rewrite fix_clock_evaluate,(Yrw _ _ _ _ G)in Zero.
lazymatch type of Zero with context[evaluate(?call,s)]=>destruct(evaluate(call,s))as[[r|]u]eqn:R;[injection Zero as -> ->|];exfalso;exact(Y5S s _ _ _ C R I)end.
- destruct(YcYC _ _ _ _ _ _ _ _ Next eq_refl Rest)as[Child|(_&Last)];[right;exact Child|left].
destruct(YmR s t(Var Local(strlit "node"))node v N Last)as(-> & ->);split;reflexivity.
Qed.
End QaPj.
Module QaPk.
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
Import QT QU QN Qbe.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QgS QgX.
Import Parameters.
Import alist.
Import QaC QJ QU QgM.
Import Parameters.
Import QaQ.
Import extra.
Import QLZ QkU Qa7.
Definition YcYE(q parent node idx:word 64):heap_assertion.
Proof.
refine {|cells:=fun a=>exists i w,List.In(i,w)(Yb8w parent node idx) /\a=(q+n2w i)%w;holds:=fun m=>forall i w,List.In(i,w)(Yb8w parent node idx) ->m(q+n2w i)%w=panSem.Word w|}.
intros m m' Same Old i w Member;rewrite Same;[apply Old;exact Member|exists i,w;auto].
Defined.
Theorem YcYF {F}(s t:state 64 F)fp sp parent node idx:code s=Yi ->FLOOKUP(globals s)(strlit "scratch_ptr")=Some(ValWord sp) ->FLOOKUP(globals s)(strlit "frame_mem_ptr")=Some(ValWord fp) ->w2n fp<=w2n sp ->Ya s YbB parent ->Ya s(strlit "node")node ->Ya s(strlit "idx")idx ->evaluate(YuC false,s)=(None,t) ->exists q,Ya t YbB q/\globals t=globals s|+ (strlit "scratch_ptr",ValWord q) /\ w2n fp<=w2n q/\w2n q+40<=w2n sp/\holds(YcYE q parent node idx)(memory t).
Proof.
intros C Sp Fp Range Top N I E.
destruct(Yhn _ _ _ _ _ _ _ E)as(vs&pc&ls&sh&v&z&u& [= <-] &Look&Alloc&Fill& ->).
unfold lookup_code in Look;rewrite C,YAx in Look;destruct(_&&_)%bool;[injection Look as<- <- <-|discriminate Look].
apply(YzG(n2w 40)_ _ _)in Alloc;[|exact C|reflexivity].
destruct Alloc as(p&low&P&F0&Above&Room& -> &Mem&Gl).
change(FLOOKUP(globals s)(strlit "scratch_ptr")=Some(ValWord p))in P;rewrite Sp in P;injection P as<-.
change(FLOOKUP(globals s)(strlit "frame_mem_ptr")=Some(ValWord low))in F0;rewrite Fp in F0;injection F0 as<-.
set(q:=Yp9(n2w 40)sp)in*;specialize(Room Range);change(w2n q+40<=w2n sp)in Room.
lazymatch type of Fill with evaluate(_,?st)=_=>set(entry:=st)in*end.
assert(Q:Ya entry(strlit "fr2")q)by reflexivity.
assert(Other:forall k w,k<>strlit "fr2" ->Ya s k w ->Ya entry k w).
{ intros k w Ne W;unfold entry,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide _)as[Eq|];[change(strlit "fr2"=k)in Eq;congruence|exact W]. }
destruct(Yb93 entry u q parent node idx Q(Other YbB parent ltac:(discriminate)Top) (Other(strlit "node")node ltac:(discriminate)N) (Other(strlit "idx")idx ltac:(discriminate)I)Fill)as(G&New&Par&Stores).
exists q;split;[apply YcJ;[discriminate|exact New]|split;[exact(eq_trans G Gl)|split;[exact Above|split;[exact Room|]]]].
intros i w Member;change(memory u(q+n2w i)%w=panSem.Word w);rewrite Stores.
destruct Member as[Eq|[Eq|[Eq|[Eq|[]]]]];injection Eq as<- <-;rewrite YXF;try reflexivity;repeat constructor.
Qed.
End QaPk.
Module QaPl.
Import Base Classical.
Import words.
Import finite_map alist.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QbX QJ QaX.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import lemmas.
Import QoR.
Import Parameters.
Import QoR QaQ.
Import Parameters.
Import QoR QgM.
Import QaX QAT QbX QAr QRE QgV.
Definition YIK {F}(s t:state 64 F)h hp live kinds r kind:=exists next more ks,YdA t h next more ks/\more r/\ks r=kind/\ (forall n,live n ->more n/\ks n=kinds n) /\ (forall key len,YeC s h hp live kinds key len ->YeC t h next more ks key len).
Lemma YcYG {F}(s t:state 64 F)h hp live kinds next kind:YdA s h hp live kinds ->YdA t h next(fun n=>live n \/n=hp)(Ygy kinds hp kind) -> (forall k l,YeC s h hp live kinds k l ->YeC t h next(fun n=>live n \/n=hp)(Ygy kinds hp kind)k l) ->YIK s t h hp live kinds hp kind.
Proof.
intros(_&_&_&_&_&_&_&_&_&_&_&Blocks&_)P Buf.
exists next,(fun n=>live n \/n=hp),(Ygy kinds hp kind).
split;[exact P|split;[right;reflexivity|split;[unfold Ygy;destruct(decide _);congruence|split;[|exact Buf]]]].
intros n In;split;[left;exact In|unfold Ygy;destruct(decide _)as[->|];[|reflexivity]].
exfalso;pose proof(proj1 Blocks hp In)as Fit;destruct(kinds hp);cbn[Yc6]in Fit;lia.
Qed.
Lemma YcYH {F}(s mid t:state 64 F)h hp newhp live kinds r kind: (forall k l,YeC s h hp live kinds k l ->YeC mid h newhp live kinds k l) ->YIK mid t h newhp live kinds r kind ->YIK s t h hp live kinds r kind.
Proof.
intros Keep(next&more&ks&Pool&In&K&Old&Buf);exists next,more,ks;split;[exact Pool|split;[exact In|split;[exact K|split;[exact Old|intros;apply Buf,Keep;assumption]]]].
Qed.
End QaPl.
Module QaPm.
Import Base Classical.
Import words.
Import finite_map alist.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QbX QJ QaX.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QaZ.
Import lemmas.
Import QoR.
Import Parameters.
Import QoR QaQ Qaa.
Import Parameters.
Import QoR QgM.
Import QaX QAT QbX QAr QRE QgV QaPH.
Import QaPk QaPl.
Inductive saved_trie_frame:Type:= |saved_extension(q node seg len:word 64) |saved_branch(q node idx:word 64).
Definition saved_address f:=match f with saved_extension q _ _ _|saved_branch q _ _=>q end.
Definition YWo(fs:list saved_trie_frame):word 64:=match fs with[]=>n2w 0|f::_=>saved_address f end.
Definition YcYI f parent:=match f with|saved_extension q n k l=>YcXQ q parent n k l|saved_branch q n i=>YcYE q parent n i end.
Definition YcYJ:heap_assertion.
Proof. refine {|cells:=fun _=>False;holds:=fun _=>True|};auto. Defined.
Fixpoint saved_stack_words fs:heap_assertion:=match fs with|[]=>YcYJ|f::rest=>YbCM(YcYI f(YWo rest))(saved_stack_words rest)end.
Definition Y4m {F}(s:state 64 F)h hp live kinds f:=match f with|saved_extension _ n k l=>live n/\kinds n=extension_block/\YeC s h hp live kinds k l|saved_branch _ n i=>live n/\kinds n=branch_block/\w2n i<16 end.
Lemma YcYK {F}(s t:state 64 F)h hp live kinds r kind fs:YIK s t h hp live kinds r kind ->List.Forall(Y4m s h hp live kinds)fs ->exists hp2 more ks,YdA t h hp2 more ks/\more r/\ks r=kind/\List.Forall(Y4m t h hp2 more ks)fs.
Proof.
intros(hp2&more&ks&P&In&K&Old&Buf)Frames;exists hp2,more,ks;split;[exact P|split;[exact In|split;[exact K|]]].
induction Frames as[|f fs D Tail IH];constructor;[|exact IH].
destruct f as[q n k l|q n i];cbn[Y4m]in*;destruct D as(L&Tag&B);destruct(Old n L)as(L2&Same);rewrite Same;auto.
Qed.
Lemma YcYL f parent a:w2n(saved_address f)+40<=dimword 64 ->cells(YcYI f parent)a ->w2n(saved_address f)<=w2n a/\w2n a<w2n(saved_address f)+40.
Proof.
destruct f as[q n k l|q n i];intros Cap(off&w&Entry& ->);change(w2n q+40<=dimword 64)in Cap;assert(Small:off<=32)by(repeat destruct Entry as[Eq|Entry];try contradiction;injection Eq as<- <-;lia);cbn[saved_address];rewrite Yq by lia;lia.
Qed.
Lemma YcYM fs low a:List.Forall(fun f=>low<=w2n(saved_address f) /\w2n(saved_address f)+40<=dimword 64)fs ->cells(saved_stack_words fs)a ->low<=w2n a.
Proof.
intros Frames;induction Frames as[|f tail[B Cap]F IH];[intros[]|intros[Here|Later];[pose proof(YcYL _ _ _ Cap Here);lia|exact(IH Later)]].
Qed.
Lemma YcYN fs low(m m':YxU):List.Forall(fun f=>low<=w2n(saved_address f) /\w2n(saved_address f)+40<=dimword 64)fs -> (forall a,low<=w2n a ->m' a=m a) ->holds(saved_stack_words fs)m ->holds(saved_stack_words fs)m'.
Proof.
intros F Keep;apply holds_local;intros a Cell;apply Keep;exact(YcYM _ _ _ F Cell).
Qed.
Lemma YcYO f fs floor(m m':YxU):w2n(saved_address f)+40<=floor ->floor<=dimword 64 ->List.Forall(fun g=>floor<=w2n(saved_address g) /\w2n(saved_address g)+40<=dimword 64)fs -> (forall a,floor<=w2n a ->m' a=m a) ->holds(saved_stack_words fs)m ->holds(YcYI f(YWo fs))m' ->holds(saved_stack_words(f::fs))m'.
Proof.
intros Room Cap F Keep Old New;split;[|split;[exact New|exact(YcYN _ _ _ _ F Keep Old)]].
intros a Here Later;pose proof(YcYL f(YWo fs)a ltac:(lia)Here);pose proof(YcYM _ _ _ F Later);lia.
Qed.
End QaPm.
Module QaPn.
Import Base Classical.
Import words.
Import finite_map alist.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QU QbX QJ QaX.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QgS.
Import lemmas.
Import QoR.
Import Parameters.
Import QoR QaQ.
Import Parameters.
Import QoR QgX QgS QgM.
Import QaX QAT QbX QAr QgV QaPH.
Import QaPk QaPm.
Definition Y2m {F}(s:state 64 F)low fs:=deletion_stack(memory s)low(List.map saved_address fs) /\ List.Forall(fun f=>low<=w2n(saved_address f) /\w2n(saved_address f)+40<=dimword 64)fs/\ holds(saved_stack_words fs)(memory s).
Inductive pending_trie_push:=push_extension_data(node key len:word 64)|push_branch_data(node idx:word 64).
Definition YcYP p:=match p with push_extension_data _ _ _=>true|_=>false end.
Definition YcYQ p q:=match p with push_extension_data n k l=>saved_extension q n k l|push_branch_data n i=>saved_branch q n i end.
Definition YcYR {F}(s:state 64 F)p:=match p with|push_extension_data n k l=>Ya s(strlit "node")n/\Ya s(strlit "seg")k/\Ya s(strlit "sl")l|push_branch_data n i=>Ya s(strlit "node")n/\Ya s(strlit "idx")i end.
Lemma YcYS {F}(s t:state 64 F)p fp sp parent:code s=Yi ->FLOOKUP(globals s)(strlit "scratch_ptr")=Some(ValWord sp) ->FLOOKUP(globals s)(strlit "frame_mem_ptr")=Some(ValWord fp) ->w2n fp<=w2n sp ->Ya s YbB parent ->YcYR s p ->evaluate(YuC(YcYP p),s)=(None,t) ->exists q,Ya t YbB q/\holds(YcYI(YcYQ p q)parent)(memory t).
Proof.
intros C Sp Fp B Top Fields Run;destruct p as[n k l|n i].
- destruct Fields as(N&K&L);destruct(YcXR s t fp sp parent n k l C Sp Fp B Top N K L Run)as(q&T&_&_&_&W);exists q;auto.
- destruct Fields as(N&I);destruct(YcYF s t fp sp parent n i C Sp Fp B Top N I Run)as(q&T&_&_&_&W);exists q;auto.
Qed.
Theorem YcYT {F}(s t:state 64 F)p fp sp fs:code s=Yi ->FLOOKUP(globals s)(strlit "scratch_ptr")=Some(ValWord sp) ->FLOOKUP(globals s)(strlit "frame_mem_ptr")=Some(ValWord fp) ->0<w2n fp<=w2n sp ->Ya s YbB(YWo fs) ->Y2m s(w2n sp)fs ->YcYR s p ->evaluate(YuC(YcYP p),s)=(None,t) ->exists q,Ya t YbB q/\globals t=globals s|+ (strlit "scratch_ptr",ValWord q) /\ w2n fp<=w2n q/\w2n q+40<=w2n sp/\Y2m t(w2n q)(YcYQ p q::fs) /\ (forall a,w2n sp<=w2n a ->memory t a=memory s a).
Proof.
intros C Sp Fp Bound Top(Stack&Ranges&Old)Inputs Run.
assert(PTop:YWo fs=YAV(List.map saved_address fs))by(destruct fs;reflexivity).
assert(Loc:QgS.push_locals s(YcYP p))by(destruct p;cbn[YcYP QgS.push_locals];unfold YcYR in Inputs;destruct Inputs;split;eauto).
destruct(Yb98 _ s t sp fp(List.map saved_address fs)C Sp Fp Bound(eq_rect _(Ya s YbB)Top _ PTop)Stack Loc Run)as(q&Tf&G&Floor&Cap&Next&Keep).
destruct(YcYS s t p fp sp(YWo fs)C Sp Fp ltac:(lia)Top Inputs Run)as(q' &Tf' &Words).
unfold Ya in Tf';rewrite Tf in Tf';injection Tf' as<-.
assert(Addr:saved_address(YcYQ p q)=q)by(destruct p;reflexivity).
exists q;split;[exact Tf|split;[exact G|split;[exact Floor|split;[exact Cap|split;[|exact Keep]]]]].
split;[cbn[List.map];rewrite Addr;exact Next|split].
- constructor;[rewrite Addr;pose proof(w2n_lt sp);lia|].
eapply List.Forall_impl;[|exact Ranges];cbv beta;intros f[Lo Room];split;lia.
- apply(YcYO(YcYQ p q)fs(w2n sp)(memory s)(memory t));[rewrite Addr;exact Cap|pose proof(w2n_lt sp);lia|exact Ranges|exact Keep|exact Old|exact Words].
Qed.
End QaPn.
Module QaPo.
Import Base Classical.
Import words.
Import finite_map alist.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qaf QG QN QT QU QbX QJ QaX.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QQ QgS.
Import lemmas.
Import QoR.
Import Parameters.
Import QoR QaQ.
Import Parameters.
Import QoR QgX QgS QgM.
Import QaX QAT QbX QAr QRE QcN Qai QaKr QaP7 QgV QaPU.
Import QaPm QaPn.
Theorem YcYU {F}(start s t:state 64 F)p h hp live kinds hdr sp fs lower:mapped start ->base_addr start=n2w sourceBase ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->reached QG.entry_call start(YuC(YcYP p))s ->YdA s h hp live kinds ->YcO s hdr ->w2n hdr<=w2n h ->FLOOKUP(globals s)(strlit "scratch_ptr")=Some(ValWord sp) ->Ya s YbB(YWo fs) ->Y2m s(w2n sp)fs ->List.Forall(Y4m s h hp live kinds)fs ->YcYR s p ->Y4m s h hp live kinds(YcYQ p sp) ->evaluate(YuC(YcYP p),s)=(None,t) ->lower<=clock t ->exists q,Ya t YbB q/\Ya t(strlit "go")(n2w 1) /\globals t=globals s|+ (strlit "scratch_ptr",ValWord q) /\ w2n hp<=w2n q/\w2n q+40<=w2n sp/\Y2m t(w2n q)(YcYQ p q::fs) /\ YdA t h hp live kinds/\YcO t hdr/\List.Forall(Y4m t h hp live kinds)(YcYQ p q::fs) /\ (forall k l,YeC s h hp live kinds k l ->YeC t h hp live kinds k l).
Proof.
intros M B Prior Saved At Pool T Low Sp Top Stack Frames Inputs New Run Time.
pose proof(evaluate_clock _ _ _ _ Run)as Clock.
assert(Obs:YcHw(YuC(YcYP p))=true)by(destruct p;reflexivity).
destruct(YcHx start s _ lower M B Prior Saved Obs At ltac:(lia))as(hp0&fp&sp0& (Heap&Fp&S) &Ord).
pose proof Pool as(_&_&_&Hp&_);rewrite Hp in Heap;injection Heap as<-;rewrite Sp in S;injection S as<-.
destruct Ord as(L&Cap&FrameLow&High&_).
pose proof(YN _ _(proj1 M)_ _ At)as C.
assert(Pos:0<w2n fp)by(unfold scratchStart in FrameLow;lia).
destruct(YcYT s t p fp sp fs C Sp Fp ltac:(lia)Top Stack Inputs Run)as(q&R&G&Floor&Room&StackT&Keep).
assert(Loc:QgS.push_locals s(YcYP p))by(destruct p;cbn[YcYP QgS.push_locals];unfold YcYR in Inputs;destruct Inputs;split;eauto).
destruct(YcXC _ s t h hp live kinds hdr fp sp(YWo fs)C Sp Fp ltac:(lia)ltac:(lia)Top Loc Pool T Low Run)as(P&T2&Buf).
assert(Move:forall f,Y4m s h hp live kinds f ->Y4m t h hp live kinds f)by(intros f;destruct f;cbn[Y4m];intuition).
exists q;split;[exact R|split;[exact(YcXl _ _ _ Run)|split;[exact G|split;[lia|split;[exact Room|split;[exact StackT|split;[exact P|split;[exact T2|split;[|exact Buf]]]]]]]]].
constructor;[apply Move;destruct p;exact New|eapply List.Forall_impl;[exact Move|exact Frames]].
Qed.
End QaPo.
Module QaPp.
Import Base Classical.
Import words.
Import finite_map alist.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qaf QG QN QT QU QbX QJ QaX.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QaN QaC Qk6 QQ QgS Qyu QKc.
Import lemmas.
Import QoR.
Import Parameters.
Import QoR QaQ Qr9.
Import Parameters.
Import Qr9 QoR QgX QaC QaN QgS QgM.
Import Qyu QaX QAT QbX QAr QRE QVU QcN Qai QaKr QgV QKc.
Import QaPm QaPn QaPo QaKf Qsr QaPb.
Definition YcYV {F}(t:state 64 F)h hp live kinds hdr node key len level fs j q child:=let frames:=saved_branch q node(n2w j)::fs in j<16/\YfX live child/\Ya t(strlit "node")child/\Ya t(strlit "level")(level+n2w 1)%w/\ Ya t(strlit "go")(n2w 1) /\Ya t YbB q/\Ya t(strlit "key")key/\Ya t(strlit "klen")len/\ FLOOKUP(globals t)(strlit "scratch_ptr")=Some(ValWord q) /\Y2m t(w2n q)frames/\ YdA t h hp live kinds/\YcO t hdr/\List.Forall(Y4m t h hp live kinds)frames/\YeC t h hp live kinds key len.
Theorem YcYW {F}(start s t:state 64 F)h hp live kinds hdr node key len level sp fs lower:mapped start ->base_addr start=n2w sourceBase ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->reached QG.entry_call start YcEj s ->YdA s h hp live kinds ->live node ->kinds node=branch_block ->YeC s h hp live kinds key len ->YcO s hdr ->w2n hdr<=w2n h ->Ya s(strlit "node")node ->Ya s(strlit "key")key ->Ya s(strlit "klen")len ->Ya s(strlit "level")level ->w2n level<w2n len ->FLOOKUP(globals s)(strlit "scratch_ptr")=Some(ValWord sp) ->Ya s YbB(YWo fs) ->Y2m s(w2n sp)fs ->List.Forall(Y4m s h hp live kinds)fs ->evaluate(YcEj,s)=(None,t) ->lower<=clock t ->exists j q,YcYV t h hp live kinds hdr node key len level fs j q(Ylm(memory s)node j).
Proof.
intros M B Prior Saved At Pool In Kind Buf Table Low N K Len Lv Less Sp Top Stack Frames E Time.
destruct(YwI _ _ _ _ _ _ _ _ At E)as(v&u&Read&Hit&Run& ->).
destruct(Ybp6 s _(proj2(YcXz s h hp live kinds key len Buf)_ Less))as(j&Small&Scalar).
rewrite n2w_w2n in Scalar;change(eval s YcEi=Some v)in Read;unfold YcEi in Read;cbn[eval extra.OPT_MMAP]in Read;rewrite K,Lv in Read.
change(eval s(LoadByte(Const(key+(level+n2w 0))%w))=Some v)in Read;rewrite(proj1 WORD_ADD_0),Scalar in Read;injection Read as<-.
set(entry:=set_var(strlit "idx")(ValWord(n2w j))s)in*.
assert(Old:forall k w,k<>strlit "idx" ->Ya s k w ->Ya entry k w)by(intros k w Ne V;unfold entry,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide _);congruence).
assert(Id:Ya entry(strlit "idx")(n2w j))by(unfold entry,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity).
pose proof(Old(strlit "node")node ltac:(discriminate)N)as En.
assert(J:w2n(n2w j:word 64)<16)by(rewrite w2n_n2w,N.mod_small;[exact Small|change(j<18446744073709551616);lia]).
destruct(YcYU start entry u(push_branch_data node(n2w j))h hp live kinds hdr sp fs lower M B Prior Saved Hit Pool Table Low Sp(Old YbB(YWo fs)ltac:(discriminate)Top)Stack Frames(conj En Id)(conj In(conj Kind J))Run Time)as(q&T&Go&G&Floor&Room&StackU&P&Tab&Data&Keep).
pose proof Pool as(_&_&_&Hp&_&_&_&_&_&_&_&Blocks&Graph&_).
pose proof(evaluate_clock _ _ _ _ Run)as Clock.
destruct(YcHx start entry(YuC false)lower M B Prior Saved eq_refl Hit ltac:(change(lower<=clock u)in Time;lia))as(base&fp&sp0& (Heap&Fp&S) &O).
change(FLOOKUP(globals s)(strlit "heap_ptr")=Some(ValWord base))in Heap;rewrite Hp in Heap;injection Heap as<-.
change(FLOOKUP(globals s)(strlit "scratch_ptr")=Some(ValWord sp0))in S;rewrite Sp in S;injection S as<-.
destruct O as(_&Hcap&Fcap&Space&_);pose proof(proj1 Blocks node In)as Fit;rewrite Kind in Fit;cbn[Yc6]in Fit.
pose proof(YcG2 entry u node(n2w j)(YWo fs)sp fp(YN _ _(proj1 M)_ _ Hit)Sp Fp Space(Old YbB(YWo fs)ltac:(discriminate)Top)En Id J ltac:(lia)Run)as Child.
rewrite w2n_n2w,N.mod_small in Child by(change(j<18446744073709551616);lia).
pose proof(proj2(Graph node In))as Edge;rewrite Kind in Edge;specialize(Edge j Small).
pose proof(YcEx entry u level(Old(strlit "level")level ltac:(discriminate)Lv)Run)as Level.
assert(Stay:forall k w,k<>strlit "idx" ->framed k(YuC false)=true ->Ya s k w ->Ya u k w).
{ intros k w Ne Frame V;unfold Ya;rewrite(Ybg k _ Frame _ _ _ Run Logic.I);apply Old;assumption. }
exists j,q;cbv zeta;unfold YcYV;cbv zeta.
split;[exact Small|split;[exact Edge|split;[apply YcJ;[discriminate|exact Child]|split;[apply YcJ;[discriminate|exact Level]|split;[apply YcJ;[discriminate|exact Go]|split;[apply YcJ;[discriminate|exact T]|split;[apply YcJ;[discriminate|exact(Stay(strlit "key")key ltac:(discriminate)eq_refl K)]|split;[apply YcJ;[discriminate|exact(Stay(strlit "klen")len ltac:(discriminate)eq_refl Len)]|]]]]]]]].
split;[change(FLOOKUP(globals u)(strlit "scratch_ptr")=Some(ValWord q));rewrite G,FLOOKUP_UPDATE;reflexivity|exact(conj StackU(conj P(conj Tab(conj Data(Keep _ _ Buf)))))].
Qed.
End QaPp.
Module QaPq.
Import Base Classical.
Import words.
Import finite_map alist.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QU QbX QJ QaX.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import lemmas.
Import Quu QoR.
Import Parameters.
Import QoR QaQ.
Import Parameters.
Import QoR QgX QgM.
Import QSg QaX QAT QaO QbX QAr QgV.
Definition YcYX:=match YcHE with If _ _(If _ _ arm)=>arm|_=>panLang.Skip end.
Lemma YcYY {F}(s t:state 64 F)node keylen:Ya s(strlit "level")keylen ->Ya s(strlit "klen")keylen ->Ya s(strlit "node")node ->memory s(node+n2w 168)%w=panSem.Word(n2w 0) ->evaluate(YcYX,s)=(None,t) ->t=set_var(strlit "res")(ValWord node)s.
Proof.
intros Level Len N Cell Run.
let g:=eval hnf in YcYX in change(evaluate(g,s)=(None,t))in Run.
lazymatch type of Run with evaluate(If ?g _ _,_)=_=>assert(G:eval s g=Some(ValWord(n2w 1)))by(cbn[eval];rewrite Level,Len;cbn[ValWord asm.word_cmp];rewrite(proj2(bool_decide_spec _)eq_refl);reflexivity);rewrite(Yrw _ _ _ _ G)in Run end.
rewrite evaluate_eqn in Run;cbn[evaluate_body]in Run.
lazymatch type of Run with context[eval s(Cmp _ ?x _)]=>set(field:=x)in*end.
cbn[eval]in Run;fold field in Run;destruct(eval s field)as[v|]eqn:Read;[|discriminate Run].
pose proof(YxK s node 168(n2w 0)v N Cell Read)as ->.
change(evaluate(Assign Local(strlit "res")(Var Local(strlit "node")),s)=(None,t))in Run.
exact(YMR _ _ _ _ _ N Run).
Qed.
End QaPq.
Module QaPr.
Import Base Classical.
Import words.
Import finite_map alist.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QU QbX QJ QaX.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QQ.
Import lemmas.
Import QoR.
Import Parameters.
Import QoR QaQ Qr9 QyY.
Import Parameters.
Import Qr9 QoR QgM.
Import QaX QAT QbX QAr QRE QgV.
Import QmU.
Import Qa7S Qfj QZ.
Lemma YcYZ {F}(s:state 64 F)h hp live kinds node j val ck:mapped s ->YdA s h hp live kinds ->live node ->kinds node=branch_block ->Ya s(strlit "node")node ->Ya s(strlit "idx")(n2w j) ->j<16 ->eval s(panLang.Load One Yb9u)=Some val ->eval(set_var(strlit "child")val s)(panLang.Load One(increment(strlit "child")(n2w 0)))=Some ck ->exists child,val=ValWord child/\live child/\child<>n2w 0/\ memory s(slot_address node j)=panSem.Word child/\ck=Val(memory s child) /\ theWord(memory s child)=Ynl(kinds child).
Proof.
intros(_&M) (_&_&_&_&_&_&_&_&_&_&_&_&Graph&_)In K Node Idx Small Read Kind.
set(one:=set_var(strlit "child")val s)in*.
assert(V:FLOOKUP(locals one)(strlit "child")=Some val)by(unfold one;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity).
cbn[eval increment extra.OPT_MMAP]in Kind;rewrite V in Kind;destruct val as[[child] | | ];try discriminate Kind.
change(mem_load One(child+(n2w 0+n2w 0))%w(memaddrs one) (memory one) (structs one)=Some ck)in Kind;rewrite !(proj1 WORD_ADD_0)in Kind.
assert(A:eval s Yb9u=Some(ValWord(node+n2w(32+j*8))%w)).
{ unfold Yb9u,named;cbn[eval extra.OPT_MMAP];rewrite Node,Idx.
change(Some(ValWord(node+(n2w 32+((n2w j*n2w 8)+n2w 0)))%w)=Some(ValWord(node+n2w(32+j*8))%w)).
rewrite(proj1 WORD_ADD_0),word_mul_n2w,word_add_n2w;reflexivity. }
pose proof(YlY s Yb9u _ child A Read)as Slot.
cbn[mem_load mem_load_f is_wf_shape]in Kind;destruct(classical_dec _)as[Dom|];[|discriminate Kind].
change(memaddrs s child)in Dom;rewrite M in Dom.
assert(Non:child<>n2w 0)by(intro E;subst child;destruct(YDy _ Dom)as[Bad _];change(sourceBase<=0)in Bad;unfold sourceBase in Bad;lia).
destruct(Graph node In)as(_&Edges);rewrite K in Edges;specialize(Edges j Small).
change(YfX live(theWord(memory s(node+n2w(32+j*8))%w)))in Edges;rewrite Slot in Edges.
destruct Edges as[Bad|Member];[contradiction|].
change(Some(Val(memory s child))=Some ck)in Kind;injection Kind as<-.
exists child;split;[reflexivity|split;[exact Member|split;[exact Non|split;[exact Slot|split;[reflexivity|exact(proj1(Graph child Member))]]]]].
Qed.
End QaPr.
Module QaPs.
Import Base Classical.
Import words.
Import finite_map alist.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QU QbX QJ QaX.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QQ.
Import lemmas.
Import QoR.
Import Parameters.
Import QoR QaQ.
Import Parameters.
Import QoR QgM.
Import QaX QAT QbX QAr QRE QgV.
Import Qa7S QB3 QaPr Qa7R Qa6q Qsg.
Theorem YcYa {F}root(start s t:state 64 F)h hp live kinds node j ret:mapped s ->YdA s h hp live kinds ->live node ->kinds node=branch_block ->Ya s(strlit "node")node ->Ya s(strlit "idx")(n2w j) ->j<16 ->reached root start Yb9t s ->evaluate(Yb9t,s)=(Some(panSem.Return ret),t) ->exists child entry last,live child/\child<>n2w 0/\kinds child<>hashed_block/\ entry=set_var(strlit "ck")(ValWord(Ynl(kinds child)))(set_var(strlit "child")(ValWord child)s) /\ reached root start Yb9P entry/\evaluate(Yb9P,entry)=(Some(panSem.Return ret),last) /\ t=set_locals(locals t)last.
Proof.
intros M Pool In K N Id Small Site E.
destruct(declaration_return_frame _ _ _ _ _ _ _ _ _ Site E)as(val&u&Read&_&At&R& ->).
destruct(declaration_return_frame _ _ _ _ _ _ _ _ _ At R)as(ck&last&TagRead&_&Hit&Body& ->).
destruct(YcYZ s h hp live kinds node j val ck M Pool In K N Id Small Read TagRead)as(child& -> &Member&Non&Slot& -> &Tag).
set(one:=set_var(strlit "child")(ValWord child)s)in*.
set(entry:=set_var(strlit "ck")(Val(memory s child))one)in*.
pose proof(Yb7B _ _ _ entry last ret(proj1 M)Body)as G.
assert(V:FLOOKUP(locals entry)(strlit "ck")=Some(Val(memory s child)))by(unfold entry;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity).
pose proof G as Test;cbn[eval]in Test;rewrite V in Test.
destruct(memory s child)as[w]eqn:Cell.
change(w=Ynl(kinds child))in Tag;subst w.
assert(NotHash:kinds child<>hashed_block)by(intro H;rewrite H in Test;discriminate Test).
assert(Reach:reached root start Yb9P entry).
{ eapply reached_child;[exact Hit|apply seq_right_run;rewrite(evaluate_eqn(If _ _ _));cbn[evaluate_body];rewrite G;reflexivity]. }
exists child,entry,last;split;[exact Member|split;[exact Non|split;[exact NotHash|split;[unfold entry;try rewrite Cell;reflexivity|split;[exact Reach|split;[exact(after_mpt_guard _ _ _ entry last ret(proj1 M)Body)|reflexivity]]]]]].
Qed.
End QaPs.
Module QaPt.
Import Base Classical.
Import words.
Import finite_map alist.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QG QN QT QbX QJ QaX.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QaC.
Import lemmas.
Import QoR.
Import Parameters.
Import QoR QaQ.
Import Parameters.
Import QoR QaC QgM.
Import QaX QAT QbX QAr QgV.
Import Qep.
Lemma YcYb {F}k sh f args a b q root(start s t:state 64 F)ret:reached root start(DecCall k sh f args(Seq(StoreByte a b)q))s ->evaluate(DecCall k sh f args(Seq(StoreByte a b)q),s)=(Some(panSem.Return ret),t) ->exists mid last,evaluate(DecCall k sh f args(StoreByte a b),s)=(None,YcX s mid k) /\ reached root start q mid/\evaluate(q,mid)=(Some(panSem.Return ret),last) /\t=YcX s last k/\ exists vs pc ls rt val z,extra.OPT_MMAP(eval s)args=Some vs/\lookup_code(code s)f vs=Some(pc,(ls,rt)) /\ evaluate(pc,set_locals ls(dec_clock s))=(Some(panSem.Return val),z) /\evaluate(StoreByte a b,set_var k val(set_locals(locals s)z))=(None,mid).
Proof.
intros Site E;rewrite evaluate_eqn in E;cbn[evaluate_body]in E.
destruct(extra.OPT_MMAP _ _)as[vs|]eqn:A;[|discriminate E].
destruct(lookup_code _ _ _)as[[pc[ls rt]]|]eqn:L;[|discriminate E].
destruct(clock s=?0)eqn:Tick;[discriminate E|];rewrite fix_clock_evaluate in E.
destruct(evaluate(pc,_))as[[r|]z]eqn:Call;[destruct r|];try discriminate E.
destruct(_&&_)%bool eqn:Sh;[|discriminate E].
destruct(evaluate(Seq(StoreByte a b)q,_))as[r last]eqn:Body;injection E as -> <-.
destruct(Yb9Y _ _ _ _ _ _ Body)as(mid&Byte&Tail).
assert(Enter:entry_call s f args pc ls rt)by(exists vs;split;[exact A|split;[exact L|apply N.eqb_neq;exact Tick]]).
assert(Hit:reached root start q mid).
{ eapply reached_child;[eapply reached_child;[exact Site|apply Bool.andb_true_iff in Sh as[S T];apply bool_decide_spec in S,T;eapply continuation_run;eassumption]|apply seq_right_run;exact Byte]. }
exists mid,last;split;[|split;[exact Hit|split;[exact Tail|split;[reflexivity|exists vs,pc,ls,rt,v,z;repeat first[assumption|split]]]]].
rewrite evaluate_eqn;cbn[evaluate_body];rewrite A,L,Tick,fix_clock_evaluate,Call,Sh,Byte;reflexivity.
Qed.
End QaPt.
Module QaPu.
Import Base Classical.
Import words.
Import finite_map alist.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QU QbX QJ QaX.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import lemmas.
Import QoR.
Import Parameters.
Import QoR QaQ.
Import Parameters.
Import QoR QgM.
Import QaX QAT QbX QAr QRE QVU QgV.
Import QmU.
Import alignment.
Import QaPa Qbe QVU QAT.
Lemma YcYc {F}(s t:state 64 F)(h hp next:word 64)live kinds j:Ya s(strlit "nib")hp ->Ya s(strlit "idx")(n2w j) ->j<16 ->w2n h+16<=w2n hp ->aligned 3 hp ->w2n hp+8<=w2n next ->YjO(w2n hp)live kinds ->evaluate(StoreByte(named "nib")(named "idx"),s)=(None,t) ->YeC t h next live kinds hp(n2w 1) /\locals t=locals s/\globals t=globals s/\ Yeh s t(w2n hp)8.
Proof.
intros N I Small Low Align Fit Blocks Run.
assert(Size:w2n(n2w j:word 64)<16)by(rewrite w2n_n2w,N.mod_small;[exact Small|change(j<18446744073709551616);lia]).
destruct(Ybp5 s t(named "nib") (named "idx")hp(n2w j)N I Size Run)as(Byte&_).
split;[|exact(YG3(named "nib") (named "idx")s t hp(w2n hp)8 N ltac:(lia)Run)].
apply(YcXy t h hp next live kinds(n2w 1)Low Align Blocks).
split;[change(w2n hp+1<=w2n next);lia|].
intros i B;change(i<1)in B;assert(i=0)by lia;subst i;rewrite(proj1 WORD_ADD_0);exact Byte.
Qed.
End QaPu.
Module QaPv.
Import Base Classical.
Import words.
Import finite_map alist.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QU QbX QJ QaX Qad.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QaC.
Import lemmas.
Import QoR.
Import Parameters.
Import QoR QaQ.
Import Parameters.
Import QoR Qar QaC QgM.
Import QaX QAT QbX QAr QRE QcN QgV.
Import QmU.
Import alignment.
Import Qa4 QaPu QaPa Qbe Qiw Qad Qar.
Definition YcYd:prog 64:=DecCall(strlit "nib")One(strlit "alloc")[Const(n2w 8)](StoreByte(named "nib")(named "idx")).
Theorem YcYe {F}(s t:state 64 F)h hp fp sp live kinds hdr j:code s=Yi ->YaH s hp fp sp ->YbD hp fp sp ->YdA s h hp live kinds ->YcO s hdr ->w2n hdr<=w2n h ->Ya s(strlit "idx")(n2w j) ->j<16 ->evaluate(YcYd,s)=(None,t) ->let next:=Yac hp(n2w 8)in YdA t h next live kinds/\YcO t hdr/\YeC t h next live kinds hp(n2w 1) /\ (forall addr,scratchStart<=w2n addr ->memory t addr=memory s addr) /\ (forall addr,w2n addr+8<=w2n hp ->memory t addr=memory s addr).
Proof.
cbv zeta;intros C P O Pool Table Low Id Small E.
pose proof Pool as(out&dst&sec&_&_&_&Room&_&_&_&_&Blocks&_).
pose proof O as(_&_&_&_&_&Align&_).
pose proof E as Run;destruct(Yhn _ _ _ _ _ _ _ E)as(args&pc&ls&rt&val&z&mid& [= <-] &L&Alloc&Byte& ->).
rewrite C in L;destruct(YAE _ _ _ _(dec_clock s)z hp fp sp val C P O L Alloc)as(-> &Fit&Pz&Oz&Mem).
change(w2n hp+8<=w2n(Yac hp(n2w 8)))in Fit.
lazymatch type of Byte with evaluate(_,?st)=_=>set(entry:=st)in*end.
assert(N:Ya entry(strlit "nib")hp/\Ya entry(strlit "idx")(n2w j))by(unfold entry,Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;auto).
destruct N as(N&I).
destruct(YcYc entry mid h hp(Yac hp(n2w 8))live kinds j N I Small Room Align Fit Blocks Byte)as(Buf&_&G&Around).
set(final:=YcX s mid(strlit "nib"))in*.
assert(Gf:forall k,List.In k[strlit "mpt_hash_scratch";strlit "mpt_key_scratch";strlit "bs"] ->FLOOKUP(globals final)k=FLOOKUP(globals s)k).
{ intros k Member;refine(YbU k _(YbM k 6)_ _ s final _ C Run).
destruct Member as[<-|[<-|[<-|[]]]];vm_compute;reflexivity. }
assert(Keep:forall a,w2n a+8<=w2n hp \/w2n hp+8<=w2n a ->memory final a=memory s a)by(intros a B;change(memory mid a=memory s a);rewrite(Around a B);change(memory z a=memory s a);rewrite Mem;reflexivity).
assert(Hp:FLOOKUP(globals final)(strlit "heap_ptr")=Some(ValWord(Yac hp(n2w 8))))by(change(FLOOKUP(globals mid)(strlit "heap_ptr")=Some(ValWord(Yac hp(n2w 8))));rewrite G;exact(proj1 Pz)).
split;[apply(YcXx s final h hp(Yac hp(n2w 8))live kinds _ _ Pool Align ltac:(lia)Run Hp);[intros k[<-|[<-|[]]];apply Gf;cbn;tauto|intros;apply Keep;left;assumption]|].
split;[apply(YqT s final hdr hdr Table(N.le_refl _));[apply Gf;cbn;tauto|exact(proj1(evaluate_invariants _ _ _ _ Run))|intros;apply Keep;left;lia]|].
split;[exact Buf|split;intros a B;apply Keep;[right;destruct Oz as(_&Cap&Fp&_);lia|left;exact B]].
Qed.
End QaPv.
Module QaPw.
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
Import QaM Qar Qwt Qav QG Qlc QiZ QCF Quj QAR Qf7.
Import FrameIterationWork Qa3.
Import QCl Qai Qcc Qa7R.
Definition YcYf(p:prog 64):bool:=match p with|DecCall k _ f _(Seq(StoreByte _ _)_) =>bool_decide(k=strlit "nib") &&bool_decide(f=strlit "alloc") |_=>false end.
Example collapse_nibble_excludes_writers:forallb(YaD YcYf Ynx)(functions guestAst)=true.
Proof. vm_compute;reflexivity. Qed.
Example collapse_nibble_excludes_initializers:forallb(YaD YcYf Ykd)(functions guestAst)=true.
Proof. vm_compute;reflexivity. Qed.
Theorem YcYg {F}(s u:state 64 F)lower:mapped s ->base_addr s=n2w sourceBase ->YC QG.entry_call s lower ->YB QG.entry_call s lower ->reached QG.entry_call s Yb9P u ->lower<=clock u ->YZ u.
Proof.
intros M B Early Saved At Bound.
apply(Yld YcYf s u Yb9P lower collapse_nibble_excludes_writers collapse_nibble_excludes_initializers);try assumption;try reflexivity.
Qed.
End QaPw.
Module QaPx.
Import Base Classical.
Import words.
Import finite_map alist.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qaf QG QN QT QU QbX QJ QaX Qad.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QaC QQ.
Import lemmas.
Import QoR.
Import Parameters.
Import QoR QaQ.
Import Parameters.
Import QoR QaC QgM.
Import QaX QAT QbX QAr QRE QcN Qai QgV.
Import QmU.
Import QaPt Qa7R QaPv Qbe Qiw QaPw.
Definition YcYh:=match Yb9P with DecCall _ _ _ _(Seq _ tail)=>tail|_=>panLang.Skip end.
Theorem YcYi {F}(start s t:state 64 F)h hp live kinds hdr j ret lower:mapped start ->base_addr start=n2w sourceBase ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->reached QG.entry_call start Yb9P s ->YdA s h hp live kinds ->YcO s hdr ->w2n hdr<=w2n h ->Ya s(strlit "idx")(n2w j) ->j<16 ->evaluate(Yb9P,s)=(Some(panSem.Return ret),t) ->lower<=clock t ->let next:=Yac hp(n2w 8)in exists mid last,reached QG.entry_call start YcYh mid/\evaluate(YcYh,mid)=(Some(panSem.Return ret),last) /\ locals mid=(locals s|+ (strlit "nib",ValWord hp)) /\YdA mid h next live kinds/\ YcO mid hdr/\YeC mid h next live kinds hp(n2w 1) /\ (forall addr,scratchStart<=w2n addr ->memory mid addr=memory s addr) /\ (forall addr,w2n addr+8<=w2n hp ->memory mid addr=memory s addr) /\t=YcX s last(strlit "nib").
Proof.
cbv zeta;intros M Base Prior Saved Site Pool Table Low Id Small E Time.
pose proof(evaluate_clock _ _ _ _ E)as Bound;pose proof(YN _ _(proj1 M)_ _ Site)as C.
destruct(YcYg start s lower M Base Prior Saved Site ltac:(lia))as(hp0&fp&sp&Ptr&Ord).
pose proof Pool as(out&dst&sec&H&_);pose proof(proj1 Ptr)as H0;rewrite H in H0;injection H0 as<-.
destruct(YcYb _ _ _ _ _ _ _ _ _ _ _ _ Site E)as(mid&last&Prefix&Hit&Tail&End&vs&pc&ls&rt&val&z& [= <-] &L&Alloc&Byte).
destruct(YcYe s _ h hp fp sp live kinds hdr j C Ptr Ord Pool Table Low Id Small Prefix)as(P&T&B&High&Below).
rewrite C in L;destruct(YAE _ _ _ _(dec_clock s)z hp fp sp val C Ptr Ord L Alloc)as(-> &_).
lazymatch type of Byte with evaluate(_,?st)=_=>set(entry:=st)in Byte end.
assert(N:Ya entry(strlit "nib")hp)by(unfold entry,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity).
destruct(YG3(named "nib")(named "idx")entry mid hp(w2n hp)8 N ltac:(lia)Byte)as(Loc&_).
exists mid,last;split;[exact Hit|split;[exact Tail|split;[exact Loc|exact(conj P(conj T(conj B(conj High(conj Below End)))) )]]].
Qed.
End QaPx.
Module QaPy.
Import Base Classical.
Import words.
Import finite_map alist.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qaf QG QN QT QU QbX QJ QaX Qad.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QQ.
Import lemmas.
Import QoR.
Import Parameters.
Import QoR QaQ Qr9.
Import Parameters.
Import Qr9 QoR QgM.
Import QaX QAT QbX Q0W Qax QAr QRE QcN Q8T QgV.
Import QaLa QaMO.
Theorem YcYj {F}(start s t:state 64 F)h hp live kinds hdr nib len child ret:mapped start ->base_addr start=n2w sourceBase ->reached QG.entry_call start(Yh guestFn_node_new_ext)s ->YdA s h hp live kinds ->YeC s h hp live kinds nib len ->w2n hdr<=w2n h ->YcO s hdr ->Ya s(strlit "nib")nib ->Ya s(strlit "nlen")len ->Ya s(strlit "child")child ->YfX live child ->evaluate(Yh guestFn_node_new_ext,s)=(Some(panSem.Return ret),t) ->ret=ValWord hp/\path_returned_root t h hp/\YcO t hdr/\(forall addr,scratchStart<=w2n addr ->memory t addr=memory s addr).
Proof.
intros M B Site Pool Buf Low Table N L Ch In Run.
destruct(YcLa start s t h hp live kinds nib len child ret M B Site Pool Buf N L Ch In Run)as(R&P).
pose proof Pool as(out&dst&sec&Hp&_&_&Room&_).
destruct(YN3 start s(Yh guestFn_node_new_ext)M B eq_refl Site)as(base&Ptr&_&Cap&_);rewrite Hp in Ptr;injection Ptr as<-.
assert(Sc:YAw(List.map strlit["nib";"nlen";"child"])s)by(intros k[<-|[<-|[<-|[]]]];eexists;eassumption).
destruct(YaAN s t hp ret(YN _ _(proj1 M)_ _ Site)Hp Cap Sc Run)as(_&Size&Limit&G&Mem).
split;[exact R|split;[exact P|split;[apply(YqT s t hdr hdr Table(N.le_refl _));[rewrite G,FLOOKUP_UPDATE;reflexivity|exact(proj1(evaluate_invariants _ _ _ _ Run))|intros;apply Mem;left;lia]|]]].
intros addr Bound;apply Mem;right;change(w2n(Yac hp(n2w 56))<=scratchStart)in Limit;lia.
Qed.
Theorem YcYk {F}(start s t:state 64 F)h hp live kinds hdr x y z nib len child ret:let args:=[x;y;z]in let call:=panLang.Call None(strlit "node_new_ext")args in mapped start ->base_addr start=n2w sourceBase ->reached QG.entry_call start call s ->YdA s h hp live kinds ->YeC s h hp live kinds nib len ->w2n hdr<=w2n h ->YcO s hdr ->YfX live child ->eval s x=Some(ValWord nib) ->eval s y=Some(ValWord len) ->eval s z=Some(ValWord child) ->evaluate(call,s)=(Some(panSem.Return ret),t) ->ret=ValWord hp/\path_returned_root t h hp/\YcO t hdr/\(forall addr,scratchStart<=w2n addr ->memory t addr=memory s addr).
Proof.
intros args call M B At Pool Buf Low Table Valid X Y Z E.
destruct(YcJx s t _ args ret E)as(vs&pc&ls&rt&u&A&L&Run&MG).
assert(Tick:clock s<>0).
{ intro Zero;unfold call in E;rewrite evaluate_eqn in E;cbn[evaluate_body]in E;rewrite A,L,Zero in E;discriminate. }
assert(Site:reached QG.entry_call start pc(set_locals ls(dec_clock s))).
{ eapply reached_child;[exact At|apply called_run with(rt:=rt);exists vs;tauto]. }
assert(End:t=set_locals(locals t)u).
{ unfold call in E;rewrite evaluate_eqn in E;cbn[evaluate_body]in E;rewrite A,L,(proj2(N.eqb_neq _ _)Tick),fix_clock_evaluate,Run in E.
destruct(negb _)in E;[discriminate|];injection E as<-;reflexivity. }
unfold args in A;cbn[extra.OPT_MMAP]in A;rewrite X,Y,Z in A;injection A as<-.
assert(D:FLOOKUP Yi(strlit "node_new_ext")=Some([(strlit "nib",One);(strlit "nlen",One);(strlit "child",One)],(Yh guestFn_node_new_ext,One)))by(vm_compute;reflexivity).
unfold lookup_code in L;rewrite(YN _ _(proj1 M)_ _ At),D in L;destruct(_&&_)%bool in L;[injection L as<- <- <-|discriminate L].
lazymatch type of Run with evaluate(_,?st)=_=>set(entry:=st)in*end.
assert(N:Ya entry(strlit "nib")nib/\Ya entry(strlit "nlen")len/\Ya entry(strlit "child")child).
{ unfold entry,Ya;cbn[set_locals locals list.ZIP list.MAP List.map];rewrite !FLOOKUP_FUPDATE_LIST;repeat split. }
destruct N as(N&Len&Ch).
destruct(YcYj start entry u h hp live kinds hdr nib len child ret M B Site Pool Buf Low Table N Len Ch Valid Run)as(R&P&T&Mem).
rewrite End;exact(conj R(conj P(conj T Mem))).
Qed.
End QaPy.
Module QaPz.
Import Base Classical.
Import words.
Import finite_map alist.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QG QN QT QU QbX QJ QaX.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QQ.
Import lemmas.
Import QoR.
Import Parameters.
Import QoR QaQ.
Import Parameters.
Import QoR QgX QgM.
Import QaX QAT QbX QAr QRE QcN Q8T QgV.
Import QmU.
Import QIW QaPy QaPx Qa7R.
Theorem YcYl {F}(start s t:state 64 F)h hp live kinds hdr nib child ret:mapped start ->base_addr start=n2w sourceBase ->reached QG.entry_call start YcYh s ->YdA s h hp live kinds ->YeC s h hp live kinds nib(n2w 1) ->YcO s hdr ->w2n hdr<=w2n h ->live child ->Ya s(strlit "nib")nib ->Ya s(strlit "child")child ->Ya s(strlit "ck")(Ynl(kinds child)) ->evaluate(YcYh,s)=(Some(panSem.Return ret),t) -> (kinds child=branch_block/\ret=ValWord hp/\path_returned_root t h hp/\YcO t hdr/\(forall a,scratchStart<=w2n a ->memory t a=memory s a)) \/ (kinds child<>branch_block/\reached QG.entry_call start Yb9Q s/\evaluate(Yb9Q,s)=(Some(panSem.Return ret),t)).
Proof.
intros M B At Pool Buf T Low In N Ch K E.
let code:=eval hnf in YcYh in change(reached QG.entry_call start code s)in At;change(evaluate(code,s)=(Some(panSem.Return ret),t))in E.
lazymatch type of E with evaluate(Seq(If ?g ?call panLang.Skip)?q,_)=_=>set(guard:=g)in*;set(ext:=call)in*;change q with Yb9Q in*end.
pose proof(reached_child _ _ _ _ _ _ At(seq_left_run _ _ _))as Test.
destruct(decide(kinds child=branch_block))as[Kind|Kind].
- assert(G:eval s guard=Some(ValWord(n2w 1)))by(unfold guard;cbn[eval];rewrite K,Kind;reflexivity).
pose proof(reached_child _ _ _ _ _ _ Test(branch_run _ _ _ _ _ G))as Hit.
rewrite evaluate_eqn in E;cbn[evaluate_body]in E;rewrite fix_clock_evaluate,(Yrw _ _ _ _ G)in E.
destruct(evaluate(ext,s))as[[r|]u]eqn:Run;[injection E as -> <-|exfalso;exact(Yb9a _ _ _ _ Run)].
left;split;[exact Kind|eapply(YcYk start s u h hp live kinds hdr(named "nib")(Const(n2w 1))(named "child")nib(n2w 1)child ret);[exact M|exact B|exact Hit|exact Pool|exact Buf|exact Low|exact T|right;exact In|exact N|reflexivity|exact Ch|exact Run]].
- assert(G:eval s guard=Some(ValWord(n2w 0)))by(unfold guard;cbn[eval];rewrite K;destruct(kinds child);try reflexivity;contradiction).
assert(Skip:evaluate(If guard ext panLang.Skip,s)=(None,s))by(rewrite evaluate_eqn;cbn[evaluate_body];rewrite G;reflexivity).
right;split;[exact Kind|split;[eapply reached_child;[exact At|apply seq_right_run;exact Skip]|rewrite evaluate_eqn in E;cbn[evaluate_body]in E;rewrite fix_clock_evaluate,Skip in E;exact E]].
Qed.
End QaPz.
Module QaQ0.
Import Base Classical.
Import words.
Import finite_map alist.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QG QN QT QU QbX QJ QaX.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QQ.
Import lemmas.
Import QoR.
Import Parameters.
Import QoR QaQ.
Import Parameters.
Import QoR QgX QgM.
Import QaX QAT QbX QAr Q61 QRE QcN Q8T QgV.
Import QmU.
Import Qny QaLa QIW Qa7R QaPe QaPy.
Definition YcYm:=match Yb9Q with DecCall _ _ _ _ q=>q|_=>panLang.Skip end.
Definition YcYn:exp 64:=Op asm.Add[Const(n2w 1);Yb9R].
Theorem YcYo {F}(start s t:state 64 F)h hp live kinds hdr cat child bl ret:mapped start ->base_addr start=n2w sourceBase ->reached QG.entry_call start YcYm s ->YdA s h hp live kinds ->YeC s h hp live kinds cat(n2w 1+bl)%w ->YcO s hdr ->w2n hdr<=w2n h ->live child ->Yu4(kinds child) ->Ya s(strlit "child")child ->Ya s(strlit "ck")(Ynl(kinds child)) ->Ya s(strlit "cat")cat ->eval s Yb9R=Some(ValWord bl) ->evaluate(YcYm,s)=(Some(panSem.Return ret),t) ->ret=ValWord hp/\path_returned_root t h hp/\YcO t hdr/\(forall a,scratchStart<=w2n a ->memory t a=memory s a).
Proof.
intros M B At Pool Buf Table Low In Kind Ch K Cat Len E.
assert(Sum:eval s YcYn=Some(ValWord(n2w 1+bl)%w)).
{ unfold YcYn;cbn[eval];fold Yb9R;cbn[extra.OPT_MMAP];rewrite Len;change(Some(ValWord(n2w 1+(bl+n2w 0))%w)=Some(ValWord(n2w 1+bl)%w));rewrite(proj1 WORD_ADD_0);reflexivity. }
let p:=eval hnf in YcYm in change(reached QG.entry_call start p s)in At;change(evaluate(p,s)=(Some(panSem.Return ret),t))in E.
lazymatch type of E with evaluate(Seq(If ?g ?call panLang.Skip)?q,_)=_=>set(guard:=g)in*;set(leaf:=call)in*;set(ext:=q)in*end.
destruct Kind as[Kind|Kind];rewrite Kind in K.
- assert(G:eval s guard=Some(ValWord(n2w 1)))by(unfold guard;cbn[eval];rewrite K;reflexivity).
pose proof(reached_child _ _ _ _ _ _ At(seq_left_run _ _ _))as Test.
pose proof(reached_child _ _ _ _ _ _ Test(branch_run _ _ _ _ _ G))as Hit.
rewrite evaluate_eqn in E;cbn[evaluate_body]in E;rewrite fix_clock_evaluate,(Yrw _ _ _ _ G)in E.
destruct(evaluate(leaf,s))as[[r|]u]eqn:Run;[injection E as -> <-|exfalso;exact(Yb9a _ _ _ _ Run)].
unfold leaf in Run;lazymatch type of Run with evaluate(panLang.Call None _[?x;?y;?v;?n],_)=_=>exact(YcY4 start s u h hp live kinds hdr x y v n cat(n2w 1+bl)%w ret M B Hit Pool Buf Low Table Cat Sum Run)end.
- assert(G:eval s guard=Some(ValWord(n2w 0)))by(unfold guard;cbn[eval];rewrite K;reflexivity).
assert(Skip:evaluate(If guard leaf panLang.Skip,s)=(None,s))by(rewrite evaluate_eqn;cbn[evaluate_body];rewrite G;reflexivity).
pose proof(reached_child _ _ _ _ _ _ At(seq_right_run _ _ _ _ Skip))as Hit.
rewrite evaluate_eqn in E;cbn[evaluate_body]in E;rewrite fix_clock_evaluate,Skip in E.
unfold ext in E;destruct(YcJx s t _ _ ret E)as(vs&pc&ls&rt&u&Args&_).
change(extra.OPT_MMAP(eval s)[named "cat";YcYn;panLang.Load One(increment(strlit "child")(n2w 48))]=Some vs)in Args.
change(eval s(named "cat")=Some(ValWord cat))in Cat;cbn[extra.OPT_MMAP]in Args;rewrite Cat,Sum in Args.
destruct(eval s(panLang.Load One _))as[val|]eqn:Read;try discriminate Args.
destruct(memory s(child+n2w 48)%w)as[grand]eqn:Cell.
pose proof(YsQ s(strlit "child")child 48 grand val Ch Cell Read)as ->.
pose proof Pool as(_&_&_&_&_&_&_&_&_&_&_&_&Graph&_).
destruct(Graph child In)as(_&Edges);rewrite Kind in Edges;cbn[YET]in Edges;rewrite Cell in Edges.
lazymatch type of E with evaluate(panLang.Call None _[?x;?y;?z],_)=_=>exact(YcYk start s t h hp live kinds hdr x y z cat(n2w 1+bl)%w grand ret M B Hit Pool Buf Low Table Edges Cat Sum Read E)end.
Qed.
End QaQ0.
Module QaQ1.
Import Base Classical.
Import words.
Import finite_map alist.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qaf QG QN QT QU QbX QJ QaX Qad.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QaC QQ.
Import lemmas.
Import QoR.
Import Parameters.
Import QoR QaQ Qaa.
Import Parameters.
Import QoR QaC QgM.
Import QaX QAT QbX QAr Q61 QRE QLW QcN Q8T Qai QgV.
Import QaPc QmU Qny Qa6o QaPg Qa7R QaQ0.
Theorem YcYp {F}(start s t:state 64 F)h hp live kinds hdr seg child ret lower:mapped start ->base_addr start=n2w sourceBase ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->reached QG.entry_call start Yb9Q s ->YdA s h hp live kinds ->YeC s h hp live kinds seg(n2w 1) ->live child ->Yu4(kinds child) ->w2n hdr<=w2n h ->YcO s hdr ->Ya s(strlit "nib")seg ->Ya s(strlit "child")child ->Ya s(strlit "ck")(Ynl(kinds child)) ->evaluate(Yb9Q,s)=(Some(panSem.Return ret),t) ->lower<=clock t ->exists r,ret=ValWord r/\path_returned_root t h r/\YcO t hdr/\(forall addr,scratchStart<=w2n addr ->memory t addr=memory s addr).
Proof.
intros M B Prior Saved At Pool Segment In Kind Low Table S N K Run Time.
destruct(Ysj _ _ _ _ _ _ _ _ _ _ At Run)as(vs&pc&ls&rt&v&z&last&Args&Look&Site&Cat&_&Next&Tail& ->).
change(extra.OPT_MMAP(eval s)[named "nib";Const(n2w 1);panLang.Load One(increment(strlit "child")(n2w 32));Yb9R]=Some vs)in Args.
cbn[extra.OPT_MMAP]in Args;change(eval s(named "nib")=Some(ValWord seg))in S;rewrite S in Args.
destruct(eval s(panLang.Load One _))as[rv|]eqn:Ptr;try discriminate Args;destruct(eval s Yb9R)as[sz|]eqn:Len;try discriminate Args;injection Args as<-.
destruct(memory s(child+n2w 32)%w)as[key]eqn:Key;destruct(memory s(child+n2w 40)%w)as[bl]eqn:Bl.
pose proof(YsQ s(strlit "child")child 32 key rv N Key Ptr)as ->.
pose proof(YsQ s(strlit "child")child 40 bl sz N Bl Len)as ->.
assert(D:FLOOKUP Yi(strlit "nibbles_concat")=Some([(strlit "a",One);(strlit "al",One);(strlit "b",One);(strlit "bl",One)],(Yh guestFn_nibbles_concat,One)))by(vm_compute;reflexivity).
unfold lookup_code in Look;rewrite(YN _ _(proj1 M)_ _ At),D in Look;destruct(_&&_)%bool in Look;[injection Look as<- <- <-|discriminate Look].
lazymatch type of Cat with evaluate(_,?en)=_=>set(entry:=en)in*end.
assert(Inputs:Ya entry(strlit "a")seg/\Ya entry(strlit "al")(n2w 1) /\Ya entry(strlit "b")key/\Ya entry(strlit "bl")bl).
{ unfold entry,Ya;cbn[set_locals locals list.ZIP list.MAP List.map];rewrite !FLOOKUP_FUPDATE_LIST;repeat split. }
destruct Inputs as(A&Al&Bp&Bw).
pose proof(YcY8 s h hp live kinds child key bl Pool In Kind Key Bl)as Buf.
pose proof(evaluate_clock _ _ _ _ Tail)as End;change(clock last<=clock z)in End;cbn[YcX set_locals clock]in Time.
destruct(YcY1 start entry z h hp live kinds hdr seg key(n2w 1)bl v lower M B Prior Saved Site Pool Table Low Segment Buf A Bp Al Bw Cat ltac:(lia))as(-> &Pz&Tz&New&High&Below).
lazymatch type of Tail with evaluate(_,?after)=_=>set(en:=after)in*end.
pose proof Pool as(out&dst&sec&_&_&_&_&_&_&_&_&Blocks&_).
pose proof(proj1 Blocks child In)as Room;assert(Room48:w2n child+48<=w2n hp)by(destruct Kind as[F1|F1];rewrite F1 in Room;cbn[Yc6]in Room;lia).
assert(Sum:n2w(w2n(n2w 1:word 64)+w2n bl)=(n2w 1+bl)%w)by(rewrite<-word_add_n2w,!n2w_w2n;reflexivity).
rewrite Sum in New,Pz.
assert(Loc:Ya en(strlit "cat")hp/\Ya en(strlit "ck")(Ynl(kinds child)) /\Ya en(strlit "child")child).
{ unfold en,Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;auto 6. }
destruct Loc as(Out&Ck&Nc).
pose proof(evaluate_invariants _ _ _ _ Cat)as(Dom&_).
assert(Domain:memaddrs en(child+n2w 40)%w)by(change(memaddrs z(child+n2w 40)%w);rewrite Dom;exact(YMf s _ _ _(Ybj s _ _ _ N)Len)).
assert(Cell:memory en(child+n2w 40)%w=panSem.Word bl).
{ change(memory z(child+n2w 40)%w=panSem.Word bl);rewrite Below;[exact Bl|rewrite Yq by(pose proof(w2n_lt hp);lia);lia]. }
assert(Read:eval en Yb9R=Some(ValWord bl)).
{ unfold Yb9R;cbn[eval];rewrite(Ybj en _ _ _ Nc);cbn[ValWord mem_load mem_load_f is_wf_shape];destruct(classical_dec _);[change(Some(Val(memory en(child+n2w 40)%w))=Some(ValWord bl));rewrite Cell;reflexivity|contradiction]. }
destruct(YcYo start en last h(Yac hp(n2w 1+bl)%w)live kinds hdr hp child bl ret M B Next Pz New Tz Low In Kind Nc Ck Out Read Tail)as(V&Own&T&Final).
exists(Yac hp(n2w 1+bl)%w);split;[exact V|split;[exact Own|split;[exact T|]]].
intros addr Up;change(memory last addr=memory s addr);rewrite Final by exact Up;exact(High addr Up).
Qed.
End QaQ1.
Module QaQ2.
Import Base Classical.
Import words.
Import finite_map alist.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QG QN QT QU QbX QJ QaX Qad.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QQ.
Import lemmas.
Import QoR.
Import Parameters.
Import QoR QaQ.
Import Parameters.
Import QoR QgM.
Import QaX QAT QbX QAr Q61 QRE QcN Q8T Qai QgV.
Import Qa7S Qac QaPs QaPx QaPz QaQ1.
Theorem YcYq {F}(start s t:state 64 F)h hp live kinds hdr node j ret lower:mapped start ->base_addr start=n2w sourceBase ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->reached QG.entry_call start Yb9t s ->YdA s h hp live kinds ->live node ->kinds node=branch_block ->YcO s hdr ->w2n hdr<=w2n h ->Ya s(strlit "node")node ->Ya s(strlit "idx")(n2w j) ->j<16 ->evaluate(Yb9t,s)=(Some(panSem.Return ret),t) ->lower<=clock t ->exists r,ret=ValWord r/\path_returned_root t h r/\YcO t hdr/\(forall a,scratchStart<=w2n a ->memory t a=memory s a).
Proof.
intros M B Prior Saved At Pool In Kind Table Low Node Id Small E Time.
destruct(YcYa _ start s t h hp live kinds node j ret(path_mapped _ _ _ _ M At)Pool In Kind Node Id Small At E)as(child&en&last&Member&Non&NotHash& -> &Site&Run&End).
lazymatch type of Run with evaluate(_,?st)=_=>set(entry:=st)in*end.
assert(I:Ya entry(strlit "idx")(n2w j))by(unfold entry,Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;exact Id).
assert(Time1:lower<=clock last)by(rewrite End in Time;exact Time).
destruct(YcYi start entry last h hp live kinds hdr j ret lower M B Prior Saved Site Pool Table Low I Small Run Time1)as(mid&final&Choice&Tail&Loc&P&T&Buf&High&Below&Finish).
assert(Args:Ya mid(strlit "nib")hp/\Ya mid(strlit "child")child/\Ya mid(strlit "ck")(Ynl(kinds child)))by(unfold Ya;rewrite Loc;unfold entry;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;auto).
destruct Args as(N&Ch&K).
assert(Tf:lower<=clock final)by(rewrite Finish in Time1;exact Time1).
assert(Lift:forall r,ret=ValWord r ->path_returned_root final h r ->YcO final hdr -> (forall a,scratchStart<=w2n a ->memory final a=memory mid a) ->exists root,ret=ValWord root/\path_returned_root t h root/\YcO t hdr/\(forall a,scratchStart<=w2n a ->memory t a=memory s a)).
{ intros r R P0 T0 H;exists r;rewrite End;rewrite Finish;split;[exact R|split;[exact P0|split;[exact T0|]]].
intros a Up;change(memory final a=memory s a);rewrite H by exact Up;exact(High a Up). }
destruct(YcYl start mid final h(Yac hp(n2w 8))live kinds hdr hp child ret M B Choice P Buf T Low Member N Ch K Tail)as[(_&R&P0&T0&H)|(NotBranch&Hit&Cat)];[eapply Lift;eassumption|].
assert(Path:Yu4(kinds child))by(destruct(kinds child);unfold Yu4 in*;intuition congruence).
destruct(YcYp start mid final h(Yac hp(n2w 8))live kinds hdr hp child ret lower M B Prior Saved Hit P Buf Member Path Low T N Ch K Cat Tf)as(r&R&P0&T0&H).
exact(Lift r R P0 T0 H).
Qed.
End QaQ2.
Module QaQ3.
Import QaOO.
Import Base Classical.
Import words.
Import finite_map alist.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QU QbX QJ QaX.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QaZ.
Import lemmas.
Import QoR.
Import Parameters.
Import QoR QaQ Qaa.
Import Parameters.
Import QoR QaK QgM.
Import QaX QAT QaO QbX QAr Q61 QRE QaMG QaK QaMK QaLd.
Lemma YcYr(track:bool) {F}(s t:state 64 F)h hp live kinds hdr node off rhs value:YdA s h hp live kinds ->live node ->kinds node=branch_block ->(off=160 \/off=168) -> (YkA track)s hdr ->w2n hdr<=w2n h ->Ya s(strlit "node")node ->eval s rhs=Some(ValWord value) ->evaluate(panLang.Store(increment(strlit "node")(n2w off))rhs,s)=(None,t) ->YdA t h hp live kinds/\(YkA track)t hdr/\locals t=locals s/\ (forall k l,YeC s h hp live kinds k l ->YeC t h hp live kinds k l) /\ memory t(node+n2w off)%w=panSem.Word value/\(forall a,a<>(node+n2w off)%w ->memory t a=memory s a).
Proof.
intros Pool In K I Table Low N V E;pose proof Pool as(out&dst&sec&_&_&_&_&_&_&Above&_&Blocks&Graph&_).
destruct(YbT s t _ rhs _ _(Ybj _ _ _ _ N)V E)as(_&Cell&Away).
destruct(Ybr _ _ _ _ E)as(L&G).
pose proof(w2n_lt hp)as Limit;pose proof(proj1 Blocks node In)as Size;rewrite K in Size;cbn[Yc6]in Size.
assert(Post:holds(Ylx kinds live)(memory t)).
{ apply(Y7K _(fun a=>a=(node+n2w 160)%w \/a=(node+n2w 168)%w)(memory s)(memory t));[|exact(YcK0(w2n hp)kinds live node ltac:(lia)Blocks In K)|exact Graph].
intros a H;apply Away;destruct I as[->| ->];tauto. }
assert(Off:forall i,List.In i[off] ->i+8<=Yc6(kinds node) /\(Yu4(kinds node) ->i<>32/\i<>40)).
{ intros i[<-|[]];rewrite K;destruct I as[->| ->];cbn;intuition discriminate. }
assert(W:Ywz(YcLJ node[off])(memory s)(memory t))by(intros a H;apply Away;intros ->;apply H;exists off;cbn;auto).
destruct(YcLP s t h hp live kinds node[off]_ Pool In Off E G Post W)as(P&Buf).
split;[exact P|split;[|exact(conj L(conj Buf(conj Cell Away)))]].
apply((Y84 track)s t hdr hdr Table(N.le_refl _));[rewrite G;reflexivity|exact(proj1(evaluate_invariants _ _ _ _ E))|].
intros a _ Cap;apply Away;intros ->;specialize(Above node In);rewrite Yq in Cap by(destruct I;lia);lia.
Qed.
Definition YcYs {F} := @YcYr true F.
End QaQ3.
Module QaQ4.
Import Base Classical.
Import words.
Import finite_map alist.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QU QbX QJ QaX.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QaZ.
Import lemmas.
Import Quu QoR.
Import Parameters.
Import QoR QaQ.
Import Parameters.
Import QoR QgX QNK QgM.
Import QaX QAT QbX QgM QgX QdH Quu QRE QcN QAr QaPq.
Import QaQ3 QNK.
Theorem YcYt {F} root(start s t:state 64 F)h hp live kinds hdr node len:reached root start YcYX s ->YdA s h hp live kinds ->live node ->kinds node=branch_block ->w2n hdr<=w2n h ->YcO s hdr ->Ya s(strlit "node")node ->Ya s(strlit "level")len ->Ya s(strlit "klen")len ->memory s(node+n2w 168)%w<>panSem.Word(n2w 0) ->evaluate(YcYX,s)=(None,t) ->exists u,reached root start Ybj3 u/\evaluate(Ybj3,u)=(None,t) /\ locals u=locals s/\YdA u h hp live kinds/\YcO u hdr/\ memory u(node+n2w 160)%w=panSem.Word(n2w 0) /\memory u(node+n2w 168)%w=panSem.Word(n2w 0) /\ (forall k l,YeC s h hp live kinds k l ->YeC u h hp live kinds k l) /\ (forall addr,addr<>(node+n2w 160)%w ->addr<>(node+n2w 168)%w ->memory u addr=memory s addr).
Proof.
intros Site Pool In Kind Low Table N Level Len Value Run.
let p:=eval hnf in YcYX in change(evaluate(p,s)=(None,t))in Run;change(reached root start p s)in Site.
lazymatch type of Run with evaluate(If ?g ?yes ?no,_)=_=>assert(G:eval s g=Some(ValWord(n2w 1)))by(cbn[eval];rewrite Level,Len;cbn[ValWord asm.word_cmp];rewrite(proj2(bool_decide_spec _)eq_refl);reflexivity);pose proof(reached_child _ _ _ _ _ _ Site(branch_run g yes no s _ G))as Test;rewrite(Yrw _ _ _ _ G)in Run end.
destruct(memory s(node+n2w 168)%w)as[w]eqn:Cell;assert(Nz:w<>n2w 0)by(intros ->;contradiction).
lazymatch type of Run with evaluate(If ?g ?yes ?no,_)=_=>set(guard:=g)in*;assert(Chosen:eval s guard=Some(ValWord(n2w 0)))by(pose proof Run as E;rewrite evaluate_eqn in E;cbn[evaluate_body]in E;unfold guard in*;lazymatch type of E with context[eval s(Cmp _ ?x _)]=>set(field:=x)in*end;cbn[eval]in E|-*;fold field in E|-*;destruct(eval s field)as[v|]eqn:Read;[|discriminate E];pose proof(YxK s node 168 w v N Cell Read)as ->;cbn[ValWord asm.word_cmp];destruct(bool_decide(w=n2w 0))eqn:Z;[apply bool_decide_spec in Z;contradiction|reflexivity]);pose proof(reached_child _ _ _ _ _ _ Test(branch_run guard yes no s _ Chosen))as Writes;rewrite(Ynk _ _ _ _ Chosen)in Run end.
destruct(Ya5 _ _ _ _ Run)as(mid&A&Rest).
pose proof(reached_child _ _ _ _ _ _ Writes(seq_right_run _ _ _ _ A))as After.
destruct(Ya5 _ _ _ _ Rest)as(u&B&End).
pose proof(reached_child _ _ _ _ _ _ After(seq_right_run _ _ _ _ B))as Call.
destruct(YcYs s mid h hp live kinds hdr node 160(Const(n2w 0))(n2w 0)Pool In Kind(or_introl eq_refl)Table Low N eq_refl A)as(P1&T1&L1&Buf1&C1&Keep1).
assert(Nm:Ya mid(strlit "node")node)by(unfold Ya;rewrite L1;exact N).
destruct(YcYs mid u h hp live kinds hdr node 168(Const(n2w 0))(n2w 0)P1 In Kind(or_intror eq_refl)T1 Low Nm eq_refl B)as(P2&T2&L2&Buf2&C2&Keep2).
exists u;split;[exact Call|split;[exact End|split;[exact(eq_trans L2 L1)|split;[exact P2|split;[exact T2|]]]]].
split;[rewrite Keep2;[exact C1|intro Bad;apply WORD_EQ_ADD_LCANCEL in Bad;discriminate]|split;[exact C2|split]].
- intros k l Buf;exact(Buf2 k l(Buf1 k l Buf)).
- intros addr X Y;rewrite Keep2 by exact Y;apply Keep1,X.
Qed.
End QaQ4.
Module QaQ5.
Import Base Classical.
Import words.
Import finite_map alist.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QU QbX QJ QaX.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QaN.
Import lemmas.
Import QoR.
Import Parameters.
Import QoR QaQ.
Import Parameters.
Import QoR QaN QgM.
Import QaX QAT QbX QAr QRE Qaj QcN QgV.
Import Qdb Qa7S QqL QaPj QB3 QjB QcL QaA Qny QaMR.
Theorem YcYu {F}root(start s t:state 64 F)h hp live kinds hdr node ret:code s=Yi ->reached root start(Yh guestFn__collapse_branch)s ->Ya s(strlit "node")node ->memory s(node+n2w 168)%w=panSem.Word(n2w 0) ->YdA s h hp live kinds ->YcO s hdr ->evaluate(Yh guestFn__collapse_branch,s)=(Some(panSem.Return ret),t) -> (ret=ValWord node/\memory t=memory s/\globals t=globals s/\YdA t h hp live kinds/\YcO t hdr) \/ (exists u last j,reached root start Yb9t u/\evaluate(Yb9t,u)=(Some(panSem.Return ret),last) /\ j<16/\Ya u(strlit "idx")(n2w j) /\Ya u(strlit "node")node/\ YdA u h hp live kinds/\YcO u hdr/\memory u=memory s/\ (forall ptr len,YeC s h hp live kinds ptr len ->YeC u h hp live kinds ptr len) /\t=set_locals(locals t)last).
Proof.
intros C At Node Empty Pool Table E.
do 3(let val:=fresh "v" in let fin:=fresh "after" in destruct(declaration_return_frame _ _ _ _ _ _ _ _ _ At E)as(val&fin&Read&_&Inner&Tail& ->);injection Read as<-;clear At E;rename Inner into At;rename Tail into E).
lazymatch type of E with evaluate(Seq _ ?q,?en)=(_,?last)=>set(entry:=en)in*;change(evaluate(Seq Yb9b q,entry)=(Some(panSem.Return ret),last))in E end.
destruct(YdO _ _ _ _ _(fun a b w R=>Yb9g scan_guard Yb9c(@YiM F Yb9c eq_refl)a b _ R)E)as(mid&Scan&Cases).
pose proof(reached_child _ _ _ _ _ _ At(seq_right_run _ _ _ _ Scan))as CasesAt.
assert(Inputs:Ya entry(strlit "node")node/\Ya entry(strlit "i")(n2w 0) /\Ya entry(strlit "idx")(n2w 0))by(unfold entry,Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;auto).
destruct Inputs as(Ne&I&J);assert(I0:Yb9d entry)by(exists 0;split;[lia|exact J]).
destruct(Yb9f entry mid 0 ltac:(lia)I I0 Scan)as(j&Bound&Jm).
pose proof(YgH no_reads(@Yh3 F)Yb9b eq_refl entry mid _ C Scan)as Data.
pose proof(f_equal fst Data:memory mid=memory s)as Mem;pose proof(f_equal snd Data:globals mid=globals s)as G.
pose proof(evaluate_invariants _ _ _ _ Scan)as(Dom&_&End&_).
assert(Nm:Ya mid(strlit "node")node)by(unfold Ya;rewrite(Ybg(strlit "node")Yb9b eq_refl entry mid _ Scan Logic.I);exact Ne).
destruct(declaration_return_frame _ _ _ _ _ _ _ _ _ CasesAt Cases)as(vl&last&Read&_&Site&Run& ->).
assert(V:vl=ValWord(n2w 0))by(apply(YsQ mid(strlit "node")node 168(n2w 0)vl Nm);[change(memory mid(node+n2w 168)%w=panSem.Word(n2w 0));rewrite Mem;exact Empty|exact Read]);subst vl.
set(u:=set_var(strlit "vl")(ValWord(n2w 0))mid)in*.
assert(Loc:Ya u(strlit "node")node/\Ya u(strlit "idx")(n2w j) /\Ya u(strlit "vl")(n2w 0))by(unfold u,Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;auto).
destruct Loc as(N&Id&Vl).
destruct(YSo s u h hp live kinds Mem G Dom End)as(P&Buf).
assert(T:YcO u hdr)by(apply(YqT s u hdr hdr Table(N.le_refl _));[change(FLOOKUP(globals mid)(strlit "bs")=FLOOKUP(globals s)(strlit "bs"));rewrite G;reflexivity|exact Dom|intros a _ _;change(memory mid a=memory s a);rewrite Mem;reflexivity]).
assert(Cu:code u=Yi)by(exact(eq_trans(evaluate_code_invariant _ _ _ _ Scan)C)).
destruct(YcYD root start u last node ret Cu Site Vl N Run)as[(-> & ->)|(Child&Call)].
- left;exact(conj eq_refl(conj Mem(conj G(conj(P Pool)T)))).
- right;exists u,last,j;split;[exact Child|split;[exact Call|split;[exact Bound|split;[exact Id|split;[exact N|split;[exact(P Pool)|split;[exact T|split;[exact Mem|split;[exact Buf|reflexivity]]]]]]]]].
Qed.
End QaQ5.
Module QaQ6.
Import Base Classical.
Import words.
Import finite_map alist.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QU QbX QJ QaX.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import lemmas.
Import QoR.
Import Parameters.
Import QoR QaQ.
Import Parameters.
Import QoR QNK QgM.
Import QaX QAT QbX QAr QRE QcN QgV.
Import QR5 QmU.
Import Qa7S QaQ5.
Theorem YcYv {F}root(start s t:state 64 F)h hp live kinds hdr node:code s=Yi ->reached root start Ybj3 s ->Ya s(strlit "node")node ->memory s(node+n2w 168)%w=panSem.Word(n2w 0) ->YdA s h hp live kinds ->YcO s hdr ->evaluate(Ybj3,s)=(None,t) -> (Ya t(strlit "res")node/\memory t=memory s/\globals t=globals s/\YdA t h hp live kinds/\YcO t hdr) \/ (exists u last j ret,reached root start Yb9t u/\evaluate(Yb9t,u)=(Some(panSem.Return ret),last) /\ j<16/\Ya u(strlit "idx")(n2w j) /\Ya u(strlit "node")node/\ YdA u h hp live kinds/\YcO u hdr/\memory u=memory s/\ (forall ptr len,YeC s h hp live kinds ptr len ->YeC u h hp live kinds ptr len) /\ t=set_var(strlit "res")ret(set_locals(locals s)last)).
Proof.
intros C At N Empty Pool Table E.
pose proof(YB6 _ _ _ _ _ E)as Tick.
destruct(YqI _ _ _ _ _ E)as(args&pc&ls&rt&rv&z&Args&L&Run& ->).
pose proof Args as Orig.
change(extra.OPT_MMAP(eval s)[named "node"]=Some args)in Args;cbn[extra.OPT_MMAP]in Args.
change(eval s(named "node")=Some(ValWord node))in N;rewrite N in Args;injection Args as<-.
assert(Site:reached root start pc(set_locals ls(dec_clock s))).
{ eapply reached_child;[exact At|apply called_run with(rt:=rt);eexists;split;[exact Orig|split;[exact L|exact Tick]]]. }
assert(D:FLOOKUP Yi(strlit "_collapse_branch")=Some([(strlit "node",One)],(Yh guestFn__collapse_branch,One)))by(vm_compute;reflexivity).
unfold lookup_code in L;rewrite C,D in L;destruct(_&&_)%bool in L;[injection L as<- <- <-|discriminate L].
lazymatch type of Run with evaluate(_,?en)=_=>set(entry:=en)in*end.
assert(En:Ya entry(strlit "node")node)by(unfold entry,Ya;cbn[set_locals locals list.ZIP list.MAP List.map];rewrite !FLOOKUP_FUPDATE_LIST;reflexivity).
destruct(YcYu root start entry z h hp live kinds hdr node rv C Site En Empty Pool Table Run)as[(-> &Mem&G&P&T)|(u&last&j&Reach&Tail&Bound&Id&Node&P&T&Mem&B&Eq)].
- left;split;[unfold Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity|exact(conj Mem(conj G(conj P T)))].
- right;exists u,last,j,rv;split;[exact Reach|split;[exact Tail|split;[exact Bound|split;[exact Id|split;[exact Node|split;[exact P|split;[exact T|split;[exact Mem|split;[exact B|rewrite Eq at 1;reflexivity]]]]]]]]].
Qed.
End QaQ6.
Module QaQ7.
Import Base Classical.
Import words.
Import finite_map alist.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QU QbX QJ QaX.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import lemmas.
Import QoR.
Import Parameters.
Import QoR QaQ.
Import Parameters.
Import QoR QgM.
Import QaX QAT QbX QAr QRE QcN QgV.
Import Qa7S QaMR QaPq QaQ4 QaQ6.
Theorem YcYw {F}root(start s t:state 64 F)h hp live kinds hdr node len:code s=Yi ->reached root start YcYX s ->YdA s h hp live kinds ->live node ->kinds node=branch_block ->w2n hdr<=w2n h ->YcO s hdr ->Ya s(strlit "node")node ->Ya s(strlit "level")len ->Ya s(strlit "klen")len ->memory s(node+n2w 168)%w<>panSem.Word(n2w 0) ->evaluate(YcYX,s)=(None,t) -> (Ya t(strlit "res")node/\YdA t h hp live kinds/\YcO t hdr/\ (forall k l,YeC s h hp live kinds k l ->YeC t h hp live kinds k l) /\ (forall addr,addr<>(node+n2w 160)%w ->addr<>(node+n2w 168)%w ->memory t addr=memory s addr)) \/ (exists u last j ret,reached root start Yb9t u/\evaluate(Yb9t,u)=(Some(panSem.Return ret),last) /\ j<16/\Ya u(strlit "idx")(n2w j) /\Ya u(strlit "node")node/\ YdA u h hp live kinds/\YcO u hdr/\ (forall k l,YeC s h hp live kinds k l ->YeC u h hp live kinds k l) /\ (forall addr,addr<>(node+n2w 160)%w ->addr<>(node+n2w 168)%w ->memory u addr=memory s addr) /\ t=set_var(strlit "res")ret(set_locals(locals s)last)).
Proof.
intros C At Pool In K Low Table N Level Len Non E.
destruct(YcYt root start s t h hp live kinds hdr node len At Pool In K Low Table N Level Len Non E)as(a&Site&Call&Loc&Pa&Ta&_&Clear&Buf&Frame).
assert(Ca:code a=Yi)by(rewrite<-(evaluate_code_invariant _ _ _ _ Call),(evaluate_code_invariant _ _ _ _ E);exact C).
assert(Na:Ya a(strlit "node")node)by(unfold Ya;rewrite Loc;exact N).
destruct(YcYv root start a t h hp live kinds hdr node Ca Site Na Clear Pa Ta Call)as[(Res&Mem&G&P&T)|(u&last&j&ret&Hit&Run&Bound&Id&Node&P&T&Mem&B&End)].
- pose proof(evaluate_invariants _ _ _ _ Call)as(Dom&_&End&_).
destruct(YSo a t h hp live kinds Mem G Dom End)as(_&Bt).
left;split;[exact Res|split;[exact P|split;[exact T|split;[intros;apply Bt,Buf;assumption|intros;rewrite Mem;auto]]]].
- right;exists u,last,j,ret;split;[exact Hit|split;[exact Run|split;[exact Bound|split;[exact Id|split;[exact Node|split;[exact P|split;[exact T|split;[intros;apply B,Buf;assumption|split;[intros;rewrite Mem;auto|rewrite<-Loc;exact End]]]]]]]]].
Qed.
End QaQ7.
Module QaQ8.
Import Base Classical.
Import words.
Import finite_map alist.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qaf QG QN QT QU QbX QJ QaX.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QQ.
Import lemmas.
Import QoR.
Import Parameters.
Import QoR QaQ Qaa.
Import Parameters.
Import QoR QgM.
Import QaX QAT QbX QAr QRE QcN Q8T Qai QgV.
Import QaQ2 QaQ7 QaPq.
Theorem YcYx {F}(start s t:state 64 F)h hp live kinds hdr node len lower:mapped start ->base_addr start=n2w sourceBase ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->reached QG.entry_call start YcYX s ->YdA s h hp live kinds ->live node ->kinds node=branch_block ->w2n hp<=scratchStart ->w2n hdr<=w2n h ->YcO s hdr ->Ya s(strlit "node")node ->Ya s(strlit "level")len ->Ya s(strlit "klen")len ->memory s(node+n2w 168)%w<>panSem.Word(n2w 0) ->evaluate(YcYX,s)=(None,t) ->lower<=clock t ->exists r,Ya t(strlit "res")r/\path_returned_root t h r/\YcO t hdr/\ (forall a,scratchStart<=w2n a ->memory t a=memory s a).
Proof.
intros M B Prior Saved At Pool In K Cap Low Table N Lv Len Non E Time.
pose proof Pool as(_&_&_&_&_&_&_&_&_&_&_&Blocks&_).
pose proof(proj1 Blocks node In)as Fit;rewrite K in Fit;cbn[Yc6]in Fit.
assert(Away:forall a,scratchStart<=w2n a ->a<>(node+n2w 160)%w/\a<>(node+n2w 168)%w).
{ intros a Up;split;intros ->;rewrite Yq in Up by(pose proof(w2n_lt hp);lia);lia. }
destruct(YcYw _ start s t h hp live kinds hdr node len(YN _ _(proj1 M)_ _ At)At Pool In K Low Table N Lv Len Non E)as[(R&P&T&_&Frame)|(u&last&j&ret&Hit&Run&Small&Id&Node&P&T&_&Frame&End)].
- exists node;split;[exact R|split;[apply Y3Y;exists hp,live,kinds;split;[exact P|right;exact In]|split;[exact T|intros a High;destruct(Away a High);auto]]].
- assert(Tm:lower<=clock last)by(rewrite End in Time;exact Time).
destruct(YcYq start u last h hp live kinds hdr node j ret lower M B Prior Saved Hit P In K T Low Node Id Small Run Tm)as(r& -> &Own&Tab&High).
exists r;rewrite End;split;[unfold Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity|split;[exact Own|split;[exact Tab|]]].
intros a Up;change(memory last a=memory s a);rewrite High by exact Up;destruct(Away a Up);auto.
Qed.
End QaQ8.
Module QaQ9.
Import Base Classical.
Import words.
Import finite_map alist.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QU QbX QJ QaX.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QgS.
Import lemmas.
Import QoR.
Import Parameters.
Import QoR Ql0 QaQ.
Import Parameters.
Import QoR QgX QgS QgM.
Import QaX QAT QbX QAr QgV.
Import QbC QaPm QaPn Qa7O.
Lemma YcYy {F}(s t:state 64 F)low fs:Y2m s low fs ->(forall a,low<=w2n a ->memory t a=memory s a) ->Y2m t low fs.
Proof.
intros(Stack&Range&Words)Keep;split;[exact(Yb94 _ _ _ _ Stack Keep)|split;[exact Range|exact(YcYN fs low _ _ Range Keep Words)]].
Qed.
Lemma YcYz {F}(s:state 64 F)low f fs:Y2m s low(f::fs) ->Y2m s low fs.
Proof.
intros((Lo&_&_&Stack) &R&_&_&Words);inversion R as[|? ? _ Range];subst.
split;[|exact(conj Range Words)]. destruct fs as[|g rest];[exact I|].
destruct Stack as(Next&Nz&Parent&More);split;[lia|exact(conj Nz(conj Parent More))].
Qed.
Theorem YcZ0 {F}(s t:state 64 F)low f fs r:Y2m s low(f::fs) ->Ya s YbB(saved_address f) ->Ya s(strlit "res")r ->evaluate(Yb8q,s)=(None,t) ->Ya t YbB(YWo fs) /\Ya t(strlit "res")r/\Y2m t low fs/\ memory t=memory s/\globals t=globals s.
Proof.
intros Full Top R E;pose proof Full as((Lo&NZ&Parent&_) &_).
assert(Link:memory s(saved_address f+n2w 0)%w=panSem.Word(YWo fs))by(rewrite(proj1 WORD_ADD_0);destruct fs;exact Parent).
destruct(Yc5 _ _ _ _ E)as(v&Read& ->).
pose proof(YUa s(saved_address f)0(YWo fs)v Top Link Read)as ->.
split;[unfold Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity|split;[unfold Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact R|split;[exact(YcYz s low f fs Full)|split;reflexivity]]].
Qed.
End QaQ9.
Module QaQA.
Import Base Classical.
Import words.
Import finite_map alist.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qaf QG QN QT QU QbX QJ QaX.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QaC QQ.
Import lemmas.
Import Qlv QoR.
Import Parameters.
Import QoR Qlv QaQ QyY Qaa.
Import Parameters.
Import QoR QgX QaC QI2 QgM.
Import QSG QaX QAT QbX Qa4 QgM QgX QdH QSg QI2 Qlv QRE QcN Qaa QAr QaP9 QaPA QaPq Qai QaPm QaPn QaPp QaQ9 Qsr.
Lemma YcZ1 {F}(s t:state 64 F)h hp live kinds hdr n key len lev fs j q child:YcYV t h hp live kinds hdr n key len lev fs j q child ->YcYV(YcX s t(strlit "k"))h hp live kinds hdr n key len lev fs j q child.
Proof.
intros(J&In&N&L&Go&T&K&Len&Rest);unfold YcYV;cbv zeta;split;[exact J|split;[exact In|]].
repeat first[exact Rest|split;[apply YcJ;[discriminate|assumption]|]].
Qed.
Theorem YcZ2 {F}(start s t:state 64 F)h hp live kinds hdr node key len level sp fs lower:mapped start ->base_addr start=n2w sourceBase ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->reached QG.entry_call start YiF s ->YdA s h hp live kinds ->live node ->kinds node=branch_block ->node<>n2w 0 ->YeC s h hp live kinds key len ->YcO s hdr ->w2n hdr<=w2n h ->Ya s(strlit "node")node ->Ya s(strlit "key")key ->Ya s(strlit "klen")len ->Ya s(strlit "level")level ->w2n level<w2n len ->FLOOKUP(globals s)(strlit "scratch_ptr")=Some(ValWord sp) ->w2n hp<=w2n sp ->Ya s YbB(YWo fs) ->Y2m s(w2n sp)fs ->List.Forall(Y4m s h hp live kinds)fs ->evaluate(YiF,s)=(None,t) ->lower<=clock t ->exists j q,YcYV t h hp live kinds hdr node key len level fs j q(Ylm(memory s)node j).
Proof.
intros M B Prior Saved At Pool In Kind Nz KeyBuf Table Low N Key Len Lev Less Sp HeapBelow Top Stack Frames E Time.
pose proof(YN _ _(proj1 M)_ _ At)as C.
destruct(YcXG start s t node(proj1 M)At N Nz E)as(u&z&Site&Path&Run& ->).
destruct(YcXF s u h hp live kinds hdr node C N Pool In Low Table Path)as(K&Off&Pu&Tu&Buf&Keep).
pose proof Pool as(_&_&_&_&_&_&_&_&_&_&_&Blocks&Graph&_);pose proof(proj1(Graph node In))as Tag;rewrite Kind in Tag.
rewrite Tag in K;pose proof(branch_guard u _(n2w 3)(n2w 1)K)as T1;pose proof(branch_guard u _(n2w 3)(n2w 2)K)as T2.
let p:=eval hnf in YcHE in change(evaluate(p,u)=(None,z))in Run;change(reached QG.entry_call start p u)in Site.
lazymatch type of Run with evaluate(If ?g ?l(If ?f ?m ?n),_)=_=>pose proof(reached_child _ _ _ _ _ _ Site(branch_run g l(If f m n)u _ T1))as Other;pose proof(reached_child _ _ _ _ _ _ Other(branch_run f m n u _ T2))as Hit end.
rewrite(Ynk _ _ _ _ T1),(Ynk _ _ _ _ T2)in Run.
destruct(YcHJ s u node C N Path)as(_&_&W).
destruct(Ybiu(YcHI s(theWord(memory s node)))u node C(YcHK s _(strlit "node")node ltac:(discriminate)ltac:(discriminate)N)W)as(_&Away).
pose proof(Keep(strlit "level")level ltac:(discriminate)ltac:(discriminate)Lev)as Lv.
pose proof(Keep(strlit "klen")len ltac:(discriminate)ltac:(discriminate)Len)as Ln.
let arm:=eval hnf in YcYX in change(evaluate(arm,u)=(None,z))in Run;change(reached QG.entry_call start arm u)in Hit.
lazymatch type of Run with evaluate(If ?g ?l ?r,_)=_=>assert(Guard:eval u g=Some(ValWord(n2w 0)))by(cbn[eval];rewrite Lv,Ln;cbn[ValWord asm.word_cmp];destruct(bool_decide(level=len))eqn:Eq;[apply bool_decide_spec in Eq;subst;lia|reflexivity]);pose proof(reached_child _ _ _ _ _ _ Hit(branch_run g l r u _ Guard))as Binding;rewrite(Ynk _ _ _ _ Guard)in Run end.
assert(SpU:FLOOKUP(globals u)(strlit "scratch_ptr")=Some(ValWord sp)).
{ pose proof(YbU(strlit "scratch_ptr")_(YbM _ 6)Y0c eq_refl(YcHI s(theWord(memory s node)))u None C W)as G;rewrite G;exact Sp. }
pose proof(proj1 Blocks node In)as Fit;rewrite Kind in Fit;cbn[Yc6]in Fit.
assert(Su:Y2m u(w2n sp)fs).
{ apply(YcYy s u _ _ Stack);intros a Up;apply Away;intros ->;rewrite Yq in Up by(pose proof(w2n_lt hp);lia);lia. }
assert(Fu:List.Forall(Y4m u h hp live kinds)fs).
{ eapply List.Forall_impl;[|exact Frames];intros f D;destruct f;cbn[Y4m]in*;intuition. }
destruct(YcYW start u z h hp live kinds hdr node key len level sp fs lower M B Prior Saved Binding Pu In Kind(Buf _ _ KeyBuf)Tu Low(Keep(strlit "node")node ltac:(discriminate)ltac:(discriminate)N)(Keep(strlit "key")key ltac:(discriminate)ltac:(discriminate)Key)Ln Lv Less SpU(Keep YbB(YWo fs)ltac:(discriminate)ltac:(discriminate)Top)Su Fu Run Time)as(j&q&Result).
pose proof(proj1 Result)as Small.
assert(Slot:Ylm(memory u)node j=Ylm(memory s)node j).
{ unfold Ylm,slot_address;rewrite Away;[reflexivity| | |];intros Eq;apply(f_equal(@w2n 64))in Eq;rewrite !Yq in Eq by(pose proof(w2n_lt hp);lia);lia. }
exists j,q;apply YcZ1;rewrite<-Slot;exact Result.
Qed.
End QaQA.
Module QaQB.
Import Base Classical.
Import words.
Import finite_map alist.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QG QN QT QU QbX QJ QaX.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QQ.
Import lemmas.
Import Qlv Qd0 QoR Qjb.
Import Parameters.
Import QoR Qlv QaQ Qaa.
Import Parameters.
Import QyC QoR QgX QgM.
Import QaX QAT Qlv QbX QyC QAr QRE QcN Qai QgV.
Import QaPm QaPn QaPp QaQA Qsr.
Theorem YcZ3 {F}(start s t:state 64 F)h hp live kinds hdr node key len level sp fs lower:mapped start ->base_addr start=n2w sourceBase ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->reached QG.entry_call start YOM s ->YdA s h hp live kinds ->live node ->kinds node=branch_block ->node<>n2w 0 ->YeC s h hp live kinds key len ->YcO s hdr ->w2n hdr<=w2n h ->Ya s(strlit "node")node ->Ya s(strlit "key")key ->Ya s(strlit "klen")len ->Ya s(strlit "level")level ->w2n level<w2n len ->Ya s(strlit "go")(n2w 1) ->FLOOKUP(globals s)(strlit "scratch_ptr")=Some(ValWord sp) ->w2n hp<=w2n sp ->Ya s YbB(YWo fs) ->Y2m s(w2n sp)fs ->List.Forall(Y4m s h hp live kinds)fs ->evaluate(YOM,s)=(None,t) ->lower<=clock t ->exists u j q,reached QG.entry_call start YOM u/\evaluate(YOM,u)=(None,t) /\clock u<clock s/\ w2n(level+n2w 1)%w=w2n level+1/\w2n(level+n2w 1)%w<=w2n len/\ YcYV u h hp live kinds hdr node key len level fs j q(Ylm(memory s)node j).
Proof.
intros M B Prior Saved At P In Kind Nz Buf Table Low N Key Len Lv Less Go Sp Floor Top Stack Frames E Time.
assert(G:eval s Yd1=Some(ValWord(n2w 1)))by(cbn[Yd1 Yvt eval];rewrite Go;reflexivity).
unfold YOM in E;rewrite evaluate_eqn in E;cbn[evaluate_body]in E;rewrite G in E;cbn[ValWord bool_decide]in E.
destruct(clock s=?0)eqn:Tick;[discriminate E|apply N.eqb_neq in Tick];rewrite fix_clock_evaluate in E.
assert(Site:reached QG.entry_call start YiF(dec_clock s))by(eapply reached_child;[exact At|eapply while_body_run;[exact G|discriminate|exact Tick]]).
destruct(evaluate(YiF,dec_clock s))as[[o|]u]eqn:Row.
- pose proof(YfU YiF eq_refl _ _ _ Row)as Flow;destruct o;try contradiction;discriminate E.
- pose proof(evaluate_clock _ _ _ _ E)as CU.
destruct(YcZ2 start(dec_clock s)u h hp live kinds hdr node key len level sp fs lower M B Prior Saved Site P In Kind Nz Buf Table Low N Key Len Lv Less Sp Floor Top Stack Frames Row ltac:(lia))as(j&q&Result).
pose proof(evaluate_clock _ _ _ _ Row)as Drop;change(clock u<=clock s-1)in Drop.
assert(Sum:w2n(level+n2w 1)%w=w2n level+1)by(rewrite Yq;[reflexivity|pose proof(w2n_lt len);lia]).
exists u,j,q;split;[eapply reached_child;[exact At|eapply while_next_run;[exact G|discriminate|exact Tick|exact Row|auto]]|split;[exact E|split;[lia|split;[exact Sum|split;[lia|exact Result]]]]].
Qed.
End QaQB.
Module QaQC.
Import Base Classical.
Import words.
Import finite_map alist.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QG QN QT QU QbX QJ QaX.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QQ.
Import lemmas.
Import QoR.
Import Parameters.
Import QoR QaQ Qr9.
Import Parameters.
Import Qr9 QyC QoR QgX QgM.
Import QaX QAT QbX QyC QAr QRE QcN Qai QgV.
Import QaPm QaPn QaQB Qsr QaPX.
Definition YcZ4 {F}(s:state 64 F)h hp live kinds hdr key len fs node level sp:=YfX live node/\Ya s(strlit "node")node/\Ya s(strlit "level")level/\w2n level<=w2n len/\ Ya s(strlit "go")(n2w 1) /\Ya s YbB(YWo fs) /\Ya s(strlit "key")key/\Ya s(strlit "klen")len/\ FLOOKUP(globals s)(strlit "scratch_ptr")=Some(ValWord sp) /\Y2m s(w2n sp)fs/\ YdA s h hp live kinds/\YcO s hdr/\List.Forall(Y4m s h hp live kinds)fs/\YeC s h hp live kinds key len.
Definition YcZ5 f:=match f with saved_branch _ _ _=>True|_=>False end.
Definition YcZ6(kinds:word 64->trie_block_kind)(node level len:word 64):=node=n2w 0 \/kinds node<>branch_block \/level=len.
Theorem YcZ7 {F}(start:state 64 F)h hp live kinds hdr key len lower:mapped start ->base_addr start=n2w sourceBase ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->w2n hdr<=w2n h ->forall s t fs node level sp,reached QG.entry_call start YOM s ->evaluate(YOM,s)=(None,t) ->lower<=clock t ->YcZ4 s h hp live kinds hdr key len fs node level sp ->exists u extra next lev top,reached QG.entry_call start YOM u/\evaluate(YOM,u)=(None,t) /\ YcZ4 u h hp live kinds hdr key len(extra++fs)next lev top/\YcZ6 kinds next lev len/\ w2n lev=w2n level+N.of_nat(List.length extra) /\clock u<=clock s/\List.Forall YcZ5 extra/\(extra=[] ->YcZ6 kinds node level len).
Proof.
intros M B Prior Saved Low s;remember(clock s)as fuel eqn:Clock;revert s Clock.
induction fuel as[fuel IH]using(well_founded_induction N.lt_wf_0).
intros s ->t fs node level sp Site Loop Time Cursor.
destruct(classic(YcZ6 kinds node level len))as[Done|NotDone].
- exists s,[],node,level,sp;split;[exact Site|split;[exact Loop|split;[exact Cursor|split;[exact Done|split;[cbn;lia|split;[lia|split;[constructor|auto]]]]]]].
- assert(Nz:node<>n2w 0)by(intro Eq;apply NotDone;left;exact Eq).
assert(Kind:kinds node=branch_block)by(destruct(decide(kinds node=branch_block))as[X|X];[exact X|exfalso;apply NotDone;right;left;exact X]).
destruct Cursor as(Live&N&Lv&Fit&Go&Top&K&Len&Sp&Stack&Pool&T&Frames&Buf).
destruct Live as[Bad|In];[contradiction|].
assert(Less:w2n level<w2n len).
{ destruct(N.eq_dec(w2n level)(w2n len))as[Eq|Ne];[exfalso;apply NotDone;right;right;rewrite<-(n2w_w2n level),<-(n2w_w2n len),Eq;reflexivity|lia]. }
pose proof(evaluate_clock _ _ _ _ Loop)as Bound.
destruct(YcXr start s YOM lower M B Prior Saved(proj1 delete_concat_sites)Site ltac:(lia))as(base&fp&scratch& (Heap&Fp&S) &_&BaseCap&FpLow&SpLow&_).
pose proof Pool as(_&_&_&Hp&_);rewrite Hp in Heap;injection Heap as<-;rewrite Sp in S;injection S as<-.
destruct(YcZ3 start s t h hp live kinds hdr node key len level sp fs lower M B Prior Saved Site Pool In Kind Nz Buf T Low N K Len Lv Less Go Sp ltac:(lia)Top Stack Frames Loop Time)as(mid&j&q&Hit&Tail&Drop&Sum&Fits&_&Edge&Nd&Lev&On&Tp&Key&Size&Scr&St&P&Table&Fr&KeyB).
set(frame:=saved_branch q node(n2w j)).
assert(Next:YcZ4 mid h hp live kinds hdr key len(frame::fs)(Ylm(memory s)node j)(level+n2w 1)%w q)by(repeat first[assumption|split]).
destruct(IH(clock mid)Drop mid eq_refl t(frame::fs)_ _ q Hit Tail Time Next)as(u&extra&n&l&sp2&At&End&Final&Stop&Gain&Down&Branches&_).
exists u,(extra++[frame]),n,l,sp2;split;[exact At|split;[exact End|split;[rewrite<-List.app_assoc;exact Final|split;[exact Stop|split;[rewrite List.length_app,Nat2N.inj_add;cbn;lia|split;[lia|split;[apply List.Forall_app;split;[exact Branches|constructor;[exact I|constructor]]|destruct extra;discriminate]]]]]]].
Qed.
End QaQC.
Module QaQD.
Import Base Classical.
Import words.
Import finite_map alist.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QU QbX QJ QaX.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import lemmas.
Import QoR.
Import Parameters.
Import QoR QaQ Qr9 QyY Qaa.
Import Parameters.
Import Qr9 QoR QgX QaK QgM.
Import QaX QAT QaO QbX QAr QRE QaMK QcN QgV.
Import Qa7T.
Import QaPm QaPn QaQ9.
Theorem YcZ8 {F}(s t:state 64 F)h hp live kinds hdr low q node idx r fs:YdA s h hp live kinds ->live node ->kinds node=branch_block ->YfX live r ->w2n idx<16 ->YcO s hdr ->w2n hdr<=w2n h ->w2n hp<=low ->Y2m s low(saved_branch q node idx::fs) ->Ya s YbB q ->Ya s(strlit "fnode")node ->Ya s(strlit "res")r ->evaluate(Yb9w,s)=(None,t) ->YdA t h hp live kinds/\YcO t hdr/\Y2m t low(saved_branch q node idx::fs) /\ (forall k l,YeC s h hp live kinds k l ->YeC t h hp live kinds k l) /\ locals t=locals s/\globals t=globals s/\memory t(slot_address node(w2n idx))=panSem.Word r/\ (forall a,a<>slot_address node(w2n idx) ->memory t a=memory s a).
Proof.
intros Pool In Kind Valid Small Table Low Floor Stack Top Node R Run.
pose proof Stack as(_&_&_&Words&_).
assert(Slot:memory s(q+n2w 32)%w=panSem.Word idx)by(apply(Words 32 idx);cbn;tauto).
assert(Dom:memaddrs s(q+n2w 32)%w).
{ destruct(classical_dec(memaddrs s(q+n2w 32)%w))as[D|D];[exact D|].
assert(Off:eval s saved_slot=None).
{ unfold saved_slot;cbn[eval];rewrite(Ybj _ _ _ _ Top);cbn[ValWord mem_load mem_load_f is_wf_shape];destruct(classical_dec _);[contradiction|reflexivity]. }
unfold Yb9w in Run;rewrite evaluate_eqn in Run;cbn[evaluate_body]in Run.
assert(A:eval s Yb9v=None)by(unfold Yb9v;cbn[eval extra.OPT_MMAP];rewrite Node,Off;reflexivity).
rewrite A in Run;discriminate. }
assert(A:eval s Yb9v=Some(ValWord(slot_address node(w2n idx)))).
{ unfold Yb9v;cbn[eval extra.OPT_MMAP];rewrite Node,(Yb9x _ _ _ Top Dom Slot).
change(Some(ValWord(node+(n2w 32+((idx*n2w 8)+n2w 0)))%w)=Some(ValWord(slot_address node(w2n idx)))).
unfold slot_address;rewrite(proj1 WORD_ADD_0);replace idx with(n2w(w2n idx):word 64)at 1 by apply n2w_w2n;rewrite word_mul_n2w,word_add_n2w;reflexivity. }
destruct(YcLQ s t h hp live kinds node(w2n idx)r Yb9v(Var Local(strlit "res"))Pool In Kind Small Valid A R Run)as(P&Buf).
destruct(YbT s t Yb9v(Var Local(strlit "res"))(slot_address node(w2n idx))r A R Run)as(_&Cell&Away).
destruct(Ybr _ _ _ _ Run)as(L&G).
pose proof Pool as(_&_&_&_&_&_&_&_&_&Above&_&Blocks&_);pose proof(proj1 Blocks node In)as Room;rewrite Kind in Room;cbn[Yc6]in Room.
pose proof(Above node In)as Base.
assert(Range:w2n(slot_address node(w2n idx))=w2n node+32+w2n idx*8)by(unfold slot_address;rewrite Yq by(pose proof(w2n_lt hp);lia);lia).
split;[exact P|split;[apply(YqT s t hdr hdr Table(N.le_refl _));[rewrite G;reflexivity|exact(proj1(evaluate_invariants _ _ _ _ Run))|intros a _ B;apply Away;intros ->;lia]|split;[apply(YcYy s t low _ Stack);intros a H;apply Away;intros ->;lia|exact(conj Buf(conj L(conj G(conj Cell Away))))]]].
Qed.
End QaQD.
Module QaQE.
Import Base Classical.
Import words.
Import finite_map alist.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QbX QJ QaX QIh.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import lemmas.
Import QoR.
Import Parameters.
Import QoR QaQ.
Import Parameters.
Import QoR QgM.
Import QaX QAT QbX QAr Q84 QRE QgV.
Import alignment.
Import QaLz.
Lemma YcZ9 {F}(s t:state 64 F)h hp next live kinds key len p res:aligned 3 hp ->w2n hp<=w2n next ->evaluate(p,s)=(res,t) -> (forall a,w2n a+8<=w2n hp ->memory t a=memory s a) ->YeC s h hp live kinds key len ->YeC t h next live kinds key len.
Proof.
intros Al Grow E Frame((Data&Apart) &Low);split;[split;[|exact Apart]|exact Low].
destruct Data as[Zero|Slice];[left;exact Zero|right].
assert(S:YzV t key len(w2n hp)).
{ apply(YcFv s t p res key len(w2n hp)(fun a=>w2n hp<w2n a+8)E Slice).
- intros a Miss;apply Frame;lia.
- intros a Cell Bad;pose proof(YcKf key len hp a Al(proj1 Slice)Cell);lia. }
destruct S as(Fit&Bytes);split;[lia|exact Bytes].
Qed.
End QaQE.
Module QaQF.
Import Base Classical.
Import words.
Import finite_map alist.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qaf QG QN QT QU QbX QJ QaX Qad.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QaC QQ.
Import lemmas.
Import QoR.
Import Parameters.
Import QoR QaQ.
Import Parameters.
Import QoR QaC QgM.
Import QaX QAT QbX QAr QRE QcN Qai QgV.
Import QmU.
Import QaPt Qa7R QaPv Qbe Qiw QaPw QaPx QaQE.
Theorem YcZA {F}(start s t:state 64 F)h hp live kinds hdr j ret lower:mapped start ->base_addr start=n2w sourceBase ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->reached QG.entry_call start Yb9P s ->YdA s h hp live kinds ->YcO s hdr ->w2n hdr<=w2n h ->Ya s(strlit "idx")(n2w j) ->j<16 ->evaluate(Yb9P,s)=(Some(panSem.Return ret),t) ->lower<=clock t ->let next:=Yac hp(n2w 8)in exists mid last,reached QG.entry_call start YcYh mid/\evaluate(YcYh,mid)=(Some(panSem.Return ret),last) /\ locals mid=(locals s|+ (strlit "nib",ValWord hp)) /\YdA mid h next live kinds/\ YcO mid hdr/\YeC mid h next live kinds hp(n2w 1) /\ (forall addr,scratchStart<=w2n addr ->memory mid addr=memory s addr) /\ (forall addr,w2n addr+8<=w2n hp ->memory mid addr=memory s addr) /\t=YcX s last(strlit "nib") /\ (forall k l,YeC s h hp live kinds k l ->YeC mid h next live kinds k l).
Proof.
cbv zeta;intros M Base Prior Saved Site Pool Table Low Id Small E Time.
pose proof(evaluate_clock _ _ _ _ E)as Bound;pose proof(YN _ _(proj1 M)_ _ Site)as C.
destruct(YcYg start s lower M Base Prior Saved Site ltac:(lia))as(hp0&fp&sp&Ptr&Ord).
pose proof Pool as(out&dst&sec&H&_);pose proof(proj1 Ptr)as H0;rewrite H in H0;injection H0 as<-.
destruct(YcYb _ _ _ _ _ _ _ _ _ _ _ _ Site E)as(mid&last&Prefix&Hit&Tail&End&vs&pc&ls&rt&val&z& [= <-] &L&Alloc&Byte).
destruct(YcYe s _ h hp fp sp live kinds hdr j C Ptr Ord Pool Table Low Id Small Prefix)as(P&T&B&High&Below).
rewrite C in L;destruct(YAE _ _ _ _(dec_clock s)z hp fp sp val C Ptr Ord L Alloc)as(-> &Room&_).
lazymatch type of Byte with evaluate(_,?st)=_=>set(entry:=st)in Byte end.
assert(N:Ya entry(strlit "nib")hp)by(unfold entry,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity).
destruct(YG3(named "nib")(named "idx")entry mid hp(w2n hp)8 N ltac:(lia)Byte)as(Loc&_).
pose proof Ord as(_&_&_&_&_&Al&_).
assert(Keep:forall k l,YeC s h hp live kinds k l ->YeC mid h(Yac hp(n2w 8))live kinds k l).
{ intros k l Borrow;change(w2n hp+8<=w2n(Yac hp(n2w 8)))in Room.
exact(YcZ9 s(YcX s mid(strlit "nib"))h hp(Yac hp(n2w 8))live kinds k l _ _ Al ltac:(lia)Prefix Below Borrow). }
exists mid,last;split;[exact Hit|split;[exact Tail|split;[exact Loc|exact(conj P(conj T(conj B(conj High(conj Below(conj End Keep))))) )]]].
Qed.
End QaQF.
Module QaQG.
Import Base Classical.
Import words.
Import finite_map alist.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qaf QG QN QT QU QbX QJ QaX Qad.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QQ.
Import lemmas.
Import QoR.
Import Parameters.
Import QoR QaQ Qr9.
Import Parameters.
Import Qr9 QoR QgM.
Import QaX QAT QbX Q0W Qax QAr QaM6 QRE QaLE QaKY Qa78.
Theorem YcZB {F}(start s t:state 64 F)h hp live kinds nib len child ret:mapped start ->base_addr start=n2w sourceBase ->reached QG.entry_call start(Yh guestFn_node_new_ext)s ->YdA s h hp live kinds ->YeC s h hp live kinds nib len ->Ya s(strlit "nib")nib ->Ya s(strlit "nlen")len ->Ya s(strlit "child")child ->YfX live child ->evaluate(Yh guestFn_node_new_ext,s)=(Some(panSem.Return ret),t) ->let more:=fun x=>live x \/x=hp in let ks:=Ygy kinds hp extension_block in let next:=Yac hp(n2w 56)in ret=ValWord hp/\YdA t h next more ks/\ forall k l,YeC s h hp live kinds k l ->YeC t h next more ks k l.
Proof.
intros M B Site Pool(Data&Low)Ni Ln Ch Valid Run.
pose proof Pool as(out&dst&sec&Hp&_&_&_&_&_&_&_&Blocks&Graph&_).
destruct(YN3 start s(Yh guestFn_node_new_ext)M B eq_refl Site)as(base&Ptr&_&Cap&_);rewrite Hp in Ptr;injection Ptr as<-.
pose proof(YN _ _(proj1 M)_ _ Site)as C.
assert(Sc:YAw(List.map strlit["nib";"nlen";"child"])s)by(intros k[<-|[<-|[<-|[]]]];eexists;eassumption).
pose proof(YaAN s t hp ret C Hp Cap Sc Run)as Fresh.
destruct(YcJ9 start s t hp kinds live nib len child ret M B Site Hp Blocks Graph Ni Ln Ch Valid Run)as(New&Post).
destruct(Yb7t s t nib len child ret C Ni Ln Ch Run)as(n&Val&_&K&L&_);rewrite(proj1 Fresh)in Val;injection Val as<-.
split;[exact(proj1 Fresh)|split;[|intros;eapply YcLI;eassumption]].
apply(QRE.fresh_split_pool s t _ ret h hp extension_block live kinds Pool Run Fresh New Post).
- intros _;exact(YcKu s t _ ret hp 56 live kinds nib len Run Fresh Data K L).
- intros _ k l P V;rewrite K in P;rewrite L in V;injection P as<-;injection V as<-;exact Low.
Qed.
End QaQG.
Module QaQH.
Import Base Classical.
Import words.
Import finite_map alist.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qaf QG QN QT QU QbX QJ QaX.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QQ.
Import lemmas.
Import QoR.
Import Parameters.
Import QoR QaQ Qr9.
Import Parameters.
Import Qr9 QoR QgM.
Import QaX QAT QbX QAr QRE QgV.
Import QaLa QaMJ QaQG QaPl.
Theorem YcZC {F}(start s t:state 64 F)h hp live kinds x y payload size nib len ret:let args:=[x;y;payload;size]in let p:=panLang.Call None(strlit "node_new_leaf")args in mapped start ->base_addr start=n2w sourceBase ->reached QG.entry_call start p s ->YdA s h hp live kinds ->YeC s h hp live kinds nib len ->eval s x=Some(ValWord nib) ->eval s y=Some(ValWord len) ->evaluate(p,s)=(Some(panSem.Return ret),t) ->ret=ValWord hp/\YIK s t h hp live kinds hp leaf_block.
Proof.
intros args p M B At Pool Buf X Y E.
destruct(YcJx s t _ args ret E)as(vs&pc&ls&rt&u&A&L&Run&_).
assert(Tick:clock s<>0)by(intro Z;unfold p in E;rewrite evaluate_eqn in E;cbn[evaluate_body]in E;rewrite A,L,Z in E;discriminate).
assert(Site:reached QG.entry_call start pc(set_locals ls(dec_clock s)))by(eapply reached_child;[exact At|apply called_run with(rt:=rt);exists vs;tauto]).
assert(End:t=set_locals(locals t)u).
{ unfold p in E;rewrite evaluate_eqn in E;cbn[evaluate_body]in E;rewrite A,L,(proj2(N.eqb_neq _ _)Tick),fix_clock_evaluate,Run in E.
destruct(negb _)in E;[discriminate|];injection E as<-;reflexivity. }
unfold args in A;cbn[extra.OPT_MMAP]in A;rewrite X,Y in A;destruct(eval s payload)as[v|],(eval s size)as[n|];try discriminate A;injection A as<-.
assert(D:FLOOKUP Yi(strlit "node_new_leaf")=Some([(strlit "nib",One);(strlit "nlen",One);(strlit "vptr",One);(strlit "vlen",One)],(Yh guestFn_node_new_leaf,One)))by(vm_compute;reflexivity).
unfold lookup_code in L;rewrite(YN _ _(proj1 M)_ _ At),D in L;destruct(_&&_)%bool eqn:Sh in L;[injection L as<- <- <-|discriminate L].
apply andb_true_iff in Sh as(_&Rel);apply bool_decide_spec in Rel.
inversion Rel as[|? ? ? ? _ R1];subst;inversion R1 as[|? ? ? ? _ R2];subst.
inversion R2 as[|? ? ? ? Sv R3];subst;inversion R3 as[|? ? ? ? Sn _];subst.
destruct v as[[ptr]| |],n as[[sizew]| |];try discriminate Sv;try discriminate Sn.
lazymatch type of Run with evaluate(_,?en)=_=>set(entry:=en)in*end.
assert(Args:Ya entry(strlit "nib")nib/\Ya entry(strlit "nlen")len/\Ya entry(strlit "vptr")ptr/\Ya entry(strlit "vlen")sizew).
{ unfold entry,Ya;cbn[set_locals locals list.ZIP list.MAP List.map];rewrite !FLOOKUP_FUPDATE_LIST;repeat split. }
destruct Args as(N&Len&Ptr&Size).
destruct(YcLO start entry u h hp live kinds nib len ptr sizew ret M B Site Pool Buf N Len Ptr Size Run)as(R&P&Buf1).
rewrite End;split;[exact R|eapply YcYG;[exact Pool|exact P|exact Buf1]].
Qed.
Theorem YcZD {F}(start s t:state 64 F)h hp live kinds x y z nib len child ret:let args:=[x;y;z]in let call:=panLang.Call None(strlit "node_new_ext")args in mapped start ->base_addr start=n2w sourceBase ->reached QG.entry_call start call s ->YdA s h hp live kinds ->YeC s h hp live kinds nib len ->YfX live child ->eval s x=Some(ValWord nib) ->eval s y=Some(ValWord len) ->eval s z=Some(ValWord child) ->evaluate(call,s)=(Some(panSem.Return ret),t) ->ret=ValWord hp/\YIK s t h hp live kinds hp extension_block.
Proof.
intros args call M B At Pool Buf Valid X Y Z E.
destruct(YcJx s t _ args ret E)as(vs&pc&ls&rt&u&A&L&Run&MG).
assert(Tick:clock s<>0).
{ intro Zero;unfold call in E;rewrite evaluate_eqn in E;cbn[evaluate_body]in E;rewrite A,L,Zero in E;discriminate. }
assert(Site:reached QG.entry_call start pc(set_locals ls(dec_clock s))).
{ eapply reached_child;[exact At|apply called_run with(rt:=rt);exists vs;tauto]. }
assert(End:t=set_locals(locals t)u).
{ unfold call in E;rewrite evaluate_eqn in E;cbn[evaluate_body]in E;rewrite A,L,(proj2(N.eqb_neq _ _)Tick),fix_clock_evaluate,Run in E.
destruct(negb _)in E;[discriminate|];injection E as<-;reflexivity. }
unfold args in A;cbn[extra.OPT_MMAP]in A;rewrite X,Y,Z in A;injection A as<-.
assert(D:FLOOKUP Yi(strlit "node_new_ext")=Some([(strlit "nib",One);(strlit "nlen",One);(strlit "child",One)],(Yh guestFn_node_new_ext,One)))by(vm_compute;reflexivity).
unfold lookup_code in L;rewrite(YN _ _(proj1 M)_ _ At),D in L;destruct(_&&_)%bool in L;[injection L as<- <- <-|discriminate L].
lazymatch type of Run with evaluate(_,?st)=_=>set(entry:=st)in*end.
assert(N:Ya entry(strlit "nib")nib/\Ya entry(strlit "nlen")len/\Ya entry(strlit "child")child).
{ unfold entry,Ya;cbn[set_locals locals list.ZIP list.MAP List.map];rewrite !FLOOKUP_FUPDATE_LIST;repeat split. }
destruct N as(N&Len&Ch).
destruct(YcZB start entry u h hp live kinds nib len child ret M B Site Pool Buf N Len Ch Valid Run)as(R&P&Buf1).
rewrite End;split;[exact R|eapply YcYG;[exact Pool|exact P|exact Buf1]].
Qed.
End QaQH.
Module QaQI.
Import Base Classical.
Import words.
Import finite_map alist.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QG QN QT QU QbX QJ QaX.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QQ.
Import lemmas.
Import QoR.
Import Parameters.
Import QoR QaQ.
Import Parameters.
Import QoR QgX QgM.
Import QaX QAT QbX QAr QRE QcN QgV.
Import QmU.
Import QIW QaPx Qa7R QaPl QaQH.
Theorem YcZE {F}(start s t:state 64 F)h hp live kinds hdr nib child ret:mapped start ->base_addr start=n2w sourceBase ->reached QG.entry_call start YcYh s ->YdA s h hp live kinds ->YeC s h hp live kinds nib(n2w 1) ->YcO s hdr ->w2n hdr<=w2n h ->live child ->Ya s(strlit "nib")nib ->Ya s(strlit "child")child ->Ya s(strlit "ck")(Ynl(kinds child)) ->evaluate(YcYh,s)=(Some(panSem.Return ret),t) -> (kinds child=branch_block/\ret=ValWord hp/\YIK s t h hp live kinds hp extension_block) \/ (kinds child<>branch_block/\reached QG.entry_call start Yb9Q s/\evaluate(Yb9Q,s)=(Some(panSem.Return ret),t)).
Proof.
intros M B At Pool Buf T Low In N Ch K E.
let code:=eval hnf in YcYh in change(reached QG.entry_call start code s)in At;change(evaluate(code,s)=(Some(panSem.Return ret),t))in E.
lazymatch type of E with evaluate(Seq(If ?g ?call panLang.Skip)?q,_)=_=>set(guard:=g)in*;set(ext:=call)in*;change q with Yb9Q in*end.
pose proof(reached_child _ _ _ _ _ _ At(seq_left_run _ _ _))as Test.
destruct(decide(kinds child=branch_block))as[Kind|Kind].
- assert(G:eval s guard=Some(ValWord(n2w 1)))by(unfold guard;cbn[eval];rewrite K,Kind;reflexivity).
pose proof(reached_child _ _ _ _ _ _ Test(branch_run _ _ _ _ _ G))as Hit.
rewrite evaluate_eqn in E;cbn[evaluate_body]in E;rewrite fix_clock_evaluate,(Yrw _ _ _ _ G)in E.
destruct(evaluate(ext,s))as[[r|]u]eqn:Run;[injection E as -> <-|exfalso;exact(Yb9a _ _ _ _ Run)].
left;split;[exact Kind|eapply(YcZD start s u h hp live kinds(named "nib")(Const(n2w 1))(named "child")nib(n2w 1)child ret);[exact M|exact B|exact Hit|exact Pool|exact Buf|right;exact In|exact N|reflexivity|exact Ch|exact Run]].
- assert(G:eval s guard=Some(ValWord(n2w 0)))by(unfold guard;cbn[eval];rewrite K;destruct(kinds child);try reflexivity;contradiction).
assert(Skip:evaluate(If guard ext panLang.Skip,s)=(None,s))by(rewrite evaluate_eqn;cbn[evaluate_body];rewrite G;reflexivity).
right;split;[exact Kind|split;[eapply reached_child;[exact At|apply seq_right_run;exact Skip]|rewrite evaluate_eqn in E;cbn[evaluate_body]in E;rewrite fix_clock_evaluate,Skip in E;exact E]].
Qed.
End QaQI.
Module QaQJ.
Import Base Classical.
Import words.
Import finite_map alist.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QG QN QT QU QbX QJ QaX.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QQ.
Import lemmas.
Import QoR.
Import Parameters.
Import QoR QaQ.
Import Parameters.
Import QoR QgX QgM.
Import QaX QAT QbX QAr Q61 QRE QcN QgV.
Import QmU.
Import Qny QaLa QIW Qa7R QaQ0 QaQH QaPl.
Theorem YcZF {F}(start s t:state 64 F)h hp live kinds hdr cat child bl ret:mapped start ->base_addr start=n2w sourceBase ->reached QG.entry_call start YcYm s ->YdA s h hp live kinds ->YeC s h hp live kinds cat(n2w 1+bl)%w ->YcO s hdr ->w2n hdr<=w2n h ->live child ->Yu4(kinds child) ->Ya s(strlit "child")child ->Ya s(strlit "ck")(Ynl(kinds child)) ->Ya s(strlit "cat")cat ->eval s Yb9R=Some(ValWord bl) ->evaluate(YcYm,s)=(Some(panSem.Return ret),t) ->ret=ValWord hp/\YIK s t h hp live kinds hp(kinds child).
Proof.
intros M B At Pool Buf Table Low In Kind Ch K Cat Len E.
assert(Sum:eval s YcYn=Some(ValWord(n2w 1+bl)%w)).
{ unfold YcYn;cbn[eval];fold Yb9R;cbn[extra.OPT_MMAP];rewrite Len;change(Some(ValWord(n2w 1+(bl+n2w 0))%w)=Some(ValWord(n2w 1+bl)%w));rewrite(proj1 WORD_ADD_0);reflexivity. }
let p:=eval hnf in YcYm in change(reached QG.entry_call start p s)in At;change(evaluate(p,s)=(Some(panSem.Return ret),t))in E.
lazymatch type of E with evaluate(Seq(If ?g ?call panLang.Skip)?q,_)=_=>set(guard:=g)in*;set(leaf:=call)in*;set(ext:=q)in*end.
destruct Kind as[Kind|Kind];rewrite Kind in K.
- assert(G:eval s guard=Some(ValWord(n2w 1)))by(unfold guard;cbn[eval];rewrite K;reflexivity).
pose proof(reached_child _ _ _ _ _ _ At(seq_left_run _ _ _))as Test.
pose proof(reached_child _ _ _ _ _ _ Test(branch_run _ _ _ _ _ G))as Hit.
rewrite evaluate_eqn in E;cbn[evaluate_body]in E;rewrite fix_clock_evaluate,(Yrw _ _ _ _ G)in E.
destruct(evaluate(leaf,s))as[[r|]u]eqn:Run;[injection E as -> <-|exfalso;exact(Yb9a _ _ _ _ Run)].
unfold leaf in Run;lazymatch type of Run with evaluate(panLang.Call None _[?x;?y;?v;?n],_)=_=>rewrite Kind;exact(YcZC start s u h hp live kinds x y v n cat(n2w 1+bl)%w ret M B Hit Pool Buf Cat Sum Run)end.
- assert(G:eval s guard=Some(ValWord(n2w 0)))by(unfold guard;cbn[eval];rewrite K;reflexivity).
assert(Skip:evaluate(If guard leaf panLang.Skip,s)=(None,s))by(rewrite evaluate_eqn;cbn[evaluate_body];rewrite G;reflexivity).
pose proof(reached_child _ _ _ _ _ _ At(seq_right_run _ _ _ _ Skip))as Hit.
rewrite evaluate_eqn in E;cbn[evaluate_body]in E;rewrite fix_clock_evaluate,Skip in E.
unfold ext in E;destruct(YcJx s t _ _ ret E)as(vs&pc&ls&rt&u&Args&_).
change(extra.OPT_MMAP(eval s)[named "cat";YcYn;panLang.Load One(increment(strlit "child")(n2w 48))]=Some vs)in Args.
change(eval s(named "cat")=Some(ValWord cat))in Cat;cbn[extra.OPT_MMAP]in Args;rewrite Cat,Sum in Args.
destruct(eval s(panLang.Load One _))as[val|]eqn:Read;try discriminate Args.
destruct(memory s(child+n2w 48)%w)as[grand]eqn:Cell.
pose proof(YsQ s(strlit "child")child 48 grand val Ch Cell Read)as ->.
pose proof Pool as(_&_&_&_&_&_&_&_&_&_&_&_&Graph&_).
destruct(Graph child In)as(_&Edges);rewrite Kind in Edges;cbn[YET]in Edges;rewrite Cell in Edges.
lazymatch type of E with evaluate(panLang.Call None _[?x;?y;?z],_)=_=>rewrite Kind;exact(YcZD start s t h hp live kinds x y z cat(n2w 1+bl)%w grand ret M B Hit Pool Buf Edges Cat Sum Read E)end.
Qed.
End QaQJ.
Module QaQK.
Import Base Classical.
Import words.
Import finite_map alist.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qaf QG QN QT QU QbX QJ QaX Qad.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QaC QQ.
Import lemmas.
Import QoR.
Import Parameters.
Import QoR QaQ Qaa.
Import Parameters.
Import QoR QaC QgM.
Import QaX QAT QbX QAr Q61 QRE QLW QcN Qai QgV.
Import QaPc QmU Qny Qa6o QaPg Qa7R QaPb QaQJ QaPl QaQE QaPX.
Theorem YcZG {F}(start s t:state 64 F)h hp live kinds hdr seg child ret lower:mapped start ->base_addr start=n2w sourceBase ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->reached QG.entry_call start Yb9Q s ->YdA s h hp live kinds ->YeC s h hp live kinds seg(n2w 1) ->live child ->Yu4(kinds child) ->w2n hdr<=w2n h ->YcO s hdr ->Ya s(strlit "nib")seg ->Ya s(strlit "child")child ->Ya s(strlit "ck")(Ynl(kinds child)) ->evaluate(Yb9Q,s)=(Some(panSem.Return ret),t) ->lower<=clock t ->exists r,ret=ValWord r/\YIK s t h hp live kinds r(kinds child).
Proof.
intros M B Prior Saved At Pool Segment In Kind Low Table S N K Run Time.
destruct(Ysj _ _ _ _ _ _ _ _ _ _ At Run)as(vs&pc&ls&rt&v&z&last&Args&Look&Site&Cat&_&Next&Tail& ->).
change(extra.OPT_MMAP(eval s)[named "nib";Const(n2w 1);panLang.Load One(increment(strlit "child")(n2w 32));Yb9R]=Some vs)in Args.
cbn[extra.OPT_MMAP]in Args;change(eval s(named "nib")=Some(ValWord seg))in S;rewrite S in Args.
destruct(eval s(panLang.Load One _))as[rv|]eqn:Ptr;try discriminate Args;destruct(eval s Yb9R)as[sz|]eqn:Len;try discriminate Args;injection Args as<-.
destruct(memory s(child+n2w 32)%w)as[key]eqn:Key;destruct(memory s(child+n2w 40)%w)as[bl]eqn:Bl.
pose proof(YsQ s(strlit "child")child 32 key rv N Key Ptr)as ->.
pose proof(YsQ s(strlit "child")child 40 bl sz N Bl Len)as ->.
assert(D:FLOOKUP Yi(strlit "nibbles_concat")=Some([(strlit "a",One);(strlit "al",One);(strlit "b",One);(strlit "bl",One)],(Yh guestFn_nibbles_concat,One)))by(vm_compute;reflexivity).
unfold lookup_code in Look;rewrite(YN _ _(proj1 M)_ _ At),D in Look;destruct(_&&_)%bool in Look;[injection Look as<- <- <-|discriminate Look].
lazymatch type of Cat with evaluate(_,?en)=_=>set(entry:=en)in*end.
assert(Inputs:Ya entry(strlit "a")seg/\Ya entry(strlit "al")(n2w 1) /\Ya entry(strlit "b")key/\Ya entry(strlit "bl")bl).
{ unfold entry,Ya;cbn[set_locals locals list.ZIP list.MAP List.map];rewrite !FLOOKUP_FUPDATE_LIST;repeat split. }
destruct Inputs as(A&Al&Bp&Bw).
pose proof(YcY8 s h hp live kinds child key bl Pool In Kind Key Bl)as Buf.
pose proof(evaluate_clock _ _ _ _ Tail)as End;change(clock last<=clock z)in End;cbn[YcX set_locals clock]in Time.
destruct(YcY1 start entry z h hp live kinds hdr seg key(n2w 1)bl v lower M B Prior Saved Site Pool Table Low Segment Buf A Bp Al Bw Cat ltac:(lia))as(-> &Pz&Tz&New&High&Below).
lazymatch type of Tail with evaluate(_,?after)=_=>set(en:=after)in*end.
pose proof Pool as(out&dst&sec&_&_&_&_&_&_&_&_&Blocks&_).
pose proof(proj1 Blocks child In)as Room;assert(Room48:w2n child+48<=w2n hp)by(destruct Kind as[F1|F1];rewrite F1 in Room;cbn[Yc6]in Room;lia).
assert(Sum:n2w(w2n(n2w 1:word 64)+w2n bl)=(n2w 1+bl)%w)by(rewrite<-word_add_n2w,!n2w_w2n;reflexivity).
rewrite Sum in New,Pz.
assert(Loc:Ya en(strlit "cat")hp/\Ya en(strlit "ck")(Ynl(kinds child)) /\Ya en(strlit "child")child).
{ unfold en,Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;auto 6. }
destruct Loc as(Out&Ck&Nc).
pose proof(evaluate_invariants _ _ _ _ Cat)as(Dom&_).
assert(Domain:memaddrs en(child+n2w 40)%w)by(change(memaddrs z(child+n2w 40)%w);rewrite Dom;exact(YMf s _ _ _(Ybj s _ _ _ N)Len)).
assert(Cell:memory en(child+n2w 40)%w=panSem.Word bl).
{ change(memory z(child+n2w 40)%w=panSem.Word bl);rewrite Below;[exact Bl|rewrite Yq by(pose proof(w2n_lt hp);lia);lia]. }
assert(Read:eval en Yb9R=Some(ValWord bl)).
{ unfold Yb9R;cbn[eval];rewrite(Ybj en _ _ _ Nc);cbn[ValWord mem_load mem_load_f is_wf_shape];destruct(classical_dec _);[change(Some(Val(memory en(child+n2w 40)%w))=Some(ValWord bl));rewrite Cell;reflexivity|contradiction]. }
destruct(YcZF start en last h(Yac hp(n2w 1+bl)%w)live kinds hdr hp child bl ret M B Next Pz New Tz Low In Kind Nc Ck Out Read Tail)as(R&Result).
pose proof(evaluate_clock _ _ _ _ Cat)as StartClock.
destruct(YcXr start entry _ lower M B Prior Saved(proj2 delete_concat_sites)Site ltac:(lia))as(base&fp&sp&Ptrs&Order).
pose proof Pool as(_&_&_&Hp&_);pose proof(proj1 Ptrs)as Hp0;change(FLOOKUP(globals s)(strlit "heap_ptr")=Some(ValWord base))in Hp0;rewrite Hp in Hp0;injection Hp0 as<-.
destruct Order as(_&Cap&_&_&_&Align&_).
assert(Grow:w2n hp<=w2n(Yac hp(n2w 1+bl)%w)).
{ destruct New as((Dat&_) &_);destruct Dat as[Zero|(Fit&_)];[|lia].
exfalso;pose proof(proj1(YcXz s h hp live kinds key bl Buf))as LenFit.
rewrite<-Sum in Zero;apply(f_equal(@w2n 64))in Zero;rewrite w2n_n2w,N.mod_small in Zero;change(w2n(n2w 1:word 64))with 1 in*;change(w2n(n2w 0:word 64))with 0 in*;[lia|change(1+w2n bl<18446744073709551616);unfold scratchStart in Cap;destruct LenFit;lia]. }
exists(Yac hp(n2w 1+bl)%w);split;[exact R|].
apply(YcYH s en _ h hp(Yac hp(n2w 1+bl)%w)live kinds _ _);[|exact Result].
intros k l H;exact(YcZ9 entry z h hp(Yac hp(n2w 1+bl)%w)live kinds k l _ _ Align Grow Cat Below H).
Qed.
End QaQK.
Module QaQL.
Import Base Classical.
Import words.
Import finite_map alist.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QG QN QT QU QbX QJ QaX Qad.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QQ.
Import lemmas.
Import QoR.
Import Parameters.
Import QoR QaQ.
Import Parameters.
Import QoR QgM.
Import QaX QAT QbX QAr Q61 QRE QcN Qai QgV.
Import Qa7S Qac QaPs QaPl QaQF QaQI QaQK.
Theorem YcZH {F}(start s t:state 64 F)h hp live kinds hdr node j ret lower:mapped start ->base_addr start=n2w sourceBase ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->reached QG.entry_call start Yb9t s ->YdA s h hp live kinds ->live node ->kinds node=branch_block ->YcO s hdr ->w2n hdr<=w2n h ->Ya s(strlit "node")node ->Ya s(strlit "idx")(n2w j) ->j<16 ->evaluate(Yb9t,s)=(Some(panSem.Return ret),t) ->lower<=clock t ->exists r k,ret=ValWord r/\Yu4 k/\YIK s t h hp live kinds r k.
Proof.
intros M B Prior Saved At Pool In Kind Table Low Node Id Small E Time.
destruct(YcYa _ start s t h hp live kinds node j ret(path_mapped _ _ _ _ M At)Pool In Kind Node Id Small At E)as(child&en&last&Member&Non&NotHash& -> &Site&Run&End).
lazymatch type of Run with evaluate(_,?st)=_=>set(entry:=st)in*end.
assert(I:Ya entry(strlit "idx")(n2w j))by(unfold entry,Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;exact Id).
assert(Time1:lower<=clock last)by(rewrite End in Time;exact Time).
destruct(YcZA start entry last h hp live kinds hdr j ret lower M B Prior Saved Site Pool Table Low I Small Run Time1)as(mid&final&Choice&Tail&Loc&P&T&Buf&High&Below&Finish&Preserve).
assert(Args:Ya mid(strlit "nib")hp/\Ya mid(strlit "child")child/\Ya mid(strlit "ck")(Ynl(kinds child)))by(unfold Ya;rewrite Loc;unfold entry;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;auto).
destruct Args as(N&Ch&K).
assert(Tf:lower<=clock final)by(rewrite Finish in Time1;exact Time1).
assert(Lift:forall r k,YIK mid final h(Yac hp(n2w 8))live kinds r k ->YIK s t h hp live kinds r k).
{ intros r k H;rewrite End,Finish;apply(YcYH s mid _ h hp(Yac hp(n2w 8))live kinds r k);[exact Preserve|exact H]. }
destruct(YcZE start mid final h(Yac hp(n2w 8))live kinds hdr hp child ret M B Choice P Buf T Low Member N Ch K Tail)as[(_&R&H)|(NotBranch&Hit&Cat)].
- exists(Yac hp(n2w 8)),extension_block;split;[exact R|split;[right;reflexivity|exact(Lift _ _ H)]].
- assert(Path:Yu4(kinds child))by(destruct(kinds child);unfold Yu4 in*;intuition congruence).
destruct(YcZG start mid final h(Yac hp(n2w 8))live kinds hdr hp child ret lower M B Prior Saved Hit P Buf Member Path Low T N Ch K Cat Tf)as(r&R&H).
exists r,(kinds child);exact(conj R(conj Path(Lift _ _ H))).
Qed.
End QaQL.
Module QaQM.
Import Base Classical.
Import words.
Import finite_map alist.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qaf QG QN QT QU QbX QJ QaX.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QQ.
Import lemmas.
Import QoR.
Import Parameters.
Import QoR QaQ.
Import Parameters.
Import QoR QgM.
Import QaX QAT QbX QAr Q61 QRE QcN Qai QgV.
Import Qa7S Qgh QaPj QaQ2 QaQL QaPl QaQH QaPe QaPi Qa6q Qsg.
Lemma YcZI {F}(s:state 64 F)h hp live kinds key:YeC s h hp live kinds key(n2w 0).
Proof. split;[split;[left;reflexivity|]|];intros a(j&Bound&_);change(j<0)in Bound;lia. Qed.
Theorem YcZJ {F}(start s t:state 64 F)h hp live kinds hdr node j ret lower:mapped start ->base_addr start=n2w sourceBase ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->reached QG.entry_call start Yb9s s ->YdA s h hp live kinds ->live node ->kinds node=branch_block ->YcO s hdr ->w2n hdr<=w2n h ->Ya s(strlit "node")node ->Ya s(strlit "idx")(n2w j) ->j<16 ->evaluate(Yb9s,s)=(Some(panSem.Return ret),t) ->lower<=clock t ->exists r k,ret=ValWord r/\(k=branch_block \/Yu4 k) /\YIK s t h hp live kinds r k/\ YcO t hdr/\(forall a,scratchStart<=w2n a ->memory t a=memory s a).
Proof.
intros M B Prior Saved At Pool In Kind Table Low N Id Small E Time.
pose proof(YN _ _(proj1 M)_ _ At)as C.
let body:=eval hnf in Yb9s in change(reached QG.entry_call start body s)in At;change(evaluate(body,s)=(Some(panSem.Return ret),t))in E.
destruct(YcYC _ _ _ _ _ _ _ _ At eq_refl E)as[(Zero&Leaf)|(More&Rest)].
- pose proof(Yb7B _ _ _ s t ret C Leaf)as G.
pose proof(YcYA _ _ _ _ _ _ Zero G)as Site.
apply after_mpt_guard in Leaf;[|exact C].
pose proof(YcZI s h hp live kinds node)as Empty.
lazymatch type of Leaf with evaluate(panLang.Call None _[?x;?y;?p;?l],_)=_=>destruct(YcY4 start s t h hp live kinds hdr x y p l node(n2w 0)ret M B Site Pool Empty Low Table N eq_refl Leaf)as(R&_&T&High);destruct(YcZC start s t h hp live kinds x y p l node(n2w 0)ret M B Site Pool Empty N eq_refl Leaf)as(_&Root)end.
exists hp,leaf_block;split;[exact R|split;[right;left;reflexivity|exact(conj Root(conj T High))]].
- destruct(YcYC _ _ _ _ _ _ _ _ More eq_refl Rest)as[(Hit&One)|(_&Last)].
+destruct(YcYq start s t h hp live kinds hdr node j ret lower M B Prior Saved Hit Pool In Kind Table Low N Id Small One Time)as(r&R&_&T&High).
destruct(YcZH start s t h hp live kinds hdr node j ret lower M B Prior Saved Hit Pool In Kind Table Low N Id Small One Time)as(r2&k&R2&Path&Root).
rewrite R in R2;injection R2 as<-;exists r,k;exact(conj R(conj(or_intror Path)(conj Root(conj T High)))).
+destruct(YmR s t(Var Local(strlit "node"))node ret N Last)as(-> & ->).
exists node,branch_block;split;[reflexivity|split;[left;reflexivity|split;[|split;[exact Table|intros;reflexivity]]]].
exists hp,live,kinds;split;[exact Pool|split;[exact In|split;[exact Kind|auto]]].
Qed.
End QaQM.
Module QaQN.
Import Base Classical.
Import words.
Import finite_map alist.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qaf QG QN QT QU QbX QJ QaX.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QaN QQ.
Import lemmas.
Import QoR.
Import Parameters.
Import QoR QaQ.
Import Parameters.
Import QoR QaN QgM.
Import QaX QAT QbX QAr Q61 QRE Qaj QcN Qai QgV.
Import Qdb QqL QB3 QjB QcL QaA QaMR QaQM QaPl.
Theorem YcZK {F}(start s t:state 64 F)h hp live kinds hdr node ret lower:mapped start ->base_addr start=n2w sourceBase ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->reached QG.entry_call start(Yh guestFn__collapse_branch)s ->Ya s(strlit "node")node ->YdA s h hp live kinds ->live node ->kinds node=branch_block ->YcO s hdr ->w2n hdr<=w2n h ->evaluate(Yh guestFn__collapse_branch,s)=(Some(panSem.Return ret),t) ->lower<=clock t ->exists r k,ret=ValWord r/\(k=branch_block \/Yu4 k) /\YIK s t h hp live kinds r k/\YcO t hdr/\ (forall a,scratchStart<=w2n a ->memory t a=memory s a).
Proof.
intros M Base Prior Saved At Node Pool In Kind Table Low E Time;pose proof(YN _ _(proj1 M)_ _ At)as C.
do 3(let val:=fresh "v" in let fin:=fresh "after" in destruct(declaration_return_frame _ _ _ _ _ _ _ _ _ At E)as(val&fin&Read&_&Inner&Tail& ->);injection Read as<-;clear At E;rename Inner into At;rename Tail into E).
lazymatch type of E with evaluate(Seq _ ?q,?en)=(_,?last)=>set(entry:=en)in*;change(evaluate(Seq Yb9b q,entry)=(Some(panSem.Return ret),last))in E end.
destruct(YdO _ _ _ _ _(fun a b w R=>Yb9g scan_guard Yb9c(@YiM F Yb9c eq_refl)a b _ R)E)as(mid&Scan&Cases).
pose proof(reached_child _ _ _ _ _ _ At(seq_right_run _ _ _ _ Scan))as CasesAt.
assert(Inputs:Ya entry(strlit "node")node/\Ya entry(strlit "i")(n2w 0) /\Ya entry(strlit "idx")(n2w 0))by(unfold entry,Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;auto).
destruct Inputs as(Ne&I&J);assert(I0:Yb9d entry)by(exists 0;split;[lia|exact J]).
destruct(Yb9f entry mid 0 ltac:(lia)I I0 Scan)as(j&Bound&Jm).
pose proof(YgH no_reads(@Yh3 F)Yb9b eq_refl entry mid _ C Scan)as Data.
pose proof(f_equal fst Data:memory mid=memory s)as Mem;pose proof(f_equal snd Data:globals mid=globals s)as G.
pose proof(evaluate_invariants _ _ _ _ Scan)as(Dom&_&End&_).
assert(Nm:Ya mid(strlit "node")node)by(unfold Ya;rewrite(Ybg(strlit "node")Yb9b eq_refl entry mid _ Scan Logic.I);exact Ne).
destruct(declaration_return_frame _ _ _ _ _ _ _ _ _ CasesAt Cases)as(vl&last&Read&_&Site&Run& ->).
set(u:=set_var(strlit "vl")vl mid)in*.
assert(Loc:Ya u(strlit "node")node/\Ya u(strlit "idx")(n2w j))by(unfold u,Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;auto).
destruct Loc as(N&Id).
destruct(YSo s u h hp live kinds Mem G Dom End)as(P&Buf).
assert(T:YcO u hdr)by(apply(YqT s u hdr hdr Table(N.le_refl _));[change(FLOOKUP(globals mid)(strlit "bs")=FLOOKUP(globals s)(strlit "bs"));rewrite G;reflexivity|exact Dom|intros a _ _;change(memory mid a=memory s a);rewrite Mem;reflexivity]).
destruct(YcZJ start u last h hp live kinds hdr node j ret lower M Base Prior Saved Site(P Pool)In Kind T Low N Id Bound Run Time)as(r&k&R&K&Result&Final&High).
exists r,k;split;[exact R|split;[exact K|split;[eapply(YcYH s u _ h hp hp live kinds r k);[exact Buf|exact Result]|split;[exact Final|]]]].
intros a Up;change(memory last a=memory s a);rewrite High by exact Up;change(memory mid a=memory s a);rewrite Mem;reflexivity.
Qed.
End QaQN.
Module QaQO.
Import Base Classical.
Import words.
Import finite_map alist.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qaf QG QN QT QU QbX QJ QaX.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QQ.
Import lemmas.
Import QoR.
Import Parameters.
Import QoR QaQ.
Import Parameters.
Import QoR QgM.
Import QaX QAT QbX QAr Q61 QRE QcN Qai QgV.
Import QR5.
Import QaQN QaPl.
Theorem YcZL {F}(start s t:state 64 F)h hp live kinds hdr node arg lower:let call:=panLang.Call(Some(Some(Local,strlit "res"),None))(strlit "_collapse_branch")[arg]in mapped start ->base_addr start=n2w sourceBase ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->reached QG.entry_call start call s ->eval s arg=Some(ValWord node) ->YdA s h hp live kinds ->live node ->kinds node=branch_block ->YcO s hdr ->w2n hdr<=w2n h ->evaluate(call,s)=(None,t) ->lower<=clock t ->exists r k,Ya t(strlit "res")r/\(k=branch_block \/Yu4 k) /\YIK s t h hp live kinds r k/\YcO t hdr/\ (forall a,scratchStart<=w2n a ->memory t a=memory s a) /\(forall key w,key<>strlit "res" ->Ya s key w ->Ya t key w).
Proof.
intros call M Base Prior Saved At N Pool In Kind Table Low E Time;pose proof(YN _ _(proj1 M)_ _ At)as C.
pose proof(YB6 _ _ _ _ _ E)as Tick.
destruct(YqI _ _ _ _ _ E)as(args&pc&ls&rt&rv&z&Args&L&Run& ->).
pose proof Args as Orig.
change(extra.OPT_MMAP(eval s)[arg]=Some args)in Args;cbn[extra.OPT_MMAP]in Args.
rewrite N in Args;injection Args as<-.
assert(Site:reached QG.entry_call start pc(set_locals ls(dec_clock s))).
{ eapply reached_child;[exact At|apply called_run with(rt:=rt);eexists;split;[exact Orig|split;[exact L|exact Tick]]]. }
assert(D:FLOOKUP Yi(strlit "_collapse_branch")=Some([(strlit "node",One)],(Yh guestFn__collapse_branch,One)))by(vm_compute;reflexivity).
unfold lookup_code in L;rewrite C,D in L;destruct(_&&_)%bool in L;[injection L as<- <- <-|discriminate L].
lazymatch type of Run with evaluate(_,?en)=_=>set(entry:=en)in*end.
assert(En:Ya entry(strlit "node")node)by(unfold entry,Ya;cbn[set_locals locals list.ZIP list.MAP List.map];rewrite !FLOOKUP_FUPDATE_LIST;reflexivity).
destruct(YcZK start entry z h hp live kinds hdr node rv lower M Base Prior Saved Site En Pool In Kind Table Low Run Time)as(r&k& -> &K&Result&T&High).
exists r,k;split;[unfold Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity|split;[exact K|split;[exact Result|split;[exact T|split;[exact High|]]]]].
intros key w Ne V;unfold Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide _);congruence.
Qed.
End QaQO.
Module QaQP.
Import Base Classical.
Import words.
Import finite_map alist.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QG QN QT QU QbX QJ QaX.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QaZ QaC Qk6 QQ.
Import lemmas.
Import QoR.
Import Parameters.
Import QoR Ql0 QaQ Qr9.
Import Parameters.
Import Qr9 QoR QgX QaC QMY QgM.
Import QaX QAT QbX QAr Q61 QRE QcN Qai QgV.
Import QmU.
Import QaMR QaPm QaPn QaQ9 QaQD QaPl QaQO Qnm Qa7O.
Lemma YcZM {F}(s:state 64 F)q w:Ya s YbB q ->memory s(q+n2w 16)%w=panSem.Word(n2w 3) ->eval s YbA2=Some(ValWord w) ->w=n2w 0.
Proof.
intros T Cell G;unfold YbA2 in G;set(e:=panLang.Load One(increment YbB(n2w 16)))in G.
cbn[eval]in G;fold e in G;destruct(eval s e)as[v|]eqn:R;[|discriminate].
rewrite(YUa _ _ _ _ _ T Cell R)in G;injection G as<-;reflexivity.
Qed.
Theorem YcZN {F}(start s t:state 64 F)h hp live kinds hdr low q node idx child fs lower:mapped start ->base_addr start=n2w sourceBase ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->reached QG.entry_call start YoJ s ->YdA s h hp live kinds ->live node ->kinds node=branch_block ->YfX live child ->w2n idx<16 ->YcO s hdr ->w2n hdr<=w2n h ->w2n hp<=low ->scratchStart<=low ->Y2m s low(saved_branch q node idx::fs) ->Ya s YbB q ->Ya s(strlit "res")child ->evaluate(YoJ,s)=(None,t) ->lower<=clock t ->exists r k,Ya t(strlit "res")r/\(k=branch_block \/Yu4 k) /\YIK s t h hp live kinds r k/\ YcO t hdr/\Ya t YbB(YWo fs) /\Y2m t low fs.
Proof.
intros M B Prior Saved At Pool In Kind Valid Id Table Low Bound Scratch Stack Top Res E Time.
pose proof Stack as(_&_&_&Words&_);rewrite Yb8s in At,E.
destruct(YwI _ _ _ _ _ _ _ _ At E)as(v&z&Read&Site&Body& ->).
assert(Cell:memory s(q+n2w 8)%w=panSem.Word node)by(apply(Words 8 node);cbn;tauto).
pose proof(YUa s q 8 node v Top Cell Read)as ->.
set(en:=set_var(strlit "fnode")(ValWord node)s)in*.
assert(Args:Ya en YbB q/\Ya en(strlit "fnode")node/\Ya en(strlit "res")child)by(unfold en,Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;auto).
destruct Args as(Te&N&R);destruct(Ya5 _ _ _ _ Body)as(mid&Finish&Pop).
pose proof(reached_child _ _ _ _ _ _ Site(seq_left_run _ _ _))as Test.
rewrite unwind_branches in Test,Finish;rewrite evaluate_eqn in Finish;cbn[evaluate_body]in Finish.
destruct(eval en YbA2)as[[[w]| |]|]eqn:G;try discriminate Finish.
pose proof(YcZM en q w Te(Words 16(n2w 3)ltac:(cbn;tauto))G)as ->.
pose proof(reached_child _ _ _ _ _ _ Test(branch_run _ _ _ _ _ G))as Arm.
change(evaluate(Yb9z,en)=(None,mid))in Finish.
destruct(Ya5 _ _ _ _ Finish)as(u&Store&Call).
pose proof(reached_child _ _ _ _ _ _ Arm(seq_right_run _ _ _ _ Store))as Hit.
destruct(YcZ8 en u h hp live kinds hdr low q node idx child fs Pool In Kind Valid Id Table Low Bound Stack Te N R Store)as(P&T&St&Buff&Loc&Gl&Slot&Away).
assert(Nu:Ya u(strlit "fnode")node/\Ya u YbB q)by(unfold Ya;rewrite Loc;auto).
destruct Nu as(Fn&Tu);pose proof(evaluate_clock _ _ _ _ Pop)as End;change(lower<=clock z)in Time.
destruct(YcZL start u mid h hp live kinds hdr node(named "fnode")lower M B Prior Saved Hit Fn P In Kind T Low Call ltac:(lia))as(r&k&Rm&Path&Root&Tm&High&Stay).
assert(Sm:Y2m mid low(saved_branch q node idx::fs))by(apply(YcYy u mid _ _ St);intros;apply High;lia).
destruct(YcZ0 mid z low(saved_branch q node idx)fs r Sm(Stay YbB q ltac:(discriminate)Tu)Rm Pop)as(Tz&Rz&Sz&Mem&Globals).
pose proof(evaluate_invariants _ _ _ _ Pop)as(Dom&_&Be&_).
assert(Result:YIK s z h hp live kinds r k).
{ destruct Root as(nh&more&ks&Pm&Member&K&Old&Buf).
destruct(YSo mid z h nh more ks Mem Globals Dom Be)as(Pz&Bz).
exists nh,more,ks;split;[exact(Pz Pm)|split;[exact Member|split;[exact K|split;[exact Old|intros;apply Bz,Buf,Buff;assumption]]]]. }
assert(Tab:YcO z hdr)by(apply(YqT mid z hdr hdr Tm(N.le_refl _));[rewrite Globals;reflexivity|exact Dom|intros;rewrite Mem;reflexivity]).
exists r,k;split;[apply YcJ;[discriminate|exact Rz]|split;[exact Path|split;[exact Result|split;[exact Tab|split;[apply YcJ;[discriminate|exact Tz]|exact Sz]]]]].
Qed.
End QaQP.
Module QaQQ.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem.
Import QN.
Open Scope N_scope.
Import panLang.
Import QQ QT QJ Qjb Qnm.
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
Import QaM Qar Qwt Qav QG Qlc QiZ QCF Quj QAR Qf7.
Import FrameIterationWork Qa3.
Import QCl Qai Qcc Qnm.
Definition YcZO(p:prog 64):bool:=match p with|While _(Dec k _ _ _) =>bool_decide(k=strlit "fnode") |_=>false end.
Example delete_unwind_excludes_writers:forallb(YaD YcZO Ynx)(functions guestAst)=true.
Proof. vm_compute;reflexivity. Qed.
Example delete_unwind_excludes_initializers:forallb(YaD YcZO Ykd)(functions guestAst)=true.
Proof. vm_compute;reflexivity. Qed.
Theorem YcZP {F}(s u:state 64 F)lower:mapped s ->base_addr s=n2w sourceBase ->YC QG.entry_call s lower ->YB QG.entry_call s lower ->reached QG.entry_call s(While Yig YoJ)u ->lower<=clock u ->YZ u.
Proof.
intros M B Early Saved At Bound.
apply(Yld YcZO s u(While Yig YoJ)lower delete_unwind_excludes_writers delete_unwind_excludes_initializers);try assumption;try reflexivity.
Qed.
End QaQQ.
Module QaQR.
Import Base Classical.
Import words.
Import finite_map alist.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QG QN QT QU QbX QJ QaX.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QQ.
Import lemmas.
Import Qd0 QoR Qjb.
Import Parameters.
Import QoR QaQ Qr9.
Import Parameters.
Import Qr9 QoR QgX QgM.
Import QaX QAT QbX QAr QRE QcN Qai QgV.
Import QaPm QaPn QaQP QaQQ QaQC Qnm.
Definition YcZQ {F}(s:state 64 F)h hdr low fs:=exists hp live kinds r,YdA s h hp live kinds/\YcO s hdr/\ YfX live r/\(r=n2w 0 \/kinds r<>hashed_block) /\Ya s(strlit "res")r/\Ya s YbB(YWo fs) /\ Y2m s low fs/\List.Forall(Y4m s h hp live kinds)fs.
Theorem YcZR {F}(start:state 64 F)h hdr low lower:mapped start ->base_addr start=n2w sourceBase ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->w2n hdr<=w2n h ->scratchStart<=low ->forall extra fs s t,List.Forall YcZ5 extra ->YcZQ s h hdr low(extra++fs) ->reached QG.entry_call start(While Yig YoJ)s ->evaluate(While Yig YoJ,s)=(None,t) ->lower<=clock t ->exists u,YcZQ u h hdr low fs/\reached QG.entry_call start(While Yig YoJ)u/\ evaluate(While Yig YoJ,u)=(None,t) /\clock u<=clock s.
Proof.
intros M B Prior Saved Low Floor extra;induction extra as[|f rest IH];intros fs s t Branches Inputs At E Time.
- exists s;split;[exact Inputs|split;[exact At|split;[exact E|lia]]].
- inversion Branches as[|? ? Is Tail];subst;destruct f as[q node seg len|q node idx];[contradiction|].
destruct Inputs as(hp&live&kinds&child&Pool&T&Valid&_&R&Top&Stack&Frames).
inversion Frames as[|? ? Data Rem];subst;destruct Data as(In&Kind&Small).
pose proof Stack as((Lo&Nz&_) &_).
change(Ya s YbB q)in Top;change(q<>n2w 0)in Nz.
assert(G:eval s Yig=Some(ValWord(n2w 1))).
{ cbn[Yig Yvt eval];rewrite Top;cbn[YWo saved_address ValWord asm.word_cmp];destruct(bool_decide(q=n2w 0))eqn:Zero;[apply bool_decide_spec in Zero;contradiction|reflexivity]. }
pose proof(evaluate_clock _ _ _ _ E)as Cs.
destruct(YcZP start s lower M B Prior Saved At ltac:(lia))as(base&fp&sp& (Heap&_) &_&Cap&_).
pose proof Pool as(_&_&_&Hp&_);rewrite Hp in Heap;injection Heap as<-.
rewrite evaluate_eqn in E;cbn[evaluate_body]in E;rewrite G in E;cbn[ValWord bool_decide]in E;destruct(clock s=?0)eqn:Tick;[discriminate E|apply N.eqb_neq in Tick];rewrite fix_clock_evaluate in E.
destruct(evaluate(YoJ,dec_clock s))as[[o|]mid]eqn:Row.
+pose proof(YfU YoJ eq_refl _ _ _ Row)as Flow;destruct o;try contradiction;discriminate E.
+assert(Site:reached QG.entry_call start YoJ(dec_clock s))by(eapply reached_child;[exact At|eapply while_body_run;[exact G|discriminate|exact Tick]]).
assert(Next:reached QG.entry_call start(While Yig YoJ)mid)by(eapply reached_child;[exact At|eapply while_next_run;[exact G|discriminate|exact Tick|exact Row|auto]]).
pose proof(evaluate_clock _ _ _ _ E)as Cm.
destruct(YcZN start(dec_clock s)mid h hp live kinds hdr low q node idx child(rest++fs)lower M B Prior Saved Site Pool In Kind Valid Small T Low ltac:(lia)Floor Stack Top R Row ltac:(lia))as(r&k&Out&Tags&Root&T2&Parent&St).
destruct(YcYK(dec_clock s)mid h hp live kinds r k(rest++fs)Root Rem)as(nh&more&ks&P&L&Tag&Fr).
assert(Ready:YcZQ mid h hdr low(rest++fs)).
{ exists nh,more,ks,r;split;[exact P|split;[exact T2|split;[right;exact L|split;[right;rewrite Tag;destruct Tags as[->|[->| ->]];discriminate|exact(conj Out(conj Parent(conj St Fr)))]]]]. }
destruct(IH fs mid t Tail Ready Next E Time)as(u&Final&Reached&End&Cu).
pose proof(evaluate_clock _ _ _ _ Row)as Cr;change(clock mid<=clock s-1)in Cr.
exists u;split;[exact Final|split;[exact Reached|split;[exact End|lia]]].
Qed.
End QaQR.
Module QaQS.
Import Base Classical.
Import words.
Import finite_map alist.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qaf QN QT QU QbX QJ QaX.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QaN QaC.
Import lemmas.
Import Qlv Qs0 QoR.
Import Parameters.
Import QoR Qlv QaQ Qaa.
Import Parameters.
Import QoR QgX QaC QaN QI2 QgM.
Import QSG QaX QAT QbX QgM QgX QdH Qaj QSg QI2 QaMD Qlv QaN QRE QcN Qaa QAr QaMR QaP9 QaPA.
Theorem YcZS {F}(s t:state 64 F)h hp live kinds node hdr top:code s=Yi ->YdA s h hp live kinds ->live node ->kinds node=leaf_block ->node<>n2w 0 ->theWord(memory s node)=n2w 1 ->Ya s(strlit "node")node ->Ya s YbB top ->w2n hdr<=w2n h ->YcO s hdr ->evaluate(YiF,s)=(None,t) -> (Ya t(strlit "res")node \/Ya t(strlit "res")(n2w 0)) /\YdA t h hp live kinds/\YcO t hdr/\ Ya t(strlit "go")(n2w 0) /\Ya t YbB top/\(forall k l,YeC s h hp live kinds k l ->YeC t h hp live kinds k l) /\(forall a,w2n hp<=w2n a ->memory t a=memory s a).
Proof.
intros C Pool In Kind Nz Tag N Top Low Table E.
destruct(YcXG s s t node C(reached_root _ _)N Nz E)as(u&z&Site&Path&Run& ->).
destruct(YcXF s u h hp live kinds hdr node C N Pool In Low Table Path)as(K&Off&Pu&Tu&Buf&Keep).
rewrite Tag in K;pose proof(branch_guard u _(n2w 1)(n2w 1)K)as Test;let p:=eval hnf in YcHE in change(evaluate(p,u)=(None,z))in Run;rewrite(Yrw _ _ _ _ Test)in Run.
pose proof(YN _ _ C _ _ Site)as Cu.
pose proof(YgH YaEs(@YPG F)YcLB eq_refl u z None Cu Run)as Obs.
pose proof(evaluate_invariants _ _ _ _ Run)as(Dom&_&End&_).
pose proof(f_equal fst Obs:memory z=memory u)as Mem;pose proof(f_equal snd Obs:globals z=globals u)as G.
pose proof(Keep(strlit "node")node ltac:(discriminate)ltac:(discriminate)N)as Nu.
destruct(YcHJ s u node C N Path)as(_&_&W).
destruct(Ybiu(YcHI s(theWord(memory s node)))u node C(YcHK s _(strlit "node")node ltac:(discriminate)ltac:(discriminate)N)W)as(_&Away).
split.
- destruct(YcLD u z node Cu Nu Run)as[R|R];[left|right];apply YcJ;[discriminate|exact R|discriminate|exact R].
- split;[exact(proj1(YSo u z h hp live kinds Mem G Dom End)Pu)|split].
+change(YcO z hdr);apply(YqT u z hdr hdr Tu(N.le_refl _));[rewrite G;reflexivity|exact Dom|intros;rewrite Mem;reflexivity].
+split;[apply YcJ;[discriminate|unfold Ya;rewrite(Ybg(strlit "go")YcLB eq_refl _ _ _ Run I);exact Off]|split].
*apply YcJ;[discriminate|unfold Ya;rewrite(Ybg YbB YcLB eq_refl _ _ _ Run I);exact(Keep YbB top ltac:(discriminate)ltac:(discriminate)Top)].
*split;[intros k l B;exact(proj2(YSo u z h hp live kinds Mem G Dom End)k l(Buf k l B))|].
intros a High;change(memory z a=memory s a);rewrite Mem.
destruct Pool as(out&dst&sec&_&_&_&_&_&_&_&_&Blocks&_).
pose proof(proj1 Blocks node In)as Room;rewrite Kind in Room;cbn[Yc6]in Room.
apply Away;intros ->;rewrite Yq in High by(pose proof(w2n_lt hp);lia);lia.
Qed.
End QaQS.
Module QaQT.
Import Base Classical.
Import words.
Import finite_map alist.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QU QbX QJ QaX.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QaC.
Import lemmas.
Import Qlv QoR.
Import Parameters.
Import QoR Qlv QaQ Qaa.
Import Parameters.
Import QoR QgX QaC QI2 QgM.
Import QSG QaX QAT QbX QgM QgX QdH QSg QI2 Qlv QRE QcN Qaa QAr QaP9 QaPA QaPq.
Theorem YcZT {F}(s t:state 64 F)h hp live kinds node hdr top len:code s=Yi ->YdA s h hp live kinds ->live node ->kinds node=branch_block ->node<>n2w 0 ->theWord(memory s node)=n2w 3 ->Ya s(strlit "node")node ->Ya s YbB top ->Ya s(strlit "level")len ->Ya s(strlit "klen")len ->memory s(node+n2w 168)%w=panSem.Word(n2w 0) ->w2n hdr<=w2n h ->YcO s hdr ->evaluate(YiF,s)=(None,t) ->Ya t(strlit "res")node/\YdA t h hp live kinds/\YcO t hdr/\ Ya t(strlit "go")(n2w 0) /\Ya t YbB top/\(forall k l,YeC s h hp live kinds k l ->YeC t h hp live kinds k l) /\(forall a,w2n hp<=w2n a ->memory t a=memory s a).
Proof.
intros C Pool In Kind Nz Tag N Top Lev Len Empty Low Table E.
destruct(YcXG s s t node C(reached_root _ _)N Nz E)as(u&z&Site&Path&Run& ->).
destruct(YcXF s u h hp live kinds hdr node C N Pool In Low Table Path)as(K&Off&Pu&Tu&Buf&Keep).
rewrite Tag in K;pose proof(branch_guard u _(n2w 3)(n2w 1)K)as T1;pose proof(branch_guard u _(n2w 3)(n2w 2)K)as T2.
let p:=eval hnf in YcHE in change(evaluate(p,u)=(None,z))in Run;rewrite(Ynk _ _ _ _ T1),(Ynk _ _ _ _ T2)in Run.
destruct(YcHJ s u node C N Path)as(_&_&W).
destruct(Ybiu(YcHI s(theWord(memory s node)))u node C(YcHK s _(strlit "node")node ltac:(discriminate)ltac:(discriminate)N)W)as(_&Away).
assert(EmptyU:memory u(node+n2w 168)%w=panSem.Word(n2w 0)).
{ rewrite Away;[exact Empty| | |];intro Bad;apply WORD_EQ_ADD_LCANCEL in Bad;discriminate. }
pose proof(YcYY u z node len(Keep(strlit "level")len ltac:(discriminate)ltac:(discriminate)Lev)(Keep(strlit "klen")len ltac:(discriminate)ltac:(discriminate)Len)(Keep(strlit "node")node ltac:(discriminate)ltac:(discriminate)N)EmptyU Run)as ->.
split;[apply YcJ;[discriminate|unfold Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity]|split;[exact Pu|split;[exact Tu|]]].
split;[apply YcJ;[discriminate|unfold Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact Off]|split].
- apply YcJ;[discriminate|unfold Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact(Keep YbB top ltac:(discriminate)ltac:(discriminate)Top)].
- split;[exact Buf|intros a High;change(memory u a=memory s a)].
destruct Pool as(out&dst&sec&_&_&_&_&_&_&_&_&Blocks&_).
pose proof(proj1 Blocks node In)as Room;rewrite Kind in Room;cbn[Yc6]in Room.
apply Away;intros ->;rewrite Yq in High by(pose proof(w2n_lt hp);lia);lia.
Qed.
End QaQT.
Module QaQU.
Import Base Classical.
Import words.
Import finite_map alist.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qaf QG QN QT QU QbX QJ QaX.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QaC QQ.
Import lemmas.
Import Qlv QoR.
Import Parameters.
Import QoR Qlv QaQ Qaa.
Import Parameters.
Import QoR QgX QaC QI2 QgM.
Import QSG QaX QAT QbX QgM QgX QdH QSg QI2 Qlv QRE Q8T QcN Qaa QAr QaP9 QaPA Qai QaQ8 QaQ4.
Theorem YcZU {F}(start s t:state 64 F)h hp live kinds node hdr top len lower:mapped start ->base_addr start=n2w sourceBase ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->reached QG.entry_call start YiF s ->YdA s h hp live kinds ->live node ->kinds node=branch_block ->node<>n2w 0 ->Ya s(strlit "node")node ->Ya s YbB top ->Ya s(strlit "level")len ->Ya s(strlit "klen")len ->memory s(node+n2w 168)%w<>panSem.Word(n2w 0) ->w2n hp<=scratchStart ->w2n hdr<=w2n h ->YcO s hdr ->evaluate(YiF,s)=(None,t) ->lower<=clock t ->exists r,Ya t(strlit "res")r/\path_returned_root t h r/\YcO t hdr/\ Ya t(strlit "go")(n2w 0) /\Ya t YbB top/\(forall a,scratchStart<=w2n a ->memory t a=memory s a).
Proof.
intros M B Prior Saved At Pool In Kind Nz N Top Lev Len Non Cap Low Table E Time.
pose proof(YN _ _(proj1 M)_ _ At)as C.
destruct(YcXG start s t node(proj1 M)At N Nz E)as(u&z&Site&Path&Run& ->).
destruct(YcXF s u h hp live kinds hdr node C N Pool In Low Table Path)as(K&Off&Pu&Tu&Buf&Keep).
pose proof Pool as(_&_&_&_&_&_&_&_&_&_&_&Blocks&Graph&_);pose proof(proj1(Graph node In))as Tag;rewrite Kind in Tag.
rewrite Tag in K;pose proof(branch_guard u _(n2w 3)(n2w 1)K)as T1;pose proof(branch_guard u _(n2w 3)(n2w 2)K)as T2.
let p:=eval hnf in YcHE in change(evaluate(p,u)=(None,z))in Run;change(reached QG.entry_call start p u)in Site.
lazymatch type of Run with evaluate(If ?g ?l(If ?f ?m ?n),_)=_=>pose proof(reached_child _ _ _ _ _ _ Site(branch_run g l(If f m n)u _ T1))as Other;pose proof(reached_child _ _ _ _ _ _ Other(branch_run f m n u _ T2))as Hit end.
rewrite(Ynk _ _ _ _ T1),(Ynk _ _ _ _ T2)in Run.
destruct(YcHJ s u node C N Path)as(_&_&W).
destruct(Ybiu(YcHI s(theWord(memory s node)))u node C(YcHK s _(strlit "node")node ltac:(discriminate)ltac:(discriminate)N)W)as(_&Away).
assert(NonU:memory u(node+n2w 168)%w<>panSem.Word(n2w 0))by(rewrite Away;[exact Non| | |];intro Bad;apply WORD_EQ_ADD_LCANCEL in Bad;discriminate).
pose proof(Keep(strlit "level")len ltac:(discriminate)ltac:(discriminate)Lev)as Lv.
pose proof(Keep(strlit "klen")len ltac:(discriminate)ltac:(discriminate)Len)as Ln.
pose proof(Keep(strlit "node")node ltac:(discriminate)ltac:(discriminate)N)as Nu.
destruct(YcYx start u z h hp live kinds hdr node len lower M B Prior Saved Hit Pu In Kind Cap Low Tu Nu Lv Ln NonU Run Time)as(r&Res&Own&T&High).
destruct(YcYt _ start u z h hp live kinds hdr node len Hit Pu In Kind Low Tu Nu Lv Ln NonU Run)as(a&_&Call&Loc&_).
destruct(YqI _ _ _ _ _ Call)as(args&pc&ls&rt&rv&last&_&_&_&Ez).
assert(Stay:forall k v,k<>strlit "res" ->Ya u k v ->Ya z k v).
{ intros k v Ne H;rewrite Ez;unfold Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE,Loc;destruct(decide _);congruence. }
exists r;split;[apply YcJ;[discriminate|exact Res]|split;[exact Own|split;[exact T|split]]].
- apply YcJ;[discriminate|apply Stay;[discriminate|exact Off]].
- split;[apply YcJ;[discriminate|apply Stay;[discriminate|exact(Keep YbB top ltac:(discriminate)ltac:(discriminate)Top)]]|].
intros addr Up;change(memory z addr=memory s addr);rewrite High by exact Up.
pose proof(proj1 Blocks node In)as Room;rewrite Kind in Room;cbn[Yc6]in Room.
apply Away;intros ->;rewrite Yq in Up by(pose proof(w2n_lt hp);lia);lia.
Qed.
End QaQU.
Module QaQV.
Import Base Classical.
Import words.
Import finite_map alist.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qaf QG QN QT QU QbX QJ QaX.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QQ.
Import lemmas.
Import QoR.
Import Parameters.
Import QoR QaQ.
Import Parameters.
Import QoR QgM.
Import QaX QAT QbX QAr Q61 QRE QcN Qai QgV.
Import QaQ7 QaPq QaQL QaPl.
Theorem YcZV {F}(start s t:state 64 F)h hp live kinds hdr node len lower:mapped start ->base_addr start=n2w sourceBase ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->reached QG.entry_call start YcYX s ->YdA s h hp live kinds ->live node ->kinds node=branch_block ->w2n hp<=scratchStart ->w2n hdr<=w2n h ->YcO s hdr ->Ya s(strlit "node")node ->Ya s(strlit "level")len ->Ya s(strlit "klen")len ->memory s(node+n2w 168)%w<>panSem.Word(n2w 0) ->evaluate(YcYX,s)=(None,t) ->lower<=clock t ->exists r k,Ya t(strlit "res")r/\(k=branch_block \/Yu4 k) /\YIK s t h hp live kinds r k.
Proof.
intros M B Prior Saved At Pool In K Cap Low Table N Lv Len Non E Time.
destruct(YcYw _ start s t h hp live kinds hdr node len(YN _ _(proj1 M)_ _ At)At Pool In K Low Table N Lv Len Non E)as[(R&P&T&Buf&Frame)|(u&last&j&ret&Hit&Run&Small&Id&Node&P&T&Buf&Frame&End)].
- exists node,branch_block;split;[exact R|split;[left;reflexivity|]].
exists hp,live,kinds;split;[exact P|split;[exact In|split;[exact K|split;[auto|exact Buf]]]].
- assert(Tm:lower<=clock last)by(rewrite End in Time;exact Time).
destruct(YcZH start u last h hp live kinds hdr node j ret lower M B Prior Saved Hit P In K T Low Node Id Small Run Tm)as(r&k& -> &Path&Result).
exists r,k;rewrite End;split;[unfold Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity|split;[right;exact Path|]].
eapply(YcYH s u _ h hp hp live kinds r k);[exact Buf|exact Result].
Qed.
End QaQV.
Module QaQW.
Import Base Classical.
Import words.
Import finite_map alist.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qaf QG QN QT QU QbX QJ QaX.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QaC QQ.
Import lemmas.
Import Qlv QoR.
Import Parameters.
Import QoR Qlv QaQ.
Import Parameters.
Import QoR QgX QaC QI2 QgM.
Import QSG QaX QAT QbX QgM QgX QdH QSg QI2 Qlv QRE QcN QAr QaP9 QaPA Qai Q61 QaQV QaPl.
Theorem YcZW {F}(start s t:state 64 F)h hp live kinds node hdr top len lower:mapped start ->base_addr start=n2w sourceBase ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->reached QG.entry_call start YiF s ->YdA s h hp live kinds ->live node ->kinds node=branch_block ->node<>n2w 0 ->Ya s(strlit "node")node ->Ya s YbB top ->Ya s(strlit "level")len ->Ya s(strlit "klen")len ->memory s(node+n2w 168)%w<>panSem.Word(n2w 0) ->w2n hp<=scratchStart ->w2n hdr<=w2n h ->YcO s hdr ->evaluate(YiF,s)=(None,t) ->lower<=clock t ->exists r k,Ya t(strlit "res")r/\(k=branch_block \/Yu4 k) /\YIK s t h hp live kinds r k.
Proof.
intros M B Prior Saved At Pool In Kind Nz N Top Lev Len Non Cap Low Table E Time.
pose proof(YN _ _(proj1 M)_ _ At)as C.
destruct(YcXG start s t node(proj1 M)At N Nz E)as(u&z&Site&Path&Run& ->).
destruct(YcXF s u h hp live kinds hdr node C N Pool In Low Table Path)as(K&Off&Pu&Tu&Buf&Keep).
pose proof Pool as(_&_&_&_&_&_&_&_&_&_&_&Blocks&Graph&_);pose proof(proj1(Graph node In))as Tag;rewrite Kind in Tag.
rewrite Tag in K;pose proof(branch_guard u _(n2w 3)(n2w 1)K)as T1;pose proof(branch_guard u _(n2w 3)(n2w 2)K)as T2.
let p:=eval hnf in YcHE in change(evaluate(p,u)=(None,z))in Run;change(reached QG.entry_call start p u)in Site.
lazymatch type of Run with evaluate(If ?g ?l(If ?f ?m ?n),_)=_=>pose proof(reached_child _ _ _ _ _ _ Site(branch_run g l(If f m n)u _ T1))as Other;pose proof(reached_child _ _ _ _ _ _ Other(branch_run f m n u _ T2))as Hit end.
rewrite(Ynk _ _ _ _ T1),(Ynk _ _ _ _ T2)in Run.
destruct(YcHJ s u node C N Path)as(_&_&W).
destruct(Ybiu(YcHI s(theWord(memory s node)))u node C(YcHK s _(strlit "node")node ltac:(discriminate)ltac:(discriminate)N)W)as(_&Away).
assert(NonU:memory u(node+n2w 168)%w<>panSem.Word(n2w 0))by(rewrite Away;[exact Non| | |];intro Bad;apply WORD_EQ_ADD_LCANCEL in Bad;discriminate).
pose proof(Keep(strlit "level")len ltac:(discriminate)ltac:(discriminate)Lev)as Lv.
pose proof(Keep(strlit "klen")len ltac:(discriminate)ltac:(discriminate)Len)as Ln.
pose proof(Keep(strlit "node")node ltac:(discriminate)ltac:(discriminate)N)as Nu.
destruct(YcZV start u z h hp live kinds hdr node len lower M B Prior Saved Hit Pu In Kind Cap Low Tu Nu Lv Ln NonU Run Time)as(r&k&R&Kinds&Result).
exists r,k;split;[apply YcJ;[discriminate|exact R]|split;[exact Kinds|]].
eapply(YcYH s u _ h hp hp live kinds r k);[exact Buf|exact Result].
Qed.
End QaQW.
Module QaQX.
Import Base Classical.
Import words.
Import finite_map alist.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qaf QG QN QT QU QbX QJ QaX.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QQ.
Import lemmas.
Import Qlv QoR.
Import Parameters.
Import QoR Qlv QaQ Qr9.
Import Parameters.
Import Qr9 QoR QgX QgM.
Import QaX QAT Qlv QbX QR1 QAr QRE QcN Qai QgV.
Import QaQC QaQR QaPm QaPn QaQ9 QaMT QaQS QaQT QaQU QaQW.
Lemma YcZX {F}(s t:state 64 F)h hp live kinds hdr low fs r:Y2m s low fs ->List.Forall(Y4m s h hp live kinds)fs ->YdA t h hp live kinds ->YcO t hdr ->YfX live r ->(r=n2w 0 \/kinds r<>hashed_block) ->Ya t(strlit "res")r ->Ya t YbB(YWo fs) ->(forall a,low<=w2n a ->memory t a=memory s a) -> (forall k l,YeC s h hp live kinds k l ->YeC t h hp live kinds k l) ->YcZQ t h hdr low fs.
Proof.
intros St F0 P T V K R Top High Buf;exists hp,live,kinds,r;split;[exact P|split;[exact T|split;[exact V|split;[exact K|split;[exact R|split;[exact Top|split;[exact(YcYy s t low fs St High)|]]]]]]].
eapply List.Forall_impl;[|exact F0];intros f Data;destruct f;cbn[Y4m]in*;intuition.
Qed.
Theorem YcZY {F}(start s t:state 64 F)h hp live kinds hdr key len fs node lev sp lower:mapped start ->base_addr start=n2w sourceBase ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->w2n hdr<=w2n h ->w2n hp<=w2n sp ->w2n hp<=scratchStart ->scratchStart<=w2n sp ->reached QG.entry_call start YiF s ->YcZ4 s h hp live kinds hdr key len fs node lev sp ->YcZ6 kinds node lev len ->(node<>n2w 0 ->kinds node<>extension_block) ->evaluate(YiF,s)=(None,t) ->lower<=clock t ->Ya t(strlit "go")(n2w 0) /\YcZQ t h hdr(w2n sp)fs.
Proof.
intros M B Prior Saved Low Floor Cap Scratch At(Live&N&Lv&Fit&Go&Top&K&Len&Sp&St&P&T&Frames&Buf)End Other E Time.
pose proof(YN _ _(proj1 M)_ _ At)as C.
destruct(decide(node=n2w 0))as[->|Nz].
- pose proof(YcHh s t N E)as ->.
split;[unfold Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;reflexivity|].
exists hp,live,kinds,(n2w 0);split;[exact P|split;[exact T|split;[left;reflexivity|split;[left;reflexivity|split;[unfold Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity|split;[unfold Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;exact Top|exact(conj St Frames)]]]]]].
- destruct Live as[Z|In];[contradiction|].
pose proof P as(_&_&_&_&_&_&_&_&_&_&_&_&Graph&_);pose proof(proj1(Graph node In))as Tag.
specialize(Other Nz);destruct(kinds node)eqn:Kind;[exfalso;apply(YcLo s t node C N Nz E);exact Tag| |contradiction|].
+destruct(YcZS s t h hp live kinds node hdr(YWo fs)C P In Kind Nz Tag N Top Low T E)as(Result&Pt&Tt&Off&TopT&Bf&High);split;[exact Off|].
assert(Lift:forall r,YfX live r ->(r=n2w 0 \/kinds r<>hashed_block) ->Ya t(strlit "res")r ->YcZQ t h hdr(w2n sp)fs)by(intros r V V0 R;apply(YcZX s t h hp live kinds hdr(w2n sp)fs r St Frames Pt Tt V V0 R TopT);[intros;apply High;lia|exact Bf]).
destruct Result as[R|R];[apply(Lift node);[right;exact In|right;rewrite Kind;discriminate|exact R]|apply(Lift(n2w 0));[left;reflexivity|left;reflexivity|exact R]].
+destruct End as[Z|[Ne|Eq]];[contradiction|congruence|subst lev].
destruct(decide(memory s(node+n2w 168)%w=panSem.Word(n2w 0)))as[Empty|Value].
*destruct(YcZT s t h hp live kinds node hdr(YWo fs)len C P In Kind Nz Tag N Top Lv Len Empty Low T E)as(R&Pt&Tt&Off&TopT&Bf&High).
assert(NotHash:kinds node<>hashed_block)by(rewrite Kind;discriminate).
split;[exact Off|apply(YcZX s t h hp live kinds hdr(w2n sp)fs node St Frames Pt Tt(or_intror In)(or_intror NotHash)R TopT);[intros;apply High;lia|exact Bf]].
*destruct(YcZU start s t h hp live kinds node hdr(YWo fs)len lower M B Prior Saved At P In Kind Nz N Top Lv Len Value Cap Low T E Time)as(r&R&_&Tt&Off&TopT&High).
destruct(YcZW start s t h hp live kinds node hdr(YWo fs)len lower M B Prior Saved At P In Kind Nz N Top Lv Len Value Cap Low T E Time)as(r2&k&R2&Tags&Root).
unfold Ya in R2;rewrite R in R2;injection R2 as<-.
destruct(YcYK s t h hp live kinds r k fs Root Frames)as(nh&more&ks&Pt&Member&Rt&Fr).
split;[exact Off|exists nh,more,ks,r;split;[exact Pt|split;[exact Tt|split;[right;exact Member|split;[right;rewrite Rt;destruct Tags as[->|[->| ->]];discriminate|split;[exact R|split;[exact TopT|split;[apply(YcYy s t _ _ St);intros;apply High;lia|exact Fr]]]]]]]].
Qed.
End QaQX.
Module QaQY.
Import Base Classical.
Import words.
Import finite_map alist.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qaf QG QN QT QU QbX QJ QaX Qad.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QQ.
Import lemmas.
Import QoR.
Import Parameters.
Import QoR QaQ.
Import Parameters.
Import QoR QgM.
Import QaX QAT QbX QAr QRE QcN Qai QgV.
Import QaPX QaQE QaPb QmU.
Theorem YcZZ {F}(start s t:state 64 F)h hp live kinds hdr a b al bl v lower:mapped start ->base_addr start=n2w sourceBase ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->reached QG.entry_call start(Yh guestFn_nibbles_concat)s ->YdA s h hp live kinds ->YcO s hdr ->w2n hdr<=w2n h ->YeC s h hp live kinds a al ->YeC s h hp live kinds b bl ->Ya s(strlit "a")a ->Ya s(strlit "b")b ->Ya s(strlit "al")al ->Ya s(strlit "bl")bl ->evaluate(Yh guestFn_nibbles_concat,s)=(Some(panSem.Return v),t) ->lower<=clock t ->let len:=n2w(w2n al+w2n bl)in let next:=Yac hp len in forall k l,YeC s h hp live kinds k l ->YeC t h next live kinds k l.
Proof.
cbv zeta;intros M B Prior Saved At P T Low A D Pa Pb La Lb Run Time k l Borrow.
pose proof(evaluate_clock _ _ _ _ Run)as Bound.
destruct(YcXr start s _ lower M B Prior Saved(proj2 delete_concat_sites)At ltac:(lia))as(base&fp&sp&Pointers&Order).
pose proof P as(_&_&_&H&_);pose proof(proj1 Pointers)as H0;rewrite H in H0;injection H0 as<-.
destruct(YcXz s h hp live kinds a al A)as(LA&NA);destruct(YcXz s h hp live kinds b bl D)as(LB&NB).
assert(Fit:w2n al+w2n bl+32<dimword 64)by(destruct Order as(_&Cap&_);unfold scratchStart in Cap;change(dimword 64)with 18446744073709551616;destruct LA,LB;lia).
assert(Aw:Ya s(strlit "al")(n2w(w2n al)))by(rewrite n2w_w2n;exact La).
assert(Bw:Ya s(strlit "bl")(n2w(w2n bl)))by(rewrite n2w_w2n;exact Lb).
destruct(Yb9B s t hp fp sp(w2n al)(w2n bl)v(YN _ _(proj1 M)_ _ At)Pointers Order Aw Bw Fit Run)as(_&_&_&Room&Around).
destruct Order as(_&_&_&_&_&Al&_).
apply(YcZ9 s t h hp(Yac hp(n2w(w2n al+w2n bl)))live kinds k l _ _ Al ltac:(lia)Run);[intros;apply Around;left;assumption|exact Borrow].
Qed.
End QaQY.
Module QaQZ.
Import Base Classical.
Import words.
Import finite_map alist.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QG QN QT QU QbX QJ QaX.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QQ.
Import lemmas.
Import QoR.
Import Parameters.
Import QoR QaQ Qr9.
Import Parameters.
Import Qr9 QoR QgX QLS QgM.
Import QaX QAT QbX QAr QRE QcN QgV.
Import QmU QLS QB3 Qny QaPf QaLa QIW QaQH QaPl.
Theorem YcZa {F}(start s t:state 64 F)h hp live kinds hdr cat al bl ret:mapped start ->base_addr start=n2w sourceBase ->reached QG.entry_call start YcY5 s ->YdA s h hp live kinds ->YeC s h hp live kinds cat(al+bl)%w ->w2n hdr<=w2n h ->YcO s hdr ->Ya s(strlit "cat")cat ->Ya s(strlit "ck")(n2w 1) ->Ya s(strlit "sl")al ->eval s child_len=Some(ValWord bl) ->evaluate(YcY5,s)=(Some(panSem.Return ret),t) ->ret=ValWord hp/\YIK s t h hp live kinds hp leaf_block.
Proof.
intros M B Site Pool Buf Low Table Cat Ck Sl Read E.
destruct(declaration_return_frame _ _ _ _ _ _ _ _ _ Site E)as(v&last&Sum&_&At&Choose& ->).
change(eval s(Op asm.Add[named "sl";child_len])=Some v)in Sum.
cbn[eval]in Sum;fold child_len in Sum;cbn[extra.OPT_MMAP]in Sum;rewrite Sl,Read in Sum;change(Some(ValWord(al+(bl+n2w 0))%w)=Some v)in Sum;rewrite(proj1 WORD_ADD_0)in Sum;injection Sum as<-.
set(en:=set_var(strlit "cl")(ValWord(al+bl)%w)s)in*.
assert(K:Ya en(strlit "ck")(n2w 1))by(unfold en,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact Ck).
assert(G:eval en(Cmp asm.Equal(named "ck")(Const(n2w 2)))=Some(ValWord(n2w 0)))by(cbn[eval];rewrite K;reflexivity).
lazymatch type of Choose with evaluate(Seq ?cond ?leaf,_)=_=>assert(Skip:evaluate(cond,en)=(None,en))by(rewrite(Ynk _ _ _ _ G),evaluate_eqn;reflexivity);pose proof(reached_child _ _ _ _ _ _ At(seq_right_run cond leaf en en Skip))as Called;rewrite evaluate_eqn in Choose;cbn[evaluate_body]in Choose;rewrite fix_clock_evaluate,Skip in Choose end.
assert(Ptr:Ya en(strlit "cat")cat)by(unfold en,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact Cat).
assert(Ln:Ya en(strlit "cl")(al+bl)%w)by(unfold en,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity).
lazymatch type of Choose with evaluate(panLang.Call None _[?x;?y;?p;?n],_)=_=>exact(YcZC start en last h hp live kinds x y p n cat(al+bl)%w ret M B Called Pool Buf Ptr Ln Choose)end.
Qed.
Theorem YcZb {F}(start s t:state 64 F)h hp live kinds hdr cat al bl child ret:mapped start ->base_addr start=n2w sourceBase ->reached QG.entry_call start YcY5 s ->YdA s h hp live kinds ->YeC s h hp live kinds cat(al+bl)%w ->w2n hdr<=w2n h ->YcO s hdr ->Ya s(strlit "cat")cat ->live child ->kinds child=extension_block ->Ya s(strlit "nc")child ->Ya s(strlit "ck")(n2w 2) ->Ya s(strlit "sl")al ->eval s child_len=Some(ValWord bl) ->evaluate(YcY5,s)=(Some(panSem.Return ret),t) ->ret=ValWord hp/\YIK s t h hp live kinds hp extension_block.
Proof.
intros M B Site Pool Buf Low Table Cat In Kind Nc Ck Sl Read E.
destruct(declaration_return_frame _ _ _ _ _ _ _ _ _ Site E)as(v&last&Sum&_&At&Choose& ->).
change(eval s(Op asm.Add[named "sl";child_len])=Some v)in Sum.
cbn[eval]in Sum;fold child_len in Sum;cbn[extra.OPT_MMAP]in Sum;rewrite Sl,Read in Sum;change(Some(ValWord(al+(bl+n2w 0))%w)=Some v)in Sum;rewrite(proj1 WORD_ADD_0)in Sum;injection Sum as<-.
set(en:=set_var(strlit "cl")(ValWord(al+bl)%w)s)in*.
assert(K:Ya en(strlit "ck")(n2w 2))by(unfold en,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact Ck).
assert(G:eval en(Cmp asm.Equal(named "ck")(Const(n2w 2)))=Some(ValWord(n2w 1)))by(cbn[eval];rewrite K;reflexivity).
lazymatch type of Choose with evaluate(Seq(If ?g ?p _)_,_)=_=>set(ext:=p)in*end.
pose proof(reached_child _ _ _ _ _ _ At(seq_left_run _ _ _))as Test.
pose proof(reached_child _ _ _ _ _ _ Test(branch_run _ _ _ _ _ G))as Hit.
rewrite evaluate_eqn in Choose;cbn[evaluate_body]in Choose;rewrite fix_clock_evaluate,(Yrw _ _ _ _ G)in Choose.
destruct(evaluate(ext,en))as[[r|]u]eqn:Run;[injection Choose as -> <-|exfalso;exact(Yb9a _ _ _ _ Run)].
assert(Vals:Ya en(strlit "cat")cat/\Ya en(strlit "cl")(al+bl)%w/\Ya en(strlit "nc")child)by(unfold en,Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;auto).
destruct Vals as(Cat1&Length&Ch).
unfold ext in Run;destruct(YcJx en u _ _ ret Run)as(vs&pc&ls&rt&z&Args&_).
change(extra.OPT_MMAP(eval en)[named "cat";named "cl";panLang.Load One(increment(strlit "nc")(n2w 48))]=Some vs)in Args.
change(eval en(named "cat")=Some(ValWord cat))in Cat1;change(eval en(named "cl")=Some(ValWord(al+bl)%w))in Length;cbn[extra.OPT_MMAP]in Args;rewrite Cat1,Length in Args.
destruct(eval en(panLang.Load One _))as[val|]eqn:Field;try discriminate Args.
destruct(memory en(child+n2w 48)%w)as[grand]eqn:Cell.
pose proof(YsQ en(strlit "nc")child 48 grand val Ch Cell Field)as ->.
pose proof Pool as(_&_&_&_&_&_&_&_&_&_&_&_&Graph&_).
destruct(Graph child In)as(_&Edges);rewrite Kind in Edges;change(YfX live(theWord(memory en(child+n2w 48)%w)))in Edges;rewrite Cell in Edges.
lazymatch type of Run with evaluate(panLang.Call None _[?x;?y;?z],_)=_=>exact(YcZD start en u h hp live kinds x y z cat(al+bl)%w grand ret M B Hit Pool Buf Edges Cat1 Length Field Run)end.
Qed.
End QaQZ.
Module QaQa.
Import Base Classical.
Import words.
Import finite_map alist.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qaf QG QN QT QU QbX QJ QaX Qad.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QaC QQ.
Import lemmas.
Import QoR.
Import Parameters.
Import QoR QaQ Qaa.
Import Parameters.
Import QoR QaC QLS QgM.
Import QaX QAT QbX QAr Q61 QRE QLW QcN Qai QgV.
Import QaPc QaPf QmU QLS Qny Qa6o QaPg QaPl QaQY QaQZ.
Theorem YcZc {F}(start s t:state 64 F)h hp live kinds hdr seg sl child ret lower:mapped start ->base_addr start=n2w sourceBase ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->reached QG.entry_call start concat_finish s ->YdA s h hp live kinds ->YeC s h hp live kinds seg sl ->live child ->Yu4(kinds child) ->w2n hdr<=w2n h ->YcO s hdr ->Ya s(strlit "seg")seg ->Ya s(strlit "sl")sl ->Ya s(strlit "nc")child ->Ya s(strlit "ck")(Ynl(kinds child)) ->evaluate(concat_finish,s)=(Some(panSem.Return ret),t) ->lower<=clock t ->exists r,ret=ValWord r/\YIK s t h hp live kinds r(kinds child).
Proof.
intros M B Prior Saved At Pool Segment In Kind Low Table S L N K Run Time.
destruct(Ysj _ _ _ _ _ _ _ _ _ _ At Run)as(vs&pc&ls&rt&v&z&last&Args&Look&Site&Cat&_&Next&Tail& ->).
change(extra.OPT_MMAP(eval s)[named "seg";named "sl";panLang.Load One(increment(strlit "nc")(n2w 32));child_len]=Some vs)in Args.
cbn[extra.OPT_MMAP]in Args;change(eval s(named "seg")=Some(ValWord seg))in S;change(eval s(named "sl")=Some(ValWord sl))in L;rewrite S,L in Args.
destruct(eval s(panLang.Load One _))as[rv|]eqn:Ptr;try discriminate Args;destruct(eval s child_len)as[sz|]eqn:Len;try discriminate Args;injection Args as<-.
destruct(memory s(child+n2w 32)%w)as[key]eqn:Key;destruct(memory s(child+n2w 40)%w)as[bl]eqn:Bl.
pose proof(YsQ s(strlit "nc")child 32 key rv N Key Ptr)as ->.
pose proof(YsQ s(strlit "nc")child 40 bl sz N Bl Len)as ->.
assert(D:FLOOKUP Yi(strlit "nibbles_concat")=Some([(strlit "a",One);(strlit "al",One);(strlit "b",One);(strlit "bl",One)],(Yh guestFn_nibbles_concat,One)))by(vm_compute;reflexivity).
unfold lookup_code in Look;rewrite(YN _ _(proj1 M)_ _ At),D in Look;destruct(_&&_)%bool in Look;[injection Look as<- <- <-|discriminate Look].
lazymatch type of Cat with evaluate(_,?en)=_=>set(entry:=en)in*end.
assert(Inputs:Ya entry(strlit "a")seg/\Ya entry(strlit "al")sl/\Ya entry(strlit "b")key/\Ya entry(strlit "bl")bl).
{ unfold entry,Ya;cbn[set_locals locals list.ZIP list.MAP List.map];rewrite !FLOOKUP_FUPDATE_LIST;repeat split. }
destruct Inputs as(A&Al&Bp&Bw).
pose proof(YcY8 s h hp live kinds child key bl Pool In Kind Key Bl)as Buf.
pose proof(evaluate_clock _ _ _ _ Tail)as End;change(clock last<=clock z)in End;cbn[YcX set_locals clock]in Time.
pose proof(YcZZ start entry z h hp live kinds hdr seg key sl bl v lower M B Prior Saved Site Pool Table Low Segment Buf A Bp Al Bw Cat ltac:(lia))as Keep.
destruct(YcY1 start entry z h hp live kinds hdr seg key sl bl v lower M B Prior Saved Site Pool Table Low Segment Buf A Bp Al Bw Cat ltac:(lia))as(-> &Pz&Tz&New&High&Below).
lazymatch type of Tail with evaluate(_,?after)=_=>set(en:=after)in*end.
pose proof Pool as(out&dst&sec&_&_&_&_&_&_&_&_&Blocks&_).
pose proof(proj1 Blocks child In)as Room;assert(Room48:w2n child+48<=w2n hp)by(destruct Kind as[E1|E2];[rewrite E1 in Room|rewrite E2 in Room];cbn[Yc6]in Room;lia).
assert(Sum:n2w(w2n sl+w2n bl)=(sl+bl)%w)by(rewrite<-word_add_n2w,!n2w_w2n;reflexivity).
rewrite Sum in New,Pz,Keep.
assert(Loc:Ya en(strlit "cat")hp/\Ya en(strlit "ck")(Ynl(kinds child)) /\Ya en(strlit "sl")sl/\Ya en(strlit "nc")child).
{ unfold en,Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;auto 6. }
destruct Loc as(Out&Ck&Sc&Nc).
pose proof(evaluate_invariants _ _ _ _ Cat)as(Dom&_).
assert(Domain:memaddrs en(child+n2w 40)%w)by(change(memaddrs z(child+n2w 40)%w);rewrite Dom;exact(YMf s _ _ _(Ybj s _ _ _ N)Len)).
assert(Cell:memory en(child+n2w 40)%w=panSem.Word bl).
{ change(memory z(child+n2w 40)%w=panSem.Word bl);rewrite Below;[exact Bl|rewrite Yq by(pose proof(w2n_lt hp);lia);lia]. }
pose proof(YcY6 en child bl Nc Domain Cell)as Read.
exists(Yac hp(sl+bl)%w).
assert(Lift:YIK en last h(Yac hp(sl+bl)%w)live kinds(Yac hp(sl+bl)%w)(kinds child) ->YIK s(YcX s last(strlit "cat"))h hp live kinds(Yac hp(sl+bl)%w)(kinds child)).
{ intros Post;apply(YcYH s en _ h hp(Yac hp(sl+bl)%w)live kinds _ _);[exact Keep|exact Post]. }
destruct Kind as[Kind|Kind];rewrite Kind in Ck;cbn[Ynl]in Ck.
- destruct(YcZa start en last h(Yac hp(sl+bl)%w)live kinds hdr hp sl bl ret M B Next Pz New Low Tz Out Ck Sc Read Tail)as(R&Post).
split;[exact R|apply Lift;rewrite Kind;exact Post].
- destruct(YcZb start en last h(Yac hp(sl+bl)%w)live kinds hdr hp sl bl child ret M B Next Pz New Low Tz Out In Kind Nc Ck Sc Read Tail)as(R&Post).
split;[exact R|apply Lift;rewrite Kind;exact Post].
Qed.
End QaQa.
Module QaQb.
Import Base Classical.
Import words.
Import finite_map alist.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QG QN QT QU QbX QJ QaX.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QQ.
Import lemmas.
Import QoR.
Import Parameters.
Import QoR QaQ.
Import Parameters.
Import QoR QgX QgM.
Import QaX QAT QbX QAr Q61 QRE QcN Qai QgV.
Import QZ Qa7P QB3 Qny QaQa QaPl QaPi.
Theorem YcZd {F}(start s t:state 64 F)h hp live kinds hdr seg sl child ret lower:mapped start ->base_addr start=n2w sourceBase ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->reached QG.entry_call start(Yh guestFn__delete_ext_finish)s ->YdA s h hp live kinds ->YeC s h hp live kinds seg sl ->live child ->Yu4(kinds child) ->child<>n2w 0 ->w2n hdr<=w2n h ->YcO s hdr ->Ya s(strlit "seg")seg ->Ya s(strlit "sl")sl ->Ya s(strlit "nc")child ->evaluate(Yh guestFn__delete_ext_finish,s)=(Some(panSem.Return ret),t) ->lower<=clock t ->exists r,ret=ValWord r/\YIK s t h hp live kinds r(kinds child).
Proof.
intros M B Prior Saved At Pool Buf In Kind Nz Low Table S L N E Time.
assert(G:eval s(Cmp asm.Equal(Var Local(strlit "nc"))(Const(n2w 0)))=Some(ValWord(n2w 0))).
{ rewrite(branch_guard _ _ _ _ N);destruct(bool_decide _)eqn:Eq;[apply bool_decide_spec in Eq;contradiction|reflexivity]. }
unfold Yh in E,At;cbn[guestFn__delete_ext_finish body]in E,At.
pose proof(YcYA _ _ _ _ _ _ At G)as At1;rewrite(Yb9D _ _ _ _ G)in E.
destruct(declaration_return_frame _ _ _ _ _ _ _ _ _ At1 E)as(v&u&Read&_&Site&Run& ->).
pose proof Pool as(out&dst&sec&_&_&_&_&_&_&_&_&_&Graph&_).
pose proof(proj1(Graph child In))as Tag.
assert(Cell:Yl s child 0=panSem.Word(Ynl(kinds child))).
{ unfold Yl;rewrite(proj1 WORD_ADD_0);destruct(memory s child)as[w];cbn[theWord]in Tag;subst w;reflexivity. }
pose proof(YsQ s(strlit "nc")child 0(Ynl(kinds child))v N Cell Read)as ->.
set(en:=set_var(strlit "ck")(ValWord(Ynl(kinds child)))s)in*.
assert(Fields:Ya en(strlit "ck")(Ynl(kinds child)) /\Ya en(strlit "nc")child/\Ya en(strlit "seg")seg/\Ya en(strlit "sl")sl).
{ unfold en,Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;auto. }
destruct Fields as(K&Ch&Sg&Sl).
assert(G3:eval en(Cmp asm.Equal(Var Local(strlit "ck"))(Const(n2w 3)))=Some(ValWord(n2w 0)))by(rewrite(branch_guard _ _ _ _ K);destruct Kind as[->| ->];reflexivity).
assert(G0:eval en(Cmp asm.Equal(Var Local(strlit "ck"))(Const(n2w 0)))=Some(ValWord(n2w 0)))by(rewrite(branch_guard _ _ _ _ K);destruct Kind as[->| ->];reflexivity).
pose proof(YcYA _ _ _ _ _ _ Site G3)as Skip3;pose proof(YcYA _ _ _ _ _ _ Skip3 G0)as Arm.
rewrite(Yb9D _ _ _ _ G3),(Yb9D _ _ _ _ G0)in Run.
exact(YcZc start en u h hp live kinds hdr seg sl child ret lower M B Prior Saved Arm Pool Buf In Kind Low Table Sg Sl Ch K Run Time).
Qed.
End QaQb.
Module QaQc.
Import QaOO.
Import Base Classical.
Import words.
Import finite_map alist.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QbX QJ QaX.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import lemmas.
Import QoR.
Import Parameters.
Import QoR QaQ Qr9 Qaa.
Import Parameters.
Import Qr9 QoR QaK QgM.
Import QaX QAT QaO QbX QAr Q61 QRE QaMG QaK QaME QaMK.
Theorem YcZe(track:bool) {F}(s t:state 64 F)h hp live kinds hdr node child a rhs:YdA s h hp live kinds ->live node ->kinds node=extension_block ->YfX live child -> (YkA track)s hdr ->w2n hdr<=w2n h ->eval s a=Some(ValWord(node+n2w 48)%w) ->eval s rhs=Some(ValWord child) ->evaluate(panLang.Store a rhs,s)=(None,t) ->YdA t h hp live kinds/\(YkA track)t hdr/\(forall k l,YeC s h hp live kinds k l ->YeC t h hp live kinds k l) /\ (forall addr,w2n hp<=w2n addr ->memory t addr=memory s addr).
Proof.
intros Pool In Kind Ch Table Low A V E;pose proof Pool as(out&dst&sec&_&_&_&_&_&_&Above&_&Blocks&Graph&_).
destruct(Ybr _ _ _ _ E)as(_&G).
pose proof(w2n_lt hp)as Limit;pose proof(proj1 Blocks node In)as Room;rewrite Kind in Room;cbn[Yc6]in Room.
pose proof(Above node In)as Lo;pose proof(YcLG s t(w2n hp)kinds live node child a rhs ltac:(lia)Blocks Graph In Kind Ch A V E)as Post.
destruct(YbT s t a rhs _ _ A V E)as(_&_&Away).
assert(W:Ywz(YcLJ node[48])(memory s)(memory t)).
{ intros addr Outside;apply Away;intros ->;apply Outside;exists 48;cbn;auto. }
assert(Off:forall i,List.In i[48] ->i+8<=Yc6(kinds node) /\(Yu4(kinds node) ->i<>32/\i<>40)).
{ intros i[<-|[]];rewrite Kind;cbn;intuition discriminate. }
destruct(YcLP s t h hp live kinds node[48]_ Pool In Off E G Post W)as(P&Buf).
split;[exact P|split].
- apply((Y84 track)s t hdr hdr Table(N.le_refl _));[rewrite G;reflexivity|exact(proj1(evaluate_invariants _ _ _ _ E))|].
intros addr _ Bound;apply Away;intros ->;rewrite Yq in Bound by lia;lia.
- split;[exact Buf|intros addr High;apply Away;intros ->;rewrite Yq in High by lia;lia].
Qed.
Definition YcZf {F} := @YcZe true F.
End QaQc.
Module QaQd.
Import Base Classical.
Import words.
Import finite_map alist.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QU QbX QJ QaX.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import lemmas.
Import QoR.
Import Parameters.
Import QoR QaQ.
Import Parameters.
Import QoR QgX QgM.
Import QaX QAT QaO QbX QAr QRE QcN QgV.
Import QaA QcL Qa1 Qa7N QaQc Qa7P QaPl.
Theorem YcZg {F}(s t:state 64 F)h hp live kinds hdr node child v:YdA s h hp live kinds ->live node ->kinds node=extension_block ->live child ->kinds child=branch_block ->child<>n2w 0 ->w2n hdr<=w2n h ->YcO s hdr ->Ya s(strlit "node")node ->Ya s(strlit "nc")child ->evaluate(Yh guestFn__delete_ext_finish,s)=(Some(panSem.Return v),t) ->v=ValWord node/\YIK s t h hp live kinds node extension_block/\YcO t hdr/\(forall addr,w2n hp<=w2n addr ->memory t addr=memory s addr).
Proof.
intros Pool Parent Kind In Branch NZ Low Table Node Child E.
pose proof Pool as(out&dst&sec&_&_&_&_&_&_&_&_&_&Graph&_).
pose proof(proj1(Graph child In))as T;rewrite Branch in T.
assert(Tag:memory s child=panSem.Word(n2w 3))by(destruct(memory s child)as[w];change(w=n2w 3)in T;subst;reflexivity).
assert(G:eval s(Cmp asm.Equal(Var Local(strlit "nc")) (panLang.Const(n2w 0)))=Some(ValWord(n2w 0))).
{ rewrite(branch_guard _ _ _ _ Child);destruct(bool_decide _)eqn:H;[apply bool_decide_spec in H;contradiction|reflexivity]. }
unfold Yh in E;cbn[guestFn__delete_ext_finish body]in E;rewrite(Yb9D _ _ _ s G)in E.
destruct(returned_decl _ _ _ _ _ _ _ E)as(vck&u&Read&Body& ->).
change(eval s(panLang.Load One(increment(strlit "nc") (n2w 0)))=Some vck)in Read.
cbn[eval]in Read;rewrite(Ybj s(strlit "nc")child(n2w 0)Child)in Read.
cbn[ValWord mem_load mem_load_f is_wf_shape]in Read;destruct(classical_dec _)in Read;[|discriminate];rewrite(proj1 WORD_ADD_0),Tag in Read;injection Read as<-.
set(entry:=set_var(strlit "ck") (ValWord(n2w 3))s)in*.
assert(K:Ya entry(strlit "ck") (n2w 3) /\ Ya entry(strlit "node")node/\ Ya entry(strlit "nc")child)by(unfold entry,Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;auto).
destruct K as(Ck&Nd&Nc).
assert(G3:eval entry(Cmp asm.Equal(Var Local(strlit "ck")) (panLang.Const(n2w 3)))=Some(ValWord(n2w 1)))by exact(branch_guard _ _ _ _ Ck).
lazymatch type of Body with evaluate(Seq(If _ ?p _)_,_)=_=>pose proof(Yb9C _ p _ entry u v G3 eq_refl Body)as R end.
lazymatch type of R with evaluate(Seq ?p _,_)=_=>assert(NR:forall(a b:state 64 F)w,evaluate(p,a)<>(Some(panSem.Return w),b))by(intros a b w S;exact(YiM p eq_refl _ _ _ S))end.
destruct(YdO _ _ _ _ _ NR R)as(z&Write&Ret).
destruct(YcZf entry z h hp live kinds hdr node child(increment(strlit "node")(n2w 48)) (Var Local(strlit "nc"))Pool Parent Kind(or_intror In)Table Low(Ybj _ _ _ _ Nd)Nc Write)as(P&Tz&Keep&High).
destruct(Ybr _ _ _ _ Write)as(Loc&_).
assert(Nz:Ya z(strlit "node")node)by(unfold Ya;rewrite Loc;exact Nd).
destruct(Yb8m z u(strlit "node")node v Nz Ret)as(-> & ->).
split;[reflexivity|split;[exists hp,live,kinds;split;[exact P|split;[exact Parent|split;[exact Kind|split;[auto|exact Keep]]]]|exact(conj Tz High)]].
Qed.
End QaQd.
Module QaQe.
Import Base Classical.
Import words.
Import finite_map alist.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QU QbX QJ QaX.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import lemmas.
Import QoR.
Import Parameters.
Import QoR QaQ.
Import Parameters.
Import QoR QMY QgM.
Import QaX QAT QbX QAr QgV.
Import QmU Qa7P QMY Qa7T.
Lemma YcZh {F}(s t:state 64 F)node:code s=Yi ->Ya s(strlit "fnode")node ->Ya s(strlit "res")(n2w 0) ->evaluate(YbA1,s)=(None,t) ->Ya t(strlit "res")(n2w 0) /\memory t=memory s/\globals t=globals s.
Proof.
intros C N R E.
destruct(YqI _ _ _ _ _ E)as(args&pc&ls&rt&rv&z&Args&L&Run& ->).
change(extra.OPT_MMAP(eval s)YbA0=Some args)in Args;unfold YbA0 in Args;cbn[extra.OPT_MMAP]in Args.
change(eval s(named "fnode")=Some(ValWord node))in N;change(eval s(named "res")=Some(ValWord(n2w 0)))in R;rewrite N,R in Args.
destruct(eval s(panLang.Load One _))as[seg|]eqn:Seg;try discriminate Args;destruct(eval s saved_slot)as[sl|]eqn:Len;try discriminate Args;injection Args as<-.
assert(D:FLOOKUP Yi(strlit "_delete_ext_finish")=Some([(strlit "node",One);(strlit "seg",One);(strlit "sl",One);(strlit "nc",One)],(Yh guestFn__delete_ext_finish,One)))by(vm_compute;reflexivity).
unfold lookup_code in L;rewrite C,D in L;destruct(_&&_)%bool in L;[injection L as<- <- <-|discriminate L].
lazymatch type of Run with evaluate(_,?st)=_=>set(entry:=st)in Run end.
assert(Ids:Ya entry(strlit "node")node/\ Ya entry(strlit "nc")(n2w 0) /\ FLOOKUP(locals entry)(strlit "sl")=Some sl)by(unfold entry,Ya;cbn[set_locals locals];rewrite !FLOOKUP_FUPDATE_LIST;auto).
destruct Ids as(Nd&Ch&Vl).
destruct(Yb9E entry z rv Ch Run)as(-> &Mem&G).
split;[unfold Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity|exact(conj Mem G)].
Qed.
End QaQe.
Module QaQf.
Import Base Classical.
Import words.
Import finite_map alist.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QU QbX QJ QaX.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QaZ QaN QaC Qk6.
Import lemmas.
Import QoR.
Import Parameters.
Import QoR Ql0 QaQ.
Import Parameters.
Import QoR QgX QaC QaN QMY QgM.
Import QaX QAT QbX QAr QgV QaPH.
Import QbC Qnm QaQe Qa7O QMY.
Lemma YcZi {F}(s:state 64 F)q w:Ya s YbB q ->memory s(q+n2w 16)%w=panSem.Word(n2w 2) ->eval s YbA2=Some(ValWord w) ->w=n2w 1.
Proof.
intros T Cell G;unfold YbA2 in G.
set(e:=panLang.Load One(increment YbB(n2w 16)))in G.
cbn[eval]in G;fold e in G;destruct(eval s e)as[v|]eqn:R;[|discriminate].
rewrite(YUa _ _ _ _ _ T Cell R)in G;injection G as<-;reflexivity.
Qed.
Lemma YcZj {F}(s t:state 64 F)q parent node seg sl:code s=Yi ->Ya s YbB q ->Ya s(strlit "res")(n2w 0) ->holds(YcXQ q parent node seg sl)(memory s) ->evaluate(YoJ,s)=(None,t) ->Ya t YbB parent/\Ya t(strlit "res")(n2w 0) /\memory t=memory s/\globals t=globals s.
Proof.
intros C Top Res Words E;rewrite Yb8s in E.
destruct(YwI _ _ _ _ _ _ _ _(reached_root _ _)E)as(v&z&Read&_&Tail& ->).
assert(R:memory s(q+n2w 8)%w=panSem.Word node)by(apply(Words 8 node);cbn;tauto).
pose proof(YUa s q 8 node v Top R Read)as ->.
set(entry:=set_var(strlit "fnode")(ValWord node)s)in*.
destruct(Ya5 _ _ _ _ Tail)as(mid&Finish&Pop).
assert(Et:Ya entry YbB q)by(unfold entry,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact Top).
assert(Er:Ya entry(strlit "res")(n2w 0))by(unfold entry,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact Res).
assert(En:Ya entry(strlit "fnode")node)by(unfold entry,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity).
assert(Tm:Ya mid YbB q)by(unfold Ya;rewrite(Ybg YbB Yb8p eq_refl _ _ _ Finish I);exact Et).
rewrite unwind_branches,evaluate_eqn in Finish;cbn[evaluate_body]in Finish.
destruct(eval entry YbA2)as[[[w]| |]|]eqn:G;try discriminate Finish.
pose proof(YcZi entry q w Et(Words 16(n2w 2)ltac:(cbn;tauto))G)as ->.
change(evaluate(YbA1,entry)=(None,mid))in Finish.
destruct(YcZh entry mid node C En Er Finish)as(Rm&Mem&Globals).
destruct(Yc5 _ _ _ _ Pop)as(v&ReadPop& ->).
assert(Parent:memory mid(q+n2w 0)%w=panSem.Word parent)by(rewrite Mem;apply(Words 0 parent);cbn;tauto).
pose proof(YUa mid q 0 parent v Tm Parent ReadPop)as ->.
split;[apply YcJ;[discriminate|unfold Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity]|].
split;[apply YcJ;[discriminate|unfold Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact Rm]|exact(conj Mem Globals)].
Qed.
End QaQf.
Module QaQg.
Import Base Classical.
Import words.
Import finite_map alist.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QG QN QT QU QbX QJ QaX.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QQ.
Import lemmas.
Import QoR.
Import Parameters.
Import QoR QaQ Qr9.
Import Parameters.
Import Qr9 QoR QgX QLS QgM.
Import QaX QAT QbX QAr QRE QcN Q8T QgV.
Import QmU QLS QB3 Qny QaPf QaPy QaLa QIW.
Theorem YcZk {F}(start s t:state 64 F)h hp live kinds hdr cat al bl child ret:mapped start ->base_addr start=n2w sourceBase ->reached QG.entry_call start YcY5 s ->YdA s h hp live kinds ->YeC s h hp live kinds cat(al+bl)%w ->w2n hdr<=w2n h ->YcO s hdr ->Ya s(strlit "cat")cat ->live child ->kinds child=extension_block ->Ya s(strlit "nc")child ->Ya s(strlit "ck")(n2w 2) ->Ya s(strlit "sl")al ->eval s child_len=Some(ValWord bl) ->evaluate(YcY5,s)=(Some(panSem.Return ret),t) ->ret=ValWord hp/\path_returned_root t h hp/\YcO t hdr/\(forall addr,scratchStart<=w2n addr ->memory t addr=memory s addr).
Proof.
intros M B Site Pool Buf Low Table Cat In Kind Nc Ck Sl Read E.
destruct(declaration_return_frame _ _ _ _ _ _ _ _ _ Site E)as(v&last&Sum&_&At&Choose& ->).
change(eval s(Op asm.Add[named "sl";child_len])=Some v)in Sum.
cbn[eval]in Sum;fold child_len in Sum;cbn[extra.OPT_MMAP]in Sum;rewrite Sl,Read in Sum;change(Some(ValWord(al+(bl+n2w 0))%w)=Some v)in Sum;rewrite(proj1 WORD_ADD_0)in Sum;injection Sum as<-.
set(en:=set_var(strlit "cl")(ValWord(al+bl)%w)s)in*.
assert(K:Ya en(strlit "ck")(n2w 2))by(unfold en,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact Ck).
assert(G:eval en(Cmp asm.Equal(named "ck")(Const(n2w 2)))=Some(ValWord(n2w 1)))by(cbn[eval];rewrite K;reflexivity).
lazymatch type of Choose with evaluate(Seq(If ?g ?p _)_,_)=_=>set(ext:=p)in*end.
pose proof(reached_child _ _ _ _ _ _ At(seq_left_run _ _ _))as Test.
pose proof(reached_child _ _ _ _ _ _ Test(branch_run _ _ _ _ _ G))as Hit.
rewrite evaluate_eqn in Choose;cbn[evaluate_body]in Choose;rewrite fix_clock_evaluate,(Yrw _ _ _ _ G)in Choose.
destruct(evaluate(ext,en))as[[r|]u]eqn:Run;[injection Choose as -> <-|exfalso;exact(Yb9a _ _ _ _ Run)].
assert(Vals:Ya en(strlit "cat")cat/\Ya en(strlit "cl")(al+bl)%w/\Ya en(strlit "nc")child)by(unfold en,Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;auto).
destruct Vals as(Cat1&Length&Ch).
unfold ext in Run;destruct(YcJx en u _ _ ret Run)as(vs&pc&ls&rt&z&Args&_).
change(extra.OPT_MMAP(eval en)[named "cat";named "cl";panLang.Load One(increment(strlit "nc")(n2w 48))]=Some vs)in Args.
change(eval en(named "cat")=Some(ValWord cat))in Cat1;change(eval en(named "cl")=Some(ValWord(al+bl)%w))in Length;cbn[extra.OPT_MMAP]in Args;rewrite Cat1,Length in Args.
destruct(eval en(panLang.Load One _))as[val|]eqn:Field;try discriminate Args.
destruct(memory en(child+n2w 48)%w)as[grand]eqn:Cell.
pose proof(YsQ en(strlit "nc")child 48 grand val Ch Cell Field)as ->.
pose proof Pool as(_&_&_&_&_&_&_&_&_&_&_&_&Graph&_).
destruct(Graph child In)as(_&Edges);rewrite Kind in Edges;change(YfX live(theWord(memory en(child+n2w 48)%w)))in Edges;rewrite Cell in Edges.
lazymatch type of Run with evaluate(panLang.Call None _[?x;?y;?z],_)=_=>exact(YcYk start en u h hp live kinds hdr x y z cat(al+bl)%w grand ret M B Hit Pool Buf Low Table Edges Cat1 Length Field Run)end.
Qed.
End QaQg.
Module QaQh.
Import Base Classical.
Import words.
Import finite_map alist.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qaf QG QN QT QU QbX QJ QaX Qad.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QaC QQ.
Import lemmas.
Import QoR.
Import Parameters.
Import QoR QaQ Qaa.
Import Parameters.
Import QoR QgX QaC QLS QgM.
Import QaX QAT QbX QAr QRE QLW QcN Q8T Qai QgV.
Import QaPc QaPf Qa6o QaPg QZ QLS Qa7P QB3 Qny QmU.
Import QaQg QaPi.
Theorem YcZl {F}(start s t:state 64 F)h hp live kinds hdr seg sl child ret lower:mapped start ->base_addr start=n2w sourceBase ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->reached QG.entry_call start concat_finish s ->YdA s h hp live kinds ->YeC s h hp live kinds seg sl ->live child ->kinds child=extension_block ->w2n hdr<=w2n h ->YcO s hdr ->Ya s(strlit "seg")seg ->Ya s(strlit "sl")sl ->Ya s(strlit "nc")child ->Ya s(strlit "ck")(n2w 2) ->evaluate(concat_finish,s)=(Some(panSem.Return ret),t) ->lower<=clock t ->exists r,ret=ValWord r/\path_returned_root t h r/\YcO t hdr/\(forall addr,scratchStart<=w2n addr ->memory t addr=memory s addr).
Proof.
intros M B Prior Saved At Pool Segment In Kind Low Table S L N K Run Time.
destruct(Ysj _ _ _ _ _ _ _ _ _ _ At Run)as(vs&pc&ls&rt&v&z&last&Args&Look&Site&Cat&_&Next&Tail& ->).
change(extra.OPT_MMAP(eval s)[named "seg";named "sl";panLang.Load One(increment(strlit "nc")(n2w 32));child_len]=Some vs)in Args.
cbn[extra.OPT_MMAP]in Args;change(eval s(named "seg")=Some(ValWord seg))in S;change(eval s(named "sl")=Some(ValWord sl))in L;rewrite S,L in Args.
destruct(eval s(panLang.Load One _))as[rv|]eqn:Ptr;try discriminate Args;destruct(eval s child_len)as[sz|]eqn:Len;try discriminate Args;injection Args as<-.
destruct(memory s(child+n2w 32)%w)as[key]eqn:Key;destruct(memory s(child+n2w 40)%w)as[bl]eqn:Bl.
pose proof(YsQ s(strlit "nc")child 32 key rv N Key Ptr)as ->.
pose proof(YsQ s(strlit "nc")child 40 bl sz N Bl Len)as ->.
assert(D:FLOOKUP Yi(strlit "nibbles_concat")=Some([(strlit "a",One);(strlit "al",One);(strlit "b",One);(strlit "bl",One)],(Yh guestFn_nibbles_concat,One)))by(vm_compute;reflexivity).
unfold lookup_code in Look;rewrite(YN _ _(proj1 M)_ _ At),D in Look;destruct(_&&_)%bool in Look;[injection Look as<- <- <-|discriminate Look].
lazymatch type of Cat with evaluate(_,?en)=_=>set(entry:=en)in*end.
assert(Inputs:Ya entry(strlit "a")seg/\Ya entry(strlit "al")sl/\Ya entry(strlit "b")key/\Ya entry(strlit "bl")bl).
{ unfold entry,Ya;cbn[set_locals locals list.ZIP list.MAP List.map];rewrite !FLOOKUP_FUPDATE_LIST;repeat split. }
destruct Inputs as(A&Al&Bp&Bw).
pose proof(YcY8 s h hp live kinds child key bl Pool In(or_intror Kind)Key Bl)as Buf.
pose proof(evaluate_clock _ _ _ _ Tail)as End;change(clock last<=clock z)in End;cbn[YcX set_locals clock]in Time.
destruct(YcY1 start entry z h hp live kinds hdr seg key sl bl v lower M B Prior Saved Site Pool Table Low Segment Buf A Bp Al Bw Cat ltac:(lia))as(-> &Pz&Tz&New&High&Below).
lazymatch type of Tail with evaluate(_,?after)=_=>set(en:=after)in*end.
pose proof Pool as(out&dst&sec&_&_&_&_&_&_&_&_&Blocks&_).
pose proof(proj1 Blocks child In)as Room;rewrite Kind in Room;cbn[Yc6]in Room.
assert(Sum:n2w(w2n sl+w2n bl)=(sl+bl)%w)by(rewrite<-word_add_n2w,!n2w_w2n;reflexivity).
rewrite Sum in New,Pz.
assert(Loc:Ya en(strlit "cat")hp/\Ya en(strlit "ck")(n2w 2) /\Ya en(strlit "sl")sl/\Ya en(strlit "nc")child).
{ unfold en,Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;auto 6. }
destruct Loc as(Out&Ck&Sc&Nc).
pose proof(evaluate_invariants _ _ _ _ Cat)as(Dom&_).
assert(Domain:memaddrs en(child+n2w 40)%w)by(change(memaddrs z(child+n2w 40)%w);rewrite Dom;exact(YMf s _ _ _(Ybj s _ _ _ N)Len)).
assert(Cell:memory en(child+n2w 40)%w=panSem.Word bl).
{ change(memory z(child+n2w 40)%w=panSem.Word bl);rewrite Below;[exact Bl|rewrite Yq by(pose proof(w2n_lt hp);lia);lia]. }
pose proof(YcY6 en child bl Nc Domain Cell)as Read.
destruct(YcZk start en last h(Yac hp(sl+bl)%w)live kinds hdr hp sl bl child ret M B Next Pz New Low Tz Out In Kind Nc Ck Sc Read Tail)as(V&Own&T&Final).
exists(Yac hp(sl+bl)%w);split;[exact V|split;[exact Own|split;[exact T|]]].
intros addr Up;change(memory last addr=memory s addr);rewrite Final by exact Up;exact(High addr Up).
Qed.
Theorem YcZm {F}(start s t:state 64 F)h hp live kinds hdr seg sl child ret lower:mapped start ->base_addr start=n2w sourceBase ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->reached QG.entry_call start(Yh guestFn__delete_ext_finish)s ->YdA s h hp live kinds ->YeC s h hp live kinds seg sl ->live child ->kinds child=extension_block ->child<>n2w 0 ->w2n hdr<=w2n h ->YcO s hdr ->Ya s(strlit "seg")seg ->Ya s(strlit "sl")sl ->Ya s(strlit "nc")child ->evaluate(Yh guestFn__delete_ext_finish,s)=(Some(panSem.Return ret),t) ->lower<=clock t ->exists r,ret=ValWord r/\path_returned_root t h r/\YcO t hdr/\(forall addr,scratchStart<=w2n addr ->memory t addr=memory s addr).
Proof.
intros M B Prior Saved At Pool Buf In Kind Nz Low Table S L N E Time.
assert(G:eval s(Cmp asm.Equal(Var Local(strlit "nc"))(Const(n2w 0)))=Some(ValWord(n2w 0))).
{ rewrite(branch_guard _ _ _ _ N);destruct(bool_decide _)eqn:Eq;[apply bool_decide_spec in Eq;contradiction|reflexivity]. }
unfold Yh in E,At;cbn[guestFn__delete_ext_finish body]in E,At.
pose proof(YcYA _ _ _ _ _ _ At G)as At1;rewrite(Yb9D _ _ _ _ G)in E.
destruct(declaration_return_frame _ _ _ _ _ _ _ _ _ At1 E)as(v&u&Read&_&Site&Run& ->).
pose proof Pool as(out&dst&sec&_&_&_&_&_&_&_&_&_&Graph&_).
pose proof(proj1(Graph child In))as Tag;rewrite Kind in Tag.
assert(Cell:Yl s child 0=panSem.Word(n2w 2)).
{ unfold Yl;rewrite(proj1 WORD_ADD_0);destruct(memory s child)as[w];cbn[theWord]in Tag;subst w;reflexivity. }
pose proof(YsQ s(strlit "nc")child 0(n2w 2)v N Cell Read)as ->.
set(en:=set_var(strlit "ck")(ValWord(n2w 2))s)in*.
assert(Fields:Ya en(strlit "ck")(n2w 2) /\Ya en(strlit "nc")child/\Ya en(strlit "seg")seg/\Ya en(strlit "sl")sl).
{ unfold en,Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;auto. }
destruct Fields as(K&Ch&Sg&Sl).
assert(G3:eval en(Cmp asm.Equal(Var Local(strlit "ck"))(Const(n2w 3)))=Some(ValWord(n2w 0)))by(exact(branch_guard _ _ _ _ K)).
assert(G0:eval en(Cmp asm.Equal(Var Local(strlit "ck"))(Const(n2w 0)))=Some(ValWord(n2w 0)))by(exact(branch_guard _ _ _ _ K)).
pose proof(YcYA _ _ _ _ _ _ Site G3)as Skip3;pose proof(YcYA _ _ _ _ _ _ Skip3 G0)as Arm.
rewrite(Yb9D _ _ _ _ G3),(Yb9D _ _ _ _ G0)in Run.
exact(YcZl start en u h hp live kinds hdr seg sl child ret lower M B Prior Saved Arm Pool Buf In Kind Low Table Sg Sl Ch K Run Time).
Qed.
End QaQh.
Module QaQi.
Import Base Classical.
Import words.
Import finite_map alist.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qaf QG QN QT QU QbX QJ QaX.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QQ.
Import lemmas.
Import QoR.
Import Parameters.
Import QoR Ql0 QaQ.
Import Parameters.
Import QoR QgX QMY QgM.
Import QaX QAT QbX QAr Q61 QRE QcN Q8T Qai QgV QaPH.
Import Qa7T QR5 QaPi QmU QaQb QaQd QaPl QaQh.
Theorem YcZn {F}(start s t:state 64 F)h hp live kinds hdr q parent node seg sl child lower:mapped start ->base_addr start=n2w sourceBase ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->reached QG.entry_call start YbA1 s ->YdA s h hp live kinds ->YeC s h hp live kinds seg sl ->live node ->kinds node=extension_block ->live child ->kinds child<>hashed_block ->child<>n2w 0 ->w2n hp<=scratchStart ->w2n hdr<=w2n h ->YcO s hdr ->Ya s(strlit "fnode")node ->Ya s(strlit "res")child ->Ya s YbB q ->holds(YcXQ q parent node seg sl)(memory s) ->evaluate(YbA1,s)=(None,t) ->lower<=clock t ->exists r k,Ya t(strlit "res")r/\Yu4 k/\YIK s t h hp live kinds r k/\YcO t hdr/\(forall addr,scratchStart<=w2n addr ->memory t addr=memory s addr).
Proof.
intros M B Prior Saved At Pool Buf Parent PK In NotHash Nz Cap Low Table N R Top Words E Time.
pose proof(YN _ _(proj1 M)_ _ At)as C;pose proof(YB6 _ _ _ _ _ E)as Tick.
destruct(YqI _ _ _ _ _ E)as(args&pc&ls&rt&rv&z&Args&L&Run& ->).
pose proof Args as Args0.
change(extra.OPT_MMAP(eval s)YbA0=Some args)in Args;unfold YbA0 in Args;cbn[extra.OPT_MMAP]in Args.
change(eval s(named "fnode")=Some(ValWord node))in N;change(eval s(named "res")=Some(ValWord child))in R;rewrite N,R in Args.
destruct(eval s(panLang.Load One _))as[path|]eqn:Seg;try discriminate Args;destruct(eval s saved_slot)as[vallen|]eqn:Len;try discriminate Args;injection Args as<-.
pose proof(YUa s q 24 seg path Top(Words 24 seg ltac:(cbn;tauto))Seg)as ->.
pose proof(YUa s q 32 sl vallen Top(Words 32 sl ltac:(cbn;tauto))Len)as ->.
assert(Site:reached QG.entry_call start pc(set_locals ls(dec_clock s))).
{ eapply reached_child;[exact At|apply called_run with(rt:=rt);do 1 eexists;split;[exact Args0|split;[exact L|exact Tick]]]. }
assert(D:FLOOKUP Yi(strlit "_delete_ext_finish")=Some([(strlit "node",One);(strlit "seg",One);(strlit "sl",One);(strlit "nc",One)],(Yh guestFn__delete_ext_finish,One)))by(vm_compute;reflexivity).
unfold lookup_code in L;rewrite C,D in L;destruct(_&&_)%bool in L;[injection L as<- <- <-|discriminate L].
lazymatch type of Run with evaluate(_,?en)=_=>set(entry:=en)in*end.
assert(Inputs:Ya entry(strlit "nc")child/\Ya entry(strlit "seg")seg/\Ya entry(strlit "sl")sl).
{ unfold entry,Ya;cbn[set_locals locals list.ZIP list.MAP List.map];rewrite !FLOOKUP_FUPDATE_LIST;repeat split. }
destruct Inputs as(Ch&S&Sl).
assert(Nd:Ya entry(strlit "node")node)by(unfold entry,Ya;cbn[set_locals locals list.ZIP list.MAP List.map];rewrite !FLOOKUP_FUPDATE_LIST;reflexivity).
assert(Out:exists r k,rv=ValWord r/\Yu4 k/\YIK entry z h hp live kinds r k/\YcO z hdr/\(forall a,scratchStart<=w2n a ->memory z a=memory s a)).
{ destruct(decide(kinds child=branch_block))as[Branch|Other].
- destruct(YcZg entry z h hp live kinds hdr node child rv Pool Parent PK In Branch Nz Low Table Nd Ch Run)as(V&P&T&H).
exists node,extension_block;split;[exact V|split;[right;reflexivity|split;[exact P|split;[exact T|intros;apply H;lia]]]].
- assert(Path:Yu4(kinds child))by(destruct(kinds child);unfold Yu4;intuition congruence).
destruct(YcZd start entry z h hp live kinds hdr seg sl child rv lower M B Prior Saved Site Pool Buf In Path Nz Low Table S Sl Ch Run Time)as(r&V&P).
assert(O:exists r0,rv=ValWord r0/\path_returned_root z h r0/\YcO z hdr/\(forall a,scratchStart<=w2n a ->memory z a=memory entry a)).
{ destruct Path as[K|K];[exact(YcYB start entry z h hp live kinds hdr seg sl child rv lower M B Prior Saved Site Pool Buf In K Nz Low Table S Sl Ch Run Time)|exact(YcZm start entry z h hp live kinds hdr seg sl child rv lower M B Prior Saved Site Pool Buf In K Nz Low Table S Sl Ch Run Time)]. }
destruct O as(r0&_&_&T&High);exists r,(kinds child);exact(conj V(conj Path(conj P(conj T High)))). }
destruct Out as(r&k& -> &Kind&P&T&Mem).
exists r,k;split;[unfold Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity|exact(conj Kind(conj P(conj T Mem)))].
Qed.
End QaQi.
Module QaQj.
Import Base Classical.
Import words.
Import finite_map alist.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qaf QG QN QT QU QbX QJ QaX.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QaZ QaN QaC Qk6 QQ.
Import lemmas.
Import QoR.
Import Parameters.
Import QoR Ql0 QaQ.
Import Parameters.
Import QoR QgX QaC QaN QMY QgM.
Import QaX QAT QbX QAr QcN Qai QgV.
Import QaMR QaPm QaPn QaQ9 QaQR QaQi QaQf Qnm Qa7O.
Theorem YcZo {F}(start s t:state 64 F)h hdr low q node seg sl fs lower:mapped start ->base_addr start=n2w sourceBase ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->w2n hdr<=w2n h ->scratchStart<=low ->reached QG.entry_call start YoJ s -> (forall hp,FLOOKUP(globals s)(strlit "heap_ptr")=Some(ValWord hp) ->w2n hp<=scratchStart) ->YcZQ s h hdr low(saved_extension q node seg sl::fs) ->evaluate(YoJ,s)=(None,t) ->lower<=clock t ->YcZQ t h hdr low fs.
Proof.
intros M B Prior Saved Low Floor At Limit(hp&live&kinds&child&Pool&T&Valid&Good&R&Top&Stack&Frames)E Time.
inversion Frames as[|? ? Data Rem];subst;destruct Data as(In&Kind&Buf).
pose proof Stack as(_&_&_&Words&_);pose proof(YN _ _(proj1 M)_ _ At)as C;change(Ya s YbB q)in Top.
destruct(decide(child=n2w 0))as[->|Nz].
- destruct(YcZj s t q(YWo fs)node seg sl C Top R Words E)as(TopT&Res&Mem&G).
pose proof(evaluate_invariants _ _ _ _ E)as(Dom&_&Be&_);destruct(YSo s t h hp live kinds Mem G Dom Be)as(Pt&Bt).
exists hp,live,kinds,(n2w 0);split;[exact(Pt Pool)|split;[apply(YqT s t hdr hdr T(N.le_refl _));[rewrite G;reflexivity|exact Dom|intros;rewrite Mem;reflexivity]|split;[left;reflexivity|split;[left;reflexivity|split;[exact Res|split;[exact TopT|split]]]]]].
+apply(YcYy s t _ _(YcYz s low _ fs Stack));intros;rewrite Mem;reflexivity.
+eapply List.Forall_impl;[|exact Rem];intros f D;destruct f;cbn[Y4m]in*;intuition.
- destruct Valid as[Bad|Ch];[contradiction|];destruct Good as[Bad|NotHash];[contradiction|].
rewrite Yb8s in At,E;destruct(YwI _ _ _ _ _ _ _ _ At E)as(v&z&Read&Site&Body& ->).
assert(Cell:memory s(q+n2w 8)%w=panSem.Word node)by(apply(Words 8 node);cbn;tauto).
pose proof(YUa s q 8 node v Top Cell Read)as ->;set(en:=set_var(strlit "fnode")(ValWord node)s)in*.
assert(Args:Ya en YbB q/\Ya en(strlit "fnode")node/\Ya en(strlit "res")child)by(unfold en,Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;auto).
destruct Args as(Te&N&Re);destruct(Ya5 _ _ _ _ Body)as(mid&Finish&Pop).
assert(Tm:Ya mid YbB q)by(unfold Ya;rewrite(Ybg YbB Yb8p eq_refl _ _ _ Finish I);exact Te).
pose proof(reached_child _ _ _ _ _ _ Site(seq_left_run _ _ _))as Test.
rewrite unwind_branches in Test,Finish;rewrite evaluate_eqn in Finish;cbn[evaluate_body]in Finish.
destruct(eval en YbA2)as[[[w]| |]|]eqn:G;try discriminate Finish.
pose proof(YcZi en q w Te(Words 16(n2w 2)ltac:(cbn;tauto))G)as ->.
pose proof(reached_child _ _ _ _ _ _ Test(branch_run _ _ _ _ _ G))as Hit.
pose proof Pool as(_&_&_&Hp&_);pose proof(evaluate_clock _ _ _ _ Pop)as End;change(lower<=clock z)in Time.
destruct(YcZn start en mid h hp live kinds hdr q(YWo fs)node seg sl child lower M B Prior Saved Hit Pool Buf In Kind Ch NotHash Nz(Limit hp Hp)Low T N Re Te Words Finish ltac:(lia))as(r&k&Rm&Path&Root&Tab&High).
assert(Sm:Y2m mid low(saved_extension q node seg sl::fs))by(apply(YcYy s mid _ _ Stack);intros;apply High;lia).
destruct(YcZ0 mid z low(saved_extension q node seg sl)fs r Sm Tm Rm Pop)as(Tz&Rz&Sz&Mem&Globals).
destruct(YcYK en mid h hp live kinds r k fs Root Rem)as(nh&more&ks&Pm&Member&K&Fr).
pose proof(evaluate_invariants _ _ _ _ Pop)as(Dom&_&Be&_);destruct(YSo mid z h nh more ks Mem Globals Dom Be)as(Pz&Bz).
exists nh,more,ks,r;split;[exact(Pz Pm)|split;[apply(YqT mid _ hdr hdr Tab(N.le_refl _));[rewrite<-Globals;reflexivity|exact Dom|intros;rewrite<-Mem;reflexivity]|split;[right;exact Member|split;[right;rewrite K;destruct Path as[->| ->];discriminate|split;[apply YcJ;[discriminate|exact Rz]|split;[apply YcJ;[discriminate|exact Tz]|split;[exact Sz|]]]]]]].
eapply List.Forall_impl;[|exact Fr];intros f D;destruct f;cbn[Y4m]in*;intuition.
apply Bz;assumption.
Qed.
End QaQj.
Module QaQk.
Import Base Classical.
Import words.
Import finite_map alist.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qaf QG QN QT QU QbX QJ QaX.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QaC QgS QQe.
Import lemmas.
Import Quu Qs0 QoR.
Import Parameters.
Import QoR QaQ.
Import Parameters.
Import QoR QgX QaC QgS QgM.
Import QaX QAT QbX QAr QRE QaMR QcN QF0 QQe Qa6H QaO QaOV.
Theorem YcZp {F}{origin:prog 64}(start s t:state 64 F)h hp live kinds hdr node seg sl key level len parent:code start=Yi ->reached origin start YcEn s ->YdA s h hp live kinds ->YcO s hdr ->Ya s(strlit "node")node ->Ya s(strlit "seg")seg ->Ya s(strlit "sl")sl ->Ya s(strlit "key")key ->Ya s(strlit "level")level ->Ya s(strlit "klen")len ->Ya s YbB parent ->evaluate(YcEn,s)=(None,t) -> (Ya t(strlit "res")node/\memory t=memory s/\globals t=globals s/\YdA t h hp live kinds/\YcO t hdr/\ forall k w,k<>strlit "res" ->k<>strlit "pl" ->Ya s k w ->Ya t k w) \/ (w2n sl<=w2n(len-level)%w/\exists u z,reached origin start(YuC true)u/\ YdA u h hp live kinds/\YcO u hdr/\Ya u(strlit "node")node/\ YcWI u parent key level len/\Ya u(strlit "seg")seg/\Ya u(strlit "sl")sl/\memory u=memory s/\globals u=globals s/\memaddrs u=memaddrs s/\be u=be s/\evaluate(YuC true,u)=(None,z) /\t=YcX s z(strlit "pl")).
Proof.
intros C At Pool Table N S L K Lv Len Top E.
destruct(YCz _ _ _ _ _ _ _ _ _ At E)as(vs&pc&ls&rt&val&mid&last&Args&Look&Enter&Run&_&Site&Arm& ->).
pose proof(YN _ _ C _ _ At)as Cs;rewrite Cs in Look.
pose proof(YPG(strlit "common_prefix_length")eq_refl vs pc ls rt Look(set_locals ls(dec_clock s))mid _ Cs Run)as Obs.
pose proof(YHU _ _ _ _ _ _ _ E)as Tick.
assert(Call:QJ.entry_call s(strlit "common_prefix_length")Yb1P pc ls rt).
{ exists vs;split;[exact Args|split;[rewrite Cs;exact Look|exact Tick]]. }
destruct(Yb1Q s mid pc ls rt val seg sl key level len Cs S L K Lv Len Call Run)as(pl& -> &Bsl&Blen).
lazymatch type of Arm with evaluate(_,?x)=_=>set(u:=x)in*end.
pose proof(evaluate_invariants _ _ _ _ Run)as(D&_&BE&_).
destruct(YSo s u h hp live kinds(f_equal fst Obs)(f_equal snd Obs)D BE)as(P&_).
assert(T:YcO u hdr).
{ apply(YqT s u hdr hdr Table(N.le_refl _));[change(FLOOKUP(globals mid)(strlit "bs")=FLOOKUP(globals s)(strlit "bs"));rewrite(f_equal snd Obs:globals mid=globals s);reflexivity|exact D|intros a _ _;change(memory mid a=memory s a);rewrite(f_equal fst Obs:memory mid=memory s);reflexivity]. }
assert(Guard:eval u YcEl=Some(ValWord(if w2n pl<?w2n sl then n2w 1 else n2w 0))).
{ unfold u,YcEl;cbn[eval set_var set_locals locals];rewrite !FLOOKUP_UPDATE,L;change(Some(ValWord(if(pl<+sl)%w then n2w 1 else n2w 0))=Some(ValWord(if w2n pl<?w2n sl then(n2w 1:word 64)else n2w 0)));rewrite word_lo_w2n;reflexivity. }
unfold YcEm in Arm,Site;destruct(w2n pl<?w2n sl)eqn:Side.
- rewrite(Yrw _ _ _ _ Guard)in Arm.
assert(Nu:Ya u(strlit "node")node)by exact N.
rewrite(YMR _ _ _ _ _ Nu Arm);left.
split;[apply YcJ;[discriminate|unfold Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity]|].
split;[exact(f_equal fst Obs)|split;[exact(f_equal snd Obs)|split;[exact(P Pool)|split;[exact T|]]]].
intros k w Nr Npl H;apply YcJ;[congruence|];unfold u,Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;repeat destruct(decide _);congruence.
- rewrite(Ynk _ _ _ _ Guard)in Arm;right;apply N.ltb_ge in Side.
split;[lia|exists u,last;split;[eapply reached_child;[exact Site|exact(branch_run _ _ _ _ _ Guard)]|]].
split;[exact(P Pool)|split;[exact T|split;[exact N|split;[exact(conj Top(conj K(conj Lv Len)))|split;[exact S|split;[exact L|split;[exact(f_equal fst Obs)|split;[exact(f_equal snd Obs)|split;[exact D|split;[exact BE|auto]]]]]]]]]].
Qed.
End QaQk.
Module QaQl.
Import Base Classical.
Import words.
Import finite_map alist.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QU QbX QJ QaX.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QaC Qk6 QgS QQe.
Import lemmas.
Import Quu QoR.
Import Parameters.
Import QoR QaQ.
Import Parameters.
Import QoR QgX QaC QgS QgM.
Import QSg QaX QAT QbX QAr QRE QcN QaOV.
Definition ext_delete_arm:=match YcHE with If _ _(If _ arm _) =>arm|_=>panLang.Skip end.
Import QaQk QaPW.
Theorem YcZq {F}{origin:prog 64}(start s t:state 64 F)h hp live kinds hdr node seg sl key level len parent:code start=Yi ->reached origin start ext_delete_arm s ->YdA s h hp live kinds ->YcO s hdr ->Ya s(strlit "node")node ->memory s(node+n2w 32)%w=Word seg ->memory s(node+n2w 40)%w=Word sl ->Ya s(strlit "key")key ->Ya s(strlit "level")level ->Ya s(strlit "klen")len ->Ya s YbB parent ->evaluate(ext_delete_arm,s)=(None,t) -> (memory t=memory s/\globals t=globals s/\Ya t(strlit "res")node/\YdA t h hp live kinds/\YcO t hdr/\ (forall k w,List.In k[strlit "go";strlit "top"] ->Ya s k w ->Ya t k w)) \/ (w2n sl<=w2n(len-level)%w/\exists u z,reached origin start(YuC true)u/\ YdA u h hp live kinds/\YcO u hdr/\Ya u(strlit "node")node/\YcWI u parent key level len/\Ya u(strlit "seg")seg/\Ya u(strlit "sl")sl/\memory u=memory s/\globals u=globals s/\memaddrs u=memaddrs s/\be u=be s/\evaluate(YuC true,u)=(None,z) /\YcXn z t).
Proof.
intros C At Pool Tab Nd Seg Sl K Lv Len Top E.
destruct(YwI _ _ _ _ _ _ _ _ At E)as(v&z&Read&At1&R1& ->).
pose proof(YxK s node 32 seg v Nd Seg Read)as ->.
set(a:=set_var(strlit "seg")(ValWord seg)s)in*.
assert(Na:Ya a(strlit "node")node)by exact Nd.
destruct(YwI _ _ _ _ _ _ _ _ At1 R1)as(v&mid&Read2&Site&Run& ->).
pose proof(YxK a node 40 sl v Na Sl Read2)as ->.
lazymatch type of Run with evaluate(_,?x)=_=>set(en:=x)in*end.
change(reached origin start YcEn en)in Site.
assert(S:Ya en(strlit "seg")seg/\Ya en(strlit "sl")sl/\Ya en(strlit "node")node/\Ya en(strlit "key")key/\Ya en(strlit "level")level/\Ya en(strlit "klen")len).
{ unfold en,a,Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;auto 8. }
destruct S as(S&L&N&X&Y&Z).
destruct(YcZp start en mid h hp live kinds hdr node seg sl key level len parent C Site Pool Tab N S L X Y Z Top Run)as[(R&Mem&Gl&P&T&Keep)|(Fit&u&last&A&P&T&N' &Cursor&Su&Lu&Mem&Gl&D&BE&Call& ->)].
- left;split;[exact Mem|split;[exact Gl|]];split;[repeat(apply YcJ;[discriminate|]);exact R|split;[exact P|split;[exact T|]]].
intros k w[<-|[<-|[]]]W;repeat(apply YcJ;[discriminate|]);apply Keep;[discriminate|discriminate|exact W|discriminate|discriminate|exact W].
- right;split;[exact Fit|exists u,last].
assert(Post:YcXn last(YcX s(YcX a(YcX en last(strlit "pl"))(strlit "sl"))(strlit "seg")))by(repeat(apply YcXp;[cbn;tauto|]);apply YcXo).
exact(conj A(conj P(conj T(conj N'(conj Cursor(conj Su(conj Lu(conj Mem(conj Gl(conj D(conj BE(conj Call Post)))))))))))).
Qed.
End QaQl.
Module QaQm.
Import Base Classical.
Import words.
Import finite_map alist.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qaf QG QN QT QU QbX QJ QaX.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QaN QQ QgS QKc.
Import lemmas.
Import QoR.
Import Parameters.
Import QoR QaQ Qaa.
Import Parameters.
Import QoR QaN QgS QgM.
Import QaX QAT QbX QAr QRE QcN QaOV Qai QaKr QgV QKc.
Import QaPm QaPn QaQC QaPo QaKh.
Theorem YcZr {F}(start s t:state 64 F)h hp live kinds hdr key len node level seg sl sp fs lower:mapped start ->base_addr start=n2w sourceBase ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->reached QG.entry_call start(YuC true)s ->YdA s h hp live kinds ->YcO s hdr ->w2n hdr<=w2n h ->live node ->kinds node=extension_block ->YeC s h hp live kinds seg sl ->YeC s h hp live kinds key len ->Ya s(strlit "node")node ->Ya s(strlit "seg")seg ->Ya s(strlit "sl")sl ->YcWI s(YWo fs)key level len ->w2n level+w2n sl<=w2n len ->FLOOKUP(globals s)(strlit "scratch_ptr")=Some(ValWord sp) ->Y2m s(w2n sp)fs ->List.Forall(Y4m s h hp live kinds)fs ->evaluate(YuC true,s)=(None,t) ->lower<=clock t ->exists q,YcZ4 t h hp live kinds hdr key len(saved_extension q node seg sl::fs)(theWord(memory s(node+n2w 48)%w))(level+sl)%w q.
Proof.
intros M B Prior Saved At Pool Table Low In Kind Buf Key N S L(Top&K&Lv&Len)Bound Sp Stack Frames E Time.
destruct(YcYU start s t(push_extension_data node seg sl)h hp live kinds hdr sp fs lower M B Prior Saved At Pool Table Low Sp Top Stack Frames(conj N(conj S L))(conj In(conj Kind Buf))E Time)as(q&T&Go&G&Floor&Room&St&P&Tab&Data&Keep).
pose proof Pool as(_&_&_&Hp&_&_&_&_&_&_&_&Blocks&Graph&_).
pose proof(evaluate_clock _ _ _ _ E)as Clock.
destruct(YcHx start s(YuC true)lower M B Prior Saved eq_refl At ltac:(lia))as(base&fp&sp0& (Heap&Fp&Sp0) &O).
rewrite Hp in Heap;injection Heap as<-;rewrite Sp in Sp0;injection Sp0 as<-.
destruct O as(_&Hcap&Fcap&Space&_);pose proof(proj1 Blocks node In)as Fit;rewrite Kind in Fit;cbn[Yc6]in Fit.
pose proof(YcGb s t node seg sl(YWo fs)sp fp(YN _ _(proj1 M)_ _ At)Sp Fp Space Top N S L ltac:(lia)E)as Child.
pose proof(proj2(Graph node In))as Edge;rewrite Kind in Edge.
pose proof(YcEw s t level sl Lv L E)as Level.
assert(Sum:w2n(level+sl)%w=w2n level+w2n sl)by(rewrite<-(n2w_w2n sl)at 1;apply Yq;pose proof(w2n_lt len);lia).
assert(Stay:forall k w,framed k(YuC true)=true ->Ya s k w ->Ya t k w)by(intros k w Frame V;unfold Ya;rewrite(Ybg k _ Frame _ _ _ E I);exact V).
exists q;split;[exact Edge|split;[exact Child|split;[exact Level|split;[lia|split;[exact Go|split;[exact T|split;[exact(Stay(strlit "key")key eq_refl K)|split;[exact(Stay(strlit "klen")len eq_refl Len)|]]]]]]]].
split;[rewrite G,FLOOKUP_UPDATE;reflexivity|exact(conj St(conj P(conj Tab(conj Data(Keep _ _ Key)))))].
Qed.
End QaQm.
Module QaQn.
Import Base Classical.
Import words.
Import finite_map alist.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QU QbX QJ QaX.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import lemmas.
Import QoR.
Import Parameters.
Import QoR QaQ.
Import Parameters.
Import QoR QgM.
Import QaX QAT QbX QAr QgV.
Import QaPm QaPn QaQC QaPW.
Lemma YcZs {F}(s t:state 64 F)h hp live kinds hdr key len fs node level sp:YcXn s t ->YcZ4 s h hp live kinds hdr key len fs node level sp ->YcZ4 t h hp live kinds hdr key len fs node level sp.
Proof.
intros(State&Loc)(In&Nd&Lv&Le&Go&Top&K&Len&Sp&Stack&Pool&Tab&Frames&Buf).
assert(W:forall k w,~List.In k YcXm ->Ya s k w ->Ya t k w)by(intros k w Ne H;unfold Ya;rewrite Loc by exact Ne;exact H).
split;[exact In|split;[apply W;[cbn;intuition discriminate|exact Nd]|split;[apply W;[cbn;intuition discriminate|exact Lv]|split;[exact Le|split;[apply W;[cbn;intuition discriminate|exact Go]|split;[apply W;[cbn;intuition discriminate|exact Top]|split;[apply W;[cbn;intuition discriminate|exact K]|split;[apply W;[cbn;intuition discriminate|exact Len]|]]]]]]]].
rewrite State at 1;split;[exact Sp|]. rewrite State;exact(conj Stack(conj Pool(conj Tab(conj Frames Buf)))).
Qed.
End QaQn.
Module QaQo.
Import Base Classical.
Import words.
Import finite_map alist.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QG QN QT QU QbX QJ QaX.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QQ.
Import lemmas.
Import QoR.
Import Parameters.
Import QoR QaQ.
Import Parameters.
Import QoR QgM.
Import QaX QAT QbX QAr QRE QcN QaOV Qai QgV.
Import QaMR QaPm QaPn QaQR QaQC QaQl QaQm QaQn QaPg QaQ9.
Theorem YcZt {F}(start s t:state 64 F)h hp live kinds hdr key len node level sp fs lower:mapped start ->base_addr start=n2w sourceBase ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->reached QG.entry_call start ext_delete_arm s ->YdA s h hp live kinds ->YcO s hdr ->w2n hdr<=w2n h ->live node ->kinds node=extension_block ->YeC s h hp live kinds key len ->Ya s(strlit "node")node ->Ya s(strlit "go")(n2w 0) ->YcWI s(YWo fs)key level len ->w2n level<=w2n len ->FLOOKUP(globals s)(strlit "scratch_ptr")=Some(ValWord sp) ->Y2m s(w2n sp)fs ->List.Forall(Y4m s h hp live kinds)fs ->evaluate(ext_delete_arm,s)=(None,t) ->lower<=clock t -> (Ya t(strlit "go")(n2w 0) /\YcZQ t h hdr(w2n sp)fs) \/exists q seg sl,YcZ4 t h hp live kinds hdr key len(saved_extension q node seg sl::fs)(theWord(memory s(node+n2w 48)%w))(level+sl)%w q.
Proof.
intros M B Prior Saved At Pool T Low In Kind Key Nd Off(Top&K&Lv&Len)Bound Sp Stack Frames E Time.
destruct(memory s(node+n2w 32)%w)as[seg]eqn:Seg;destruct(memory s(node+n2w 40)%w)as[sl]eqn:Sl.
destruct(YcZq start s t h hp live kinds hdr node seg sl key level len(YWo fs)(proj1 M)At Pool T Nd Seg Sl K Lv Len Top E)as[(Mem&Gl&R&P&Tab&Loc)|(Fit&u&z&Hit&P&Tab&N&Cursor&S&L&Mem&Gl&D&BE&Run&Post)].
- pose proof(evaluate_invariants _ _ _ _ E)as(D&_&BE&_);destruct(YSo s t h hp live kinds Mem Gl D BE)as(_&Buf).
left;split;[apply Loc;[cbn;tauto|exact Off]|exists hp,live,kinds,node].
split;[exact P|split;[exact Tab|split;[right;exact In|split;[right;rewrite Kind;discriminate|split;[exact R|split;[apply Loc;[cbn;tauto|exact Top]|split]]]]]].
+apply(YcYy s t _ _ Stack);intros;rewrite Mem;reflexivity.
+eapply List.Forall_impl;[|exact Frames];intros f H;destruct f;cbn[Y4m]in*;intuition.
- destruct(YSo s u h hp live kinds Mem Gl D BE)as(_&Buf).
assert(StackU:Y2m u(w2n sp)fs)by(apply(YcYy s u _ _ Stack);intros;rewrite Mem;reflexivity).
assert(FramesU:List.Forall(Y4m u h hp live kinds)fs)by(eapply List.Forall_impl;[|exact Frames];intros f H;destruct f;cbn[Y4m]in*;intuition).
assert(Old:YeC s h hp live kinds seg sl)by(apply(YcY8 s h hp live kinds node seg sl Pool In);[right;exact Kind|exact Seg|exact Sl]).
rewrite word_sub_w2n in Fit by(apply WORD_LS;lia).
pose proof(proj1 Post)as St;assert(TimeZ:lower<=clock z)by(rewrite St in Time;exact Time).
destruct(YcZr start u z h hp live kinds hdr key len node level seg sl sp fs lower M B Prior Saved Hit P Tab Low In Kind(Buf _ _ Old)(Buf _ _ Key)N S L Cursor ltac:(lia)ltac:(rewrite Gl;exact Sp)StackU FramesU Run TimeZ)as(q&Cur).
right;exists q,seg,sl;apply(YcZs z t _ _ _ _ _ _ _ _ _ _ _ Post);rewrite Mem in Cur;exact Cur.
Qed.
End QaQo.
Module QaQp.
Import Base Classical.
Import words.
Import finite_map alist.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qaf QG QN QT QU QbX QJ QaX.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QaC QQ.
Import lemmas.
Import Qlv QoR.
Import Parameters.
Import QoR Qlv QaQ Qaa.
Import Parameters.
Import QoR QgX QaC QI2 QgM.
Import QSG QaX QAT QbX Qa4 QgM QgX QdH QSg QI2 Qlv Qaa QAr QaP9 QaPA Qai QaPm QaPn QaQ9 QaQo QaQn QaQC QaQR QaPW.
Theorem YcZu {F}(start s t:state 64 F)h hp live kinds hdr node key len level sp fs lower:mapped start ->base_addr start=n2w sourceBase ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->reached QG.entry_call start YiF s ->live node ->kinds node=extension_block ->node<>n2w 0 ->w2n hdr<=w2n h ->w2n hp<=w2n sp ->YcZ4 s h hp live kinds hdr key len fs node level sp ->evaluate(YiF,s)=(None,t) ->lower<=clock t -> (Ya t(strlit "go")(n2w 0) /\YcZQ t h hdr(w2n sp)fs) \/exists q seg sl child,YcZ4 t h hp live kinds hdr key len(saved_extension q node seg sl::fs)child(level+sl)%w q.
Proof.
intros M B Prior Saved At In Kind Nz Low HeapBelow(_&N&Lev&Bound&Go&Top&Key&Len&Sp&Stack&Pool&Table&Frames&KeyBuf)E Time.
pose proof(YN _ _(proj1 M)_ _ At)as C.
destruct(YcXG start s t node(proj1 M)At N Nz E)as(u&z&Site&Path&Run& ->).
destruct(YcXF s u h hp live kinds hdr node C N Pool In Low Table Path)as(K&Off&Pu&Tu&Buf&Keep).
pose proof Pool as(_&_&_&_&_&_&_&_&_&_&_&Blocks&Graph&_);pose proof(proj1(Graph node In))as Tag;rewrite Kind in Tag.
rewrite Tag in K;pose proof(branch_guard u _(n2w 2)(n2w 1)K)as T1;pose proof(branch_guard u _(n2w 2)(n2w 2)K)as T2.
let p:=eval hnf in YcHE in change(evaluate(p,u)=(None,z))in Run;change(reached QG.entry_call start p u)in Site.
lazymatch type of Run with evaluate(If ?g ?l(If ?f ?m ?n),_)=_=>pose proof(reached_child _ _ _ _ _ _ Site(branch_run g l(If f m n)u _ T1))as Other;pose proof(reached_child _ _ _ _ _ _ Other(branch_run f m n u _ T2))as Hit end.
rewrite(Ynk _ _ _ _ T1),(Yrw _ _ _ _ T2)in Run.
destruct(YcHJ s u node C N Path)as(_&_&W).
destruct(Ybiu(YcHI s(theWord(memory s node)))u node C(YcHK s _(strlit "node")node ltac:(discriminate)ltac:(discriminate)N)W)as(_&Away).
pose proof(Keep(strlit "level")level ltac:(discriminate)ltac:(discriminate)Lev)as Lv.
pose proof(Keep(strlit "klen")len ltac:(discriminate)ltac:(discriminate)Len)as Ln.
assert(SpU:FLOOKUP(globals u)(strlit "scratch_ptr")=Some(ValWord sp)).
{ pose proof(YbU(strlit "scratch_ptr")_(YbM _ 6)Y0c eq_refl(YcHI s(theWord(memory s node)))u None C W)as G;rewrite G;exact Sp. }
pose proof(proj1 Blocks node In)as Fit;rewrite Kind in Fit;cbn[Yc6]in Fit.
assert(Su:Y2m u(w2n sp)fs).
{ apply(YcYy s u _ _ Stack);intros a Up;apply Away;intros ->;rewrite Yq in Up by(pose proof(w2n_lt hp);lia);lia. }
assert(Fu:List.Forall(Y4m u h hp live kinds)fs).
{ eapply List.Forall_impl;[|exact Frames];intros f D;destruct f;cbn[Y4m]in*;intuition. }
destruct(YcZt start u z h hp live kinds hdr key len node level sp fs lower M B Prior Saved Hit Pu Tu Low In Kind(Buf _ _ KeyBuf) (Keep(strlit "node")node ltac:(discriminate)ltac:(discriminate)N)Off(conj(Keep YbB _ ltac:(discriminate)ltac:(discriminate)Top)(conj(Keep(strlit "key")key ltac:(discriminate)ltac:(discriminate)Key)(conj Lv Ln)))Bound SpU Su Fu Run Time)as[(Stop&hp1&more&ks&r&P&T&V&Good&R&TopZ&Sz&Data)|(q&seg&sl&Cur)].
- left;split;[apply YcJ;[discriminate|exact Stop]|exists hp1,more,ks,r].
split;[exact P|split;[exact T|split;[exact V|split;[exact Good|split;[apply YcJ;[discriminate|exact R]|split;[apply YcJ;[discriminate|exact TopZ]|exact(conj Sz Data)]]]]]].
- right;exists q,seg,sl,(theWord(memory u(node+n2w 48)%w));eapply YcZs;[apply YcXp;[cbn;tauto|apply YcXo]|exact Cur].
Qed.
End QaQp.
Module QaQq.
Import Base Classical.
Import words.
Import finite_map alist.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QG QN QT QU QbX QJ QaX.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QQ.
Import lemmas.
Import Qlv Qd0 QoR Qjb.
Import Parameters.
Import QoR Qlv QaQ.
Import Parameters.
Import QyC QoR QgM.
Import QaX QAT Qlv QbX QyC QAr Qai QgV.
Import QaQC QaQX QaQR QaPm QaPn QaPX QaQp.
Theorem YcZv {F}(start:state 64 F)h hp live kinds hdr key len lower:mapped start ->base_addr start=n2w sourceBase ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->w2n hdr<=w2n h ->forall initial mid initial_fs n l ptr,reached QG.entry_call start YOM initial ->evaluate(YOM,initial)=(None,mid) ->lower<=clock mid ->YcZ4 initial h hp live kinds hdr key len initial_fs n l ptr ->exists low fs,scratchStart<=low/\YcZQ mid h hdr low fs.
Proof.
intros M B Prior Saved Low initial;remember(clock initial)as fuel eqn:Clock;revert initial Clock.
induction fuel as[fuel IH]using(well_founded_induction N.lt_wf_0).
intros initial ->mid initial_fs n l ptr Begin E Time C0.
destruct(YcZ7 start h hp live kinds hdr key len lower M B Prior Saved Low initial mid initial_fs n l ptr Begin E Time C0)as(s&extra&node&lev&sp&At&Loop&Cur&End&_&Down&_).
set(fs:=extra++initial_fs)in*.
pose proof(evaluate_clock _ _ _ _ Loop)as Cs.
pose proof Cur as(_&_&_&_&Go&_&_&_&Sp&_&Pool&_).
destruct(YcXr start s YOM lower M B Prior Saved(proj1 delete_concat_sites)At ltac:(lia))as(base&fp&scratch& (Heap&_&S) &_&Cap&Fp&SpLo&_).
pose proof Pool as(_&_&_&Hp&_);rewrite Hp in Heap;injection Heap as<-;rewrite Sp in S;injection S as<-.
assert(G:eval s Yd1=Some(ValWord(n2w 1)))by(cbn[Yd1 Yvt eval];rewrite Go;reflexivity).
unfold YOM in Loop;rewrite evaluate_eqn in Loop;cbn[evaluate_body]in Loop;rewrite G in Loop;cbn[ValWord bool_decide]in Loop;destruct(clock s=?0)eqn:Tick;[discriminate Loop|apply N.eqb_neq in Tick];rewrite fix_clock_evaluate in Loop.
assert(Site:reached QG.entry_call start YiF(dec_clock s))by(eapply reached_child;[exact At|eapply while_body_run;[exact G|discriminate|exact Tick]]).
destruct(evaluate(YiF,dec_clock s))as[[o|]u]eqn:Row.
- pose proof(YfU YiF eq_refl _ _ _ Row)as Flow;destruct o;try contradiction;discriminate Loop.
- pose proof(evaluate_clock _ _ _ _ Loop)as Cu.
assert(Done:Ya u(strlit "go")(n2w 0) ->YcZQ u h hdr(w2n sp)fs ->exists low frames,scratchStart<=low/\YcZQ mid h hdr low frames).
{ intros Off Ready;assert(Stop:eval u Yd1=Some(ValWord(n2w 0)))by(cbn[Yd1 Yvt eval];rewrite Off;reflexivity).
rewrite evaluate_eqn in Loop;cbn[evaluate_body]in Loop;rewrite Stop in Loop;injection Loop as ->;exists(w2n sp),fs;split;[lia|exact Ready]. }
destruct(classic(node<>n2w 0/\kinds node=extension_block))as[(Nz&Kind)|Other].
+pose proof(proj1 Cur)as Live;destruct Live as[Z|In];[contradiction|].
destruct(YcZu start(dec_clock s)u h hp live kinds hdr node key len lev sp fs lower M B Prior Saved Site In Kind Nz Low ltac:(lia)Cur Row ltac:(lia))as[(Off&Ready)|(q&seg&sl&child&Next)].
*exact(Done Off Ready).
*pose proof(evaluate_clock _ _ _ _ Row)as Drop;change(clock u<=clock s-1)in Drop.
apply(IH(clock u)ltac:(lia)u eq_refl mid(saved_extension q node seg sl::fs)child(lev+sl)%w q);[eapply reached_child;[exact At|eapply while_next_run;[exact G|discriminate|exact Tick|exact Row|auto]]|exact Loop|exact Time|exact Next].
+destruct(YcZY start(dec_clock s)u h hp live kinds hdr key len fs node lev sp lower M B Prior Saved Low ltac:(lia)Cap ltac:(lia)Site Cur End ltac:(tauto)Row ltac:(lia))as(Off&Ready);exact(Done Off Ready).
Qed.
End QaQq.
Module QaQr.
Import Base Classical.
Import words.
Import finite_map alist.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QG QN QT QU QbX QJ QaX.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QQ.
Import lemmas.
Import Qd0 QoR Qjb.
Import Parameters.
Import QoR QaQ.
Import Parameters.
Import QoR QgX QgM.
Import QaX QAT QbX QAr QRE QcN Q8T Qai QgV.
Import QaPm QaPn QaQR QaQj QaQQ Qnm.
Theorem YcZw {F}(start:state 64 F)h hdr low lower:mapped start ->base_addr start=n2w sourceBase ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->w2n hdr<=w2n h ->scratchStart<=low ->forall fs s t,YcZQ s h hdr low fs ->reached QG.entry_call start(While Yig YoJ)s ->evaluate(While Yig YoJ,s)=(None,t) ->lower<=clock t ->exists r,Ya t(strlit "res")r/\path_returned_root t h r/\YcO t hdr.
Proof.
intros M B Prior Saved Low Floor fs;induction fs as[|f fs IH];intros s t Cur At E Time.
- destruct Cur as(hp&live&kinds&r&P&T&V&_&R&Top&_).
change(Ya s YbB(n2w 0))in Top.
assert(G:eval s Yig=Some(ValWord(n2w 0)))by(cbn[Yig Yvt eval];rewrite Top;reflexivity).
rewrite evaluate_eqn in E;cbn[evaluate_body]in E;rewrite G in E;injection E as<-.
exists r;split;[exact R|split;[apply Y3Y;exists hp,live,kinds;exact(conj P V)|exact T]].
- destruct f as[q node seg len|q node idx].
+pose proof Cur as(hp&live&kinds&r&P&T&V&_&R&Top& ((Lo&Nz&_) &_) &_).
change(Ya s YbB q)in Top;change(q<>n2w 0)in Nz.
assert(G:eval s Yig=Some(ValWord(n2w 1)))by(cbn[Yig Yvt eval];rewrite Top;cbn[ValWord asm.word_cmp];destruct(bool_decide(q=n2w 0))eqn:Zero;[apply bool_decide_spec in Zero;contradiction|reflexivity]).
pose proof(evaluate_clock _ _ _ _ E)as Cs.
destruct(YcZP start s lower M B Prior Saved At ltac:(lia))as(base&fp&sp& (Heap&_) &_&Cap&_).
rewrite evaluate_eqn in E;cbn[evaluate_body]in E;rewrite G in E;cbn[ValWord bool_decide]in E;destruct(clock s=?0)eqn:Tick;[discriminate E|apply N.eqb_neq in Tick];rewrite fix_clock_evaluate in E.
destruct(evaluate(YoJ,dec_clock s))as[[o|]mid]eqn:Row.
*pose proof(YfU YoJ eq_refl _ _ _ Row)as Flow;destruct o;try contradiction;discriminate E.
*assert(Site:reached QG.entry_call start YoJ(dec_clock s))by(eapply reached_child;[exact At|eapply while_body_run;[exact G|discriminate|exact Tick]]).
assert(Next:reached QG.entry_call start(While Yig YoJ)mid)by(eapply reached_child;[exact At|eapply while_next_run;[exact G|discriminate|exact Tick|exact Row|auto]]).
pose proof(evaluate_clock _ _ _ _ E)as Cm.
apply(IH mid t);[apply(YcZo start(dec_clock s)mid h hdr low q node seg len fs lower M B Prior Saved Low Floor Site);[intros hp2 H;change(FLOOKUP(globals s)(strlit "heap_ptr")=Some(ValWord hp2))in H;rewrite Heap in H;injection H as<-;exact Cap|exact Cur|exact Row|lia]|exact Next|exact E|exact Time].
+destruct(YcZR start h hdr low lower M B Prior Saved Low Floor[saved_branch q node idx]fs s t ltac:(constructor;[exact I|constructor])Cur At E Time)as(mid&Ready&Next&Tail&_).
exact(IH mid t Ready Next Tail Time).
Qed.
End QaQr.
Module QaQs.
Import Base Classical.
Import words.
Import finite_map alist.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QG QN QT QU QbX QJ QaX.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QaC QQ.
Import lemmas.
Import Qlv Qd0 QoR Qjb.
Import Parameters.
Import QaQ Qr9 QyC QgM QaP Qnm QdH Qgh.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import Q8T QRE QAT QcN QB3 QAr QyC Qai QaQq QaQr QaPm QaQC QaPn QaPX.
Theorem YcZx {F}(start s t:state 64 F)h hp live kinds node hdr key len ret lower:mapped start ->base_addr start=n2w sourceBase ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->reached QG.entry_call start(Yh guestFn__mpt_delete_node_body)s ->w2n hdr<=w2n h ->YcO s hdr ->YdA s h hp live kinds ->YfX live node ->Ya s(strlit "node")node ->Ya s(strlit "key")key ->Ya s(strlit "level")(n2w 0) ->Ya s(strlit "klen")len ->YeC s h hp live kinds key len ->evaluate(Yh guestFn__mpt_delete_node_body,s)=(Some(panSem.Return ret),t) ->lower<=clock t ->exists r,ret=ValWord r/\path_returned_root t h r/\YcO t hdr.
Proof.
intros M B Prior Saved At Low Table Pool In Nd K Lv Len Buffer E Time.
do 3(let val:=fresh "v" in let fin:=fresh "after" in let Inner:=fresh "Inner" in let Tail:=fresh "Tail" in destruct(declaration_return_frame _ _ _ _ _ _ _ _ _ At E)as(val&fin&Read&_&Inner&Tail& ->);injection Read as<-;clear At E;rename Inner into At;rename Tail into E).
lazymatch type of E with _=(_,?fin)=>change(evaluate(Seq(While Yd1 YiF)(Seq(While Yig YoJ)(panLang.Return(Var Local(strlit "res")))),delete_start s)=(Some(panSem.Return ret),fin))in E end.
pose proof(reached_child _ _ _ _ _ _ At(seq_left_run _ _ _))as Visit.
rewrite evaluate_eqn in E;cbn[evaluate_body]in E;rewrite fix_clock_evaluate in E.
destruct(evaluate(While Yd1 YiF,delete_start s))as[[o|]u]eqn:D.
- injection E as ->_;exact(False_rect _(YfU(While Yd1 YiF)eq_refl _ _ _ D)).
- pose proof(evaluate_clock _ _ _ _ E)as TailBound;cbn[YcX set_locals clock]in Time.
pose proof(evaluate_clock _ _ _ _ D)as DescentTime.
destruct(YcXr start(delete_start s)YOM lower M B Prior Saved(proj1 delete_concat_sites)Visit ltac:(lia))as(base&fp&sp& (_&_&Sp) &_).
assert(Stack:Y2m(delete_start s)(w2n sp)[])by(split;[exact I|split;[constructor|exact I]]).
assert(Cur:YcZ4(delete_start s)h hp live kinds hdr key len[]node(n2w 0)sp).
{ split;[exact In|];unfold delete_start,Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;repeat first[assumption|reflexivity|apply N.le_0_l|split;[assumption|]|split;[reflexivity|]|split;[apply N.le_0_l|]|split;[constructor|]]. }
destruct(YcZv start h hp live kinds hdr key len lower M B Prior Saved Low(delete_start s)u[]node(n2w 0)sp Visit D ltac:(lia)Cur)as(low&frames&Floor&Ready).
pose proof(reached_child _ _ _ _ _ _ At(seq_right_run _ _ _ _ D))as TailSite.
pose proof(reached_child _ _ _ _ _ _ TailSite(seq_left_run _ _ _))as UnwindSite.
rewrite evaluate_eqn in E;cbn[evaluate_body]in E;rewrite fix_clock_evaluate in E.
destruct(evaluate(While Yig YoJ,u))as[[o|]finish]eqn:U.
*injection E as ->_;exact(False_rect _(YfU(While Yig YoJ)eq_refl _ _ _ U)).
*pose proof(evaluate_clock _ _ _ _ E)as ReturnBound.
destruct(YcZw start h hdr low lower M B Prior Saved Low Floor frames u finish Ready UnwindSite U ltac:(lia))as(r&R&Own&T).
destruct(YmR finish _(Var Local(strlit "res"))r ret R E)as(-> & ->).
exists r;auto.
Qed.
End QaQs.
Module QaQt.
Import Base Classical.
Import words.
Import finite_map alist.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qaf QG QN QT QU QbX QJ QaX QIh.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QaC QQ.
Import lemmas.
Import QoR Qpt.
Import Parameters.
Import QNL Qvb QaQ Qr9 QgM QaP QdH Qgh.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QaA Qak QaM1 QaB Q8T QRE QWU QlV QVU QAT QZs QcN QLW QB3 QaPF Qai QAr QaQs.
Theorem YcZy {F}(start s t:state 64 F)h hp live kinds node hdr key len ret lower:mapped start ->base_addr start=n2w sourceBase ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->reached QG.entry_call start Y9R s ->w2n hdr<=w2n h ->YcO s hdr ->YdA s h hp live kinds ->YfX live node ->Ya s(strlit "node")node ->Ya s(strlit "key")key ->Ya s(strlit "level")(n2w 0) ->Ya s(strlit "klen")len ->YeC s h hp live kinds key len ->evaluate(Y9R,s)=(Some(panSem.Return ret),t) ->lower<=clock t ->exists r,ret=ValWord r/\path_returned_root t h r/\YcO t hdr.
Proof.
intros M B Prior Saved At Low Table Pool In Node K Lv Len Buffer E Time;pose proof(proj1 M)as Cstart;pose proof(YN _ _ Cstart _ _ At)as C.
destruct(Ysj _ _ _ _ _ _ _ _ _ _ At E)as(vs&pc&ls&rt&mark&z&last& [= <-] &Look&_&Mark&_&Site&Tail& ->).
pose proof(Yal _ _ _ _ _ _ _ _ _ C mark_lookup Look)as ->;apply return_state in Mark;subst z.
do 2(let fin:=fresh "after" in destruct(declaration_return_frame _ _ _ _ _ _ _ _ _ Site Tail)as(v&fin&Read&_&Next&Body& ->);injection Read as<-;clear Tail Site;rename Body into Tail;rename Next into Site).
lazymatch type of Tail with evaluate(Seq ?a ?b,?entry)=(Some(panSem.Return ret),?end_)=>set(caller:=entry)in*;pose proof(reached_child _ _ _ _ _ _ Site(seq_left_run a b caller))as BodySite;destruct(YdO a b caller end_ ret ltac:(intros x y v R;destruct(YcKj _ _ _ _ _ _ _ x y _ R I)as(_&_&_&_&_&_&_&_&_&Bad&_);discriminate Bad)Tail)as(mid&Try&End)end.
destruct(YcKj _ _ _ _ _ _ _ caller mid _ Try I)as(values&body&pars&sh&rv&finish&A&L&Inner&_& ->).
assert(Visit:reached QG.entry_call start body(set_locals pars(dec_clock caller))).
{ eapply reached_child;[exact BodySite|apply called_run with(rt:=sh);exists values;split;[exact A|split;[exact L|exact(YcXM _ _ _ caller _ Try)]]]. }
assert(Nd:Ya caller(strlit "node")node)by(unfold caller,Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;exact Node).
assert(Args:Ya caller(strlit "key")key/\Ya caller(strlit "klen")len/\Ya caller(strlit "level")(n2w 0)).
{ unfold caller,Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;auto. }
destruct Args as(Kc&Lc&Vc).
cbn[OPT_MMAP eval]in A;rewrite Nd,Kc,Lc,Vc in A;injection A as<-.
assert(D:FLOOKUP Yi(strlit "_mpt_delete_node_body")=Some(YPB,(Yh guestFn__mpt_delete_node_body,One)))by(vm_compute;reflexivity).
change(code caller=Yi)in C.
unfold lookup_code in L;rewrite C,D in L;destruct(_&&_)%bool in L;[injection L as<- <- <-|discriminate L].
lazymatch type of Inner with evaluate(_,?en)=_=>set(entry:=en)in*end.
assert(N:Ya entry(strlit "node")node)by(unfold entry,Ya;cbn[YPB set_locals locals list.ZIP list.MAP List.map];rewrite FLOOKUP_FUPDATE_LIST;reflexivity).
assert(Key:Ya entry(strlit "key")key/\Ya entry(strlit "level")(n2w 0) /\Ya entry(strlit "klen")len).
{ unfold entry,Ya;cbn[YPB set_locals locals list.ZIP list.MAP List.map];rewrite !FLOOKUP_FUPDATE_LIST;auto. }
destruct Key as(Ky&Lvl&Ln).
lazymatch type of End with evaluate(Seq ?a ?b,?en)=(Some(panSem.Return ret),?last)=>set(done_:=en)in*;destruct(YaG a b done_ last ret eq_refl End)as(u&Release&Return)end.
pose proof(evaluate_clock _ _ _ _ Release)as ReleaseClock;pose proof(evaluate_clock _ _ _ _ Return)as ReturnClock.
change(clock u<=clock finish)in ReleaseClock;cbn[YcX set_locals clock]in Time.
destruct(YcZx start entry finish h hp live kinds node hdr key len rv lower M B Prior Saved Visit Low Table Pool In N Ky Lvl Ln Buffer Inner ltac:(lia))as(r& -> &Own&Ready).
assert(Cf:code done_=Yi)by(change(code finish=Yi);rewrite(evaluate_code_invariant _ _ _ _ Inner);exact C).
destruct(YcKk done_ u _ Cf Release)as(Loc&Memory&Globals).
assert(Res:Ya u(strlit "res")r)by(unfold Ya;rewrite Loc;unfold done_;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity).
destruct(YmR u _(Var Local(strlit "res"))r ret Res Return)as(-> & ->).
exists r;split;[reflexivity|split].
- change(path_returned_root u h r);pose proof(evaluate_invariants _ _ _ _ Release)as(Dom&_&Endian&_).
change(path_returned_root done_ h r)in Own.
unfold path_returned_root,Yxa,Yx5,YzV,YzC,Ybp4,Yio;rewrite Dom,Endian,Memory,(Globals(strlit "heap_ptr")ltac:(discriminate)),(Globals(strlit "mpt_hash_scratch")ltac:(discriminate)),(Globals(strlit "mpt_key_scratch")ltac:(discriminate));exact Own.
- change(YcO u hdr).
apply(YqT done_ u hdr hdr Ready(N.le_refl _));[exact(Globals(strlit "bs")ltac:(discriminate))|exact(proj1(evaluate_invariants _ _ _ _ Release))|intros;rewrite Memory;reflexivity].
Qed.
End QaQt.
Module QaQu.
Import Base Classical.
Import words.
Import finite_map alist.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qaf QG QN QT QU QbX QJ QaX.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QQ.
Import lemmas.
Import QoR Qpt.
Import Parameters.
Import QvA QaQ QgM QaP QdH.
Import QR5.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import Q8T QRE QaM0 QaM4 QaM5 QAT QcN QAr QY Qai QaQt.
Theorem YcZz {F}(start s t:state 64 F)h node hdr lower:mapped start ->base_addr start=n2w sourceBase ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->reached QG.entry_call start YzH s ->Ya s(strlit "m")h ->Ya s(strlit "root")node ->YL7 s h ->memory s h=Word node ->w2n hdr<=w2n h ->YcO s hdr ->evaluate(YzH,s)=(None,t) ->lower<=clock t ->path_replacement t h/\YcO t hdr.
Proof.
intros M B Prior Saved At H Old Forest Cell Low Table E Time;destruct(YcKr s h Forest)as(key&len&Pair&hp&out&dst&root&sec&live&kinds& (Ptr&Hash&Idx&Room&GLo&KLow&Above& (R&Secure) &Blocks&Graph&Valid&Paths&High) &Buffer).
rewrite Cell in R;injection R as<-.
assert(Pool:YdA s h hp live kinds)by(exists out,dst,sec;repeat first[assumption|split]).
destruct(YqI _ _ _ _ _ E)as(vs&pc&ls&rt&v&z&Args&Look&Run& ->).
assert(Visit:reached YzH s pc(set_locals ls(dec_clock s))).
{ eapply reached_child;[exact(reached_root _ _)|apply called_run with(rt:=rt);exists vs;split;[exact Args|split;[exact Look|eapply YB6;exact E]]]. }
change(OPT_MMAP(eval s)Y49=Some vs)in Args;unfold Y49 in Args.
cbn[OPT_MMAP eval]in Args;rewrite Old,Pair in Args;injection Args as<-.
unfold lookup_code in Look;rewrite(YN _ _(proj1 M)_ _ At),delete_wrapper_decl in Look;destruct(_&&_)%bool in Look;[injection Look as<- <- <-|discriminate Look].
lazymatch type of Run with evaluate(_,?en)=_=>set(entry:=en)in*end.
assert(N:Ya entry(strlit "node")node)by(unfold entry,Ya;cbn[YPB set_locals locals list.ZIP list.MAP List.map];rewrite FLOOKUP_FUPDATE_LIST;reflexivity).
assert(Keys:Ya entry(strlit "key")key/\Ya entry(strlit "level")(n2w 0) /\Ya entry(strlit "klen")len).
{ unfold entry,Ya;cbn[YPB set_locals locals list.ZIP list.MAP List.map];rewrite !FLOOKUP_FUPDATE_LIST;auto. }
destruct Keys as(Ky&Lv&Ln).
pose proof(reached_trans _ _ _ _ _ _ At Visit)as Site.
destruct(YcZy start entry z h hp live kinds node hdr key len v lower M B Prior Saved Site Low Table Pool Valid N Ky Lv Ln Buffer Run Time)as(r& -> &Ready&T).
split;[|exact T];eapply(YcKo _ h r);[| |exact Ready];unfold Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;[exact H|reflexivity].
Qed.
End QaQu.
Module QaQv.
Import QaOO.
Import Base Classical.
Import words.
Import finite_map alist.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QU QbX QJ QaX.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QaZ.
Import lemmas.
Import QoR.
Import Parameters.
Import QoR QaQ.
Import Parameters.
Import QoR QgM.
Import QaX QAT QaO QbX QAr QRE QgV.
Import QaPm QaPn QaLg QaQ3.
Theorem Yca0(track:bool) {F}(s t:state 64 F)h hp live kinds hdr node ptr len:YdA s h hp live kinds ->(YkA track)s hdr ->w2n hdr<=w2n h ->live node ->kinds node=branch_block ->Ya s(strlit "node")node ->Ya s(strlit "vptr")ptr ->Ya s(strlit "vlen")len ->evaluate(YcK7,s)=(None,t) ->Ya t(strlit "r")node/\YdA t h hp live kinds/\(YkA track)t hdr/\ (forall k l,YeC s h hp live kinds k l ->YeC t h hp live kinds k l) /\ (forall a,a<>(node+n2w 160)%w ->a<>(node+n2w 168)%w ->memory t a=memory s a).
Proof.
intros Pool Tab Low In Kind N P L E;destruct(Ya5 _ _ _ _ E)as(u&A&Tail);destruct(Ya5 _ _ _ _ Tail)as(z&B&Save).
destruct((YcYr track)s u h hp live kinds hdr node 160(Var Local(strlit "vptr"))ptr Pool In Kind(or_introl eq_refl)Tab Low N P A)as(Pu&Tu&Lu&Bu&_&Mu).
assert(Nu:Ya u(strlit "node")node)by(unfold Ya;rewrite Lu;exact N).
assert(Vu:Ya u(strlit "vlen")len)by(unfold Ya;rewrite Lu;exact L).
destruct((YcYr track)u z h hp live kinds hdr node 168(Var Local(strlit "vlen"))len Pu In Kind(or_intror eq_refl)Tu Low Nu Vu B)as(Pz&Tz&Lz&Bz&_&Mz).
assert(Nz:Ya z(strlit "node")node)by(unfold Ya;rewrite Lz;exact Nu).
rewrite(YMR _ _ _ _ _ Nz Save);split;[reflexivity|split;[exact Pz|split;[exact Tz|split]]].
- intros k l H;exact(Bz k l(Bu k l H)).
- intros a X Y;change(memory z a=memory s a);rewrite Mz,Mu by assumption;reflexivity.
Qed.
End QaQv.
Module QaQw.
Import QaOO.
Import Base Classical.
Import words.
Import finite_map alist.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QU QbX QJ QaX.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QaN.
Import lemmas.
Import Quu QoR.
Import Parameters.
Import QoR QaQ Qr9 QyY.
Import Parameters.
Import Qr9 QoR QgX QaN QgM.
Import QaX QAT QbX QAr QRE QgV.
Import QaMR QaPm QaPn QaQv QaLh QaLf QaLg QyY Qa6I Quu QaMZ Qaj Qdb.
Theorem Yca1(track:bool) {F}(s t:state 64 F)h hp live kinds hdr node key len level ptr size:code s=Yi ->YdA s h hp live kinds ->(YkA track)s hdr ->w2n hdr<=w2n h ->live node ->kinds node=branch_block ->YeC s h hp live kinds key len ->Ya s(strlit "node")node ->Yk0 s key len level ptr size ->w2n level<=w2n len ->Ya s(strlit "go")(n2w 0) ->evaluate(Yb1T,s)=(None,t) ->YdA t h hp live kinds/\(YkA track)t hdr/\(forall k l,YeC s h hp live kinds k l ->YeC t h hp live kinds k l) /\Ya t(strlit "r")node/\ ((Ya t(strlit "go")(n2w 0) /\forall a,a<>(node+n2w 160)%w ->a<>(node+n2w 168)%w ->memory t a=memory s a) \/exists i,i<16/\let slot:=slot_address node i in let child:=theWord(memory s slot)in Ya t(strlit "go")(n2w 1) /\Ya t(strlit "next_slot")slot/\Ya t(strlit "next_node")child/\YfX live child/\memory t=memory s).
Proof.
intros C Pool Tab Low In Kind Buf N Keys Le Go E.
destruct Keys as(K&Len&Lv&P&V).
let p:=eval hnf in Yb1T in change(evaluate(p,s)=(None,t))in E.
pose proof(Yb1Y s _ _ level len Lv Len)as G;destruct(bool_decide(level=len))eqn:Side.
- rewrite(Yrw _ _ _ _ G)in E.
destruct((Yca0 track)s t h hp live kinds hdr node ptr size Pool Tab Low In Kind N P V E)as(R&Pt&T&Keep&Writes).
split;[exact Pt|split;[exact T|split;[exact Keep|split;[exact R|left;split;[unfold Ya;rewrite(Ybg(strlit "go")YcK7 eq_refl _ _ _ E I);exact Go|exact Writes]]]]].
- rewrite(Ynk _ _ _ _ G)in E;change(evaluate(YcK4,s)=(None,t))in E.
assert(Lt:w2n level<w2n len)by(destruct(N.eq_dec(w2n level)(w2n len))as[Eq|Ne];[assert(level=len)by(rewrite<-(n2w_w2n level),<-(n2w_w2n len),Eq;reflexivity);subst;assert(T:bool_decide(len=len)=true)by(apply bool_decide_spec;reflexivity);congruence|lia]).
pose proof Pool as(_&_&_&_&_&_&_&_&_&_&_&_&Graph&_).
destruct Buf as(([Empty|Slice] &_) &_);[subst len;change(w2n level<0)in Lt;lia|].
destruct(YcK6 s t kinds live node key len level(w2n hp)Graph In Kind N K Lv Slice Lt E)as(i&Small&R&Slot&Child&Valid&Mem).
pose proof(YgH no_reads(@Yh3 F)YcK4 eq_refl s t None C E)as Obs.
pose proof(evaluate_invariants _ _ _ _ E)as(D&_&BE&_);pose proof(f_equal snd Obs:globals t=globals s)as Gl.
destruct(YSo s t h hp live kinds Mem Gl D BE)as(Pt&Keep).
split;[exact(Pt Pool)|split;[apply((Y84 track)s t hdr hdr Tab(N.le_refl _));[rewrite Gl;reflexivity|exact D|intros;rewrite Mem;reflexivity]|split;[exact Keep|split;[exact R|right;exists i;exact(conj Small(conj(YcK8 s t E)(conj Slot(conj Child(conj Valid Mem)))))]]]].
Qed.
End QaQw.
Module QaQx.
Import QaOO.
Import Base Classical.
Import words.
Import finite_map alist.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qaf QG QN QT QU QbX QJ QaX.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QaZ QaC Qk6 QQ.
Import lemmas.
Import Quu QoR.
Import Parameters.
Import QoR QaQ Qr9 QyY.
Import Parameters.
Import Qr9 QoR QgX QaC QgM.
Import QaX QAT QbX QAr Q8T QRE QgM Qa6E QSg Quu QaP3 QaMZ QaQw QyY.
Theorem Yca2(track:bool) {F}(start s t:state 64 F)h hp live kinds node key len level ptr size hdr:mapped start ->reached QG.entry_call start Yqt s ->YdA s h hp live kinds ->live node ->kinds node=branch_block ->node<>n2w 0 ->Ya s(strlit "node")node ->YeC s h hp live kinds key len ->Yk0 s key len level ptr size ->w2n level<=w2n len ->Ya s(strlit "go")(n2w 0) ->w2n hdr<=w2n h ->(YkA track)s hdr ->evaluate(Yqt,s)=(None,t) ->YdA t h hp live kinds/\(YkA track)t hdr/\(forall k l,YeC s h hp live kinds k l ->YeC t h hp live kinds k l) /\Ya t(strlit "r")node/\ (Ya t(strlit "go")(n2w 0) \/exists i,i<16/\let slot:=slot_address node i in let child:=theWord(memory t slot)in Ya t(strlit "go")(n2w 1) /\Ya t(strlit "next_slot")slot/\Ya t(strlit "next_node")child/\YfX live child).
Proof.
intros M At Pool In Kind Nz N Buf(Ky&Ln&Le&V&VL)Bound Go Low Table E;pose proof Pool as(out&dst&sec&_&_&_&_&_&_&_&_&_&Graph&_);pose proof(proj1(Graph node In))as Tag;rewrite Kind in Tag;change(theWord(memory s node)=n2w 3)in Tag;pose proof(YN _ _(proj1 M)_ _ At)as C.
pose proof(branch_guard s _ node(n2w 0)N)as G;destruct(bool_decide(node=n2w 0))eqn:Eq;[apply bool_decide_spec in Eq;contradiction|].
let p:=eval hnf in Yqt in lazymatch p with If ?g ?yes ?no=>change(evaluate(If g yes no,s)=(None,t))in E;pose proof(reached_child _ _ _ _ _ _ At(branch_run g yes no s _ G))as AtK end.
rewrite(Ynk _ _ _ _ G)in E;destruct(YwI _ _ _ _ _ _ _ _ AtK E)as(val&z&Read&Inner&Run& ->).
assert(Cell:memory s(node+n2w 0)%w=Word(n2w 3)).
{ rewrite(proj1 WORD_ADD_0),<-Tag;destruct(memory s node);reflexivity. }
pose proof(YxK s node 0(n2w 3)val N Cell Read)as ->.
lazymatch type of Run with evaluate(_,?st)=_=>set(en:=st)in*end.
destruct(Ya5 _ _ _ _ Run)as(x&Reject&Rest).
assert(K:Ya en(strlit "k")(n2w 3))by reflexivity.
destruct(YcHD en x(n2w 3)C K Reject)as(_& ->).
pose proof(reached_child _ _ _ _ _ _ Inner(seq_right_run _ _ _ _ Reject))as AtSeq.
destruct(Ya5 _ _ _ _ Rest)as(u&W&Choice).
pose proof(reached_child _ _ _ _ _ _ AtSeq(seq_right_run _ _ _ _ W))as AtIf.
assert(Ne:Ya en(strlit "node")node)by(unfold en,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact N).
assert(Own:path_returned_root en h node)by(apply Y3Y;exists hp,live,kinds;exact(conj Pool(or_intror In))).
pose proof((YcX4 track)en u hdr h node C Own Nz Ne Low Table W)as Tu.
destruct(YcLz en u h hp live kinds node C Pool In Ne W)as(Post&Loc&KeepBuf).
assert(Nu:Ya u(strlit "node")node)by(unfold Ya;rewrite Loc;exact Ne).
assert(Ku:Ya u(strlit "k")(n2w 3))by(unfold Ya;rewrite Loc;exact K).
pose proof(branch_guard u _(n2w 3)(n2w 1)Ku)as T1;pose proof(branch_guard u _(n2w 3)(n2w 2)Ku)as T2.
rewrite(Ynk _ _ _ _ T1),(Ynk _ _ _ _ T2)in Choice.
assert(Args:Yk0 u key len level ptr size)by(unfold Yk0,Ya;rewrite Loc;unfold en;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;auto).
assert(Off:Ya u(strlit "go")(n2w 0))by(unfold Ya;rewrite Loc;exact Go).
assert(Cu:code u=Yi)by(rewrite(evaluate_code_invariant _ _ _ _ W);exact C).
destruct((Yca1 track)u z h hp live kinds hdr node key len level ptr size Cu Post Tu Low In Kind(KeepBuf _ _ Buf)Nu Args Bound Off Choice)as(Pz&Tz&Bz&R&Arm).
split;[exact Pz|split;[exact Tz|split;[intros k l H;exact(Bz k l(KeepBuf k l H))|split;[apply YcJ;[discriminate|exact R]|]]]].
destruct Arm as[(Done&_)|(i&Small&On&S&Ch&Valid&Mem)].
- left;apply YcJ;[discriminate|exact Done].
- right;exists i;split;[exact Small|];cbv zeta;change(memory(YcX s z(strlit "k")))with(memory z);rewrite Mem.
split;[apply YcJ;[discriminate|exact On]|split;[apply YcJ;[discriminate|exact S]|split;[apply YcJ;[discriminate|exact Ch]|exact Valid]]].
Qed.
End QaQx.
Module QaQy.
Import Base Classical.
Import words.
Import finite_map alist.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QU QbX QJ QaX.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QaZ QaN.
Import lemmas.
Import QoR.
Import Parameters.
Import QoR QaQ.
Import Parameters.
Import QoR QgX QaN QgM.
Import QaX QAT QbX QgM QaFj Qa6F QgX QdH Qaj Qdb QAr QaO QaFl.
Theorem Yca3 {F}(s t:state 64 F)root:code s=Yi ->Ya s(strlit "slot")(n2w 0) ->Ya s(strlit "r")root ->evaluate(YUl,s)=(None,t) ->Ya t(strlit "result")root/\memory t=memory s/\globals t=globals s/\ forall slot child,Ya s(strlit "next_slot")slot ->Ya s(strlit "next_node")child ->Ya t(strlit "slot")slot/\Ya t(strlit "node")child.
Proof.
intros C Zero R E;rewrite insertion_tail_shape in E;destruct(Ya5 _ _ _ _ E)as(u&Put&Rotate).
unfold Y02 in Put;pose proof(branch_guard s _(n2w 0)(n2w 0)Zero)as G;rewrite(Yrw _ _ _ _ G)in Put.
rewrite(YMR _ _ _ _ _ R Put)in Rotate.
lazymatch type of Rotate with evaluate(_,?st)=_=>set(en:=st)in*end.
pose proof(YgH no_reads(@Yh3 F)Y6w eq_refl en t None C Rotate)as Obs.
split;[unfold Ya;rewrite(Ybg(strlit "result")Y6w eq_refl _ _ _ Rotate I);reflexivity|split;[exact(f_equal fst Obs)|split;[exact(f_equal snd Obs)|]]].
intros slot child S N;apply(Ybuq en t slot child);[exact S|exact N|exact Rotate].
Qed.
End QaQy.
Module QaQz.
Import QaOO.
Import Base Classical.
Import words.
Import finite_map alist.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qaf QG QN QT QU QbX QJ QaX.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QaZ QaN QaC Qk6 QQ.
Import lemmas.
Import QoR.
Import Parameters.
Import QoR QaQ Qr9 QyY.
Import Parameters.
Import Qr9 QoR QaC QaN QgM.
Import QaX QAT QbX QgM Qa6E Qa6F Qns QdH QbC QaQx QaQy QaMZ QaMR QRE QAr QyY.
Theorem Yca4(track:bool) {F}(start s t:state 64 F)h hp live kinds hdr node key len level ptr size:mapped start ->reached QG.entry_call start Ydi s ->YdA s h hp live kinds ->live node ->kinds node=branch_block ->node<>n2w 0 ->Ya s(strlit "node")node ->Ya s(strlit "slot")(n2w 0) ->YeC s h hp live kinds key len ->Yk0 s key len level ptr size ->w2n level<=w2n len ->w2n hdr<=w2n h ->(YkA track)s hdr ->evaluate(Ydi,s)=(None,t) ->YdA t h hp live kinds/\(YkA track)t hdr/\YeC t h hp live kinds key len/\Ya t(strlit "result")node/\ (Ya t(strlit "go")(n2w 0) \/exists i,i<16/\let slot:=slot_address node i in let child:=theWord(memory t slot)in Ya t(strlit "go")(n2w 1) /\Ya t(strlit "slot")slot/\Ya t(strlit "node")child/\YfX live child).
Proof.
intros M At Pool In Kind Nz Node Slot Buf Keys Bound Low Table E.
do 4(let val:=fresh "value" in let fin:=fresh "after" in destruct(YwI _ _ _ _ _ _ _ _ At E)as(val&fin&_&Next&Inner& ->);clear E At;rename Inner into E;rename Next into At).
destruct(Ya5 _ _ _ _ E)as(mid&Reset&Rest);destruct(Ya5 _ _ _ _ Rest)as(z&Choice&Tail).
pose proof(reached_child _ _ _ _ _ _ At(seq_right_run _ _ _ _ Reset))as SeqSite.
pose proof(reached_child _ _ _ _ _ _ SeqSite(seq_left_run _ _ _))as Site.
destruct(Yc5 _ _ _ _ Reset)as(v& [= <-] & ->).
lazymatch type of Choice with evaluate(_,?entry)=_=>set(en:=entry)in*end.
assert(Nd:Ya en(strlit "node")node)by(unfold en,Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;exact Node).
assert(Args:Yk0 en key len level ptr size)by(unfold en,Yk0,Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;exact Keys).
destruct((Yca2 track)start en z h hp live kinds node key len level ptr size hdr M Site Pool In Kind Nz Nd Buf Args Bound eq_refl Low Table Choice)as(Pz&Tz&Bz&R&Action).
assert(Zero:Ya z(strlit "slot")(n2w 0)).
{ unfold Ya;rewrite(Ybg(strlit "slot")Yqt eq_refl _ _ _ Choice I);unfold en;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;exact Slot. }
assert(C:code z=Yi)by(rewrite(evaluate_code_invariant _ _ _ _ Choice);exact(YN _ _(proj1 M)_ _ Site)).
lazymatch type of Tail with evaluate(_,_)=(None,?last)=>set(fin:=last)in*end.
destruct(Yca3 z fin node C Zero R Tail)as(Res&Mem&Gl&Select).
pose proof(evaluate_invariants _ _ _ _ Tail)as(D&_&BE&_);destruct(YSo z fin h hp live kinds Mem Gl D BE)as(Pf&Bf).
split;[exact(Pf Pz)|split;[apply((Y84 track)z fin hdr hdr Tz(N.le_refl _));[rewrite Gl;reflexivity|exact D|intros;rewrite Mem;reflexivity]|split;[exact(Bf _ _(Bz _ _ Buf))|split;[repeat(apply YcJ;[discriminate|]);exact Res|]]]].
assert(Go:forall w,Ya z(strlit "go")w ->Ya fin(strlit "go")w)by(intros w H;unfold Ya;rewrite(Ybg(strlit "go")YUl eq_refl _ _ _ Tail I);exact H).
destruct Action as[Done|(i&Small&On&S&Ch&Valid)].
- left;repeat(apply YcJ;[discriminate|]);exact(Go _ Done).
- destruct(Select _ _ S Ch)as(Sf&Cf);right;exists i;split;[exact Small|];cbv zeta.
change(memory _)with(memory fin);rewrite Mem;split;[repeat(apply YcJ;[discriminate|]);exact(Go _ On)|split;[repeat(apply YcJ;[discriminate|]);exact Sf|split;[repeat(apply YcJ;[discriminate|]);exact Cf|exact Valid]]].
Qed.
Definition Yca5 {F} := @Yca4 true F.
End QaQz.
Module QaR0.
Import QaOO.
Import Base Classical.
Import words.
Import finite_map alist.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QU QbX QJ QaX.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import lemmas.
Import QoR.
Import Parameters.
Import QoR QaQ Qr9 QyY Qaa.
Import Parameters.
Import Qr9 QoR QgX QaK QgM.
Import QaX QAT QaO QbX QAr QRE QgV.
Import QaPm QaPn QyY QaQc QaMK QaFj.
Definition YZ8(live:word 64->Prop)(kinds:word 64->trie_block_kind)(slot:word 64):=exists parent,live parent/\((kinds parent=extension_block/\slot=(parent+n2w 48)%w) \/ (kinds parent=branch_block/\exists i,i<16/\slot=slot_address parent i)).
Theorem Yca6(track:bool) {F}(s t:state 64 F)h hp live kinds hdr slot r:YdA s h hp live kinds ->(YkA track)s hdr ->w2n hdr<=w2n h ->YZ8 live kinds slot ->YfX live r ->Ya s(strlit "slot")slot ->Ya s(strlit "r")r ->evaluate(Y02,s)=(None,t) ->YdA t h hp live kinds/\(YkA track)t hdr/\(forall k l,YeC s h hp live kinds k l ->YeC t h hp live kinds k l) /\ locals t=locals s/\globals t=globals s/\memory t slot=panSem.Word r/\(forall a,a<>slot ->memory t a=memory s a).
Proof.
intros P T Low(node&In&Slot)V S R E.
pose proof P as(_&_&_&_&_&_&_&_&_&Above&_&Blocks&_);pose proof(proj1 Blocks node In)as Fit;pose proof(Above node In)as Lo.
assert(Range:w2n node<w2n slot/\w2n slot<w2n hp).
{ destruct Slot as[(K& ->)|(K&i&Small& ->)];rewrite K in Fit;cbn[Yc6]in Fit;unfold slot_address;rewrite Yq by(pose proof(w2n_lt hp);lia);lia. }
unfold Y02 in E;pose proof(branch_guard s _ slot(n2w 0)S)as G;destruct(bool_decide(slot=n2w 0))eqn:Z;[apply bool_decide_spec in Z;subst slot;change(w2n node<0/\0<w2n hp)in Range;lia|].
rewrite(Ynk _ _ _ _ G)in E.
destruct(YbT s t(Var Local(strlit "slot"))(Var Local(strlit "r"))slot r S R E)as(_&Cell&Away);destruct(Ybr _ _ _ _ E)as(L&Gl).
assert(Kept:YdA t h hp live kinds/\forall k l,YeC s h hp live kinds k l ->YeC t h hp live kinds k l).
{ destruct Slot as[(Kind& ->)|(Kind&i&Small& ->)].
- destruct((YcZe track)s t h hp live kinds hdr node r(Var Local(strlit "slot"))(Var Local(strlit "r"))P In Kind V T Low S R E)as(Pt&_&Buf&_);auto.
- exact(YcLQ s t h hp live kinds node i r(Var Local(strlit "slot"))(Var Local(strlit "r"))P In Kind Small V S R E). }
destruct Kept as(Pt&Buf);split;[exact Pt|split;[apply((Y84 track)s t hdr hdr T(N.le_refl _));[rewrite Gl;reflexivity|exact(proj1(evaluate_invariants _ _ _ _ E))|intros a _ H;apply Away;intros ->;lia]|exact(conj Buf(conj L(conj Gl(conj Cell Away))))]].
Qed.
End QaR0.
Module QaR1.
Import Base Classical.
Import words.
Import finite_map alist.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qaf QG QN QT QU QbX QJ QaX QbN QPA.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QvA QaL8.
Definition Yca7:=[binding_tail;declaration_tail;seq_first;conditional_no].
Example insert_arm_origin:unique_route Yca7(YcF9(strlit "_mpt_insert_node"))setter_body Ys5.
Proof. vm_compute;repeat split;reflexivity. Qed.
Theorem Yca8 {F}(start s:state 64 F):code start=Yi ->(forall st,reached QG.entry_call start setter_body st ->YcFB st) ->reached QG.entry_call start Ys5 s ->YcFC s.
Proof.
intros C Input At.
destruct(YeX _ _ _ _ _ _ insert_arm_origin C At)as(st&Site&Path).
destruct(Input st Site)as(hp&n&Hp&Lim&K&Fit).
pose proof(YN _ _ C _ _ Site)as Cs.
destruct Path as(p1&st1& [= <-] &Bind&p2&st2& [= <-] &Decl&p3&st3& [= <-] &SeqEdge&p4&st4& [= <-] &Cond&_& <-).
destruct(Ymq _ _ _ _ _ _ _ _ _ _ insert_arm_origin Cs Bind)as(pc&ls&rt&val&z& (vs&Args&Look&Tick) &Exec& ->).
cbn[OPT_MMAP eval]in Args;rewrite K in Args.
destruct(FLOOKUP(locals st)(strlit "m"))as[m|];[|discriminate Args].
destruct(FLOOKUP(locals st)(strlit "key"))as[k|];[|discriminate Args].
injection Args as<-.
assert(D:FLOOKUP Yi(strlit "mpt_nibble_key")=Some([(strlit "m",One);(strlit "key",One);(strlit "klen",One)],(Yh guestFn_mpt_nibble_key,Comb[One;One])))by(vm_compute;reflexivity).
unfold lookup_code in Look;rewrite Cs,D in Look;destruct(_&&_)%bool in Look;[injection Look as<- <- <-|discriminate Look].
lazymatch type of Exec with evaluate(_,?en)=_=>set(entry:=en)in*end.
assert(En:Ya entry(strlit "klen")n)by(unfold entry,Ya;cbn[set_locals locals];rewrite !FLOOKUP_FUPDATE_LIST;reflexivity).
destruct(YcEh entry z hp n val Cs Hp Lim En Fit Exec)as(mode&_&Eq&_).
destruct Eq as(-> &_&Cap&Slice).
inversion Decl;subst;inversion SeqEdge;subst;inversion Cond;subst.
all:try match goal with H: (if ?b then _ else _)=_|- _=>destruct b in H;[discriminate H|]end.
all:eexists;eexists;eexists;split;[cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;reflexivity|exact(conj Slice Cap)].
Qed.
End QaR1.
Module QaR2.
Import Base Classical.
Import words.
Import finite_map alist.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qaf QG QN QT QU QbX QJ QaX.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QQ.
Import lemmas.
Import QoR Qpt.
Import Parameters.
Import QoR QNL Qpt QMe QaQ.
Import Parameters.
Import Qpt QoR QgM.
Import QaX QAT QbX QgM QdH QaL8 QaR1 QNL QMe Qpt.
Definition Yca9(p:prog 64):=match p with Dec a _ _(Dec b _ _(Dec c _ _(Seq(While _ _)_)))=>bool_decide(a=strlit "result") &&bool_decide(b=strlit "slot") &&bool_decide(c=strlit "go")|_=>false end.
Example insert_body_single_call:YcFE Yca9(strlit "_mpt_insert_node")Ys5.
Proof. vm_compute;repeat split;reflexivity. Qed.
Definition YcaA:=match Ys5 with panLang.Call _ _ es=>es|_=>[]end.
Theorem YcaB {F}(start s:state 64 F):mapped start ->base_addr start=n2w sourceBase ->reached QG.entry_call start(Yh guestFn__mpt_insert_node)s ->YcFL s/\exists ptr len,Ya s(strlit "vptr")ptr/\Ya s(strlit "vlen")len.
Proof.
intros M B At;pose proof(proj1 M)as C.
destruct(YcFF _ _ _(Yh guestFn__mpt_insert_node)start s insert_body_single_call eq_refl C At)as(st&args&ls&rt&Site& (_&A) & (vs&Args&Look&Tick) & ->).
change(YcaA=args)in A;subst args.
destruct(Yca8 start st C(fun u=>YcFV start u M B)Site)as(key&len&floor&Pair&Slice&Cap).
change(OPT_MMAP(eval st)[Var Local(strlit "root");RField 0(Var Local(strlit "nk"));RField 1(Var Local(strlit "nk"));panLang.Const(n2w 0);Var Local(strlit "vptr");Var Local(strlit "vlen")]=Some vs)in Args;cbn[OPT_MMAP eval]in Args.
rewrite Pair in Args;destruct(FLOOKUP(locals st)(strlit "root"))as[root|],(FLOOKUP(locals st)(strlit "vptr"))as[v|],(FLOOKUP(locals st)(strlit "vlen"))as[n|];try discriminate Args;injection Args as<-.
assert(D:FLOOKUP Yi(strlit "_mpt_insert_node")=Some(List.map(fun k=>(strlit k,One))["node";"key";"klen";"level";"vptr";"vlen"],(Yh guestFn__mpt_insert_node,One)))by(vm_compute;reflexivity).
unfold lookup_code in Look;rewrite(YN _ _ C _ _ Site),D in Look;destruct(_&&_)%bool eqn:Sh in Look;[injection Look as<- <-|discriminate Look].
apply Bool.andb_true_iff in Sh as[_ Types];apply bool_decide_spec in Types;cbn[List.map]in Types.
repeat match goal with H:list.LIST_REL _(_::_)_|- _=>inversion H;subst;clear H|H:list.LIST_REL _[]_|- _=>inversion H;subst;clear H end.
repeat match goal with H:snd _=shape_of _|- _=>cbn[snd]in H end.
assert(V:exists w,v=ValWord w)by(apply YfI;congruence).
assert(N:exists w,n=ValWord w)by(apply YfI;congruence).
destruct V as(p& ->);destruct N as(l& ->);split.
- exists key,len,floor;unfold Ya;cbn[set_locals locals list.ZIP list.MAP List.map];rewrite !FLOOKUP_FUPDATE_LIST;auto.
- exists p,l;unfold Ya;cbn[set_locals locals list.ZIP list.MAP List.map];rewrite !FLOOKUP_FUPDATE_LIST;auto.
Qed.
End QaR2.
Module QaR3.
Import Base Classical.
Import words.
Import finite_map alist.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QG QN QT QU QbX QJ QaX QIh Qad.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QaN.
Import lemmas.
Import QoR Qjb.
Import Parameters.
Import QoR QcT QaW Qdk QaQ.
Import Parameters.
Import QoR QaN QgM.
Import QaX QAT QcT QaW QbX Qdk QoM QaN Qa6Q Qns QaFq QaFp QaKi.
Definition YcaC(p:prog 64):=match p with While _(Dec r _ _(Dec n _ _(Dec k _ _ _)))=>bool_decide(r=strlit "r") &&bool_decide(n=strlit "next_node") &&bool_decide(k=strlit "next_slot")|_=>false end.
Definition YcaD(p:prog 64):=match p with Seq a _=>YcaC a|_=>false end.
Example insert_loop_sites:YBi YcaC(YjT YcaC)Ymx/\ Ye1(YjT YcaC)QG.entry_call=[Yb29;While Yd1 Ydi] /\ unique_route[declaration_tail;declaration_tail;declaration_tail]YcaD(Yh guestFn__mpt_insert_node)Yb29.
Proof. vm_compute;repeat split;reflexivity. Qed.
Definition YcaE {F}(s:state 64 F):=exists key len floor ptr size,Ybv6 s/\Ya s(strlit "key")key/\Ya s(strlit "klen")len/\Ya s(strlit "vptr")ptr/\ Ya s(strlit "vlen")size/\YzV s key len floor/\floor<=w2n Yy.
Lemma YcaF {F}(s t:state 64 F):code s=Yi ->YcaE s ->evaluate(Ydi,s)=(None,t) ->inactive(strlit "go")t \/YcaE t.
Proof.
intros C(key&len&floor&ptr&size&Cur&K&L&P&V&Slice&Cap)E.
destruct(YbvG s t C Cur E)as[Off|(Next&n&slot&N&S&Change)];[left;exact Off|].
right;exists key,len,floor,ptr,size;split;[exact Next|].
assert(Keep:forall k w,framed k Ydi=true ->Ya s k w ->Ya t k w).
{ intros k w Fm Old;unfold Ya;rewrite(Ybg k Ydi Fm s t None E I);exact Old. }
split;[exact(Keep(strlit "key")_ eq_refl K)|split;[exact(Keep(strlit "klen")_ eq_refl L)|split;[exact(Keep(strlit "vptr")_ eq_refl P)|split;[exact(Keep(strlit "vlen")_ eq_refl V)|split;[|exact Cap]]]]].
apply(YcGd s t _ _ key len floor E);[intro a;rewrite Change;destruct(bool_decide _);auto|exact Slice].
Qed.
End QaR3.
Module QaR4.
Import Base Classical.
Import words.
Import finite_map alist.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qaf QG QN QT QU QbX QJ QaX.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QQ.
Import lemmas.
Import QoR.
Import Parameters.
Import QoR QNL QaQ.
Import Parameters.
Import QoR QgM.
Import QaX QAT QbX QgM QdH QNL QaR2.
Lemma YcaG {F}(start s:state 64 F):mapped start ->reached QG.entry_call start(Yh guestFn__mpt_insert_node)s ->exists node,Ya s(strlit "node")node.
Proof.
intros M At;pose proof(proj1 M)as C;destruct(YcFF _ _ _(Yh guestFn__mpt_insert_node)start s insert_body_single_call eq_refl C At)as(st&args&ls&rt&Site&_& (vs&Args&Look&_) & ->).
assert(D:FLOOKUP Yi(strlit "_mpt_insert_node")=Some(List.map(fun k=>(strlit k,One))["node";"key";"klen";"level";"vptr";"vlen"],(Yh guestFn__mpt_insert_node,One)))by(vm_compute;reflexivity).
unfold lookup_code in Look;rewrite(YN _ _ C _ _ Site),D in Look;destruct(_&&_)%bool eqn:Sh in Look;[injection Look as<- <-|discriminate Look].
apply Bool.andb_true_iff in Sh as[_ Types];apply bool_decide_spec in Types;cbn[List.map]in Types.
repeat match goal with H:list.LIST_REL _(_::_)_|- _=>inversion H;subst;clear H|H:list.LIST_REL _[]_|- _=>inversion H;subst;clear H end.
repeat match goal with H:snd _=shape_of _|- _=>cbn[snd]in H end.
repeat match goal with H:One=shape_of ?v|- _=>let w:=fresh "word" in destruct(YfI v(eq_sym H))as(w& ->);clear H end.
unfold Ya;cbn[set_locals locals list.ZIP list.MAP List.map];rewrite FLOOKUP_FUPDATE_LIST;eexists;reflexivity.
Qed.
End QaR4.
Module QaR5.
Import Base Classical.
Import words.
Import finite_map alist.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qaf QG QN QT QU QbX QJ QaX.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QQ.
Import lemmas.
Import Qlv QoR Qjb.
Import Parameters.
Import QoR QcT QaW QaI Qlv QaQ.
Import Parameters.
Import QoR QgM.
Import QaX QAT Qlv QcT QaW QbX QoM Qa6Q Qns QaR3 QaR4 QaR2.
Lemma YcaH {F}(start s:state 64 F):mapped start ->base_addr start=n2w sourceBase ->reached QG.entry_call start Yb29 s ->YcaE s.
Proof.
intros M B At;destruct insert_loop_sites as(_&_&Route).
destruct(YeX _ _ _ _ _ _ Route(proj1 M)At)as(entry&Site&p1&x& [= <-] &D1&p2&y& [= <-] &D2&p3&z& [= <-] &D3&_& <-).
destruct(YcaB start entry M B Site)as((key&len&floor&K&L&Lv&Slice&Cap) &ptr&size&P&V).
destruct(YcaG start entry M Site)as(node&Nd).
inversion D1;subst;inversion D2;subst;inversion D3;subst.
repeat match goal with H:eval _(panLang.Const _)=Some _|- _=>injection H as<- end.
exists key,len,floor,ptr,size;split.
- left;exists(n2w 0),node;unfold Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;split;[reflexivity|split;[exact Nd|contradiction]].
- unfold Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;exact(conj K(conj L(conj P(conj V(conj Slice Cap))))).
Qed.
Theorem YcaI {F}(start s:state 64 F):mapped start ->base_addr start=n2w sourceBase ->reached QG.entry_call start(While Yd1 Ydi)s ->inactive(strlit "go")s \/YcaE s.
Proof.
intros M B Site;remember(clock start-clock s)as fuel eqn:Time;revert s Site Time.
induction fuel as[n IH]using(well_founded_induction N.lt_wf_0);intros s Site ->.
destruct insert_loop_sites as((D&P) &Sites&Route).
destruct(Ygm _ _ _ D P QG.entry_call start s(While Yd1 Ydi) (proj1 M)eq_refl eq_refl Site eq_refl)as(p&before&At&Edge& [Marked|(f&args&ls&rt&Bad&_)]);[|discriminate Bad].
pose proof(Yc7 _ _ _ _ _(proj1 M)At Marked)as Member;rewrite Sites in Member.
destruct Member as[<-|[<-|[]]].
- assert(Same:s=before)by(inversion Edge;subst;reflexivity);subst s;right;exact(YcaH start before M B At).
- inversion Edge;subst.
assert(Run:evaluate(Ydi,dec_clock before)=(None,s)).
{ destruct H6 as[->| ->];[exact H4|exact(False_rect _(YD6 Ydi eq_refl _ _ H4))]. }
pose proof(evaluate_clock _ _ _ _ Run)as Drop;change(clock s<=clock before-1)in Drop.
pose proof(Yas _ _ _ _ At)as Clock.
destruct(IH(clock start-clock before)ltac:(lia)before At eq_refl)as[Off|Input].
+exfalso;assert(Z:eval before Yd1=Some(ValWord(n2w 0)))by(unfold inactive,Ya in Off;cbn[Yd1 Yvt eval];rewrite Off;reflexivity).
match goal with G:eval before _=Some(ValWord _) |- _=>rewrite Z in G;injection G as<-;contradiction end.
+exact(YcaF(dec_clock before)s(YN _ _(proj1 M)_ _ At)Input Run).
Qed.
End QaR5.
Module QaR6.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map alist.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import asm.
Import Qa6D Qns QoO QaM QaN QaC QJ Qf6 QYC QcQ QU QoM QN.
Open Scope N_scope.
Import Ast.
Import QT QaN Qa3C.
Import list.
Import Qa6E Qa6H Qa6F QgX.
Local Opaque evaluate Yi.
Import Qa6I QaP Qbg Qa6J Quu Qa6K Qa6N Qaf.
Definition YcaJ {F} (s:state 64 F):=inactive(strlit "go")s \/Yp6 s "next_level"<=Yp6 s "level".
Lemma YcaK {F} (s t:state 64 F):YCO cursor_keys s t ->YcaJ s ->YcaJ t.
Proof.
intros Keep[Off|Less];[left;unfold inactive,Ya in*;rewrite Keep;[exact Off|cbn;tauto]|right].
rewrite(remaining_frame s t "next_level"),(remaining_frame s t "level");try exact Less;apply Keep;cbn;tauto.
Qed.
Lemma YcaL(length level step:word 64):w2n step<=w2n(length-level)%w ->w2n(length-(level+step) )%w<=w2n(length-level)%w.
Proof. intros Bound;rewrite WORD_SUB_PLUS,word_sub_w2n by(rewrite WORD_LS;exact Bound);lia. Qed.
Lemma YcaM {F} d(s t:state 64 F)level length step:Ya s(strlit "level")level ->Ya s(strlit "klen")length ->eval s d=Some(ValWord step) ->w2n step<=w2n(length-level)%w ->evaluate(Yb1D d,s)=(None,t) ->YcaJ t.
Proof.
intros L K D B E;destruct(Ypv _ _ _ _ E)as(u&A&Tail).
assert(V:eval s(Op Add[Var Local(strlit "level");d])=Some(ValWord(level+step)%w)).
{ cbn[eval extra.OPT_MMAP];rewrite L,D;change(Some(ValWord(level+(step+n2w 0))%w)=Some(ValWord(level+step)%w));rewrite(proj1 WORD_ADD_0);reflexivity. }
rewrite evaluate_eqn in A;cbn[evaluate_body]in A;rewrite V in A;destruct(is_valid_value _ _ _ _)in A;[injection A as<-|discriminate].
rewrite evaluate_eqn in Tail;cbn[evaluate_body eval]in Tail;destruct(is_valid_value _ _ _ _)in Tail;[injection Tail as<-|discriminate].
right;unfold Yp6,YMh,YvP;cbn[set_kvar set_var set_locals locals];rewrite !FLOOKUP_UPDATE,L,K;change(w2n(n2w(w2n length)-(level+step) )%w<=w2n(n2w(w2n length)-level)%w);rewrite n2w_w2n;apply YcaL;exact B.
Qed.
Lemma YcaN {F} p(s t:state 64 F):forallb(fun k=>framed k p)cursor_keys=true ->evaluate(p,s)=(None,t) ->YcaJ s ->YcaJ t.
Proof.
intros C E;apply YcaK;intros k H;apply forallb_forall with(x:=k)in C;[exact(Ybg k p C s t None E I)|exact H].
Qed.
Lemma YcaO {F} k(s t:state 64 F):Yb1A cursor_keys k=true ->YcaJ t ->YcaJ(YcX s t k).
Proof.
intros Good;apply YcaK;intros key H;apply Yb18;intros ->.
unfold Yb1A in Good;apply Bool.negb_true_iff in Good.
assert(existsb(fun x=>bool_decide(x=key))cursor_keys=true)by(apply existsb_exists;exists key;split;[exact H|apply bool_decide_spec;reflexivity]);congruence.
Qed.
Lemma YcaP {F} a b c d(s t:state 64 F)level length step:framed(strlit "level")(Seq a(Seq b c))=true ->framed(strlit "klen")(Seq a(Seq b c))=true -> (forall u:state 64 F,(forall k,framed k(Seq a(Seq b c))=true ->FLOOKUP(locals u)k=FLOOKUP(locals s)k) ->eval u d=Some(ValWord step)) ->Ya s(strlit "level")level ->Ya s(strlit "klen")length ->w2n step<=w2n(length-level)%w ->evaluate(Seq a(Seq b(Seq c(Yb1D d))),s)=(None,t) ->YcaJ t.
Proof.
intros Fr Fk Delta Lv Kl B E;destruct(Ypv _ _ _ _ E)as(u&A&T).
destruct(Ypv _ _ _ _ T)as(v&B1&Rest);destruct(Ypv _ _ _ _ Rest)as(z&C&Run).
assert(Keep:forall k,framed k(Seq a(Seq b c))=true ->FLOOKUP(locals z)k=FLOOKUP(locals s)k).
{ intros k H;cbn[framed]in H;apply Bool.andb_true_iff in H as[Fa H];apply Bool.andb_true_iff in H as[Fb Fc].
rewrite(Ybg k c Fc v z None C I),(Ybg k b Fb u v None B1 I);exact(Ybg k a Fa s u None A I). }
apply(YcaM d z t level length step);[unfold Ya;rewrite(Keep _ Fr);exact Lv|unfold Ya;rewrite(Keep _ Fk);exact Kl|exact(Delta z Keep)|exact B|exact Run].
Qed.
Lemma YcaQ {F} (s t:state 64 F)level length step:Ya s(strlit "level")level ->Ya s(strlit "klen")length ->Ya s(strlit "pl")step ->w2n step<=w2n(length-level)%w ->evaluate(Yb1U,s)=(None,t) ->YcaJ t.
Proof.
intros L K P B E;eapply YcaP in E;[exact E|reflexivity|reflexivity| |exact L|exact K|exact B].
intros u Keep;cbn[eval];rewrite(Keep(strlit "pl")eq_refl);exact P.
Qed.
Theorem YcaR {F} (s t:state 64 F):evaluate(Yb1T,s)=(None,t) ->YcaJ s ->YcaJ t.
Proof.
intros E Old;let p:=eval hnf in Yb1T in change(evaluate(p,s)=(None,t))in E.
pose proof E as Test;rewrite evaluate_eqn in Test;cbn[evaluate_body eval]in Test.
destruct(FLOOKUP(locals s)(strlit "level"))as[[[level]| | ]|]eqn:L;try discriminate Test;destruct(FLOOKUP(locals s)(strlit "klen"))as[[[len]| | ]|]eqn:K;try discriminate Test.
pose proof(Yb1Y s _ _ level len L K)as Guard;destruct(bool_decide(level=len))eqn:Eq.
- rewrite(Yrw _ _ _ _ Guard)in E;eapply YcaN;[|exact E|exact Old];reflexivity.
- rewrite(Ynk _ _ _ _ Guard)in E;destruct(Yd3 _ _ _ _ _ _ E)as(idx&done0&Read&Body& ->).
apply YcaO;[reflexivity|].
eapply YcaP in Body;[exact Body|reflexivity|reflexivity|intros;reflexivity|apply Yat;[discriminate|exact L]|apply Yat;[discriminate|exact K]|].
change(1<=w2n(len-level)%w);apply Yb1h;intro Same;apply Bool.not_true_iff_false in Eq;apply Eq,bool_decide_spec;exact Same.
Qed.
Theorem YcaS {F} (s t:state 64 F):code s=Yi ->evaluate(Yb1S,s)=(None,t) ->YcaJ s ->YcaJ t.
Proof.
intros Code E Pending.
destruct(Yd3 _ _ _ _ _ _ E)as(x&u&Read&B& ->).
destruct(Yb1u s 32 x Read)as(node&seg&Node&Seg& ->).
set(a:=set_var(strlit "seg")(ValWord seg)s)in*.
assert(Na:Ya a(strlit "node")node)by(unfold a,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact Node).
destruct(Yd3 _ _ _ _ _ _ B)as(y&v&Read2&Call& ->).
destruct(memory s(node+n2w 40)%w)as[sl]eqn:Len;rewrite(YxK a node 40 sl y Na Len Read2)in Call.
set(b:=set_var(strlit "sl")(ValWord sl)a)in*.
pose proof(YHU _ _ _ _ _ b v Call)as Clock.
destruct(Yhn _ _ _ _ _ _ _ Call)as(vs&pc&ls&rt&val&z&done0&Args&Look&Run&Tail& ->).
assert(S:Ya b(strlit "seg")seg)by(unfold b,a,Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;reflexivity).
assert(L:Ya b(strlit "sl")sl)by apply YaS.
destruct(Yb1v b vs seg sl S L Args)as(key&level&klen&K&Lv&Kl).
assert(Site:QJ.entry_call b(strlit "common_prefix_length")Yb1P pc ls rt)by(exists vs;auto).
destruct(Yb1Q b z pc ls rt val seg sl key level klen Code S L K Lv Kl Site Run)as(w& -> &_&Bound).
set(after:=set_var(strlit "pl")(ValWord w)(set_locals(locals b)z))in*.
assert(Has:Ya after(strlit "pl")w/\ Ya after(strlit "sl")sl/\ Ya after(strlit "level")level).
{ unfold after,Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;auto. }
destruct Has as(Pl&Sl&Current).
assert(Length:Ya after(strlit "klen")klen)by(unfold after,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact Kl).
apply YcaO;[reflexivity|apply YcaO;[reflexivity|apply YcaO;[reflexivity|]]].
pose proof(Yb1Y after _ _ w sl Pl Sl)as Guard;destruct(bool_decide(w=sl))eqn:Eq.
- apply bool_decide_spec in Eq;subst w;rewrite(Yrw _ _ _ _ Guard)in Tail.
exact(YcaQ after done0 level klen sl Current Length Pl Bound Tail).
- rewrite(Ynk _ _ _ _ Guard)in Tail;eapply YcaN;[|exact Tail|];[reflexivity|].
apply(YcaK s);[|exact Pending]. intros k H;change(List.In k[strlit "go";strlit "level";strlit "next_level";strlit "klen"])in H.
destruct H as[<-|[<-|[<-|[<-|[]]]]];unfold after,b,a;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;reflexivity.
Qed.
Section Remaining.
Context {F:Type} (root:prog 64) (start:state 64 F).
Definition YcaT p:=forall s t,reached root start p s ->evaluate(p,s)=(None,t) ->YcaJ s ->YcaJ t.
Lemma YcaU p:forallb(fun k=>framed k p)cursor_keys=true ->YcaT p.
Proof. intros C s t _;exact(YcaN p s t C). Qed.
Lemma YcaV a b:YcaT a ->YcaT b ->YcaT(Seq a b).
Proof.
intros Left Right s t Site E Pre;destruct(Ypv _ _ _ _ E)as(u&A&B).
eapply(Right u t);[eapply reached_child;[exact Site|eapply seq_right_run;exact A]|exact B|].
eapply(Left s u);[eapply reached_child;[exact Site|constructor]|exact A|exact Pre].
Qed.
Lemma YcaW g a b:YcaT a ->YcaT b ->YcaT(If g a b).
Proof.
intros Left Right s t Site E Pre;rewrite evaluate_eqn in E;cbn[evaluate_body]in E.
destruct(eval s g)as[[[w]| | ]|]eqn:G;try discriminate E.
pose proof(reached_child _ _ _ _ _ _ Site(branch_run g a b s w G))as Child.
destruct(negb _)in*;[exact(Left s t Child E Pre)|exact(Right s t Child E Pre)].
Qed.
Lemma YcaX k sh e p:Yb1A cursor_keys k=true ->YcaT p ->YcaT(Dec k sh e p).
Proof.
intros Good Body s t Site E Pre;rewrite evaluate_eqn in E;cbn[evaluate_body]in E.
destruct(eval s e)as[v|]eqn:Val;[|discriminate];destruct(bool_decide _)eqn:Sh;[apply bool_decide_spec in Sh|discriminate].
destruct(evaluate(p,_))as[r z]eqn:Run;injection E as -> <-.
apply(YcaO k s z Good);eapply Body;[eapply reached_child;[exact Site|apply(dec_run k sh e p s v Val Sh)]|exact Run|].
apply(YcaK s);[exact(unshadowed cursor_keys k s s v(proj1(Bool.negb_true_iff _)Good))|exact Pre].
Qed.
Theorem YcaY:code start=Yi ->YcaT Yqt.
Proof.
intros C;assert(X:YcaT Yb1S)by(intros s t Here;exact(YcaS s t(YN _ _ C _ _ Here))).
assert(Y:YcaT Yb1T)by(intros s t _;exact(YcaR s t)).
apply YcaW;[apply YcaU;reflexivity|apply YcaX;[reflexivity|]].
apply YcaV;[apply YcaU;reflexivity|apply YcaV;[apply YcaU;reflexivity|]].
apply YcaW;[apply YcaU;reflexivity|apply YcaW;assumption].
Qed.
End Remaining.
Lemma YcaZ {F} (s t:state 64 F):YcaJ s ->evaluate(Yb1H,s)=(None,t) ->inactive(strlit "go")t \/Yp6 t "level"<=Yp6 s "level".
Proof.
intros P E;rewrite evaluate_eqn in E;cbn[Yb1H evaluate_body eval]in E.
destruct(FLOOKUP(locals s)(strlit "next_level"))as[v|]eqn:V;[|discriminate].
destruct(is_valid_value _ _ _ _)in E;[injection E as<-|discriminate].
destruct P as[H|H];[left;unfold inactive,Ya in*|right;unfold Yp6,YMh,YvP in*;rewrite V in H];cbn[set_kvar set_var set_locals locals];rewrite !FLOOKUP_UPDATE;assumption.
Qed.
Lemma Ycaa {F} (s t:state 64 F):YcaJ s ->evaluate(YUl,s)=(None,t) ->inactive(strlit "go")t \/Yp6 t "level"<=Yp6 s "level".
Proof.
intros P E;destruct(Ypv _ _ _ _ E)as(u&A&T).
destruct(Ypv _ _ _ _ T)as(v&B&T');destruct(Ypv _ _ _ _ T')as(z&C&End).
assert(Keep:YCO cursor_keys s z).
{ intros k H;change(List.In k[strlit "go";strlit "level";strlit "next_level";strlit "klen"])in H.
destruct H as[<-|[<-|[<-|[<-|[]]]]];repeat match goal with|Run:evaluate(?q,?st)=(None,?u)|- FLOOKUP(locals ?u)?key=_=>rewrite(Ybg key q ltac:(reflexivity)st u None Run I)end;reflexivity. }
destruct(YcaZ z t(YcaK _ _ Keep P)End)as[H|H];[left;exact H|right].
rewrite(remaining_frame s z "level")in H;try exact H;apply Keep;cbn;tauto.
Qed.
Definition Ycab {F} root(start:state 64 F)p:=forall s t,reached root start p s ->evaluate(p,s)=(None,t) ->inactive(strlit "go")t \/Yp6 t "level"<=Yp6 s "level".
Lemma Ycac {F} root(start:state 64 F)key sh e p:key<>strlit "go" ->key<>strlit "level" ->key<>strlit "klen" ->Ycab root start p ->Ycab root start(Dec key sh e p).
Proof.
intros G L K Body s t Site E;rewrite evaluate_eqn in E;cbn[evaluate_body]in E.
destruct(eval s e)as[v|]eqn:Val;[|discriminate];destruct(bool_decide _)eqn:Shape;[apply bool_decide_spec in Shape|discriminate].
destruct(evaluate(p,_))as[r z]eqn:T;injection E as -> <-.
pose proof(reached_child _ _ _ _ _ _ Site(dec_run key sh e p s v Val Shape))as R.
destruct(Body _ _ R T)as[H|H];[left;exact(YaEm _ _ s z G H)|right].
change(Yp6(YcX s z key)"level"<=Yp6 s "level").
rewrite(remaining_frame z(YcX s z key) "level")by(apply Yb18;assumption).
rewrite(remaining_frame s(set_var key v s) "level")in H;try exact H;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide _);congruence.
Qed.
Theorem Ycad {F} root(start:state 64 F): (forall s t,reached root start Yqt s ->evaluate(Yqt,s)=(None,t) ->YcaJ s ->YcaJ t) ->Ycab root start Ydi.
Proof.
intro Choice;repeat(apply Ycac;[discriminate|discriminate|discriminate|]).
intros s t Site E;destruct(Ypv _ _ _ _ E)as(u&Reset&T).
destruct(Ypv _ _ _ _ T)as(v&Select&End).
pose proof(reached_child _ _ _ _ _ _ Site(seq_right_run _ _ _ _ Reset))as R.
assert(Here:reached root start Yqt u)by(eapply reached_child;[exact R|apply seq_left_run]).
assert(Old:inactive(strlit "go")u).
{ rewrite evaluate_eqn in Reset;cbn[evaluate_body eval]in Reset;destruct(is_valid_value _ _ _ _)in Reset;[injection Reset as<-|discriminate].
unfold inactive,Ya;cbn[set_kvar set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity. }
destruct(Ycaa v t(Choice _ _ Here Select(or_introl Old))End)as[H|H];[left;exact H|right].
rewrite(remaining_frame u v "level"),(remaining_frame s u "level")in H;try exact H;match goal with|- FLOOKUP(locals ?b)?name=FLOOKUP(locals ?a)?name=>match goal with Run:evaluate(?p,a)=(None,b)|-_=>exact(Ybg name p eq_refl a b None Run I)end end.
Qed.
End QaR6.
Module QaR7.
Import Base Classical.
Import words.
Import finite_map alist.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QG QN QT QU QbX QJ QaX.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QaN QQ.
Import lemmas.
Import Qlv QoR Qjb.
Import Parameters.
Import QoR QcT QaW QaI Qlv QaQ.
Import Parameters.
Import QoR QaN QgM.
Import QaX QAT Qlv QcT QaW QbX QoM QaN Qa6Q Qns QaR3 QaR4 QaR2 QaR6 Qa6J QoO QcQ.
Import lemmas.
Lemma Ycae {F}(start s:state 64 F):mapped start ->base_addr start=n2w sourceBase ->reached QG.entry_call start Yb29 s ->Yp6 s "level"<=YMh s "klen".
Proof.
intros M B At;destruct insert_loop_sites as(_&_&Route).
destruct(YeX _ _ _ _ _ _ Route(proj1 M)At)as(entry&Site&p1&x& [= <-] &D1&p2&y& [= <-] &D2&p3&z& [= <-] &D3&_& <-).
destruct(YcaB start entry M B Site)as((key&len&floor&K&L&Lv&Slice&Cap) &ptr&size&P&V).
destruct(YcaG start entry M Site)as(node&Nd).
inversion D1;subst;inversion D2;subst;inversion D3;subst.
repeat match goal with H:eval _(panLang.Const _)=Some _|- _=>injection H as<- end.
unfold Yp6,YMh,YvP;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE,L,Lv.
change(w2n((n2w(w2n len):word 64)-n2w 0)%w<=w2n len);rewrite n2w_w2n,WORD_SUB_RZERO;lia.
Qed.
Theorem Ycaf {F}(start s:state 64 F):mapped start ->base_addr start=n2w sourceBase ->reached QG.entry_call start(While Yd1 Ydi)s ->inactive(strlit "go")s \/Yp6 s "level"<=YMh s "klen".
Proof.
intros M B Site;remember(clock start-clock s)as fuel eqn:Time;revert s Site Time.
induction fuel as[n IH]using(well_founded_induction N.lt_wf_0);intros s Site ->.
destruct insert_loop_sites as((D&P) &Sites&Route).
destruct(Ygm _ _ _ D P QG.entry_call start s(While Yd1 Ydi) (proj1 M)eq_refl eq_refl Site eq_refl)as(p&before&At&Edge& [Marked|(f&args&ls&rt&Bad&_)]);[|discriminate Bad].
pose proof(Yc7 _ _ _ _ _(proj1 M)At Marked)as Member;rewrite Sites in Member.
destruct Member as[<-|[<-|[]]].
- assert(Same:s=before)by(inversion Edge;subst;reflexivity);subst s;right;exact(Ycae start before M B At).
- inversion Edge;subst.
assert(Run:evaluate(Ydi,dec_clock before)=(None,s)).
{ destruct H6 as[->| ->];[exact H4|exact(False_rect _(YD6 Ydi eq_refl _ _ H4))]. }
pose proof(evaluate_clock _ _ _ _ Run)as Drop;change(clock s<=clock before-1)in Drop.
pose proof(Yas _ _ _ _ At)as Clock.
destruct(IH(clock start-clock before)ltac:(lia)before At eq_refl)as[Off|Input].
+exfalso;assert(Z:eval before Yd1=Some(ValWord(n2w 0)))by(unfold inactive,Ya in Off;cbn[Yd1 Yvt eval];rewrite Off;reflexivity).
match goal with G:eval before _=Some(ValWord _) |- _=>rewrite Z in G;injection G as<-;contradiction end.
+assert(SiteRow:reached QG.entry_call start Ydi(dec_clock before)).
{ eapply reached_child;[exact At|eapply while_body_run;eassumption]. }
destruct(Ycad QG.entry_call start(YcaY _ _(proj1 M))_ _ SiteRow Run)as[Off|Bound];[left;exact Off|right].
change(Yp6 s "level"<=Yp6 before "level")in Bound.
assert(K:YMh s "klen"=YMh before "klen").
{ unfold YMh,YvP;rewrite(Ybg(strlit "klen")Ydi eq_refl _ _ _ Run I);reflexivity. }
lia.
Qed.
Theorem Ycag {F}(start s:state 64 F)level len:mapped start ->base_addr start=n2w sourceBase ->reached QG.entry_call start(While Yd1 Ydi)s ->Ya s(strlit "go")(n2w 1) ->Ya s(strlit "level")level ->Ya s(strlit "klen")len ->w2n level<=w2n len.
Proof.
intros M B Site Go L K;destruct(Ycaf start s M B Site)as[Off|Bound].
- unfold inactive,Ya in Off,Go;rewrite Go in Off;discriminate.
- unfold Yp6,YMh,YvP in Bound;rewrite L,K in Bound;cbn[ValWord]in Bound;rewrite ?K in Bound;change(w2n((n2w(w2n len):word 64)-level)%w<=w2n len)in Bound;rewrite n2w_w2n in Bound.
pose proof(WORD_SUB_SUB2 len level)as E;apply(f_equal w2n)in E;rewrite word_sub_w2n in E by(apply WORD_LS;exact Bound);lia.
Qed.
End QaR7.
