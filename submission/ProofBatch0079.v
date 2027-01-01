From Candidate Require Import ProofBatch0054 ProofBatch0047 ProofBatch0044 ProofBatch0051 ProofBatch0040 ProofBatch0011 ProofBatch0046 ProofBatch0000 ProofBatch0007 ProofBatch0057 ProofBatch0006 ProofBatch0001 ProofBatch0024 ProofBatch0012 ProofBatch0003 ProofBatch0002 ProofBatch0039 ProofBatch0049 ProofBatch0023 ProofBatch0038 ProofBatch0029 ProofBatch0036 ProofBatch0032 ProofBatch0018 ProofBatch0035 ProofBatch0013 ProofBatch0037 ProofBatch0025 ProofBatch0034 ProofBatch0042 ProofBatch0028 ProofBatch0050 ProofBatch0043 ProofBatch0052 ProofBatch0021 ProofBatch0053 ProofBatch0022 ProofBatch0014 ProofBatch0020 ProofBatch0070 ProofBatch0069 ProofBatch0061 ProofBatch0065 ProofBatch0075 ProofBatch0076 ProofBatch0068 ProofBatch0074 ProofBatch0045 ProofBatch0067 ProofBatch0078 ProofBatch0055 ProofBatch0004 ProofBatch0059 ProofBatch0041 ProofBatch0060 ProofBatch0071 ProofBatch0010 ProofBatch0026 ProofBatch0073 ProofBatch0009 ProofBatch0077 ProofBatch0063 ProofBatch0072 ProofBatch0005 ProofBatch0056 ProofBatch0058 ProofBatch0008.
From Galette Require Base Classical.
From Galette.HOL.src.n_bit Require words alignment.
From Galette.HOL.src.string Require string.
From Galette.cakeml.basis.pure Require mlstring.
From Galette.cakeml.pancake Require panLang.
From Galette.cakeml.pancake.semantics Require panSem panProps pan_commonProps.
From Galette.HOL.src.finite_maps Require finite_map alist.
From InitE.Guest Require Ast.
From Galette.HOL.src.n_bit.words Require lemmas.
From InitE.InitE Require Parameters SourceSemantics.
From Galette.HOL.src.list.src.list Require extra.
From Galette.cakeml.compiler.encoders.asm Require asm.
From Galette.HOL.src.list.src Require list.
Module Qb6k.
Import Qas.
Import Base Classical.
Import words.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import finite_map.
Import Ast.
Import lemmas.
Import Qat Qa9 QhA QT QJ QaT.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ QaM Qdc ProtectedGlobal.
Import Parameters.
Import QaX.
Import SourceSemantics.
Import QaT.
Import lemmas.
Import QhI QbY Qab QfS Qas Qat Qaz.
Import alignment.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
  Definition YewN(bs bo:word 64)(b:word 64)(n:N):Prop:=b=YE bs/\n=w2n bo-w2n(YE bs).
        End Qb6k.
Module QJc.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qcb QG Qb8 QaiF QJ QN QT Qab Qai Qaz.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import QkP.
Local Abbreviation body:=(Yh guestFn_process_unchecked_system_transaction).
Import QgT Qgg Qlf Qbi QcC QhN Qat QaT QbV Qbm Qad.
Theorem YewO {F}(s:state 64 F)bs bo arr:sourceBase<=w2n bs ->YsL s bs ->w2n(YE bs)<=w2n bo ->Yql s bs bo arr.
Proof.
intros Low(Room&Key&Order)Before hp items Bind Ready.
destruct(YcmC s bs(YE bs)(block_rows++[YaL])(Yac bs(n2w 80))ltac:(lia)YcmA Order)as(initial&Fields&Ordered).
assert(Eq:items=initial).
{ apply(Yv9 s hp(YE bs)bs _ items initial Bind Fields Ready).
intros item I;destruct(YcmE s _ _ _ item Ordered I)as(stop&_&Max&R);exact(Ycm2 s stop _ item R Max). }
subst items;apply(Yei3 _ _ _ _ _ _ Ordered);now left.
Qed.
Theorem Y9u input ctxt s0 k sys lower b first bs pl rows n bo arr ws:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in reached QG.entry_call start body sys ->lower<=clock sys ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->reached QG.entry_call start YaM b ->Yj first=Yj b ->YbR first bo arr pl rows n bs ws ->sourceBase<=w2n bs/\YsL first bs/\w2n(YE bs)<=w2n bo.
Proof.
intros D start Sys Cut U P At Frame Catalog.
destruct(Ycxw input ctxt s0 k sys lower D Sys Cut U P)as(b0&f0&header&out&a0&p0&rs&n0&owner&B0&_&Fm&_&J0&W&KeyEnd&Order&Initial&_).
assert(b0=b)by(exact(YeT start b0 b(evaluate_decls_functions _ guestAst s0 D)B0 At));subst b0.
destruct Catalog as((Bs&_&_&Rlo&Rend&_) & (idx&h&key&log&hdr&tab&_&_&_&_&_&_&_&_& (Bo&_) &_) &_).
destruct W as(_&Owner&_).
change(FLOOKUP(globals(Yj first))(strlit "bs")=Some(ValWord bs))in Bs;rewrite Frame in Bs.
change(FLOOKUP(globals b)(strlit "bs")=Some(ValWord bs))in Bs;rewrite Owner in Bs;injection Bs as<-.
destruct J0 as(h0&key0&l0&head&tab0&_&_&_&_&_&_&_&_& (Name&_) &_).
change(FLOOKUP(globals(Yj f0))(strlit "bo")=Some(ValWord out))in Name;rewrite Fm in Name.
change(FLOOKUP(globals(Yj first))(strlit "bo")=Some(ValWord bo))in Bo;rewrite Frame in Bo.
rewrite Bo in Name;injection Name as<-.
split;[lia|split;[|lia]].
change(YsL(Yj first)owner);rewrite Frame,<-Fm;exact Initial.
Qed.
Theorem YewP input ctxt s0 k sys lower b first bs pl rows n bo arr ws:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in reached QG.entry_call start body sys ->lower<=clock sys ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->reached QG.entry_call start YaM b ->Yj first=Yj b ->YbR first bo arr pl rows n bs ws ->Yql first bs bo arr.
Proof.
intros D start Sys Cut U P At Frame Catalog.
destruct(Y9u input ctxt s0 k sys lower b first bs pl rows n bo arr ws D Sys Cut U P At Frame Catalog)as(Low&Initial&Bound);exact(YewO first bs bo arr Low Initial Bound).
Qed.
End QJc.
Module Qvy.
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
Import QN QT QJ QQ QG Qdy QnE Qqw QbY QaX QaM Qaj QeT Qdb.
Import alignment.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Definition YewQ:=spine_route Yk8 YlK.
Example systems_loop_route:unique_route YewQ Yk8 YlK(Seq Yeb Yfs).
Proof. vm_compute;repeat split;reflexivity. Qed.
Theorem YLH {F}(start initial:state 64 F):mapped start ->reached QG.entry_call start(Seq Yeb Yfs)initial ->exists first,reached QG.entry_call start YlK first/\ follows_route YewQ YlK first(Seq Yeb Yfs)initial.
Proof. intros M At;exact(YeX _ _ _ _ start initial systems_loop_route(proj1 M)At). Qed.
Import QeT Qdb.
Definition YewR:prog 64:=panLang.Call(Some(None,None))(strlit "state_fresh_tx")[].
Definition YewS:prog 64:=panLang.Call(Some(None,None))(strlit "track_ancestor_access")[Const(n2w 1)].
Definition YewT(p:prog 64):=match p with panLang.Call(Some(None,None))f _=>bool_decide(f=strlit "process_unchecked_system_transaction")|_=>false end.
Definition YewU(p:prog 64):=match p with|panLang.Call(Some(None,None))f[]=>bool_decide(f=strlit "state_fresh_tx") |panLang.Call(Some(None,None))f[Const n]=>bool_decide(f=strlit "track_ancestor_access") &&bool_decide(n=n2w 1) |panLang.Call(Some(None,None))f[_;_;_]=>bool_decide(f=strlit "process_unchecked_system_transaction") |_=>false end.
Lemma YewV p:YewU p=true ->p=YewR \/p=YewS \/YewT p=true.
Proof.
destruct p;try discriminate;unfold YewU;repeat match goal with|-context[match ?x with _=>_ end]=>destruct x end;try discriminate;intros Check;repeat match type of Check with _&&_=true=>apply andb_true_iff in Check as[Check Num]end;try apply bool_decide_spec in Check;try apply bool_decide_spec in Num;subst;auto using eq_refl.
Qed.
Fixpoint loop_prefix_check(p:prog 64):bool:=if Yk8 p then true else match p with|Dec _ _ _ q=>loop_prefix_check q|Seq a b=>(YmY no_reads a||YewU a) &&loop_prefix_check b|_=>false end.
Example system_effects_checked:spine_check YewQ Yk8 Yk8 YlK=true/\loop_prefix_check YlK=true.
Proof. vm_compute;split;reflexivity. Qed.
Lemma YewW {F} root(start fin:state 64 F)target p s(P:state 64 F->Prop): (forall a b,Yx a=Yx b ->P a ->P b) -> (forall a u v,YewU a=true ->reached root start a u ->evaluate(a,u)=(None,v) ->clock fin<=clock v ->P u ->P v) ->caller_path Yk8 target fin p s ->loop_prefix_check p=true ->code s=Yi ->reached root start p s ->clock fin<=clock s/\(P s ->P fin).
Proof.
intros Same Effect Way;induction Way;intros Check Code Root.
- split;auto using N.le_refl.
- cbn[loop_prefix_check]in Check;rewrite H in Check.
destruct(IHWay Check Code(reached_child _ _ _ _ _ _ Root(dec_run _ _ _ _ _ _ H0 H1)))as(Time&Keep).
split;[exact Time|intro Init;apply Keep;exact(Same s(set_var k v s)eq_refl Init)].
- cbn[loop_prefix_check]in Check;rewrite H in Check;apply andb_true_iff in Check as(Left&Tail).
destruct(IHWay Tail(eq_trans(evaluate_code_invariant _ _ _ _ H0)Code) (reached_child _ _ _ _ _ _ Root(seq_right_run _ _ _ _ H0)))as(Time&Keep).
split;[eapply N.le_trans;[exact Time|exact(evaluate_clock _ _ _ _ H0)]|intro Init;apply Keep].
apply orb_true_iff in Left as[Read|Allowed].
+eapply Same;[symmetry;exact(YgH _(@Yh3 F)_ Read _ _ _ Code H0)|exact Init].
+eapply Effect;[exact Allowed|eapply reached_child;[exact Root|apply seq_left_run]|exact H0|exact Time|exact Init].
- cbn[loop_prefix_check]in Check;rewrite H in Check;discriminate Check.
Qed.
End Qvy.
Module Qtp.
Import Base Classical.
Import words.
Import finite_map alist.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import asm.
Import Ast.
Import Parameters.
Import Qcb Qqh QT4 QtR Qp1 QlG QbY Qae QU QQ QN QT QJ QeV QeP QsD QdO Qab QaA QdK Qe8 Qd5.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Local Abbreviation sysbody:=(Yh guestFn_process_unchecked_system_transaction).
Import Qlf Qqh QqB QhN Qbm QbV Qbi QcC Qat QdY Qqm Qau QaQ.
Lemma YewX {F}(s t:state 64 F)bs pl rows n bo arr c hp property:YbR s bo arr pl rows n bs c ->Yn s hp ->memaddrs t=memaddrs s ->be t=be s ->YZL s t hp bs ->YvE s bs property ->YvE t bs property.
Proof.
intros((_&PlLo&PlEnd&_) &_&Ix&_)H Dom Byte Keep Sep.
destruct Ix as(h&log&buf&items&r&Ptr&_&_&_&_&_&Bind&Group&_&Bounds&_).
unfold Yn in H,Ptr;rewrite H in Ptr;injection Ptr as<-.
pose proof(Bounds bs 80(or_introl(conj eq_refl eq_refl)))as HB.
assert(BindT:List.Forall2(YaU t bs)(block_rows++[YaL])items).
{ eapply(ProofBatch0069.Qqh.YeAS s t hp hp bs);[reflexivity|exact Dom|exact Keep|split;lia|exact Bind]. }
assert(G:Yeq t hp(YDn bs pl rows n log bo arr buf)items).
{ apply(YyO s t hp hp _ items Group(N.le_refl _)Dom Byte).
intros q b len a In S(Lo&Hi).
pose proof(Ydw s hp q b len(proj1(proj1 Group q In))S)as(Lower&End).
pose proof(proj1(proj1(proj1 Group q In)))as Min.
pose proof(proj2(proj1 Group q In)bs 80 b len(or_introl(conj eq_refl eq_refl))S)as Apart.
unfold YU in Apart;unfold sourceBase in Min;apply Keep;lia. }
intros top xs Slots Ready.
assert(E:xs=items)by(exact(Yv9 t top hp bs _ xs items Slots BindT Ready(fun q I=>proj1(proj1 G q I)))).
subst xs;exact(Sep hp items Bind(fun q I=>proj1(proj1 Group q I))).
Qed.
Theorem YewY {F}(s t:state 64 F)bo arr pl rows n bs cell property:mapped s ->evaluate(YpM,s)=(None,t) ->YbR s bo arr pl rows n bs cell ->YvE s bs property ->YvE t bs property.
Proof.
intros M Run C Sep.
pose proof C as((Bs&_)&(idx&Journal)&_&hp&directory&parts&records&zones&keybuf&floor&Dir&_&_&_&_&_&Block&_).
pose proof(proj1 Dir)as H.
destruct(proj1 Block)as(b&len&R&Lo&Hi).
pose proof(proj1(proj2(proj2(proj2 Dir)))b len R)as(_&_&Top).
assert(Fit:w2n bs+80<dimword 64)by(pose proof(w2n_lt hp);lia).
destruct Journal as(h&key&log&owner&tab&_&_&_&_&_&_&_&_&Out&_).
destruct Out as(_&_& (q&Alloc&Range) &_).
unfold Yn in H;rewrite H in Alloc;injection Alloc as<-.
destruct(evaluate_invariants _ _ _ _ Run)as(Dom&_&Byte&_).
destruct(YbP _ _ _ _ _ Run Logic.I)as(vs&pc&ls&sh&v&last&Args&Look&Body&_& ->).
change(Some[ValWord(n2w 1)]=Some vs)in Args;injection Args as<-.
assert(Fn:FLOOKUP Yi(strlit "track_ancestor_access")=Some([(strlit "offset",One)],(Yh guestFn_track_ancestor_access,One)))by(vm_compute;reflexivity).
unfold lookup_code in Look;rewrite(proj1 M),Fn in Look;destruct(_&&_)%bool in Look;[injection Look as<- <- <-|discriminate Look].
lazymatch type of Body with evaluate(_,?st)=_=>set(en:=st)in*end.
assert(Offset:Ya en(strlit "offset")(n2w 1)).
{ unfold en,Ya;cbn[set_locals locals list.ZIP list.MAP List.map];rewrite FLOOKUP_FUPDATE_LIST;reflexivity. }
assert(AtBs:FLOOKUP(globals en)(strlit "bs")=Some(ValWord bs))by(exact Bs).
assert(Effects:forall a,w2n a<w2n bs+56 \/w2n bs+72<=w2n a ->globals last=globals s/\memory last a=memory s a)by(intros a Safe;exact(YYn en last bs(n2w 1)a v AtBs Offset Fit Safe Body)).
eapply(YewX s(set_locals(locals s)last)bs pl rows n bo arr cell hp property C H Dom Byte);[|exact Sep].
intros a Lower Upper Safe;exact(proj2(Effects a Safe)).
Qed.
Theorem YewZ {F}(s t:state 64 F)bo arr pl rows n bs cell:mapped s ->evaluate(YpM,s)=(None,t) ->YbR s bo arr pl rows n bs cell ->Yql s bs bo arr ->Yql t bs bo arr.
Proof. exact(YewY s t bo arr pl rows n bs cell(Yei1 bo arr)). Qed.
End Qtp.
Module QIu.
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
Import QN QT QJ QQ QG Qac QnE Qqw QbY QaX QaM.
Import alignment.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import Qvy QKL QaI Qak QkP.
Local Abbreviation loop_entry:=(Seq Yeb Yfs).
Local Example distinct_systems_to_loop:route_distinct YewQ YlK=true.
Proof. vm_compute;reflexivity. Qed.
Theorem Yewa {F}(start u v:state 64 F):mapped start ->reached QG.entry_call start loop_entry u ->reached QG.entry_call start loop_entry v ->u=v.
Proof.
intros M A B;destruct(YLH start u M A)as(b&R&P).
destruct(YLH start v M B)as(c&S&Q).
assert(E:b=c)by(exact(YeT start b c(proj1 M)R S));subst c.
exact(Yede _ _ _ _ _ _(proj1(path_mapped _ _ _ _ M R))distinct_systems_to_loop P Q).
Qed.
Theorem Yewb {F}(start en init:state 64 F)lower:mapped start ->reached QG.entry_call start Yae en ->lower<=clock en ->reached QG.entry_call start loop_entry init ->lower<=clock init.
Proof.
intros M At T R.
destruct(YJp start en M At)as(i&head&j&ls&rv&ret&I&P&_).
rewrite<-(Yewa start i init M I R).
exact(N.le_trans _ _ _ T(Yas _ _ _ _ P)).
Qed.
End QIu.
Module QT6.
Import Base Classical.
Import words.
Import panLang.
Import panSem panProps.
Import SourceSemantics Parameters.
Import Ast.
Import QoN QlY Qb6k QqB QLC Qcb Qau Qat QJ QG QQ Qai Qak QbY Qab QM0 Qh5 QvP.
Open Scope N_scope.
Definition YkX {F}(s:state 64 F)bs bo:=YvE s bs(fun items=>forall row,List.In row items ->Yau(YewN bs bo)row).
Theorem Yewc {F}(start s t:state 64 F)lower bs pl rows n bo arr ws rv:mapped start ->base_addr start=n2w sourceBase ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->lower<=clock t ->reached QG.entry_call start Yln s ->evaluate(Yln,s)=(Some(panSem.Return rv),t) ->YbR s bo arr pl rows n bs ws ->YkX s bs bo ->YkX t bs bo.
Proof.
intros M B U P Cut At Run C Gap.
pose proof C as((_&PlLo&PlEnd&_)&_&(h&log&buf&items&r&H&_&_&_&_&_&_&_&_&Bounds&_) &_).
pose proof(Bounds bs 80(or_introl(conj eq_refl eq_refl)))as Bound.
destruct(YeAf start s t lower rv h M B U P ltac:(pose proof(evaluate_clock _ _ _ _ Run);lia)At H ltac:(lia)Run)as(top&Top&Grow&Limit&Older&_).
destruct(evaluate_invariants _ _ _ _ Run)as(Dom&_&Byte&_).
exact(proj2(Yej0 s t bs pl rows n bo arr ws h _ C H Dom Byte Older Gap)).
Qed.
Theorem Yewd {F}(start first en:state 64 F)lower bo arr pl rows n bs ws:let guard:=YgP first bo arr pl rows n bs ws in let combined:=fun u=>guard u/\YkX u bs bo in mapped start ->base_addr start=n2w sourceBase ->YC QG.entry_call start lower ->YB QG.entry_call start lower -> (forall init,reached QG.entry_call start(Seq Yeb Yfs)init ->combined init) -> (forall u v rv,reached QG.entry_call start Yae u ->evaluate(Yae,u)=(Some(panSem.Return rv),v) ->lower<=clock v ->combined u ->combined v) ->reached QG.entry_call start Yae en ->lower<=clock en ->combined en.
Proof.
intros guard combined M B U P Init Body At Cut.
refine(Yefj start lower combined _ _ Body en M At Cut Init).
- intros u v E[G Gap];split;[exact(YewL _ _ _ _ _ _ _ _ u v E G)|].
change(YkX(Yj v)bs bo);rewrite E;exact Gap.
- intros u v rv Site Run T[(Mu& [Out Cat] &Word&Receipt)Gap].
destruct(Yej4 start u v lower bs pl rows n bo arr ws rv M B U P T Site Run(Cat ws eq_refl)Receipt)as(E&End).
split;[|exact(Yewc start u v lower bs pl rows n bo arr ws rv M B U P T Site Run(Cat ws eq_refl)Gap)].
split;[exact(YI _ _ _ _ Run Mu)|split;[split|exact(conj(eq_trans E Word)End)]].
+exact(YeYk start u v lower rv bo arr(n2w 0)M B U P ltac:(pose proof(evaluate_clock _ _ _ _ Run);lia)Site Run Out).
+intros c C;exact(YeAj start u v lower rv bo arr pl rows n bs c M B U P T Site Run(Cat c C)).
Qed.
Import QJc Qaz QgT QhN QT.
Lemma Yewe {F}(s:state 64 F)bs bo:sourceBase<=w2n bs ->YsL s bs ->YkX s bs bo.
Proof.
intros Low Init hp items Bind Ready row In b n x k(-> & ->)Seg.
pose proof(YewO s bs(YE bs)bo Low Init(N.le_refl _)hp items Bind Ready row In x k Seg)as Apart.
unfold YU,Yds in*;lia.
Qed.
Import QaX QvP QG.
Import finite_map.
Import string.
Import mlstring.
Local Abbreviation system_body:=(Yh guestFn_process_unchecked_system_transaction).
End QT6.
Module Q0e.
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
Import QT QN QJ QbY QgG Qav QQ Qar Qcc Qai Qdc Qb9 Qbd QG.
Import alignment.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Definition Yewf(p:prog 64):=match p with DecCall _ _ f _(Seq Skip(Seq(Call _ g _)_))=>bool_decide(f=strlit "decode_transaction") &&bool_decide(g=strlit "process_transaction")|_=>false end.
Example decoder_after_block_record:forallb(cut_entry YiI Yewf YwV)(functions guestAst)=true/\ YfA YiI Yewf YwV QG.entry_call=true/\ YfA YiI Yewf YwV YdC=false/\ forallb(YaD Yewf Qdc.writer_family)(functions guestAst)=true/\ excludes_site Yewf Qdc.writer_family Yup=true/\ forallb(YaD Yewf YRp)(functions guestAst)=true/\excludes_site Yewf YRp Yq9=true/\ Yewf Yaq=false/\Yewf(Seq Yq9 Ytm)=false/\Yewf YdC=true.
Proof. vm_compute;repeat split;reflexivity. Qed.
Theorem Yewg {F}(start s:state 64 F)lower bo:mapped start ->base_addr start=n2w sourceBase ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->reached QG.entry_call start YdC s ->lower<=clock s ->FLOOKUP(globals s)(strlit "bo")=Some(ValWord bo) ->exists hp fp sp,YaH s hp fp sp/\YbD hp fp sp/\w2n bo+88<=w2n hp.
Proof.
intros M B Prior Saved At Time Bo.
destruct(YdIy Yewf YdC start s lower decoder_after_block_record M B Prior Saved At Time)as(b&h&G&Hp&Room);rewrite Bo in G;injection G as<-.
assert(A:YZ s).
{ eapply(Yld Yewf start s YdC lower);try eassumption;try reflexivity;try solve[vm_compute;reflexivity|intros tag;destruct tag;reflexivity|intros tag tail;destruct tag;reflexivity]. }
destruct A as(hp&fp&sp&Ptr&Ord);rewrite(proj1 Ptr)in Hp;injection Hp as<-.
exists hp,fp,sp;split;[exact Ptr|split;[exact Ord|apply Room]].
Qed.
End Q0e.
Module Qb6l.
Import QU.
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
Import QT QN QJ QB1 QbY QgG Qac QQ Qar Qai Qdc Qaa Qak QY QG.
Import alignment.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import Q0e QnE QPM QaU QNr QaP QaI Qag Qbb QEX QP4 QaX QbW Qahl.
Definition Yewh {F}(start:state 64 F)lower bo off limit:=forall initial head j finish en z rv,reached QG.entry_call start(Seq Yeb Yfs)initial ->earlier_transactions initial head j ->N.of_nat j<limit ->Yam tx_guard head=true ->evaluate(YdC,dec_clock head)=(None,finish) ->reached YdC(dec_clock head)Yae en ->Ya en(strlit "index")(n2w(N.of_nat j)) ->evaluate(Yae,en)=(Some(panSem.Return rv),z) ->lower<=clock z ->FLOOKUP(globals en)(strlit "bo")=Some(ValWord bo) ->memory z(bo+n2w off)%w=memory en(bo+n2w off)%w.
Theorem Yewi {F}(start initial head:state 64 F)j lower bo off limit:mapped start ->base_addr start=n2w sourceBase ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->Yewh start lower bo off limit ->reached QG.entry_call start(Seq Yeb Yfs)initial ->earlier_transactions initial head j ->FLOOKUP(globals initial)(strlit "bo")=Some(ValWord bo) ->off+8<=88 ->lower<=clock head ->N.of_nat j<=limit ->FLOOKUP(globals head)(strlit "bo")=Some(ValWord bo) /\memory head(bo+n2w off)%w=memory initial(bo+n2w off)%w.
Proof.
intros M B U P Frame Loop Hist;revert Loop;induction Hist as[s|initial prior finish j Past IH Guard Run];intros Init Bo Small Cut Bound;[auto|].
rewrite Nat2N.inj_succ in Bound.
assert(Loop:reached QG.entry_call start Yeb initial)by(eapply reached_child;[exact Init|apply seq_left_run]).
pose proof(reached_trans _ _ _ _ _ _ Loop(Y1U _ _ _ Past))as Visit.
destruct(YbrP _ _ _ _ Visit Guard Run)as(Iter&Next).
pose proof(evaluate_clock _ _ _ _ Run)as Clock;change(clock finish<=clock(dec_clock prior))in Clock.
assert(Prev:clock(dec_clock prior)<=clock prior)by(change(clock prior-1<=clock prior);lia).
destruct(IH Init Bo Small ltac:(lia)ltac:(lia))as(Bp&Old).
pose proof(YcpU _ _ _ Past(YcpT _ _ M Init))as Ix.
pose proof(path_mapped _ _ _ _ M Iter)as Mi.
destruct(YdY4(dec_clock prior)finish(N.of_nat j) (proj1 Mi)Ix Run)as(d&dz&en&z&val&rv&DecodeAt&Decode&Min&Reach&Index&Men&Body&Out&_&Gin).
destruct(Yewg start(dec_clock prior)lower bo M B U P Iter ltac:(lia)Bp)as(hp&fp&sp&Ptr&Ord&Room).
assert(Pd:YaH d hp fp sp)by(unfold YaH;rewrite Gin;exact Ptr).
destruct(YcqR d dz hp fp sp val(bo+n2w off)%w(path_mapped _ _ _ _ Mi DecodeAt)Pd Ord ltac:(rewrite Yq by(pose proof(w2n_lt hp);lia);lia)Decode)as(_&_&_&_&Input).
pose proof(YaP _ _ _ _ Reach)as End;rewrite Run,Body in End;change(clock finish<=clock z)in End.
pose proof(proj2(Yaf _ _(proj1 block_output_name_checked)_ _ _ _(proj1(path_mapped _ _ _ _ M Iter)) (eq_refl:keeps_key(strlit "bo")Yoq YdC=true)Reach))as Name.
pose proof(Frame initial prior j finish en z rv Init Past ltac:(lia)Guard Run Reach Index Body ltac:(lia) (eq_trans Name Bp))as Keep.
split.
- rewrite(Yao _ _(proj1 block_output_name_checked) (_,dec_clock prior) (proj1(path_mapped _ _ _ _ M Iter)) (eq_refl:keeps_key(strlit "bo")Yoq YdC=true)_ _ Run);exact Bp.
- rewrite Out,Keep,Men,Input,Min;exact Old.
Qed.
Theorem Yewj {F}(start en:state 64 F)lower bo off i:mapped start ->base_addr start=n2w sourceBase ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->Yewh start lower bo off i ->reached QG.entry_call start Yae en ->Ya en(strlit "index")(n2w i) ->i<2^32 ->lower<=clock en ->off+8<=88 ->exists initial,reached QG.entry_call start(Seq Yeb Yfs)initial/\ reached(Seq Yeb Yfs)initial Yae en/\ (FLOOKUP(globals initial)(strlit "bo")=Some(ValWord bo) ->memory en(bo+n2w off)%w=memory initial(bo+n2w off)%w).
Proof.
intros M B U P Frame Site Ix Cap Cut Small.
destruct(YcpN start en M Site)as(u&Dispatch&CallEdge&G&Mem&Dom&Index).
destruct(YcpH start u M Dispatch)as(iter&ls&rv&last&At&Inner&Call&Decode&G2&Mem2&Dom2&Iv).
destruct(YkM _ _ _ _ _(proj1 transaction_loop_origins) (proj1 M)At eq_refl)as(head&Loop&Edge).
inversion Edge;subst.
destruct(YcpF start head M Loop)as(initial&j&Init&Past).
assert(Branch:reached YdC(dec_clock head)Yae en)by(eapply reached_child;eassumption).
pose proof(Yas _ _ _ _ Branch)as Time.
assert(Visit:reached QG.entry_call start Yeb initial)by(eapply reached_child;[exact Init|apply seq_left_run]).
exists initial;split;[exact Init|split].
- eapply reached_trans;[|exact Branch]. eapply reached_child;[|exact Edge].
eapply reached_trans;[eapply reached_child;[apply reached_root|apply seq_left_run]|exact(Y1U _ _ _ Past)].
- intro Bo;assert(CutHead:lower<=clock head)by(change(clock en<=clock head-1)in Time;lia).
pose proof(YcpU _ _ _ Past(YcpT _ _ M Init))as Ordinal.
assert(Same:N.of_nat j=i).
{ assert(J:Ya en(strlit "index")(n2w(N.of_nat j)))by(unfold Ya;rewrite Index,Iv;exact Ordinal);unfold Ya in Ix,J;rewrite J in Ix;injection Ix as Eq.
pose proof(YcpV _ _ _ Past(proj2(path_mapped _ _ _ _ M Init)))as(_&Rank).
pose proof(YaiG initial)as R;assert(YaiF<18446744073709551616)by(vm_compute;reflexivity).
change(dimword 64)with 18446744073709551616 in Eq;rewrite !N.mod_small in Eq by lia;exact Eq. }
destruct(Yewi start initial head j lower bo off i M B U P Frame Init Past Bo Small CutHead ltac:(lia))as(Bh&Eh).
destruct(Yewg start(dec_clock head)lower bo M B U P At ltac:(lia)Bh)as(hp&fp&sp&Ptr&Ord&Room).
pose proof(path_mapped _ _ _ _ M At)as Mi.
destruct(YcqR(set_locals ls(dec_clock(dec_clock head)))last hp fp sp rv(bo+n2w off)%w Mi Ptr Ord ltac:(rewrite Yq by(pose proof(w2n_lt hp);lia);lia)Decode)as(_&_&_&_&Keep).
rewrite Mem,Mem2,Keep;exact Eh.
Qed.
End Qb6l.
Module QGz.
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
Import QT QN QJ QB1 QbY Qay Qao Qaj QgG Qac QQ Qar Qai Qdc Qak QY QG.
Import alignment.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import Q0e.
Import SourceSemantics.
Import QnE QPM QaI QEX QP4 QaX QbW QT QN QJ QB1 QbY Qay Qao Qaj QgG Qac QQ Qar Qai Qdc Qak QG Q0e QaP Qag QNr QY QaU.
Example environment_name_checked:forallb(Qag.entry_ok(strlit "be")Yoq)(functions guestAst)=true.
Proof. vm_compute;reflexivity. Qed.
  Theorem Yewk input ctxt s0 k en lower:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in mapped start ->base_addr start=n2w sourceBase ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->reached QG.entry_call start Yae en ->lower<=clock en ->exists iter,reached QG.entry_call start YdC iter/\reached YdC iter Yae en/\ FLOOKUP(globals en)(strlit "be")=FLOOKUP(globals iter)(strlit "be") /\ forall bo target,FLOOKUP(globals iter)(strlit "bo")=Some(ValWord bo) ->w2n target+8<=w2n bo ->memory en target=memory iter target.
Proof.
intros D start M B Prior Saved At Time.
destruct(YcpN start en M At)as(u&U&Edge&Ge&Me&_&_).
destruct(YcpH start u M U)as(iter&ls&rv&last&Iter&IU&Entry&Dec&Gu&Mu&_&_).
pose proof(reached_trans _ _ _ _ _ _ IU(reached_child _ _ _ _ _ _(reached_root _ _)Edge))as IE.
pose proof(Yas _ _ _ _ IE)as Ct.
pose proof(path_mapped _ _ _ _ M Iter)as Mi.
exists iter;split;[exact Iter|split;[exact IE|split]].
- exact(proj2(Yaf _ _ environment_name_checked _ _ _ _(proj1 Mi) (eq_refl:keeps_key(strlit "be")Yoq YdC=true)IE)).
- intros bo target Bo Small.
destruct(Yewg start iter lower bo M B Prior Saved Iter ltac:(lia)Bo)as(hp&fp&sp&Ptr&Ord&Room).
destruct Entry as(vs&Args&Look&Ls).
assert(Md:mapped(set_locals ls(dec_clock iter)))by exact Mi.
destruct(YcqR _ last hp fp sp rv target Md Ptr Ord ltac:(lia)Dec)as(_&_&_&_&Keep).
rewrite Me,Mu,Keep;reflexivity.
Qed.
  Definition Yewl {F}(start:state 64 F)lower:=forall en z rv be,reached QG.entry_call start Yae en ->evaluate(Yae,en)=(Some(panSem.Return rv),z) ->lower<=clock z ->FLOOKUP(globals en)(strlit "be")=Some(ValWord be) ->memory z(be+n2w 32)%w=memory en(be+n2w 32)%w.
  Theorem Yewm input ctxt s0 k s t lower bo target work:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in mapped start ->base_addr start=n2w sourceBase ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->reached QG.entry_call start YdC s ->lower<=clock s ->FLOOKUP(globals s)(strlit "bo")=Some(ValWord bo) ->w2n target+8<=w2n bo ->evaluate(YdC,s)=(None,t) ->source_work YA YdC s=Some work ->exists entry z rv,reached YdC s Yae entry/\ evaluate(Yae,entry)=(Some(panSem.Return rv),z) /\ memory entry target=memory s target/\Yx t=Yx z.
Proof.
intros D start M B Prior Saved At Time Bo Small Run Work.
destruct(Yewg start s lower bo M B Prior Saved At Time Bo)as(hp&fp&sp&Ptr&Ord&Room).
pose proof(path_mapped _ _ _ _ M At)as Ms.
destruct(YaiA s t work(proj1 Ms)Run Work)as(d&dz&en&z&tx&rv&cost&proc&Decode&_&_&Dom&Code&InMem&OutMem&EndMem&Exec&_&_&Reach&_).
assert(Md:mapped d)by(split;[rewrite Code;apply Ms|rewrite Dom;apply Ms]).
assert(Pd:YaH d hp fp sp)by(unfold YaH;rewrite(f_equal snd InMem:globals d=globals s);exact Ptr).
exists en,z,rv;split;[exact Reach|split;[exact Exec|split;[|exact EndMem]]].
destruct(YcqR d dz hp fp sp tx target Md Pd Ord ltac:(lia)Decode)as(_&_&_&_&Keep).
rewrite(f_equal fst OutMem:memory en=memory dz),Keep.
exact(f_equal(fun g=>fst g target)InMem).
Qed.
Lemma Yewn input ctxt s0 k initial head j lower bo be:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in mapped start ->base_addr start=n2w sourceBase ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->Yewl start lower ->reached QG.entry_call start Yeb initial ->earlier_transactions initial head j ->FLOOKUP(globals initial)(strlit "bo")=Some(ValWord bo) ->FLOOKUP(globals initial)(strlit "be")=Some(ValWord be) ->w2n(be+n2w 32)%w+8<=w2n bo ->lower<=clock head ->FLOOKUP(globals head)(strlit "bo")=Some(ValWord bo) /\FLOOKUP(globals head)(strlit "be")=Some(ValWord be) /\ memory head(be+n2w 32)%w=memory initial(be+n2w 32)%w.
Proof.
intros D start M B U P Frame Loop Hist;revert Loop;induction Hist as[s|initial prior finish j Past IH Guard Run];intros Loop Bs Be Small Cut;[auto|].
pose proof(reached_trans _ _ _ _ _ _ Loop(Y1U _ _ _ Past))as Visit.
destruct(YbrP _ _ _ _ Visit Guard Run)as(Iter&Next).
pose proof(evaluate_clock _ _ _ _ Run)as Clock;change(clock finish<=clock(dec_clock prior))in Clock.
assert(Prev:clock(dec_clock prior)<=clock prior)by(change(clock prior-1<=clock prior);lia).
destruct(IH Loop Bs Be Small ltac:(lia))as(Bp&Ep&Old).
destruct(Yaz YA YdC(dec_clock prior))as(w&Price).
assert(Bi:FLOOKUP(globals(dec_clock prior))(strlit "bo")=Some(ValWord bo))by exact Bp.
destruct(Yewm input ctxt s0 k(dec_clock prior)finish lower bo(be+n2w 32)%w w D M B U P Iter ltac:(lia)Bi Small Run Price)as(en&z&rv&Reach&Body&Input&Out).
pose proof(YaP _ _ _ _ Reach)as End;rewrite Run,Body in End;change(clock finish<=clock z)in End.
pose proof(path_mapped _ _ _ _ M Iter)as Mi.
assert(Ee:FLOOKUP(globals en)(strlit "be")=Some(ValWord be)).
{ rewrite(proj2(Yaf _ _ environment_name_checked _ _ _ _(proj1 Mi) (eq_refl:keeps_key(strlit "be")Yoq YdC=true)Reach));exact Ep. }
pose proof(Frame _ _ _ _(reached_trans _ _ _ _ _ _ Iter Reach)Body ltac:(lia)Ee)as Keep.
split;[|split].
- rewrite(Yao _ _(proj1 block_output_name_checked) (_,dec_clock prior) (proj1 Mi) (eq_refl:keeps_key(strlit "bo")Yoq YdC=true)_ _ Run);exact Bp.
- rewrite(Yao _ _ environment_name_checked(_,dec_clock prior) (proj1 Mi) (eq_refl:keeps_key(strlit "be")Yoq YdC=true)_ _ Run);exact Ep.
- rewrite(f_equal fst Out:memory finish=memory z),Keep,Input;exact Old.
Qed.
  Theorem Yewo input ctxt s0 k en lower:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in mapped start ->base_addr start=n2w sourceBase ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->Yewl start lower ->reached QG.entry_call start Yae en ->lower<=clock en ->exists initial,reached QG.entry_call start(Seq Yeb Yfs)initial/\ reached(Seq Yeb Yfs)initial Yae en/\ FLOOKUP(globals en)(strlit "be")=FLOOKUP(globals initial)(strlit "be") /\ forall bo be,FLOOKUP(globals initial)(strlit "bo")=Some(ValWord bo) ->FLOOKUP(globals initial)(strlit "be")=Some(ValWord be) ->w2n(be+n2w 32)%w+8<=w2n bo ->memory en(be+n2w 32)%w=memory initial(be+n2w 32)%w.
Proof.
intros D start M B U P Frame Site Cut.
destruct(Yewk input ctxt s0 k en lower D M B U P Site Cut)as(iter&At&Inner&Be&Words).
destruct(YkM _ _ _ _ _(proj1 transaction_loop_origins) (proj1 M)At eq_refl)as(head&Loop&Edge).
inversion Edge;subst.
destruct(YcpF start head M Loop)as(initial&j&Init&Past).
pose proof(Yas _ _ _ _ Inner)as Time.
assert(Visit:reached QG.entry_call start Yeb initial)by(eapply reached_child;[exact Init|apply seq_left_run]).
assert(ToHead:reached(Seq Yeb Yfs)initial Yeb head).
{ eapply reached_trans;[eapply reached_child;[apply reached_root|apply seq_left_run]|exact(Y1U _ _ _ Past)]. }
assert(Whole:reached(Seq Yeb Yfs)initial Yae en).
{ eapply reached_trans;[|exact Inner]. eapply reached_child;[exact ToHead|exact Edge]. }
exists initial;split;[exact Init|split;[exact Whole|split]].
- exact(proj2(Yaf _ _ environment_name_checked _ _ _ _(proj1(path_mapped _ _ _ _ M Init)) (eq_refl:keeps_key(strlit "be")Yoq(Seq Yeb Yfs)=true)Whole)).
- intros bo be Bs Ee Small.
destruct(Yewn input ctxt s0 k initial head j lower bo be D M B U P Frame Visit Past Bs Ee Small ltac:(change(clock en<=clock head-1)in Time;lia))as(Bh&_&Eh).
rewrite(Words bo _ Bh Small);exact Eh.
Qed.
End QGz.
Module QFm.
Import Base Classical.
Import words.
Import panSem panProps.
Import Qlf Qat Qa9 QZ QaQ QaM QJ Qab QvP Qh5.
Open Scope N_scope.
Import finite_map.
Import string.
Import mlstring.
Import QqB.
Lemma Yewp {F}(s t:state 64 F)bs prop:memaddrs t=memaddrs s ->be t=be s ->(forall a,memory t a=memory s a) ->YvE s bs prop ->YvE t bs prop.
Proof.
intros D B Mem Sep hp xs Bind Ready.
apply(Sep hp xs).
- clear Ready;induction Bind as[|row item rs items R Rest IH];constructor;[|exact IH].
destruct R as((Dom&Read) &Fields);split;[split|exact Fields].
+now rewrite<-D.
+unfold Yl in*;now rewrite<-Mem.
- intros r I;destruct(Ready r I)as(L&W&S&C).
split;[exact L|split;[exact W|split;[exact S|]]].
exact(Ygu t s hp hp _ _ _(table_lanes r)_ C(N.le_refl _)W eq_refl(eq_sym D)(eq_sym B)(fun b len a _ _=>eq_sym(Mem a))).
Qed.
Lemma Yewq {F}(s t:state 64 F)bs bo arr:memaddrs t=memaddrs s ->be t=be s ->(forall a,memory t a=memory s a) ->Yql s bs bo arr ->Yql t bs bo arr.
Proof.
intros D B Mem R;exact(Yewp s t bs _ D B Mem R).
Qed.
End QFm.
Module QuJ.
Import Base Classical.
Import words.
Import panLang.
Import panSem panProps.
Import SourceSemantics Parameters.
Import Ast.
Import QqB Qau Qat QJ QbY Qab Qh5 Qlf Qaz QhN QN QT QaX QvP.
Import finite_map.
Import string.
Import mlstring.
Import QT6 Qlf QhN Qat Qa9 Qkk QqB QJ Qef.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
  Lemma Yewr {F}(s:state 64 F)bs bo arr:w2n(YE bs)<=w2n bo ->w2n bo<=w2n arr+128 ->Yql s bs(YE bs)arr ->YkX s bs bo.
Proof.
intros Lo Hi R hp items Bind Ready row In b n x k(-> & ->)Seg.
pose proof(R hp items Bind Ready row In x k Seg)as A;unfold YU,Yds in*;lia.
Qed.
Lemma Yews {F}(s:state 64 F)bs bo arr:w2n(YE bs)<=w2n bo ->w2n bo<=w2n arr+128 ->Yql s bs(YE bs)arr ->Yql s bs bo arr.
Proof.
intros Lo Hi R hp items Bind Ready row In x k Seg.
pose proof(R hp items Bind Ready row In x k Seg)as A;unfold YU,Yds in*;lia.
Qed.
Lemma Yewt {F}(s:state 64 F)bs bo arr:w2n(YE bs)<=w2n bo ->w2n bo<=w2n arr+128 ->YkX s bs bo ->Yql s bs bo arr ->Yql s bs(YE bs)arr.
Proof.
intros Lo Hi E R hp items Bind Ready row In x k Seg.
pose proof(E hp items Bind Ready row In _ _ x k(conj eq_refl eq_refl)Seg)as A.
pose proof(R hp items Bind Ready row In x k Seg)as B.
assert(Pos:0<k).
{ destruct(Ready row In)as(_&_&St&_).
unfold YV,YIi,Yr5 in Seg.
destruct Seg as[(_& ->)|[(_& ->)|[(_& ->)|(_& ->)]]];lia. }
unfold YU,Yds in*;lia.
Qed.
  Theorem Yewu {F}(s t:state 64 F)bs bo arr:w2n(YE bs)<=w2n bo ->w2n bo<=w2n arr+128 -> (Yql s bs(YE bs)arr ->Yql t bs(YE bs)arr) ->YkX s bs bo ->Yql s bs bo arr ->YkX t bs bo/\Yql t bs bo arr.
Proof.
intros Lo Hi Frame E R.
pose proof(Frame(Yewt s bs bo arr Lo Hi E R))as T.
exact(conj(Yewr t bs bo arr Lo Hi T)(Yews t bs bo arr Lo Hi T)).
Qed.
  Lemma YqR {F}(u v:state 64 F)bs property:Yj v=Yj u ->YvE u bs property ->YvE v bs property.
Proof. intros E R;change(YvE(Yj v)bs property);rewrite E;exact R. Qed.
    Definition Ye3 {F}(s:state 64 F)bs arr:=Yql s bs(YE bs)arr.
  Definition name_in(names:list string)(f:mlstring):=existsb(fun k=>bool_decide(f=strlit k))names.
Definition row_readers:=name_in["htab_item";"u256_eq";"memeq"].
      End QuJ.
Module Qb6m.
Import Base Classical.
Import words.
Import panLang.
Import panSem panProps.
Import SourceSemantics Parameters.
Import Ast.
Import Qat QZ QJ QbY Qab Qh5 QN QT QaX QvP.
Import finite_map.
Import string.
Import mlstring.
Import Qa9 Qbi Qbm QaT Qat QJ Qef.
Import alignment.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Lemma Yewv spec:List.In spec(block_rows++[YaL]) ->record_offset spec+8<=80.
Proof.
intros H;repeat(destruct H as[<-|H];[vm_compute;intro X;discriminate X|]);destruct H.
Qed.
  Lemma Yeww {F}(s t:state 64 F)bs specs xs items: (forall spec,List.In spec specs ->Yl t bs(record_offset spec)=Yl s bs(record_offset spec)) ->List.Forall2(YaU t bs)specs xs ->List.Forall2(YaU s bs)specs items ->forall q,List.In q xs ->exists i,List.In i items/\Yo i=Yo q.
Proof.
intros Same X;revert Same items;induction X as[|spec x specs' xs' Rx X IH];intros Same items Y q Inq;[contradiction|].
inversion Y as[|sp i sps items' Ri Y' E1 E2];subst.
destruct Inq as[<-|Inq].
- exists i;split;[left;reflexivity|].
destruct Rx as((_&Gx) &_);destruct Ri as((_&Gi) &_).
rewrite(Same spec(or_introl eq_refl))in Gx;rewrite Gx in Gi;injection Gi as E;exact(eq_sym E).
- destruct(IH(fun sp I=>Same sp(or_intror I))items' Y' q Inq)as(j&Ij&E);exists j;split;[right;exact Ij|exact E].
Qed.
      End Qb6m.
Module Qb6n.
Import Base Classical.
Import words.
Import panLang.
Import panSem panProps.
Import SourceSemantics Parameters.
Import Ast.
Import Qau Qat QZ Qae QJ QQ QbY Qab Qad Qh5 Qaz QhN QN QT QaX QvP QG.
Import finite_map.
Import string.
Import mlstring.
Import Qa9 QuJ QcC QcF QcH Qau Qbi Qbm Qaz Qad QaT Qat QhN QU QJ Qef.
Import alignment.
Import Qb6m Qawq Q2U QaJ.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Lemma Yewx {F}(s:state 64 F)hp owns(G:word 64->N->Prop)rows:Ydn s hp(fun b n=>owns b n \/G b n)rows<->Ydn s hp owns rows/\(forall r,List.In r rows ->Yau G r).
Proof.
split.
- intros(Items&Pairs);split;[split;[|exact Pairs]|].
+intros r In;destruct(Items r In)as(Ready&A);split;[exact Ready|intros b n c k O S;exact(A b n c k(or_introl O)S)].
+intros r In b n c k Gb S;exact(proj2(Items r In)b n c k(or_intror Gb)S).
- intros((Items&Pairs) &Gap);split;[|exact Pairs].
intros r In;destruct(Items r In)as(Ready&A);split;[exact Ready|].
intros b n c k[O|Gb]S;[exact(A b n c k O S)|exact(Gap r In b n c k Gb S)].
Qed.
  Theorem Yewy {F}(s t:state 64 F)hp owns(G:word 64->N->Prop)r rows key value ret:YaB s hp r ->Ydn s hp owns(r::rows) ->(forall q,List.In q(r::rows) ->Yau G q) -> (forall q,List.In q rows ->Yo r<>Yo q) -> (forall b n,owns b n ->88<=w2n b/\24<=n/\w2n b+n<=w2n hp) ->(forall b n,G b n ->88<=w2n b/\24<=n/\w2n b+n<=w2n hp) -> (forall cell,YcI key(Yaw r)cell ->exists b n,Yop owns rows b n/\YD b n cell) ->w2n key+Yaw r<=dimword 64 ->Yn s hp ->aligned 3 hp ->w2n hp<=w2n Yy ->mapped s ->Ya s(strlit "t")(Yo r) ->Ya s(strlit "key")key ->Ya s(strlit "value")value ->evaluate(Yh guestFn_htab_set,s)=(Some(panSem.Return ret),t) ->exists stop new,Yn t stop/\aligned 3 stop/\w2n hp<=w2n stop<=w2n Yy/\ (Yd7 r new=r \/w2n hp<=w2n(array_keys new)) /\YaB t stop(Yd7 r new) /\ Ydn t stop owns(Yd7 r new::rows) /\(forall q,List.In q(Yd7 r new::rows) ->Yau G q) /\ forall b n a,Yop owns rows b n ->YD b n a ->memory t a=memory s a.
Proof.
intros Ready Grp Gap Different Bounds GBounds Query Fit H Ah Hi M T K V Run.
set(owns':=fun b n=>owns b n \/G b n).
assert(Grp':Ydn s hp owns'(r::rows))by exact(proj2(Yewx s hp owns G _)(conj Grp Gap)).
assert(Bounds':forall b n,owns' b n ->88<=w2n b/\24<=n/\w2n b+n<=w2n hp)by(intros b n[O|Gb];[exact(Bounds b n O)|exact(GBounds b n Gb)]).
assert(Query':forall cell,YcI key(Yaw r)cell ->exists b n,Yop owns' rows b n/\YD b n cell).
{ intros cell Q;destruct(Query cell Q)as(b&n&Os&C);exists b,n;split;[destruct Os as[O|(q&In&S)];[left;exact(or_introl O)|right;exists q;auto]|exact C]. }
destruct(YeGM s t hp owns' r rows key value ret Ready Grp' Different Bounds' Query' Fit H Ah Hi M T K V Run)as(stop&new&Ht&At&Range&Origin&Rd&Grp2&Frame).
destruct(proj1(Yewx t stop owns G _)Grp2)as(G1&G2).
exists stop,new;split;[exact Ht|split;[exact At|split;[exact Range|split;[exact Origin|split;[exact Rd|split;[exact G1|split;[exact G2|]]]]]]].
intros b n a Os C;apply(Frame b n a);[destruct Os as[O|(q&In&S)];[left;exact(or_introl O)|right;exists q;auto]|exact C].
Qed.
  Theorem Yewz {F}(initial start t:state 64 F)hp owns(G:word 64->N->Prop)dst rows src rv:mapped initial ->reached QG.entry_call initial(Yh guestFn_htab_union_into)start ->Ya start(strlit "src")(Yo src) ->Ya start(strlit "dst")(Yo dst) ->List.In src rows ->Yaw src=Yaw dst ->(forall q,List.In q rows ->Yo dst<>Yo q) -> (forall b n,owns b n ->88<=w2n b/\24<=n/\w2n b+n<=w2n hp) ->(forall b n,G b n ->88<=w2n b/\24<=n/\w2n b+n<=w2n hp) ->Yn start hp ->aligned 3 hp ->w2n hp<=w2n Yy ->YaB start hp dst ->Ydn start hp owns(dst::rows) ->(forall q,List.In q(dst::rows) ->Yau G q) ->evaluate(Yh guestFn_htab_union_into,start)=(Some(panSem.Return rv),t) ->exists h a,Yn t h/\aligned 3 h/\w2n hp<=w2n h<=w2n Yy/\ (Yd7 dst a=dst \/w2n hp<=w2n(array_keys a)) /\YaB t h(Yd7 dst a) /\ Ydn t h owns(Yd7 dst a::rows) /\(forall q,List.In q(Yd7 dst a::rows) ->Yau G q) /\ forall b n x,Yop owns rows b n ->YD b n x ->memory t x=memory start x.
Proof.
intros M Root Src Dst Peer Width Unique Bounds GBounds H Ah Hi Ready Grp Gap Run.
set(owns':=fun b n=>owns b n \/G b n).
assert(Bounds':forall b n,owns' b n ->88<=w2n b/\24<=n/\w2n b+n<=w2n hp)by(intros b n[O|Gb];[exact(Bounds b n O)|exact(GBounds b n Gb)]).
destruct(YeGR initial start hp owns' dst rows src M Root Src Dst Peer Width Unique Bounds' t rv H Ah Hi Ready(proj2(Yewx start hp owns G _)(conj Grp Gap))Run)as(h&a&Ht&At&Range&Origin&Rd&Grp2&Frame).
destruct(proj1(Yewx t h owns G _)Grp2)as(G1&G2).
exists h,a;split;[exact Ht|split;[exact At|split;[exact Range|split;[exact Origin|split;[exact Rd|split;[exact G1|split;[exact G2|]]]]]]].
intros b n x Os C;apply(Frame b n x);[destruct Os as[O|(q&In&S)];[left;exact(or_introl O)|right;exists q;auto]|exact C].
Qed.
  Theorem Yex0 {F}(s0 t:state 64 F)stop owns bs arr items members:let G:=fun(b:word 64)(n:N)=>b=YE bs/\n=Yds(YE bs)arr in(forall spec,List.In spec(block_rows++[YaL]) ->Yl t bs(record_offset spec)=Yl s0 bs(record_offset spec)) ->List.Forall2(YaU s0 bs)(block_rows++[YaL])items -> (forall i,List.In i items ->exists m,List.In m members/\Yo m=Yo i) ->Ydn t stop owns members ->(forall q,List.In q members ->Yau G q) ->Ye3 t bs arr.
Proof.
intros G Same Bind0 Cover Grp Gap hp' xs BindT ReadyT q Inq c k Seg.
destruct(Yeww s0 t bs _ xs items Same BindT Bind0 q Inq)as(i&Ii&Ai).
destruct(Cover i Ii)as(m&Im&Am).
assert(Eq:q=m).
{ apply(Yba t hp' stop q m(YaQ t hp' q(ReadyT q Inq))(proj1(proj1 Grp m Im)));congruence. }
subst q;exact(Gap m Im _ _ c k(conj eq_refl eq_refl)Seg).
Qed.
Import QuJ.
    End Qb6n.
Module Qwm.
Import Base Classical.
Import words.
Import panLang.
Import panSem panProps.
Import SourceSemantics Parameters.
Import Ast.
Import Qau Qat QZ Qae QJ Qaf QQ QbY Qab Qad Qh5 Qaz QhN QN QT QaX QvP QG.
Import finite_map.
Import string.
Import mlstring.
Import Qa9 Qkk QuJ Qau Qbi Qbm Qaz Qad Qaa QaT Qat QhN QJ Qfc Qef.
Import alignment.
Import Qb6m Q2U QaJ QuJ.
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
Import QN QT QQ QaQ Qad Qaa QiF Qef QJ Qaf Qnj QG Qha QgV Qae Qkb Qab.
Import alignment.
Import Qox QiP QmI Qpi Qpj QZ.
Import QaZ QrA Qau Qvg QZ4 QZI QaNF Qok Qkb QNJ Qb6n QpZ QbE QEH QO7 Qa0 Qag Qa6 Qdf Qb6m Qa9 Qat Qbm QaT QaX QJ.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Local Abbreviation union_body:=(Yh guestFn_htab_union_into).
Definition YEz(bs arr:word 64)(b:word 64)(n:N):Prop:=b=YE bs/\ n=Yds(YE bs)arr.
Definition Yex1 f:=negb(existsb(fun k=>bool_decide(f=strlit k))["state_init";"state_fresh_tx";"process_unchecked_system_transaction";
"process_checked_system_transaction";"process_transaction";"process_withdrawals";"execute_block";
"process_general_purpose_requests";"run_attempt";"attempt_l1";"attempt_l2";"attempt_l3";"attempt_l4";"attempt_l5";"attempt_l6";"attempt_l7";"verify_stateless_new_payload";"main"]).
Example union_keeps_records:forallb(Qag.entry_ok(strlit "ts")Yex1)(functions guestAst)=true/\ keeps_key(strlit "ts")Yex1 union_body=true/\keeps_key(strlit "bs")YdE union_body=true.
Proof. vm_compute;repeat split;reflexivity. Qed.
Lemma YDh spec:List.In spec tx_rows ->record_offset spec+8<=72.
Proof. intros H;repeat(destruct H as[<-|H];[vm_compute;intro X;discriminate X|]);destruct H. Qed.
  Definition Yh7 {F}(s:state 64 F)hp owns bs ts arr old others:=Yn s hp/\aligned 3 hp/\w2n hp<=w2n Yy/\ FLOOKUP(globals s)(strlit "bs")=Some(ValWord bs) /\FLOOKUP(globals s)(strlit "ts")=Some(ValWord ts) /\ List.Forall2(YaU s bs)(block_rows++[YaL])old/\ (forall spec,List.In spec tx_rows ->exists q,List.In q others/\YaU s ts spec q) /\ (forall r,List.In r old ->YaB s hp r) /\ Ydn s hp owns(old++others) /\List.NoDup(map Yo(old++others)) /\ (forall q,List.In q(old++others) ->Yau(YEz bs arr)q) /\ (forall b n,owns b n ->88<=w2n b/\24<=n/\w2n b+n<=w2n hp) /\ 88<=w2n(YE bs) /\w2n(YE bs)+24<=w2n arr+128/\w2n arr+128<=w2n hp/\ owns bs 80/\owns ts 72.
Definition Yex2(x y:table_instance):=Qat.Yo x=Qat.Yo y/\Yaw x=Yaw y/\Qat.table_stride x=Qat.table_stride y.
Lemma Yex3 {F}(s t:state 64 F)base specs xs ys: (forall spec,List.In spec specs ->memaddrs t(base+n2w(record_offset spec))%w=memaddrs s(base+n2w(record_offset spec))%w/\ Yl t base(record_offset spec)=Yl s base(record_offset spec)) ->List.Forall2(YaU s base)specs xs ->List.Forall2 Yex2 xs ys ->List.Forall2(YaU t base)specs ys.
Proof.
intros Same X;revert ys Same;induction X as[|spec x specs' xs' Rx X IH];intros ys Same Y;inversion Y as[|x' y xs'' ys' Sh Y' E1 E2];subst;constructor.
- destruct(Same spec(or_introl eq_refl))as(D&G);destruct Rx as((Dx&Gx) &Bx&Sx);destruct Sh as(A&B&C).
split;[split;[rewrite D;exact Dx|rewrite G,<-A;exact Gx]|split;[rewrite<-B;exact Bx|rewrite<-C;exact Sx]].
- exact(IH ys'(fun sp I=>Same sp(or_intror I))Y').
Qed.
Lemma Yex4 l:List.Forall2 Yex2 l l.
Proof. induction l;constructor;[repeat split|exact IHl]. Qed.
Theorem Yex5 {F}(initial s t:state 64 F)hp owns bs ts arr old others off bspec tspec:mapped initial ->reached QG.entry_call initial(Yy3 off)s ->List.In bspec(block_rows++[YaL]) ->record_offset bspec=off ->List.In tspec tx_rows ->record_offset tspec=off ->record_key_size tspec=record_key_size bspec ->Yh7 s hp owns bs ts arr old others ->evaluate(Yy3 off,s)=(None,t) ->exists h old',w2n hp<=w2n h/\Yh7 t h owns bs ts arr old' others.
Proof.
intros M At Ib Ob It Ot Wd(H&Ah&Hi&Bs&Ts&Bind&TxB&ReadyOld&Grp&ND&Gap&Bounds&KL&KR&Top&OB&OT)Run.
pose proof(YN _ _(proj1 M)_ _ At)as C.
destruct(Ybv s bs _ old bspec Bind Ib)as(pre&dst&post& -> &Rd).
destruct(TxB tspec It)as(src&Isrc&Rs).
pose proof Rd as((Dd&Sd) &Bd&Std);pose proof Rs as((Ds&Ss) &Bsr&Sts).
rewrite Ob in Sd,Dd;rewrite Ot in Ss,Ds.
destruct(YcQW s t off bs ts(Yo src)(Yo dst)C Bs Ts(conj Dd Sd)(conj Ds Ss)Run)as(en&fin&ret&Edge&Dst&Src&Fen&Eu&Ft).
assert(Root:reached QG.entry_call initial union_body en)by(eapply reached_child;[exact At|exact Edge]).
set(rows:=pre++post++others).
assert(InEq:forall x,List.In x((pre++dst::post)++others) <->List.In x(dst::rows)).
{ intros x;unfold rows;rewrite !List.in_app_iff;cbn[List.In];rewrite !List.in_app_iff;tauto. }
assert(Hen:Yn en hp)by(change(Yn(Yj en)hp);rewrite Fen;exact H).
assert(ReadyDst:YaB en hp dst).
{ change(YaB(Yj en)hp dst);rewrite Fen;apply ReadyOld;apply List.in_or_app;right;left;reflexivity. }
assert(GrpE:Ydn en hp owns(dst::rows)).
{ apply(YWk s en hp owns _ Fen);exact(YeXR s hp owns _ _ InEq Grp). }
assert(GapE:forall q,List.In q(dst::rows) ->Yau(YEz bs arr)q)by(intros q I;apply Gap;apply InEq;exact I).
assert(Peer:List.In src rows)by(unfold rows;rewrite !List.in_app_iff;tauto).
assert(Width:Yaw src=Yaw dst)by(rewrite Bsr,Bd;exact Wd).
assert(Unique:forall q,List.In q rows ->Yo dst<>Yo q).
{ intros q I E.
rewrite<-List.app_assoc,List.map_app in ND;cbn[List.app List.map]in ND.
apply List.NoDup_remove_2 in ND;apply ND.
rewrite E,<-List.map_app;apply List.in_map;unfold rows in I;rewrite List.map_app in*;exact I. }
assert(GB:forall b n,YEz bs arr b n ->88<=w2n b/\24<=n/\w2n b+n<=w2n hp).
{ intros b n(-> & ->);unfold Yds;lia. }
destruct(Yewz initial en fin hp owns(YEz bs arr)dst rows src ret M Root Src Dst Peer Width Unique Bounds GB Hen Ah Hi ReadyDst GrpE GapE Eu)as(h&a&Hf&Af&Range&_&ReadyNew&Grp2&Gap2&Frame).
destruct(evaluate_invariants _ _ _ _ Run)as(DomR&_&ByteR&_).
assert(MemT:forall x,memory t x=memory fin x)by(intros x;exact(f_equal(fun st=>memory st x)Ft)).
assert(MemE:forall x,memory en x=memory s x)by(intros x;exact(f_equal(fun st=>memory st x)Fen)).
assert(Keep:forall b n x,Yop owns rows b n ->YD b n x ->memory t x=memory s x).
{ intros b n x O W;rewrite MemT,(Frame b n x O W);exact(MemE x). }
assert(Slot:forall base len off',owns base len ->w2n base+len<=dimword 64 ->off'+8<=len ->memory t(base+n2w off')%w=memory s(base+n2w off')%w).
{ intros base len off' O Fit Small;apply(Keep base len);[left;exact O|].
destruct(Bounds base len O)as(Lo&_&Up).
unfold YD;rewrite Yq by(pose proof(w2n_lt hp);lia);lia. }
assert(BsT:FLOOKUP(globals t)(strlit "bs")=Some(ValWord bs)).
{ change(FLOOKUP(globals(Yj t))(strlit "bs")=Some(ValWord bs));rewrite Ft.
change(FLOOKUP(globals fin)(strlit "bs")=Some(ValWord bs)).
rewrite(Yao _ _(proj1 block_pointer_after_init)(union_body,en)(eq_trans(YN _ _(proj1 M)_ _ Root)eq_refl)(proj2(proj2 union_keeps_records))_ _ Eu).
change(FLOOKUP(globals(Yj en))(strlit "bs")=Some(ValWord bs));rewrite Fen;exact Bs. }
assert(TsT:FLOOKUP(globals t)(strlit "ts")=Some(ValWord ts)).
{ change(FLOOKUP(globals(Yj t))(strlit "ts")=Some(ValWord ts));rewrite Ft.
change(FLOOKUP(globals fin)(strlit "ts")=Some(ValWord ts)).
rewrite(Yao _ _(proj1 union_keeps_records)(union_body,en)(YN _ _(proj1 M)_ _ Root)(proj1(proj2 union_keeps_records))_ _ Eu).
change(FLOOKUP(globals(Yj en))(strlit "ts")=Some(ValWord ts));rewrite Fen;exact Ts. }
set(old':=pre++Yd7 dst a::post).
assert(InEq2:forall x,List.In x(Yd7 dst a::rows) <->List.In x(old'++others)).
{ intros x;unfold rows,old';rewrite !List.in_app_iff;cbn[List.In];rewrite !List.in_app_iff;tauto. }
assert(HT:Yn t h)by(change(Yn(Yj t)h);rewrite Ft;exact Hf).
exists h,old';split;[lia|].
split;[exact HT|split;[exact Af|split;[exact(proj2 Range)|split;[exact BsT|split;[exact TsT|split]]]]].
{ apply(Yex3 s t bs _(pre++dst::post)old');[|exact Bind|].
- intros spec I;split;[rewrite DomR;reflexivity|].
unfold Yl;apply(Slot bs 80);[exact OB|destruct(Bounds bs 80 OB);pose proof(w2n_lt hp);lia|exact(Yewv spec I)].
- unfold old';apply List.Forall2_app;[apply Yex4|constructor;[repeat split|apply Yex4]]. }
split.
{ intros spec I;destruct(TxB spec I)as(q&Iq& ((Dq&Gq) &Bq&Sq)).
exists q;split;[exact Iq|split;[split|split;[exact Bq|exact Sq]]].
- rewrite DomR;exact Dq.
- unfold Yl in*;rewrite(Slot ts 72);[exact Gq|exact OT|destruct(Bounds ts 72 OT);pose proof(w2n_lt hp);lia|exact(YDh spec I)]. }
split.
{ intros r I;unfold old' in I;apply List.in_app_or in I;destruct I as[I|[<-|I]].
2:{ change(YaB(Yj t)h(Yd7 dst a));rewrite Ft;exact ReadyNew. }
all:assert(Rr:YaB s hp r)by(apply ReadyOld;rewrite List.in_app_iff;cbn[List.In];tauto).
all:destruct Rr as(Base&W&Wide&Cont);split;[exact Base|split;[exact W|split;[exact Wide|]]].
all:apply(Ygu s t hp h _ _ _(table_lanes r)_ Cont(proj1 Range)W eq_refl DomR ByteR).
all:intros b n x Seg Cw;apply(Keep b n x);[right;exists r;split;[unfold rows;rewrite !List.in_app_iff;tauto|exact Seg]|exact Cw]. }
split;[apply(YeXR t h owns _ _ InEq2);exact(YWk fin t h owns _ Ft Grp2)|].
split.
{ unfold old';rewrite !List.map_app;cbn[List.map];rewrite !List.map_app in ND;cbn[List.map]in ND;exact ND. }
split;[intros q I;apply Gap2;apply InEq2;exact I|].
split;[intros b n O;destruct(Bounds b n O);lia|].
repeat split;try assumption;lia.
Qed.
Definition Yex6:=[seq_second;seq_second;seq_second;seq_second;seq_second].
Lemma YOo {F}(initial s u:state 64 F)off tail(r:prog 64):reached QG.entry_call initial(Seq(Yy3 off)tail)s ->child_run(Seq(Yy3 off)tail)s r u ->r=tail ->tail<>Yy3 off ->reached QG.entry_call initial(Yy3 off)s/\evaluate(Yy3 off,s)=(None,u).
Proof.
intros At E ->Ne;split;[eapply reached_child;[exact At|apply seq_left_run]|].
inversion E;subst;first[assumption|exfalso;apply Ne;congruence|exfalso;apply Ne;reflexivity].
Qed.
  Theorem Yex7 {F}(initial x y:state 64 F)hp owns bs ts arr old others:mapped initial ->reached QG.entry_call initial(Yh guestFn_merge_tx_into_block)x ->follows_route Yex6(Yh guestFn_merge_tx_into_block)x Yuo y ->Yh7 x hp owns bs ts arr old others ->exists h old',w2n hp<=w2n h/\Yh7 y h owns bs ts arr old' others.
Proof.
intros M At Route T0.
rewrite installed_union_order in At,Route;cbn[fold_right YT1]in At,Route.
destruct Route as(q1&u1&D1&E1&q2&u2&D2&E2&q3&u3&D3&E3&q4&u4&D4&E4&q5&u5&D5&E5&Q& <-).
cbn[descend]in D1;injection D1 as<-.
destruct(YOo initial x u1 24 _ _ At E1 eq_refl ltac:(vm_compute;discriminate))as(A1&R1).
destruct(Yex5 initial x u1 hp owns bs ts arr old others 24(Build_record_table 24 52 56 128)(Build_record_table 24 52 56 32)M A1 ltac:(cbn;tauto)eq_refl ltac:(cbn;tauto)eq_refl eq_refl T0 R1)as(h1&o1&L1&T1).
pose proof(reached_child _ _ _ _ _ _ At E1)as At1.
cbn[descend]in D2;injection D2 as<-.
destruct(YOo initial u1 u2 8 _ _ At1 E2 eq_refl ltac:(vm_compute;discriminate))as(A2&R2).
destruct(Yex5 initial u1 u2 h1 owns bs ts arr o1 others 8(Build_record_table 8 20 24 128)(Build_record_table 8 20 24 32)M A2 ltac:(cbn;tauto)eq_refl ltac:(cbn;tauto)eq_refl eq_refl T1 R2)as(h2&o2&L2&T2).
pose proof(reached_child _ _ _ _ _ _ At1 E2)as At2.
cbn[descend]in D3;injection D3 as<-.
destruct(YOo initial u2 u3 40 _ _ At2 E3 eq_refl ltac:(vm_compute;discriminate))as(A3&R3).
destruct(Yex5 initial u2 u3 h2 owns bs ts arr o2 others 40(Build_record_table 40 52 56 32)(Build_record_table 40 52 56 8)M A3 ltac:(cbn;tauto)eq_refl ltac:(cbn;tauto)eq_refl eq_refl T2 R3)as(h3&o3&L3&T3).
pose proof(reached_child _ _ _ _ _ _ At2 E3)as At3.
cbn[descend]in D4;injection D4 as<-.
destruct(YOo initial u3 u4 16 _ _ At3 E4 eq_refl ltac:(vm_compute;discriminate))as(A4&R4).
destruct(Yex5 initial u3 u4 h3 owns bs ts arr o3 others 16(Build_record_table 16 20 24 128)(Build_record_table 16 20 24 32)M A4 ltac:(cbn;tauto)eq_refl ltac:(cbn;tauto)eq_refl eq_refl T3 R4)as(h4&o4&L4&T4).
pose proof(reached_child _ _ _ _ _ _ At3 E4)as At4.
cbn[descend]in D5;injection D5 as<-.
destruct(YOo initial u4 u5 48 _ _ At4 E5 eq_refl ltac:(vm_compute;discriminate))as(A5&R5).
destruct(Yex5 initial u4 u5 h4 owns bs ts arr o4 others 48(Build_record_table 48 32 32 32)(Build_record_table 48 32 32 8)M A5 ltac:(cbn;tauto)eq_refl ltac:(cbn;tauto)eq_refl eq_refl T4 R5)as(h5&o5&L5&T5).
exists h5,o5;split;[lia|exact T5].
Qed.
Import Qfc QB3 Qab.
  Definition Yex8(p:prog 64):prog 64:=match p with Dec _ _ _ q=>q|_=>panLang.Skip end.
Definition storage_seq:=Yex8(Yex8(Yex8(Yex8 Yuo))).
Definition storage_loop:prog 64:=match storage_seq with Seq w _=>w|_=>panLang.Skip end.
Definition Yex9:prog 64:=match storage_seq with Seq _ r=>r|_=>panLang.Skip end.
Definition storage_body:prog 64:=match storage_loop with While _ b=>b|_=>panLang.Skip end.
Definition storage_guard:exp 64:=match storage_loop with While g _=>g|_=>panLang.Const(n2w 0)end.
Example storage_shapes: (exists k e q,Yuo=Dec k One e q/\(exists k2 e2 q2,q=Dec k2 One e2 q2/\(exists k3 e3 q3,q2=Dec k3 One e3 q3/\ (exists k4 e4,q3=Dec k4 One e4 storage_seq)))) /\ storage_seq=Seq storage_loop Yex9/\storage_loop=While storage_guard storage_body/\ Yex9=panLang.Return(panLang.Const(n2w 0)).
Proof. vm_compute;repeat split;repeat eexists;reflexivity. Qed.
  Theorem YexA {F}(root:prog 64)(start y z:state 64 F)(P:state 64 F->Prop)ret:code start=Yi ->reached root start Yuo y ->YHg root start P storage_body ->P(Yj y) ->evaluate(Yuo,y)=(Some(panSem.Return ret),z) ->P(Yj z).
Proof.
intros C R Body Py Run.
destruct storage_shapes as((k1&e1&q1&S1&k2&e2&q2&S2&k3&e3&q3&S3&k4&e4&S4) &Sq&Sl&Se).
rewrite S1 in R,Run.
destruct(declaration_return_frame _ _ _ _ _ _ _ _ _ R Run)as(v1&l1&_&_&R1&E1& ->).
rewrite S2 in R1,E1.
destruct(declaration_return_frame _ _ _ _ _ _ _ _ _ R1 E1)as(v2&l2&_&_&R2&E2& ->).
rewrite S3 in R2,E2.
destruct(declaration_return_frame _ _ _ _ _ _ _ _ _ R2 E2)as(v3&l3&_&_&R3&E3& ->).
rewrite S4 in R3,E3.
destruct(declaration_return_frame _ _ _ _ _ _ _ _ _ R3 E3)as(v4&l4&_&_&R4&E4& ->).
rewrite Sq in R4,E4.
assert(RL:reached root start storage_loop(set_var k4 v4(set_var k3 v3(set_var k2 v2(set_var k1 v1 y)))))by(eapply reached_child;[exact R4|apply seq_left_run]).
pose proof(Ybl8 root start P storage_guard storage_body Body)as LoopFrame;rewrite<-Sl in LoopFrame.
rewrite evaluate_eqn in E4;cbn[evaluate_body]in E4;rewrite fix_clock_evaluate in E4.
destruct(evaluate(storage_loop,set_var k4 v4(set_var k3 v3(set_var k2 v2(set_var k1 v1 y)))))as[[out|]u]eqn:Loop.
- injection E4 as -> <-.
change(P(Yj u));exact(LoopFrame _ _ _ RL Loop Logic.I Py).
- pose proof(LoopFrame _ _ _ RL Loop Logic.I Py)as Pu.
rewrite Se in E4;rewrite evaluate_eqn in E4;cbn[evaluate_body eval]in E4;injection E4 as _<-.
exact Pu.
Qed.
Import Qvg Qbw.
  Definition YexB(others:list table_instance)(v:word 64):=exists q,List.In q others/\Qat.Yo q=v.
Definition YexC {F} owns bs ts arr(s:state 64 F):=exists h old others,Yh7 s h owns bs ts arr old others/\ (exists bouter,Yl s bs 32=panSem.Word bouter/\YmE s bouter(YexB others)) /\ (exists outer,Yl s ts 32=panSem.Word outer/\YmE s outer(YexB others)).
  Definition YexD {F} owns bs ts arr(s:state 64 F):=exists x,Yj x=Yj s/\YexC owns bs ts arr x.
Lemma YexE {F}(s:state 64 F)h owns bs ts arr old others:Yh7 s h owns bs ts arr old others ->Ye3 s bs arr.
Proof.
intros(_&_&_&_&_&Bind&_&_&Grp&_&Gap&_).
apply(Yex0 s s h owns bs arr old(old++others)(fun _ _=>eq_refl)Bind).
- intros i I;exists i;split;[apply List.in_or_app;left;exact I|reflexivity].
- exact Grp.
- exact Gap.
Qed.
  Theorem merge_rows {F}(initial x y z:state 64 F)hp owns bs ts arr old others ret:mapped initial ->reached QG.entry_call initial(Yh guestFn_merge_tx_into_block)x ->follows_route Yex6(Yh guestFn_merge_tx_into_block)x Yuo y ->Yh7 x hp owns bs ts arr old others -> (forall h old' others',Yh7 y h owns bs ts arr old' others' -> (exists bouter,Yl y bs 32=panSem.Word bouter/\YmE y bouter(YexB others')) /\ (exists outer,Yl y ts 32=panSem.Word outer/\YmE y outer(YexB others'))) ->YHg(Yh guestFn_merge_tx_into_block)x(YexD owns bs ts arr)storage_body ->evaluate(Yuo,y)=(Some(panSem.Return ret),z) ->Ye3 z bs arr.
Proof.
intros M At Route T0 Seed Iter Run.
destruct(Yex7 initial x y hp owns bs ts arr old others M At Route T0)as(h&old' &_&Ty).
assert(Iy:YexD owns bs ts arr(Yj y)).
{ exists y;split;[reflexivity|exists h,old',others;split;[exact Ty|exact(Seed h old' others Ty)]]. }
pose proof(YexA _ x y z _ ret(YN _ _(proj1 M)_ _ At)(YdD _ _ _ _ _ Route)Iter Iy Run)as(w&Fw&h' &o&ot&Tw&_).
apply(YqR w z bs _(eq_sym Fw)).
exact(YexE w h' owns bs ts arr o ot Tw).
Qed.
End Qwm.
Module Qb6o.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import lemmas.
Import Parameters.
Import alignment.
Import Qat QaQ QbU Qcv QG QQ QT QN QJ QY Qab QU QdO QavI Qef.
Open Scope N_scope.
Import QaR QLc QaT Qas QaJ Qek QZ QazY QazZ Qaza QOQ QeN Q7I Qazb.
Theorem YexF {F}(start en b x u z:state 64 F)bs pl rows n bo arr tx log buf pivot dir msg fence first floor owns packet bytes f(vs:list(panSem.v 64))cmd ls rt rv:mapped start ->base_addr start=n2w sourceBase ->reached QG.entry_call start YaY en ->List.In(f,cmd)Yqi ->lookup_code Yi f vs=Some(cmd,(ls,rt)) ->reached YaY en Ybb b ->reached Ybb b YbX x ->reached YbX x cmd u ->evaluate(cmd,u)=(Some(panSem.Return rv),z) ->Y7 u bs tx msg fence first owns ->YAv u bs pl rows n bo arr tx log buf pivot dir floor packet bytes ->Yak x bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first -> (forall aw,Ya x(strlit "aw")aw ->Yl x tx 16=Word aw) ->YnD x u tx -> (forall cell,104<=w2n cell ->w2n cell+8<=floor ->memory z cell=memory u cell) /\ YnD u z tx.
Proof.
intros M Base Root Target Look Build Scan At Run Tables Cat Rx Capture Retained.
assert(Names:List.In f(map strlit["add_balance_change";"add_nonce_change";"add_code_change";"bal_remove_change"])).
{ change(List.In f(map fst Yqi));apply in_map_iff;exists(f,cmd);auto. }
pose proof(reached_trans _ _ _ _ _ _ Scan At)as Here.
assert(Operand:forall key,Ya u(strlit "addr")key ->exists r h,Ycg 20(YV r)key/\Ybl u h r/\Yl u tx 16=Word(Yo r)).
{ intros key K;destruct(YeZG start x u f cmd key bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first(proj1 M) (reached_trans _ _ _ _ _ _ Root(reached_trans _ _ _ _ _ _ Build Scan))Target At K Capture Rx)as(h&r&Ptr&Row&Field&Width&Words).
destruct(YeZH x u bs tx msg fence first owns Tables Retained h r Ptr Row Field Width)as(top&Now&Slot);exists r,top;auto.
}
assert(Keep:forall cell,((104<=w2n cell/\w2n cell+8<=floor) \/YeZJ u tx cell) ->memory z cell=memory u cell).
{ intros cell Choice;refine(YeZ5 start en b u z bs pl rows n bo arr tx log buf cell dir msg fence first floor owns packet bytes f vs cmd ls rt rv M Base Root Names Look Build Here Run Tables _ Operand).
destruct Choice as[(Low&End)|Header];[exact(YeZF u bs pl rows n bo arr tx log buf pivot dir floor packet bytes cell Cat Low End)|exact(YeZK u bs pl rows n bo arr tx log buf pivot dir floor packet bytes cell Cat Header)]. }
split;[intros cell Low End;apply Keep;auto|split].
- unfold Yl;apply Keep;right;left;reflexivity.
- intros aw off0 off Occ;unfold Yl;apply Keep;right;right;exists aw,off;auto.
Qed.
End Qb6o.
Module Qb6p.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import lemmas.
Import Parameters.
Import alignment.
Import Qat QaQ QT QJ Qab QdO QGx QavI Qki Qef.
Open Scope N_scope.
Import QaT Qas QOQ QeN.
Import Qaww SiteTracker Qfc.
Definition YexG:=map strlit["idx_start_account";"get_code"].
Definition account_scan_writer f:=Ysy YexG f||Ysy(map fst Yqi)f.
Example checked_account_scan_writers:checked_frame_control(fun _=>false)(fun f=>Ysy scan_readers f||account_scan_writer f)YbX=true.
Proof. vm_compute;reflexivity. Qed.
End Qb6p.
Module Qb6q.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import lemmas.
Import Parameters.
Import alignment.
Import Qae Qat QaQ QbU Qcv QG QQ QT QN QJ Qaf QY Qab QU QdO QavI Qef.
Open Scope N_scope.
Import QaT Qas QaJ Qek QZ Qaza QOQ QeN Q7I Qht Qb44 QfO Qw6 Qav8 Qb5 Qazc Qag.
Theorem YexH {F}(start en b x u z:state 64 F)bs pl rows n bo arr tx log buf pivot dir msg fence first floor owns packet bytes f(vs:list(panSem.v 64))cmd ls rt rv:mapped start ->base_addr start=n2w sourceBase ->reached QG.entry_call start YaY en ->List.In(f,cmd)Yqi ->lookup_code Yi f vs=Some(cmd,(ls,rt)) ->reached YaY en Ybb b ->reached Ybb b YbX x ->reached YbX x cmd u ->evaluate(cmd,u)=(Some(panSem.Return rv),z) ->registered_scan_tables u bs pl rows n bo arr tx log buf pivot dir floor packet bytes msg fence first owns ->YbA u msg ->Yak x bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first -> (forall aw,Ya x(strlit "aw")aw ->Yl x tx 16=Word aw) ->YnD x u tx ->YbA z msg.
Proof.
intros M Base Root Target Look Build Scan At Run Init Stable Rx Capture Retained.
pose proof(proj1 Init)as Tables.
assert(Names:List.In f(map strlit["add_balance_change";"add_nonce_change";"add_code_change";"bal_remove_change"])).
{ change(List.In f(map fst Yqi));apply in_map_iff;exists(f,cmd);auto. }
pose proof(reached_trans _ _ _ _ _ _ Scan At)as Here.
assert(Operand:forall key,Ya u(strlit "addr")key ->exists r h,Ycg 20(YV r)key/\Ybl u h r/\Yl u tx 16=Word(Yo r)).
{ intros key K;destruct(YeZG start x u f cmd key bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first(proj1 M) (reached_trans _ _ _ _ _ _ Root(reached_trans _ _ _ _ _ _ Build Scan))Target At K Capture Rx)as(h&r&Ptr&Row&Field&Width&Words).
destruct(YeZH x u bs tx msg fence first owns Tables Retained h r Ptr Row Field Width)as(top&Now&Slot);exists r,top;auto.
}
destruct Init as(_&hp&parts&records&zones&old&fresh&index&H&Dir&Bl&Tr&G&Strong&Sep&Name&Width&Order&Ready&Apart&Scratch&Safe&Floor&Bound&Regions& (Packet&Heat) &IX).
destruct Tables as(h&os&fs&ws&Ph&Al&Max&BL&TL&MF&Fst&Limit&Bs&Ts&Block&Tx&Warm&Gr&More).
unfold Yn in H,Ph;rewrite H in Ph;injection Ph as<-.
pose proof(YeZU u tx hp old fresh _ parts records zones Tr G Sep Operand)as Addr.
destruct(YeZL start en b u z hp dir parts records zones f vs cmd ls rt rv M Base Root Target Look Build Here Run Dir Al ltac:(lia)Addr)as(top&more&rs&zs&Grow&Step&End&Keep).
assert(Key:keeps_key(Yag false)YeCq cmd=true).
{ destruct Names as[<-|[<-|[<-|[<-|[]]]]];first[lookup_merge_table_body Look(Yh guestFn_add_balance_change)|lookup_merge_table_body Look(Yh guestFn_add_nonce_change)|lookup_merge_table_body Look(Yh guestFn_add_code_change)|lookup_merge_table_body Look(Yh guestFn_bal_remove_change)];reflexivity. }
pose proof(YN _ _(proj1 M)_ _(reached_trans _ _ _ _ _ _ Root(reached_trans _ _ _ _ _ _ Build Here)))as Code.
assert(R:forall q,List.In q ws ->Ybl u hp q)by(intros q I;exact(proj1(proj1 Gr q(in_or_app _ _ _(or_intror I))))).
destruct(evaluate_invariants _ _ _ _ Run)as(Dom&_&Byte&_).
refine(Yeoi u z msg hp top index ws Stable H ltac:(lia)(proj1 Grow)Name(Yao _ _ vector_index_closed(cmd,u)Code Key _ _ Run)Ready Warm R Dom Byte _ _ _).
- intros a C;exact(Keep msg 176 a(proj1 Heat)C).
- intros p k a Seg C;exact(Keep p k a(Safe p k Seg)C).
- intros r I p k a Seg C;exact(Keep p k a(YeZQ u hp parts records zones msg Heat ws Warm R r I p k Seg)C).
Qed.
End Qb6q.
Module Qb6r.
Import Qas.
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
Import QaX Qae.
Import SourceSemantics.
Import QaT.
Local Opaque guestAst Yi.
Import lemmas.
Import QhI QbY Qab Qbi Qat QfS Qa9.
Import alignment.
Import alignment.
Import Qb5 QaD Qas QzS Qab Qht.
Local Abbreviation allocation:=(YhT false).
Import Qpl Qht.
Lemma YmU {F}(s t:state 64 F)msg:Yj t=Yj s ->YbA s msg ->YbA t msg.
Proof.
intros Frame S hp ix H N R b k Seg.
assert(To:forall h r,YaB t h r ->YaB s h r).
{ intros h r(L&W&Wide&Live);split;[exact L|split;[exact W|split;[exact Wide|]]].
refine(Ygu t s h h _ _ _(table_lanes r)_ Live(N.le_refl _)W eq_refl _ _ _); [exact(f_equal(@memaddrs 64 F)(eq_sym Frame))|exact(f_equal(@be 64 F)(eq_sym Frame))|intros;exact(f_equal(fun z=>memory z _)(eq_sym Frame))]. }
assert(B:Yn s hp)by(change(Yn(Yj s)hp);rewrite<-Frame;exact H).
assert(G:FLOOKUP(globals s)(Yag false)=Some(ValWord(Yo ix)))by(change(FLOOKUP(globals(Yj s))(Yag false)=Some(ValWord(Yo ix)));rewrite<-Frame;exact N).
destruct(S hp ix B G(To _ _ R)b k Seg)as(M&A);split;[exact M|].
intros warm r p len Bind I(L&W&Wide&Live)Piece.
apply(A warm r p len);[|exact I| |exact Piece].
- change(List.Forall2(YaU(Yj s)msg)message_access_rows warm);rewrite<-Frame;exact Bind.
- split;[exact L|split;[exact W|split;[exact Wide|]]].
refine(Ymt t s hp hp _ _ _(table_lanes r)_ Live(N.le_refl _)W eq_refl _ _ _); [exact(f_equal(@memaddrs 64 F)(eq_sym Frame))|exact(f_equal(@be 64 F)(eq_sym Frame))|intros;exact(f_equal(fun z=>memory z _)(eq_sym Frame))].
Qed.
End Qb6r.
Module Qlq.
Import list.
Import pan_commonProps.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Open Scope N_scope.
Import alignment.
Import Qat QeX QfS QaT Qa9 QT QJ QaQ QaR QiN QdO Qas.
Import Base.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import QT QiN Qab QJ.
Open Scope N_scope.
Import Qa9 QaR QlO QCf QfO Qw6 Qk3.
Definition Yd2 {F}(s:state 64 F)bs pl rows n bo arr tx log buf cell dir floor packet bytes msg fence first owns(extra:word 64 ->(word 64->N->Prop)->(word 64->Prop)->YAR->Prop):=Y7 s bs tx msg fence first owns/\YXx s bs pl rows n bo arr tx log buf cell dir floor packet bytes(fun hp parts records zones=>(YcP parts records zones packet bytes/\YC0 s hp parts records zones msg) /\extra hp parts records zones).
Lemma YdV {F}(s:state 64 F)bs pl rows n bo arr tx log buf cell dir floor packet bytes msg fence first owns extra:Yd2 s bs pl rows n bo arr tx log buf cell dir floor packet bytes msg fence first owns extra ->registered_scan_tables s bs pl rows n bo arr tx log buf cell dir floor packet bytes msg fence first owns.
Proof.
intros(T&hp&parts&records&zones&old&fresh&index&A&B&C&D&E&F1&G&H&I&J&K&L&M&N1&O&P&Q& (Heat&_) &IX).
split;[exact T|exists hp,parts,records,zones,old,fresh,index];do 18(split;[assumption|]);exact IX.
Qed.
End Qlq.
Module Q4X.
Import list.
Import pan_commonProps.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Open Scope N_scope.
Import alignment.
Import Qat Qbi Qa0 QfS Qae QaJ QaD QaT Qa9 QT QJ QaQ Qbh QaR QiN QdO Qbm QbE Qdq Qas.
Import Base.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import QaD QT QiN QeR Qab QJ QaJ Qae Qad.
Open Scope N_scope.
Import Qbh Qbi Qbm QbE Qdq Qa0 Qa9 QaR.
Theorem YexI {F}(s t:state 64 F)bs tx msg fence first hp stop owns:Y7 s bs tx msg fence first owns ->Yn s hp ->Yn t stop ->aligned 3 stop ->w2n hp<=w2n stop<=w2n Yy ->FLOOKUP(globals t)(strlit "bs")=FLOOKUP(globals s)(strlit "bs") ->FLOOKUP(globals t)(strlit "ts")=FLOOKUP(globals s)(strlit "ts") ->memaddrs t=memaddrs s ->be t=be s -> (forall old fresh warm,List.Forall2(YaU s bs)(block_rows++[YaL])old ->List.Forall2(YaU s tx)tx_rows fresh ->List.Forall2(YaU s msg)message_access_rows warm ->Ydn s hp owns((old++fresh)++warm) ->forall a,Yi1 bs tx msg((old++fresh)++warm)a ->memory t a=memory s a) ->Y7 t bs tx msg fence first owns.
Proof.
intros(h&old&fresh&warm&H&Ah&Hi&BsFit&TxFit&Floor&Top&First&Bs&Ts&Block&Tx&Warm&Gr&Unique&Bounds)Ptr Stop Al Span BG TG Dom Byte Write.
unfold Yn in Ptr,H;rewrite Ptr in H;injection H as<-.
pose proof(Write old fresh warm Block Tx Warm Gr)as Keep.
exists stop,old,fresh,warm.
split;[exact Stop|split;[exact Al|split;[lia|split;[exact BsFit|split;[exact TxFit|split;[exact Floor|split;[exact Top|split;[lia|]]]]]]]].
split;[rewrite BG;exact Bs|split;[rewrite TG;exact Ts|]].
split.
- apply(transfer_table_bindings s t bs _ _ 80 ltac:(pose proof(w2n_lt hp);lia));[|split;[exact Dom|intros x V;apply Keep;left;exact V]|exact Block].
intros row I;apply in_app_or in I as[I|[<-|[]]];[exact(YjB _ _ block_rows_checked _ I)|reflexivity].
- split.
+apply(transfer_table_bindings s t tx _ _ 72 ltac:(pose proof(w2n_lt hp);lia));[|split;[exact Dom|intros x V;apply Keep;right;left;exact V]|exact Tx].
intros row I;unfold tx_rows in I;cbn[List.In]in I;repeat destruct I as[<-|I];try contradiction;reflexivity|| (vm_compute;discriminate).
+split.
*apply(transfer_table_bindings s t msg _ _ 176 ltac:(pose proof(w2n_lt hp);lia));[|split;[exact Dom|intros x V;apply Keep;right;right;left;exact V]|exact Warm].
intros row[<-|[<-|[]]];vm_compute;discriminate.
*split;[|split;[exact Unique|intros b len O;specialize(Bounds b len O);lia]].
apply(YlZ s t hp stop _ _ Gr(proj1 Span)Dom Byte);intros r b len a I Seg Word.
apply Keep;right;right;right;exists r,b,len;auto.
Qed.
End Q4X.
Module QTp.
Import list.
Import pan_commonProps.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import QZ.
Open Scope N_scope.
Import alignment.
Import Qat Qa0 Qau QfS Qae QaT Qa9 QQ QT QJ QZ QaQ Qb5 Qld QeB Qbh QaR QiN QdO Qbm QbE Qdq Qas.
Import Base.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import QZ QT Qaa QiN QeR QQ Qab QJ Qau Qae Qad.
Open Scope N_scope.
Import Qbh Qbm QbE Qdq Qa0 Qa9 QaR QqA QlO QCf QfO Qw6 QWs QeR Qpl QMF Qlq.
Definition YwK {F}(s:state 64 F)bs pl rows n bo arr tx log buf cell dir floor packet bytes msg fence first owns(X:word 64->N->Prop):=Yd2 s bs pl rows n bo arr tx log buf cell dir floor packet bytes msg fence first owns(fun hp parts records zones=>forall b len,YeW s hp dir parts records zones b len ->X b len:Prop).
Lemma YexJ {F}(s:state 64 F)bs pl rows n bo arr tx log buf cell dir floor packet bytes msg fence first owns(X:word 64->N->Prop)hp:registered_scan_tables s bs pl rows n bo arr tx log buf cell dir floor packet bytes msg fence first owns ->Yn s hp -> (forall parts records zones,YcW s hp dir parts records zones ->forall b len,YeW s hp dir parts records zones b len ->X b len) ->YwK s bs pl rows n bo arr tx log buf cell dir floor packet bytes msg fence first owns X.
Proof.
intros(T&h&parts&records&zones&old&fresh&index&A&B&C&D&E&F1&G&H&I&J&K&L&M&N1&O&P&Q&Heat&IX)Ptr Cover.
unfold Yn in A,Ptr;rewrite Ptr in A;injection A as<-.
split;[exact T|exists hp,parts,records,zones,old,fresh,index];do 17(split;[assumption|]);split;[exact(conj Heat(Cover _ _ _ B))|exact IX].
Qed.
Theorem YexK {F}(s t:state 64 F)bs pl rows n bo arr tx log buf cell dir floor packet(stop:word 64)msg fence first hp top(owns X:word 64->N->Prop):mapped s ->YwK s bs pl rows n bo arr tx log buf cell dir floor packet(w2n stop-w2n packet)msg fence first owns X ->Yn s hp ->Yn t top ->aligned 3 top ->w2n hp<=w2n top<=w2n Yy ->Yj7 s bs tx msg owns X -> (forall ix,FLOOKUP(globals s)(Yag false)=Some(ValWord(Yo ix)) ->YaB s hp ix ->forall b n,YV ix b n ->X b n) -> (forall k,List.In k[strlit "bs";strlit "ts";strlit "bal_accounts";Yag false] ->FLOOKUP(globals t)k=FLOOKUP(globals s)k) ->memaddrs t=memaddrs s ->be t=be s ->(forall b n a,X b n ->YD b n a ->memory t a=memory s a) ->YwK t bs pl rows n bo arr tx log buf cell dir floor packet(w2n stop-w2n packet)msg fence first owns X.
Proof.
intros M(Tables&h0&parts&records&zones&old&fresh&index&H0&Dir&B&T&Group&Strong&Sep&Name&Width&Start&Ready&Apart&Scratch&Safe&Floor&Bound&Regions& (Heat0&DirCover) &IX)H Stop Al Span Cover IxCover G Dom Byte Keep.
destruct Heat0 as(Packet&Heat).
unfold Yn in H0,H;rewrite H in H0;injection H0 as<-.
pose proof Tables as(h&os&fs&ws&Ptr&_&Max&Bl&Tr&Fence&Msg&Top&_).
unfold Yn in Ptr;rewrite H in Ptr;injection Ptr as<-.
destruct(YBr s bs tx msg fence first hp owns Tables H)as(os0&fs0&ws0&Block&Tx&Warm&Gr&Recover).
assert(Read:forall a,Yi1 bs tx msg((os0++fs0)++ws0)a ->memory t a=memory s a).
{ intros a C;destruct(Cover hp os0 fs0 ws0 H Block Tx Warm Gr a C)as(b&n' &O&Word);exact(Keep b n' a O Word). }
assert(RowWords:forall r,List.In r((os0++fs0)++ws0) ->forall b n a,YV r b n ->YD b n a ->memory t a=memory s a).
{ intros r I b k a Seg Word;apply Read;right;right;right;exists r,b,k;auto. }
assert(BoEq:old=os0).
{ apply(Yif s hp hp bs _ _ _ B Block);intros r I;[exact(proj1(proj1 Group r(in_or_app _ _ _(or_introl I))))|exact(proj1(proj1 Gr r(in_or_app _ _ _(or_introl(in_or_app _ _ _(or_introl I))))))]. }
assert(TxEq:fresh=fs0).
{ apply(Yif s hp hp tx _ _ _ T Tx);intros r I;[exact(proj1(proj1 Group r(in_or_app _ _ _(or_intror I))))|exact(proj1(proj1 Gr r(in_or_app _ _ _(or_introl(in_or_app _ _ _(or_intror I))))))]. }
subst os0 fs0.
assert(FKeep:forall b n a,(b=bs/\n=80 \/b=tx/\n=72 \/b=msg/\ n=176) ->YD b n a ->memory t a=memory s a).
{ intros b k a[[-> ->]|[[-> ->]|[-> ->]]]W;apply Read;unfold Yi1;tauto. }
assert(Full:Y7 t bs tx msg fence first owns).
{ apply(Recover t top Stop Al Span(G(strlit "bs")ltac:(cbn;tauto)) (G(strlit "ts")ltac:(cbn;tauto))Dom Byte).
intros a[C|[C|[C|(r&base&k&I&S&C)]]];[apply(FKeep _ _ _(or_introl(conj eq_refl eq_refl))C)|apply(FKeep _ _ _(or_intror(or_introl(conj eq_refl eq_refl)))C)|apply(FKeep _ _ _(or_intror(or_intror(conj eq_refl eq_refl)))C)|exact(RowWords r I base k a S C)]. }
assert(Dt:YcW t top dir parts records zones).
{ eapply(YqC s t hp top dir parts parts records zones Dir M Dom Byte Stop(proj1 Span) (or_introl eq_refl) (G(strlit "bal_accounts")ltac:(cbn;tauto))).
intros b k Piece a Word;exact(Keep b k a(DirCover b k Piece)Word). }
assert(Move:forall r,YaB s hp r ->(forall b k a,YV r b k ->YD b k a ->memory t a=memory s a) ->YaB t top r).
{ intros r(Base&W&Wide&Live)Kept;split;[exact Base|split;[exact W|split;[exact Wide|]]].
exact(Ygu s t hp top _ _ _(table_lanes r)_ Live(proj1 Span)W eq_refl Dom Byte Kept). }
assert(Ix:YaB t top index).
{ apply(Move index Ready);intros b k a Seg Word;exact(Keep b k a(IxCover index Name Ready b k Seg)Word). }
assert(HeatT:YC0 t top parts records zones msg).
{ split;[exact(proj1 Heat)|exists ws0;split].
- apply(transfer_table_bindings s t msg _ _ 176 ltac:(pose proof(w2n_lt hp);lia));[|exact(conj Dom(fun a=>FKeep _ _ a(or_intror(or_intror(conj eq_refl eq_refl)))))|exact Warm].
intros row[<-|[<-|[]]];vm_compute;discriminate.
- intros r I;pose proof(proj1(proj1 Gr r(in_or_app _ _ _(or_intror I))))as R.
split;[|exact(YeZQ s hp parts records zones msg Heat ws0 Warm(fun q J=>proj1(proj1 Gr q(in_or_app _ _ _(or_intror J))))r I)].
destruct R as(Base&W&Wide&Live);split;[exact Base|split;[exact W|split;[exact Wide|]]].
exact(Ymt s t hp top _ _ _(table_lanes r)_ Live(proj1 Span)W eq_refl Dom Byte(fun b k a=>RowWords r(in_or_app _ _ _(or_intror I))b k a)). }
split;[exact Full|exists top,parts,records,zones,old,fresh,index];do 18(split;[shelve|]);exact IX. Unshelve. all:try assumption;try lia.
- apply(transfer_table_bindings s t bs _ _ 80 ltac:(pose proof(w2n_lt hp);lia));[|exact(conj Dom(fun a=>FKeep _ _ a(or_introl(conj eq_refl eq_refl))))|exact B].
intros spec I;apply in_app_or in I as[I|[<-|[]]];[exact(YjB _ _ block_rows_checked _ I)|reflexivity].
- apply(transfer_table_bindings s t tx _ _ 72 ltac:(pose proof(w2n_lt hp);lia));[|exact(conj Dom(fun a=>FKeep _ _ a(or_intror(or_introl(conj eq_refl eq_refl)))))|exact T].
intros spec I;unfold tx_rows in I;cbn[List.In]in I;repeat destruct I as[<-|I];try contradiction;reflexivity|| (vm_compute;discriminate).
- eapply YlZ;[exact Group|exact(proj1 Span)|exact Dom|exact Byte|intros r b k a I;exact(RowWords r(in_or_app _ _ _(or_introl I))b k a)].
- intros r I Case;apply Move;[apply(Strong r I)|exact(RowWords r(in_or_app _ _ _(or_introl I)))].
destruct Case as[Old|(i&Off&Slot)];[now left|right;exists i;split;[exact Off|]].
unfold Yl in*;rewrite<-Slot;symmetry;apply(FKeep tx 72 _(or_intror(or_introl(conj eq_refl eq_refl)))).
unfold YD;assert(i+8<=72)by(cbn in Off;lia);rewrite Yq by(pose proof(w2n_lt hp);lia);lia.
- rewrite G by(cbn;tauto);exact Name.
- split;[exact(conj Packet HeatT)|].
intros b len Piece;apply DirCover;apply(YxF s t hp top dir parts parts records zones Dir);[|exact Piece].
intros b0 k Q a C;exact(Keep b0 k a(DirCover b0 k Q)C).
Qed.
End QTp.
Module Qb6s.
Import list.
Import pan_commonProps.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import QZ.
Open Scope N_scope.
Import alignment.
Import Qat Qau QfS Qae QaD QaT Qa9 QT QJ QZ QaQ Qb5 Qbh QaR QiN QdO QbE Qas.
Import Base.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import QaD QZ QT Qaa QiN QeR Qab QJ Qau Qae.
Open Scope N_scope.
Import Qbh QbE Qa9 QaR QlO QCf QfO QeR Qb3 QMF QaT Q7I Qb44 Qht.
Theorem YexL {F}(s t:state 64 F)bs tx msg fence first owns X:Y7 s bs tx msg fence first owns ->Yj7 s bs tx msg owns X -> (forall b n a,X b n ->YD b n a ->memory t a=memory s a) ->YnD s t tx.
Proof.
intros(hp&os&fs&ws&H&Al&Max&Bl&Tr&Fence&After&Top&_&_&Block&Rows&Warm&Group&_)Cover Keep.
assert(Read:forall a,Yi1 bs tx msg((os++fs)++ws)a ->memory t a=memory s a).
{ intros a C;destruct(Cover hp os fs ws H Block Rows Warm Group a C)as(b&n&O&W);exact(Keep b n a O W). }
split;[unfold Yl;apply Read;right;left;unfold YD;rewrite Yq by(pose proof(w2n_lt hp);lia);lia|].
intros aw Slot off I;set(spec:=Build_record_table 16 20 24 32).
destruct(Ybv s tx _ _ spec Rows ltac:(right;left;reflexivity))as(xs&q&ys&Eq& (_&Field) &Width&Str).
change(Yl s tx 16=Word(Yo q))in Field;rewrite Slot in Field;injection Field as ->.
assert(Member:List.In q((os++fs)++ws))by(apply in_or_app;left;apply in_or_app;right;rewrite Eq;apply in_elt).
destruct(proj1 Group q Member)as((Base&W&Wide&Live) &Apart).
assert(Seg:YV q(Yo q)88)by(left;auto).
pose proof(YcE s hp _ _ _ _ Live Base Wide _ _ Seg)as(_&_&End).
unfold Yl;apply Read;right;right;right;exists q,(Yo q),88;split;[exact Member|split;[exact Seg|]].
assert(off+8<=88)by(cbn in I;lia);unfold YD;rewrite Yq by(pose proof(w2n_lt hp);lia);lia.
Qed.
Theorem YexM {F}(s t:state 64 F)bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first hp(top:word 64)X:let owns:=Yai(YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop in registered_scan_tables s bs pl rows n bo arr tx log buf cell dir floor packet(w2n stop-w2n packet)msg fence first owns ->YbA s msg ->Yn s hp ->w2n hp<=w2n top ->FLOOKUP(globals t)(Yag false)=FLOOKUP(globals s)(Yag false) ->memaddrs t=memaddrs s ->be t=be s ->Yj7 s bs tx msg owns X -> (forall ix,FLOOKUP(globals s)(Yag false)=Some(ValWord(Yo ix)) ->YaB s hp ix ->forall b n,YV ix b n ->X b n) -> (forall b n a,X b n ->YD b n a ->memory t a=memory s a) ->YbA t msg.
Proof.
intros owns(Rt&h&parts&records&zones&old&fresh&index&Ph&Dir&Bl&Tr&G&Strong&Sep&Name&Width&Order&Ready&Rest)S H Grow Nt Dom Byte Cover Ix Keep.
destruct Rt as(h0&os&fs&ws&P0&Al&Max&BTx&Tx&Fence&After&Top&Bg&Tg&Br&Trow&Warm&Gr&More).
unfold Yn in H,Ph,P0;rewrite H in Ph,P0;injection Ph as<-;injection P0 as<-.
assert(Read:forall a,Yi1 bs tx msg((os++fs)++ws)a ->memory t a=memory s a).
{ intros a C;destruct(Cover hp os fs ws H Br Trow Warm Gr a C)as(b&k&O&W);exact(Keep b k a O W). }
refine(Yeoi s t msg hp top index ws S H ltac:(lia)Grow Name Nt Ready Warm(fun r I=>proj1(proj1 Gr r(in_or_app _ _ _(or_intror I))))Dom Byte _ _ _).
- intros a W;apply Read;right;right;left;exact W.
- intros b k a Seg W;apply(Keep b k a(Ix index Name Ready b k Seg)W).
- intros r I b k a Seg W;apply Read;right;right;right;exists r,b,k;exact(conj(in_or_app _ _ _(or_intror I))(conj Seg W)).
Qed.
End Qb6s.
Module Qb6t.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Q7I QaR QQ Qab QT QJ Qr5 Qef.
Open Scope N_scope.
Local Abbreviation body:= (Yh guestFn_get_code).
Import Qas QaD Qbh QhA Qs2 Qau Qat Qa0 QZ Qa9 Qaa QaT QU Qb3 QbE QaQ.
Import lemmas.
Import Qbm.
Theorem YexN {F}(s t:state 64 F)bs pl rows n bo arr tx log buf msg fence first packet stop spec dst key val rv:let base:=YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first in let owns:=Yai base packet stop in List.In spec(block_rows++[YaL]) ->Yl s bs(record_offset spec)=Word dst ->Ya s(strlit "t")dst ->Ya s(strlit "key")key ->Ya s(strlit "value")val ->mapped s ->Y7 s bs tx msg fence first owns ->evaluate(Yh guestFn_htab_set,s)=(Some(panSem.Return rv),t) ->YnD s t tx/\ forall b len a,owns b len ->YD b len a ->memory t a=memory s a.
Proof.
intros base owns InSpec Field T K V M Tables Run.
pose proof(YpV s bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first packet stop Tables)as R.
destruct Tables as(hp&os&fs&ws&H&Al&Max&Bl&Tr&Fence&After&Top&Bs&Ts&Old&Fresh&Warm&Group&Unique&Bounds).
destruct(Ybv s bs _ _ spec Old InSpec)as(pre&q&post&Eq& (_&Slot) &Size&Str).
rewrite Slot in Field;injection Field as<-.
assert(InQ:List.In q((os++fs)++ws))by(apply in_or_app;left;apply in_or_app;left;rewrite Eq;apply in_elt).
destruct(proj1 Group q InQ)as(Ready&Sep).
assert(Keep:forall b len a,owns b len ->YD b len a ->memory t a=memory s a).
{ intros b len a O Cell;destruct(Bounds b len O)as(L&W&Hi).
exact(Ylk s t hp q key val rv Ready H Max M T K V Run b len a L W Hi(proj1(YfV _ _)Sep b len O)Cell). }
split;[split|exact Keep].
- unfold Yl;apply(Keep tx 72);[left;left;right;auto|].
unfold YD;rewrite Yq by(pose proof(w2n_lt hp);lia);lia.
- intros aw Aw off InOff;set(peer:=Build_record_table 16 20 24 32).
assert(InP:List.In peer tx_rows)by(right;left;reflexivity).
destruct(Ybv s tx _ _ peer Fresh InP)as(xs&r&ys&Er& (_&Other) &Width&Stride).
change(Yl s tx 16=Word(Yo r))in Other;rewrite Other in Aw;injection Aw as<-.
assert(InR:List.In r((os++fs)++ws))by(apply in_or_app;left;apply in_or_app;right;rewrite Er;apply in_elt).
pose proof(proj1(proj1 Group r InR))as Good.
assert(Ne:Yo q<>Yo r).
{ intro E;rewrite Eq in Unique;repeat rewrite<-app_assoc in Unique;rewrite map_app in Unique;cbn[map]in Unique.
apply(List.NoDup_remove_2(map Yo pre)(map Yo(post++fs++ws))(Yo q)Unique).
rewrite<-map_app,E;apply in_map;apply in_or_app;right;cbn;apply in_or_app;right;apply in_or_app;left;rewrite Er;apply in_elt. }
pose proof(proj2 Group q r InQ InR Ne)as Apart.
destruct Good as(L&W&Wide&Live);assert(Seg:YV r(Yo r)88)by(left;auto).
destruct(YcE s hp _ _ _ _ Live L Wide _ _ Seg)as(Low&Len&Hi).
unfold Yl;eapply(Ylk s t hp q key val rv Ready H Max M T K V Run(Yo r)88 _ Low Len Hi(proj1(YfV _ _)Apart _ _ Seg)).
unfold YD;assert(off+8<=88)by(cbn in InOff;lia);rewrite Yq by(pose proof(w2n_lt hp);lia);lia.
Qed.
End Qb6t.
Module QzC.
Import Qas.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import lemmas.
Import QDG Qat Qa9 Qau Qa0 Qdq QaT Qbm QZ QJ Qab QT QpZ.
Open Scope N_scope.
Import Qkv QdO QGd.
Import alignment.
Local Abbreviation union_body:= (Yh guestFn_htab_union_into).
Import QBC QJq QlO Qe2 QKz Q0I.
Local Abbreviation setter:= (Yh guestFn_htab_set).
Import Qb4W QKz Qab QaT Q7I.
Definition Yew(owns:word 64->N->Prop)(lo:N)(bs arr buf a:word 64):=lo<=w2n a/\88<=w2n a/\(w2n a+8<=w2n bs \/w2n a+8<=w2n arr+128) /\ (w2n a+8<=w2n buf \/w2n buf+64<=w2n a) /\exists b k,owns b k/\YD b k a.
Definition Ymf {F}(s t:state 64 F)tx(wanted:word 64->Prop):=YnD s t tx/\forall a,wanted a ->memory t a=memory s a.
Lemma YDd {F}(s t:state 64 F)tx wanted:Yj t=Yj s ->Ymf s t tx wanted.
Proof.
intros E;split;[split|];[exact(f_equal(fun z=>Yl z tx 16)E)|intros q _ off _;exact(f_equal(fun z=>Yl z q off)E)|intros a _;exact(f_equal(fun z=>memory z a)E)].
Qed.
Lemma YtY {F}(s u t:state 64 F)tx wanted:Ymf s u tx wanted ->Ymf u t tx wanted ->Ymf s t tx wanted.
Proof.
intros((A&B) &W)((C&D) &V);split;[split|];[exact(eq_trans C A)|intros q Q off I;exact(eq_trans(D q(eq_trans A Q)off I)(B q Q off I))|intros a I;exact(eq_trans(V a I)(W a I))].
Qed.
End QzC.
Module Qb6u.
Import list.
Import pan_commonProps.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Open Scope N_scope.
Import alignment.
Import Qkv Qat Qau QfS Qae QaT Qa9 QU QQ QT Qaf QJ QaQ QaR QiN QdO Qas.
Import Base.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import QT QU QiN QQ Qab QJ Qau Qae Qad.
Open Scope N_scope.
Import Qa9 QaR Qa6 Q4X QgP Qy0 Qag QlC QMF QzS QG.
Local Abbreviation YhH:=(YhT true).
Example storage_alloc_globals:keeps_key(strlit "bs")YdE YhH=true/\keeps_key(strlit "ts")YBV YhH=true.
Proof. split;reflexivity. Qed.
Theorem YexO {F}(initial s t:state 64 F)hp buf ret bs tx msg fence first region X:mapped initial ->base_addr initial=n2w sourceBase ->reached QG.entry_call initial YhH s ->Yn s hp ->aligned 3 hp ->w2n hp<=w2n Yy ->sourceBase<=w2n hp ->88<=w2n buf ->w2n buf+64<=w2n hp ->aligned 3 buf ->Ya s(strlit "kb")buf -> (forall b n,X b n ->88<=w2n b/\24<=n/\w2n b+n<=w2n hp) -> (forall b n,X b n ->YU b n buf 64) ->Yz7 s hp buf X ->Y7 s bs tx msg fence first region ->Yj7 s bs tx msg region X ->evaluate(YhH,s)=(Some(panSem.Return ret),t) ->YeML hp buf X t/\Y7 t bs tx msg fence first region/\Ycf X s t.
Proof.
intros M Base Root H Al Limit Low Buf End Align K Bounds Away Live Tables Cover Run.
assert(Entry:YeML hp buf X s)by(exists hp;exact(conj H(conj Al(conj(conj(N.le_refl _)Limit)Live)))).
destruct(YeMQ initial YhH s hp buf X M Base Root Bounds Away Buf End Align Low s t ret(reached_root _ _)K Entry Run)as(Final&Words).
split;[exact Final|split;[|exact Words]].
destruct Final as(top&P&A&Grow&_).
destruct(evaluate_invariants _ _ _ _ Run)as(D&_&B&_);pose proof(YN _ _(proj1 M)_ _ Root)as C.
refine(YexI s t bs tx msg fence first hp top region Tables H P A Grow(Yao _ _(proj1 QgP.block_pointer_after_init)(YhH,s)C(proj1 storage_alloc_globals)_ _ Run) (Yao _ _(proj1 message_transaction_pointer)(YhH,s)C(proj2 storage_alloc_globals)_ _ Run)D B _).
intros old fresh warm Bl Tr Wa Group a Cell;destruct(Cover hp old fresh warm H Bl Tr Wa Group a Cell)as(b&n&O&W);exact(Words b n a O W).
Qed.
End Qb6u.
Module Qb6v.
Import list.
Import pan_commonProps.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Open Scope N_scope.
Import alignment.
Import Qkv Qat QfS QaT Qa9 QT QJ QaQ Qb5 QiN QdO Qas.
Import Base.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import QT QiN Qab QJ.
Open Scope N_scope.
Import Qa9 Qa6 Qy0 Qag QzS.
Local Abbreviation YhH:=(YhT true).
Example storage_alloc_globals:keeps_key(strlit "bs")YdE YhH=true/\keeps_key(strlit "ts")YBV YhH=true.
Proof. split;reflexivity. Qed.
Import ProtectedGlobal Qb6u.
Import panLang.
Example storage_allocation_frame_keys:forallb(fun k=>forallb(Qag.entry_ok k YQr)(functions guestAst) &&keeps_key k YQr YhH) [strlit "bs";strlit "ts";strlit "bal_accounts";Yag false]=true.
Proof. vm_compute;reflexivity. Qed.
End Qb6v.
Module Qb6w.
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
Import alignment.
Import QVI Qab QN QT QJ.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QdO.
Local Abbreviation Yyc:= (Yh guestFn_add_storage_write).
Local Abbreviation after_ensure:= (Dec(strlit "t")One(panLang.Load One(Op asm.Add[ProofBatch0071.QVI.loc "ad";Const(n2w 0)]))YU6).
End Qb6w.
Module Qb6x.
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
Import alignment.
Import QVI Qab QN QT QJ.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QdO.
Local Abbreviation Yyc:= (Yh guestFn_add_storage_write).
Local Abbreviation after_ensure:= (Dec(strlit "t")One(panLang.Load One(Op asm.Add[ProofBatch0071.QVI.loc "ad";Const(n2w 0)]))YU6).
Import Qat.
End Qb6x.
Module Qb6y.
Import list.
Import pan_commonProps.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Open Scope N_scope.
Import alignment.
Import Qkv Qat QfS QaT Qa9 QU QQ QT QJ QaQ QiN QdO Qas.
Import Base.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import QT QU Qaa QiN QQ Qab QJ.
Open Scope N_scope.
Import Qa9 Qa6 Qy0 Qag QzS.
Local Abbreviation YhH:=(YhT true).
Example storage_alloc_globals:keeps_key(strlit "bs")YdE YhH=true/\keeps_key(strlit "ts")YBV YhH=true.
Proof. split;reflexivity. Qed.
Import ProtectedGlobal Qaa Qb6u.
Import panLang.
Import QaQ Qb6v Q0p QCf Q2v Qas1.
Theorem YexP {F}(s t:state 64 F)hp R out l idx frame ret:Y8X s hp R out ->R l 24 ->mapped s ->Ya s(strlit "l")l ->Ya s(strlit "idx")idx ->Ya s(strlit "esz")(n2w 40) -> (forall a,cells frame a ->w2n a+8<=w2n hp/\forall b n,R b n ->w2n a+8<=w2n b \/w2n b+n<=w2n a) ->evaluate(Yh guestFn_lst_upsert_idx,s)=(Some(panSem.Return ret),t) ->Ye3w s t 40 frame ret.
Proof.
intros(Below&Data&Disj&Formed&Ro&H&Al&Limit)Rl M L I W Apart Run.
destruct(Formed l Rl)as(data&used&slots&Sl).
pose proof Sl as(Vec&Used&Slots&Width&Before&Header&Buffer).
pose proof(Data l data used slots Rl Sl)as Rd.
destruct(Below l 24 Rl)as(Lb&Lw&Lh);destruct(Below data(slots*40)Rd)as(Db&Dw&Dh).
apply(Ye0N s t l data hp used slots 40 frame idx ret M H Limit L W I);[|exact Run].
split;[exact Vec|split;[exact Used|split;[exact Slots|split;[lia|split;[lia|]]]]].
intros a Cell;destruct(Apart a Cell)as(Old&Diff);split;[exact Old|split;[exact(Diff data(slots*40)Rd)|]].
intros off In ->;pose proof(Diff l 24 Rl)as D;assert(off<=16)by(cbn in In;lia).
rewrite Yq in D by(pose proof(w2n_lt hp);lia);lia.
Qed.
End Qb6y.
Module Qb6z.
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
Import alignment.
Import QVI Qab QN QT QJ.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QdO.
Local Abbreviation Yyc:= (Yh guestFn_add_storage_write).
Local Abbreviation after_ensure:= (Dec(strlit "t")One(panLang.Load One(Op asm.Add[ProofBatch0071.QVI.loc "ad";Const(n2w 0)]))YU6).
Import Qat QaQ Ql1 Qef.
Local Definition tail_names:=Eval vm_compute in grow_preparation 16(map strlit["htab_get";"lst_new";"htab_set";"lst_upsert_idx"]).
Local Definition tail_member f:=existsb(fun k=>bool_decide(k=f))tail_names.
End Qb6z.
Module Qb70.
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
Import alignment.
Import QVI Qab QN QT QJ.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QdO.
Local Abbreviation Yyc:= (Yh guestFn_add_storage_write).
Local Abbreviation after_ensure:= (Dec(strlit "t")One(panLang.Load One(Op asm.Add[ProofBatch0071.QVI.loc "ad";Const(n2w 0)]))YU6).
Import Qat QaQ Qav Qef Qdc Qfm Qb6z.
Local Definition YexQ(p:prog 64):=match p with|DecCall l One f[Const w]_=>bool_decide(l=strlit "l" /\f=strlit "alloc" /\w=n2w 24) |_=>false end.
Local Example tail_floor_checks:YFd after_ensure=true/\ forallb(YaD YexQ Qdc.writer_family)(functions guestAst)=true.
Proof. vm_compute;split;reflexivity. Qed.
End Qb70.
Module Qb71.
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
Import alignment.
Import QVI Qab QN QT QJ Qau.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QdO.
Local Abbreviation Yyc:= (Yh guestFn_add_storage_write).
Local Abbreviation after_ensure:= (Dec(strlit "t")One(panLang.Load One(Op asm.Add[ProofBatch0071.QVI.loc "ad";Const(n2w 0)]))YU6).
Import Qb6w Qb6x Qb70 QCf QeB QaQ Qat.
Definition YexR {F}(s:state 64 F)(hp tab:word 64)(parts:word 64->N->Prop)(records:word 64->Prop)(zones:YAR):heap_assertion.
Proof.
set(read:=fun a=>exists b n,YeW s hp tab parts records zones b n/\YD b n a).
refine {|cells:=read;holds:=fun m=>forall a,read a ->m a=memory s a|}.
intros m m' Keep Earlier a In;exact(eq_trans(Keep a In)(Earlier a In)).
Defined.
End Qb71.
Module Qb72.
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
Import QT QU Qbe Qf0 QaZ Qad QaQ QHH QWO QZ7.
Import alignment.
Import Qat Qa9.
Import QzK QHH.
Import QT QU Qad QQ Qab QgM Qjy QJ QaQ QaxK QZ7 QWO.
Import SourceSemantics.
Import extra.
Import Qjy.
Import QqU.
Open Scope N_scope.
Theorem YexS {F} X(s0 s t:state 64 F)rows heap R out rv:Yd6 X s0 s heap rows R out ->mapped s ->88<=w2n heap ->Ya s(strlit "esz")(n2w 40) ->Ya s(strlit "cap")(n2w 2) ->evaluate(Yh guestFn_lst_new,s)=(Some(panSem.Return rv),t) ->exists data hp,w2n heap+24<=w2n data/\rv=ValWord heap/\w2n heap<=w2n hp/\Yd6 X s0 t hp rows(YXs R heap data)out/\ YXs R heap data heap 24/\(forall b len,R b len ->YXs R heap data b len).
Proof.
intros(State&Below&Data&Disj&Formed&Ro&Hp&Al&Limit)M Floor Esz Cap Run.
destruct(YeLb X s0 s t rows heap R out rv State Below Data M Hp Limit Floor Esz Cap Run)as(data&hp& -> &Ht&Bnd&State' &Below' &Data' &Rh&Head&Al').
destruct(Ye36 s t heap 40 2(ValWord heap)(proj1 M)Hp Limit Esz Cap ltac:(lia)ltac:(lia)ltac:(change(80<18446744073709551616);lia)Run)as(data2&stop2&_&_&_&_&New).
destruct(Below out 96 Ro)as(_&_&O3).
pose proof(w2n_lt Yy)as HL;change(dimword 64)with 18446744073709551616 in HL.
exists data,hp;split;[exact Head|];split;[reflexivity|split;[lia|split;[|split;[exact Rh|intros b len H;left;exact H]]]].
split;[exact State'|split;[exact Below'|split;[exact Data'|split;[exact(YeHk R heap data Disj Below Head)|]]]].
split;[|split;[left;exact Ro|split;[exact Ht|split;[exact Al'|lia]]]].
intros l[Rl|[(-> &_)|(_&Bad)]];[|exists data2,0,2;apply New;right;lia|lia].
destruct(Formed l Rl)as(d&u&c&Sl);exists d,u,c.
destruct(Below l 24 Rl)as(_&_&L3).
apply(YeHo s t out l d u c ltac:(change(dimword 64)with 18446744073709551616;lia));[|exact Sl].
intros off In;apply(YdJn s t heap(Some(panSem.Return(ValWord heap)))_ M Hp Limit);[rewrite YeHg by hcw In;cbn in In;lia|exact Run].
Qed.
End Qb72.
Module Qb73.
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
Import QN QT QU Qbe Qf0 QaQ Qau QZ7.
Import alignment.
Import Qat Qa9.
Import QzK.
Import QN QT QU QQ Qab QgM Qjy QJ QaQ Qau QaxK QZ7 QVI.
Import SourceSemantics.
Import extra.
Import Qjy.
Import QR8.
Import QqU QayK QpN Qb72 Qs2.
Open Scope N_scope.
Local Opaque evaluate Yi.
Theorem YexT {F} X(s0 s u:state 64 F)rows rec0 r heap R out key base len:let tab:=Yo r in Yd6 X s0 s heap rows R out ->rows rec0 r ->mapped s ->Ya s(strlit "t")tab ->Ya s(strlit "slot")key ->YpU tab heap(array_keys(table_arrays_at r))(array_nodes(table_arrays_at r))(array_order(table_arrays_at r))(Yde(table_arrays_at r))(Qat.table_stride r)key 32 ->88<=w2n base ->24<=len ->w2n base+len<=w2n heap ->(forall c k,YV r c k ->YU base len c k) ->evaluate(YeID,s)=(None,u) ->exists stop R1 r1,(forall a,YD base len a ->memory u a=memory s a) /\(forall b k,R1 b k ->R b k \/w2n heap<=w2n b) /\w2n heap<=w2n stop/\(forall b len,R b len ->R1 b len) /\Yo r1=tab/\Yd6 X s0 u stop(Y2f rows rec0 r1)R1 out/\ R1 heap 24/\FLOOKUP(locals u)(strlit "l")=Some(ValWord heap) /\ forall k,k<>strlit "l" ->FLOOKUP(locals u)k=FLOOKUP(locals s)k.
Proof.
intros tab Inv H0 M T K Rel Low Width End Diff Run.
unfold YeID in Run;rewrite evaluate_eqn in Run;cbn[evaluate_body]in Run;rewrite fix_clock_evaluate in Run.
destruct(evaluate(Call _(strlit "lst_new")_,s))as[[res0|]w]eqn:First in Run;[discriminate Run|].
destruct(YqI _ _ _ _ _ First)as(vs&pc&ls&sh&val&u4&Args&Look&Body& ->).
cbn[extra.OPT_MMAP eval]in Args;injection Args as<-.
unfold lookup_code in Look;rewrite(proj1 M),new_decl in Look;destruct(_&&_)%bool in Look;[injection Look as<- <- <-|discriminate Look].
lazymatch type of Body with evaluate(_,?en)=_=>set(en1:=en)in*end.
assert(Me:mapped en1)by exact M.
assert(Ie:Yd6 X s0 en1 heap rows R out)by(apply(Yl0 X s0 s);[reflexivity|exact Inv]).
destruct(YexS X s0 en1 u4 rows heap R out val Ie Me(YeLX X s0 _ _ _ _ _ Inv)eq_refl eq_refl Body)as(data&hp&DataAbove& -> &Grow&Inv1&Rh&Incl1).
set(w:=set_var(strlit "l")(ValWord heap)(set_locals(locals s)u4))in*.
assert(Iw:Yd6 X s0 w hp rows(YXs R heap data)out)by(apply(Yl0 X s0 u4);[reflexivity|exact Inv1]).
assert(Tw:FLOOKUP(locals w)(strlit "t")=Some(ValWord tab))by(unfold w;rewrite Yke by discriminate;exact T).
assert(Kw:FLOOKUP(locals w)(strlit "slot")=Some(ValWord key))by(unfold w;rewrite Yke by discriminate;exact K).
assert(Lw:FLOOKUP(locals w)(strlit "l")=Some(ValWord heap))by(unfold w;apply YnZ).
assert(Ow:forall k,k<>strlit "l" ->FLOOKUP(locals w)k=FLOOKUP(locals s)k)by(intros k Nk;unfold w;rewrite Yke by exact Nk;reflexivity).
destruct(evaluate_invariants _ _ _ _ Body)as(D4&_&_&_&_&_&C4&_).
assert(Mw:mapped w)by(split;[change(code u4=Yi);rewrite C4;exact(proj1 Me)|change(memaddrs u4=ordinaryDomain);rewrite D4;exact(proj2 Me)]).
assert(FirstKeep:forall a,YD base len a ->memory w a=memory s a).
{ intros a C;destruct(proj2 Ie)as(_&_&_&_&_&P&_&Hi).
exact(YdJn en1 u4 heap _ a Me P Hi ltac:(unfold YD in C;lia)Body). }
clearbody w.
destruct(call_none _ _ _ _ Run)as(b&ls2&rt&v&z&Entry&Body2& ->).
pose proof Entry as(vs2&Args2&Look2&Tick2).
change(extra.OPT_MMAP(eval w)[Var Local(strlit "t");Var Local(strlit "slot");Var Local(strlit "l")]=Some vs2)in Args2.
cbn[extra.OPT_MMAP eval]in Args2;rewrite Tw,Kw,Lw in Args2;injection Args2 as<-.
unfold lookup_code in Look2;rewrite(proj1 Mw),YeIH in Look2;destruct(_&&_)%bool in Look2;[injection Look2 as<- <- _|discriminate Look2].
lazymatch type of Body2 with evaluate(_,?en)=_=>set(en2:=en)in*end.
assert(Me2:mapped en2)by exact Mw.
assert(Ie2:Yd6 X s0 en2 hp rows(YXs R heap data)out)by(apply(Yl0 X s0 w);[reflexivity|exact Iw]).
destruct(YeLj X s0 en2 z hp rows(YXs R heap data)out rec0 r key heap v Ie2 H0(YeLO _ heap hp _ _ _ _ _ _ 32 Rel ltac:(lia))Me2 eq_refl eq_refl eq_refl Rh Body2)as(stop&r1&Grow2&Addr&Inv2).
exists stop,(YXs R heap data),r1;split.
- intros a C;transitivity(memory w a);[|exact(FirstKeep a C)].
destruct(proj2 Ie2)as(_&_&_&_&_&P&_&Hi).
destruct(proj1(proj1(proj1 Ie2))rec0 r H0)as(_&_& (_&Ready&_) &_).
apply(Ylk en2 z hp r key heap v(proj1 Ready)P Hi Me2 eq_refl eq_refl eq_refl Body2 base len a Low Width ltac:(lia));[|exact C].
apply(proj1(YfV(fun c k=>c=base/\k=len)r));[intros c k x n[-> ->]In;exact(Diff x n In)|auto].
- split;[intros b k[Old|[[->_]|[->_]]];auto;right;lia|].
split;[lia|split;[exact Incl1|split;[exact Addr|split;[|split;[exact Rh|split]]]]].
+apply(Yl0 X s0 z);[reflexivity|exact Inv2].
+exact Lw.
+exact Ow.
Qed.
End Qb73.
Module Qb74.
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
Import QN QT QU Qda Qbe.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import Qf0 Qab QaQ QQ Qfv QJ.
Import list.
Import Qas2 Qbg Qasl Q0p Qb6y.
Theorem YexU {F}(s t:state 64 F)hp R out l idx frame payload ret:Y8X s hp R out ->R l 24 ->mapped s ->Ya s(strlit "l")l ->Ya s(strlit "idx")idx ->FLOOKUP(locals s)(strlit "new_value")=Some payload ->shape_of payload=Comb[One;One;One;One] -> (forall a,cells frame a ->w2n a+8<=w2n hp/\forall b n,R b n ->w2n a+8<=w2n b \/w2n b+n<=w2n a) ->evaluate(storage_upsert,s)=(Some(panSem.Return ret),t) ->forall a,cells frame a ->memory t a=memory s a.
Proof.
intros Inv Part M L I Value Ty Apart Run a Own.
destruct(Yfw _ _ _ _ _ _ _ _ _ _(reached_root _ s)Run)as(vs&body&ls&rt&slot&z&fin&Args&Look&Enter&Push&Post&Write&End&_).
change(extra.OPT_MMAP(eval s)[loc "l";Const(n2w 40);loc "idx"]=Some vs)in Args.
cbn[extra.OPT_MMAP loc eval]in Args;rewrite L,I in Args;injection Args as<-.
assert(Decl:FLOOKUP Yi(strlit "lst_upsert_idx")=Some([(strlit "l",One);(strlit "esz",One);(strlit "idx",One)],(Yh guestFn_lst_upsert_idx,One)))by(vm_compute;reflexivity).
unfold lookup_code in Look;rewrite(proj1 M),Decl in Look;destruct(_&&_)%bool in Look;[injection Look as<- <- <-|discriminate Look].
lazymatch type of Push with evaluate(_,?u)=_=>set(en:=u)in*end.
assert(Ie:Y8X en hp R out)by exact Inv.
destruct(YexP en z hp R out l idx frame slot Ie Part M eq_refl eq_refl eq_refl Apart Push)as(ptr& -> &Fit&Keeps).
destruct(Keeps a Own)as(Away&Prior).
rewrite(f_equal(fun x=>memory x a)End:memory t a=memory fin a).
transitivity(memory z a);[|exact Prior].
eapply(Ye41 _ fin ptr(strlit "new_value")payload ret(YaS _ _ _)_ Ty Fit Write a Away).
Unshelve. cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide _);congruence.
Qed.
End Qb74.
Module Qb75.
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
Import QN QT QU Qda Qa1 QaB Qbe Qf0 QaQ Qau QZ7.
Import alignment.
Import Qat Qa9.
Import Qks.
Import QN QT QU QQ Qab Qa1 Qax QaB QgM Qjy QJ QaQ Qau Qvg QZU QFU QZ7 QVI.
Import SourceSemantics.
Import extra.
Import Qks QFU Qjy QaB QZU Qvg.
Import QqU QpN Qb73 Qb74.
Open Scope N_scope.
Local Opaque evaluate Yi.
Theorem YexV {F} X(s0 s z:state 64 F)rows rec0 r heap R out key idx nv ret base len a:let tab:=Yo r in Yd6 X s0 s heap rows R out ->rows rec0 r ->mapped s ->Ya s(strlit "t")tab ->Ya s(strlit "slot")key ->FLOOKUP(locals s)(strlit "idx")=Some(ValWord idx) ->FLOOKUP(locals s)(strlit "new_value")=Some nv ->shape_of nv=Comb[One;One;One;One] ->YpU tab heap(array_keys(table_arrays_at r))(array_nodes(table_arrays_at r))(array_order(table_arrays_at r))(Yde(table_arrays_at r))(Qat.table_stride r)key 32 ->88<=w2n base ->24<=len ->w2n base+len<=w2n heap ->YD base len a -> (forall c k,YV r c k ->YU base len c k) ->(forall b k,R b k ->w2n a+8<=w2n b \/w2n b+k<=w2n a) ->evaluate(YU6,s)=(Some(panSem.Return ret),z) ->memory z a=memory s a.
Proof.
intros tab Inv H0 M T K I V Shp Rel Low Width End Cell Diff Apart Run.
assert(Old:w2n a+8<=w2n heap)by(unfold YD in Cell;lia).
destruct(Ybd _ _ _ _ _ _ _ _ Run)as(vs&b&ls&rt&val&z1&u&Args&Look&Get&Tail& ->).
change(extra.OPT_MMAP(eval s)[Var Local(strlit "t");Var Local(strlit "slot")]=Some vs)in Args.
cbn[extra.OPT_MMAP eval]in Args;rewrite T,K in Args;injection Args as<-.
unfold lookup_code in Look;rewrite(proj1 M),Ybmu in Look;destruct(_&&_)%bool in Look;[injection Look as<- <- _|discriminate Look].
lazymatch type of Get with evaluate(_,?x)=_=>set(en:=x)in*end.
assert(Cen:code en=Yi)by exact(proj1 M).
assert(Te:Ya en(strlit "t")tab)by reflexivity.
assert(Ke:Ya en(strlit "key")key)by reflexivity.
assert(Ien:Yd6 X s0 en heap rows R out)by(apply(Yl0 X s0 s);[reflexivity|exact Inv]).
pose proof(Ysl en z1 val Cen Get)as Fr.
set(s1:=set_var(strlit "m")val(set_locals(locals s)z1))in*.
assert(F1:Yj s1=Yj s)by(transitivity(Yj z1);[reflexivity|rewrite Fr;reflexivity]).
assert(M1:mapped s1)by(change(mapped(Yj s1));rewrite F1;exact M).
assert(Ms1:FLOOKUP(locals s1)(strlit "m")=Some val)by(unfold s1;apply YnZ).
assert(Os1:forall k,k<>strlit "m" ->FLOOKUP(locals s1)k=FLOOKUP(locals s)k)by(intros k Nk;unfold s1;rewrite Yke by exact Nk;reflexivity).
clearbody s1.
destruct(returned_decl _ _ _ _ _ _ _ Tail)as(v0&u2&E0&Run2& ->);cbn[eval]in E0;injection E0 as<-.
set(s2:=set_var(strlit "l")(ValWord(n2w 0))s1)in*.
assert(F2:Yj s2=Yj s)by exact F1.
assert(M2:mapped s2)by exact M1.
assert(I2:Yd6 X s0 s2 heap rows R out)by(apply(Yl0 X s0 s);[exact F2|exact Inv]).
assert(Ms2:FLOOKUP(locals s2)(strlit "m")=Some val)by(unfold s2;rewrite Yke by discriminate;exact Ms1).
assert(Ls2:FLOOKUP(locals s2)(strlit "l")=Some(ValWord(n2w 0)))by(unfold s2;apply YnZ).
assert(Os2:forall k,k<>strlit "m" ->k<>strlit "l" ->FLOOKUP(locals s2)k=FLOOKUP(locals s)k)by(intros k Nm Nl;unfold s2;rewrite Yke by exact Nl;exact(Os1 k Nm)).
clearbody s2.
destruct(YaG YeIF YeIG _ _ _ eq_refl Run2)as(u3&Choice&Up).
unfold YeIF in Choice;rewrite evaluate_eqn in Choice;cbn[evaluate_body]in Choice;cbv[ProofBatch0071.QVI.loc]in Choice.
destruct(YHP en z1 val Get)as[Missing|(st&v&_&_&Hit)].
-   assert(G:eval s2(Cmp Equal(RField 0(Var Local(strlit "m")))(Const(n2w 0)))=Some(ValWord(n2w 1))).
{ cbn[eval];rewrite Ms2,Missing;reflexivity. }
rewrite G in Choice;change(negb(bool_decide((n2w 1:word 64)=n2w 0)))with true in Choice.
destruct(evaluate_invariants _ _ _ _ Choice)as(D3&_&_&_&_&_&C3&_).
assert(T2:Ya s2(strlit "t")tab)by(unfold Ya;rewrite Os2 by discriminate;exact T).
assert(K2:Ya s2(strlit "slot")key)by(unfold Ya;rewrite Os2 by discriminate;exact K).
destruct(YexT X s0 s2 u3 rows rec0 r heap R out key base len I2 H0 M2 T2 K2 Rel Low Width End Diff Choice)as(stop1&R1&r1&Kept&Fresh&Grow1&Incl1&Addr1&I3&Rh&Lu3&Ou3).
assert(M3:mapped u3)by(split;[rewrite C3;exact(proj1 M2)|rewrite D3;exact(proj2 M2)]).
assert(Iu3:FLOOKUP(locals u3)(strlit "idx")=Some(ValWord idx))by(rewrite Ou3,Os2 by discriminate;exact I).
assert(Vu3:FLOOKUP(locals u3)(strlit "new_value")=Some nv)by(rewrite Ou3,Os2 by discriminate;exact V).
transitivity(memory u3 a).
+refine(YexU u3 u2 stop1 R1 out heap idx(Yjx a(memory s a))nv ret(proj2 I3)Rh M3 Lu3 Iu3 Vu3 Shp _ Up a eq_refl).
intros x E;change(x=a)in E;subst x;split;[lia|intros b k B;destruct(Fresh b k B)as[P|P];[exact(Apart b k P)|left;lia]].
+rewrite(Kept a Cell);exact(f_equal(fun st=>memory st a)F2).
-   assert(G:eval s2(Cmp Equal(RField 0(Var Local(strlit "m")))(Const(n2w 0)))=Some(ValWord(n2w 0))).
{ cbn[eval];rewrite Ms2,Hit;reflexivity. }
rewrite G in Choice;change(evaluate(Assign Local(strlit "l")(RField 1(Var Local(strlit "m"))),s2)=(None,u3))in Choice.
assert(Ev:eval s2(RField 1(Var Local(strlit "m")))=Some v)by(cbn[eval];rewrite Ms2,Hit;reflexivity).
rewrite evaluate_eqn in Choice;cbn[evaluate_body]in Choice;rewrite Ev in Choice.
assert(Valid:is_valid_value s2 Local(strlit "l")v=bool_decide(shape_of v=shape_of(ValWord(n2w 0))))by(unfold is_valid_value,lookup_kvar;rewrite Ls2;reflexivity).
rewrite Valid in Choice.
destruct(bool_decide(shape_of v=shape_of(ValWord(n2w 0))))eqn:Sh in Choice;[|discriminate Choice].
injection Choice as<-;apply bool_decide_spec in Sh.
destruct v as[[x]|vs'|nm fs];[|discriminate Sh|discriminate Sh].
assert(Outer:YmE en tab(fun l=>R l 24)).
{ destruct Ien as(((Rows&_) &_) &_);destruct(Rows rec0 r H0)as(_&_& (B32&Row&_&Owned) &_).
exact(YXk en heap r(n2w 32*n2w 8)%w _ ltac:(rewrite B32;reflexivity)Row Owned). }
rewrite Hit in Get.
pose proof(YJ0 en z1 tab key x _ Cen Te Ke Outer Get)as Rx.
set(s3:=set_var(strlit "l")(Val(Word x))s2)in*.
assert(I3:Yd6 X s0 s3 heap rows R out)by(apply(Yl0 X s0 s2);[reflexivity|exact I2]).
assert(M3:mapped s3)by exact M2.
assert(Lu3:FLOOKUP(locals s3)(strlit "l")=Some(ValWord x))by(unfold s3;apply YnZ).
assert(Iu3:FLOOKUP(locals s3)(strlit "idx")=Some(ValWord idx))by(unfold s3;rewrite Yke,Os2 by discriminate;exact I).
assert(Vu3:FLOOKUP(locals s3)(strlit "new_value")=Some nv)by(unfold s3;rewrite Yke,Os2 by discriminate;exact V).
assert(Same:memory s3 a=memory s a)by exact(f_equal(fun st=>memory st a)F2).
transitivity(memory s3 a);[|exact Same].
refine(YexU s3 u2 heap R out x idx(Yjx a(memory s a))nv ret(proj2 I3)Rx M3 Lu3 Iu3 Vu3 Shp _ Up a eq_refl).
intros y E;change(y=a)in E;subst y;exact(conj Old Apart).
Qed.
End Qb75.
Module Qb76.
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
Import alignment.
Import QVI QqU QU QQ Qab QN QT QJ QcH Qau.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QdO.
Local Abbreviation Yyc:= (Yh guestFn_add_storage_write).
Local Abbreviation after_ensure:= (Dec(strlit "t")One(panLang.Load One(Op asm.Add[ProofBatch0071.QVI.loc "ad";Const(n2w 0)]))YU6).
Import QayQ Qa1 Qat Qb75.
Theorem YexW {F} X(s0 s t:state 64 F)hp rows R out ad r slot idx nv ret base len a:mapped s ->Yd6 X s0 s hp rows R out ->rows ad r ->Ya s(strlit "ad")ad ->Ya s(strlit "slot")slot ->Ya s(strlit "idx")idx ->FLOOKUP(locals s)(strlit "new_value")=Some nv ->shape_of nv=Comb[One;One;One;One] -> (forall a,YcI slot 32 a ->exists b n,X b n/\YD b n a) ->88<=w2n base ->24<=len ->w2n base+len<=w2n hp ->YD base len a -> (forall c k,YV r c k ->YU base len c k) -> (forall b k,R b k ->w2n a+8<=w2n b \/w2n b+k<=w2n a) ->evaluate(after_ensure,s)=(Some(panSem.Return ret),t) ->memory t a=memory s a.
Proof.
intros M Inv Hr Ad Slot Index Value Shape Query Low Width Bound Cell Diff Apart Run.
destruct(returned_decl _ _ _ _ _ _ _ Run)as(tv&last&Read&Rest& ->).
pose proof Inv as(((Rows&_) &_&Frozen) &_);destruct(Rows ad r Hr)as(Field&InDom&_).
cbn[ProofBatch0071.QVI.loc eval extra.OPT_MMAP]in Read;rewrite Ad in Read;cbn in Read.
rewrite !(proj1 WORD_ADD_0)in Read;destruct(classical_dec _)in Read;[|discriminate Read];rewrite Field in Read;injection Read as<-.
set(u:=set_var(strlit "t")(Val(Word(Yo r)))s)in*.
assert(Iu:Yd6 X s0 u hp rows R out)by exact(Yl0 X s0 s u hp rows R out eq_refl Inv).
assert(T:Ya u(strlit "t")(Yo r))by(unfold u,Ya;apply YnZ).
assert(K:Ya u(strlit "slot")slot)by(unfold u,Ya;rewrite Yke by discriminate;exact Slot).
assert(I:Ya u(strlit "idx")idx)by(unfold u,Ya;rewrite Yke by discriminate;exact Index).
assert(V:FLOOKUP(locals u)(strlit "new_value")=Some nv)by(unfold u;rewrite Yke by discriminate;exact Value).
pose proof(YeMJ X s0 u hp rows R out ad r slot Iu Hr Query)as Key.
exact(YexV X s0 u last rows ad r hp R out slot idx nv ret base len a Iu Hr M T K I V Shape Key Low Width Bound Cell Diff Apart Rest).
Qed.
End Qb76.
Module Qb77.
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
Import alignment.
Import QVI Qab QN QT QJ.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QdO.
Local Abbreviation Yyc:= (Yh guestFn_add_storage_write).
Local Abbreviation after_ensure:= (Dec(strlit "t")One(panLang.Load One(Op asm.Add[ProofBatch0071.QVI.loc "ad";Const(n2w 0)]))YU6).
Import Qb6w Qb6x Qb70 QCf QaQ Qat Qb71 Qb76.
End Qb77.
Module Qb78.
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
Import QN QT QU QZ Qa7 QmZ.
Open Scope N_scope.
Local Opaque Yi evaluate.
Import QQ Qae Qad Qbe Qr7 Qaa QaQ QZ QJ Qab.
Import alignment.
Import Parameters.
Import Qha QaT Qaa QWV QWq.
Import QES Q2y QY Quw Qag.
Local Opaque guestAst.
Import Qac QEf QatY QatZ QG QcH Qau QCf QdO Qatu QauE QCz QrA.
Theorem YexX {F}(start s t:state 64 F)ad tab1 accounts rv segments records zones:mapped start ->base_addr start=n2w sourceBase ->reached QG.entry_call start Y9X s ->Yn s tab1 ->sourceBase<=w2n tab1 ->w2n tab1<=w2n Yy ->aligned 3 tab1 ->Ya s(strlit "ad")ad ->96<=w2n ad ->w2n ad+40<=w2n tab1 ->FLOOKUP(globals s)(strlit "bal_accounts")=Some(ValWord accounts) ->sourceBase<=w2n accounts ->Yo6 s ad accounts 20 24 segments(fun _ p=>records p) ->account_list_catalog s ad segments records zones -> (forall b len,segments b len ->88<=w2n b/\24<=len/\w2n b+len<=w2n ad) -> (forall caller key,reached Y9X s YZ0 caller ->Ya caller(strlit "addr")key ->w2n key+20<=dimword 64/\forall a,YcI key 20 a ->exists b len,segments b len/\YD b len a) ->evaluate(Y9X,s)=(Some(panSem.Return rv),t) ->rv=ValWord ad/\exists end_fields hp fresh,Yn t hp/\aligned 3 hp/\w2n ad+40<=w2n end_fields/\w2n end_fields<=w2n hp<=w2n Yy/\ Yo6 t hp accounts 20 24(YqW segments ad end_fields) (fun _ p=>Ye9Y records ad p) /\account_list_catalog t hp(YqW segments ad end_fields)(Ye9Y records ad)(Ye9Z zones ad fresh) /\(forall k b len,fresh k b len ->w2n ad<=w2n b) /\(exists l,Yl t ad 16=Word l/\forall k b len,fresh k b len ->w2n l<=w2n b) /\Ye3j s t segments.
Proof.
intros M Base Enter H Low High Al A Older Old Tab Floor In Catalog Bounds Query Run.
pose proof(path_mapped _ _ _ _ M Enter)as Ms.
destruct(Ye3e s t ad tab1 rv Ms H Low High Al A Old Run)as(caller&fin&tab2&l1&l2&l3&d1&d2&d3&stop&At&Publish&Exit&Mc&AdC&Hc&S1&S2&L1&D1&L2&D2&L3&D3&Before&New).
destruct(Ye3h caller fin rv(proj1 Mc)Publish)as(tab&key&Table&Key).
destruct accounts_key_preserved as(Entries&Good).
assert(Tc:FLOOKUP(globals caller)(strlit "bal_accounts")=Some(ValWord accounts))by(rewrite(proj2(Yaf _ _ Entries _ _ _ _(proj1 Ms)Good At));exact Tab).
rewrite Tc in Table;injection Table as<-.
assert(Dom:memaddrs caller=memaddrs s)by(rewrite(proj2 Ms);exact(proj2 Mc)).
pose proof(Ye3n s caller ad stop accounts 20 24 3 segments(fun _ p=>records p)In ltac:(lia)Dom(reached_byte_order _ _ _ _ At)eq_refl(or_introl(or_introl eq_refl)) (fun b len Own=>proj2(proj2(Bounds b len Own)))Before)as Index.
pose proof(Ye4S caller(n2w 0)ad tab1 tab2 l1 l2 l3 d1 d2 d3 stop(New(n2w 0)ltac:(right;change(w2n(n2w 0:word 64))with 0;lia))ltac:(lia)L1 D1 L2 D2 L3(proj1 D3))as(Lists&Range&Apart).
assert(OldLists:account_list_catalog caller ad segments records zones).
{ refine(Ye96 s caller ad ad segments segments records zones Catalog ltac:(lia) (fun b len Own=>proj2(proj2(Bounds b len Own))) (fun _ _ S=>S)_).
intros b len x Own Cell;apply Before;unfold YD in Cell;specialize(Bounds b len Own);lia. }
pose proof(Ye9a caller ad stop segments records zones _ OldLists(fun b len Own=>proj2(proj2(Bounds b len Own)))ltac:(lia)Lists Range Apart)as Added.
assert(Wider:Yo6 caller stop accounts 20 24(YqW segments ad stop)(fun _ p=>Ye9Y records ad p)).
{ destruct Index as[E|(Layout&Values)];[left;exact E|right;split;[exact Layout|]].
refine(YbnW caller accounts _ _ _ _ Values);intros p Known u Same;right;exact(Known u Same). }
destruct(Query caller key At Key)as(Fit&Covered).
assert(Space:forall b len,YqW segments ad stop b len ->88<=w2n b/\24<=len/\w2n b+len<=w2n stop).
{ intros b len[B|(-> & ->)];[specialize(Bounds b len B)|];lia. }
destruct(Ye8N caller fin ad stop accounts key rv(fun _ p=>Ye9Y records ad p) (YqW segments ad stop)Mc Hc(Ye8P start caller stop M Base(reached_trans _ _ _ _ _ _ Enter At)Hc) (proj2 D3)Floor AdC Tc Key Wider ltac:(intros;left;reflexivity)Space ltac:(intros a W;destruct(Covered a W)as(b&len&B&Cell);exists b,len;split;[left;exact B|exact Cell])Fit Publish)as(Result&hp&Ptr&Align&Room&Next&Values&Resident&Kept).
assert(Final:Ye3j caller t(YqW segments ad stop)).
{ intros b len x Own Cell;change(memory(Yj t)x=memory caller x);rewrite Exit;exact(Kept b len x Own Cell). }
split;[exact Result|exists stop,hp,(Ye4Q l1 l2 l3 d1 d2 d3);split;[change(Yn(Yj t)hp);rewrite Exit;exact Ptr|split;[exact Align|split;[lia|split;[exact Room|]]]]].
split;[change(Yo6(Yj t)hp accounts 20 24(YqW segments ad stop)(fun _ p=>Ye9Y records ad p));rewrite Exit;exact Next|split].
- eapply Ye96;[exact Added|lia|intros b len Own;exact(proj2(proj2(Space b len Own)))|auto|exact Final].
- split;[intros k b len R;specialize(Range k b len R);lia|]. split.
+exists l1;split.
*unfold Yl;rewrite(Final ad(w2n stop-w2n ad)_(or_intror(conj eq_refl eq_refl)))by(unfold YD;rewrite Yq by(pose proof(w2n_lt tab1);lia);lia).
destruct(New(n2w 0)ltac:(right;change(w2n(n2w 0:word 64))with 0;lia))as(_&_&Bal&_);exact(proj1(proj2(proj1 Bal))).
*intros[]b len[[->_]|[->_]];lia.
+intros b len a OldSeg Cell;rewrite(Final b len a(or_introl OldSeg)Cell);apply Before;specialize(Bounds b len OldSeg);unfold YD in Cell;lia.
Qed.
End Qb78.
Module Qb79.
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
Import QN QT QU QZ Qa7 QmZ.
Open Scope N_scope.
Local Opaque Yi evaluate.
Import QQ Qae Qad Qbe Qr7 QaQ QZ QJ Qab.
Import alignment.
Import Parameters.
Import Qha QaT QWq.
Import QY.
Local Opaque guestAst.
Import QEf QCz QG QcH Qau Qac Qata Qatb.
Lemma builder_index_transport {F}(s t:state 64 F)hp tab size stride segments owns:memory t=memory s ->memaddrs t=memaddrs s ->be t=be s ->Yo6 s hp tab size stride segments owns ->Yo6 t hp tab size stride segments owns.
Proof. destruct s,t;cbn[panSem.memory panSem.memaddrs panSem.be];intros Mem Dom Endian;subst;exact(fun I=>I). Qed.
Import QCf QdO QauE Qatu Qb78 QauQ.
Theorem YexY {F}(start s t:state 64 F)ad accounts key rv segments records zones:mapped start ->base_addr start=n2w sourceBase ->reached QG.entry_call start YDp s ->Yn s ad ->sourceBase<=w2n ad<=w2n Yy ->96<=w2n ad ->FLOOKUP(globals s)(strlit "bal_accounts")=Some(ValWord accounts) ->sourceBase<=w2n accounts ->Ya s(strlit "addr")key ->Yo6 s ad accounts 20 24 segments(fun _ p=>records p) ->account_list_catalog s ad segments records zones -> (forall b len,segments b len ->88<=w2n b/\24<=len/\w2n b+len<=w2n ad) -> (forall a,YcI key 20 a ->exists b len,segments b len/\YD b len a) ->w2n key+20<=dimword 64 ->evaluate(YDp,s)=(Some(panSem.Return rv),t) ->rv=ValWord ad/\exists end_fields hp fresh,Yn t hp/\aligned 3 hp/\w2n ad+40<=w2n end_fields/\w2n end_fields<=w2n hp<=w2n Yy/\ Yo6 t hp accounts 20 24(YqW segments ad end_fields) (fun _ p=>Ye9Y records ad p) /\account_list_catalog t hp(YqW segments ad end_fields)(Ye9Y records ad)(Ye9Z zones ad fresh) /\(forall k b len,fresh k b len ->w2n ad<=w2n b) /\(exists l,Yl t ad 16=Word l/\forall k b len,fresh k b len ->w2n l<=w2n b) /\Ye3j s t segments.
Proof.
intros M B Enter H(Low&High)Older Tab Base Key In Catalog Bounds Query Fit Run.
pose proof(path_mapped _ _ _ _ M Enter)as Ms.
destruct(Ye8Q s t ad accounts key rv Ms H Low High Tab Key Run)as(entry&fin&tab1&At&Fill&Exit&Me&He& (Lo&Hi) &Al&Ad&Old&G&Ke&Mem&Dom&Endian).
assert(EntryCatalog:account_list_catalog entry ad segments records zones).
{ eapply Ye96;[exact Catalog|lia|intros b len Own;exact(proj2(proj2(Bounds b len Own)))|auto|intros b len x Own Cell;rewrite Mem;reflexivity]. }
destruct(YexX start entry fin ad tab1 accounts rv segments records zones M B(reached_trans _ _ _ _ _ _ Enter At)He Lo Hi Al Ad Older Old G Base(builder_index_transport s entry ad accounts 20 24 segments(fun _ p=>records p)Mem Dom Endian In)EntryCatalog Bounds ltac:(intros caller k Here K;unfold Ya in K,Ke;rewrite(Ye8X F entry caller(proj1 Me)Here),Ke in K;injection K as<-;exact(conj Fit Query))Fill)as(Result&end_fields&hp&fresh&Ptr&Align&Size&Room&Next&Lists&NewRange& (l&Offset&FloorList) &Kept).
split;[exact Result|exists end_fields,hp,fresh;split;[change(Yn(Yj t)hp);rewrite Exit;exact Ptr|split;[exact Align|split;[exact Size|split;[exact Room|]]]]].
split;[change(Yo6(Yj t)hp accounts 20 24(YqW segments ad end_fields)(fun _ p=>Ye9Y records ad p));rewrite Exit;exact Next|split].
- eapply Ye96;[exact Lists|lia| |auto|].
+intros b len[S|(-> & ->)];[specialize(Bounds b len S)|];lia.
+intros b len x S C;change(memory(Yj t)x=memory fin x);rewrite Exit;reflexivity.
- split;[exact NewRange|]. split.
+exists l;split;[change(Yl(Yj t)ad 16=Word l);rewrite Exit;exact Offset|exact FloorList].
+intros b len a OldSeg Cell;change(memory(Yj t)a=memory s a);rewrite Exit;change(memory fin a=memory s a);rewrite(Kept b len a OldSeg Cell),Mem;reflexivity.
Qed.
End Qb79.
Module Qb7A.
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
Import QN QT QU QZ Qa7 QmZ.
Open Scope N_scope.
Local Opaque Yi evaluate.
Import QQ Qae Qad Qbe Qr7 QaQ QZ QJ Qab.
Import alignment.
Import Parameters.
Import Qha QaT.
Import QY.
Local Opaque guestAst.
Import QEf QCz QG QcH Qau Qac Qatk Qatn Qato QdO QauE QiL Qb79 QauR.
Definition YexZ {F}(s:state 64 F)ptr records zones(rs:word 64->Prop)(zs:YAR):= (forall p,rs p ->records p \/p=ptr) /\forall b len,YNG rs zs b len ->YNG records zones b len \/exists l,Yl s ptr 16=Word l/\w2n l<=w2n b.
Theorem Yexa {F}(start s t:state 64 F)hp accounts key ptr segments records zones:mapped start ->base_addr start=n2w sourceBase ->reached QG.entry_call start(Yh guestFn_bal_ensure_account)s ->Yn s hp ->aligned 3 hp ->w2n hp<=w2n Yy ->96<=w2n hp ->FLOOKUP(globals s)(strlit "bal_accounts")=Some(ValWord accounts) ->Ya s(strlit "addr")key ->Yo6 s hp accounts 20 24 segments(fun _ p=>records p) ->account_list_catalog s hp segments records zones -> (forall b len,segments b len ->88<=w2n b/\24<=len/\w2n b+len<=w2n hp) -> (forall a,YcI key 20 a ->exists b len,segments b len/\YD b len a) ->w2n key+20<=dimword 64 ->evaluate(Yh guestFn_bal_ensure_account,s)=(Some(panSem.Return(ValWord ptr)),t) ->exists next more records' zones',Yn t next/\aligned 3 next/\w2n hp<=w2n next<=w2n Yy/\ (forall b len,segments b len ->more b len) /\(forall b len,more b len ->88<=w2n b/\24<=len/\w2n b+len<=w2n next) /\ Yo6 t next accounts 20 24 more(fun _ p=>records' p) /\account_list_catalog t next more records' zones' /\records' ptr/\YpJ hp segments records zones more records' zones' /\YexZ t ptr records zones records' zones' /\Ye3j s t segments.
Proof.
intros M B Enter H Al High Older Table Key In Catalog Bounds Query Fit Run.
pose proof(path_mapped _ _ _ _ M Enter)as Ms.
destruct(Ye8s s hp accounts 20 24 segments(fun _ p=>records p)In)as(Layout&Values).
pose proof(Ye8t s hp accounts 20 24 Ms Layout)as Base.
pose proof(Ye8o s accounts hp Ms Layout)as Low.
destruct(Ye8r s t accounts key ptr records Ms Table Key Values Run)as[(Member&Fr)|(entry&fin&At&Tail&Pre&K&Exit)].
- exists hp,segments,records,zones;split;[change(Yn(Yj t)hp);rewrite Fr;exact H|split;[exact Al|split;[lia|split;[auto|split;[exact Bounds|]]]]].
split;[change(Yo6(Yj t)hp accounts 20 24 segments(fun _ p=>records p));rewrite Fr;exact In|split].
+eapply catalog_same_frame;[exact Fr|intros b len S;exact(proj2(proj2(Bounds b len S)))|exact Catalog].
+split;[exact Member|split;[apply Y7t|]]. split;[split;intros;left;assumption|]. intros b len a Seg Cell;change(memory(Yj t)a=memory s a);rewrite Fr;reflexivity.
- assert(He:Yn entry hp)by(change(Yn(Yj entry)hp);rewrite Pre;exact H).
assert(Te:FLOOKUP(globals entry)(strlit "bal_accounts")=Some(ValWord accounts))by(change(FLOOKUP(globals(Yj entry))(strlit "bal_accounts")=Some(ValWord accounts));rewrite Pre;exact Table).
assert(Ie:Yo6 entry hp accounts 20 24 segments(fun _ p=>records p))by(change(Yo6(Yj entry)hp accounts 20 24 segments(fun _ p=>records p));rewrite Pre;exact In).
assert(Ce:account_list_catalog entry hp segments records zones)by(eapply catalog_same_frame;[exact Pre|intros b len S;exact(proj2(proj2(Bounds b len S)))|exact Catalog]).
destruct(YexY start entry fin hp accounts key(ValWord ptr)segments records zones M B(reached_trans _ _ _ _ _ _ Enter At)He(conj Low High)Older Te Base K Ie Ce Bounds Query Fit Tail)as(Result&end_fields&next&fresh&Ptr&Align&Size&Room&Next&Rows&NewRange& (l&Slot&ListBase) &Kept).
injection Result as Eq;subst ptr.
exists next,(YqW segments hp end_fields),(Ye9Y records hp),(Ye9Z zones hp fresh);split;[change(Yn(Yj t)next);rewrite Exit;exact Ptr|split;[exact Align|split;[lia|split;[intros;left;assumption|split]]]].
+intros b len[Old|(-> & ->)];[specialize(Bounds b len Old)|];lia.
+split;[change(Yo6(Yj t)next accounts 20 24(YqW segments hp end_fields)(fun _ p=>Ye9Y records hp p));rewrite Exit;exact Next|split].
*eapply catalog_same_frame;[exact Exit|intros b len[S|(-> & ->)];[specialize(Bounds b len S)|];lia|exact Rows].
*split;[left;reflexivity|split;[split;[intros;left;assumption|split;[intros p[->|R];[right;lia|left;exact R]|apply Ye9e;exact NewRange]]|]]. split.
-- split;[intros p[->|Old];tauto|].
intros b len(p&kind&A&Z);unfold Ye9Z in Z;destruct(decide(p=hp))as[->|N].
++right;exists l;split;[change(Yl(Yj t)hp 16=Word l);rewrite Exit;exact Slot|exact(ListBase kind b len Z)].
++left;exists p,kind;destruct A as[Eq|Old];[congruence|auto].
-- intros b len a Seg Cell;change(memory(Yj t)a=memory s a);rewrite Exit;change(memory fin a=memory s a);rewrite(Kept b len a Seg Cell);change(memory(Yj entry)a=memory s a);rewrite Pre;reflexivity.
Qed.
End Qb7A.
Module Qb7B.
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
Import QN QT QU Qa7 QmZ.
Open Scope N_scope.
Local Opaque Yi evaluate.
Import QQ Qad Qbe Qr7 QaQ QJ Qab.
Import alignment.
Import Parameters.
Import Qha QaT.
Import QES Qag.
Local Opaque guestAst.
Import QCz QG QcH Qau Qac Qatk Qato QdO QiL Qb7A.
Theorem Yexb {F}(start s t:state 64 F)hp tab segments records zones key ptr:mapped start ->base_addr start=n2w sourceBase ->reached QG.entry_call start(Yh guestFn_bal_ensure_account)s ->YcW s hp tab segments records zones ->aligned 3 hp ->w2n hp<=w2n Yy ->Ya s(strlit "addr")key -> (forall a,YcI key 20 a ->exists b len,segments b len/\YD b len a) ->w2n key+20<=dimword 64 ->evaluate(Yh guestFn_bal_ensure_account,s)=(Some(panSem.Return(ValWord ptr)),t) ->exists stop more rs zs,aligned 3 stop/\w2n hp<=w2n stop<=w2n Yy/\rs ptr/\ (forall b len,segments b len ->more b len) /\Ye3j s t segments/\YpJ hp segments records zones more rs zs/\YexZ t ptr records zones rs zs/\YcW t stop tab more rs zs.
Proof.
intros M Base Enter(H&Name&Floor&Bounds&Index&Lists)Al High Key Query Fit Run.
pose proof(path_mapped _ _ _ _ M Enter)as Ms.
destruct(Ye8s s hp tab 20 24 segments(fun _ p=>records p)Index)as(Layout&_).
pose proof(Ye8o s tab hp Ms Layout)as Low.
destruct(Yexa start s t hp tab key ptr segments records zones M Base Enter H Al High ltac:(unfold sourceBase in Low;lia)Name Key Index Lists Bounds Query Fit Run)as(stop&more&rs&zs&Ptr&Align&Grow&Ext&Sized&Next&Post&Member&Progress&Private&Kept).
exists stop,more,rs,zs;split;[exact Align|split;[exact Grow|split;[exact Member|split;[exact Ext|split;[exact Kept|split;[exact Progress|split;[exact Private|]]]]]]].
split;[exact Ptr|split;[|exact(conj Floor(conj Sized(conj Next Post)))]].
rewrite(Yao _ _(proj1 accounts_key_preserved)(Yh guestFn_bal_ensure_account,s)(proj1 Ms)eq_refl _ _ Run);exact Name.
Qed.
End Qb7B.
Module Qb7C.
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
Import alignment.
Import QVI Qab QN QT QJ.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QdO.
Local Abbreviation Yyc:= (Yh guestFn_add_storage_write).
Local Abbreviation after_ensure:= (Dec(strlit "t")One(panLang.Load One(Op asm.Add[ProofBatch0071.QVI.loc "ad";Const(n2w 0)]))YU6).
Import Qat.
End Qb7C.
Module Qb7D.
Import Base Classical.
Import words.
Import panSem.
Import QdO QiL QCf QeB Qau QZ.
Open Scope N_scope.
Definition Yexc {F}(s:state 64 F)(records:word 64->Prop)(b:word 64)len:= (records b/\len=40) \/exists ad kind,records ad/\Yl s ad(Yvu kind)=Word b/\len=24.
Theorem Yexd {F}(t:state 64 F)hp top tab parts records zones more rs zs(c:word 64)k:YpJ hp parts records zones more rs zs ->YcW t top tab more rs zs ->w2n c+k<=w2n hp ->(forall ad,records ad ->YU ad 40 c k) -> (forall b len,YNG records zones b len ->YU b len c k) ->forall b len,Yexc t rs b len ->YU b len c k.
Proof.
intros(_&GrowRecords&GrowZones) (_&_&_&_&_&Lists)Below Recs Zones b len[(R& ->)|(ad&kind&R&Slot& ->)].
- destruct(GrowRecords b R)as[Old|New];[exact(Recs b Old)|right;lia].
- destruct(YeA0 t top more rs zs ad kind b Lists R Slot)as(base&n&Region&Start&End).
destruct(GrowZones base n(ex_intro _ ad(ex_intro _ kind(conj R Region))))as[Old|Fresh];[|right;lia].
destruct(Zones base n Old);[left|right];lia.
Qed.
End Qb7D.
Module QE0.
Import Base Classical.
Import words.
Import panSem.
Import QCe QxX QdQ QgU Qau QZ.
Open Scope N_scope.
Theorem YLT {F}(s:state 64 F)hp tab P vals parts b n c k:YTJ s hp tab P vals ->YT2 s hp tab 20 24 parts b n ->P c k ->YU b n c k.
Proof.
intros Ac(ks&ns&ord&pos&cap&Layout&Limit&Min&Count&_&Piece)Owned.
assert(Use:forall keys nodes order p capacity,YdN s tab keys nodes order p 20 24 capacity ->Yl s tab 80=Word(n2w capacity) ->w2n order+(capacity+1)*8<=w2n hp ->Yxb P tab 24 keys nodes order capacity ->YU b n c k).
{ intros keys nodes order p capacity Other Read Bound Sep.
destruct Layout as(_&_&_&_&_&_&_& (_&Keys) & (_&Nodes) &_& (_&Order)).
destruct Other as(_&_&_&_&_&_&_& (_&Keys') & (_&Nodes') &_& (_&Order')).
rewrite Keys in Keys';injection Keys' as<-;rewrite Nodes in Nodes';injection Nodes' as<-;rewrite Order in Order';injection Order' as<-.
rewrite Count in Read;injection Read as Eq;rewrite !N.mod_small in Eq by(pose proof(w2n_lt hp);lia);subst capacity.
destruct(Sep c k Owned)as(T&K&N' &O).
destruct Piece as[[-> ->]|[[-> ->]|[[-> ->]|[-> ->]]]];unfold YU in*;tauto. }
destruct Ac as[(keys&nodes&order&half&Ly&Head&_&_&_&_&_&End&Sep)| ((keys&nodes&order&half&p&next&Sep& ((Ly&Head) &_) &_&_&_&_&_&_&End) &_)].
- exact(Use _ _ _ _ _ Ly(proj2(Head 80(n2w(2*half))ltac:(auto)))End Sep).
- exact(Use _ _ _ _ _ Ly(proj2(Head 80(n2w(2*half))ltac:(auto)))End Sep).
Qed.
Import QtM Qat QCf QeB.
Theorem Yexe {F}(s:state 64 F)hp tab registry R X parts records zones rec r:YgV s hp tab registry R X ->registry rec r -> (forall b len,(records b/\len=40 \/exists ad kind,records ad/\Yl s ad(Yvu kind)=Word b/\len=24) -> (forall c k,YV r c k ->YU b len c k) /\(forall c k,R c k ->YU b len c k)) ->forall b len,YeW s hp tab parts records zones b len -> (forall c k,YV r c k ->YU b len c k) /\(forall c k,R c k ->YU b len c k).
Proof.
intros(_&_&Accounts)Row Other b len[Table|Memory];[|exact(Other b len Memory)].
split;intros c k Owned;apply(YLT s hp tab(YtK registry R X)(YAc registry)parts b len c k Accounts Table).
- right;right;exists rec,r;exact(conj Row(or_introl Owned)).
- left;exact Owned.
Qed.
End QE0.
Module QAW.
Import Base Classical.
Import words.
Import panSem.
Import QdO QiL QCf QeB Qau QZ Qb7A Qb7D Qat QqU QE0 QtM QR8.
Open Scope N_scope.
Definition YlM(registry:word 64->table_instance->Prop) (R:word 64->N->Prop)records zones:=forall c k,R c k \/(exists p r,registry p r/\YV r c k) -> (forall ad,records ad ->YU ad 40 c k) /\forall b len,YNG records zones b len ->YU b len c k.
Theorem Yexf {F} X(origin s u:state 64 F)hp h rows nextrows R out tab parts records zones more rs zs ptr r:Yd6 X origin s hp rows R out ->YcW s hp tab parts records zones ->YgV u h tab nextrows R X ->nextrows ptr r ->YcW u h tab more rs zs -> (rows ptr r \/exists l,ptr=hp/\Yl u ptr 16=Word l/\forall c k,YV r c k ->w2n ptr+40<=w2n c/\w2n c+k<=w2n l) ->YpJ hp parts records zones more rs zs ->YexZ u ptr records zones rs zs ->YlM rows R records zones ->forall b len,YeW u h tab more rs zs b len -> (forall c k,YV r c k ->YU b len c k) /\(forall c k,R c k ->YU b len c k).
Proof.
intros Group Cat Accounts Row Current Origin Grow(Created&NewZones)Apart.
refine(Yexe u h tab nextrows R X more rs zs ptr r Accounts Row _).
intros b len Private.
assert(Old:forall c k,w2n c+k<=w2n hp ->(R c k \/exists p q,rows p q/\YV q c k) ->YU b len c k).
{ intros c k End Member;destruct(Apart c k Member)as(Rec&Zones).
exact(Yexd u hp h tab parts records zones more rs zs c k Grow Current End Rec Zones b len Private). }
split.
- intros c k Seg;destruct Origin as[Existing|(l& -> &Offset&Extent)].
+apply Old;[|right;exists ptr,r;auto].
destruct(proj1(proj1(proj1 Group))ptr r Existing)as(_&_& (_&Ready&_) &_).
exact(proj2(proj2(YCN s hp r c k Ready Seg))).
+destruct(Extent c k Seg)as(Low&High);destruct Cat as(_&_&_&Bounds&_&Catalog).
destruct Catalog as[Lists Recs Coverage RecordApart ListApart Limit].
destruct Private as[(Member& ->)|(ad&kind&Member&Slot& ->)].
*destruct(Created b Member)as[Was| ->];[|left;exact Low].
destruct(Recs b Was)as(v&n&O&Start&End);specialize(Bounds v n O);left;lia.
*destruct(YeA0 u h more rs zs ad kind b(proj2(proj2(proj2(proj2(proj2 Current)))))Member Slot)as(v&n&Zone&Start&End).
destruct(NewZones v n(ex_intro _ ad(ex_intro _ kind(conj Member Zone))))as[(q&j&Src&Z)|(l' &Observed&Floor)].
-- specialize(Limit q j v n Src Z);left;lia.
-- rewrite Offset in Observed;injection Observed as<-;right;lia.
- intros c k L;apply Old;[exact(proj2(proj2(proj1(proj2 Group)c k L)))|left;exact L].
Qed.
End QAW.
Module Qb7E.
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
Import alignment.
Import QVI Qab QN QT QJ.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QdO.
Local Abbreviation Yyc:= (Yh guestFn_add_storage_write).
Local Abbreviation after_ensure:= (Dec(strlit "t")One(panLang.Load One(Op asm.Add[ProofBatch0071.QVI.loc "ad";Const(n2w 0)]))YU6).
Import Qb6w Qb6x Qb70 QCf QaQ Qat Qb71 Qb76 Qb7C QAW.
End Qb7E.
Module Qb7F.
Import list.
Import pan_commonProps.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import QZ.
Open Scope N_scope.
Import alignment.
Import Qat Qbi QbO Qa0 QeX Qc2 Qau QfS Qae QaJ QaD QaT Qa9 QQ QT QJ QZ QaQ Qb5 Qbh QaR QiN QdO Qbm QbE Qdq QeH Qas.
Import Base.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import QaD QZ QT Qaa QiN QeR QQ QbO Qab QJ QaJ Qau Qae Qad.
Open Scope N_scope.
Import Qbh Qbi Qbm QbE Qdq Qa0 Qa9 QaR QqA Qmu QlO QiL QCf Qw6 QWs QeR Qpl Qb3 QMF.
Import Qlq.
Theorem Yexg {F}(s t:state 64 F)bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first hp top(X:word 64->N->Prop)extra(post:word 64->(word 64->N->Prop)->(word 64->Prop)->YAR->Prop):let owns:=Yai(YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop in mapped s ->Yd2 s bs pl rows n bo arr tx log buf cell dir floor packet(w2n stop-w2n packet)msg fence first owns extra ->Yn s hp ->Yn t top ->aligned 3 top ->w2n hp<=w2n top<=w2n Yy ->Yj7 s bs tx msg owns X -> (forall parts records zones old fresh,extra hp parts records zones ->YcW s hp dir parts records zones ->List.Forall2(YaU s bs)(block_rows++[YaL])old ->List.Forall2(YaU s tx)tx_rows fresh ->Ydn s hp(YdP(YbE bs pl rows n log bo arr(BuilderKeyBuffer buf)tx)tx)(old++fresh) -> (forall r,List.In r(old++fresh) ->YvK parts records zones r) ->exists more rs zs,YpJ hp parts records zones more rs zs/\YcW t top dir more rs zs/\post top more rs zs) -> (forall ix,FLOOKUP(globals s)(Yag false)=Some(ValWord(Yo ix)) ->YaB s hp ix ->forall b n,YV ix b n ->X b n) -> (forall k,List.In k[strlit "bs";strlit "ts";strlit "bal_accounts";Yag false] ->FLOOKUP(globals t)k=FLOOKUP(globals s)k) ->memaddrs t=memaddrs s ->be t=be s ->(forall b n a,X b n ->YD b n a ->memory t a=memory s a) ->Yd2 t bs pl rows n bo arr tx log buf cell dir floor packet(w2n stop-w2n packet)msg fence first owns post.
Proof.
intros owns M(Tables&h0&parts&records&zones&old&fresh&index&H0&Dir&B&T&Group&Strong&Sep&Name&Width&Start&Ready&Apart&Scratch&Safe&Floor&Bound&Regions& ((Packet&Heat) &Evidence) &IX)H Stop Al Span Cover DirCover IxCover G Dom Byte Keep.
unfold Yn in H0,H;rewrite H in H0;injection H0 as<-.
pose proof Tables as(h&os&fs&ws&Ptr&_&Max&Bl&Tr&Fence&Msg&Top&_).
unfold Yn in Ptr;rewrite H in Ptr;injection Ptr as<-.
destruct(YBr s bs tx msg fence first hp owns Tables H)as(os0&fs0&ws0&Block&Tx&Warm&Gr&Recover).
assert(Read:forall a,Yi1 bs tx msg((os0++fs0)++ws0)a ->memory t a=memory s a).
{ intros a C;destruct(Cover hp os0 fs0 ws0 H Block Tx Warm Gr a C)as(b&n' &O&Word);exact(Keep b n' a O Word). }
assert(RowWords:forall r,List.In r((os0++fs0)++ws0) ->forall b n a,YV r b n ->YD b n a ->memory t a=memory s a).
{ intros r I b k a Seg Word;apply Read;right;right;right;exists r,b,k;auto. }
assert(BoEq:old=os0).
{ apply(Yif s hp hp bs _ _ _ B Block);intros r I;[exact(proj1(proj1 Group r(in_or_app _ _ _(or_introl I))))|exact(proj1(proj1 Gr r(in_or_app _ _ _(or_introl(in_or_app _ _ _(or_introl I))))))]. }
assert(TxEq:fresh=fs0).
{ apply(Yif s hp hp tx _ _ _ T Tx);intros r I;[exact(proj1(proj1 Group r(in_or_app _ _ _(or_intror I))))|exact(proj1(proj1 Gr r(in_or_app _ _ _(or_introl(in_or_app _ _ _(or_intror I))))))]. }
subst os0 fs0.
assert(FKeep:forall b n a,(b=bs/\n=80 \/b=tx/\n=72 \/b=msg/\ n=176) ->YD b n a ->memory t a=memory s a).
{ intros b k a[[-> ->]|[[-> ->]|[-> ->]]]W;apply Read;unfold Yi1;tauto. }
assert(Full:Y7 t bs tx msg fence first owns).
{ apply(Recover t top Stop Al Span(G(strlit "bs")ltac:(cbn;tauto)) (G(strlit "ts")ltac:(cbn;tauto))Dom Byte).
intros a[C|[C|[C|(r&base&k&I&S&C)]]];[apply(FKeep _ _ _(or_introl(conj eq_refl eq_refl))C)|apply(FKeep _ _ _(or_intror(or_introl(conj eq_refl eq_refl)))C)|apply(FKeep _ _ _(or_intror(or_intror(conj eq_refl eq_refl)))C)|exact(RowWords r I base k a S C)]. }
destruct(DirCover parts records zones old fresh Evidence Dir B T Group Sep)as(more&rs&zs&Step&Dt&Post).
assert(Protect:forall b k,YcP parts records zones b k ->YcP more rs zs b k).
{ intros b k O;pose proof O as((q&m&Q&A&E) &_);pose proof(proj1(proj2(proj2(proj2 Dir)))q m Q).
apply(Y1i hp _ _ _ _ _ _ _ _ O ltac:(lia)Step). }
assert(Move:forall r,YaB s hp r ->(forall b k a,YV r b k ->YD b k a ->memory t a=memory s a) ->YaB t top r).
{ intros r(Base&W&Wide&Live)Kept;split;[exact Base|split;[exact W|split;[exact Wide|]]].
exact(Ygu s t hp top _ _ _(table_lanes r)_ Live(proj1 Span)W eq_refl Dom Byte Kept). }
assert(Ix:YaB t top index).
{ apply(Move index Ready);intros b k a Seg Word;exact(Keep b k a(IxCover index Name Ready b k Seg)Word). }
assert(HeatT:YC0 t top more rs zs msg).
{ split;[exact(Protect _ _(proj1 Heat))|exists ws0;split].
- apply(transfer_table_bindings s t msg _ _ 176 ltac:(pose proof(w2n_lt hp);lia));[|exact(conj Dom(fun a=>FKeep _ _ a(or_intror(or_intror(conj eq_refl eq_refl)))))|exact Warm].
intros row[<-|[<-|[]]];vm_compute;discriminate.
- intros r I;pose proof(proj1(proj1 Gr r(in_or_app _ _ _(or_intror I))))as R.
split;[|intros b k S;apply Protect;exact(YeZQ s hp parts records zones msg Heat ws0 Warm(fun q J=>proj1(proj1 Gr q(in_or_app _ _ _(or_intror J))))r I b k S)].
destruct R as(Base&W&Wide&Live);split;[exact Base|split;[exact W|split;[exact Wide|]]].
exact(Ymt s t hp top _ _ _(table_lanes r)_ Live(proj1 Span)W eq_refl Dom Byte(fun b k a=>RowWords r(in_or_app _ _ _(or_intror I))b k a)). }
split;[exact Full|exists top,more,rs,zs,old,fresh,index];do 18(split;[shelve|]);exact IX. Unshelve. all:try assumption;try lia.
- apply(transfer_table_bindings s t bs _ _ 80 ltac:(pose proof(w2n_lt hp);lia));[|exact(conj Dom(fun a=>FKeep _ _ a(or_introl(conj eq_refl eq_refl))))|exact B].
intros spec I;apply in_app_or in I as[I|[<-|[]]];[exact(YjB _ _ block_rows_checked _ I)|reflexivity].
- apply(transfer_table_bindings s t tx _ _ 72 ltac:(pose proof(w2n_lt hp);lia));[|exact(conj Dom(fun a=>FKeep _ _ a(or_intror(or_introl(conj eq_refl eq_refl)))))|exact T].
intros spec I;unfold tx_rows in I;cbn[List.In]in I;repeat destruct I as[<-|I];try contradiction;reflexivity|| (vm_compute;discriminate).
- eapply YlZ;[exact Group|exact(proj1 Span)|exact Dom|exact Byte|intros r b k a I;exact(RowWords r(in_or_app _ _ _(or_introl I))b k a)].
- intros r I Case;apply Move;[apply(Strong r I)|exact(RowWords r(in_or_app _ _ _(or_introl I)))].
destruct Case as[Old|(i&Off&Slot)];[now left|right;exists i;split;[exact Off|]].
unfold Yl in*;rewrite<-Slot;symmetry;apply(FKeep tx 72 _(or_intror(or_introl(conj eq_refl eq_refl)))).
unfold YD;assert(i+8<=72)by(cbn in Off;lia);rewrite Yq by(pose proof(w2n_lt hp);lia);lia.
- intros r I b k S;apply Protect;exact(Sep r I b k S).
- rewrite G by(cbn;tauto);exact Name.
- intros b k S;apply Protect;exact(Safe b k S).
- exact(YeA1 hp dir _ _ _ _ _ _ floor Floor Bound Step).
- destruct Regions as(Bs&TxR&Ce&Bu&Ky);repeat first[split;[apply Protect;assumption|]|apply Protect;assumption].
- exact(conj(conj(Protect _ _ Packet)HeatT)Post).
Qed.
End Qb7F.
Module Qb7G.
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
Import QayM QayL Q2y QWq QWV QaQ Qae Qad QU QJ QaT QY Qab QQ QN QT Qaa.
Import alignment.
Open Scope N_scope.
Local Opaque evaluate Yi.
Theorem Yexh {F}(s t:state 64 F)ad tab1 ret:mapped s ->Yn s tab1 ->sourceBase<=w2n tab1 ->w2n tab1<=w2n Yy ->aligned 3 tab1 ->Ya s(strlit "ad")ad ->w2n ad+40<=w2n tab1 ->evaluate(Y9X,s)=(Some(panSem.Return ret),t) ->exists(caller fin:state 64 F)tab2 l1 l2 l3 d1 d2 d3 stop,YCS caller ad tab1 l1(Build_record_table 0 32 32 4) /\YeLn caller/\FLOOKUP(locals caller)(strlit "addr")=FLOOKUP(locals s)(strlit "addr") /\reached Y9X s YZ0 caller/\evaluate(YZ0,caller)=(Some(panSem.Return ret),fin) /\ Yj t=Yj fin/\mapped caller/\Ya caller(strlit "ad")ad/\Yn caller stop/\w2n tab1+88<=w2n tab2/\w2n tab2+88<=w2n l1/\ w2n l1+24<=w2n d1/\w2n d1+160<=w2n l2/\w2n l2+24<=w2n d2/\w2n d2+64<=w2n l3/\w2n l3+24<=w2n d3/\w2n d3+48<=w2n stop<=w2n Yy/\ (forall a,w2n a+8<=w2n ad ->memory caller a=memory s a) /\forall out,w2n stop<=w2n out \/w2n out+96<=w2n l1 ->Ye3d caller out ad tab1 tab2 l1 l2 l3 d1 d2 d3 stop.
Proof.
intros M H Low High Al A Old Run;rewrite ensure_fields_schedule in Run.
destruct(YeLq s t 0 _ ad tab1 ret M H Low High Al A ltac:(lia)Old Run)as(u&fin1&tab2&P1& (Mu&Hu&Au&AdU&Space1&T1&Keep1) &Tail1&Mem&KA1).
destruct(YeLr u fin1 8 _ ad tab2 ret Mu Hu ltac:(lia) (proj2 Space1)Au AdU ltac:(lia)ltac:(lia)Tail1)as(v&l1&P2& (Mv&Hv&Av&AdV&Space2&T2&Keep2) &Tail2&KA2).
destruct(YeLu v fin1 ad l1 ret Mv Hv(proj2 Space2)AdV ltac:(lia)Tail2)as(caller&fin&l2&l3&d1&d2&d3&stop&HA&KA3&P3&Publish&Exit&Mc&AdC&Hc&L1&S1&L2&S2&L3&S3&Keep3&Lists).
assert(T1v:YCS v ad tab1 l1(Build_record_table 0 32 32 4)).
{ apply(Ye3c u v ad tab1 tab2 l1 0[8]Mu Mv T1);try lia;try solve[cbn;intuition lia].
intros a Bound Off;apply Keep2;[exact Bound|apply Off;cbn;auto]. }
assert(Carry:forall off tab,(off=0 \/off=8) ->w2n ad+40<=w2n tab ->YCS v ad tab l1(Build_record_table off 32 32 4) ->YCS caller ad tab stop(Build_record_table off 32 32 4)).
{ intros off tab Id Below T;apply(Ye3c v caller ad tab l1 stop off[16;24;32]Mv Mc T);try lia;try solve[cbn;intuition lia];exact Keep3. }
exists caller,fin,tab2,l1,l2,l3,d1,d2,d3,stop;split.
{ apply(Ye3c v caller ad tab1 l1 l1 0[16;24;32]Mv Mc T1v);try lia;try solve[cbn;intuition lia];exact Keep3. }
split;[exact HA|];split;[rewrite KA3,KA2,KA1;reflexivity|];split;[rewrite ensure_fields_schedule;exact(reached_trans _ _ _ _ _ _ P1(reached_trans _ _ _ _ _ _ P2 P3))|].
split;[exact Publish|split;[exact(eq_trans Mem Exit)|split;[exact Mc|split;[exact AdC|split;[exact Hc|]]]]].
split;[lia|split;[lia|split;[exact L1|split;[exact S1|split;[exact L2|split;[exact S2|split;[exact L3|split;[exact S3|]]]]]]]].
split.
{ intros a LowA;assert(Away:forall i,i<=32 ->a<>(ad+n2w i)%w).
{ intros i Bound Eq;rewrite Eq in LowA;rewrite Yq in LowA by(pose proof(w2n_lt tab1);lia);lia. }
rewrite Keep3,Keep2,Keep1;try reflexivity;try lia;try(apply Away;lia).
intros i[<-|[<-|[<-|[]]]];apply Away;lia. }
intros out Order;split;[apply Carry;[now left|exact Old|exact T1v]|split;[apply Carry;[now right|lia|exact T2]|exact(Lists out Order)]].
Qed.
End Qb7G.
Module QPp.
Import Base Classical.
Import words.
Import panSem.
Import QxX Qau Qkk.
Open Scope N_scope.
Import QE0 QsF QdO QCz.
Lemma YYj {F}(s:state 64 F)hp dir P vals ks ns ord half b n:accounts_at s hp dir P vals ks ns ord half ->Yr5 dir ks ns ord(2*half)24 b n ->YT2 s hp dir 20 24 P b n.
Proof.
intros[(Ly&Head&_&Min&_&_&_&End&Sep)| (pos&next&Sep& ((Ly&Head) &_) &_&_&Min&_&_&_&End&_)]Piece.
- exists ks,ns,ord,(n2w 0),(2*half);split;[exact Ly|split;[exact End|split;[lia|]]];exact(conj(proj2(Head 80(n2w(2*half))ltac:(auto)))(conj Sep Piece)).
- exists ks,ns,ord,pos,(2*half);split;[exact Ly|split;[exact End|split;[lia|]]];exact(conj(proj2(Head 80(n2w(2*half))ltac:(auto)))(conj Sep Piece)).
Qed.
Lemma Yexi {F}(s:state 64 F)hp dir P vals ks ns ord half parts records zones b n ad k p len:accounts_at s hp dir P vals ks ns ord half ->Yr5 dir ks ns ord(2*half)24 b n ->YcW s hp dir parts records zones ->records ad ->zones ad k p len ->YU b n p len.
Proof.
intros AT Seg(_&_&_&_&Index&Lists)Rec Zone.
destruct(catalog_coverage _ _ _ _ _ Lists ad k p len Rec Zone)as(q&span&Protected&Start&End).
pose proof(YYj s hp dir P vals ks ns ord half b n AT Seg)as Piece.
pose proof(YLT s hp dir parts(Ye3k s parts(fun _ x=>records x))P b n q span Index Piece Protected)as[Before|After];unfold YU;lia.
Qed.
End QPp.
Module Qb7H.
Import Base Classical.
Import words alignment.
Import panSem.
Import string.
Import mlstring.
Import Ast.
Import Parameters.
Import QCe QsF QPp QE0 Qau QgU QCz QdO QcH QT Qae QU QQ Qad.
Open Scope N_scope.
Lemma Yexj {F}(s:state 64 F)hp tab P Q v w:sourceBase<=w2n tab ->YTJ s hp tab P v ->YTJ s hp tab Q w ->YTJ s hp tab(fun b len=>P b len \/Q b len)v.
Proof.
intros Low A B;destruct(YGp _ _ _ _ _ A)as(ks&ns&ord&half&AT).
apply(Y4Q _ _ _ _ _ ks ns ord half).
assert(Sep:Yxb(fun b len=>P b len \/Q b len)tab 24 ks ns ord(2*half)).
{ apply YeM9;intros b n[Own|Own]c k Seg.
- exact(proj2(proj2(proj2(YeM4 s hp tab P v ks ns ord half Low AT c k Seg)))b n Own).
- exact(YLT s hp tab Q w P c k b n B(YYj s hp tab P v ks ns ord half c k AT Seg)Own). }
destruct AT as[(Ly&Hd&Em&Mn&Ak&An&Ao&End&_)| (pos&next&_&Ready&Nx&Twice&Mn&Ak&An&Ao&End&Rows)].
- left;exact(conj Ly(conj Hd(conj Em(conj Mn(conj Ak(conj An(conj Ao(conj End Sep)))))))).
- right;exists pos,next;exact(conj Sep(conj Ready(conj Nx(conj Twice(conj Mn(conj Ak(conj An(conj Ao(conj End Rows))))))))).
Qed.
Definition Yexk {F}(s:state 64 F)(hp tab key:word 64):=exists(Q:word 64->N->Prop)vals,YTJ s hp tab Q vals/\ (forall b len,Q b len ->88<=w2n b/\24<=len/\w2n b+len<=w2n hp) /\ forall a,YcI key 20 a ->exists b len,Q b len/\YD b len a.
Lemma Yexl {F}(s t:state 64 F)hp top tab key:Yexk s hp tab key ->w2n hp<=w2n top ->memaddrs t=memaddrs s ->be t=be s -> (forall a,w2n a+8<=w2n hp ->memory t a=memory s a) ->Yexk t top tab key.
Proof.
intros(Q&vals&A&Fits&Cover)Grow Dom Byte Keep.
exists Q,vals;split;[exact(YeLl s t hp top tab Q Q vals vals A Grow Dom Byte(fun b len O=>or_introl O)(fun v O=>O)Keep)|].
split;[intros b len O;specialize(Fits b len O);lia|exact Cover].
Qed.
Lemma Yexm {F}(s:state 64 F)hp tab parts records zones key:YcW s hp tab parts records zones -> (forall a,YcI key 20 a ->exists b len,parts b len/\YD b len a) ->Yexk s hp tab key.
Proof.
intros(_&_&_&Fits&Index&Lists)Cover.
exists parts,(Ye3k s parts(fun _ ad=>records ad));exact(conj Index(conj Fits Cover)).
Qed.
Theorem Yexn {F}(s t:state 64 F)heap acc owns vals key ad ret:YTJ s heap acc owns vals ->(forall b len,owns b len ->88<=w2n b/\24<=len/\w2n b+len<=w2n heap) ->Yexk s heap acc key ->w2n key+20<=dimword 64 ->Yn s heap ->aligned 3 heap ->w2n heap<=w2n Yy ->sourceBase<=w2n acc ->mapped s ->Ya s(strlit "t")acc ->Ya s(strlit "key")key ->Ya s(strlit "value")ad ->vals ad ->evaluate(Yh guestFn_htab_set,s)=(Some(panSem.Return ret),t) ->exists stop,Yn t stop/\aligned 3 stop/\w2n heap<=w2n stop<=w2n Yy/\YTJ t stop acc owns vals/\ forall b len a,owns b len ->YD b len a ->memory t a=memory s a.
Proof.
intros State Bounds(Q&vs&Other&QB&Qry)Fit Hp Al Limit Base M T K V Own Run.
destruct(YeLm s t heap acc(fun b len=>owns b len \/Q b len)vals key ad ret(Yexj s heap acc owns Q vals vs Base State Other)ltac:(intros b len[I|I];[apply Bounds|apply QB];exact I)ltac:(intros a W;destruct(Qry a W)as(b&n&I&C);exists b,n;exact(conj(or_intror I)C))Fit Hp Al Limit Base M T K V Own Run)as(top&H&A&Span&Both&Keep).
exists top;refine(conj H(conj A(conj Span(conj _(fun b n a I=>Keep b n a(or_introl I)))))).
exact(YeLl t t top top acc _ owns vals vals Both(N.le_refl _)eq_refl eq_refl(fun b n I=>or_introl(or_introl I))(fun v I=>I)(fun a _=>eq_refl)).
Qed.
End Qb7H.
Module Qb7I.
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
Import QN QT QU Qaa QaB Qvb Qbe Qf0 QZ Qag Qae Qad QaQ Qau Q0p QZ7.
Import alignment.
Import Qat QNP Qa9.
Import Qbg Qcq.
Import Qks.
Import QN QT QU QZ Qaa Qad QQ Qae Qab Qax QaB QgM Qjy QJ QaQ Qau Qvb QZ7 QVI.
Import SourceSemantics.
Import extra.
Import Qks Qjy QaB Qvb.
Import QiF Qa7 Qap QgI QdH Qr7 Q6R Q8B QYL Qhl QaBh QaT.
Import Qef Qnj Qha QgV Qkb QiP Q8a QR8.
Import QqU.
Import QCe.
Import Base.
Import QmZ QWV QWq QaX QCe QqU Q8a.
Import Parameters SourceSemantics.
Import list.
Import finite_map alist.
Import Quw Qev QES ProtectedGlobal.
Import QbX.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import Qb7G QtM Qb7H.
Theorem Yexo {F} X(s0 s t:state 64 F)heap rows R out acc key ptr:Yd6 X s0 s heap rows R out ->YgV s heap acc rows R X ->mapped s ->Ya s(strlit "addr")key ->Yexk s heap acc key ->w2n key+20<=dimword 64 ->evaluate(YDp,s)=(Some(panSem.Return(ValWord ptr)),t) ->exists heap' rows', (exists r l,ptr=heap/\ rows' ptr r/\(forall p q,rows' p q ->rows p q \/(p=ptr/\q=r)) /\Yl t ptr 16=Word l/\ forall c k,YV r c k ->w2n ptr+40<=w2n c/\w2n c+k<=w2n l) /\w2n heap<=w2n heap' /\(forall rec r,rows rec r ->rows' rec r) /\YAc rows' ptr/\ Yd6 X s0 t heap' rows' R out/\YgV t heap' acc rows' R X.
Proof.
intros Inv(Acc&Base&AS)M K Q Fit Run.
pose proof Inv as(G&Reg);pose proof Reg as(Below&Data&Disj&Formed&Ro&Hp&Al&Limit).
pose proof(YeLz s heap acc _ _ AS)as AccB.
destruct(Below out 96 Ro)as(O1&_&O3).
destruct(Ybd _ _ _ _ _ _ _ _ Run)as(vs&b&ls&rt&val&z&u&Args&Look&CallA&Tail& ->).
cbn[extra.OPT_MMAP eval]in Args;injection Args as<-.
assert(Decl:FLOOKUP Yi(strlit "alloc")=Some([(strlit "n",One)],(Yh guestFn_alloc,One)))by(vm_compute;reflexivity).
unfold lookup_code in Look;rewrite(proj1 M),Decl in Look;destruct(_&&_)%bool in Look;[injection Look as<- <- <-|discriminate Look].
lazymatch type of CallA with evaluate(_,?en)=_=>destruct(Yd8 en z(n2w 40)val(proj1 M)eq_refl CallA)as(p&Ptr&Grow&Lim2& -> &Mem&Gz)end.
change(FLOOKUP(globals s)(strlit "heap_ptr")=Some(ValWord p))in Ptr;pose proof Hp as Hp';unfold Yn in Hp';rewrite Hp' in Ptr;injection Ptr as<-.
set(tab1:=Yac heap(n2w 40))in*.
specialize(Grow Limit);change(w2n heap+40<=w2n tab1)in Grow.
lazymatch type of Tail with evaluate(_,?en)=_=>set(entry:=en)in*end.
assert(Me:mapped entry)by exact(YI _ _ _ _ CallA M).
assert(He:Yn entry tab1)by(change(FLOOKUP(globals z)(strlit "heap_ptr")=Some(ValWord tab1));rewrite Gz,FLOOKUP_UPDATE;reflexivity).
assert(Te:FLOOKUP(globals entry)(strlit "bal_accounts")=Some(ValWord acc))by(change(FLOOKUP(globals z)(strlit "bal_accounts")=Some(ValWord acc));rewrite Gz,FLOOKUP_UPDATE;exact Acc).
assert(Ke:FLOOKUP(locals entry)(strlit "addr")=Some(ValWord key))by(unfold entry;rewrite Yke by discriminate;exact K).
destruct(evaluate_invariants _ _ _ _ CallA)as(DomZ&_&BeZ&_).
destruct(Yexh entry u heap tab1 _ Me He ltac:(unfold sourceBase in*;lia)Lim2 ltac:(apply aligned_align)(YaS _ _ _)Grow Tail)as(caller&fin&tab2&l1&l2&l3&d1&d2&d3&stop&Extent&HA&KA&At&Pub&FrU&Mc&AdC&Hc&Bd1&Bd2&Bd3&Bd4&Bd5&Bd6&Bd7& (Bd8&Bd9) &Before&Fresh).
assert(Kc:FLOOKUP(locals caller)(strlit "addr")=Some(ValWord key))by(rewrite KA;exact Ke).
destruct accounts_key_preserved as(Entries&Good).
assert(Ac:FLOOKUP(globals caller)(strlit "bal_accounts")=Some(ValWord acc))by(rewrite(proj2(Yaf _ _ Entries _ _ _ _(proj1 Me)Good At));exact Te).
assert(DomC:memaddrs caller=memaddrs s)by(rewrite(proj2 Mc);exact(eq_sym(proj2 M))).
assert(BeC:be caller=be s)by(rewrite(reached_byte_order _ _ _ _ At);change(be z=be s);exact BeZ).
assert(MemKeep:forall a,w2n a+8<=w2n heap ->memory caller a=memory s a).
{ intros a Ba;rewrite(Before a Ba);change(memory z a=memory s a);rewrite Mem;reflexivity. }
pose proof(YeLT X s0 s caller heap heap rows R R G(N.le_refl _)DomC BeC(fun a _ B=>MemKeep a B)(fun b l H=>or_introl H)(fun l H=>H))as G1.
destruct(Fresh out ltac:(right;lia))as(T1&_&Lfirst&_).
destruct T1 as((Dom0&Cell0) &T88&Empty1).
destruct(YeLP caller l1 tab1 R YBT ltac:(unfold sourceBase in*;lia) (proj2(proj2 Extent))ltac:(intros b0 n0 Rb;destruct(Below b0 n0 Rb);lia))as(ks&ns&ord&half&St&Segs).
assert(Upper:forall c k,YV(fresh_row tab1 ks ns ord half)c k ->w2n c+k<=w2n l1).
{ intros c k S;exact(proj2(proj2(YCN caller l1 _ c k(proj1(proj2 St))S))). }
assert(StHigh:YeHt caller stop(fresh_row tab1 ks ns ord half)R).
{ destruct St as(Width&Ready&Apart&Own);exact(conj Width(conj(Ysp caller l1 stop _ Ready ltac:(lia))(conj Apart Own))). }
set(rn:=fresh_row tab1 ks ns ord half)in*.
assert(Cell:memory caller heap=Word(Yo rn)).
{ unfold Yl in Cell0;rewrite(proj1 WORD_ADD_0)in Cell0;exact Cell0. }
assert(DomH:memaddrs caller heap)by(rewrite(proj1 WORD_ADD_0)in Dom0;exact Dom0).
pose proof(YeLw X s0 caller heap stop rows R heap rn G1(N.le_refl _)ltac:(lia)ltac:(change(w2n heap+40<=w2n tab1);lia)ltac:(lia)Cell DomH StHigh ltac:(intros b0 n0 Rb;destruct(Below b0 n0 Rb);right;lia)Segs ltac:(intros b0 n0 Rb;exact(proj2(proj2(Below b0 n0 Rb))))ltac:(lia))as G2.
set(rows':=fun rec q=>rows rec q \/(rec=heap/\q=rn))in*.
pose proof(HA stop Hc)as AlC.
assert(RegC:Y8X caller stop R out).
{ apply(regions_kept s caller heap stop R out Reg Hc AlC ltac:(lia)).
intros b0 n0 a0 Rb Ca;apply MemKeep;destruct(Below b0 n0 Rb);unfold YD in Ca;lia. }
assert(InvC:Yd6 X s0 caller stop rows' R out)by exact(conj G2 RegC).
assert(ASc:YTJ caller stop acc(YtK rows' R X)(YAc rows')).
{ apply(YeLl s caller heap stop acc _ _ _ _ AS ltac:(lia)DomC BeC);[|intros v(r&H);exists r;left;exact H|exact MemKeep].
intros b0 n0[Rb|[Xb|(rec&r& [H|(-> & ->)] & [Seg|(-> & ->)])]].
- left;left;exact Rb.
- left;right;left;exact Xb.
- left;right;right;exists rec,r;split;[exact H|left;exact Seg].
- left;right;right;exists rec,r;split;[exact H|right;split;reflexivity].
- right;pose proof(Segs b0 n0 Seg);change(w2n tab1<=w2n b0)in H;lia.
- right;lia. }
unfold YZ0 in Pub.
destruct(YaG(Call(Some(None,None))(strlit "htab_set")_)_ _ _ _ eq_refl Pub)as(mid&CallP&Back).
destruct(call_none _ _ _ _ CallP)as(b2&ls2&rt2&v2&z2&EntryP&BodyP& ->).
pose proof EntryP as(vs2&Args2&Look2&_).
change(extra.OPT_MMAP(eval caller)[Var Global(strlit "bal_accounts");Var Local(strlit "addr");Var Local(strlit "ad")]=Some vs2)in Args2.
cbn[extra.OPT_MMAP eval]in Args2;rewrite Ac,Kc,AdC in Args2;injection Args2 as<-.
unfold lookup_code in Look2;rewrite(proj1 Mc),YeIH in Look2;destruct(_&&_)%bool in Look2;[injection Look2 as<- <- _|discriminate Look2].
lazymatch type of BodyP with evaluate(_,?x)=_=>set(en2:=x)in*end.
destruct(Yexn en2 z2 stop acc(YtK rows' R X)(YAc rows')key heap v2 ASc(YeLy X s0 caller stop rows' R out InvC) (Yexl s caller heap stop acc key Q ltac:(lia)DomC BeC MemKeep)Fit Hc AlC Bd9 ltac:(lia)Mc eq_refl eq_refl eq_refl ltac:(exists rn;right;split;reflexivity)BodyP)as(stop2&Ht2&At2&Bound2&AS2&Keep2).
destruct(evaluate_invariants _ _ _ _ BodyP)as(Dom2&_&Be2&_).
pose proof(return_var _ _ _ _ Back)as Rv;cbn[set_locals locals]in Rv;rewrite AdC in Rv;injection Rv as<-.
pose proof(Yao(strlit "bal_accounts")Yht Entries(Yh guestFn_htab_set,en2)(proj1 Mc)setter_keeps_accounts _ _ BodyP)as GA.
assert(Fz:Yj(set_locals(locals caller)z2)=Yj z2)by reflexivity.
assert(FinalFrame:Yj u=Yj z2)by(rewrite FrU,(return_state _ _ _ _ Back);reflexivity).
exists stop2,rows';split.
{ exists rn,l1;split;[reflexivity|split;[right;split;reflexivity|split;[intros p q D;exact D|split]]].
- change(memory u(heap+n2w 16)%w=Word l1);rewrite(f_equal(fun st=>memory st(heap+n2w 16)%w)FinalFrame:memory u _=memory z2 _).
rewrite(Keep2 heap 24 _);[exact(proj1(proj2(proj1 Lfirst)))|right;right;exists heap,rn;split;[right;auto|right;auto]|].
unfold YD;rewrite Yq by(pose proof(w2n_lt tab1);lia);lia.
- intros c k In;pose proof(Segs c k In);split;[change(w2n tab1<=w2n c)in H;lia|exact(Upper c k In)]. }
split;[lia|split;[intros rec r H;left;exact H|split;[exists rn;right;split;reflexivity|]]].
assert(Fin:Yj u=Yj z2).
{ rewrite FrU,(return_state _ _ _ _ Back);reflexivity. }
split.
- apply(Yl0 X s0 z2);[transitivity(Yj u);[reflexivity|exact Fin]|].
split;[exact(YeLx X s0 caller z2 stop stop2 rows' R G2 ltac:(lia)Dom2 Be2 Keep2)|].
apply(regions_kept caller z2 stop stop2 R out RegC Ht2 At2 ltac:(lia)).
intros b0 n0 a0 Rb Ca;exact(Keep2 b0 n0 a0(or_introl Rb)Ca).
- assert(AI:YgV z2 stop2 acc rows' R X)by(split;[rewrite GA;exact Ac|split;[exact Base|exact AS2]]).
lazymatch goal with|-YgV ?T _ _ _ _ _=>change(YgV(Yj T)stop2 acc rows' R X);replace(Yj T)with(Yj z2)by(rewrite<-Fin;reflexivity)end.
exact AI.
Qed.
End Qb7I.
Module Qb7J.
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
Import QN QT QU Qbe Qf0 QZ QaQ Qau QZ7.
Import alignment.
Import Qat Qa9.
Import QN QT QU QZ QQ Qab Qax QgM Qjy QJ QaQ Qau QcH Qvg QZU QFU QZ7 QVI.
Import SourceSemantics.
Import extra.
Import QFU Qjy QZU Qvg.
Import QaxO.
Import QiF Qa7 Qap QgI QdH Qr7 Q6R Q8B QYL Qhl QaBh QaT.
Import Qef Qnj Qha QgV Qkb QiP.
Import QqU.
Import Base.
Import QmZ QaX QqU.
Import Parameters SourceSemantics.
Import list.
Import finite_map alist.
Import ProtectedGlobal.
Import QbX.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QtM Qb7I Qb7H.
Theorem Yexp {F} X(s0 s t:state 64 F)heap rows R out acc key ptr:Yd6 X s0 s heap rows R out ->YgV s heap acc rows R X ->mapped s ->Ya s(strlit "addr")key ->Yexk s heap acc key ->w2n key+20<=dimword 64 ->evaluate(Yh guestFn_bal_ensure_account,s)=(Some(panSem.Return(ValWord ptr)),t) ->exists heap' rows',(forall p q,rows' p q ->rows p q \/exists l,p=ptr/\ptr=heap/\Yl t ptr 16=Word l/\forall c k,YV q c k ->w2n ptr+40<=w2n c/\w2n c+k<=w2n l) /\w2n heap<=w2n heap' /\(forall rec r,rows rec r ->rows' rec r) /\(exists r,rows' ptr r/\ (rows ptr r \/ (exists l,ptr=heap/\Yl t ptr 16=Word l/\forall c k,YV r c k ->w2n ptr+40<=w2n c/\w2n c+k<=w2n l))) /\ Yd6 X s0 t heap' rows' R out/\YgV t heap' acc rows' R X.
Proof.
intros Inv AI M K Q Fit Run.
pose proof AI as(Acc&Base&AS).
rewrite ensure_body_exact in Run.
destruct(Ybd _ _ _ _ _ _ _ _ Run)as(vs&b&ls&rt&val&z1&u&Args&Look&Get&Tail& ->).
change(extra.OPT_MMAP(eval s)[Var Global(strlit "bal_accounts");Var Local(strlit "addr")]=Some vs)in Args.
cbn[extra.OPT_MMAP eval]in Args;rewrite Acc,K in Args;injection Args as<-.
unfold lookup_code in Look;rewrite(proj1 M),Ybmu in Look;destruct(_&&_)%bool in Look;[injection Look as<- <- _|discriminate Look].
lazymatch type of Get with evaluate(_,?x)=_=>set(en:=x)in*end.
assert(Cen:code en=Yi)by exact(proj1 M).
assert(Te:Ya en(strlit "t")acc)by reflexivity.
assert(Ke:Ya en(strlit "key")key)by reflexivity.
pose proof(YeM2 s heap acc rows R X AS)as Outer.
pose proof(Ysl en z1 val Cen Get)as Fr.
set(s1:=set_var(strlit "m")val(set_locals(locals s)z1))in*.
assert(F1:Yj s1=Yj s)by(transitivity(Yj z1);[reflexivity|rewrite Fr;reflexivity]).
assert(M1:mapped s1)by(change(mapped(Yj s1));rewrite F1;exact M).
assert(I1:Yd6 X s0 s1 heap rows R out)by exact(Yl0 X s0 s s1 heap rows R out F1 Inv).
assert(A1:YgV s1 heap acc rows R X)by(change(YgV(Yj s1)heap acc rows R X);rewrite F1;exact AI).
assert(Ms:FLOOKUP(locals s1)(strlit "m")=Some val)by(unfold s1;apply YnZ).
assert(K1:Ya s1(strlit "addr")key)by(unfold Ya,s1;rewrite Yke by discriminate;exact K).
clearbody s1.
rewrite evaluate_eqn in Tail;cbn[evaluate_body]in Tail;rewrite fix_clock_evaluate in Tail.
lazymatch type of Tail with context[evaluate(?g,s1)]=>set(guard:=g)in Tail end.
destruct(evaluate(guard,s1))as[[res|]u1]eqn:Gd in Tail.
- injection Tail as Eres Eu;subst u1 res.
unfold guard in Gd;rewrite evaluate_eqn in Gd;cbn[evaluate_body]in Gd.
destruct(YHP en z1 val Get)as[Missing|(st&v&_&_&Hit)].
{ assert(G:eval s1(Cmp NotEqual(RField 0(Var Local(strlit "m")))(Const(n2w 0)))=Some(ValWord(n2w 0)))by(cbn[eval];rewrite Ms,Missing;reflexivity).
rewrite G in Gd;change(negb(bool_decide((n2w 0:word 64)=n2w 0)))with false in Gd.
rewrite evaluate_eqn in Gd;cbn[evaluate_body]in Gd;discriminate Gd. }
assert(G:eval s1(Cmp NotEqual(RField 0(Var Local(strlit "m")))(Const(n2w 0)))=Some(ValWord(n2w 1)))by(cbn[eval];rewrite Ms,Hit;reflexivity).
rewrite G in Gd;change(negb(bool_decide((n2w 1:word 64)=n2w 0)))with true in Gd.
pose proof(YeM1 _ _ _ _ Gd)as Ev;cbn[eval]in Ev;rewrite Ms,Hit in Ev;cbn in Ev;injection Ev as ->.
rewrite Hit in Get.
pose proof(YJ0 en z1 acc key ptr _ Cen Te Ke Outer Get)as Own.
pose proof(YeIM _ _ _ _ Gd)as Fu.
exists heap,rows;split;[intros;left;assumption|];split;[lia|split;[intros rec r H;exact H|split;[destruct Own as(r&H);exists r;exact(conj H(or_introl H))|split]]].
+apply(Yl0 X s0 s1);[exact Fu|exact I1].
+lazymatch goal with|-YgV ?T _ _ _ _ _=>change(YgV(Yj T)heap acc rows R X);replace(Yj T)with(Yj s1)by(rewrite<-Fu;reflexivity)end.
exact A1.
- unfold guard in Gd;rewrite evaluate_eqn in Gd;cbn[evaluate_body]in Gd.
destruct(YHP en z1 val Get)as[Missing|(st&v&_&_&Hit)].
2:{ assert(G:eval s1(Cmp NotEqual(RField 0(Var Local(strlit "m")))(Const(n2w 0)))=Some(ValWord(n2w 1)))by(cbn[eval];rewrite Ms,Hit;reflexivity).
rewrite G in Gd;change(negb(bool_decide((n2w 1:word 64)=n2w 0)))with true in Gd.
exact(False_ind _(YeIL _ _ _ Gd)). }
assert(G:eval s1(Cmp NotEqual(RField 0(Var Local(strlit "m")))(Const(n2w 0)))=Some(ValWord(n2w 0)))by(cbn[eval];rewrite Ms,Missing;reflexivity).
rewrite G in Gd;change(negb(bool_decide((n2w 0:word 64)=n2w 0)))with false in Gd.
rewrite evaluate_eqn in Gd;cbn[evaluate_body]in Gd;injection Gd as<-.
assert(Q1:Yexk s1 heap acc key)by(change(Yexk(Yj s1)heap acc key);rewrite F1;exact Q).
destruct(Yexo X s0 s1 u heap rows R out acc key ptr I1 A1 M1 K1 Q1 Fit Tail)as(heap' &rows' & (r&l&Eq&Row&Class&Field&Bounds) &Le&Incl&Own&I2&A2).
exists heap',rows';split;[intros p q Member;destruct(Class p q Member)as[Old|(-> & ->)];[now left|right;exists l;auto]|];split;[exact Le|split;[exact Incl|split;[exists r;split;[exact Row|right;exists l;exact(conj Eq(conj Field Bounds))]|split]]].
+apply(Yl0 X s0 u);[reflexivity|exact I2].
+lazymatch goal with|-YgV ?T _ _ _ _ _=>change(YgV(Yj T)heap' acc rows' R X);replace(Yj T)with(Yj u)by reflexivity end.
exact A2.
Qed.
Theorem Yexq {F} X(s0 s t:state 64 F)heap rows R out acc key ptr:Yd6 X s0 s heap rows R out ->YgV s heap acc rows R X ->mapped s ->Ya s(strlit "addr")key -> (forall a,YcI key 20 a ->exists b n,X b n/\YD b n a) ->w2n key+20<=dimword 64 ->evaluate(Yh guestFn_bal_ensure_account,s)=(Some(panSem.Return(ValWord ptr)),t) ->exists heap' rows',(forall p q,rows' p q ->rows p q \/exists l,p=ptr/\ptr=heap/\Yl t ptr 16=Word l/\forall c k,YV q c k ->w2n ptr+40<=w2n c/\w2n c+k<=w2n l) /\w2n heap<=w2n heap' /\(forall rec r,rows rec r ->rows' rec r) /\(exists r,rows' ptr r/\ (rows ptr r \/ (exists l,ptr=heap/\Yl t ptr 16=Word l/\forall c k,YV r c k ->w2n ptr+40<=w2n c/\w2n c+k<=w2n l))) /\ Yd6 X s0 t heap' rows' R out/\YgV t heap' acc rows' R X.
Proof.
intros Group Accounts M Key Query Fit Run.
refine(Yexp X s0 s t heap rows R out acc key ptr Group Accounts M Key _ Fit Run).
exists(YtK rows R X),(YAc rows);split;[exact(proj2(proj2 Accounts))|split].
- exact(YeLy X s0 s heap rows R out Group).
- intros a W;destruct(Query a W)as(b&n&I&C);exists b,n;exact(conj(or_intror(or_introl I))C).
Qed.
End Qb7J.
Module Qb7K.
Import Base Classical.
Import words.
Import panSem.
Import QdO QiL QCf Qau QZ Qb7A QAW Qat QqU QR8.
Open Scope N_scope.
Theorem Yexr {F} X(origin s u:state 64 F)hp h rows nextrows R out tab parts records zones more rs zs ptr:Yd6 X origin s hp rows R out ->YcW s hp tab parts records zones ->YcW u h tab more rs zs ->YpJ hp parts records zones more rs zs ->YexZ u ptr records zones rs zs -> (forall p r,nextrows p r ->rows p r \/exists l,p=ptr/\ptr=hp/\Yl u ptr 16=Word l/\ forall c k,YV r c k ->w2n ptr+40<=w2n c/\w2n c+k<=w2n l) ->YlM rows R records zones ->YlM nextrows R rs zs.
Proof.
intros Group Cat Dir(_&GrowRecords&GrowZones) (Created&NewZones)Registry Apart c k Source.
destruct Cat as(_&_&_&Bounds&_& [Lists Recs Covers RA LA Limit]).
assert(Carry:w2n c+k<=w2n hp ->(R c k \/exists p r,rows p r/\YV r c k) -> (forall ad,rs ad ->YU ad 40 c k) /\forall b len,YNG rs zs b len ->YU b len c k).
{ intros End Member;destruct(Apart c k Member)as(OldRec&OldZone);split.
- intros p Known;destruct(GrowRecords p Known);[apply OldRec;assumption|right;lia].
- intros b len Known;destruct(GrowZones b len Known);[apply OldZone;assumption|right;lia]. }
destruct Source as[L|(p&r&Member&Seg)].
- apply Carry;[exact(proj2(proj2(proj1(proj2 Group)c k L)))|auto].
- destruct(Registry p r Member)as[Was|(l& -> & -> &Field&Ext)].
+apply Carry;[|right;exists p,r;auto].
destruct(proj1(proj1(proj1 Group))p r Was)as(_&_& (_&Ready&_) &_).
exact(proj2(proj2(YCN s hp r c k Ready Seg))).
+destruct(Ext c k Seg)as(Low&High);split.
*intros ad Known;destruct(Created ad Known)as[Old| ->];[|left;exact Low].
destruct(Recs ad Old)as(b&n&O&Start&End);specialize(Bounds b n O);left;lia.
*intros b len Known;destruct(NewZones b len Known)as[(p&j&Old&Z)|(l' &Seen&Start)].
-- specialize(Limit p j b len Old Z);left;lia.
-- rewrite Field in Seen;injection Seen as<-;right;lia.
Qed.
Theorem Yexs {F}(s:state 64 F)hp tab parts records zones rows rows' R R':YcW s hp tab parts records zones ->YlM rows R records zones -> (forall c k,R' c k ->R c k \/w2n hp<=w2n c) -> (forall p r,rows' p r ->forall c k,YV r c k -> (exists old,rows p old/\YV old c k) \/w2n hp<=w2n c) ->YlM rows' R' records zones.
Proof.
intros(_&_&_&Bounds&_& [Lists Recs Covers RA LA Limit])Apart Regions Registry c k Source.
assert(New:w2n hp<=w2n c ->(forall ad,records ad ->YU ad 40 c k) /\ forall b len,YNG records zones b len ->YU b len c k).
{ intros Start;split.
- intros ad Old;destruct(Recs ad Old)as(b&n&O&B&E);specialize(Bounds b n O);left;lia.
- intros b len(p&j&Member&Z);specialize(Limit p j b len Member Z);left;lia. }
destruct Source as[L|(p&r&Member&Seg)].
- destruct(Regions c k L)as[Old|Above];[apply Apart;auto|exact(New Above)].
- destruct(Registry p r Member c k Seg)as[(old&O&Sg)|Above];[apply Apart;right;exists p,old;auto|exact(New Above)].
Qed.
End Qb7K.
Module Qb7L.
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
Import alignment.
Import QVI QqU QtM QU QQ Qac QcZ Qab QN QT QJ QY QcH Qau Qae.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import Ql7 QCz QiL QdO QG Qfv.
Local Abbreviation Yyc:= (Yh guestFn_add_storage_write).
Local Abbreviation after_ensure:= (Dec(strlit "t")One(panLang.Load One(Op asm.Add[ProofBatch0071.QVI.loc "ad";Const(n2w 0)]))YU6).
Import Qat QZ Qb7B Qb7A Qb7J Qb7K QAW.
Theorem Yext {F} X(initial s0 s t:state 64 F)hp rows R out acc key ret segments records zones:mapped initial ->base_addr initial=n2w sourceBase ->reached QG.entry_call initial Yyc s ->Yd6 X s0 s hp rows R out ->YgV s hp acc rows R X ->YcW s hp acc segments records zones ->Ya s(strlit "addr")key ->w2n key+20<=dimword 64 -> (forall a,YcI key 20 a ->exists b n,X b n/\YD b n a) -> (forall a,YcI key 20 a ->exists b n,segments b n/\YD b n a) ->YlM rows R records zones ->evaluate(Yyc,s)=(Some(panSem.Return ret),t) ->exists u last ptr top nextrows more rs zs r,reached Yyc s after_ensure u/\evaluate(after_ensure,u)=(Some(panSem.Return ret),last) /\Yj t=Yj last/\ Ya u(strlit "ad")ptr/\nextrows ptr r/\rs ptr/\ (rows ptr r \/exists l,ptr=hp/\Yl u ptr 16=Word l/\forall c k,YV r c k ->w2n ptr+40<=w2n c/\w2n c+k<=w2n l) /\YexZ u ptr records zones rs zs/\YlM nextrows R rs zs/\ Yd6 X s0 u top nextrows R out/\ YgV u top acc nextrows R X/\ YpJ hp segments records zones more rs zs/\YcW u top acc more rs zs/\ Ye3j s u segments/\ w2n hp<=w2n top/\(forall k,k<>strlit "ad" ->FLOOKUP(locals u)k=FLOOKUP(locals s)k).
Proof.
intros M Base Root Inv AI Cat K Fit QX QC Apart Run.
pose proof(path_mapped _ _ _ _ M Root)as Ms.
pose proof(reached_root Yyc s)as At;rewrite write_body_shape in At,Run.
destruct(Yfw _ _ _ _ _ _ _ _ _ _ At Run)as(vs&b&ls&rt&val&mid&last&Args&Look&Visit&Call1&Post&Tail&Exit&Cl).
pose proof(Yp1 _ _ _ _ _ _ _ _ _ _ _ _ _ Run Args Look Call1)as Sh.
cbn[ProofBatch0071.QVI.loc extra.OPT_MMAP eval]in Args;rewrite K in Args;injection Args as<-.
assert(Decl:FLOOKUP Yi(strlit "bal_ensure_account")=Some([(strlit "addr",One)],(Yh guestFn_bal_ensure_account,One)))by(vm_compute;reflexivity).
unfold lookup_code in Look;rewrite(proj1 Ms),Decl in Look;destruct(_&&_)%bool in Look;[injection Look as<- <- <-|discriminate Look].
destruct val as[[ptr]|vs'|nm fs];try discriminate Sh.
lazymatch type of Call1 with evaluate(_,?x)=_=>set(en:=x)in*end.
assert(Ien:Yd6 X s0 en hp rows R out)by exact(Yl0 X s0 s en hp rows R out eq_refl Inv).
assert(Aen:YgV en hp acc rows R X)by(change(YgV(Yj en)hp acc rows R X);exact AI).
assert(Cen:YcW en hp acc segments records zones)by exact(YuX s en hp acc segments records zones eq_refl Cat).
destruct(Yexq X s0 en mid hp rows R out acc key ptr Ien Aen Ms eq_refl QX Fit Call1)as(top&nextrows&Class&Le&Inc& (r&Fresh&Origin) &Ig&Ag).
pose proof(proj2 Inv)as(_&_&_&_&_&H&Al&Limit).
change(reached Yyc s(Yh guestFn_bal_ensure_account)en)in Visit.
destruct(Yexb initial en mid hp acc segments records zones key ptr M Base(reached_trans _ _ _ _ _ _ Root Visit)Cen Al Limit eq_refl QC Fit Call1)as(stop&more&rs&zs&AS&Span&Rec&Ext&Agree&Growth&Private&Final).
pose proof(proj1 Final)as Ptr;pose proof(proj2 Ig)as(_&_&_&_&_&Ph&_);unfold Yn in Ptr,Ph;rewrite Ptr in Ph;injection Ph as<-.
lazymatch type of Tail with evaluate(_,?x)=_=>set(u:=x)in*end;exists u,last,ptr,stop,nextrows,more,rs,zs,r.
split;[exact Post|split;[exact Tail|split;[exact Exit|split;[apply YnZ|split;[exact Fresh|split;[exact Rec|split;[exact Origin|split;[exact Private|split;[exact(Yexr X s0 s mid hp stop rows nextrows R out acc segments records zones more rs zs ptr Inv Cat Final Growth Private Class Apart)|]]]]]]]]].
split;[exact(Yl0 X s0 mid u stop nextrows R out eq_refl Ig)|split;[change(YgV(Yj u)stop acc nextrows R X);exact Ag|split;[exact Growth|split;[exact(YuX mid u stop acc more rs zs eq_refl Final)|split;[exact Agree|split;[exact Le|intros name Other;unfold u;rewrite Yke by exact Other;reflexivity]]]]]].
Qed.
End Qb7L.
Module Qb7M.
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
Import QN QT QU Qbe Qf0 Qae QaQ Qau Q0p QZ7.
Import alignment.
Import Qat QNP Qa9.
Import Qkk.
Import Qks.
Import QN QT QU QQ Qae Qab QgM Qjy QJ QaQ Qau QZ7.
Import SourceSemantics.
Import extra.
Import Qks Qjy.
Import Qs2 QjR QuP.
Import Q79.
Import QiF Qa7 Qap QgI QdH Qr7 Q6R Q8B QDu QYL Qhl QaBh QpN QaxD QaT.
Import Qef Qnj Qha QgV Qkb Qox QiP QR8.
Import QqU.
Import Base.
Import QmZ QaX QqU.
Import Parameters SourceSemantics.
Import list.
Import finite_map alist.
Import ProtectedGlobal.
Import QbX.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QpN.
Theorem Yexu {F} X(s0 s t:state 64 F)heap rows R out rec0 r0 key w ret:let a0:=table_arrays_at r0 in Yd6 X s0 s heap rows R out ->rows rec0 r0 ->YpU(Yo r0)heap(array_keys a0)(array_nodes a0)(array_order a0)(Yde a0)(Qat.table_stride r0)key 32 ->mapped s ->Ya s(strlit "t")(Yo r0) ->Ya s(strlit "key")key ->FLOOKUP(locals s)(strlit "value")=Some(ValWord w) ->R w 24 ->evaluate(Yh guestFn_htab_set,s)=(Some(panSem.Return ret),t) ->exists stop r1,(forall c k,YV r1 c k ->YV r0 c k \/w2n heap<=w2n c) /\w2n heap<=w2n stop/\Yo r1=Yo r0/\Yd6 X s0 t stop(Y2f rows rec0 r1)R out.
Proof.
intros a0(G&Reg)H0 Rel M T K V Rv Run.
pose proof G as((Rows&_) &_);destruct(Rows rec0 r0 H0)as(_&_& (B32&Row&Apart&Owned) &_).
pose proof Reg as(Below&_&_&_&_&Hp&Al&Limit).
rewrite<-B32 in Rel,Owned.
destruct(YeIp s t heap r0 key w ret(fun l=>R l 24)Row Hp Al Limit Rel M T K V Rv Owned Run)as(Rows' &Out).
pose proof(Ylk s t heap r0 key w ret(proj1 Row)Hp Limit M T K V Run)as Frame.
assert(Keep:forall b len x,R b len ->YD b len x ->memory t x=memory s x).
{ intros b len x Rb Cx;destruct(Below b len Rb)as(B1&B2&B3).
exact(Frame b len x B1 B2 B3(proj1(YfV R r0)Apart b len Rb)Cx). }
destruct(YIQ(w2n heap)s t _ M(ex_intro _ heap(conj Hp(conj(N.le_refl _)Limit)))Run Logic.I)as(stop&H&Grows&Fits).
destruct(Y2t s t _ M(ex_intro _ heap(conj Hp Al))Run Logic.I)as(h&P&Ah).
rewrite H in P;injection P as<-.
destruct(evaluate_invariants _ _ _ _ Run)as(Dom&_&Be&_).
assert(Reg':Y8X t stop R out)by exact(regions_kept s t heap stop R out Reg H Ah ltac:(lia)Keep).
destruct Rows' as[Same|(nodes&order&stop' &H' &_&Grown)].
- exists stop,r0;split;[intros;left;assumption|];split;[exact Grows|split;[reflexivity|split;[|exact Reg']]].
apply(YeLU X s0 s t heap stop rows R rec0 r0 r0 G H0 Grows Dom Be Frame);[|reflexivity|intros c k S;left;exact S].
split;[exact B32|split;[exact(Ysp t heap stop r0 Same Grows)|split;[exact Apart|rewrite<-B32;exact Out]]].
- unfold Yn in H';rewrite H in H';injection H' as<-.
set(r1:=QuP.relocated_row r0 heap nodes order).
pose proof Grown as((_&_&_& (_&_&_&_&_&pos' &nx&lv&sl&Lay' &_)) &_).
unfold r1,QuP.relocated_row in Lay';cbn[table_arrays_at array_keys array_nodes array_order Yo]in Lay'.
pose proof Lay' as((_&NR&_) &_&KN&_).
assert(Segs:forall c k,YV r1 c k ->YV r0 c k \/w2n heap<=w2n c).
{ intros c k Seg;unfold YV,YIi,Yr5,r1,QuP.relocated_row in Seg;cbn[table_arrays_at array_keys array_nodes array_order Yo]in Seg.
destruct Seg as[(-> & ->)|[(-> & ->)|[(-> & ->)|(-> & ->)]]];[left;left;split;reflexivity|right;lia|right;lia|right;lia]. }
exists stop,r1;split;[exact Segs|];split;[exact Grows|split;[reflexivity|split;[|exact Reg']]].
apply(YeLU X s0 s t heap stop rows R rec0 r0 r1 G H0 Grows Dom Be Frame);[|reflexivity|exact Segs].
split;[exact B32|split;[exact Grown|split;[|rewrite<-B32;exact Out]]].
intros b n c k Rb Seg;destruct(Segs c k Seg)as[S0|High];[exact(Apart b n c k Rb S0)|].
destruct(Below b n Rb)as(_&_&B3);left;lia.
Qed.
End Qb7M.
Module Qb7N.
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
Import QN QT QU Qbe Qf0 QaQ QZ7.
Import alignment.
Import Qat Qa9.
Import QN QT QU QQ Qab QgM Qjy QJ QaQ QaxK QZ7 QVI.
Import SourceSemantics.
Import extra.
Import Qjy.
Import QR8.
Import QqU QayK QpN Qb72.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import Qb7M.
Theorem Yexv {F} X(s0 s u:state 64 F)rows rec0 r heap R out key:let tab:=Yo r in Yd6 X s0 s heap rows R out ->rows rec0 r ->mapped s ->Ya s(strlit "t")tab ->Ya s(strlit "slot")key ->YpU tab heap(array_keys(table_arrays_at r))(array_nodes(table_arrays_at r))(array_order(table_arrays_at r))(Yde(table_arrays_at r))(Qat.table_stride r)key 32 ->evaluate(YeID,s)=(None,u) ->exists stop R1 r1,(forall c k,R1 c k ->R c k \/w2n heap<=w2n c) /\(forall c k,YV r1 c k ->YV r c k \/w2n heap<=w2n c) /\w2n heap<=w2n stop/\(forall b len,R b len ->R1 b len) /\Yo r1=tab/\Yd6 X s0 u stop(Y2f rows rec0 r1)R1 out/\ R1 heap 24/\FLOOKUP(locals u)(strlit "l")=Some(ValWord heap) /\ forall k,k<>strlit "l" ->FLOOKUP(locals u)k=FLOOKUP(locals s)k.
Proof.
intros tab Inv H0 M T K Rel Run.
unfold YeID in Run;rewrite evaluate_eqn in Run;cbn[evaluate_body]in Run;rewrite fix_clock_evaluate in Run.
destruct(evaluate(Call _(strlit "lst_new")_,s))as[[res0|]w]eqn:First in Run;[discriminate Run|].
destruct(YqI _ _ _ _ _ First)as(vs&pc&ls&sh&val&u4&Args&Look&Body& ->).
cbn[extra.OPT_MMAP eval]in Args;injection Args as<-.
unfold lookup_code in Look;rewrite(proj1 M),new_decl in Look;destruct(_&&_)%bool in Look;[injection Look as<- <- <-|discriminate Look].
lazymatch type of Body with evaluate(_,?en)=_=>set(en1:=en)in*end.
assert(Me:mapped en1)by exact M.
assert(Ie:Yd6 X s0 en1 heap rows R out)by(apply(Yl0 X s0 s);[reflexivity|exact Inv]).
destruct(YexS X s0 en1 u4 rows heap R out val Ie Me(YeLX X s0 _ _ _ _ _ Inv)eq_refl eq_refl Body)as(data&hp&DataAbove& -> &Grow&Inv1&Rh&Incl1).
set(w:=set_var(strlit "l")(ValWord heap)(set_locals(locals s)u4))in*.
assert(Iw:Yd6 X s0 w hp rows(YXs R heap data)out)by(apply(Yl0 X s0 u4);[reflexivity|exact Inv1]).
assert(Tw:FLOOKUP(locals w)(strlit "t")=Some(ValWord tab))by(unfold w;rewrite Yke by discriminate;exact T).
assert(Kw:FLOOKUP(locals w)(strlit "slot")=Some(ValWord key))by(unfold w;rewrite Yke by discriminate;exact K).
assert(Lw:FLOOKUP(locals w)(strlit "l")=Some(ValWord heap))by(unfold w;apply YnZ).
assert(Ow:forall k,k<>strlit "l" ->FLOOKUP(locals w)k=FLOOKUP(locals s)k)by(intros k Nk;unfold w;rewrite Yke by exact Nk;reflexivity).
destruct(evaluate_invariants _ _ _ _ Body)as(D4&_&_&_&_&_&C4&_).
assert(Mw:mapped w)by(split;[change(code u4=Yi);rewrite C4;exact(proj1 Me)|change(memaddrs u4=ordinaryDomain);rewrite D4;exact(proj2 Me)]).
clearbody w.
destruct(call_none _ _ _ _ Run)as(b&ls2&rt&v&z&Entry&Body2& ->).
pose proof Entry as(vs2&Args2&Look2&Tick2).
change(extra.OPT_MMAP(eval w)[Var Local(strlit "t");Var Local(strlit "slot");Var Local(strlit "l")]=Some vs2)in Args2.
cbn[extra.OPT_MMAP eval]in Args2;rewrite Tw,Kw,Lw in Args2;injection Args2 as<-.
unfold lookup_code in Look2;rewrite(proj1 Mw),YeIH in Look2;destruct(_&&_)%bool in Look2;[injection Look2 as<- <- _|discriminate Look2].
lazymatch type of Body2 with evaluate(_,?en)=_=>set(en2:=en)in*end.
assert(Me2:mapped en2)by exact Mw.
assert(Ie2:Yd6 X s0 en2 hp rows(YXs R heap data)out)by(apply(Yl0 X s0 w);[reflexivity|exact Iw]).
destruct(Yexu X s0 en2 z hp rows(YXs R heap data)out rec0 r key heap v Ie2 H0(YeLO _ heap hp _ _ _ _ _ _ 32 Rel ltac:(lia))Me2 eq_refl eq_refl eq_refl Rh Body2)as(stop&r1&Regions&Grow2&Addr&Inv2).
exists stop,(YXs R heap data),r1;split;[intros b k[Old|[[->_]|[->_]]];auto;right;lia|split;[intros c k Seg;destruct(Regions c k Seg);[left;assumption|right;lia]|]]. split;[lia|split;[exact Incl1|split;[exact Addr|split;[|split;[exact Rh|split]]]]].
- apply(Yl0 X s0 z);[reflexivity|exact Inv2].
- exact Lw.
- exact Ow.
Qed.
End Qb7N.
Module Qb7O.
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
Import QN QT QU Qaa QaO QaB Qvb Qbe Qf0 QaQ QZ7.
Import alignment.
Import Qat Qa9.
Import QN QT QU Qaa QQ Qab QaO Qax QaB QgM Qjy QJ QaQ Qvb QZ7 QVI.
Import SourceSemantics.
Import extra.
Import Qjy QaB Qvb.
Import QiF Qa7 Qap QgI QdH Qr7 Q6R Q8B QYL Qhl QaBh QaT.
Import Qef Qnj Qha QgV Qkb QiP.
Import QqU.
Import Base.
Import QmZ QaX QqU.
Import Parameters SourceSemantics.
Import list.
Import finite_map alist.
Import ProtectedGlobal.
Import QbX.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QayP QdT.
Theorem Yexw {F} X(s0 s u:state 64 F)rows heap R out l idx nv ret:Yd6 X s0 s heap rows R out ->mapped s ->R l 24 ->FLOOKUP(locals s)(strlit "l")=Some(ValWord l) ->FLOOKUP(locals s)(strlit "idx")=Some(ValWord idx) ->FLOOKUP(locals s)(strlit "new_value")=Some nv ->shape_of nv=Comb[One;One;One;One] ->evaluate(YeIG,s)=(Some(panSem.Return ret),u) ->exists stop R',(forall b k,R' b k ->R b k \/w2n heap<=w2n b) /\w2n heap<=w2n stop/\(forall b len,R b len ->R' b len) /\Yd6 X s0 u stop rows R' out.
Proof.
intros Inv M Rl L I V Shp Run.
destruct(Ybd _ _ _ _ _ _ _ _ Run)as(vs&b&ls&rt&val&z2&u6&Args&Look&Body&Tail& ->).
change(extra.OPT_MMAP(eval s)[Var Local(strlit "l");Const(n2w 40);Var Local(strlit "idx")]=Some vs)in Args.
cbn[extra.OPT_MMAP eval]in Args;rewrite L,I in Args;injection Args as<-.
unfold lookup_code in Look;rewrite(proj1 M),upsert_decl in Look;destruct(_&&_)%bool in Look;[injection Look as<- <- _|discriminate Look].
lazymatch type of Body with evaluate(_,?x)=_=>set(en:=x)in*end.
assert(Me:mapped en)by exact M.
assert(Ie:Yd6 X s0 en heap rows R out)by(apply(Yl0 X s0 s);[reflexivity|exact Inv]).
destruct(YeLe X s0 en z2 rows heap R out l idx val Ie Rl Me eq_refl eq_refl eq_refl Body)as(stop&base&slots&ptr& -> &Grow&Inv2&Rb&Start&End&Slots&Incl).
set(s6:=set_var(strlit "e")(ValWord ptr)(set_locals(locals s)z2))in*.
assert(I6:Yd6 X s0 s6 stop rows(YeHj R heap base slots)out)by(apply(Yl0 X s0 z2);[reflexivity|exact Inv2]).
assert(He:Ya s6(strlit "e")ptr)by(unfold Ya,s6;apply YnZ).
assert(V6:FLOOKUP(locals s6)(strlit "new_value")=Some nv)by(unfold s6;rewrite Yke by discriminate;exact V).
clearbody s6.
destruct(YaG(Store(Op asm.Add[Var Local(strlit "e");Const(n2w 8)])(Var Local(strlit "new_value")))(panLang.Return(Const(n2w 0)))_ _ _ eq_refl Tail)as(u7&Store&Ret).
assert(A:eval s6(Op asm.Add[Var Local(strlit "e");Const(n2w 8)])=Some(ValWord(ptr+n2w 8)%w))by exact(Ybj s6(strlit "e")ptr(n2w 8)He).
pose proof I6 as(_&Below6&_).
destruct(Below6 base(slots*40)Rb)as(_&_&B3).
pose proof(w2n_lt stop)as HS.
assert(Width:forall w,eval s6(Var Local(strlit "new_value"))=Some w ->8*N.of_nat(List.length(flatten w))<=32).
{ intros w Read;change(FLOOKUP(locals s6)(strlit "new_value")=Some w)in Read.
rewrite V6 in Read;injection Read as<-.
pose proof(length_flatten_eq_size_of_shape nv ltac:(rewrite Shp;reflexivity))as Size.
rewrite LENGTH_length in Size;rewrite Size,Shp;reflexivity. }
destruct(YMV _ _ s6 u7 None(ptr+n2w 8)%w 32 A ltac:(rewrite Yq by lia;lia)Width Store)as(GlobS&Other).
destruct(evaluate_invariants _ _ _ _ Store)as(Dom&_&Endian&_).
pose proof(proj2(Ybr _ _ _ _ Store))as Glob.
assert(P8:w2n(ptr+n2w 8)%w=w2n ptr+8)by(rewrite Yq by lia;reflexivity).
pose proof(YeMG X s0 s6 u7 rows stop _ out base(slots*40)(w2n(ptr+n2w 8)%w)32 I6 Rb ltac:(lia)ltac:(lia)ltac:(lia)Dom Endian Glob Other)as I7.
rewrite(return_state _ _ _ _ Ret).
exists stop,(YeHj R heap base slots);split;[intros b k[P|[-> [_ Above]]];auto|]. split;[exact Grow|split;[exact Incl|]].
apply(Yl0 X s0 u7);[reflexivity|exact I7].
Qed.
End Qb7O.
Module Qb7P.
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
Import QN QT QU Qda Qa1 QaB Qbe Qf0 QaQ QZ7.
Import alignment.
Import Qat Qa9.
Import Qks.
Import QN QT QU QQ Qab Qa1 Qax QaB QgM Qjy QJ QaQ Qvg QZU QFU QZ7 QVI.
Import SourceSemantics.
Import extra.
Import Qks QFU Qjy QaB QZU Qvg.
Import QR8.
Import QqU QpN.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import Qb7N Qb7O.
Theorem Yexx {F} X(s0 s z:state 64 F)rows rec0 r heap R out key idx nv ret:let tab:=Yo r in Yd6 X s0 s heap rows R out ->rows rec0 r ->mapped s ->Ya s(strlit "t")tab ->Ya s(strlit "slot")key ->FLOOKUP(locals s)(strlit "idx")=Some(ValWord idx) ->FLOOKUP(locals s)(strlit "new_value")=Some nv ->shape_of nv=Comb[One;One;One;One] ->YpU tab heap(array_keys(table_arrays_at r))(array_nodes(table_arrays_at r))(array_order(table_arrays_at r))(Yde(table_arrays_at r))(Qat.table_stride r)key 32 ->evaluate(YU6,s)=(Some(panSem.Return ret),z) ->exists stop R' r',(forall c k,R' c k ->R c k \/w2n heap<=w2n c) /\(forall c k,YV r' c k ->YV r c k \/w2n heap<=w2n c) /\w2n heap<=w2n stop/\(forall b len,R b len ->R' b len) /\Yo r'=tab/\Yd6 X s0 z stop(Y2f rows rec0 r')R' out.
Proof.
intros tab Inv H0 M T K I V Shp Rel Run.
destruct(Ybd _ _ _ _ _ _ _ _ Run)as(vs&b&ls&rt&val&z1&u&Args&Look&Get&Tail& ->).
change(extra.OPT_MMAP(eval s)[Var Local(strlit "t");Var Local(strlit "slot")]=Some vs)in Args.
cbn[extra.OPT_MMAP eval]in Args;rewrite T,K in Args;injection Args as<-.
unfold lookup_code in Look;rewrite(proj1 M),Ybmu in Look;destruct(_&&_)%bool in Look;[injection Look as<- <- _|discriminate Look].
lazymatch type of Get with evaluate(_,?x)=_=>set(en:=x)in*end.
assert(Cen:code en=Yi)by exact(proj1 M).
assert(Te:Ya en(strlit "t")tab)by reflexivity.
assert(Ke:Ya en(strlit "key")key)by reflexivity.
assert(Ien:Yd6 X s0 en heap rows R out)by(apply(Yl0 X s0 s);[reflexivity|exact Inv]).
pose proof(Ysl en z1 val Cen Get)as Fr.
set(s1:=set_var(strlit "m")val(set_locals(locals s)z1))in*.
assert(F1:Yj s1=Yj s)by(transitivity(Yj z1);[reflexivity|rewrite Fr;reflexivity]).
assert(M1:mapped s1)by(change(mapped(Yj s1));rewrite F1;exact M).
assert(Ms1:FLOOKUP(locals s1)(strlit "m")=Some val)by(unfold s1;apply YnZ).
assert(Os1:forall k,k<>strlit "m" ->FLOOKUP(locals s1)k=FLOOKUP(locals s)k)by(intros k Nk;unfold s1;rewrite Yke by exact Nk;reflexivity).
clearbody s1.
destruct(returned_decl _ _ _ _ _ _ _ Tail)as(v0&u2&E0&Run2& ->);cbn[eval]in E0;injection E0 as<-.
set(s2:=set_var(strlit "l")(ValWord(n2w 0))s1)in*.
assert(F2:Yj s2=Yj s)by exact F1.
assert(M2:mapped s2)by exact M1.
assert(I2:Yd6 X s0 s2 heap rows R out)by(apply(Yl0 X s0 s);[exact F2|exact Inv]).
assert(Ms2:FLOOKUP(locals s2)(strlit "m")=Some val)by(unfold s2;rewrite Yke by discriminate;exact Ms1).
assert(Ls2:FLOOKUP(locals s2)(strlit "l")=Some(ValWord(n2w 0)))by(unfold s2;apply YnZ).
assert(Os2:forall k,k<>strlit "m" ->k<>strlit "l" ->FLOOKUP(locals s2)k=FLOOKUP(locals s)k)by(intros k Nm Nl;unfold s2;rewrite Yke by exact Nl;exact(Os1 k Nm)).
clearbody s2.
destruct(YaG YeIF YeIG _ _ _ eq_refl Run2)as(u3&Choice&Up).
unfold YeIF in Choice;rewrite evaluate_eqn in Choice;cbn[evaluate_body]in Choice;cbv[ProofBatch0071.QVI.loc]in Choice.
destruct(YHP en z1 val Get)as[Missing|(st&v&_&_&Hit)].
-   assert(G:eval s2(Cmp Equal(RField 0(Var Local(strlit "m")))(Const(n2w 0)))=Some(ValWord(n2w 1))).
{ cbn[eval];rewrite Ms2,Missing;reflexivity. }
rewrite G in Choice;change(negb(bool_decide((n2w 1:word 64)=n2w 0)))with true in Choice.
destruct(evaluate_invariants _ _ _ _ Choice)as(D3&_&_&_&_&_&C3&_).
assert(T2:Ya s2(strlit "t")tab)by(unfold Ya;rewrite Os2 by discriminate;exact T).
assert(K2:Ya s2(strlit "slot")key)by(unfold Ya;rewrite Os2 by discriminate;exact K).
destruct(Yexv X s0 s2 u3 rows rec0 r heap R out key I2 H0 M2 T2 K2 Rel Choice)as(stop1&R1&r1&ListOrigin&RowOrigin&Grow1&Incl1&Addr1&I3&Rh&Lu3&Ou3).
assert(M3:mapped u3)by(split;[rewrite C3;exact(proj1 M2)|rewrite D3;exact(proj2 M2)]).
assert(Iu3:FLOOKUP(locals u3)(strlit "idx")=Some(ValWord idx))by(rewrite Ou3,Os2 by discriminate;exact I).
assert(Vu3:FLOOKUP(locals u3)(strlit "new_value")=Some nv)by(rewrite Ou3,Os2 by discriminate;exact V).
destruct(Yexw X s0 u3 u2(Y2f rows rec0 r1)stop1 R1 out heap idx nv ret I3 M3 Rh Lu3 Iu3 Vu3 Shp Up)as(stop&R' &FinalOrigin&Grow&Incl&I4).
exists stop,R',r1;split;[intros c k S;destruct(FinalOrigin c k S)as[P|P];[exact(ListOrigin c k P)|right;lia]|split;[exact RowOrigin|]]. split;[lia|split;[intros b' len' H;exact(Incl _ _(Incl1 _ _ H))|split;[exact Addr1|]]].
apply(Yl0 X s0 u2);[reflexivity|exact I4].
-   assert(G:eval s2(Cmp Equal(RField 0(Var Local(strlit "m")))(Const(n2w 0)))=Some(ValWord(n2w 0))).
{ cbn[eval];rewrite Ms2,Hit;reflexivity. }
rewrite G in Choice;change(evaluate(Assign Local(strlit "l")(RField 1(Var Local(strlit "m"))),s2)=(None,u3))in Choice.
assert(Ev:eval s2(RField 1(Var Local(strlit "m")))=Some v)by(cbn[eval];rewrite Ms2,Hit;reflexivity).
rewrite evaluate_eqn in Choice;cbn[evaluate_body]in Choice;rewrite Ev in Choice.
assert(Valid:is_valid_value s2 Local(strlit "l")v=bool_decide(shape_of v=shape_of(ValWord(n2w 0))))by(unfold is_valid_value,lookup_kvar;rewrite Ls2;reflexivity).
rewrite Valid in Choice.
destruct(bool_decide(shape_of v=shape_of(ValWord(n2w 0))))eqn:Sh in Choice;[|discriminate Choice].
injection Choice as<-;apply bool_decide_spec in Sh.
destruct v as[[x]|vs'|nm fs];[|discriminate Sh|discriminate Sh].
assert(Outer:YmE en tab(fun l=>R l 24)).
{ destruct Ien as(((Rows&_) &_) &_);destruct(Rows rec0 r H0)as(_&_& (B32&Row&_&Owned) &_).
exact(YXk en heap r(n2w 32*n2w 8)%w _ ltac:(rewrite B32;reflexivity)Row Owned). }
rewrite Hit in Get.
pose proof(YJ0 en z1 tab key x _ Cen Te Ke Outer Get)as Rx.
set(s3:=set_var(strlit "l")(Val(Word x))s2)in*.
assert(I3:Yd6 X s0 s3 heap rows R out)by(apply(Yl0 X s0 s2);[reflexivity|exact I2]).
assert(M3:mapped s3)by exact M2.
assert(Lu3:FLOOKUP(locals s3)(strlit "l")=Some(ValWord x))by(unfold s3;apply YnZ).
assert(Iu3:FLOOKUP(locals s3)(strlit "idx")=Some(ValWord idx))by(unfold s3;rewrite Yke,Os2 by discriminate;exact I).
assert(Vu3:FLOOKUP(locals s3)(strlit "new_value")=Some nv)by(unfold s3;rewrite Yke,Os2 by discriminate;exact V).
clearbody s3.
destruct(Yexw X s0 s3 u2 rows heap R out x idx nv ret I3 M3 Rx Lu3 Iu3 Vu3 Shp Up)as(stop&R' &FinalOrigin&Grow&Incl&I4).
exists stop,R',r;split;[exact FinalOrigin|split;[intros;auto|]]. split;[exact Grow|split;[exact Incl|split;[reflexivity|]]].
apply(Yl0 X s0 u2);[reflexivity|exact(YeLY X s0 _ _ _ _ _ rec0 r I4 H0)].
Qed.
End Qb7P.
Module Qb7Q.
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
Import QN QT QU Qbe Qf0 Qag QaQ Qau QZ7.
Import alignment.
Import Qat Qa9.
Import Qkk.
Import QN QT QU QQ Qab QgM Qjy QJ QaQ Qau QcH QZ7 QVI.
Import SourceSemantics.
Import extra.
Import Qjy.
Import QiF Qa7 Qap QgI QdH Qr7 Q6R Q8B QYL Qhl QaBh QaT.
Import Qef Qnj Qha QgV Qkb QiP QR8.
Import QqU.
Import Base.
Import QmZ QaX QqU.
Import Parameters SourceSemantics.
Import list.
Import finite_map alist.
Import Qev QES ProtectedGlobal.
Import QbX.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QtM QsF QayQ Qb7P.
Theorem Yexy {F} X(s0 s3 last:state 64 F)heap1 rows1 R out acc w r slot idx nv ret:Yd6 X s0 s3 heap1 rows1 R out ->YgV s3 heap1 acc rows1 R X ->rows1 w r ->mapped s3 ->Ya s3(strlit "t")(Yo r) ->Ya s3(strlit "slot")slot ->Ya s3(strlit "idx")idx ->FLOOKUP(locals s3)(strlit "new_value")=Some nv ->shape_of nv=Comb[One;One;One;One] -> (forall a,YcI slot 32 a ->exists b n,X b n/\YD b n a) ->evaluate(YU6,s3)=(Some(panSem.Return ret),last) ->exists top R' r',(forall c k,R' c k ->R c k \/w2n heap1<=w2n c) /\ (forall c k,YV r' c k ->YV r c k \/w2n heap1<=w2n c) /\ w2n heap1<=w2n top/\(forall b len,R b len ->R' b len) /\Yo r'=Yo r/\ Yd6 X s0 last top(Y2f rows1 w r')R' out/\ YgV last top acc(Y2f rows1 w r')R' X.
Proof.
intros I3 A3 Hr M3 T3 K3 Id3 V3 Shp QS Rest.
destruct A3 as(Acc3&Base3&AS3);destruct(YGp _ _ _ _ _ AS3)as(ks&ns&ord&half&AT).
set(Y:=Yr5 acc ks ns ord(2*half)24).
assert(W:YeM5 heap1 rows1 R Y).
{ intros c k Seg;destruct(YeM4 s3 heap1 acc _ _ ks ns ord half Base3 AT c k Seg)as(C1&C2&C3&Ap).
split;[exact C1|split;[exact C2|split;[exact C3|split]]].
- intros b' n' Rb;exact(Ap b' n'(or_introl Rb)).
- intros rec q H;split;[intros c' k' S';exact(Ap c' k'(or_intror(or_intror(ex_intro _ rec(ex_intro _ q(conj H(or_introl S')))))))|].
exact(Ap rec 24(or_intror(or_intror(ex_intro _ rec(ex_intro _ q(conj H(or_intror(conj eq_refl eq_refl)))))))). }
pose proof(YeM6 X Y s0 s3 heap1 rows1 R out I3 W)as I3'.
pose proof(YeMJ _ s3 s3 heap1 rows1 R out w r slot I3' Hr ltac:(intros a Qa;destruct(QS a Qa)as(b0&n0&Xb&Ca);exists b0,n0;split;[left;exact Xb|exact Ca]))as Rel.
destruct(Yexx _ s3 s3 last rows1 w r heap1 R out slot idx nv ret I3' Hr M3 T3 K3 Id3 V3 Shp Rel Rest)as(stop&R' &r' &Lists&Segs&Le&InclR&Addr&I4).
pose proof I3 as((_&_&Fz3) &_).
pose proof I4 as((_&XS4&Fz4) &_).
pose proof(YeM7 X Y s0 s3 last stop _ R' out I4 Fz3)as I5.
destruct(evaluate_invariants _ _ _ _ Rest)as(Dom4&_&Be4&_).
set(rows2:=Y2f rows1 w r')in*.
assert(AT4:accounts_at last stop acc(YtK rows2 R' X)(YAc rows2)ks ns ord half).
{ apply(Y9j s3 last heap1 stop acc _ _ _ _ ks ns ord half AT Le Dom4 Be4).
- intros c k a Seg Ca;exact(Fz4 c k a(or_intror Seg)Ca).
- apply YeM9;intros b0 n0 O c k Seg.
destruct(XS4 c k(or_intror Seg))as(_&_&_&ApR&ApRows).
destruct O as[Rb|[Xb|(rec&q&H& [S'|(-> & ->)])]].
+exact(ApR b0 n0 Rb).
+destruct(YeM4 s3 heap1 acc _ _ ks ns ord half Base3 AT c k Seg)as(_&_&_&Ap);exact(Ap b0 n0(or_intror(or_introl Xb))).
+exact(proj1(ApRows rec q H)b0 n0 S').
+exact(proj2(ApRows rec q H)).
- intros v(q&Hq);destruct(classical_dec(v=w))as[->|Ne];[exists r';right;split;reflexivity|exists q;left;split;[exact Ne|exact Hq]]. }
destruct accounts_key_preserved as(Entries&Good).
pose proof(Yao(strlit "bal_accounts")Yht Entries(YU6,s3)(proj1 M3)write_lookup_keeps_accounts _ _ Rest)as GA.
exists stop,R',r';split;[exact Lists|split;[exact Segs|split;[exact Le|split;[exact InclR|split;[exact Addr|split;[exact I5|]]]]]].
split;[rewrite GA;exact Acc3|split;[exact Base3|exact(Y4Q _ _ _ _ _ _ _ _ _ AT4)]].
Qed.
End Qb7Q.
Module Qb7R.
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
Import alignment.
Import QVI QqU QtM QU QQ Qab QN QT QJ QcH Qau.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QdO.
Local Abbreviation Yyc:= (Yh guestFn_add_storage_write).
Local Abbreviation after_ensure:= (Dec(strlit "t")One(panLang.Load One(Op asm.Add[ProofBatch0071.QVI.loc "ad";Const(n2w 0)]))YU6).
Import Qa1 QR8 Qat Qb7Q.
Theorem Yexz {F} X(s0 s t:state 64 F)hp rows R out acc ad r slot idx nv ret:mapped s ->YgV s hp acc rows R X ->Yd6 X s0 s hp rows R out ->rows ad r ->Ya s(strlit "ad")ad ->Ya s(strlit "slot")slot ->Ya s(strlit "idx")idx ->FLOOKUP(locals s)(strlit "new_value")=Some nv ->shape_of nv=Comb[One;One;One;One] -> (forall a,YcI slot 32 a ->exists b n,X b n/\YD b n a) ->evaluate(after_ensure,s)=(Some(panSem.Return ret),t) ->exists top R' r',(forall c k,R' c k ->R c k \/w2n hp<=w2n c) /\ (forall c k,YV r' c k ->YV r c k \/w2n hp<=w2n c) /\ w2n hp<=w2n top/\(forall b len,R b len ->R' b len) /\Yo r'=Yo r/\ Yd6 X s0 t top(Y2f rows ad r')R' out/\YgV t top acc(Y2f rows ad r')R' X.
Proof.
intros M AI Inv Hr Ad Slot Index Value Shape Query Run.
destruct(returned_decl _ _ _ _ _ _ _ Run)as(tv&last&Read&Rest& ->).
pose proof Inv as(((Rows&_) &_&Frozen) &_);destruct(Rows ad r Hr)as(Field&InDom&_).
cbn[ProofBatch0071.QVI.loc eval extra.OPT_MMAP]in Read;rewrite Ad in Read;cbn in Read.
rewrite !(proj1 WORD_ADD_0)in Read;destruct(classical_dec _)in Read;[|discriminate Read];rewrite Field in Read;injection Read as<-.
set(u:=set_var(strlit "t")(Val(Word(Yo r)))s)in*.
assert(Iu:Yd6 X s0 u hp rows R out)by exact(Yl0 X s0 s u hp rows R out eq_refl Inv).
assert(T:Ya u(strlit "t")(Yo r))by(unfold u,Ya;apply YnZ).
assert(K:Ya u(strlit "slot")slot)by(unfold u,Ya;rewrite Yke by discriminate;exact Slot).
assert(I:Ya u(strlit "idx")idx)by(unfold u,Ya;rewrite Yke by discriminate;exact Index).
assert(V:FLOOKUP(locals u)(strlit "new_value")=Some nv)by(unfold u;rewrite Yke by discriminate;exact Value).
assert(Au:YgV u hp acc rows R X)by(change(YgV(Yj u)hp acc rows R X);exact AI).
destruct(Yexy X s0 u last hp rows R out acc ad r slot idx nv ret Iu Au Hr M T K I V Shape Query Rest)as(top&R' &r' &Lists&Segs&Grow&Incl&Addr&Post&Acc).
exists top,R',r';split;[exact Lists|split;[exact Segs|split;[exact Grow|split;[exact Incl|split;[exact Addr|]]]]].
split;[apply(Yl0 X s0 last);[reflexivity|exact Post]|change(YgV(Yj last)top acc(Y2f rows ad r')R' X);exact Acc].
Qed.
End Qb7R.
Module Qb7S.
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
Import alignment.
Import QVI QqU QtM QU QQ Qac Qab QN QT QJ QY QcH Qau.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import Ql7 QiL QdO QG.
Local Abbreviation Yyc:= (Yh guestFn_add_storage_write).
Local Abbreviation after_ensure:= (Dec(strlit "t")One(panLang.Load One(Op asm.Add[ProofBatch0071.QVI.loc "ad";Const(n2w 0)]))YU6).
Import Qb6w Qb6x Qb70 Qld QCf QeB QES QaQ Qat Qag Qb71 Qb76 Qb7C QAW Qb7L Qb7R Qb7K QR8.
Theorem Yey0 {F} X(initial s0 s t:state 64 F)hp rows R out acc key slot idx nv ret parts records zones:mapped initial ->base_addr initial=n2w sourceBase ->reached QG.entry_call initial Yyc s ->Yd6 X s0 s hp rows R out ->YgV s hp acc rows R X ->YcW s hp acc parts records zones ->Ya s(strlit "addr")key ->Ya s(strlit "slot")slot ->Ya s(strlit "idx")idx ->FLOOKUP(locals s)(strlit "new_value")=Some nv ->shape_of nv=Comb[One;One;One;One] ->w2n key+20<=dimword 64 ->(forall a,YcI key 20 a ->exists b n,X b n/\YD b n a) -> (forall a,YcI key 20 a ->exists b n,parts b n/\YD b n a) -> (forall a,YcI slot 32 a ->exists b n,X b n/\YD b n a) ->YlM rows R records zones ->evaluate(Yyc,s)=(Some(panSem.Return ret),t) ->exists top more rs zs nextregions nextrows,w2n hp<=w2n top/\YpJ hp parts records zones more rs zs/\YcW t top acc more rs zs/\YlM nextrows nextregions rs zs/\Yd6 X s0 t top nextrows nextregions out/\YgV t top acc nextrows nextregions X.
Proof.
intros M Base Root Inv AI Cat Ad Sl Id V Shape Fit Addr Qc Qs Sites Run.
destruct(Yext X initial s0 s t hp rows R out acc key ret parts records zones M Base Root Inv AI Cat Ad Fit Addr Qc Sites Run)as(u&last&ptr&h&nextrows&more&rs&zs&r&Site&Tail&Exit&Ptr&Row&Member&Origin&Created&Private&Iu&Au&Growth&Dir&Agree&PrefixGrow&Loc).
pose proof(path_mapped _ _ _ _ M(reached_trans _ _ _ _ _ _ Root Site))as Mu.
pose proof(Yexf X s0 s u hp h rows nextrows R out acc parts records zones more rs zs ptr r Inv Cat Au Row Dir Origin Growth Created Sites)as Disjoint.
assert(K:Ya u(strlit "slot")slot)by(unfold Ya;rewrite Loc by discriminate;exact Sl).
assert(I:Ya u(strlit "idx")idx)by(unfold Ya;rewrite Loc by discriminate;exact Id).
assert(Val:FLOOKUP(locals u)(strlit "new_value")=Some nv)by(rewrite Loc by discriminate;exact V).
destruct(Yexz X s0 u last h nextrows R out acc ptr r slot idx nv ret Mu Au Iu Row Ptr K I Val Shape Qs Tail)as(top&R' &r' &ListOrigin&RowOrigin&Grow&Inc&Same&Final&Accounts).
pose proof(proj2 Final)as(_&_&_&_&_&Post&_).
pose proof(proj2 Iu)as(_&_&_&_&_&H&Al&Limit).
assert(Keep:forall b len,YeW u h acc more rs zs b len ->forall a,YD b len a ->memory last a=memory u a).
{ intros b len Piece a Cell;destruct(Yon u h acc more rs zs Dir b len Piece)as(Low&Width&Bound).
destruct(Disjoint b len Piece)as(Diff&Lists).
refine(YexW X s0 u last h nextrows R out ptr r slot idx nv ret b len a Mu Iu Row Ptr K I Val Shape Qs Low Width Bound Cell Diff _ Tail).
intros c k Only;pose proof(Lists c k Only);unfold YD,YU in*;lia. }
destruct(evaluate_invariants _ _ _ _ Tail)as(D&_&Be&_).
assert(Name:FLOOKUP(globals last)(strlit "bal_accounts")=FLOOKUP(globals u)(strlit "bal_accounts")).
{ exact(Yao _ _(proj1 accounts_key_preserved)(after_ensure,u)(proj1 Mu)eq_refl _ _ Tail). }
assert(Done:YcW last top acc more rs zs).
{ apply(YqC u last h top acc more more rs zs Dir Mu D Be Post Grow(or_introl eq_refl)Name).
intros b n P a W;exact(Keep b n P a W). }
set(postrows:=Y2f nextrows ptr r').
assert(Separated:YlM postrows R' rs zs).
{ refine(Yexs u h acc more rs zs nextrows postrows R R' Dir Private ListOrigin _).
intros p q[(Ne&Old)|(-> & ->)]c k Seg.
- left;exists q;auto.
- destruct(RowOrigin c k Seg)as[Was|Above];[left;exists r;auto|right;assumption]. }
exists top,more,rs,zs,R',postrows;split;[lia|split;[exact Growth|split;[exact(YuX last t top acc more rs zs Exit Done)|split;[exact Separated|split]]]].
- apply(Yl0 X s0 last);[exact Exit|exact Final].
- change(YgV(Yj t)top acc postrows R' X);rewrite Exit;exact Accounts.
Qed.
End Qb7S.
Module QEZ.
Import list.
Import pan_commonProps.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Open Scope N_scope.
Import alignment.
Import Qkv Qat QfS QaT Qa9 QT QJ QaQ Qb5 QiN QdO Qas.
Import Base.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import QT QiN Qab QJ.
Open Scope N_scope.
Import Qa9 Qa6 Qayi Qy0 Qag QzS.
Local Abbreviation YhH:=(YhT true).
Example storage_alloc_globals:keeps_key(strlit "bs")YdE YhH=true/\keeps_key(strlit "ts")YBV YhH=true.
Proof. split;reflexivity. Qed.
Import ProtectedGlobal Qb6u.
Import panLang.
Import QaQ Ql1 Qb6v Qb6w Qb71 Qb70 QVI QqU QtM.
Local Abbreviation Yyc:= (Yh guestFn_add_storage_write).
Local Abbreviation after_ensure:= (Dec(strlit "t")One(panLang.Load One(Op asm.Add[ProofBatch0071.QVI.loc "ad";Const(n2w 0)]))YU6).
Local Definition add_names:=Eval vm_compute in grow_preparation 18[strlit "add_storage_write"].
Local Definition add_member f:=existsb(fun k=>bool_decide(k=f))add_names.
Local Example add_keys:forallb(fun k=>forallb(Qag.entry_ok k add_member)(functions guestAst) &&keeps_key k add_member Yyc) [strlit "bs";strlit "ts";strlit "bal_accounts";Yag false]=true.
Proof. vm_compute;reflexivity. Qed.
Import Qb77 Qb6w QtM Qb7E QAW Qb7S.
Definition YyT {F} X(s:state 64 F)dir out hp(parts:word 64->N->Prop)records zones:=exists origin registry regions,Yd6 X origin s hp registry regions out/\ YgV s hp dir registry regions X/\YlM registry regions records zones.
End QEZ.
Module QZ8.
Import Base Classical.
Import words.
Import panSem.
Import QCz Qpa.
Open Scope N_scope.
Lemma Yey1 {F}(s:state 64 F)hp dir parts(records:word 64->Prop):Yo6 s hp dir 20 24 parts(fun _ p=>records p) ->Yhr s dir(n2w 20*n2w 8)%w records.
Proof.
intros[(ks&ns&ord&half&Layout&Head&_) |(_&Vals)].
- destruct Layout as(_&_&_&_&_&_&_&_&Nodes&_).
exists ns,(n2w 1);split;[exact Nodes|split;[exact(Head 64 _(or_intror(or_introl eq_refl)))|]].
intros i v Small;change(0<w2n i<1)in Small;lia.
- destruct Vals as(ns&nx&Nodes&Next&Values);exists ns,nx;split;[exact Nodes|split;[exact Next|]].
intros i v I Tag Value;exact(Values i v I Tag Value s(fun _ _ _ _ _=>eq_refl)).
Qed.
Theorem Yey2 {F}(s:state 64 F)hp dir parts other(records extra:word 64->Prop):Yo6 s hp dir 20 24 parts(fun _ p=>records p) ->Yo6 s hp dir 20 24 other(fun _ p=>extra p) ->Yo6 s hp dir 20 24 parts(fun _ p=>records p/\extra p).
Proof.
intros[Empty|(Live&ns&nx&Ns&Nx&Vals)]More;[now left|right;split;[exact Live|]].
destruct(Yey1 s hp dir other extra More)as(nodes&next&D&E&Added).
destruct D as(_&D),E as(_&E);rewrite(proj2 Ns)in D;injection D as<-;rewrite(proj2 Nx)in E;injection E as<-.
exists ns,nx;split;[exact Ns|split;[exact Nx|]].
intros i v I Tag Value u Kept;exact(conj(Vals i v I Tag Value u Kept)(Added i v I Tag Value)).
Qed.
End QZ8.
Module QDx.
Import Base Classical.
Import words.
Import panSem.
Import QrT QCf Qad QdO Qau QZ8.
Open Scope N_scope.
Definition YI5(az bz:YAR):YAR:=fun ad kind b len=>Yyy(az ad kind)b len/\Yyy(bz ad kind)b len.
Lemma Yey3 {F}(s:state 64 F)az bz ad kind:let off:=Yvu kind in let width:=YtM kind in YNq s(az ad kind)ad off width ->YNq s(bz ad kind)ad off width ->YNq s(YI5 az bz ad kind)ad off width.
Proof.
intros off width(l&buf&n&cap&Slot&Vec&Used&Pos&Width&Lo&More&End&Header&Data) (l' &buf' &n' &cap' &Slot' &Vec' &Used' &Pos' &_&_&_&End' &Header' &Data').
rewrite Slot in Slot';injection Slot' as<-.
pose proof Vec as(V0&V8&V16);destruct Vec' as(V0' &_&V16').
rewrite V0 in V0';injection V0' as<-;rewrite V16 in V16';injection V16' as E.
assert(C:cap<dimword 64/\cap'<dimword 64)by(pose proof(w2n_lt Yy);nia).
rewrite !N.mod_small in E by lia;subst cap'.
exists l,buf,n,cap;split;[exact Slot|split;[exact Vec|split;[exact Used|split;[exact Pos|split;[exact Width|split;[exact Lo|split;[exact More|split;[exact End|split]]]]]]]].
- exists l,24;split;[exact(conj Header Header')|lia].
- exists buf,(cap*width);split;[exact(conj Data Data')|lia].
Qed.
Theorem Yey4 {F}(s:state 64 F)hp parts other records extra az bz:account_list_catalog s hp parts records az ->account_list_catalog s hp other extra bz ->account_list_catalog s hp parts(fun p=>records p/\extra p)(YI5 az bz).
Proof.
intros[L R C A P B] [L' R' C' A' P' B'];constructor.
- intros ad[Known Other]k;apply(Yey3 s az bz ad k(L ad Known k)(L' ad Other k)).
- intros ad[Known _];exact(R ad Known).
- intros ad k b len[Known _] [(v&n&Z&Low&High)_].
destruct(C ad k v n Known Z)as(x&size&Own&Start&End);exists x,size;split;[exact Own|lia].
- intros ad peer k b len[Known _] [Other _] [(v&n&Z&Low&High)_].
destruct(A ad peer k v n Known Other Z);unfold YU;lia.
- intros ad peer k j[Known _] [Other _]Ne b len q size[(v&n&Z&Low&High)_] [(w&m&Q&Start&End)_].
destruct(P ad peer k j Known Other Ne v n w m Z Q);unfold YU;lia.
- intros ad k b len[Known _] [(v&n&Z&Low&High)_];specialize(B ad k v n Known Z);lia.
Qed.
Theorem Yey5 {F}(s:state 64 F)hp dir parts other records extra az bz:YcW s hp dir parts records az ->YcW s hp dir other extra bz ->YcW s hp dir parts(fun p=>records p/\extra p)(YI5 az bz).
Proof.
intros(H&Name&Low&Bounds&Index&Lists)(_&_&_&_&Index' &Lists').
split;[exact H|split;[exact Name|split;[exact Low|split;[exact Bounds|split]]]].
- exact(Yey2 s hp dir parts other records extra Index Index').
- exact(Yey4 s hp parts other records extra az bz Lists Lists').
Qed.
End QDx.
Module Qb7T.
Import Base Classical.
Import words.
Import panSem.
Import QDx QfO Qlq QEZ QdO QeH QeX QCf Qw6 QAW Qau Qae.
Open Scope N_scope.
Theorem Yey6 {F}(s:state 64 F)bs pl rows n bo arr tx log buf cell dir floor packet bytes msg fence first owns X out hp privateParts privateRecords privateZones:registered_scan_tables s bs pl rows n bo arr tx log buf cell dir floor packet bytes msg fence first owns ->YcW s hp dir privateParts privateRecords privateZones ->YyT X s dir out hp privateParts privateRecords privateZones ->Yd2 s bs pl rows n bo arr tx log buf cell dir floor packet bytes msg fence first owns(YyT X s dir out).
Proof.
intros(T&h&parts&records&zones&old&fresh&index&H&Dir&B&Tx&Group&Strong&Sep&Name&Width&Start&Ready&Apart&Scratch&Safe&Floor&Bound&Regions& (Packet&Heat) &IX)Private(origin&registry&R&Before&Accounts&Own).
pose proof(proj1 Private)as P;unfold Yn in H,P;rewrite H in P;injection P as<-.
set(rs:=fun p=>records p/\privateRecords p);set(zs:=YI5 zones privateZones).
assert(Protect:forall b k,YcP parts records zones b k ->YcP parts rs zs b k).
{ intros b k(C&A&Z);split;[exact C|split].
- intros p[O _];exact(A p O).
- intros p j q len[O _] [(v&size&Known&Lower&Upper)_];destruct(Z p j v size O Known);unfold YU;lia. }
assert(JoinDir:YcW s h dir parts rs zs)by exact(Yey5 s h dir parts privateParts records privateRecords zones privateZones Dir Private).
assert(JoinFloor:YxE dir rs zs floor).
{ destruct Floor as(Low&FloorRecord&Min);split;[exact Low|split;[intros p[O _];exact(FloorRecord p O)|]].
intros p j b k[O _] [(q&len&Known&L&U)_];specialize(Min p j q len O Known);lia. }
assert(JoinHeat:YC0 s h parts rs zs msg).
{ destruct Heat as(C&warm&W&Each);split;[apply Protect;exact C|exists warm;split;[exact W|]].
intros r I;destruct(Each r I)as(Live&Tab);split;[exact Live|intros b k Seg;apply Protect;exact(Tab b k Seg)]. }
assert(JoinPrivate:YlM registry R rs zs).
{ intros c k Src;destruct(Own c k Src)as(PR&PZ);split;[intros p[_ O];exact(PR p O)|].
intros b len(p&j& [_ O] &_&q&size&Z&Low&High).
destruct(PZ q size(ex_intro _ p(ex_intro _ j(conj O Z))));unfold YU;lia. }
split;[exact T|exists h,parts,rs,zs,old,fresh,index];do 18(split;[shelve|]);exact IX. Unshelve.
all:try assumption.
- intros r I b k Seg;apply Protect;exact(Sep r I b k Seg).
- intros b k S;apply Protect;exact(Safe b k S).
- destruct Regions as(Bs&Tr&Cell&Buf&Key);repeat first[split;[apply Protect;assumption|]|apply Protect;assumption].
- split;[split;[apply Protect;exact Packet|exact JoinHeat]|exists origin,registry,R;auto].
Qed.
End Qb7T.
Module Qb7U.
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
Import QN QT QU Qa7 QmZ.
Open Scope N_scope.
Local Opaque Yi evaluate.
Import QQ Qad Qbe Qr7 Qaa QaA QaQ QJ Qbj Qab.
Import alignment.
Import Parameters.
Import Qha QaT Qaa.
Local Opaque guestAst.
Import Qau Qas5 QCf QdO Qatg Qda Qdd Q2p Qauu Qap Qbj QaA QuI QeL Qau0 Q1d.
Lemma Yey7 {F}(s t:state 64 F)hp tab segments records zones k ad idx rv:mapped s ->YcW s hp tab segments records zones ->records ad ->eval s(RField 1(loc "m"))=Some(ValWord ad) ->Ya s(strlit "which")(n2w(Yvu k)) ->Ya s(strlit "esz")(n2w(YtM k)) ->Ya s(strlit "idx")idx ->evaluate(YeCK false,s)=(Some(panSem.Return rv),t) ->forall a,(forall p len,zones ad k p len ->YU a 8 p len) ->memory t a=memory s a.
Proof.
intros M Dir A Read Off Width Id Run a0 Away.
destruct(YdO _ _ _ _ _(YnG(YeCB false)eq_refl)Run)as(u&Step&End).
destruct(Ydh s u None(strlit "bal_list_remove_idx")(YeCA false)Step)as(b&ls&sh&v&fin& (vs&Args&Look&Tick) &Call&Frame&Local).
change(extra.OPT_MMAP(eval s)[panLang.Load One(Op Add[RField 1(loc "m");loc "which"]);loc "esz";loc "idx"]=Some vs)in Args.
cbn[extra.OPT_MMAP]in Args;change(eval s(loc "esz")=Some(ValWord(n2w(YtM k))))in Width;change(eval s(loc "idx")=Some(ValWord idx))in Id;rewrite Width,Id in Args.
destruct(eval s(panLang.Load One _))as[out|]eqn:E in Args;[|discriminate];injection Args as<-.
destruct(YgT _ _ _ E)as(l& ->).
destruct(Yb5n s _ l E)as(a&Addr&_&Cell);destruct(YB5 s _ _ _ Addr)as(p&delta&P&D&Eq).
rewrite Read in P;injection P as<-;change(eval s(loc "which")=Some(ValWord(n2w(Yvu k))))in Off;rewrite Off in D;injection D as<-;injection Eq as ->.
assert(Decl:FLOOKUP Yi(strlit "bal_list_remove_idx")=Some([(strlit "l",One);(strlit "esz",One);(strlit "idx",One)],(Yh guestFn_bal_list_remove_idx,One)))by(vm_compute;reflexivity).
unfold lookup_code in Look;rewrite(proj1 M),Decl in Look;destruct(_&&_)%bool in Look;[injection Look as<- <- <-|discriminate Look].
lazymatch type of Call with evaluate(_,?en)=_=>set(entry:=en)in*end.
pose proof Dir as(H&Name&Floor&Bounds&Index&Lists).
destruct(Ye9E s(zones ad k)ad(Yvu k)(YtM k)l hp(catalog_lists _ _ _ _ _ Lists ad A k)Cell ltac:(destruct k;cbn;lia) (fun p len Z=>catalog_limit _ _ _ _ _ Lists ad k p len A Z))as(d&n&cap&Order&Before&Old& (p&len&P&PL&PH) & (q&size&Q&QL&QH) & (Words&Used&Cap&WidthPos&Span&Rest)).
destruct Words as(Data&Count&Capacity).
assert(Small:YtM k+32<dimword 64/\ w2n d+n*YtM k<=dimword 64)by(change(w2n Yy)with 2952790016 in Span;change(dimword 64)with 18446744073709551616;destruct k;cbn[YtM]in*;nia).
assert(Diff:a0<>(l+n2w 8)%w).
{ intros Eq;subst a0;specialize(Away p len P);unfold YU in Away;rewrite(Yq l 8)in Away by(pose proof(w2n_lt d);lia);lia. }
assert(Outside:w2n a0+8<=w2n d \/w2n d+n*YtM k<=w2n a0).
{ specialize(Away q size Q);unfold YU in Away;nia. }
pose proof(Ye0E entry fin l d n(YtM k)v(proj1 M)eq_refl eq_refl Data Count WidthPos(proj1 Small)(proj2 Small)Call a0 Diff Outside)as Keep.
change(evaluate(panLang.Return(Const(n2w 0)),u)=(Some(panSem.Return rv),t))in End;rewrite evaluate_eqn in End;cbn[evaluate_body eval]in End;injection End as _<-.
change(memory(Yj u)a0=memory s a0);rewrite Frame;exact Keep.
Qed.
End Qb7U.
Module Qb7V.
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
Import QN QT QU Qa7 QmZ.
Open Scope N_scope.
Local Opaque Yi evaluate.
Import QQ Qbe Qr7 QaQ QJ Qab.
Import alignment.
Import Parameters.
Import Qha QaT.
Import Qvg.
Local Opaque guestAst.
Import Qau Qas5 QCf QdO Qatg Qac Qda Qdd Qfv Ql7 Q2p Qap Qvg QFU Qab Qato Qb7U.
Theorem Yey8 {F}(s t:state 64 F)hp tab segments records zones k key idx rv:mapped s ->YcW s hp tab segments records zones ->Ya s(strlit "addr")key ->Ya s(strlit "which")(n2w(Yvu k)) ->Ya s(strlit "esz")(n2w(YtM k)) ->Ya s(strlit "idx")idx ->evaluate(Yh guestFn_bal_remove_change,s)=(Some(panSem.Return rv),t) ->forall a,(forall ad p len,records ad ->zones ad k p len ->YU a 8 p len) ->memory t a=memory s a.
Proof.
intros M Dir Key Off Width Id Run a0 Away;pose proof Dir as(H&Name&Floor&Bounds&Index&Lists).
destruct(Yfw _ _ _ _ _ _ _ _ _ _(reached_root(YeCM false)s)Run)as(vs&b&ls&rt&val&z&last&Args&Look&GetAt&Call&At&Tail&Exit&Tick).
cbn[YeCF YeCG extra.OPT_MMAP loc eval]in Args;rewrite Name,Key in Args;injection Args as<-.
assert(Decl:FLOOKUP Yi(strlit "htab_get")=Some([(strlit "t",One);(strlit "key",One)],(Yh guestFn_htab_get,Comb[One;One])))by(vm_compute;reflexivity).
unfold lookup_code in Look;rewrite(proj1 M),Decl in Look;destruct(_&&_)%bool in Look;[injection Look as<- <- <-|discriminate Look].
lazymatch type of Call with evaluate(_,?en)=_=>set(get:=en)in*end.
pose proof(Ysl get z _(proj1 M)Call)as Fr.
destruct(YHP _ _ _ Call)as[->|(st&v&Site&LoadedValue& ->)].
- lazymatch type of Tail with evaluate(_,?en)=_=>set(entry:=en)in*end.
assert(Row:FLOOKUP(locals entry)(strlit "m")=Some(panSem.RStruct[ValWord(n2w 0);ValWord(n2w 0)]))by(unfold entry;cbn[YeCE set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity).
rewrite evaluate_eqn in Tail;cbn[YeCL evaluate_body]in Tail;rewrite fix_clock_evaluate,(evaluate_eqn(YeCI false))in Tail;cbn[YeCI YeCE YeCH evaluate_body eval]in Tail;rewrite Row in Tail.
change(match evaluate(panLang.Return(Const(n2w 0)),entry)with|(Some _ as res,u)=>(res,u)|(None,u)=>evaluate(YeCK false,u)end=(Some(panSem.Return rv),last))in Tail.
rewrite(evaluate_eqn(panLang.Return _))in Tail;cbn[evaluate_body eval]in Tail;injection Tail as _<-.
change(memory(Yj t)a0=memory(Yj s)a0);rewrite Exit;change(memory(Yj z)a0=memory(Yj s)a0);now rewrite Fr.
- destruct(YgT _ _ _ LoadedValue)as(ad& ->).
lazymatch type of Tail with evaluate(_,?en)=_=>set(entry:=en)in*end.
assert(Row:FLOOKUP(locals entry)(strlit "m")=Some(panSem.RStruct[ValWord(n2w 1);ValWord ad]))by(unfold entry;cbn[YeCE set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity).
rewrite evaluate_eqn in Tail;cbn[YeCL evaluate_body]in Tail;rewrite fix_clock_evaluate,(evaluate_eqn(YeCI false))in Tail;cbn[YeCI YeCE YeCH evaluate_body eval]in Tail;rewrite Row in Tail.
change(match evaluate(Skip,entry)with|(Some _ as res,u)=>(res,u)|(None,u)=>evaluate(YeCK false,u)end=(Some(panSem.Return rv),last))in Tail.
rewrite(evaluate_eqn Skip)in Tail;change(evaluate(YeCK false,entry)=(Some(panSem.Return rv),last))in Tail.
destruct(Ye8s s hp tab 20 24 segments(fun _ p=>records p)Index)as(Layout&Values).
pose proof(YJ0 get z tab key ad records(proj1 M)eq_refl eq_refl Values Call)as A.
assert(Local:forall x,x<>strlit "m" ->FLOOKUP(locals entry)x=FLOOKUP(locals s)x)by(intros x N;unfold entry;cbn[YeCE set_var set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide _);congruence).
change(memory(Yj t)a0=memory s a0);rewrite Exit.
transitivity(memory entry a0);[|change(memory(Yj z)a0=memory(Yj s)a0);now rewrite Fr].
refine(Yey7 entry last hp tab segments records zones k ad idx rv(path_mapped _ _ _ _ M At) (YuX s entry hp tab segments records zones Fr Dir)A _ _ _ _ Tail a0(fun p len Z=>Away ad p len A Z)).
+cbn[eval loc];rewrite Row;reflexivity.
+unfold Ya;rewrite Local by discriminate;exact Off.
+unfold Ya;rewrite Local by discriminate;exact Width.
+unfold Ya;rewrite Local by discriminate;exact Id.
Qed.
End Qb7V.
Module Qb7W.
Import Base Classical.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panSem.
Import Qks QqU QtM QsF Qae Qkk QgU Qad Qau QaQ Qat QCf QAW QEZ.
Import Parameters SourceSemantics.
Open Scope N_scope.
Theorem Yey9 {F} X Y(origin s t:state 64 F)hp top rows R out dir ks ns ord half parts records zones:Yd6 X origin s hp rows R out ->YlM rows R records zones ->FLOOKUP(globals s)(strlit "bal_accounts")=Some(ValWord dir) ->sourceBase<=w2n dir ->accounts_at s hp dir(YtK rows R X)(YAc rows)ks ns ord half ->Yn t top ->aligned 3 top ->w2n hp<=w2n top<=w2n Yy ->memaddrs t=memaddrs s ->be t=be s ->FLOOKUP(globals t)(strlit "bal_accounts")=FLOOKUP(globals s)(strlit "bal_accounts") -> (forall b n a,YtK rows R(fun _ _=>False)b n ->YD b n a ->memory t a=memory s a) -> (forall b n a,Yr5 dir ks ns ord(2*half)24 b n ->YD b n a ->memory t a=memory s a) ->YeLR Y top rows R ->Yxb(YtK rows R Y)dir 24 ks ns ord(2*half) ->YyT Y t dir out top parts records zones.
Proof.
intros((G&_&_) &Reg)Private Acc Low AT H Al Span Dom Byte Name Keep Table Sep DirSep.
assert(Empty:YeLS(fun _ _=>False)s s hp rows R).
{ split;[exact G|split;intros b n Bad;contradiction]. }
pose proof(YeLx(fun _ _=>False)s s t hp top rows R Empty(proj1 Span)Dom Byte Keep)as After.
exists t,rows,R;split;[split|split;[|exact Private]].
- split;[exact(proj1 After)|split;[exact Sep|intros b n a O W;reflexivity]].
- apply(regions_kept s t hp top R out Reg H Al Span);intros b n a L C;exact(Keep b n a(or_introl L)C).
- split;[rewrite Name;exact Acc|split;[exact Low|]];apply(Y4Q t top dir _ _ ks ns ord half).
exact(Y9j s t hp top dir _ _ _ _ ks ns ord half AT(proj1 Span)Dom Byte Table DirSep(fun _ V=>V)).
Qed.
End Qb7W.
Module Qb7X.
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
Import QN QT Qa7 QmZ.
Open Scope N_scope.
Local Opaque Yi evaluate.
Import Qbe Qr7 QaQ QJ Qab.
Import alignment.
Import Parameters.
Import Qha QaT.
Local Opaque guestAst.
Import Qas5 QCf QdO Qatg Qap Qab QAW QsF QtM QqU Qat QaQ QZ8.
Theorem YeyA {F} X(origin s:state 64 F)hp dir registry R out parts records zones:Yd6 X origin s hp registry R out ->YgV s hp dir registry R X ->YlM registry R records zones ->YcW s hp dir parts records zones ->let kept:=fun rec r=>registry rec r/\records rec in Yd6 X origin s hp kept R out/\ YgV s hp dir kept R X/\YlM kept R records zones.
Proof.
intros((Group&Sep&Frozen) &Regions) (Name&Base&Accounts)Private(_&_&_&_&Index&Lists)kept.
assert(Sub:forall b n,YtK kept R X b n ->YtK registry R X b n).
{ intros b n[L|[L|(rec&r& (Row&Member) &Layout)]];[now left|right;now left|right;right;exists rec,r;auto]. }
split.
- split;[split|exact Regions].
+destruct Group as(Each&Pair);split;[intros rec r(Row&_);exact(Each rec r Row)|intros rec r ptr q(Row&_) (Other&_);exact(Pair rec r ptr q Row Other)].
+split;[|exact Frozen]. intros b n Xb;destruct(Sep b n Xb)as(Floor&Width&End&Ap&Rows).
split;[exact Floor|split;[exact Width|split;[exact End|split;[exact Ap|]]]];intros rec r(Row&_);exact(Rows rec r Row).
- split;[split;[exact Name|split;[exact Base|]]|].
+destruct(YGp s hp dir _ _ Accounts)as(ks&ns&ord&half&AT).
apply(Y4Q _ _ _ _ _ ks ns ord half).
destruct AT as[(Ly&H&Empty&Min&K&Nn&O&End&S)| (pos&next&S&Ready&Nx&Eq&Min&K&Nn&O&End&nodes&last&Ns&Last&Vals)].
*left;do 8(split;[assumption|]);intros b n B;exact(S b n(Sub b n B)).
*right;exists pos,next;split;[intros b n B;exact(S b n(Sub b n B))|].
do 8(split;[assumption|]).
destruct(Yey1 s hp dir parts records Index)as(nodes' &last' &N' &L' &Alloc).
destruct N' as(_&N'),L' as(_&L');rewrite(proj2 Ns)in N';injection N' as<-;rewrite(proj2 Last)in L';injection L' as<-.
exists nodes,last;split;[exact Ns|split;[exact Last|]].
intros i v I Tag Value;destruct(Vals i v I Tag Value)as(r&Row);exists r;exact(conj Row(Alloc i v I Tag Value)).
+intros c k[List|(rec&r& (Row&_) &Seg)];apply(Private c k);[now left|right;exists rec,r;auto].
Qed.
End Qb7X.
Module Qb7Y.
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
Import QN QT Qa7 QmZ.
Open Scope N_scope.
Local Opaque Yi evaluate.
Import Qad Qbe Qr7 QaQ QJ Qab.
Import alignment.
Import Parameters.
Import Qha QaT.
Import Qnl.
Local Opaque guestAst.
Import Qau Qas5 QCf QdO Qatg Qap Qab QPp Qb7W QEZ QAW QsF QtM QR8 Qat QaQ Qb7X QiL QEf.
Theorem YeyB {F} X(s t:state 64 F)hp top dir out parts records zones more rs zs ad kind:YyT X s dir out hp parts records zones ->YcW s hp dir parts records zones ->YcW t top dir more rs zs ->YpJ hp parts records zones more rs zs ->aligned 3 top ->w2n hp<=w2n top<=w2n Yy ->memaddrs t=memaddrs s ->be t=be s ->records ad -> (forall a,w2n a+8<=w2n hp ->(forall p len,zones ad kind p len ->YU a 8 p len) ->memory t a=memory s a) ->YyT X t dir out top more rs zs.
Proof.
intros(origin&rows&R&Before&AI&Private)Dir Final(_&GrowRecords&GrowZones)Al Span Dom Byte Rec Keep.
destruct(YeyA X origin s hp dir rows R out parts records zones Before AI Private Dir)as(Group& (Name&Base&Accounts) &Apart).
set(registry:=fun rec r=>rows rec r/\records rec)in*.
destruct(YGp s hp dir _ _ Accounts)as(ks&ns&ord&half&AT).
assert(Below:forall b n,YtK registry R(fun _ _=>False)b n ->w2n b+n<=w2n hp).
{ intros b n[L|[[]|(rec&r&Member&Seg)]];[exact(proj2(proj2(proj1(proj2 Group)b n L)))|].
destruct(proj1(proj1(proj1 Group))rec r Member)as(_&_& (_&Ready&_) &_&_&End).
destruct Seg as[S|(-> & ->)];[exact(proj2(proj2(YCN s hp r b n Ready S)))|exact End]. }
assert(NewApart:YlM registry R rs zs).
{ intros b n S;pose proof(Apart b n S)as(OldR&OldZ).
assert(B:w2n b+n<=w2n hp)by(apply Below;destruct S as[L|(p&r&M&T)];[now left|right;right;exists p,r;auto]).
split;[intros p P;destruct(GrowRecords p P);[apply OldR;assumption|right;lia]|intros p len P;destruct(GrowZones p len P);[apply OldZ;assumption|right;lia]]. }
refine(Yey9 X X origin s t hp top registry R out dir ks ns ord half more rs zs Group NewApart Name Base AT(proj1 Final)Al Span Dom Byte ltac:(rewrite Name;exact(proj1(proj2 Final)))_ _ _ _).
- intros b len a Phys Cell;apply Keep;[specialize(Below b len Phys);unfold YD in Cell;lia|].
intros p size Zone;assert(Seg:YU p size b len).
{ destruct Phys as[Region|[[]|(rec&r&Member& [Table|(-> & ->)])]].
- exact(proj2(Apart b len(or_introl Region))p size(ex_intro _ ad(ex_intro _ kind(conj Rec Zone)))).
- exact(proj2(Apart b len(or_intror(ex_intro _ rec(ex_intro _ r(conj Member Table)))))p size(ex_intro _ ad(ex_intro _ kind(conj Rec Zone)))).
- pose proof(catalog_record_apart _ _ _ _ _(proj2(proj2(proj2(proj2(proj2 Dir)))))rec ad kind p size(proj2 Member)Rec Zone)as A;unfold YU in*;lia. }
unfold YD in Cell;unfold YU in*;lia.
- intros b len a Seg Cell;apply Keep.
+destruct(YYj s hp dir _ _ ks ns ord half b len AT Seg)as(keys&nodes&order&pos&cap&Ly&End&_&_&_&Piece).
pose proof(QEf.table_segments_fit s _ _ _ _ _ _ _ _ hp Ly End b len Piece);unfold YD in Cell;lia.
+intros p size Zone;pose proof(Yexi s hp dir _ _ ks ns ord half parts records zones b len ad kind p size AT Seg Dir Rec Zone)as Away;unfold YD in Cell;unfold YU in*;lia.
- intros b len P;destruct(proj1(proj2(proj1 Group))b len P)as(L&W&End&Diff&Sep);split;[exact L|split;[exact W|split;[lia|exact(conj Diff Sep)]]].
- destruct AT as[(_&_&_&_&_&_&_&_&Sep)|(p&next&Sep&_)];exact Sep.
Qed.
End Qb7Y.
Module Qb7Z.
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
Import QN QT QU QZ Qa7 QmZ.
Open Scope N_scope.
Local Opaque Yi evaluate.
Import QQ Qad Qbe Qr7 Qaa QaQ QuT QZ QJ Qab.
Import alignment.
Import Parameters.
Import Qha QaT Qaa.
Local Opaque guestAst.
Import Qau Qas5 QCf QdO Qap Qau0 Qatw QauM Qatg.
Lemma YeyC {F}(s:state 64 F)hp parts records zones ad k l a:account_list_catalog s hp parts records zones ->records ad ->Yl s ad(Yvu k)=Word l ->w2n a+8<=w2n hp ->(forall p len,zones ad k p len ->YU a 8 p len) ->exists d n cap,YDM s l d hp n cap(YtM k)(Yjx a(memory s a)).
Proof.
intros Cat Rec Cell Old Away.
destruct(Ye9E s(zones ad k)ad(Yvu k)(YtM k)l hp(catalog_lists _ _ _ _ _ Cat ad Rec k)Cell ltac:(destruct k;cbn;lia) (fun p len Z=>catalog_limit _ _ _ _ _ Cat ad k p len Rec Z))as(d&n&cap&Order&Before&Bound& (p&len&P&PL&PH) & (q&size&Q&QL&QH) & (Words&Used&Cap&Width&Span&Rest)).
exists d,n,cap;do 5(split;[assumption|]);intros x Own;change(x=a)in Own;subst x;split;[exact Old|split].
- destruct(Away q size Q);unfold outside_bytes;[left|right];lia.
- intros off In Eq;assert(Small:off<=16)by(destruct In as[<-|[<-|[<-|[]]]];lia).
change(a=(l+n2w off)%w)in Eq;specialize(Away p len P);rewrite Eq in Away;unfold YU in Away;rewrite Yq in Away by(pose proof(w2n_lt d);lia);lia.
Qed.
Theorem YeyD {F}kind(s t:state 64 F)hp tab parts records zones ad k l idx rv:YcW s hp tab parts records zones ->records ad ->Yl s ad(Yvu k)=Word l ->row_width kind=YtM k ->mapped s ->w2n hp<=w2n Yy ->eval s(Ye8d kind)=Some(ValWord l) ->Ya s(strlit "idx")idx ->row_values kind s ->evaluate(Y0J kind,s)=(Some(panSem.Return rv),t) ->forall a,w2n a+8<=w2n hp ->(forall p len,zones ad k p len ->YU a 8 p len) ->memory t a=memory s a.
Proof.
intros(H&Name&Floor&Bounds&Index&Cat)Rec Slot W M Hi Arg Id V Run a Old Away.
destruct(YeyC s hp parts records zones ad k l a Cat Rec Slot Old Away)as(d&n&cap&Layout).
rewrite<- W in Layout;exact(Ye99 kind s t l d hp n cap _ idx rv M H Hi Arg Id V Layout Run a eq_refl).
Qed.
Theorem YeyE {F}(s t:state 64 F)hp tab parts records zones ad l idx val rv:YcW s hp tab parts records zones ->records ad ->Yl s ad 24=Word l ->mapped s ->w2n hp<=w2n Yy ->Ya s(strlit "l")l ->Ya s(strlit "idx")idx ->Ya s(strlit "new_nonce")val ->evaluate(Ye4G,s)=(Some(panSem.Return rv),t) ->forall a,w2n a+8<=w2n hp ->(forall p len,zones ad NonceList p len ->YU a 8 p len) ->memory t a=memory s a.
Proof.
intros(H&Name&Floor&Bounds&Index&Cat)Rec Slot M Hi Local Id V Run a Old Away.
destruct(YeyC s hp parts records zones ad NonceList l a Cat Rec Slot Old Away)as(d&n&cap&Layout).
exact(Ye9n s t hp l idx val rv d n cap _ M H Hi Local Id V Layout Run a eq_refl).
Qed.
End Qb7Z.
Module Qb7a.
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
Import alignment.
Import QVI QU QQ Qac Qab QN QT QJ QcH Qau Qae.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QCz QiL QdO QG.
Local Abbreviation Yyc:= (Yh guestFn_add_storage_write).
Local Abbreviation after_ensure:= (Dec(strlit "t")One(panLang.Load One(Op asm.Add[ProofBatch0071.QVI.loc "ad";Const(n2w 0)]))YU6).
Import Qat Qb7B Qb7J Qb7K QAW QEZ Qb7H.
Theorem YeyF {F} X(initial s t:state 64 F)hp out acc key ptr segments records zones:mapped initial ->base_addr initial=n2w sourceBase ->reached QG.entry_call initial(Yh guestFn_bal_ensure_account)s ->YyT X s acc out hp segments records zones ->YcW s hp acc segments records zones ->Ya s(strlit "addr")key ->w2n key+20<=dimword 64 -> (forall a,YcI key 20 a ->exists b n,segments b n/\YD b n a) ->evaluate(Yh guestFn_bal_ensure_account,s)=(Some(panSem.Return(ValWord ptr)),t) ->exists top more rs zs,YyT X t acc out top more rs zs/\ YcW t top acc more rs zs/\ rs ptr/\YpJ hp segments records zones more rs zs/\Ye3j s t segments/\w2n hp<=w2n top.
Proof.
intros M Base Root(origin&rows&R&Inv&AI&Apart)Cat Key Fit QC Run.
destruct(Yexp X origin s t hp rows R out acc key ptr Inv AI(path_mapped _ _ _ _ M Root)Key(Yexm s hp acc segments records zones key Cat QC)Fit Run)as(top&nextrows&Class&Le&Inc&Selected&Ig&Ag).
pose proof(proj2 Inv)as(_&_&_&_&_&H&Al&Limit).
destruct(Yexb initial s t hp acc segments records zones key ptr M Base Root Cat Al Limit Key QC Fit Run)as(stop&more&rs&zs&AS&Span&Rec&Ext&Agree&Growth&Private&Final).
pose proof(proj1 Final)as Ptr;pose proof(proj2 Ig)as(_&_&_&_&_&Ph&_);unfold Yn in Ptr,Ph;rewrite Ptr in Ph;injection Ph as<-.
exists stop,more,rs,zs;split;[exists origin,nextrows,R|];repeat(split;[assumption|]).
exact(Yexr X origin s t hp stop rows nextrows R out acc segments records zones more rs zs ptr Inv Cat Final Growth Private Class Apart).
exact Le.
Qed.
End Qb7a.
Module Qb7b.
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
Import QN QT QU Qa7 QmZ.
Open Scope N_scope.
Local Opaque Yi evaluate.
Import QQ Qad Qbe Qr7 QaQ QJ Qab.
Import alignment.
Import Parameters.
Import Qha QaT.
Local Opaque guestAst.
Import QG QcH Qau Qac QdO Ql7 Qfv Qda Qbg QiL.
Lemma bound_account_scalar {F}(s t mid:state 64 F)q key vs b ls rt val rv:extra.OPT_MMAP(eval s)[loc "addr"]=Some vs ->lookup_code(code s)(strlit "bal_ensure_account")vs=Some(b,(ls,rt)) ->evaluate(b,set_locals ls(dec_clock s))=(Some(panSem.Return val),mid) ->evaluate(DecCall key One(strlit "bal_ensure_account")[loc "addr"]q,s)=(Some(panSem.Return rv),t) ->exists ptr,val=ValWord ptr.
Proof.
intros Args Look Call;rewrite evaluate_eqn;cbn[evaluate_body];rewrite Args,Look;destruct(clock s=?0);[discriminate|];rewrite fix_clock_evaluate,Call.
destruct(_&&_)%bool eqn:Ok;[|discriminate]. apply Bool.andb_true_iff in Ok as[X Y];apply bool_decide_spec in X,Y;destruct val as[[ptr]| |];[intros;exists ptr;reflexivity| |];discriminate.
Qed.
Import Qb7a QEZ QqU QtM Qat.
Lemma storage_ownership_same_frame {F} X(s t:state 64 F)hp tab out parts records zones:Yj t=Yj s ->YyT X s tab out hp parts records zones ->YyT X t tab out hp parts records zones.
Proof.
intros Frame(origin&rows&R&Group&Accounts&Private);exists origin,rows,R.
split;[exact(Yl0 X origin s t hp rows R out Frame Group)|split;[|exact Private]].
change(YgV(Yj t)hp tab rows R X);rewrite Frame;exact Accounts.
Qed.
Theorem YeyG {F}(start s t:state 64 F)q hp tab segments records zones key rv X out:let root:=DecCall(strlit "ad")One(strlit "bal_ensure_account")[loc "addr"]q in mapped start ->base_addr start=n2w sourceBase ->reached QG.entry_call start root s ->YyT X s tab out hp segments records zones ->YcW s hp tab segments records zones ->Ya s(strlit "addr")key -> (forall a,YcI key 20 a ->exists b len,segments b len/\YD b len a) ->w2n key+20<=dimword 64 ->evaluate(root,s)=(Some(panSem.Return rv),t) ->exists caller last ptr stop more rs zs,reached QG.entry_call start q caller/\evaluate(q,caller)=(Some(panSem.Return rv),last) /\Yj t=Yj last/\ Ya caller(strlit "ad")ptr/\(forall x,x<>strlit "ad" ->FLOOKUP(locals caller)x=FLOOKUP(locals s)x) /\ aligned 3 stop/\w2n hp<=w2n stop<=w2n Yy/\rs ptr/\YpJ hp segments records zones more rs zs/\YcW caller stop tab more rs zs/\YyT X caller tab out stop more rs zs.
Proof.
intros root M Base Enter Storage Dir Key Query Fit Run.
pose proof(path_mapped _ _ _ _ M Enter)as Ms.
destruct(Yfw _ _ _ _ _ _ _ _ _ _ Enter Run)as(vs&b&ls&rt&val&mid&last&Args&Look&At&Call&Post&Tail&Exit&Tick).
destruct(bound_account_scalar s t mid q(strlit "ad")vs b ls rt val rv Args Look Call Run)as(ptr& ->).
cbn[extra.OPT_MMAP loc eval]in Args;rewrite Key in Args;injection Args as<-.
assert(Decl:FLOOKUP Yi(strlit "bal_ensure_account")=Some([(strlit "addr",One)],(Yh guestFn_bal_ensure_account,One)))by(vm_compute;reflexivity).
unfold lookup_code in Look;rewrite(proj1 Ms),Decl in Look;destruct(_&&_)%bool in Look;[injection Look as<- <- <-|discriminate Look].
lazymatch type of Call with evaluate(_,?en)=_=>set(entry:=en)in*end.
assert(D:YcW entry hp tab segments records zones)by(exact(YuX s entry hp tab segments records zones eq_refl Dir)).
destruct(YeyF X start entry mid hp out tab key ptr segments records zones M Base At(storage_ownership_same_frame X s entry hp tab out segments records zones eq_refl Storage)D eq_refl Fit Query Call)as(stop&more&rs&zs&NextStorage&After&Member&Progress&Agree&Le).
pose proof NextStorage as(org&rr&regions&G&_).
pose proof(proj2 G)as(_&_&_&_&_&H&Align&Hi).
lazymatch type of Tail with evaluate(_,?st)=_=>set(caller:=st)in*end.
exists caller,last,ptr,stop,more,rs,zs;split;[exact Post|split;[exact Tail|split;[exact Exit|split;[apply YaS|split]]]].
- intros x N;unfold caller;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide _);congruence.
- exact(conj Align(conj(conj Le Hi)(conj Member(conj Progress(conj(YuX mid caller stop tab more rs zs eq_refl After)(storage_ownership_same_frame X mid caller stop tab out more rs zs eq_refl NextStorage)))))).
Qed.
End Qb7b.
Module Qb7c.
Import Base Classical.
Import words.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import Ast.
Import QT Qbq Qc6 Qfs QjR Qatg Qas5.
Definition YeyH:=map strlit["memcpy";"lst_push";"lst_upsert_idx"].
Definition YeyI:=fold_left YrI YeyH YPq.
Lemma YeyJ {F}kind:@Yb6z YDl F(Y0J kind).
Proof.
refine(Yqo _ Ybl1 YeyI _ _ _).
- exact(Yp4 YrI(@YtF YDl F) (@YE3 YDl Ybl1 F)YeyH YPq Ybl2).
- destruct kind;vm_compute;reflexivity.
Qed.
Lemma YeyK {F}:@Yb6z YDl F Ye4G.
Proof.
refine(Yqo _ Ybl1 YeyI _ _ _).
- exact(Yp4 YrI(@YtF YDl F) (@YE3 YDl Ybl1 F)YeyH YPq Ybl2).
- vm_compute;reflexivity.
Qed.
End Qb7c.
Module Qb7d.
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
Import QN QT QU QZ Qa7 QmZ.
Open Scope N_scope.
Local Opaque Yi evaluate.
Import Qax QQ Qae Qad Qbe Qr7 QaQ QZ QJ Qab.
Import alignment.
Import Parameters.
Import Qha QaT.
Local Opaque guestAst.
Import Qau Qas5 QCf QdO Qatg Ql7 Qac QcH Qda Qep Qdd.
Definition account_row_pair kind k:=(kind=BalanceRow/\k=BalanceList) \/(kind=CodeRow/\k=CodeList).
Import QiL.
Lemma account_row_returned_list {F}kind k(s t:state 64 F)ptr rv:account_row_pair kind k ->Ya s(strlit "ad")ptr ->evaluate(Y0J kind,s)=(Some(panSem.Return rv),t) ->exists l,eval s(Ye8d kind)=Some(ValWord l) /\Yl s ptr(Yvu k)=Word l.
Proof.
intros Pair Ad Run;destruct(Ybd _ _ _ _ _ _ _ _ Run)as(vs&b&ls&rt&val&mid&last&Args&Rest).
change(extra.OPT_MMAP(eval s)[Ye8d kind;Const(n2w(row_width kind));loc "idx"]=Some vs)in Args.
cbn[extra.OPT_MMAP]in Args;destruct(eval s(Ye8d kind))as[v|]eqn:E;[|discriminate].
destruct Pair as[(-> & ->)|(-> & ->)];destruct(YgT _ _ _ E)as(l& ->);exists l;split;[reflexivity| |reflexivity|].
all:destruct(YMg s _ _ l E)as(p&P&Cell);unfold Ya in P;rewrite Ad in P;injection P as<-;exact Cell.
Qed.
Import Qb7Y Qb7Z Qb7b Qb7c QEZ.
Theorem YeyL {F}kind k(start s t:state 64 F)hp tab segments records zones key idx rv X out:account_row_pair kind k ->mapped start ->base_addr start=n2w sourceBase ->reached QG.entry_call start(Yh(Ye8c kind))s ->YyT X s tab out hp segments records zones ->YcW s hp tab segments records zones ->Ya s(strlit "addr")key -> (forall a,YcI key 20 a ->exists b len,segments b len/\YD b len a) ->w2n key+20<=dimword 64 ->Ya s(strlit "idx")idx ->row_values kind s ->evaluate(Yh(Ye8c kind),s)=(Some(panSem.Return rv),t) ->exists stop more rs zs,w2n hp<=w2n stop<=w2n Yy/\YpJ hp segments records zones more rs zs/\YcW t stop tab more rs zs/\YyT X t tab out stop more rs zs.
Proof.
intros Pair M Base At Storage Dir Key Query Fit I V Run.
assert(Body:Yh(Ye8c kind)=DecCall(strlit "ad")One(strlit "bal_ensure_account")[loc "addr"](Y0J kind))by(destruct Pair as[(-> &_)|(-> &_)];reflexivity).
rewrite Body in At,Run.
destruct(YeyG start s t(Y0J kind)hp tab segments records zones key rv X out M Base At Storage Dir Key Query Fit Run)as(caller&last&ptr&mid&seg&rs&zs&Here&Tail&Exit&Ad&Locals&Align&Grow&Member&First&Next&SLayout).
destruct(account_row_returned_list kind k caller last ptr rv Pair Ad Tail)as(l&Arg&Cell).
assert(Id:Ya caller(strlit "idx")idx)by(unfold Ya;rewrite Locals by discriminate;exact I).
assert(Values:row_values kind caller).
{ destruct Pair as[(-> &_)|(-> &_)].
- destruct V as(w&Val&Ty);exists w;rewrite Locals by discriminate;auto.
- destruct V as(c&len&C&L);exists c,len;unfold Ya;rewrite !Locals by discriminate;auto. }
destruct(Ye9u kind caller last mid tab seg rs zs ptr k l idx rv Next Member Cell ltac:(destruct Pair as[(-> & ->)|(-> & ->)];reflexivity) (path_mapped _ _ _ _ M Here)(proj2 Grow)Arg Id Values Tail)as(stop&more&fresh&Room&Second&End).
pose proof(path_mapped _ _ _ _ M Here)as Ms.
destruct(YeyJ kind caller last _ Ms(ex_intro _ mid(conj(proj1 Next)Align))Tail Logic.I)as(h&PH&AH).
assert(P:Yn last stop)by exact(proj1 End);unfold Yn in P;rewrite PH in P;injection P as ->.
destruct(evaluate_invariants _ _ _ _ Tail)as(Dom&_&Byte&_).
pose proof(YeyB X caller last mid stop tab out seg rs zs more rs fresh ptr k SLayout Next End Second AH Room Dom Byte Member(YeyD kind caller last mid tab seg rs zs ptr k l idx rv Next Member Cell ltac:(destruct Pair as[(-> & ->)|(-> & ->)];reflexivity)Ms(proj2 Grow)Arg Id Values Tail))as After.
exists stop,more,rs,fresh;split;[lia|split;[eapply Ye9f;[exact(proj1 Grow)|exact First|exact Second]|]].
split;[exact(YuX last t stop tab more rs fresh Exit End)|exact(storage_ownership_same_frame X last t stop tab out more rs fresh Exit After)].
Qed.
End Qb7d.
Module Qb7e.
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
Import QN QT QU Qa1 Qa7 QmZ.
Open Scope N_scope.
Local Opaque Yi evaluate.
Import QQ Qae Qad Qbe Qr7 QaQ QJ Qab.
Import alignment.
Import Parameters.
Import Qha QaT.
Local Opaque guestAst.
Import Qau QCf QdO Qatg Ql7 Qac QcH Qep Qdd Qbg Qas5 QaM QiL Qb7Y Qb7Z Qb7b Qb7c QEZ.
Theorem YeyM {F}(start s t:state 64 F)hp tab segments records zones key idx val rv X out:mapped start ->base_addr start=n2w sourceBase ->reached QG.entry_call start(Yh guestFn_add_nonce_change)s ->YyT X s tab out hp segments records zones ->YcW s hp tab segments records zones ->Ya s(strlit "addr")key -> (forall a,YcI key 20 a ->exists b len,segments b len/\YD b len a) ->w2n key+20<=dimword 64 ->Ya s(strlit "idx")idx ->Ya s(strlit "new_nonce")val ->evaluate(Yh guestFn_add_nonce_change,s)=(Some(panSem.Return rv),t) ->exists stop more rs zs,w2n hp<=w2n stop<=w2n Yy/\YpJ hp segments records zones more rs zs/\YcW t stop tab more rs zs/\YyT X t tab out stop more rs zs.
Proof.
intros M Base At Storage Dir Key Query Fit I V Run.
destruct(YeyG start s t _ hp tab segments records zones key rv X out M Base At Storage Dir Key Query Fit Run)as(caller&last&ptr&mid&seg&rs&zs&Here&Tail&Exit&Ad&Locals&Align&Grow&Member&First&Next&SLayout).
destruct(returned_decl _ _ _ _ _ _ _ Tail)as(v&u&Read&Rest& ->);destruct(YgT _ _ _ Read)as(l& ->).
destruct(YMg caller _ _ l Read)as(p&P&Cell);unfold Ya in P;rewrite Ad in P;injection P as<-.
lazymatch type of Rest with evaluate(_,?st)=_=>set(scan:=st)in*end.
assert(Same:Yj scan=Yj caller)by reflexivity.
assert(D:YcW scan mid tab seg rs zs)by(exact(YuX caller scan mid tab seg rs zs Same Next)).
assert(Id:Ya scan(strlit "idx")idx/\Ya scan(strlit "new_nonce")val).
{ unfold scan,Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE,!Locals by discriminate;auto. }
destruct(Ye9v scan u mid tab seg rs zs ptr l idx val rv D Member Cell(path_mapped _ _ _ _ M Here)(proj2 Grow)(YaS _ _ _)(proj1 Id)(proj2 Id)Rest)as(stop&more&fresh&Room&Second&End).
pose proof(storage_ownership_same_frame X caller scan mid tab out seg rs zs Same SLayout)as Ss.
pose proof(path_mapped _ _ _ _ M Here)as Ms.
destruct(YeyK scan u _ Ms(ex_intro _ mid(conj(proj1 D)Align))Rest Logic.I)as(h&PH&AH).
assert(P:Yn u stop)by exact(proj1 End);unfold Yn in P;rewrite PH in P;injection P as ->.
destruct(evaluate_invariants _ _ _ _ Rest)as(Dom&_&Byte&_).
pose proof(YeyB X scan u mid stop tab out seg rs zs more rs fresh ptr NonceList Ss D End Second AH Room Dom Byte Member(YeyE scan u mid tab seg rs zs ptr l idx val rv D Member Cell Ms(proj2 Grow)(YaS _ _ _)(proj1 Id)(proj2 Id)Rest))as After.
assert(Frame:Yj t=Yj u)by(rewrite Exit;reflexivity).
exists stop,more,rs,fresh;split;[lia|split;[eapply Ye9f;[exact(proj1 Grow)|exact First|exact Second]|]].
split;[exact(YuX u t stop tab more rs fresh Frame End)|exact(storage_ownership_same_frame X u t stop tab out more rs fresh Frame After)].
Qed.
End Qb7e.
Module Qb7f.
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
Import QN QT QU Qa7 QmZ.
Open Scope N_scope.
Local Opaque Yi evaluate.
Import QQ Qbe Qr7 QaQ QJ Qab.
Import alignment.
Import Parameters.
Import Qha QaT.
Local Opaque guestAst.
Import Qau Qas5 QCf QdO Qatg Qap Qab Qb7V QPp Qb7W QEZ QAW QsF QtM QqU Qat QaQ QavE.
Theorem YeyN {F} X(origin s t:state 64 F)hp dir registry R out parts records zones k key idx rv:Yd6 X origin s hp registry R out ->YgV s hp dir registry R X ->YlM registry R records zones ->(forall rec r,registry rec r ->records rec) ->mapped s ->YcW s hp dir parts records zones ->Ya s(strlit "addr")key ->Ya s(strlit "which")(n2w(Yvu k)) ->Ya s(strlit "esz")(n2w(YtM k)) ->Ya s(strlit "idx")idx ->evaluate(Yh guestFn_bal_remove_change,s)=(Some(panSem.Return rv),t) ->YcW t hp dir parts records zones/\YyT X t dir out hp parts records zones.
Proof.
intros Group(Name&Base&Accounts)Private Back M Dir Key Off Width Id Run.
pose proof(YeCx s t hp dir parts records zones k key idx rv M Dir Key Off Width Id Run)as Final.
split;[exact Final|].
destruct(YGp s hp dir _ _ Accounts)as(ks&ns&ord&half&AT).
destruct(evaluate_invariants _ _ _ _ Run)as(Dom&_&Byte&_).
pose proof(proj2 Group)as(_&_&_&_&_&H&Al&Lim).
refine(Yey9 X X origin s t hp hp registry R out dir ks ns ord half parts records zones Group Private Name Base AT(proj1 Final)Al ltac:(lia)Dom Byte ltac:(rewrite Name;exact(proj1(proj2 Final)))_ _(proj1(proj2(proj1 Group)))_).
- intros b len a Phys Cell;apply(Yey8 s t hp dir parts records zones k key idx rv M Dir Key Off Width Id Run a).
intros ad p size Rec Zone.
assert(Seg:YU p size b len).
{ destruct Phys as[Region|[[]|(rec&r&Member& [Table|(-> & ->)])]].
- exact(proj2(Private b len(or_introl Region))p size(ex_intro _ ad(ex_intro _ k(conj Rec Zone)))).
- exact(proj2(Private b len(or_intror(ex_intro _ rec(ex_intro _ r(conj Member Table)))))p size(ex_intro _ ad(ex_intro _ k(conj Rec Zone)))).
- pose proof(catalog_record_apart _ _ _ _ _(proj2(proj2(proj2(proj2(proj2 Dir)))))rec ad k p size(Back rec r Member)Rec Zone)as A.
unfold YU in*;lia. }
unfold YD in Cell;unfold YU in*;lia.
- intros b len a Seg Cell;apply(Yey8 s t hp dir parts records zones k key idx rv M Dir Key Off Width Id Run a).
intros ad p size Rec Zone.
pose proof(Yexi s hp dir _ _ ks ns ord half parts records zones b len ad k p size AT Seg Dir Rec Zone)as Away.
unfold YD in Cell;unfold YU in*;lia.
- destruct AT as[(_&_&_&_&_&_&_&_&Sep)|(p&next&Sep&_)];exact Sep.
Qed.
End Qb7f.
Module Qb7g.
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
Import QN QT QU Qa7 QmZ.
Open Scope N_scope.
Local Opaque Yi evaluate.
Import QQ Qbe Qr7 QaQ QJ Qab.
Import alignment.
Import Parameters.
Import Qha QaT.
Local Opaque guestAst.
Import Qas5 QCf QdO Qatg Qap Qab QEZ QAW Qat QaQ Qb7f Qb7X.
Theorem YeyO {F} X(s t:state 64 F)hp dir out parts records zones k key idx rv:YyT X s dir out hp parts records zones ->mapped s ->YcW s hp dir parts records zones ->Ya s(strlit "addr")key ->Ya s(strlit "which")(n2w(Yvu k)) ->Ya s(strlit "esz")(n2w(YtM k)) ->Ya s(strlit "idx")idx ->evaluate(Yh guestFn_bal_remove_change,s)=(Some(panSem.Return rv),t) ->YcW t hp dir parts records zones/\YyT X t dir out hp parts records zones.
Proof.
intros(origin&rows&R&Group&Accounts&Private)M Dir K O W I Run.
destruct(YeyA X origin s hp dir rows R out parts records zones Group Accounts Private Dir)as(G&A&P).
exact(YeyN X origin s t hp dir(fun rec r=>rows rec r/\records rec)R out parts records zones k key idx rv G A P(fun rec r E=>proj2 E)M Dir K O W I Run).
Qed.
End Qb7g.
Module Qb7h.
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
Import QN QT QU Qa7 QmZ.
Open Scope N_scope.
Local Opaque Yi evaluate.
Import QQ Qad Qbe Qr7 QaQ QJ Qab.
Import alignment.
Import Parameters.
Import Qha QaT.
Import QY.
Local Opaque guestAst.
Import Qau Qas5 QCf QdO Qatg Qac QcH QiL QavI Qaf QbU QatG Qav4 Qb7d Qb7e Qb7g QEZ.
Theorem YeyP {F}(start before s t:state 64 F)cmd hp tab segments records zones rv X out:List.In cmd YZB ->mapped start ->base_addr start=n2w sourceBase ->reached QG.entry_call start YaY before ->reached YaY before cmd s ->YyT X s tab out hp segments records zones ->YcW s hp tab segments records zones -> (forall key,Ya s(strlit "addr")key ->(forall a,YcI key 20 a ->exists b len,segments b len/\YD b len a) /\w2n key+20<=dimword 64) ->evaluate(cmd,s)=(Some(panSem.Return rv),t) ->exists stop more rs zs,w2n hp<=w2n stop<=w2n Yy/\YpJ hp segments records zones more rs zs/\YcW t stop tab more rs zs/\YyT X t tab out stop more rs zs.
Proof.
intros Choices M Base Start At Storage Dir Query Run.
pose proof(YN _ _(proj1 M)_ _ Start)as C;pose proof(reached_trans _ _ _ _ _ _ Start At)as Enter.
destruct Choices as[<-|[<-|[<-|[<-|[]]]]].
- destruct(YeD4 before s C At)as(key&idx&K&I&V);destruct(Query key K)as(Q&Fit).
exact(YeyL BalanceRow BalanceList start s t hp tab segments records zones key idx rv X out(or_introl(conj eq_refl eq_refl))M Base Enter Storage Dir K Q Fit I V Run).
- destruct(YeD5 before s C At)as(key&idx&v&K&I&V);destruct(Query key K)as(Q&Fit).
exact(YeyM start s t hp tab segments records zones key idx v rv X out M Base Enter Storage Dir K Q Fit I V Run).
- destruct(YeD6 before s C At)as(key&idx&K&I&V);destruct(Query key K)as(Q&Fit).
exact(YeyL CodeRow CodeList start s t hp tab segments records zones key idx rv X out(or_intror(conj eq_refl eq_refl))M Base Enter Storage Dir K Q Fit I V Run).
- destruct(YeD7 before s C At)as(key&idx&K&I).
destruct(YeCi before s C At)as(off&width&Shape&O&W).
pose proof Storage as(org&rr&reg&Group&_);pose proof(proj2 Group)as(_&_&_&_&_&H&Al&High).
exists hp,segments,records,zones;split;[lia|split;[apply Y7t|]].
destruct Shape as[(-> & ->)|[(-> & ->)|(-> & ->)]];[apply(YeyO X s t hp tab out segments records zones BalanceList key idx rv)|apply(YeyO X s t hp tab out segments records zones NonceList key idx rv)|apply(YeyO X s t hp tab out segments records zones CodeList key idx rv)];try assumption;exact(path_mapped _ _ _ _ M Enter).
Qed.
End Qb7h.
Module Qb7i.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import lemmas.
Import Parameters.
Import alignment.
Import Qau Qae Qaa Qat QaQ QbU Qcv QG QQ QT QN QJ QY Qab QU QdO QavI Qef.
Open Scope N_scope.
Import Qa0 Qas QaJ Qek QcF QZ Q7I QOQ QeN Qaza QfO QaT QbE Qbh Qazc.
Theorem YeyQ {F}(start en b x u z:state 64 F)bs pl rows n bo arr tx log buf cell dir msg fence first floor owns packet bytes f(vs:list(panSem.v 64))cmd ls rt rv:mapped start ->base_addr start=n2w sourceBase ->reached QG.entry_call start YaY en ->List.In(f,cmd)Yqi ->lookup_code Yi f vs=Some(cmd,(ls,rt)) ->reached YaY en Ybb b ->reached Ybb b YbX x ->reached YbX x cmd u ->evaluate(cmd,u)=(Some(panSem.Return rv),z) ->sourceBase<=w2n msg ->registered_scan_tables u bs pl rows n bo arr tx log buf cell dir floor packet bytes msg fence first owns ->Yak x bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first -> (forall aw,Ya x(strlit "aw")aw ->Yl x tx 16=Word aw) ->YnD x u tx ->forall spec,List.In spec tx_rows ->forall h r,Yn u h ->Ybl u h r ->Yl u tx(record_offset spec)=Word(Yo r) ->forall top q,Yn z top ->Ybl z top q ->Yl z tx(record_offset spec)=Word(Yo q) ->q=r.
Proof.
intros M Base Root Target Look Build Scan At Run Low Input Rx Capture Retained.
destruct Input as(Runtime&hp&parts&records&zones&old&fresh&ix&H&Dir&B&T&G&Strong&Sep&Name&Width&Start&Ready&Apart&Scratch&SI&Floor&Limit&Regions&Heat&IX).
assert(Key:forall key,Ya u(strlit "addr")key ->exists r h,Ycg 20(YV r)key/\ Ybl u h r/\Yl u tx 16=Word(Yo r)).
{ intros key K;destruct(YeZG start x u f cmd key bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first(proj1 M) (reached_trans _ _ _ _ _ _ Root(reached_trans _ _ _ _ _ _ Build Scan))Target At K Capture Rx)as(h&r&Ptr&Row&Field&W&Words).
destruct(YeZH x u bs tx msg fence first owns Runtime Retained h r Ptr Row Field W)as(top&Now&Slot);exists r,top;auto. }
intros spec Member h r Ph R Slot top q Pt Q SlotT.
destruct(Ybv u tx _ _ spec T Member)as(xs&row&ys&Eq&Bind&W&Str).
assert(InR:List.In row(old++fresh))by(apply in_or_app;right;rewrite Eq;apply in_elt).
assert(Ident:r=row)by(apply(Yba u h hp r row R(proj1(proj1 G row InR)));pose proof(proj2 Bind)as Fd;change(Yl u tx(record_offset spec)=Word(Yo row))in Fd;congruence).
subst row.
pose proof Runtime as(heap&old0&fresh0&warm&Ptr&A&Max&BL&TL&MF&Fst&Limit0&Rest).
unfold Yn in Ptr,H;rewrite H in Ptr;injection Ptr as<-.
destruct(YeZL start en b u z hp dir parts records zones f vs cmd ls rt rv M Base Root Target Look Build(reached_trans _ _ _ _ _ _ Scan At)Run Dir A ltac:(change sourceBase with 2701131776 in Low;lia) (YeZU u tx hp old fresh _ parts records zones T G Sep Key))as(stop&more&rs&zs&Grow&Step&End&Keep).
destruct(evaluate_invariants _ _ _ _ Run)as(Dom&_&Byte&_).
pose proof(YlZ u z hp stop _ _ G(proj1 Grow)Dom Byte(fun item base size a I S=>Keep base size a(Sep item I base size S)))as Final.
apply(Yba z top stop q r Q(proj1(proj1 Final r InR))).
assert(Off:record_offset spec+8<=72)by(unfold tx_rows in Member;repeat destruct Member as[<-|Member];cbn;try lia;contradiction).
assert(Fd:Yl z tx(record_offset spec)=Yl u tx(record_offset spec)).
{ unfold Yl;apply(Keep tx 72);[exact(proj1(proj2 Regions))|].
unfold YD;rewrite Yq by(pose proof(w2n_lt fence);lia);lia. }
congruence.
Qed.
End Qb7i.
Module Qb7j.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Q7I QaR QQ Qab QT QJ Qr5 Qef.
Open Scope N_scope.
Local Abbreviation body:= (Yh guestFn_get_code).
Import Qas QaD Qbh Qdt QhA Qb3n Qs2 Qau Qat Qa0 QZ Qa9 Qaa QaT Qb3 QbE QaQ.
Import lemmas.
Theorem YeyR {F}(s t:state 64 F)bs pl rows n bo arr tx log buf msg fence first packet stop rv:let base:=YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first in let owns:=Yai base packet stop in(exists holder tab key,YF7 s transaction_code holder tab key) ->mapped s ->Y7 s bs tx msg fence first owns ->evaluate(Yh guestFn_htab_set,s)=(Some(panSem.Return rv),t) ->YnD s t tx/\ forall b len a,owns b len ->YD b len a ->memory t a=memory s a.
Proof.
intros base owns Entry M Tables Run.
pose proof(YpV s bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first packet stop Tables)as R.
destruct Tables as(hp&os&fs&ws&H&Al&Max&Bl&Tr&Fence&After&Top&Bs&Ts&Old&Fresh&Warm&Group&Unique&Bounds).
destruct Entry as(holder&tab&key&Owner&_&Field&T&K&V).
change(FLOOKUP(globals s)(strlit "ts")=Some(ValWord holder))in Owner;rewrite Ts in Owner;injection Owner as<-.
set(spec:=Build_record_table 40 52 56 8).
assert(InSpec:List.In spec tx_rows)by(cbn;tauto).
destruct(Ybv s tx _ _ spec Fresh InSpec)as(pre&q&post&Eq& (_&Slot) &Size&Str).
change(Yl s tx 40=Word tab)in Field;change(Yl s tx 40=Word(Yo q))in Slot;rewrite Slot in Field;injection Field as<-.
assert(InQ:List.In q((os++fs)++ws))by(apply in_or_app;left;apply in_or_app;right;rewrite Eq;apply in_elt).
destruct(proj1 Group q InQ)as(Ready&Sep).
assert(Keep:forall b len a,owns b len ->YD b len a ->memory t a=memory s a).
{ intros b len a O Cell;destruct(Bounds b len O)as(L&W&Hi).
exact(Ylk s t hp q key(n2w 1)rv Ready H Max M T K V Run b len a L W Hi(proj1(YfV _ _)Sep b len O)Cell). }
split;[split|exact Keep].
- unfold Yl;apply(Keep tx 72);[left;left;right;auto|].
unfold YD;rewrite Yq by(pose proof(w2n_lt hp);lia);lia.
- intros aw Aw off InOff;set(peer:=Build_record_table 16 20 24 32).
assert(InP:List.In peer tx_rows)by(right;left;reflexivity).
destruct(Ybv s tx _ _ peer Fresh InP)as(xs&r&ys&Er& (_&Other) &Width&Stride).
change(Yl s tx 16=Word(Yo r))in Other;rewrite Other in Aw;injection Aw as<-.
assert(InR:List.In r((os++fs)++ws))by(apply in_or_app;left;apply in_or_app;right;rewrite Er;apply in_elt).
pose proof(proj1(proj1 Group r InR))as Good.
pose proof(YenD s bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first hp spec peer q r R H InSpec InP ltac:(discriminate)Slot Ready Other Good)as Apart.
destruct Good as(L&W&Wide&Live);assert(Seg:YV r(Yo r)88)by(left;auto).
destruct(YcE s hp _ _ _ _ Live L Wide _ _ Seg)as(Low&Len&Hi).
unfold Yl;eapply(Ylk s t hp q key(n2w 1)rv Ready H Max M T K V Run(Yo r)88 _ Low Len Hi(proj1(YfV _ _)Apart _ _ Seg)).
unfold YD;assert(off+8<=88)by(cbn in InOff;lia);rewrite Yq by(pose proof(w2n_lt hp);lia);lia.
Qed.
End Qb7j.
Module Qb7k.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import QfO Q5t QQ Qab Qac QT QJ Qr5 Qaz Qef Qba.
Open Scope N_scope.
Local Abbreviation body:= (Yh guestFn_get_code).
Import Qas QaD QhA Qau Qat Qa0 QZ Qa9 QaT Qb3 QbE QaQ.
Import lemmas.
Import Qb7j Qauj Qazf Q5u Qio QbO Qc2 QcH Qas QeO.
Import alignment.
Theorem YeyS {F}(s t:state 64 F)bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first rv:let base:=YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first in let owns:=Yai base packet stop in let key:=YE bs in mapped s ->FLOOKUP(globals s)(strlit "sk_buf")=Some(ValWord key) ->Yaj bs tx ->w2n key+52<=w2n arr+128 ->registered_scan_tables s bs pl rows n bo arr tx log buf cell dir floor packet(w2n stop-w2n packet)msg fence first owns ->evaluate(body,s)=(Some(panSem.Return rv),t) ->registered_scan_tables t bs pl rows n bo arr tx log buf cell dir floor packet(w2n stop-w2n packet)msg fence first owns.
Proof.
intros base owns key M Sk(Before&After)Early Inv Run.
change(w2n bs+80<=w2n key)in Before;change(w2n key+64<=w2n tx)in After.
assert(Own:owns key 64)by(left;left;apply active_key_region).
assert(Frame:forall u v:state 64 F,mapped u ->registered_scan_tables u bs pl rows n bo arr tx log buf cell dir floor packet(w2n stop-w2n packet)msg fence first owns ->memory v=memory u ->globals v=globals u ->memaddrs v=memaddrs u ->be v=be u ->registered_scan_tables v bs pl rows n bo arr tx log buf cell dir floor packet(w2n stop-w2n packet)msg fence first owns).
{ intros u v Mu T Mem G D B;apply(YeZX u v bs pl rows n bo arr tx log buf cell dir floor packet _ msg fence first owns key 52 Mu T(or_intror(conj eq_refl(conj eq_refl Early)))Before ltac:(lia)Own G D B);intros a _;now rewrite Mem. }
destruct(YeBm s t key rv M Sk ltac:(pose proof(w2n_lt tx);lia)Run)as[(Same&Dom&Byte)|(u&mid&At&K&G&D&B&Write&Mark&Final&Dom&Byte)].
- exact(Frame s t M Inv(f_equal fst Same)(f_equal snd Same)Dom Byte).
- pose proof(YeZX s u bs pl rows n bo arr tx log buf cell dir floor packet _ msg fence first owns key 52 M Inv(or_intror(conj eq_refl(conj eq_refl Early)))Before ltac:(lia)Own G D B Write)as Iu.
pose proof(path_mapped _ _ _ _ M At)as Mu.
destruct(proj1 Iu)as(h&os&fs&ws&_&_&_&_&_&_&_&_&_&Ts&_&Rows&_).
set(spec:=Build_record_table 40 52 56 8).
assert(Member:List.In spec tx_rows)by(cbn;tauto).
destruct(Ybv u tx _ _ spec Rows Member)as(xs&q&ys&Eq&Slot&Width&Str).
destruct(Ymj u mid 40 "k" tx(Yo q)key(proj1 Mu)Ts Slot K Mark)as(en&fin&r&Tab&Key&Val&Entry&Ev&Exit).
pose proof(YrY u en _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Entry Iu)as Ie.
assert(Me:mapped en)by(change(mapped(Yj en));rewrite Entry;exact Mu).
assert(Bound:Yl en tx(record_offset spec)=Word(Yo q)).
{ change(Yl(Yj en)tx 40=Word(Yo q));rewrite Entry;exact(proj2 Slot). }
assert(Query:forall a,YcI key(record_key_size spec)a ->exists b len,YdP(YbE bs pl rows n log bo arr(BuilderKeyBuffer buf)tx)tx b len/\YD b len a).
{ intros a(j&J& ->);change(j<52)in J;exists key,64;split;[apply active_key_region|].
unfold YD;rewrite(YoW key 52 j ltac:(pose proof(w2n_lt tx);lia)J).
assert(A:aligned 3 key)by(apply aligned_align);apply aligned_w2n in A;change(w2n key mod 8=0)in A.
pose proof(N.div_mod(w2n key)8 ltac:(discriminate));lia. }
pose proof(Yepo en fin bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop spec(Yo q)key(n2w 1)r Me Ie Member ltac:(cbn;tauto)Bound ltac:(change(w2n key+52<=dimword 64);pose proof(w2n_lt tx);lia)Query Tab Key Val Ev)as Done.
pose proof(YrY fin mid _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Exit Done)as End.
assert(Mid:mapped mid).
{ destruct(evaluate_invariants _ _ _ _ Mark)as(Domain&_&_&_&_&_&Code&_);split;[rewrite Code;exact(proj1 Mu)|rewrite Domain;exact(proj2 Mu)]. }
exact(Frame mid t Mid End(f_equal fst Final)(f_equal snd Final)Dom Byte).
Qed.
End Qb7k.
Module Qb7l.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import QQ Qab Qac QT QJ Qr5 Qef.
Open Scope N_scope.
Local Abbreviation body:= (Yh guestFn_get_code).
Import QaL Qas QaJ QhA Qs2 Qau Qat Qae QZ Qa9 Qaa QaT QaQ.
Import lemmas.
Import Qb7j Qauj Qas Qaa QeO.
Import alignment.
Import Qs2 Qpl QjR Qauj.
Import SourceSemantics Parameters.
Import QaL Qad Qag QES.
Theorem YeyT {F}(s t:state 64 F)hp tx key r rv:mapped s ->Yn s hp ->aligned 3 hp ->w2n hp<=w2n Yy ->FLOOKUP(globals s)(strlit "sk_buf")=Some(ValWord key) ->w2n key+52<=w2n tx ->w2n tx+72<=dimword 64 ->FLOOKUP(globals s)(strlit "ts")=Some(ValWord tx) ->Yan s tx 40(Yo r) ->Ybl s hp r -> (forall b n,YV r b n ->YU key 52 b n) ->evaluate(body,s)=(Some(panSem.Return rv),t) -> (exists top,Yn t top/\aligned 3 top/\w2n hp<=w2n top<=w2n Yy) /\ FLOOKUP(globals t)(strlit "bal_accounts")=FLOOKUP(globals s)(strlit "bal_accounts") /\ forall b n a,88<=w2n b ->24<=n ->w2n b+n<=w2n hp ->YU b n key 52 -> (forall c k,YV r c k ->YU b n c k) ->YD b n a ->memory t a=memory s a.
Proof.
intros M H Al Hi Sk Gap Fit Ts(Domain&Slot)Ready Sep Run.
destruct(YeBm s t key rv M Sk ltac:(pose proof(w2n_lt tx);lia)Run)as[(Same&Dom&Byte)|(u&mid&At&K&G&D&B&Write&Mark&Final&Dom&Byte)].
- pose proof(f_equal snd Same:globals t=globals s)as Gl;split;[exists hp;split;[unfold Yn;now rewrite Gl|auto with*]|split;[now rewrite Gl|]];intros;now rewrite(f_equal fst Same:memory t=memory s).
- pose proof(path_mapped _ _ _ _ M At)as Mu.
assert(SlotU:Yan u tx 40(Yo r)).
{ split;[now rewrite D|]. unfold Yl;rewrite Write;[exact Slot|right;rewrite Yq by(pose proof(w2n_lt tx);lia);lia]. }
destruct(Ymj u mid 40 "k" tx(Yo r)key(proj1 Mu)ltac:(now rewrite G)SlotU K Mark)as(en&fin&ret&Tab&Key&Val&Entry&Ev&Exit).
assert(Me:mapped en)by(change(mapped(Yj en));rewrite Entry;exact Mu).
assert(P:Yn en hp)by(change(Yn(Yj en)hp);rewrite Entry;change(Yn u hp);unfold Yn;now rewrite G).
pose proof(f_equal(@memory 64 F)Entry:memory en=memory u)as A.
pose proof(f_equal(@memory 64 F)Exit:memory mid=memory fin)as Z.
pose proof(f_equal fst Final:memory t=memory mid)as E.
assert(Row:Ybl en hp r).
{ destruct Ready as(L&W&Wide&Live);split;[exact L|split;[exact W|split;[exact Wide|]]].
apply(Ymt s en hp hp _ _ _(table_lanes r)_ Live(N.le_refl _)W eq_refl).
- exact(eq_trans(f_equal(@memaddrs 64 F)Entry)D).
- exact(eq_trans(f_equal(@be 64 F)Entry)B).
- intros b n a Seg Cell;rewrite A;apply Write;specialize(Sep b n Seg);unfold YD in Cell;unfold YU in Sep;lia. }
pose proof(f_equal snd Final:globals t=globals mid)as GT.
pose proof(f_equal(@globals 64 F)Exit:globals mid=globals fin)as GM.
pose proof(f_equal(@globals 64 F)Entry:globals en=globals u)as GE.
destruct(YIQ(w2n hp)en fin _ Me(ex_intro _ hp(conj P(conj(N.le_refl _)Hi)))Ev Logic.I)as(top&Pt&Span).
destruct(Y2t en fin _ Me(ex_intro _ hp(conj P Al))Ev Logic.I)as(h&Ph&Ah).
rewrite Pt in Ph;injection Ph as<-.
split;[exists top;split;[unfold Yn;now rewrite GT,GM|auto]|split].
+rewrite GT,GM;transitivity(FLOOKUP(globals en)(strlit "bal_accounts"));[exact(Yao _ _(proj1 accounts_key_preserved)(Yh guestFn_htab_set,en)(proj1 Me)ltac:(vm_compute;reflexivity)_ _ Ev)|now rewrite GE,G].
+intros b n a Low Width End Away Apart Cell;rewrite E,Z.
transitivity(memory en a);[|rewrite A;apply Write;unfold YD in Cell;unfold YU in Away;lia].
apply(Ylk en fin hp r key(n2w 1)ret Row P Hi Me Tab Key Val Ev b n a Low Width End);[|exact Cell].
apply(proj1(YfV(fun c k=>c=b/\k=n)r));[intros c k x len[-> ->]In;exact(Apart x len In)|auto].
Qed.
End Qb7l.
Module Qb7m.
Import Base Classical.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panSem.
Import QaQ Qat QCf QAW.
Import Parameters SourceSemantics.
Open Scope N_scope.
Import Qayl QeB QdO.
Definition Y6G {F}(s:state 64 F)hp dir rows R ks ns ord half parts records zones b len:=YeNX rows R(fun _ _=>False)dir ks ns ord half b len \/YeW s hp dir parts records zones b len.
End Qb7m.
Module Qb7n.
Import Base Classical.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panSem.
Import QqU QtM QsF QR8 QlC Qae Qad QaQ Qat QCf QAW QEZ.
Import Parameters SourceSemantics.
Open Scope N_scope.
Import Qb7W QeB Qld QdO QQ Qb7T QfO Qlq Qb7m QPp.
Lemma YeyU {F} X(origin s:state 64 F)hp dir rows R ks ns ord half parts records zones out:Yd6 X origin s hp rows R out ->accounts_at s hp dir(YtK rows R X)(YAc rows)ks ns ord half ->YcW s hp dir parts records zones ->forall b len,Y6G s hp dir rows R ks ns ord half parts records zones b len ->88<=w2n b/\24<=len/\w2n b+len<=w2n hp.
Proof.
intros Group AT Dir b len[[Region|Table]|Piece];[| |exact(Yon s hp dir parts records zones Dir b len Piece)].
- destruct Region as[L|[[]|(rec&r&Member&Seg)]];[exact(proj1(proj2 Group)b len L)|].
destruct(proj1(proj1(proj1 Group))rec r Member)as(_&_& (_&Ready&_) &_&Low&End).
destruct Seg as[S|(-> & ->)];[exact(YCN s hp r b len Ready S)|lia].
- destruct(YYj s hp dir _ _ ks ns ord half b len AT Table)as(ks' &ns' &ord' &pos&cap&Ly&End&Min&_&_&Seg).
pose proof(QEf.table_segments_fit s _ _ _ _ _ _ _ _ hp Ly End b len Seg)as Fit.
destruct Dir as(_&_&Floor&_);destruct Ly as((Tn&No&_) &Tk&Kn&_);destruct Seg as[(-> & ->)|[(-> & ->)|[(-> & ->)|(-> & ->)]]];lia.
Qed.
Theorem YeyV {F} X(origin s t:state 64 F)hp rows R out dir ks ns ord half parts records zones bs pl rcount n bo arr tx log buf cell floor packet bytes msg fence first owns:let keep:=Y6G s hp dir rows R ks ns ord half parts records zones in Yd6 X origin s hp rows R out ->YlM rows R records zones ->YcW s hp dir parts records zones ->sourceBase<=w2n dir ->mapped s ->accounts_at s hp dir(YtK rows R X)(YAc rows)ks ns ord half -> (exists top,Yn t top/\aligned 3 top/\w2n hp<=w2n top<=w2n Yy) ->Ycf keep s t ->memaddrs t=memaddrs s ->be t=be s ->FLOOKUP(globals t)(strlit "bal_accounts")=FLOOKUP(globals s)(strlit "bal_accounts") ->registered_scan_tables t bs pl rcount n bo arr tx log buf cell dir floor packet bytes msg fence first owns ->Yd2 t bs pl rcount n bo arr tx log buf cell dir floor packet bytes msg fence first owns(YyT X t dir out).
Proof.
intros keep Inv Private Dir Base M AT(top&H&Al&Span)Keep Dom Byte Name Tables.
assert(Done:YcW t top dir parts records zones).
{ refine(YqC s t hp top dir parts parts records zones Dir M Dom Byte H(proj1 Span)(or_introl eq_refl)Name _).
intros b len D a C;exact(Keep b len a(or_intror D)C). }
apply(Yey6 t bs pl rcount n bo arr tx log buf cell dir floor packet bytes msg fence first owns X out top parts records zones Tables Done).
refine(Yey9 X X origin s t hp top rows R out dir ks ns ord half parts records zones Inv Private(proj1(proj2 Dir))Base AT H Al Span Dom Byte Name _ _ _ _).
- intros b len a P C;exact(Keep b len a(or_introl(or_introl P))C).
- intros b len a P C;exact(Keep b len a(or_introl(or_intror P))C).
- intros b len P;destruct(proj1(proj2(proj1 Inv))b len P)as(L&W&End&Diff&Sep);split;[exact L|split;[exact W|split;[lia|exact(conj Diff Sep)]]].
- destruct AT as[(_&_&_&_&_&_&_&_&Sep)|(p&next&Sep&_)];exact Sep.
Qed.
End Qb7n.
Module Qb7o.
Import Base Classical.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panSem.
Import QqU QtM QsF Qau QaQ Qat QCf QAW.
Import Parameters SourceSemantics.
Open Scope N_scope.
Import QeB QdO Qb7m QPp QeX QE0.
Lemma YWw {F} X(origin s:state 64 F)hp dir rows R ks ns ord half parts records zones out p size:Yd6 X origin s hp rows R out ->accounts_at s hp dir(YtK rows R X)(YAc rows)ks ns ord half ->YcW s hp dir parts records zones ->X p size ->YcP parts records zones p size ->forall b len,Y6G s hp dir rows R ks ns ord half parts records zones b len ->YU b len p size.
Proof.
intros Group AT Dir Xp(Cover&Rec&Zones)b len[[Region|Table]|Piece].
- destruct(proj1(proj2(proj1 Group))p size Xp)as(_&_&_&Lists&Rows).
destruct Region as[L|[[]|(ad&r&Member&Seg)]].
+destruct(Lists b len L);unfold YU;auto.
+destruct(Rows ad r Member)as(S&A);destruct Seg as[T|(-> & ->)];[specialize(S b len T)|];unfold YU in*;tauto.
- exact(YLT s hp dir _ _ _ b len p size(Y4Q _ _ _ _ _ ks ns ord half AT) (YYj s hp dir _ _ ks ns ord half b len AT Table)(or_intror(or_introl Xp))).
- exact(YDN s hp dir parts records zones p size(proj2(proj2(proj2(proj2(proj2 Dir)))))Cover Rec Zones b len Piece).
Qed.
End Qb7o.
Module Qb7p.
Import Base Classical.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panSem.
Import QqU QtM QsF QlC Qae Qad Qau QaQ Qat QCf QAW QEZ.
Import Parameters SourceSemantics.
Open Scope N_scope.
Import Qb7W Qld QdO QQ Qb7T QfO Qlq Qb7m Qb7n.
Definition YeyW(hp top:word 64)(X Y:word 64->N->Prop):=forall b len,Y b len ->X b len \/(w2n hp<=w2n b/\88<=w2n b/\24<=len/\w2n b+len<=w2n top).
Theorem YeyX {F} X(Y:word 64->N->Prop)(origin s t:state 64 F)hp rows R out dir ks ns ord half parts records zones bs pl rcount n bo arr tx log buf cell floor packet bytes msg fence first owns:let keep:=Y6G s hp dir rows R ks ns ord half parts records zones in Yd6 X origin s hp rows R out ->YlM rows R records zones ->YcW s hp dir parts records zones ->sourceBase<=w2n dir ->mapped s ->accounts_at s hp dir(YtK rows R X)(YAc rows)ks ns ord half -> (exists top,Yn t top/\aligned 3 top/\w2n hp<=w2n top<=w2n Yy) ->Ycf keep s t ->memaddrs t=memaddrs s ->be t=be s ->FLOOKUP(globals t)(strlit "bal_accounts")=FLOOKUP(globals s)(strlit "bal_accounts") ->registered_scan_tables t bs pl rcount n bo arr tx log buf cell dir floor packet bytes msg fence first owns -> (forall top,Yn t top ->YeyW hp top X Y) ->Yd2 t bs pl rcount n bo arr tx log buf cell dir floor packet bytes msg fence first owns(YyT Y t dir out).
Proof.
intros keep Inv Private Dir Base M AT(top&H&Al&Span)Keep Dom Byte Name Tables Ext.
assert(Growth:forall b len,Y b len ->88<=w2n b/\24<=len/\w2n b+len<=w2n top/\(X b len \/w2n hp<=w2n b)).
{ intros b len S;destruct(Ext top H b len S)as[Old|(Fresh&L&W&E)];[|exact(conj L(conj W(conj E(or_intror Fresh))))].
destruct(proj1(proj2(proj1 Inv))b len Old)as(L&W&E&_);split;[exact L|split;[exact W|split;[lia|now left]]]. }
assert(Done:YcW t top dir parts records zones).
{ refine(YqC s t hp top dir parts parts records zones Dir M Dom Byte H(proj1 Span)(or_introl eq_refl)Name _).
intros b len D a C;exact(Keep b len a(or_intror D)C). }
apply(Yey6 t bs pl rcount n bo arr tx log buf cell dir floor packet bytes msg fence first owns Y out top parts records zones Tables Done).
refine(Yey9 X Y origin s t hp top rows R out dir ks ns ord half parts records zones Inv Private(proj1(proj2 Dir))Base AT H Al Span Dom Byte Name _ _ _ _).
- intros b len a P C;exact(Keep b len a(or_introl(or_introl P))C).
- intros b len a P C;exact(Keep b len a(or_introl(or_intror P))C).
- intros b len P;destruct(Growth b len P)as(L&W&End&Case);split;[exact L|split;[exact W|split;[exact End|]]];destruct Case as[Old|Fresh];cycle 1.
+split.
*intros c k Slice;pose proof(YeyU X origin s hp dir rows R ks ns ord half parts records zones out Inv AT Dir c k(or_introl(or_introl(or_introl Slice))));unfold YU;lia.
*intros rec r Row;split.
-- intros c k Seg;assert(V:YtK rows R(fun _ _=>False)c k)by(right;right;exists rec,r;auto).
pose proof(YeyU X origin s hp dir rows R ks ns ord half parts records zones out Inv AT Dir c k(or_introl(or_introl V)));unfold YU;lia.
-- assert(V:YtK rows R(fun _ _=>False)rec 24)by(right;right;exists rec,r;auto).
pose proof(YeyU X origin s hp dir rows R ks ns ord half parts records zones out Inv AT Dir rec 24(or_introl(or_introl V)));unfold YU;lia.
+exact(proj2(proj2(proj2(proj1(proj2(proj1 Inv))b len Old)))).
- apply YeM9;intros b len[Slice|[Yb|Row]]c k Seg;pose proof(YeM4 s hp dir _ _ ks ns ord half Base AT c k Seg)as(L&W&E&Sep).
+exact(Sep b len(or_introl Slice)).
+destruct(Growth b len Yb)as(_&_&_& [Old|New]);[exact(Sep b len(or_intror(or_introl Old)))|unfold YU;lia].
+exact(Sep b len(or_intror(or_intror Row))).
Qed.
End Qb7p.
Module Qb7q.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import QQ Qab Qac QT QJ Qr5 Qef.
Open Scope N_scope.
Local Abbreviation body:= (Yh guestFn_get_code).
Import QaL Qas QhA Qau Qat QcF Qae QZ Qa9 Qaa QaT QaQ.
Import lemmas.
Import Qb7j Qauj QcH Qas Qaa QeO.
Import alignment.
Import Qauj.
Import SourceSemantics Parameters.
Import QaL Qad Qb6I QcF QcC QauU Qa9.
Theorem YeyY {F}(s t:state 64 F)hp top tx key r q rv owns:mapped s ->Yn s hp ->aligned 3 hp ->w2n hp<=w2n Yy ->FLOOKUP(globals s)(strlit "sk_buf")=Some(ValWord key) ->w2n key+52<=w2n tx ->w2n tx+72<=dimword 64 ->FLOOKUP(globals s)(strlit "ts")=Some(ValWord tx) ->Yan s tx 40(Yo r) ->YaB s hp r ->YaB t top q ->Yo q=Yo r ->Yau owns r ->(forall b n,owns b n ->88<=w2n b/\24<=n/\w2n b+n<=w2n hp) -> (forall a,YcI key(Yaw r)a ->exists b n,owns b n/\YD b n a) ->w2n key+Yaw r<=dimword 64 ->(forall b n,YV r b n ->YU key 52 b n) ->evaluate(body,s)=(Some(panSem.Return rv),t) ->q=r \/w2n hp<=w2n(array_keys(table_arrays_at q)).
Proof.
intros M H Al Hi Sk Gap Fit Ts(Domain&Slot)Ready FinalReady Same Away Bounds Query KeyFit Sep Run.
destruct(YeBm s t key rv M Sk ltac:(pose proof(w2n_lt tx);lia)Run)as[(Data&Dom&Byte)|(u&mid&At&K&G&D&B&Write&Mark&Final&Dom&Byte)].
- left;apply(Yba s top hp q r);[|exact(YaQ _ _ _ Ready)|exact Same].
apply YaQ;exact(Yeuz t s(eq_sym(f_equal fst Data))(eq_sym Dom)(eq_sym Byte)top q FinalReady).
- pose proof(path_mapped _ _ _ _ M At)as Mu.
assert(SlotU:Yan u tx 40(Yo r)).
{ split;[now rewrite D|]. unfold Yl;rewrite Write;[exact Slot|right;rewrite Yq by(pose proof(w2n_lt tx);lia);lia]. }
destruct(Ymj u mid 40 "k" tx(Yo r)key(proj1 Mu)ltac:(now rewrite G)SlotU K Mark)as(en&fin&ret&Tab&Key&Val&Entry&Ev&Exit).
assert(Me:mapped en)by(change(mapped(Yj en));rewrite Entry;exact Mu).
assert(P:Yn en hp)by(change(Yn(Yj en)hp);rewrite Entry;change(Yn u hp);unfold Yn;now rewrite G).
pose proof(f_equal(@memory 64 F)Entry:memory en=memory u)as A.
assert(R:YaB en hp r).
{ destruct Ready as(Base&W&Wide&Live);split;[exact Base|split;[exact W|split;[exact Wide|]]].
apply(Ygu s en hp hp _ _ _(table_lanes r)_ Live(N.le_refl _)W eq_refl).
- exact(eq_trans(f_equal(@memaddrs 64 F)Entry)D).
- exact(eq_trans(f_equal(@be 64 F)Entry)B).
- intros b n a Seg Cell;rewrite A;apply Write;specialize(Sep b n Seg);unfold YD in Cell;unfold YU in Sep;lia. }
assert(Q:YaB fin top q).
{ change(YaB(Yj fin)top q);rewrite<-Exit;change(YaB mid top q).
exact(Yeuz t mid(eq_sym(f_equal fst Final))(eq_sym Dom)(eq_sym Byte)top q FinalReady). }
exact(YeA6 en fin hp top r q owns key(n2w 1)ret R Q Same Away Bounds Query KeyFit P Al Hi Me Tab Key Val Ev).
Qed.
End Qb7q.
Module Qb7r.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import QQ Qab QT QJ Qr5 Qaz Qef Qba.
Open Scope N_scope.
Local Abbreviation body:= (Yh guestFn_get_code).
Import Qas QaD QaJ QhA Qau Qat Qa0 Qae QZ Qa9 QaT Qb3 QbE QaQ.
Import lemmas.
Import Qb7j Qio Qas.
Import alignment.
Import SourceSemantics Parameters.
Import Qb7k Qb7l Qb7n Qb7o Qlq QEZ QsF Qb7p.
Theorem YeyZ {F}(s t:state 64 F)bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first rv(X Y:word 64->N->Prop)out:let owns:=Yai(YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop in let key:=YE bs in mapped s ->FLOOKUP(globals s)(strlit "sk_buf")=Some(ValWord key) ->Yaj bs tx ->w2n key+52<=w2n arr+128 ->X key 52 ->(forall hp r,Yn s hp ->Ybl s hp r ->Yl s tx 40=Word(Yo r) ->forall b len,YV r b len ->X b len) ->Yd2 s bs pl rows n bo arr tx log buf cell dir floor packet(w2n stop-w2n packet)msg fence first owns(YyT X s dir out) ->evaluate(body,s)=(Some(panSem.Return rv),t) -> (forall hp top,Yn s hp ->Yn t top ->YeyW hp top X Y) ->Yd2 t bs pl rows n bo arr tx log buf cell dir floor packet(w2n stop-w2n packet)msg fence first owns(YyT Y t dir out).
Proof.
intros owns key M Sk Order Early Xkey Cover Initial Run Ext.
pose proof(YdV s _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Initial)as Plain.
pose proof(YeyS s t bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first rv M Sk Order Early Plain Run)as Next.
destruct Initial as(Runtime&hp&parts&records&zones&old&fresh&ix&H&Dir&B&T&G&Strong&Sep&Name&Width&Start&Ready&IXapart&Scratch&SI&Floor&Limit&Regions& (Heat&origin&registry&R&Group&Accounts&Private) &IX).
destruct Runtime as(h&os&fs&ws&Ptr&A&L&BT&TF&_&_&_&_&Ts&_).
assert(h=hp)by(unfold Yn in Ptr,H;rewrite H in Ptr;now injection Ptr);subst h.
destruct Order as(Before&After);change(w2n key+64<=w2n tx)in After.
set(spec:=Build_record_table 40 52 56 8).
assert(Member:List.In spec tx_rows)by(cbn;tauto).
destruct(Ybv s tx _ _ spec T Member)as(xs&q&ys&Eq&Slot&W&Str).
assert(InQ:List.In q(old++fresh))by(apply in_or_app;right;rewrite Eq;apply in_or_app;right;now left).
destruct(proj1 G q InQ)as(Row&Apart).
assert(Safe:forall p size,YV q p size ->YU key 52 p size).
{ intros p size S;pose proof(Apart key 64 p size ltac:(apply Qio.active_key_region)S)as Ap.
unfold YU in*;lia. }
destruct(YeyT s t hp tx key q rv M H A L Sk ltac:(lia)ltac:(pose proof(w2n_lt fence);lia)Ts Slot Row Safe Run)as(Top&KeptName&Keep).
destruct(evaluate_invariants _ _ _ _ Run)as(Dom&_&Byte&_).
destruct Accounts as(_&Base&AC);destruct(YGp s hp dir _ _ AC)as(ks&ns&ord&half&AT).
refine(YeyX X Y origin s t hp registry R out dir ks ns ord half parts records zones bs pl rows n bo arr tx log buf cell floor packet _ msg fence first owns Group Private Dir Base M AT Top _ Dom Byte KeptName Next(fun top T=>Ext hp top H T)).
intros p len a Phys Cell;destruct(YeyU X origin s hp dir registry R ks ns ord half parts records zones out Group AT Dir p len Phys)as(Low&Width' &End).
apply(Keep p len a Low Width' End);[| |exact Cell].
- destruct Regions as(_&_&_&_&KeyPart);exact(YWw X origin s hp dir registry R ks ns ord half parts records zones out key 52 Group AT Dir Xkey KeyPart p len Phys).
- intros c k S;exact(YWw X origin s hp dir registry R ks ns ord half parts records zones out c k Group AT Dir(Cover hp q H Row(proj2 Slot)c k S)(Sep q InQ c k S)p len Phys).
Qed.
End Qb7r.
Module Qb7s.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import QQ Qab QT QJ Qr5 Qaz Qef Qba.
Open Scope N_scope.
Local Abbreviation body:= (Yh guestFn_get_code).
Import Qas QaD QaJ QhA Qau Qat Qa0 QcF Qae QZ Qa9 Qaa QaT Qb3 QbE QaQ.
Import lemmas.
Import Qb7j Qio QbO Qc2 QcH Qas Qaa.
Import alignment.
Import SourceSemantics Parameters.
Import Qb7k Qb7l Qlq QEZ Qb7p QdQ Qb7q QcF Qa9 QcC Qb7r.
Definition Ygb {F}(s t:state 64 F)(X:word 64->N->Prop)b len:=X b len \/(88<=w2n b/\24<=len/\(forall hp,Yn s hp ->w2n hp<=w2n b) /\forall top,Yn t top ->w2n b+len<=w2n top).
Lemma Yeya {F}(s t:state 64 F)hp top X:Yn s hp ->Yn t top ->YeyW hp top X(Ygb s t X).
Proof. intros H T b len[Old|(L&W&From&End)];[now left|right;exact(conj(From hp H)(conj L(conj W(End top T))))]. Qed.
Lemma Yeyb {F}(s t:state 64 F)hp top X r q:Yn s hp ->Yn t top ->YaB t top q ->Yo q=Yo r -> (q=r \/w2n hp<=w2n(array_keys(table_arrays_at q))) ->(forall b len,YV r b len ->X b len) ->forall b len,YV q b len ->Ygb s t X b len.
Proof.
intros H T(Base&W&Wide&Live)Addr[->|Low]Cover b len Seg;[left;now apply Cover|].
pose proof(Yh1 _ _ _ _ _ _ Live Base Wide b len Seg)as(Lb&Min&End).
destruct Live as(Min' &Ak&An&Ao&E&Shape).
assert(L:exists pos,YdN t(Yo q)(array_keys(table_arrays_at q))(array_nodes(table_arrays_at q))(array_order(table_arrays_at q))pos(Yaw q)(table_stride q)(Yde(table_arrays_at q))).
{ destruct Shape as[(Lay&_)|(p&n& ((Lay&_) &_) &_)];eauto. }
destruct L as(pos& (F0&N0&O0) &K0&K1&_).
assert(Header:b=Yo q/\len=88 \/w2n hp<=w2n b).
{ destruct Seg as[(-> & ->)|[(-> & ->)|[(-> & ->)|(-> & ->)]]];[left;auto|right;lia|right;lia|right;lia]. }
destruct Header as[(-> & ->)|Fresh];[left;apply Cover;left;auto|right].
split;[exact Lb|split;[exact Min|split]];intros p P;unfold Yn in H,T,P;[rewrite H in P|rewrite T in P];injection P as<-;assumption.
Qed.
Theorem Yeyc {F}(s t:state 64 F)bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first rv(X:word 64->N->Prop)out:let owns:=Yai(YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop in let key:=YE bs in let Y:=Ygb s t X in mapped s ->FLOOKUP(globals s)(strlit "sk_buf")=Some(ValWord key) ->Yaj bs tx ->w2n key+52<=w2n arr+128 ->X key 52 ->(forall hp r,Yn s hp ->Ybl s hp r ->Yl s tx 40=Word(Yo r) ->forall b len,YV r b len ->X b len) ->Yd2 s bs pl rows n bo arr tx log buf cell dir floor packet(w2n stop-w2n packet)msg fence first owns(YyT X s dir out) ->evaluate(body,s)=(Some(panSem.Return rv),t) ->Yd2 t bs pl rows n bo arr tx log buf cell dir floor packet(w2n stop-w2n packet)msg fence first owns(YyT Y t dir out) /\ forall top q,Yn t top ->Ybl t top q ->Yl t tx 40=Word(Yo q) ->forall b len,YV q b len ->Y b len.
Proof.
intros owns key Y M Sk Order Early Xkey Cover Initial Run.
pose proof(YeyZ s t bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first rv X Y out M Sk Order Early Xkey Cover Initial Run(fun hp top=>Yeya s t hp top X))as Next.
split;[exact Next|].
destruct Initial as(Runtime&hp&parts&records&zones&old&fresh&ix&H&Dir&B&T&G&Strong&Sep&Rest).
destruct Next as(RuntimeT&h&ps&rs&zs&os&fs&index&PH&Dt&Bt&Tt&Gt&StrongT&RestT).
set(spec:=Build_record_table 40 52 56 8);assert(Member:List.In spec tx_rows)by(cbn;tauto).
destruct(Ybv s tx _ _ spec T Member)as(xs&r&ys&Eq&Slot&W&Str).
destruct(Ybv t tx _ _ spec Tt Member)as(xst&final&yst&Eqt&SlotT&Wt&Strt).
assert(InR:List.In r(old++fresh))by(apply in_or_app;right;rewrite Eq;apply in_elt).
assert(InT:List.In final(os++fs))by(apply in_or_app;right;rewrite Eqt;apply in_elt).
assert(R:YaB s hp r)by(apply Strong;[exact InR|right;exists 40;split;[cbn;tauto|exact(proj2 Slot)]]).
assert(Rt:YaB t h final)by(apply StrongT;[exact InT|right;exists 40;split;[cbn;tauto|exact(proj2 SlotT)]]).
destruct Runtime as(heap&old0&fresh0&warm&Ptr&A&Max&BL&TL&MF&Fst&Limit&Bs&Ts&Bl&Tr&Warm&Gr&ND&Bounds).
unfold Yn in Ptr,H;rewrite H in Ptr;injection Ptr as<-.
assert(Row:=YaQ s hp r R).
pose proof(proj2(proj1 G r InR))as Apart.
assert(Safe:forall p size,YV r p size ->YU key 52 p size).
{ intros p size S;pose proof(Apart key 64 p size ltac:(apply Qio.active_key_region)S)as Ap.
unfold YU in*;lia. }
destruct Order as(Before&After);change(w2n key+64<=w2n tx)in After.
assert(Fit:w2n tx+72<=dimword 64)by(pose proof(w2n_lt fence);lia).
destruct(YeyT s t hp tx key r rv M H A Max Sk ltac:(lia)Fit Ts Slot Row Safe Run)as(_&_&Keep).
assert(WordFrame:Yl t tx 40=Yl s tx 40).
{ unfold Yl;apply(Keep tx 72).
- pose proof(Bounds tx 72(or_introl(or_introl(or_intror(conj eq_refl eq_refl)))));lia.
- lia.
- lia.
- unfold YU;lia.
- intros p len Seg;exact(Apart tx 72 p len(or_intror(conj eq_refl eq_refl))Seg).
- unfold YD;rewrite Yq by lia;lia. }
assert(Adr:Yo final=Yo r)by(pose proof(proj2 Slot)as S0;pose proof(proj2 SlotT)as S1;change(Yl s tx 40=Word(Yo r))in S0;change(Yl t tx 40=Word(Yo final))in S1;congruence).
set(regular:=YdP(YbE bs pl rows n log bo arr(BuilderKeyBuffer buf)tx)tx).
assert(Query:forall a,YcI key(Yaw r)a ->exists b n,regular b n/\YD b n a).
{ intros a(j&J& ->);change(Yaw r=52)in W;rewrite W in J;exists key,64;split;[apply Qio.active_key_region|].
unfold YD;rewrite(YoW key 52 j ltac:(lia)J).
assert(Al:aligned 3 key)by(apply aligned_align);apply aligned_w2n in Al;change(w2n key mod 8=0)in Al.
pose proof(N.div_mod(w2n key)8 ltac:(discriminate));lia. }
assert(KeyFit:w2n key+Yaw r<=dimword 64)by(change(Yaw r=52)in W;rewrite W;lia).
pose proof(YeyY s t hp h tx key r final rv regular M H A Max Sk ltac:(lia)Fit Ts Slot R Rt Adr Apart(fun b len O=>Bounds b len(or_introl(or_introl O)))Query KeyFit Safe Run)as Origin.
intros top q Qt QR QS.
assert(Id:q=final)by(apply(Yba t top h q final QR(YaQ t h final Rt));pose proof(proj2 SlotT)as Fd;change(Yl t tx 40=Word(Yo final))in Fd;congruence).
subst q;exact(Yeyb s t hp h X r final H PH Rt Adr Origin(Cover hp r H Row(proj2 Slot))).
Qed.
End Qb7s.
Module Qb7t.
Import Base Classical.
Import words.
Import panSem.
Import Qae QaQ Qau QH0 QaJ Qbh Qa9 Qat.
Open Scope N_scope.
Definition Yeyd {F}(s:state 64 F)(dir buf packet b:word 64)(n:N):=88<=w2n b/\24<=n/\(forall hp,Yn s hp ->w2n b+n<=w2n hp) /\ YU b n packet 96/\(w2n b+n<=w2n dir \/w2n buf<=w2n b).
Lemma Yeye {F}(s:state 64 F)hp dir buf packet r b n:Yn s hp ->Ybl s hp r ->w2n buf<=w2n(Yo r) ->YV r b n ->YU b n packet 96 ->Yeyd s dir buf packet b n.
Proof.
intros H Ready Low Piece Away;pose proof(Ymk s hp r b n Ready Piece)as Floor.
destruct Ready as(Base&Width&Wide&Live);pose proof(YcE s hp _ _ _ _ Live Base Wide b n Piece)as(L&Size&End).
assert(High:w2n buf<=w2n b)by lia;unfold Yeyd;refine(conj L(conj Size(conj _(conj Away(or_intror High))))).
intros top P;unfold Yn in H,P;rewrite H in P;injection P as<-;exact End.
Qed.
Lemma Yeyf {F}(s:state 64 F)dir buf packet floor scratch:112<=floor ->floor<=w2n dir ->floor<=w2n packet ->88<=w2n scratch ->w2n scratch+52<=floor ->88<=w2n buf ->w2n buf+64<=w2n packet -> (forall hp,Yn s hp ->w2n packet<=w2n hp) ->let X:=Yeyd s dir buf packet in X(n2w 88)(floor-88) /\X scratch 52/\X buf 64.
Proof.
intros Low Dir End Slo Shi Blo Bhi Fits X.
assert(Before:forall b n,88<=w2n b ->24<=n ->w2n b+n<=w2n packet -> (w2n b+n<=w2n dir \/w2n buf<=w2n b) ->X b n).
{ intros b n L Size Bound Side;refine(conj L(conj Size(conj _(conj(or_introl Bound)Side)))).
intros hp H;specialize(Fits hp H);lia. }
split;[|split];apply Before;change(w2n(n2w 88:word 64))with 88;try lia;try(left;lia);right;lia.
Qed.
End Qb7t.
Module Qb7u.
Import Base Classical.
Import words alignment.
Import finite_map.
Import panSem.
Import Qayo Qaym QEZ Qlq QfO QdO QAW QaQ Qau QCe QPp QE0 QsF Qae Qat QrT QqU.
Open Scope N_scope.
Definition Yeyg {F}(s:state 64 F)hp dir b n:=exists P vals,YTJ s hp dir P vals/\Yyy P b n.
Theorem Yeyh {F}(s:state 64 F)prior(X:word 64->N->Prop)buf lo slabfloor packet bs pl rows count bo arr tx log cell dir floor msg fence first owns bytes:96<=bytes ->registered_scan_tables s bs pl rows count bo arr tx log buf cell dir floor packet bytes msg fence first owns ->YeNb prior buf lo slabfloor s ->88<=w2n packet ->w2n slabfloor<=w2n packet -> (forall hp,Yn s hp ->w2n packet+96<=w2n hp) -> (forall hp,Yn s hp ->forall b n,X b n ->88<=w2n b/\24<=n/\w2n b+n<=w2n hp/\YU b n packet 96/\ ((w2n b+n<=w2n lo \/w2n slabfloor<=w2n b) \/Yeyg s hp dir b n)) ->Yd2 s bs pl rows count bo arr tx log buf cell dir floor packet bytes msg fence first owns(YyT X s dir packet).
Proof.
intros Width(Runtime&hp&parts&records&zones&old&fresh&index&A&B&C&D&E&F1&G&H1&I&J&K&L&M&N1&O&P&Q&Heat&IX).
intros(heap&acc&ks&ns&ord&half&ix&H&Al&FH&Lim&XB&GA&Base&AT&ASpan&GI&W&Ready&ISpan&Sep)Low Next Room Cover.
assert(Inv:Yd6 X s s heap Y25(YeNY packet)packet).
{ apply(YeNa X s heap packet H Al Lim Low(Room heap H)).
intros b n Xb;destruct(Cover heap H b n Xb)as(LowB&Wide&EndB&Disj&_);auto. }
assert(Same:hp=heap)by(unfold Yn in A,H;rewrite H in A;now injection A). subst hp.
pose proof(proj1(proj2 B))as Dir.
assert(DA:dir=acc)by(rewrite GA in Dir;now injection Dir). subst dir.
split;[exact Runtime|exists heap,parts,records,zones,old,fresh,index].
do 17(split;[assumption|]). split;[split;[exact Heat|]|exact IX].
exists s,Y25,(YeNY packet);split;[exact Inv|split].
- split;[exact GA|split;[exact Base|]].
apply(Y4Q _ _ _ _ _ ks ns ord half).
apply(Y9j s s heap heap acc _ _ _ _ ks ns ord half AT(N.le_refl _)eq_refl eq_refl);[intros;reflexivity| |intros v V;exact V].
apply YeM9;intros b n Owned c k Seg;destruct(ASpan c k Seg)as(LeftBound&U).
destruct Owned as[(-> & ->)|[Xb|(rec&r& [] &_)]].
+unfold YU;lia.
+destruct(Cover heap H b n Xb)as(_&_&_&_& [[Old|New]|Physical]);try(unfold YU;lia).
destruct Physical as(P0&vals&Account&base&size&Part&LB&UB).
pose proof(YLT s heap acc P0 vals _ c k base size Account(YYj s heap acc _ _ ks ns ord half c k AT Seg)Part)as Away;unfold YU in*;lia.
- intros c k[(-> & ->)|(p&r& [] &_)].
destruct Heat as((_&RA&ZA) &Warm).
split.
+intros ad R. specialize(RA ad R). unfold YU in*;lia.
+intros b len(ad&j&R&Z). specialize(ZA ad j b len R Z). unfold YU in*;lia.
Qed.
End Qb7u.
Module Qb7v.
Import Base Classical.
Import words.
Import panSem.
Import Qb7u Qb7t Qayo QfO Qlq QEZ QdO QaJ Qbh QaT Qa0 QbE QcF Qae QaQ Qau Qa9 Qat QZ QCz.
Open Scope N_scope.
Definition YSQ {F}(s:state 64 F)dir buf packet b len:=Yeyd s dir buf packet b len \/ (88<=w2n b/\24<=len/\YU b len packet 96/\ forall hp,Yn s hp ->w2n b+len<=w2n hp/\Yeyg s hp dir b len).
Lemma Yeyi {F}(s:state 64 F)prior buf dir packet bs pl rows count bo arr tx log cell floor msg fence first owns bytes:96<=bytes ->registered_scan_tables s bs pl rows count bo arr tx log buf cell dir floor packet bytes msg fence first owns ->YeNb prior buf dir buf s ->88<=w2n packet ->w2n buf<=w2n packet ->(forall hp,Yn s hp ->w2n packet+96<=w2n hp) ->Yd2 s bs pl rows count bo arr tx log buf cell dir floor packet bytes msg fence first owns(YyT(YSQ s dir buf packet)s dir packet).
Proof.
intros W T S L G Fit;apply(Yeyh s prior _ buf dir buf packet bs pl rows count bo arr tx log cell dir floor msg fence first owns bytes W T S L G Fit).
intros hp H b n[(Base&Size&End&Apart&Slab)|(Base&Size&Apart&Ready)].
- exact(conj Base(conj Size(conj(End hp H)(conj Apart(or_introl Slab))))).
- destruct(Ready hp H)as(End&P);exact(conj Base(conj Size(conj End(conj Apart(or_intror P))))).
Qed.
Import finite_map.
Import Qbm Qb5 QcC.
Theorem Yeyj {F}(s:state 64 F)bs pl rows count bo arr tx log buf cell dir floor packet bytes msg fence first owns hp row spec(block:bool):registered_scan_tables s bs pl rows count bo arr tx log buf cell dir floor packet bytes msg fence first owns ->owns packet bytes ->96<=bytes ->List.In spec(if block then block_rows++[YaL]else tx_rows) ->Yn s hp ->Ybl s hp row ->Yl s(if block then bs else tx)(record_offset spec)=Word(Yo row) ->forall b len,YV row b len ->YSQ s dir buf packet b len.
Proof.
intros(Runtime&h&parts&records&zones&old&fresh&ix&H&Directory&B&T&Group&Strong&Sep&Rest)P Width Member Hp Ready Field b len Piece.
assert(Find:exists q,List.In q(old++fresh) /\Yl s(if block then bs else tx)(record_offset spec)=Word(Yo q)).
{ destruct block;cbn in Member|- *;[destruct(Ybv s bs _ _ spec B Member)as(xs&q&ys&Eq&Slot&W&Str);exists q;split;[apply in_or_app;left;rewrite Eq;apply in_elt|exact(proj2 Slot)]|destruct(Ybv s tx _ _ spec T Member)as(xs&q&ys&Eq&Slot&W&Str);exists q;split;[apply in_or_app;right;rewrite Eq;apply in_elt|exact(proj2 Slot)]]. }
destruct Find as(q&InQ&Fd).
assert(Q:row=q)by(apply(Yba s hp h row q Ready(proj1(proj1 Group q InQ)));congruence).
subst q;destruct(Sep row InQ b len Piece)as(Cover&_).
destruct Runtime as(heap&old0&fresh0&warm&Ptr&A&Max&BL&TL&MF&Fst&Limit&Bs&Ts&Bl&Tr&Warm&Gr&ND&Bounds).
assert(Find:exists q,List.In q(old0++fresh0) /\Yl s(if block then bs else tx)(record_offset spec)=Word(Yo q)).
{ destruct block;cbn in Member|- *;[destruct(Ybv s bs _ _ spec Bl Member)as(xs&q&ys&Eq&Slot&W&Str);exists q;split;[apply in_or_app;left;rewrite Eq;apply in_elt|exact(proj2 Slot)]|destruct(Ybv s tx _ _ spec Tr Member)as(xs&q&ys&Eq&Slot&W&Str);exists q;split;[apply in_or_app;right;rewrite Eq;apply in_elt|exact(proj2 Slot)]]. }
destruct Find as(q&I0&Field0);assert(I:List.In q((old0++fresh0)++warm))by(apply in_or_app;now left).
destruct(proj1 Gr q I)as(Rq&Aq).
assert(Q:row=q)by(apply(Yba s hp heap row q Ready Rq);congruence).
subst q;specialize(Aq packet bytes b len P Piece).
destruct Ready as(Base&Width0&Wide&Live);destruct(YcE s hp _ _ _ _ Live Base Wide b len Piece)as(L&Size&End).
right;refine(conj L(conj Size(conj _ _)));[unfold YU in*;lia|].
intros top At;unfold Yn in At,H,Hp;rewrite Hp in At,H;injection At as<-;injection H as<-.
split;[exact End|]. destruct Directory as(_&_&_&_&Index&_).
exists parts,(Ye3k s parts(fun _ ad=>records ad));exact(conj Index Cover).
Qed.
Theorem Yeyk {F}(s:state 64 F)bs pl rows count bo arr tx log buf cell dir floor packet bytes msg fence first owns hp row spec:registered_scan_tables s bs pl rows count bo arr tx log buf cell dir floor packet bytes msg fence first owns ->owns packet bytes ->96<=bytes ->List.In spec tx_rows ->Yn s hp ->Ybl s hp row ->Yl s tx(record_offset spec)=Word(Yo row) ->forall b len,YV row b len ->YSQ s dir buf packet b len.
Proof. exact(Yeyj s bs pl rows count bo arr tx log buf cell dir floor packet bytes msg fence first owns hp row spec false). Qed.
Theorem Yeyl {F}(s:state 64 F)bs pl rows count bo arr tx log buf cell dir floor packet bytes msg fence first owns hp row:registered_scan_tables s bs pl rows count bo arr tx log buf cell dir floor packet bytes msg fence first owns ->96<=bytes ->Yn s hp ->Ybl s hp row ->FLOOKUP(globals s)(Yag false)=Some(ValWord(Yo row)) ->forall b len,YV row b len ->YSQ s dir buf packet b len.
Proof.
intros(_&h&parts&records&zones&old&fresh&ix&H&Directory&B&T&Group&Strong&Sep&Name&Width&Start&Ready&Apart&Scratch&SI&Floor&Limit&Regions&Heat&IX)Wide Hp R Field b len Piece.
pose proof(YaQ s h ix Ready)as Ri.
assert(E:row=ix)by(apply(Yba s hp h row ix R Ri);rewrite Field in Name;now injection Name).
subst ix;destruct(SI b len Piece)as(Cover&_);pose proof(IX b len Piece)as Away.
destruct R as(Base&W&Stride&Live);destruct(YcE s hp _ _ _ _ Live Base Stride b len Piece)as(L&Size&End).
right;refine(conj L(conj Size(conj _ _)));[unfold YU in*;lia|].
intros top At;unfold Yn in At,H,Hp;rewrite Hp in At,H;injection At as<-;injection H as<-.
split;[exact End|]. destruct Directory as(_&_&_&_&Index&_).
exists parts,(Ye3k s parts(fun _ ad=>records ad));exact(conj Index Cover).
Qed.
End Qb7v.
Module Qb7w.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import lemmas.
Import Parameters.
Import alignment.
Import Qae Qat QaQ QbU Qcv QG QQ QT QN QJ Qab QU QdO QavI Qef.
Open Scope N_scope.
Import Qa0 Qas QaJ QZ Q7I QOQ QeN QaD QfO Qlq QEZ QaT QbE Qpl Qb7i Qaz.
Definition Yeym {F}(s:state 64 F)bs tx(X:word 64->N->Prop):=X(YE bs)52/\forall hp r,Yn s hp ->Ybl s hp r ->Yl s tx 40=Word(Yo r) ->forall b len,YV r b len ->X b len.
Lemma Yeyn {F}(s t:state 64 F)bs tx X:Yj t=Yj s ->Yeym s bs tx X ->Yeym t bs tx X.
Proof.
intros Frame[K Old];split;[exact K|];intros hp r H R S.
apply(Old hp r);[change(Yn(Yj t)hp)in H;rewrite Frame in H;exact H|destruct R as(B&W&Wide&Content);refine(conj B(conj W(conj Wide _)));apply(Ymt t s hp hp _ _ _(table_lanes r)_ Content(N.le_refl _)W eq_refl(f_equal(@memaddrs 64 F)(eq_sym Frame)) (f_equal(@be 64 F)(eq_sym Frame)));intros;exact(f_equal(fun z=>memory z _)(eq_sym Frame))|change(Yl(Yj t)tx 40=Word(Yo r))in S;rewrite Frame in S;exact S].
Qed.
Theorem Yeyo {F}(start en b x u z:state 64 F)bs pl rows n bo arr tx log buf cell dir msg fence first floor owns packet bytes f(vs:list(panSem.v 64))cmd ls rt rv X:mapped start ->base_addr start=n2w sourceBase ->reached QG.entry_call start YaY en ->List.In(f,cmd)Yqi ->lookup_code Yi f vs=Some(cmd,(ls,rt)) ->reached YaY en Ybb b ->reached Ybb b YbX x ->reached YbX x cmd u ->evaluate(cmd,u)=(Some(panSem.Return rv),z) ->sourceBase<=w2n msg ->registered_scan_tables u bs pl rows n bo arr tx log buf cell dir floor packet bytes msg fence first owns ->Yak x bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first -> (forall aw,Ya x(strlit "aw")aw ->Yl x tx 16=Word aw) ->YnD x u tx ->Yeym u bs tx X ->Yeym z bs tx X.
Proof.
intros M Base Root Target Look Build Scan At Run Low Tables Rx Capture Retained(K&Cover).
split;[exact K|]. intros top q Pt Q SlotT b0 len Piece.
pose proof Tables as(_&hp&parts&records&zones&old&fresh&ix&H&Dir&B&T&G&Rest).
set(spec:=Build_record_table 40 52 56 8);assert(Member:List.In spec tx_rows)by(cbn;tauto).
destruct(Ybv u tx _ _ spec T Member)as(xs&row&ys&Eq&Bind&W&Str).
assert(InR:List.In row(old++fresh))by(apply in_or_app;right;rewrite Eq;apply in_elt).
pose proof(proj1(proj1 G row InR))as R.
pose proof(proj2 Bind)as Slot;change(Yl u tx 40=Word(Yo row))in Slot.
pose proof(YeyQ start en b x u z bs pl rows n bo arr tx log buf cell dir msg fence first floor owns packet bytes f vs cmd ls rt rv M Base Root Target Look Build Scan At Run Low Tables Rx Capture Retained spec Member hp row H R Slot top q Pt Q SlotT)as E.
subst q;exact(Cover hp row H R Slot b0 len Piece).
Qed.
Import Qb7s Qb3 Qba.
Lemma Yeyp {F}(s t:state 64 F)bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first rv X out:let owns:=Yai(YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop in mapped s ->FLOOKUP(globals s)(strlit "sk_buf")=Some(ValWord(YE bs)) ->Yaj bs tx ->w2n(YE bs)+52<=w2n arr+128 ->Yeym s bs tx X ->Yd2 s bs pl rows n bo arr tx log buf cell dir floor packet(w2n stop-w2n packet)msg fence first owns(YyT X s dir out) ->evaluate(Yh guestFn_get_code,s)=(Some(panSem.Return rv),t) ->let Y:=Ygb s t X in Yd2 t bs pl rows n bo arr tx log buf cell dir floor packet(w2n stop-w2n packet)msg fence first owns(YyT Y t dir out) /\Yeym t bs tx Y.
Proof.
intros owns M Sk Order Early[K Old]Init Run Y.
destruct(Yeyc s t bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first rv X out M Sk Order Early K Old Init Run)as(Final&Covers).
exact(conj Final(conj(or_introl K)Covers)).
Qed.
End Qb7w.
Module Qb7x.
Import Base Classical.
Import words.
Import panSem.
Import QaD Qbm Qa0 Qbi QaJ QqA.
Lemma Yeyq {F}(s:state 64 F)h hp bs tx msg old fresh warm os fs ws owns:List.Forall2(YaU s bs)(block_rows++[YaL])old ->List.Forall2(YaU s tx)tx_rows fresh ->List.Forall2(YaU s msg)message_access_rows warm ->Ydn s hp owns((old++fresh)++warm) ->List.Forall2(YaU s bs)(block_rows++[YaL])os ->List.Forall2(YaU s tx)tx_rows fs ->List.Forall2(YaU s msg)message_access_rows ws ->Ydn s h owns((os++fs)++ws) ->old=os/\fresh=fs/\warm=ws.
Proof.
intros B T W Final B1 T1 W1 G;split;[|split].
- apply(Yif s hp h bs _ _ _ B B1);intros r I;[refine(proj1(proj1 Final r _))|refine(proj1(proj1 G r _))];apply in_or_app;left;apply in_or_app;auto.
- apply(Yif s hp h tx _ _ _ T T1);intros r I;[refine(proj1(proj1 Final r _))|refine(proj1(proj1 G r _))];apply in_or_app;left;apply in_or_app;auto.
- apply(Yif s hp h msg _ _ _ W W1);intros r I;[refine(proj1(proj1 Final r _))|refine(proj1(proj1 G r _))];apply in_or_app;auto.
Qed.
End Qb7x.
Module Qb7y.
Import Qas Qaa.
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
Import QQ QaX QG Qae.
Import SourceSemantics.
Import Qbm QaT Qaa QG.
Local Opaque guestAst Yi.
Import lemmas.
Import QU Qaa QhI Qag QbY Qab Qbi Qat QfS Qfi Qa0 Qa9 Qau.
Import alignment.
Import QbO.
Import alignment.
Import Qb5 QfO QaR QaD QaJ Qas Qb3 Qbh Qaup QzS QG Qaa Qab QeR QqA Qht Qag QWs.
Local Abbreviation allocation:=(YhT false).
Example allocation_record_names: (forallb(Qag.entry_ok(strlit "bs")YQr)(functions guestAst)=true/\keeps_key(strlit "bs")YQr allocation=true) /\ (forallb(Qag.entry_ok(strlit "ts")YQr)(functions guestAst)=true/\keeps_key(strlit "ts")YQr allocation=true).
Proof. vm_compute;repeat split;reflexivity. Qed.
Import Qb7x.
Theorem Yeyr {F}(initial s t:state 64 F)bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first rv:let owns:=Yai(YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop in mapped initial ->base_addr initial=n2w sourceBase ->reached QG.entry_call initial allocation s ->sourceBase<=w2n bs ->w2n bs+80<=w2n buf ->w2n buf+64<=w2n tx ->aligned 3 buf ->Ya s(strlit "kb")buf ->registered_scan_tables s bs pl rows n bo arr tx log buf cell dir floor packet(w2n stop-w2n packet)msg fence first owns ->YbA s msg ->evaluate(allocation,s)=(Some(panSem.Return rv),t) -> (forall hp old fresh warm,Yn s hp ->List.Forall2(YaU s bs)(block_rows++[YaL])old ->List.Forall2(YaU s tx)tx_rows fresh ->List.Forall2(YaU s msg)message_access_rows warm ->Ydn s hp owns((old++fresh)++warm) ->forall a,Yi1 bs tx msg((old++fresh)++warm)a ->memory t a=memory s a) /\ Y7 t bs tx msg fence first owns/\(forall a,YD msg 176 a ->memory t a=memory s a) /\ forall hp warm,Yn s hp ->List.Forall2(YaU s msg)message_access_rows warm -> (forall r,List.In r warm ->Ybl s hp r) ->forall r b k a,List.In r warm ->YV r b k ->YD b k a ->memory t a=memory s a.
Proof.
intros owns M Base Root Low Before Hi Align KB(Rt&hp&parts&records&zones&old&fresh&index&H&Dir&Bl&Tr&G&Strong&Sep&Name&Width&Order&Ready&Apart&Scratch&Rest)Disjoint Run.
pose proof Rt as(h&os&fs&ws&Ph&Al&Max&BTx&Tx&Fence&After&Top&_).
unfold Yn in Ph;change(FLOOKUP(globals s)(strlit "heap_ptr")=Some(ValWord hp))in H;rewrite H in Ph;injection Ph as<-.
destruct(YBr s bs tx msg fence first hp owns Rt H)as(os0&fs0&ws0&Block&TxRows&Warm&Gr&Recover).
assert(O:old=os0).
{ apply(Yif s hp hp bs _ _ _ Bl Block);intros r I;[exact(proj1(proj1 G r(in_or_app _ _ _(or_introl I))))|exact(proj1(proj1 Gr r(in_or_app _ _ _(or_introl(in_or_app _ _ _(or_introl I))))))]. }
assert(T:fresh=fs0).
{ apply(Yif s hp hp tx _ _ _ Tr TxRows);intros r I;[exact(proj1(proj1 G r(in_or_app _ _ _(or_intror I))))|exact(proj1(proj1 Gr r(in_or_app _ _ _(or_introl(in_or_app _ _ _(or_intror I))))))]. }
subst os0 fs0.
set(rows0:=(old++fresh)++ws0).
set(pinned:=fun(b:word 64)(k:N)=>(b=bs/\k=80)\/(b=tx/\k=72)\/(b=msg/\k=176)\/exists r,List.In r rows0/\YV r b k).
assert(Range:forall b k,YuR pinned buf b k ->88<=w2n b/\24<=k/\w2n b+k<=w2n hp).
{ intros b k[[(-> & ->)|[(-> & ->)|[(-> & ->)|(r&I&S)]]]|(-> & ->)];try(unfold sourceBase in Low;lia).
destruct(proj1(proj1 Gr r I))as(L&W&Wide&Live);exact(YcE s hp _ _ _ _ Live L Wide b k S). }
assert(Away:Yau(YuR pinned buf)index).
{ intros b k q m[[(-> & ->)|[(-> & ->)|[(-> & ->)|(r&I&S)]]]|Buf]Seg.
- pose proof(Apart(n2w 88)(w2n bs+80-88)q m(or_introl(conj eq_refl eq_refl))Seg)as A.
unfold YU in*;change(w2n(n2w 88:word 64))with 88 in A;unfold sourceBase in Low;lia.
- apply(Apart _ _ _ _(or_intror(or_introl(conj eq_refl eq_refl)))Seg).
- destruct(proj1(Disjoint hp index H Name Ready q m Seg));[right|left];assumption.
- apply in_app_or in I as[I|I].
+apply(Apart _ _ _ _(or_intror(or_intror(ex_intro _ r(conj I S))))Seg).
+destruct(proj2(Disjoint hp index H Name Ready q m Seg)ws0 r b k Warm I(proj1(proj1 Gr r(in_or_app _ _ _(or_intror I))))S);[right|left];assumption.
- exact(Scratch b k q m Buf Seg). }
destruct(YeBx initial s t hp index buf rv pinned M Base Root H Al ltac:(lia)Max Width Ready Away Range Align ltac:(pose proof(w2n_lt tx);lia)KB Name Run)as(top&arrays&Ptr&A&Span&New&Kept&Origin&Words).
pose proof(YN _ _(proj1 M)_ _ Root)as C.
destruct allocation_record_names as[(G1&B1)(G2&B2)].
destruct(evaluate_invariants _ _ _ _ Run)as(Dom&_&Byte&_).
assert(Buf:owns buf 64).
{ left;left;left;unfold YbE;cbn[builder_base YqB];right;right;right;right;left;split;[reflexivity|rewrite Yq by(pose proof(w2n_lt tx);lia);lia]. }
assert(Keep:forall a,Yi1 bs tx msg rows0 a ->memory t a=memory s a).
{ intros a[B|[T|[Msg|(r&b&k&I&S&Cell)]]].
- apply(Words bs 80 a(or_introl(conj eq_refl eq_refl))B);unfold YD in B;left;lia.
- apply(Words tx 72 a(or_intror(or_introl(conj eq_refl eq_refl)))T);unfold YD in T;right;lia.
- apply(Words msg 176 a(or_intror(or_intror(or_introl(conj eq_refl eq_refl))))Msg);unfold YD in Msg;right;lia.
- apply(Words b k a(or_intror(or_intror(or_intror(ex_intro _ r(conj I S)))))Cell).
destruct(proj2(proj1 Gr r I)buf 64 b k Buf S);unfold YD in Cell;[right|left];lia. }
split.
{ intros h xs ys zs H0 BX TY WZ G0.
destruct(Yeyq s h hp bs tx msg old fresh ws0 xs ys zs owns Bl Tr Warm Gr BX TY WZ G0)as(<- & <- & <-);exact Keep. }
split;[exact(Recover t top Ptr A Span(Yao _ _ G1(allocation,s)C B1 _ _ Run) (Yao _ _ G2(allocation,s)C B2 _ _ Run)Dom Byte Keep)|].
split;[intros a W;apply Keep;right;right;left;exact W|].
intros h rs _ Rw Rready r b k a Member Seg Cell.
assert(E:rs=ws0)by(apply(Yif s h hp msg _ _ _ Rw Warm Rready);intros q I;exact(proj1(proj1 Gr q(in_or_app _ _ _(or_intror I))))).
subst rs;apply Keep;right;right;right;exists r,b,k;split;[apply in_or_app;right;exact Member|auto].
Qed.
End Qb7y.
Module Qb7z.
Import Qas.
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
Import QQ QaX QG Qae.
Import SourceSemantics.
Import QaT QG.
Local Opaque guestAst Yi.
Import lemmas.
Import QU QhI Qag QbY Qab Qbi Qat QfS Qa9 Qau.
Import alignment.
Import alignment.
Import Qb5 QfO QaR QaD QaJ Qas Qb3 QzS QG Qab Qht Qag.
Local Abbreviation allocation:=(YhT false).
Example allocation_record_names: (forallb(Qag.entry_ok(strlit "bs")YQr)(functions guestAst)=true/\keeps_key(strlit "bs")YQr allocation=true) /\ (forallb(Qag.entry_ok(strlit "ts")YQr)(functions guestAst)=true/\keeps_key(strlit "ts")YQr allocation=true).
Proof. vm_compute;repeat split;reflexivity. Qed.
Import Qb7y.
Theorem Yeys {F}(initial s t:state 64 F)bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first rv:let owns:=Yai(YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop in mapped initial ->base_addr initial=n2w sourceBase ->reached QG.entry_call initial allocation s ->sourceBase<=w2n bs ->w2n bs+80<=w2n buf ->w2n buf+64<=w2n tx ->aligned 3 buf ->Ya s(strlit "kb")buf ->registered_scan_tables s bs pl rows n bo arr tx log buf cell dir floor packet(w2n stop-w2n packet)msg fence first owns ->YbA s msg ->evaluate(allocation,s)=(Some(panSem.Return rv),t) ->Y7 t bs tx msg fence first owns/\(forall a,YD msg 176 a ->memory t a=memory s a) /\ forall hp warm,Yn s hp ->List.Forall2(YaU s msg)message_access_rows warm -> (forall r,List.In r warm ->Ybl s hp r) ->forall r b k a,List.In r warm ->YV r b k ->YD b k a ->memory t a=memory s a.
Proof.
intros owns M Base Root Low Before Hi Align KB Tables Sep Run.
exact(proj2(Yeyr initial s t bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first rv M Base Root Low Before Hi Align KB Tables Sep Run)).
Qed.
End Qb7z.
Module Qb80.
Import Qas Qaa.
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
Import QQ QaX QG Qae.
Import SourceSemantics.
Import Qac Qbm QaT Qaa QG.
Local Opaque guestAst Yi.
Import lemmas.
Import QZ QU Qaa Qac QhI Qag QbY Qab Qat QfS Qfi Qa0 Qa9 Qau.
Import alignment.
Import Qc2 QbO QbE Qdq.
Import alignment.
Import Qnr Qkv QfO QaD QaJ Qas Qb3 Qw6 Qbh QbE Qaup QzS QG Qaa Qab Qac Qht Qag.
Local Abbreviation allocation:=(YhT false).
Import QatX QdO Qld Qw6 Qkv Qaup Qb7z Q78 Qmu QeB Qpl QEf QeX.
Theorem Yeyt {F}(initial s t:state 64 F)bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first rv:let owns:=Yai(YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop in let Tables:=fun u=>registered_scan_tables u bs pl rows n bo arr tx log buf cell dir floor packet(w2n stop-w2n packet)msg fence first owns in mapped initial ->base_addr initial=n2w sourceBase ->reached QG.entry_call initial allocation s ->sourceBase<=w2n bs ->w2n bs+80<=w2n buf ->w2n buf+64<=w2n tx ->aligned 3 buf ->Ya s(strlit "kb")buf ->Tables s ->YbA s msg ->evaluate(allocation,s)=(Some(panSem.Return rv),t) ->Tables t.
Proof.
intros owns Tables M Base Root Low Before Hi Align KB Init Disjoint Run.
destruct(Yeys initial s t bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first rv M Base Root Low Before Hi Align KB Init Disjoint Run)as(Final&MsgWords&WarmWords).
destruct Init as(Rt&hp&parts&records&zones&old&fresh&index&H&Dir&Bl&Tr&G&Strong&Sep&Name&Width&Order&Ready&Apart&Scratch&Safe&Floor&Bound&Regions& (Packet&Heat) &IX).
destruct Rt as(h&os&fs&ws&Ph&Al&Max&BTx&Tx&Fence&After&Top&Bg&Tg&Br&Trow&Warm&Gr&Unique&Bounds).
unfold Yn in Ph,H;rewrite H in Ph;injection Ph as<-.
set(bytes:=w2n stop-w2n packet).
set(pieces:=YeW s hp dir parts records zones).
set(pinned:=fun b k=>YPu bs tx(old++fresh)b k \/pieces b k \/(b=packet/\k=bytes)).
assert(PacketRange:88<=w2n packet/\24<=bytes/\w2n packet+bytes<=w2n hp)by(apply Bounds;right;auto).
assert(Range:forall b k,YuR pinned buf b k ->88<=w2n b/\24<=k/\w2n b+k<=w2n hp).
{ intros b k[[[(-> & ->)|[(-> & ->)|(r&I&S)]]|[Piece|(-> & ->)]]|(-> & ->)].
- change(w2n(n2w 88:word 64))with 88;unfold sourceBase in Low;lia.
- unfold sourceBase in Low;lia.
- destruct(proj1(proj1 G r I))as(L&W&Wide&Live);exact(YcE s hp _ _ _ _ Live L Wide b k S).
- exact(Yon s hp dir parts records zones Dir b k Piece).
- exact PacketRange.
- unfold sourceBase in Low;lia. }
assert(Away:Yau(YuR pinned buf)index).
{ intros b k q m[[A|[P|(-> & ->)]]|S]Seg.
- exact(Apart b k q m A Seg).
- destruct(Safe q m Seg)as(Cov&Rows&Lists).
exact(YDN s hp dir parts records zones q m(proj2(proj2(proj2(proj2(proj2 Dir)))))Cov Rows Lists b k P).
- destruct(IX q m Seg);[right|left];assumption.
- exact(Scratch b k q m S Seg). }
destruct(YeBx initial s t hp index buf rv pinned M Base Root H Al ltac:(lia)Max Width Ready Away Range Align ltac:(pose proof(w2n_lt tx);lia)KB Name Run)as(top&arrays&Ptr&A&Span&New&Kept&Origin&Words).
destruct(evaluate_invariants _ _ _ _ Run)as(Dom&_&Byte&_).
set(more:=YxX parts hp top).
assert(Shape:more=parts \/(more=YqW parts hp top/\w2n hp+24<=w2n top))by(unfold more,YxX;destruct(decide _);auto).
assert(Ext:forall b k,parts b k ->more b k)by(intros b k P;destruct Shape as[->|(-> &_)];[exact P|left;exact P]).
assert(Ret:forall b k,YcP parts records zones b k ->YcP more records zones b k).
{ intros b k((p&n0&P&L&U) &Away0);split;[exists p,n0;auto|exact Away0]. }
pose proof(YN _ _(proj1 M)_ _ Root)as C.
assert(Dt:YcW t top dir more records zones).
{ refine(YqC s t hp top dir parts more records zones Dir(path_mapped _ _ _ _ M Root)Dom Byte Ptr(proj1 Span)Shape(Yao _ _(proj1 fill_preserves_account_directory)(allocation,s)C(proj2 fill_preserves_account_directory)_ _ Run)_).
intros b k P a Cell;apply(Words b k a(or_intror(or_introl P))Cell).
destruct Regions as(_&_&_& (Cov&Rows&Lists) &_).
pose proof(YDN s hp dir parts records zones buf 64(proj2(proj2(proj2(proj2(proj2 Dir)))))Cov Rows Lists b k P).
unfold YU in*;unfold YD in Cell;lia. }
assert(OwnBuf:YdP(YbE bs pl rows n log bo arr(BuilderKeyBuffer buf)tx)tx buf 64).
{ left;unfold YbE;cbn[builder_base YqB];right;right;right;right;left;split;[reflexivity|rewrite Yq by(pose proof(w2n_lt tx);lia);lia]. }
assert(RowWords:forall r,List.In r(old++fresh) ->forall b k a,YV r b k ->YD b k a ->memory t a=memory s a).
{ intros r I b k a Seg Cell;apply(Words b k a(or_introl(or_intror(or_intror(ex_intro _ r(conj I Seg)))))Cell).
destruct(proj2(proj1 G r I)buf 64 b k OwnBuf Seg);unfold YD in Cell;[right|left];lia. }
assert(Fb:forall a,YD bs 80 a ->memory t a=memory s a).
{ intros a Cell;apply(Words(n2w 88)(w2n bs+80-88)a(or_introl(or_introl(conj eq_refl eq_refl))));unfold YD in*;change(w2n(n2w 88:word 64))with 88;unfold sourceBase in Low;lia. }
assert(Ft:forall a,YD tx 72 a ->memory t a=memory s a).
{ intros a Cell;apply(Words tx 72 a(or_introl(or_intror(or_introl(conj eq_refl eq_refl))))Cell);unfold YD in Cell;right;lia. }
assert(WarmReady:forall q,List.In q ws ->Ybl s hp q)by(intros q I;exact(proj1(proj1 Gr q(in_or_app _ _ _(or_intror I))))).
assert(HeatT:YC0 t top more records zones msg).
{ split;[apply Ret;exact(proj1 Heat)|exists ws;split].
- apply(transfer_table_bindings s t msg _ _ 176 ltac:(pose proof(w2n_lt hp);lia));[|exact(conj Dom MsgWords)|exact Warm].
intros row[<-|[<-|[]]];vm_compute;discriminate.
- intros r I;split.
+destruct(WarmReady r I)as(L&W&Wide&Live);split;[exact L|split;[exact W|split;[exact Wide|]]].
exact(Ymt s t hp top _ _ _(table_lanes r)_ Live(proj1 Span)W eq_refl Dom Byte(fun b k a=>WarmWords hp ws H Warm WarmReady r b k a I)).
+intros b k Seg;apply Ret;exact(YeZQ s hp parts records zones msg Heat ws Warm WarmReady r I b k Seg). }
split;[exact Final|exists top,more,records,zones,old,fresh,(Yd7 index arrays)].
do 18(split;[shelve|]).
{ intros b k Seg;destruct(Kept packet bytes b k(or_introl(or_intror(or_intror(conj eq_refl eq_refl))))Seg);[right|left];assumption. }
Unshelve. all:try assumption;try lia.
- apply(transfer_table_bindings s t bs _ _ 80 ltac:(pose proof(w2n_lt hp);lia));[|exact(conj Dom Fb)|exact Bl].
intros spec I;apply in_app_or in I as[I|[<-|[]]];[exact(YjB _ _ block_rows_checked _ I)|reflexivity].
- apply(transfer_table_bindings s t tx _ _ 72 ltac:(pose proof(w2n_lt hp);lia));[|exact(conj Dom Ft)|exact Tr].
intros spec I;unfold tx_rows in I;repeat destruct I as[<-|I];try contradiction;reflexivity|| (vm_compute;discriminate).
- exact(YlZ s t hp top _ _ G(proj1 Span)Dom Byte(fun r b k a I=>RowWords r I b k a)).
- intros r I Case;assert(R:YaB s hp r).
{ apply(Strong r I);destruct Case as[Old|(i&Off&Slot)];[now left|right;exists i;split;[exact Off|]].
unfold Yl in*;rewrite<-Slot;symmetry;apply Ft;unfold YD;assert(i+8<=72)by(cbn in Off;lia);rewrite Yq by(pose proof(w2n_lt hp);lia);lia. }
destruct R as(L&W&Wide&Live);split;[exact L|split;[exact W|split;[exact Wide|]]].
exact(Ygu s t hp top _ _ _(table_lanes r)_ Live(proj1 Span)W eq_refl Dom Byte(RowWords r I)).
- intros r I b k S;apply Ret;exact(Sep r I b k S).
- rewrite(Yao _ _(proj1 fill_preserves_builder_index)(allocation,s)C(proj2 fill_preserves_builder_index)_ _ Run);exact Name.
- intros b k q m O Seg;exact(Kept b k q m(or_introl(or_introl O))Seg).
- intros b k q m O Seg;exact(Kept b k q m(or_intror O)Seg).
- exact(Y2R s t hp top dir parts records zones index(Yd7 index arrays)Dir Safe New eq_refl Origin).
- destruct Regions as(B&T&X&S&K);exact(conj(Ret _ _ B)(conj(Ret _ _ T)(conj(Ret _ _ X)(conj(Ret _ _ S)(Ret _ _ K))))).
- exact(conj(Ret _ _ Packet)HeatT).
Qed.
End Qb80.
Module Qb81.
Import Qas Qaa.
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
Import QaT Qaa QG.
Local Opaque guestAst Yi.
Import lemmas.
Import QZ QU Qaa QhI QbY Qab Qat QfS Qfi QbV Qa9 Qau.
Import alignment.
Import Qc2 QbO QbE.
Import alignment.
Import Qnr QfO Qas Qbh QbE Qaup QzS QG Q7I Qaa Qab.
Theorem Yeyu {F}(initial s t:state 64 F)bs pl rows n bo arr tx log buf cell dir floor packet bytes msg fence first owns rv:mapped initial ->base_addr initial=n2w sourceBase ->reached QG.entry_call initial(YhT false)s ->sourceBase<=w2n bs ->w2n bs+80<=w2n buf ->w2n buf+64<=w2n tx ->aligned 3 buf ->Ya s(strlit "kb")buf ->registered_scan_tables s bs pl rows n bo arr tx log buf cell dir floor packet bytes msg fence first owns ->evaluate(YhT false,s)=(Some(panSem.Return rv),t) ->YnD s t tx/\forall a,88<=w2n a ->(w2n a+8<=w2n bs \/ (w2n a+8<=w2n arr+128/\(w2n a+8<=w2n buf \/w2n buf+64<=w2n a))) ->memory t a=memory s a.
Proof.
intros M Base Root Low Before Hi Align KB(Rt&hp&parts&records&zones&old&fresh&index&H&Dir&Bl&Tr&G&Strong&Sep&Name&Width&Order&Ready&Apart&Scratch&Rest)Run.
destruct Rt as(h&os&fs&ws&Ph&Al&Max&BTx&Tx&Fence&After&Top&_).
unfold Yn in Ph,H;rewrite H in Ph;injection Ph as<-.
set(prefix:=w2n arr+128-88).
set(pinned:=fun b k=>YPu bs tx(old++fresh)b k \/(b=n2w 88/\k=prefix)).
assert(IdxEnd:w2n(Yo index)+88<=w2n hp)by(exact(proj2(Ydw s hp index _ _ Ready(or_introl(conj eq_refl eq_refl))))).
assert(Range:forall b k,YuR pinned buf b k ->88<=w2n b/\24<=k/\w2n b+k<=w2n hp).
{ intros b k[[[(-> & ->)|[(-> & ->)|(q&In&Seg)]]|(-> & ->)]|(-> & ->)].
- change(w2n(n2w 88:word 64))with 88;unfold sourceBase in Low;lia.
- unfold sourceBase in Low;lia.
- destruct(proj1(proj1 G q In))as(L&W&Wide&Live);exact(YcE s hp _ _ _ _ Live L Wide b k Seg).
- unfold prefix;change(w2n(n2w 88:word 64))with 88;lia.
- unfold sourceBase in Low;lia. }
assert(Away:Yau(YuR pinned buf)index)by(intros b k q m[[A|(-> & ->)]|A]Seg;[exact(Apart _ _ _ _ A Seg)|left;unfold prefix;change(w2n(n2w 88:word 64))with 88;pose proof(Ydw s hp index q m Ready Seg);lia|exact(Scratch _ _ _ _ A Seg)]).
destruct(YeBx initial s t hp index buf rv pinned M Base Root H Al ltac:(lia)Max Width Ready Away Range Align ltac:(pose proof(w2n_lt tx);lia)KB Name Run)as(top&arrays&_&_&_&_&_&_&Words).
split.
- split.
+unfold Yl;apply(Words tx 72);[left;right;left;auto|unfold YD;rewrite Yq by(pose proof(w2n_lt hp);lia);lia|right;rewrite Yq by(pose proof(w2n_lt hp);lia);lia].
+intros aw Slot off In;set(spec:=Build_record_table 16 20 24 32).
destruct(Ybv s tx _ _ spec Tr ltac:(right;left;reflexivity))as(xs&q&ys&Eq& (_&Field) &W&Str).
change(Yl s tx 16=Word(Yo q))in Field;rewrite Slot in Field;injection Field as ->.
assert(Q:List.In q(old++fresh))by(apply in_or_app;right;rewrite Eq;apply in_elt).
assert(Seg:YV q(Yo q)88)by(left;auto).
assert(Pin:pinned(Yo q)88)by(left;right;right;exists q;auto).
destruct(Range _ _(or_introl Pin))as(_&_&End).
assert(Own:YdP(YbE bs pl rows n log bo arr(BuilderKeyBuffer buf)tx)tx buf 64).
{ left;unfold YbE;cbn[builder_base YqB];right;right;right;right;left;split;[reflexivity|rewrite Yq by(pose proof(w2n_lt tx);lia);lia]. }
unfold Yl;apply(Words _ _ _ Pin);assert(off+8<=88)by(cbn in In;lia).
*unfold YD;rewrite Yq by(pose proof(w2n_lt hp);lia);lia.
*rewrite Yq by(pose proof(w2n_lt hp);lia);destruct(proj2(proj1 G q Q)_ _ _ _ Own Seg);[right|left];lia.
- intros a Lo[End|(End&Outside)].
+apply(Words(n2w 88)(w2n bs+80-88));[left;left;auto|unfold YD;change(w2n(n2w 88:word 64))with 88;lia|left;lia].
+apply(Words(n2w 88)prefix);[right;auto|unfold YD,prefix;change(w2n(n2w 88:word 64))with 88;lia|exact Outside].
Qed.
End Qb81.
Module Qb82.
Import Base Classical.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panSem.
Import QqU QtM QsF Qau QaQ Qat QCf QAW.
Import Parameters SourceSemantics.
Open Scope N_scope.
Import QdO Qb7m QPp QE0 Qb7n QeH.
Lemma Yeyv {F} X(origin s:state 64 F)hp dir rows R ks ns ord half parts records zones out low length:Yd6 X origin s hp rows R out ->accounts_at s hp dir(YtK rows R X)(YAc rows)ks ns ord half ->YcW s hp dir parts records zones ->YxE dir records zones low ->X(n2w 88)length ->low<=88+length ->forall b len,Y6G s hp dir rows R ks ns ord half parts records zones b len ->low<=w2n b.
Proof.
intros Group AT Dir Floor Old End b len Phys.
destruct(YeyU X origin s hp dir rows R ks ns ord half parts records zones out Group AT Dir b len Phys)as(L&Size&_).
assert(Use:YU(n2w 88)length b len ->low<=w2n b)by(change(88+length<=w2n b \/w2n b+len<=88 ->low<=w2n b);lia).
destruct Phys as[[Reg|Table]|Piece].
- apply Use;destruct(proj1(proj2(proj1 Group))_ _ Old)as(_&_&_&Lists&Rows).
destruct Reg as[V|[[]|(ad&r&Member& [T|(-> & ->)])]];[exact(Lists b len V)|exact(proj1(Rows ad r Member)b len T)|exact(proj2(Rows ad r Member))].
- pose proof(YLT s hp dir _ _ _ b len _ _(Y4Q _ _ _ _ _ ks ns ord half AT) (YYj s hp dir _ _ ks ns ord half b len AT Table)(or_intror(or_introl Old)))as Disj.
apply Use;unfold YU in*;tauto.
- exact(Ywb s hp dir parts records zones low(proj2(proj2(proj2(proj2(proj2 Dir)))))Floor b len Piece).
Qed.
End Qb82.
Module Qb83.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qb3k QfO Q7I QQ Qab QT QJ Qr5 Qef.
Open Scope N_scope.
Local Abbreviation body:= (Yh guestFn_get_code).
Import Qas QaD QhA Qat Qa9 Qaa QaT QU Qb3 QaQ.
Import lemmas.
Import Qb7j Qazf.
Import Q3o QbO ProtectedGlobal.
Theorem Yeyw {F}(s t:state 64 F)p bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first:let base:=YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first in let owns:=Yai base packet stop in YvZ p ->mapped s ->Ya s(strlit "kb")buf ->w2n bs+80<=w2n buf ->w2n buf+64<=w2n tx ->registered_scan_tables s bs pl rows n bo arr tx log buf cell dir floor packet(w2n stop-w2n packet)msg fence first owns ->evaluate(p,s)=(None,t) ->registered_scan_tables t bs pl rows n bo arr tx log buf cell dir floor packet(w2n stop-w2n packet)msg fence first owns/\ YnD s t tx/\forall a,w2n a+8<=w2n buf \/w2n buf+64<=w2n a ->memory t a=memory s a.
Proof.
intros base owns Piece M K Low Hi Inv Run.
destruct(YKo s t buf p Piece(proj1 M)K ltac:(pose proof(w2n_lt tx);lia)Run)as(_&Words).
destruct(evaluate_invariants _ _ _ _ Run)as(D&_&Byte&_).
assert(Own:owns buf 64).
{ left;left;left;unfold YbE;cbn[builder_base YqB];right;right;right;right;left;split;[reflexivity|rewrite Yq by(pose proof(w2n_lt tx);lia);lia]. }
assert(G:globals t=globals s).
{ apply fmap_ext;intro k;refine(ProtectedGlobal.globals_check_sound k _(Yuj k 5)p _ s t _(proj1 M)Run).
destruct Piece as[->|[->| ->]];reflexivity. }
split;[exact(YeZX s t bs pl rows n bo arr tx log buf cell dir floor packet _ msg fence first owns buf 64 M Inv(or_introl(conj eq_refl eq_refl))Low Hi Own G D Byte Words)|].
exact(conj(YenA s t bs tx msg fence first owns buf 64(proj1 Inv)Own ltac:(lia)Hi Words)Words).
Qed.
End Qb83.
Module Qb84.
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
Import QU QhI QbY Qab Qat QfS Qa9.
Import alignment.
Import alignment.
Import Qb5 QfO QaD Qas Qb3 QzS Qab Qht.
Local Abbreviation allocation:=(YhT false).
Import Q3o ProtectedGlobal Qb46.
Theorem Yeyx {F}(s t:state 64 F)p bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first:let owns:=Yai(YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop in YvZ p ->mapped s ->Ya s(strlit "kb")buf ->w2n bs+80<=w2n buf ->w2n buf+64<=w2n tx ->registered_scan_tables s bs pl rows n bo arr tx log buf cell dir floor packet(w2n stop-w2n packet)msg fence first owns ->YbA s msg ->evaluate(p,s)=(None,t) ->YbA t msg.
Proof.
intros owns Piece M K Low Hi Inv Stable Run.
destruct(proj1 Inv)as(hp&os&fs&ws&H&_).
destruct(YKo s t buf p Piece(proj1 M)K ltac:(pose proof(w2n_lt tx);lia)Run)as(_&Words).
destruct(evaluate_invariants _ _ _ _ Run)as(D&_&Byte&_).
refine(Yeok s t bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first hp hp 0 Inv Stable H(N.le_refl _)ltac:(lia)ltac:(lia)Low Hi _ D Byte _).
- refine(ProtectedGlobal.globals_check_sound(Yag false)_(Yuj _ 5)p _ s t _(proj1 M)Run).
destruct Piece as[->|[->| ->]];reflexivity.
- intros a _ _;exact(Words a).
Qed.
End Qb84.
Module QVC.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import QQ Qab QT QJ Qr5 Qef.
Open Scope N_scope.
Local Abbreviation body:= (Yh guestFn_get_code).
Import Qas QaD QhA Qau Qat QbV QcF Qae QZ Qa9 Qaa QaT QU Qb3 QbE QaQ.
Import lemmas.
Import Qb7j QbO Qc2 Qas Qaa.
Import alignment.
Import SourceSemantics Parameters.
Import Qb7k Qb7l Qb7n QsF.
Import Qb7s Qb80 QzS QaQ Qas Qaa QcC QdO Qb7o QAW Qb5 Qlq QEZ.
Local Abbreviation allocation:=(YhT false).
Import Qb83 Q3o Qb84 ProtectedGlobal QaD QcF Qbm QbO QbE QaT.
Definition YBC {F}(s:state 64 F)bs(X:word 64->N->Prop):=forall hp r,Yn s hp ->YaB s hp r -> (Yl s bs 72=Word(Yo r) \/FLOOKUP(globals s)(Yag false)=Some(ValWord(Yo r))) ->forall b len,YV r b len ->X b len.
Lemma Yeyy {F}(s t:state 64 F)bs X:Yj t=Yj s ->YBC s bs X ->YBC t bs X.
Proof.
intros E Old hp r H R S;apply(Old hp r);[change(Yn(Yj t)hp)in H;now rewrite E in H|change(YaB(Yj t)hp r)in R;now rewrite E in R|].
destruct S as[B|I];[left;change(Yl(Yj t)bs 72=Word(Yo r))in B;now rewrite E in B|right;change(FLOOKUP(globals(Yj t))(Yag false)=Some(ValWord(Yo r)))in I;now rewrite E in I].
Qed.
Theorem Yeyz {F}(s t:state 64 F)p bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first(X:word 64->N->Prop)out:let owns:=Yai(YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop in YvZ p ->mapped s ->Ya s(strlit "kb")buf ->w2n bs+80<=w2n buf ->w2n buf+64<=w2n tx ->X buf 64 ->YBC s bs X ->Yd2 s bs pl rows n bo arr tx log buf cell dir floor packet(w2n stop-w2n packet)msg fence first owns(YyT X s dir out) ->evaluate(p,s)=(None,t) ->Yd2 t bs pl rows n bo arr tx log buf cell dir floor packet(w2n stop-w2n packet)msg fence first owns(YyT X t dir out) /\YBC t bs X.
Proof.
intros owns Piece M K Low Hi Xb Cov Init Run.
pose proof(YdV s _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Init)as Plain.
destruct(Yeyw s t p bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first Piece M K Low Hi Plain Run)as(Final&Fd&Words).
destruct Init as(Runtime&hp&parts&records&zones&old&fresh&ix&H&Dir&B&T&G&Strong&Sep&Name&Width&Start&Ready&Apart&Scratch&SI&Floor&Limit&Regions& (Heat&origin&registry&R&Group&Accounts&Private) &IX).
destruct Accounts as(_&Addr&AC);destruct(YGp s hp dir _ _ AC)as(ks&ns&ord&half&AT).
assert(Gl:globals t=globals s).
{ apply fmap_ext;intro k;refine(ProtectedGlobal.globals_check_sound k _(Yuj k 5)p _ s t _(proj1 M)Run).
destruct Piece as[->|[->| ->]];reflexivity. }
destruct(evaluate_invariants _ _ _ _ Run)as(Dom&_&Byte&_).
assert(Stop:Yn t hp)by(unfold Yn;rewrite Gl;exact H).
pose proof(proj2 Group)as(_&_&_&_&_&_&Al&Max).
split.
- refine(YeyV X origin s t hp registry R out dir ks ns ord half parts records zones bs pl rows n bo arr tx log buf cell floor packet _ msg fence first owns Group Private Dir Addr M AT(ex_intro _ hp(conj Stop(conj Al(conj(N.le_refl _)Max))))_ Dom Byte(f_equal(fun g=>FLOOKUP g(strlit "bal_accounts"))Gl)Final).
intros b len a Phys Cell0;apply Words;pose proof(YWw X origin s hp dir registry R ks ns ord half parts records zones out buf 64 Group AT Dir Xb(proj1(proj2(proj2(proj2 Regions))))b len Phys)as Away;unfold YD,YU in*;lia.
- assert(Own:YdP(YbE bs pl rows n log bo arr(BuilderKeyBuffer buf)tx)tx buf 64).
{ left;unfold YbE;cbn[builder_base YqB];right;right;right;right;left;split;[reflexivity|rewrite Yq by(pose proof(w2n_lt tx);lia);lia]. }
assert(Same:forall r,YaB s hp r ->(forall b len,YV r b len ->YU buf 64 b len) ->YEc t(Yo r)=YEc s(Yo r)).
{ intros r Rdy A;assert(S:YV r(Yo r)88)by(left;auto).
pose proof(Ydw s hp r _ _ Rdy S)as(_&End);specialize(A _ _ S).
assert(W:forall off,List.In off[0;8;32;40;48;80] ->Yl t(Yo r)off=Yl s(Yo r)off).
{ intros off O;unfold Yl;apply Words;assert(off+8<=88)by(cbn in O;lia);rewrite Yq by(pose proof(w2n_lt hp);lia);unfold YU in A;lia. }
unfold YEc,YQU;repeat rewrite W by(cbn;tauto);reflexivity. }
intros h r P0 Rt Slot;assert(Select:exists q,YaB s hp q/\Yo q=Yo r/\(Yl s bs 72=Word(Yo q) \/FLOOKUP(globals s)(Yag false)=Some(ValWord(Yo q))) /\(forall b len,YV q b len ->YU buf 64 b len)).
{ destruct Slot as[Bd|Ix].
- assert(Member:List.In YaL(block_rows++[YaL]))by(apply in_or_app;right;left;reflexivity).
destruct(Ybv s bs _ _ YaL B Member)as(xs&q&ys&Eq&Bind&_).
assert(Q:List.In q old)by(rewrite Eq;apply in_elt);assert(InQ:List.In q(old++fresh))by(apply in_or_app;now left).
pose proof(proj2 Bind)as S;change(Yl s bs 72=Word(Yo q))in S.
assert(Kept:Yl t bs 72=Yl s bs 72)by(unfold Yl;apply Words;rewrite Yq by(pose proof(w2n_lt tx);lia);left;lia).
exists q;split;[exact(Strong q InQ(or_introl Q))|split;[congruence|split;[now left|intros b len S0;exact(proj2(proj1 G q InQ)buf 64 b len Own S0)]]].
- rewrite Gl,Name in Ix;injection Ix as E;exists ix;split;[exact Ready|split;[exact E|split;[now right|intros b len S;exact(Scratch buf 64 b len(conj eq_refl eq_refl)S)]]]. }
destruct Select as(q&Q&Id&Old&Away).
assert(E:r=q)by(rewrite<-(YrX t h r(YaQ t h r Rt)),<-Id,(Same q Q Away);exact(YrX s hp q(YaQ s hp q Q))).
subst r;exact(Cov hp q H Q Old).
Qed.
End QVC.
Module QSw.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qab QT QJ Qr5 Qef.
Open Scope N_scope.
Local Abbreviation body:= (Yh guestFn_get_code).
Import Qas QhA Qau Qat QbV QcF Qae QZ Qa9 Qaa QaT QaQ.
Import lemmas.
Import Qb7j Qas Qaa.
Import alignment.
Import SourceSemantics Parameters.
Import Qb7k Qb7l.
Import Qb7s Qb80 QzS QaQ Qas Qaa QcC QdO QAW Qb5.
Local Abbreviation allocation:=(YhT false).
Import Qb83 Qb84 ProtectedGlobal QaT.
Import QVC QcF QcC.
Definition YRc {F}(s t:state 64 F) (p:word 64):=forall a,YD p 88 a ->memory t a=memory s a.
Theorem Yez0 {F}(s t:state 64 F)hp bs block ix(X:word 64->N->Prop):Yn s hp ->YaB s hp block ->YaB s hp ix ->Yl s bs 72=Word(Yo block) ->FLOOKUP(globals s)(Yag false)=Some(ValWord(Yo ix)) ->Yl t bs 72=Yl s bs 72 ->FLOOKUP(globals t)(Yag false)=FLOOKUP(globals s)(Yag false) ->YRc s t(Yo block) ->YRc s t(Yo ix) ->YBC s bs X ->YBC t bs X.
Proof.
intros Hp B I Field Name Cell NameEq HB HI Cover.
assert(Same:forall h r q,YaB t h r ->YaB s hp q ->Yo r=Yo q ->YRc s t(Yo q) ->r=q).
{ intros h r q R Q Eq Keep;assert(End:w2n(Yo q)+88<=w2n hp)by(exact(proj2(Ydw s hp q _ _ Q(or_introl(conj eq_refl eq_refl))))).
assert(Kp:forall off,List.In off[0;8;32;40;48;80] ->Yl t(Yo q)off=Yl s(Yo q)off).
{ intros off O;unfold Yl;apply Keep;assert(off+8<=88)by(cbn in O;lia);unfold YD;rewrite Yq by(pose proof(w2n_lt hp);lia);lia. }
assert(D:YEc t(Yo q)=YEc s(Yo q))by(unfold YEc,YQU;repeat rewrite Kp by(cbn;tauto);reflexivity).
rewrite<-(YrX t h r(YaQ t h r R)),Eq,D;exact(YrX s hp q(YaQ s hp q Q)). }
intros h r P R[FieldT|NameT].
- assert(E:r=block)by(apply(Same h r block R B);[congruence|exact HB]).
subst r;exact(Cover hp block Hp B(or_introl Field)).
- assert(E:r=ix)by(apply(Same h r ix R I);[rewrite NameEq,Name in NameT;now injection NameT|exact HI]).
subst r;exact(Cover hp ix Hp I(or_intror Name)).
Qed.
End QSw.
Module Qb85.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import lemmas.
Import Parameters.
Import alignment.
Import Qau Qae Qaa Qat QaQ QbU Qcv QG QQ QT QN QJ Qaf QY Qab QU QdO QavI Qef.
Open Scope N_scope.
Import Qas Qbm QaJ Qek QZ Q7I QOQ Qav8 QeN Qb5 Qaza Qag QfO QaT QbE Qazc QSw QVC.
Import ListNotations.
Theorem Yez1 {F}(start en b x u z:state 64 F)bs pl rows n bo arr tx log buf cell dir msg fence first floor owns packet bytes f(vs:list(panSem.v 64))cmd ls rt rv:mapped start ->base_addr start=n2w sourceBase ->reached QG.entry_call start YaY en ->List.In(f,cmd)Yqi ->lookup_code Yi f vs=Some(cmd,(ls,rt)) ->reached YaY en Ybb b ->reached Ybb b YbX x ->reached YbX x cmd u ->evaluate(cmd,u)=(Some(panSem.Return rv),z) ->sourceBase<=w2n msg ->registered_scan_tables u bs pl rows n bo arr tx log buf cell dir floor packet bytes msg fence first owns ->Yak x bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first -> (forall aw,Ya x(strlit "aw")aw ->Yl x tx 16=Word aw) ->YnD x u tx ->forall X,YBC u bs X ->YBC z bs X.
Proof.
intros M Base Root Target Look Build Scan At Run Low Input Rx Capture Retained.
destruct Input as(Runtime&hp&parts&records&zones&old&fresh&ix&H&Dir&B&T&G&Strong&Sep&Name&Width&Start&Ready&Apart&Scratch&SI&Floor&Limit&Regions&Heat&IX).
assert(Key:forall key,Ya u(strlit "addr")key ->exists r h,Ycg 20(YV r)key/\ Ybl u h r/\Yl u tx 16=Word(Yo r)).
{ intros key K;destruct(YeZG start x u f cmd key bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first(proj1 M) (reached_trans _ _ _ _ _ _ Root(reached_trans _ _ _ _ _ _ Build Scan))Target At K Capture Rx)as(h&r&Ptr&Row&Field&W&Words).
destruct(YeZH x u bs tx msg fence first owns Runtime Retained h r Ptr Row Field W)as(top&Now&Slot);exists r,top;auto. }
pose proof Runtime as(heap&old0&fresh0&warm&Ptr&A&Max&BL&TL&MF&Fst&Limit0&Rest).
unfold Yn in Ptr,H;rewrite H in Ptr;injection Ptr as<-.
destruct(YeZL start en b u z hp dir parts records zones f vs cmd ls rt rv M Base Root Target Look Build(reached_trans _ _ _ _ _ _ Scan At)Run Dir A ltac:(change sourceBase with 2701131776 in Low;lia) (YeZU u tx hp old fresh _ parts records zones T G Sep Key))as(stop&more&rs&zs&Grow&Step&End&Keep).
intros X Cover.
assert(Member:List.In YaL(block_rows++[YaL]))by(apply in_or_app;right;left;reflexivity).
destruct(Ybv u bs _ _ YaL B Member)as(xs&q&ys&Eq&Bind&W&Str).
assert(Old:List.In q old)by(rewrite Eq;apply in_elt).
assert(InQ:List.In q(old++fresh))by(apply in_or_app;auto).
assert(Names:List.In f(map strlit["add_balance_change";"add_nonce_change";"add_code_change";"bal_remove_change"])).
{ change(List.In f(map fst Yqi));apply in_map_iff;exists(f,cmd);auto. }
assert(Closed:keeps_key(Yag false)YeCq cmd=true).
{ destruct Names as[<-|[<-|[<-|[<-|[]]]]];first[lookup_merge_table_body Look(Yh guestFn_add_balance_change)|lookup_merge_table_body Look(Yh guestFn_add_nonce_change)|lookup_merge_table_body Look(Yh guestFn_add_code_change)|lookup_merge_table_body Look(Yh guestFn_bal_remove_change)];reflexivity. }
pose proof(YN _ _(proj1 M)_ _(reached_trans _ _ _ _ _ _ Root(reached_trans _ _ _ _ _ _ Build(reached_trans _ _ _ _ _ _ Scan At))))as Code.
eapply(Yez0 u z hp bs q ix X);[exact H|exact(Strong q InQ(or_introl Old))|exact Ready|exact(proj2 Bind)|exact Name| |exact(Yao _ _ vector_index_closed(cmd,u)Code Closed _ _ Run)| | |exact Cover].
- unfold Yl;apply(Keep bs 80);[exact(proj1 Regions)|unfold YD;rewrite Yq by(pose proof(w2n_lt fence);lia);lia].
- intros a InA;apply(Keep _ 88 a(Sep q InQ _ _(or_introl(conj eq_refl eq_refl)))InA).
- intros a InA;apply(Keep _ 88 a(SI _ _(or_introl(conj eq_refl eq_refl)))InA).
Qed.
End Qb85.
Module Q0l.
Import QaD.
Import Base Classical.
Import words.
Import panSem.
Import QdO QaJ Qbh QaT Qa0 Qbi QcF Qae QaQ Qau Qa9 Qat QZ.
Open Scope N_scope.
Import QMF QeR Qbm QSw Qaa.
Lemma Yez2 {F}(s t:state 64 F)base specs xs ys:List.Forall2(YaU s base)specs xs ->List.Forall2(YaU t base)specs ys -> (forall spec,List.In spec specs ->Yl t base(record_offset spec)=Yl s base(record_offset spec)) ->forall q,List.In q ys ->exists r,List.In r xs/\Yo q=Yo r.
Proof.
intros B;revert ys;induction B as[|spec r rest rs Bound Tail IH];intros ys T Words q J;inversion T;subst;[contradiction|].
lazymatch goal with Other:YaU t base spec ?peer|-_=>destruct J as[<-|J];[exists r;split;[now left|pose proof(proj2(proj1 Bound))as E;pose proof(proj2(proj1 Other))as E2;change(Yl t base(record_offset spec)=Word(Yo peer))in E2;rewrite Words in E2 by(now left);congruence]|]end.
destruct(IH _ ltac:(eassumption) (fun sp InS=>Words sp(or_intror InS))q J)as(item&I&E);exists item;auto using in_cons.
Qed.
Lemma YIe {F}(s t:state 64 F)hp top r q:Ybl s hp r ->Ybl t top q ->Yo q=Yo r ->YRc s t(Yo r) ->q=r.
Proof.
intros R Q Eq Keep;pose proof R as(Base&Width&Stride&Live).
destruct(YcE s hp _ _ _ _ Live Base Stride _ _(or_introl(conj eq_refl eq_refl)))as(_&_&End).
assert(Kp:forall off,List.In off[0;8;32;40;48;80] ->Yl t(Yo r)off=Yl s(Yo r)off).
{ intros off O;unfold Yl;apply Keep;assert(off+8<=88)by(cbn in O;lia);unfold YD;rewrite Yq by(pose proof(w2n_lt hp);lia);lia. }
assert(D:YEc t(Yo r)=YEc s(Yo r))by(unfold YEc,YQU;repeat rewrite Kp by(cbn;tauto);reflexivity).
rewrite<-(YrX t top q Q),Eq,D;exact(YrX s hp r R).
Qed.
Theorem Yez3 {F}(s t:state 64 F)bs tx msg owns hp old fresh warm(X Y:word 64->N->Prop):Yn s hp ->List.Forall2(YaU s bs)(block_rows++[YaL])old ->List.Forall2(YaU s tx)tx_rows fresh ->List.Forall2(YaU s msg)message_access_rows warm ->Ydn s hp owns((old++fresh)++warm) ->Yj7 s bs tx msg owns X -> (forall b len,X b len ->Y b len) -> (forall spec,List.In spec(block_rows++[YaL]) ->Yl t bs(record_offset spec)=Yl s bs(record_offset spec)) -> (forall spec,List.In spec tx_rows ->Yl t tx(record_offset spec)=Yl s tx(record_offset spec)) -> (forall spec,List.In spec message_access_rows ->Yl t msg(record_offset spec)=Yl s msg(record_offset spec)) -> (forall r q top,List.In r((old++fresh)++warm) ->Yn t top ->Ybl t top q ->Yo q=Yo r ->q=r \/(forall b len,YV q b len ->Y b len)) ->Yj7 t bs tx msg owns Y.
Proof.
intros Hp B T W G Cover Ext Bs Ts Msg Class top os fs ws H B1 T1 W1 G1 a At.
assert(Older:Yi1 bs tx msg((old++fresh)++warm)a ->exists b len,Y b len/\YD b len a).
{ intros A;destruct(Cover hp old fresh warm Hp B T W G a A)as(b&len&Xb&C);exists b,len;auto. }
destruct At as[C|[C|[C|(q&b&len&I&Seg&Cell)]]];[apply Older;now left|apply Older;right;now left|apply Older;right;right;now left|].
assert(Origin:exists r,List.In r((old++fresh)++warm) /\Yo q=Yo r).
{ apply in_app_or in I as[J|J];[apply in_app_or in J as[J|J]|].
- destruct(Yez2 s t bs _ _ _ B B1 Bs q J)as(r&K&E);exists r;split;[apply in_or_app;left;apply in_or_app;auto|exact E].
- destruct(Yez2 s t tx _ _ _ T T1 Ts q J)as(r&K&E);exists r;split;[apply in_or_app;left;apply in_or_app;auto|exact E].
- destruct(Yez2 s t msg _ _ _ W W1 Msg q J)as(r&K&E);exists r;split;[apply in_or_app;auto|exact E]. }
destruct Origin as(r&J&Eq);destruct(Class r q top J H(proj1(proj1 G1 q I))Eq)as[->|New].
- apply Older;right;right;right;exists r,b,len;auto.
- exists b,len;auto.
Qed.
End Q0l.
Module Qb86.
Import Qdq.
Import panLang.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import QfO QaR QQ Qab QT QJ Qr5 Qef.
Open Scope N_scope.
Local Abbreviation body:= (Yh guestFn_get_code).
Import Qas QaD QaJ Qbh QhA Qs2 Qau Qat Qa0 Qbi QcF Qae QZ Qa9 Qaa QaT Qb3 QbE QaQ.
Import lemmas.
Import Qb7j Qas Qaa.
Import alignment.
Import Qs2.
Import SourceSemantics Parameters.
Import Qb7k Qb7l.
Import Qb7s Qb80 QzS QaQ Qas Qaa QcC QdO QAW.
Local Abbreviation allocation:=(YhT false).
Import Qb83 Qb84 ProtectedGlobal QaD Qbh Qbm QbE QaT.
Import QVC QcF QcC QSw Q0l QMF Qrz.
Lemma YUu {F}(s t:state 64 F)bs tx msg owns X:Yj t=Yj s ->Yj7 s bs tx msg owns X ->Yj7 t bs tx msg owns X.
Proof.
intros E Cov hp old fresh warm H B T W G.
apply(Cov hp old fresh warm).
- change(Yn(Yj s)hp);rewrite<-E;exact H.
- change(List.Forall2(YaU(Yj s)bs)(block_rows++[YaL])old);rewrite<-E;exact B.
- change(List.Forall2(YaU(Yj s)tx)tx_rows fresh);rewrite<-E;exact T.
- change(List.Forall2(YaU(Yj s)msg)message_access_rows warm);rewrite<-E;exact W.
- eapply YlZ;[exact G|reflexivity|exact(f_equal(@memaddrs 64 F)(eq_sym E))|exact(f_equal(@be 64 F)(eq_sym E))|].
intros;exact(f_equal(fun z=>memory z _)(eq_sym E)).
Qed.
Lemma Yez4 {F}(s:state 64 F)bs tx msg owns(X Y:word 64->N->Prop): (forall b len,X b len ->Y b len) ->Yj7 s bs tx msg owns X ->Yj7 s bs tx msg owns Y.
Proof. intros Ext C hp os fs ws H B T W G a A;destruct(C hp os fs ws H B T W G a A)as(b&len&Xb&V);exists b,len;auto. Qed.
Theorem Yez5 {F}(s t:state 64 F)bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first rv(X Y:word 64->N->Prop):let owns:=Yai(YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop in mapped s ->Y7 s bs tx msg fence first owns ->registered_scan_tables t bs pl rows n bo arr tx log buf cell dir floor packet(w2n stop-w2n packet)msg fence first owns ->Yj7 s bs tx msg owns X ->(forall b len,X b len ->Y b len) ->(forall h r,Yn t h ->YaB t h r ->Yl t bs 72=Word(Yo r) ->forall b len,YV r b len ->Y b len) ->evaluate(Yh guestFn_record_pre_state_read,s)=(Some(panSem.Return rv),t) ->Yj7 t bs tx msg owns Y.
Proof.
intros owns M(hp&old&fresh&warm&H&A&Max&BL&TL&MF&Fst&Limit&Bs&Ts&B&T&W&Gr&ND&Bounds) (_&h0&parts&records&zones&os&fs&ix&Ptr&Dir&Bt&Tt&Gt&Strong&Rest)Cov Ext Mark Run.
assert(Member:List.In YaL(block_rows++[YaL]))by(apply in_or_app;right;left;reflexivity).
destruct(Ybv s bs _ _ YaL B Member)as(xs&r&ys&Eq&Slot&Wd&Str).
assert(InR:List.In r((old++fresh)++warm))by(apply in_or_app;left;apply in_or_app;left;rewrite Eq;apply in_elt).
destruct(proj1 Gr r InR)as(R&Apart).
destruct(Yp7 s t bs(Yo r)rv(proj1 M)Bs Slot Run)as(en&fin&ret&key&Entry&Exit&Input&Tab&Key&Val&Body).
assert(Ge:Ydn en hp owns((old++fresh)++warm)).
{ eapply YlZ;[exact Gr|reflexivity|exact(f_equal(@memaddrs 64 F)Entry)|exact(f_equal(@be 64 F)Entry)|];intros;exact(f_equal(fun z=>memory z _)Entry). }
pose proof(proj1(proj1 Ge r InR))as Re.
assert(He:Yn en hp)by(change(Yn(Yj en)hp);now rewrite Entry).
assert(Me:mapped en)by(change(mapped(Yj en));now rewrite Entry).
assert(Keep:forall p size a,88<=w2n p ->24<=size ->w2n p+size<=w2n hp -> (forall c k,YV r c k ->YU p size c k) ->YD p size a ->memory t a=memory s a).
{ intros p size a Low Wide End Sep Cell.
change(memory(Yj t)a=memory(Yj s)a);rewrite Exit,<-Entry.
apply(Ylk en fin hp r key(n2w 1)ret Re He Max Me Tab Key Val Body p size a Low Wide End);[|exact Cell].
apply(proj1(YfV(fun c k=>c=p/\k=size)r));[intros c k x len[-> ->]In;exact(Sep x len In)|auto]. }
assert(Record:forall p size a,owns p size ->YD p size a ->memory t a=memory s a).
{ intros p size a O C;destruct(Bounds p size O)as(L&K&End);exact(Keep p size a L K End(fun c k S=>Apart p size c k O S)C). }
assert(BsWord:forall off,off+8<=80 ->Yl t bs off=Yl s bs off).
{ intros off Off;unfold Yl;apply(Record bs 80);[left;left;left;left;auto|unfold YD;rewrite Yq by(pose proof(w2n_lt hp);lia);lia]. }
refine(Yez3 s t bs tx msg owns hp old fresh warm X Y H B T W Gr Cov Ext _ _ _ _).
- intros sp J;apply BsWord;apply in_app_or in J as[J|[<-|[]]];[exact(YjB _ _ block_rows_checked _ J)|reflexivity].
- intros sp J;assert(Off:record_offset sp+8<=72)by(unfold tx_rows in J;cbn[List.In]in J;repeat destruct J as[<-|J];try contradiction;vm_compute;discriminate||reflexivity).
unfold Yl;apply(Record tx 72);[left;left;right;auto|unfold YD;rewrite Yq by(pose proof(w2n_lt hp);lia);lia].
- intros sp J;assert(Off:record_offset sp+8<=176)by(destruct J as[<-|[<-|[]]];vm_compute;discriminate).
unfold Yl;apply(Record fence(w2n first-w2n fence));[left;right;auto|unfold YD;rewrite Yq by(pose proof(w2n_lt hp);lia);lia].
- intros p q top Ip Pt Q Addr;destruct(classical_dec(Yo p=Yo r))as[Same|Different].
+right;destruct(Ybv t bs _ _ YaL Bt Member)as(us&row&vs&Er&SlotT&_).
assert(Old:List.In row os)by(rewrite Er;apply in_elt).
assert(Rt:YaB t h0 row)by(apply Strong;[apply in_or_app;auto|auto]).
pose proof(proj2 Slot)as S0;pose proof(proj2 SlotT)as S1;change(Yl s bs 72=Word(Yo r))in S0;change(Yl t bs 72=Word(Yo row))in S1.
assert(EqR:q=row)by(apply(Yba t top h0 q row Q(YaQ t h0 row Rt));rewrite BsWord in S1 by lia;congruence).
subst q;exact(Mark h0 row Ptr Rt S1).
+left;apply(YIe s t hp top p q(proj1(proj1 Gr p Ip))Q Addr).
intros a Cell;assert(Header:YV p(Yo p)88)by(left;auto).
destruct(proj1(proj1 Gr p Ip))as(Base&Width&Stride&Live).
destruct(YcE s hp _ _ _ _ Live Base Stride _ _ Header)as(L&Size&End).
apply(Keep(Yo p)88);try assumption.
intros c k S;apply(proj2 Gr r p InR Ip ltac:(congruence)_ _ c k Header S).
Qed.
End Qb86.
Module Qb87.
Import QqA.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import lemmas.
Import Parameters.
Import alignment.
Import Qae Qat QaQ QbU Qcv QG QQ QT QN QJ QY Qab QU QdO QavI Qef.
Open Scope N_scope.
Import Qas QaJ Qek QZ Q7I QOQ QeN Qaza Qw6 QfO QaT Qazc Qb5w QMF.
Import ListNotations.
Theorem Yez6 {F}(start en b x u z:state 64 F)bs pl rows n bo arr tx log buf cell dir msg fence first floor owns packet bytes f(vs:list(panSem.v 64))cmd ls rt rv:mapped start ->base_addr start=n2w sourceBase ->reached QG.entry_call start YaY en ->List.In(f,cmd)Yqi ->lookup_code Yi f vs=Some(cmd,(ls,rt)) ->reached YaY en Ybb b ->reached Ybb b YbX x ->reached YbX x cmd u ->evaluate(cmd,u)=(Some(panSem.Return rv),z) ->sourceBase<=w2n msg ->registered_scan_tables u bs pl rows n bo arr tx log buf cell dir floor packet bytes msg fence first owns ->Yak x bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first -> (forall aw,Ya x(strlit "aw")aw ->Yl x tx 16=Word aw) ->YnD x u tx ->forall X,Yj7 u bs tx msg owns X ->Yj7 z bs tx msg owns X.
Proof.
intros M Base Root Target Look Build Scan At Run Low Input Rx Capture Retained.
destruct Input as(Runtime&hp&parts&records&zones&old&fresh&ix&H&Dir&B&T&G&Strong&Sep&Name&Width&Start&Ready&Apart&Scratch&SI&Floor&Limit&Regions&Heat&IX).
assert(Key:forall key,Ya u(strlit "addr")key ->exists r h,Ycg 20(YV r)key/\ Ybl u h r/\Yl u tx 16=Word(Yo r)).
{ intros key K;destruct(YeZG start x u f cmd key bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first(proj1 M) (reached_trans _ _ _ _ _ _ Root(reached_trans _ _ _ _ _ _ Build Scan))Target At K Capture Rx)as(h&r&Ptr&Row&Field&W&Words).
destruct(YeZH x u bs tx msg fence first owns Runtime Retained h r Ptr Row Field W)as(top&Now&Slot);exists r,top;auto. }
pose proof Runtime as(heap&old0&fresh0&warm&Ptr&A&Max&BL&TL&MF&Fst&Limit0&Rest).
unfold Yn in Ptr,H;rewrite H in Ptr;injection Ptr as<-.
destruct(YeZL start en b u z hp dir parts records zones f vs cmd ls rt rv M Base Root Target Look Build(reached_trans _ _ _ _ _ _ Scan At)Run Dir A ltac:(change sourceBase with 2701131776 in Low;lia) (YeZU u tx hp old fresh _ parts records zones T G Sep Key))as(stop&more&rs&zs&Grow&Step&End&Keep).
intros X Cover;destruct(evaluate_invariants _ _ _ _ Run)as(Dom&_&Byte&_).
apply(YeuO u z bs tx msg fence first hp stop owns X Runtime H(proj1 Grow)Dom Byte Cover).
intros os fs ws Block Tr Warm Gr.
assert(Part:forall r,List.In r(os++fs) ->Ybl u hp r).
{ intros r I;exact(proj1(proj1 Gr r(in_or_app _ _ _(or_introl I)))). }
assert(Eb:old=os).
{ apply(Yif u hp hp bs _ _ _ B Block);intros r I;[exact(proj1(proj1 G r(in_or_app _ _ _(or_introl I))))|apply Part;apply in_or_app;now left]. }
assert(Et:fresh=fs).
{ apply(Yif u hp hp tx _ _ _ T Tr);intros r I;[exact(proj1(proj1 G r(in_or_app _ _ _(or_intror I))))|apply Part;apply in_or_app;now right]. }
subst os fs;intros a[C|[C|[C|(r&base&len&I&Seg&C)]]].
- exact(Keep bs 80 a(proj1 Regions)C).
- exact(Keep tx 72 a(proj1(proj2 Regions))C).
- exact(Keep msg 176 a(proj1(proj2 Heat))C).
- apply(Keep base len a);[|exact C]. apply in_app_or in I as[Early|Hot];[exact(Sep r Early base len Seg)|].
exact(YeZQ u hp parts records zones msg(proj2 Heat)ws Warm(fun q J=>proj1(proj1 Gr q(in_or_app _ _ _(or_intror J))))r Hot base len Seg).
Qed.
End Qb87.
Module QvS.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import lemmas.
Import Parameters.
Import alignment.
Import Qat QaQ QT QJ Qab QdO QavI Qef.
Open Scope N_scope.
Import QaT Qas QeN.
Import SiteTracker.
Import Qb7w QVC Qb86 QMF.
Definition Yc3 {F}(s:state 64 F)(bs tx buf arr msg:word 64)owns X:=Yeym s bs tx X/\ X buf 64/\ X(n2w 88)(w2n arr+128-88) /\ YBC s bs X/\ Yj7 s bs tx msg owns X.
Lemma Yvh {F}(s t:state 64 F)bs tx buf arr msg owns X:Yj t=Yj s ->Yc3 s bs tx buf arr msg owns X ->Yc3 t bs tx buf arr msg owns X.
Proof. intros E(Mk&Buf&P&C&Look);exact(conj(Yeyn s t bs tx X E Mk)(conj Buf(conj P(conj(Yeyy s t bs X E C)(YUu s t bs tx msg owns X E Look))))). Qed.
End QvS.
Module Qb88.
Import Qas.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import lemmas.
Import QDG Qat Qa9 Qau Qa0 Qdq QbE QaT Qbm QZ QQ QJ Qab QU QT QpZ.
Open Scope N_scope.
Import Qkv QdO QGd.
Import alignment.
Local Abbreviation union_body:= (Yh guestFn_htab_union_into).
Import QBC QaD Qb3 QJq QlO Qe2 QKz Q0I.
Local Abbreviation setter:= (Yh guestFn_htab_set).
Import QfO Qb4W Q5t Qrz QKz Qab QaT QU.
Theorem Yez7 {F}(s t:state 64 F)bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop addr aw ret:let owns:=Yai(YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop in mapped s ->registered_scan_tables s bs pl rows n bo arr tx log buf cell dir floor packet(w2n stop-w2n packet)msg fence first owns ->Ya s(strlit "addr")addr ->Yl s tx 16=Word aw ->YiB s aw addr ->evaluate(Yh guestFn_record_pre_state_read,s)=(Some(panSem.Return ret),t) ->registered_scan_tables t bs pl rows n bo arr tx log buf cell dir floor packet(w2n stop-w2n packet)msg fence first owns/\ forall b len a,owns b len ->YD b len a ->memory t a=memory s a.
Proof.
intros owns M Inv Addr Aw Indexed Run.
pose proof(proj1 Inv)as(h&os&fs&ws&_&_&_&_&_&_&_&_&Bs&_&Block&_).
assert(Member:List.In YaL(block_rows++[YaL]))by(apply in_or_app;right;left;reflexivity).
destruct(Ybv s bs _ _ YaL Block Member)as(xs&q&ys&Eq& (Slot&_) ).
destruct(Yp7 s t bs(Yo q)ret(proj1 M)Bs Slot Run)as(en&fin&rv&key&Entry&Exit&Input&T&K&V&Body).
unfold Ya in Input,Addr;rewrite Addr in Input;injection Input as<-.
pose proof(YrY s en _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Entry Inv)as Ie.
assert(Me:mapped en)by(change(mapped(Yj en));rewrite Entry;exact M).
assert(D:Yl en bs(record_offset YaL)=Word(Yo q))by(change(Yl(Yj en)bs 72=Word(Yo q));rewrite Entry;exact(proj2 Slot)).
assert(S:Yl en tx 16=Word aw)by(change(Yl(Yj en)tx 16=Word aw);now rewrite Entry).
assert(I:YiB en aw addr)by(change(YiB(Yj en)aw addr);rewrite Entry;exact Indexed).
set(spec:=Build_record_table 16 20 24 32).
assert(InSpec:List.In spec tx_rows)by(right;left;reflexivity).
pose proof(Yeps en fin bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop YaL spec _ aw addr(n2w 1)rv Me Ie Member InSpec eq_refl D S I T K V Body)as Done.
destruct(YZg en _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Ie)as(Runtime&Cat).
destruct(YenH en fin bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop YaL spec _ aw addr(n2w 1)rv Me Runtime Cat Member InSpec eq_refl D S I T K V Body)as(_&Words).
split;[exact(YrY fin t _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Exit Done)|].
intros b len a O Cell;change(memory(Yj t)a=memory(Yj s)a);rewrite Exit,<-Entry;exact(Words b len a O Cell).
Qed.
End Qb88.
Module Qb89.
Import Qas.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import lemmas.
Import QDG Qat Qa9 Qa0 Qdq QaT Qbm QZ QQ QJ Qab QU QT QpZ.
Open Scope N_scope.
Import Qkv QdO QGd.
Import alignment.
Local Abbreviation union_body:= (Yh guestFn_htab_union_into).
Import QBC QaD Qb3 QJq QlO Qe2 QKz Q0I.
Local Abbreviation setter:= (Yh guestFn_htab_set).
Import QfO Qb4W Q5t QKz Qab QaT QU Qb88 Qkt Qc7.
Theorem Yez8 {F} root(start s t:state 64 F)bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop addr aw ret:let owns:=Yai(YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop in let Tables:=fun u=>registered_scan_tables u bs pl rows n bo arr tx log buf cell dir floor packet(w2n stop-w2n packet)msg fence first owns in mapped s ->reached root start block_lookup_tail s ->Tables s ->Ya s(strlit "addr")addr ->Yl s tx 16=Word aw ->YiB s aw addr -> (forall u v r,reached root start after_block_read u ->Tables u ->evaluate(after_block_read,u)=(Some(panSem.Return r),v) ->Tables v) ->evaluate(block_lookup_tail,s)=(Some(panSem.Return ret),t) ->Tables t.
Proof.
intros owns Tables M At Init Arg Slot Row Witness Run.
assert(Transfer:forall u v:state 64 F,Yj v=Yj u ->Tables u ->Tables v).
{ intros u v Eq;exact(YrY u v _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Eq). }
destruct(YqK root start s t addr ret At(proj1 M)Arg Run)as[Eq|(en&fin&before&last&rv&Mark&Entry&In&Exec&Next&_&Visit&RunW&Exit)].
- exact(Transfer s t Eq Init).
- assert(Me:mapped en)by(change(mapped(Yj en));rewrite Entry;exact M).
assert(Se:Yl en tx 16=Word aw)by(change(Yl(Yj en)tx 16=Word aw);now rewrite Entry).
assert(Ie:YiB en aw addr)by(change(YiB(Yj en)aw addr);rewrite Entry;exact Row).
destruct(Yez7 en fin bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop addr aw rv Me(Transfer s en Entry Init)In Se Ie Exec)as(Tf&_).
exact(Transfer last t Exit(Witness before last ret Visit(Transfer fin before Next Tf)RunW)).
Qed.
End Qb89.
Module Qb8A.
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
Import QQ QaX Qae.
Import SourceSemantics.
Import Qbm QaT.
Local Opaque guestAst Yi.
Import lemmas.
Import QZ QU QhI QbY Qab Qat QfS Qa9 Qau.
Import alignment.
Import QbE.
Import alignment.
Import Qb5 QfO QaD QaJ Qas Qb3 QbE QzS Qab QqA Qht.
Local Abbreviation allocation:=(YhT false).
Import Qb44 Qb4V Q0I Qs2.
Theorem Yez9 {F}(s t:state 64 F)bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first spec dst key value ret:let owns:=Yai(YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop in registered_scan_tables s bs pl rows n bo arr tx log buf cell dir floor packet(w2n stop-w2n packet)msg fence first owns ->YbA s msg ->List.In spec(block_rows++[YaL]) ->Yl s bs(record_offset spec)=Word dst ->mapped s ->Ya s(strlit "t")dst ->Ya s(strlit "key")key ->Ya s(strlit "value")value ->evaluate(Yh guestFn_htab_set,s)=(Some(panSem.Return ret),t) ->YbA t msg.
Proof.
intros owns(Rt&hp&parts&records&zones&old&fresh&index&H&Dir&Bl&Tr&G&Strong&Sep&Name&Width&Order&Ready&Apart&Scratch&Rest)Stable Member Slot M T K V Run.
pose proof Rt as(h&os&fs&ws&Ph&Al&Max&BTx&Tx&Fence&After&Top&Bg&Tg&Br&Trow&Warm&Gr&Unique&Bounds).
unfold Yn in Ph,H;rewrite H in Ph;injection Ph as<-.
destruct(Ybv s bs _ _ spec Bl Member)as(xs&q&ys&Eq& (_&Field) &Fmt&Str).
rewrite Slot in Field;injection Field as ->.
assert(Q:List.In q(old++fresh))by(apply in_or_app;left;rewrite Eq;apply in_elt).
assert(Qr:Ybl s hp q)by(exact(proj1(proj1 G q Q))).
pose proof(Ylk s t hp q key value ret Qr H Max M T K V Run)as Keep.
destruct(evaluate_invariants _ _ _ _ Run)as(Dom&_&Byte&_).
refine(Yeoi s t msg hp hp index ws Stable H ltac:(lia)(N.le_refl _)Name(YEl s t ret M Run(Yag false)ltac:(cbn;tauto))Ready Warm(fun r I=>proj1(proj1 Gr r(in_or_app _ _ _(or_intror I))))Dom Byte _ _ _).
- intros a Cell;assert(Interval:owns fence(w2n first-w2n fence))by(left;right;auto).
destruct(Bounds _ _ Interval)as(L&Size&End).
assert(BoundQ:List.In q((os++fs)++ws)).
{ assert(O:old=os)by(apply(Yif s hp hp bs _ _ _ Bl Br);intros r I;[exact(proj1(proj1 G r(in_or_app _ _ _(or_introl I))))|exact(proj1(proj1 Gr r(in_or_app _ _ _(or_introl(in_or_app _ _ _(or_introl I))))))]).
apply in_or_app;left;apply in_or_app;left;rewrite<-O,Eq;apply in_elt. }
apply(Keep _ _ a L Size End(proj1(YfV owns q)(proj2(proj1 Gr q BoundQ))_ _ Interval));unfold YD in*;lia.
- intros b k a Seg Cell;destruct Ready as(L&W&Wide&Live).
destruct(Yh1 s hp _ _ _ _ Live L Wide b k Seg)as(Lb&Min&End).
apply(Keep b k a Lb Min End);[|exact Cell].
apply(proj1(YfV(YV index)q));[|exact Seg].
intros p len c m Is Qs;destruct(Apart c m p len(or_intror(or_intror(ex_intro _ q(conj Q Qs))))Is);[right|left];assumption.
- exact(Yepp s t bs tx msg fence first owns spec _ key value ret Rt Member Slot M T K V Run hp ws Warm(fun r I=>proj1(proj1 Gr r(in_or_app _ _ _(or_intror I))))).
Qed.
End Qb8A.
Module Qb8B.
Import Qas.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import lemmas.
Import QDG Qat Qa9 Qa0 Qdq QbE QaT Qbm QZ QQ QJ Qab QU QT QpZ.
Open Scope N_scope.
Import Qkv QdO QGd.
Import alignment.
Local Abbreviation union_body:= (Yh guestFn_htab_union_into).
Import QBC QaD Qb3 QJq QlO Qe2 QKz Q0I.
Local Abbreviation setter:= (Yh guestFn_htab_set).
Import QfO Qb4W Q5t Qrz QKz Qab QaT QU Qb8A Qht Qb6r.
Theorem YezA {F}(s t:state 64 F)bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop addr ret:let owns:=Yai(YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop in mapped s ->registered_scan_tables s bs pl rows n bo arr tx log buf cell dir floor packet(w2n stop-w2n packet)msg fence first owns ->YbA s msg ->Ya s(strlit "addr")addr ->evaluate(Yh guestFn_record_pre_state_read,s)=(Some(panSem.Return ret),t) ->YbA t msg.
Proof.
intros owns M Inv Stable Addr Run.
pose proof(proj1 Inv)as(h&os&fs&ws&_&_&_&_&_&_&_&_&Bs&_&Block&_).
assert(Member:List.In YaL(block_rows++[YaL]))by(apply in_or_app;right;left;reflexivity).
destruct(Ybv s bs _ _ YaL Block Member)as(xs&q&ys&Eq& (Slot&_) ).
destruct(Yp7 s t bs(Yo q)ret(proj1 M)Bs Slot Run)as(en&fin&rv&key&Entry&Exit&Input&T&K&V&Body).
unfold Ya in Input,Addr;rewrite Addr in Input;injection Input as<-.
pose proof(YrY s en _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Entry Inv)as Ie.
assert(Me:mapped en)by(change(mapped(Yj en));rewrite Entry;exact M).
assert(D:Yl en bs(record_offset YaL)=Word(Yo q))by(change(Yl(Yj en)bs 72=Word(Yo q));rewrite Entry;exact(proj2 Slot)).
apply(YmU fin t msg Exit).
exact(Yez9 en fin bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first YaL _ addr(n2w 1)rv Ie(YmU s en msg Entry Stable)Member D Me T K V Body).
Qed.
End Qb8B.
Module Qb8C.
Import Qas Qai Qaa.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ Qaf QaM Qdc ProtectedGlobal.
Open Scope N_scope.
Import Parameters.
Import QQ QaX QG.
Import SourceSemantics.
Import Qah QaT Qaa QG.
Local Opaque guestAst Yi.
Import lemmas.
Import Qaw QZ Qaa QhI Qan QbY Qab Qat QfS Qa9 Qau.
Import alignment.
Import QbO QbE QhW Qh9 Qc1 Qc7.
Import alignment.
Import QfO QaD Qas Qb3 Q7I Qbh QaT QZ Qaa QbE.
Theorem YezB input ctxt s0 k en last lower bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop nib rv:let owns:=Yai(YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop in evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in reached QG.entry_call start after_block_read en ->FLOOKUP(globals en)YaF=Some(ValWord nib) ->let lo:=N.max(w2n nib+64)(w2n YG)in lo<=w2n bs ->lo<=floor ->lo<=w2n arr+128 ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->registered_scan_tables en bs pl rows n bo arr tx log buf cell dir floor packet(w2n stop-w2n packet)msg fence first owns ->evaluate(after_block_read,en)=(Some(panSem.Return rv),last) ->lower<=clock last ->YnD en last tx/\forall b len a,owns b len ->YD b len a ->lo<=w2n a ->memory last a=memory en a.
Proof.
intros owns D start At Nib lo L F I U P Inv Run Time.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YQ guestAst _ s0 D)]).
pose proof(Yaa _ _ _ D)as Base;pose proof(YN _ _(proj1 M)_ _ At)as C.
destruct(proj1 Inv)as(hp&os&fs&ws&Hp&Al&Hi&BsFit&TxFit&MF&Fst&Top&Bg&Tg&Br&Tr&Warm&Gr&ND&Bounds).
assert(Old:forall x,lo<=w2n x ->w2n x+8<=w2n hp ->memory last x=memory en x).
{ intros x Low End;apply(YkW en last x rv C);[|exact Run].
apply(initialized_witness_word input ctxt s0 k en last hp nib x lower rv D At Hp Hi End Nib);unfold lo in*;try assumption;lia. }
split.
- split.
+unfold Yl;apply Old;rewrite Yq by(pose proof(w2n_lt hp);lia);lia.
+intros aw Slot off InOff;set(peer:=Build_record_table 16 20 24 32).
destruct(Ybv en tx _ _ peer Tr ltac:(right;left;reflexivity))as(xs&q&ys&Eq& (_&Field) &W&Stride).
change(Yl en tx 16=Word(Yo q))in Field;rewrite Slot in Field;injection Field as ->.
assert(Q:List.In q((os++fs)++ws))by(apply in_or_app;left;apply in_or_app;right;rewrite Eq;apply in_elt).
destruct(proj1 Gr q Q)as((V&Wd&Wide&Live) &Apart).
assert(Seg:YV q(Yo q)88)by(left;auto).
destruct(YcE en hp _ _ _ _ Live V Wide _ _ Seg)as(Lb&Min&End).
assert(Prefix:owns(n2w 88)(w2n bs+80-88)).
{ left;left;left;unfold YbE;right;right;right;right;right;auto. }
pose proof(Apart _ _ _ _ Prefix Seg)as Clear;unfold YU in Clear;change(w2n(n2w 88:word 64))with 88 in Clear.
assert(Off:off+8<=88)by(cbn in InOff;lia). unfold Yl;apply Old;rewrite Yq by(pose proof(w2n_lt hp);lia);lia.
- intros b len a B[L0 E]Lo;destruct(Bounds b len B)as(_&_&End);apply Old;lia.
Qed.
End Qb8C.
Module Qb8D.
Import Qas.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import lemmas.
Import QDG Qat Qa9 Qau Qa0 Qdq QbE QaT Qbm QZ QQ QJ Qab QU QT QpZ.
Open Scope N_scope.
Import Qkv QdO QGd.
Import alignment.
Local Abbreviation union_body:= (Yh guestFn_htab_union_into).
Import QBC QaD Qb3 QJq QlO Qe2 QKz Q0I.
Local Abbreviation setter:= (Yh guestFn_htab_set).
Import QfO Qb4W Q5t Qrz QKz Qab QaT QU Qb6t Q7I.
Theorem YezC {F}(s t:state 64 F)bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop addr ret:let owns:=Yai(YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop in mapped s ->registered_scan_tables s bs pl rows n bo arr tx log buf cell dir floor packet(w2n stop-w2n packet)msg fence first owns ->Ya s(strlit "addr")addr ->evaluate(Yh guestFn_record_pre_state_read,s)=(Some(panSem.Return ret),t) ->YnD s t tx/\forall b len a,owns b len ->YD b len a ->memory t a=memory s a.
Proof.
intros owns M Inv Addr Run.
pose proof(proj1 Inv)as(h&os&fs&ws&_&_&_&_&_&_&_&_&Bs&_&Block&_).
assert(Member:List.In YaL(block_rows++[YaL]))by(apply in_or_app;right;left;reflexivity).
destruct(Ybv s bs _ _ YaL Block Member)as(xs&q&ys&Eq& (Slot&_) ).
destruct(Yp7 s t bs(Yo q)ret(proj1 M)Bs Slot Run)as(en&fin&rv&key&Entry&Exit&Input&T&K&V&Body).
unfold Ya in Input,Addr;rewrite Addr in Input;injection Input as<-.
pose proof(YrY s en _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Entry Inv)as Ie.
assert(Me:mapped en)by(change(mapped(Yj en));rewrite Entry;exact M).
assert(D:Yl en bs(record_offset YaL)=Word(Yo q))by(change(Yl(Yj en)bs 72=Word(Yo q));rewrite Entry;exact(proj2 Slot)).
destruct(YexN en fin bs pl rows n bo arr tx log buf msg fence first packet stop YaL _ addr(n2w 1)rv Member D T K V Me(proj1 Ie)Body)as((Aw&Fields) &Kept).
split.
- split.
+change(Yl(Yj t)tx 16=Yl(Yj s)tx 16);rewrite Exit,<-Entry;exact Aw.
+intros aw AwSlot off I;change(Yl(Yj t)aw off=Yl(Yj s)aw off);rewrite Exit,<-Entry;refine(Fields aw _ off I).
change(Yl(Yj en)tx 16=Word aw);rewrite Entry;exact AwSlot.
- intros b len a O Cell;change(memory(Yj t)a=memory(Yj s)a);rewrite Exit,<-Entry;exact(Kept b len a O Cell).
Qed.
End Qb8D.
Module Qb8E.
Import Qas Qai.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ QaM Qag Qdc ProtectedGlobal.
Open Scope N_scope.
Import Parameters.
Import QQ QaX QG Qae.
Import SourceSemantics.
Import Qac Qah QaT QG.
Local Opaque guestAst Yi.
Import lemmas.
Import Qac QhI Qan Qcw Qag QbY Qab Qat QfS Qa9 Qau.
Import alignment.
Import Qcw QhW Qh9 Qc1 Qc7.
Import alignment.
Import QaD Qas Qb3 Qxc Qb49 Qb7n Qlq QEZ QsF QdO Qb82 QeH.
Theorem YezD input ctxt s0 k en last lower bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop nib rv(X:word 64->N->Prop)out prefix:let owns:=Yai(YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop in evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in reached QG.entry_call start after_block_read en ->FLOOKUP(globals en)YaF=Some(ValWord nib) ->let lo:=N.max(w2n nib+64)(w2n YG)in lo<=w2n bs ->lo<=floor ->lo<=w2n arr+128 ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->X(n2w 88)prefix ->lo<=88+prefix ->Yd2 en bs pl rows n bo arr tx log buf cell dir floor packet(w2n stop-w2n packet)msg fence first owns(YyT X en dir out) ->evaluate(after_block_read,en)=(Some(panSem.Return rv),last) ->lower<=clock last ->Yd2 last bs pl rows n bo arr tx log buf cell dir floor packet(w2n stop-w2n packet)msg fence first owns(YyT X last dir out).
Proof.
intros owns D start At Nib lo L F I U P Xprefix EndPrefix Init Run Time.
pose proof(YdV en _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Init)as Plain.
pose proof(Yep3 input ctxt s0 k en last lower bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop nib rv D At Nib L F I U P Plain Run Time)as Final.
destruct Init as(Runtime&hp&parts&records&zones&old&fresh&ix&H&Dir&B&T&G&Strong&Sep&Name&Width&Start&Ready&Apart&Scratch&SI&Floor&Limit&Regions& (Heat&origin&registry&R&Group&Accounts&Private) &IX).
destruct Accounts as(_&Addr&AC);destruct(YGp en hp dir _ _ AC)as(ks&ns&ord&half&AT).
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YQ guestAst _ s0 D)).
pose proof(path_mapped _ _ _ _ M At)as Me;pose proof(proj2 Group)as(_&_&_&_&_&_&Al&Max).
destruct(Yie after_block_read en last(w2n hp)rv(proj1 Me)eq_refl eq_refl eq_refl(ex_intro _ hp(conj H(conj(N.le_refl _)Max)))Run)as(next&Hn&Grow).
pose proof(proj1 Final)as(other&os&fs&ws&Other&Align&Hi&_).
assert(E:other=next)by(unfold Yn in Other,Hn;rewrite Hn in Other;now injection Other);subst other.
destruct(evaluate_invariants _ _ _ _ Run)as(Dom&_&Byte&_).
pose proof(Yao _ _(proj1 witness_accounts_key)(after_block_read,en) (proj1 Me) (proj2 witness_accounts_key)_ _ Run)as Gl.
refine(YeyV X origin en last hp registry R out dir ks ns ord half parts records zones bs pl rows n bo arr tx log buf cell floor packet _ msg fence first owns Group Private Dir Addr Me AT(ex_intro _ next(conj Hn(conj Align Grow)))_ Dom Byte Gl Final).
assert(Lower:YxE dir records zones lo)by(destruct Floor as(Lo&Recs&Zones);split;[lia|split;[intros ad Member;specialize(Recs ad Member);lia|intros ad j p len Member Z;specialize(Zones ad j p len Member Z);lia]]).
intros b len a Phys Cell0;pose proof(Yeyv X origin en hp dir registry R ks ns ord half parts records zones out lo prefix Group AT Dir Lower Xprefix EndPrefix b len Phys)as Lo.
destruct(YeyU X origin en hp dir registry R ks ns ord half parts records zones out Group AT Dir b len Phys)as(_&_&End).
apply(YkW en last a rv(proj1 Me));[|exact Run].
apply(initialized_witness_word input ctxt s0 k en last hp nib a lower rv D At H Max ltac:(unfold YD in Cell0;lia)Nib);unfold lo,YD in*;try assumption;lia.
Qed.
End Qb8E.
Module Qb8F.
Import Qas.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import lemmas.
Import QDG QhP Qat Qa9 Qau Qae Qa0 Qdq QbE QaT Qbm QZ QQ QJ Qab QU Qad QT Qag QpZ.
Open Scope N_scope.
Import Qkv QdO Qb5 QcC QGd.
Import alignment.
Local Abbreviation union_body:= (Yh guestFn_htab_union_into).
Import QBC QaR QaD QLc Qawl QcF QcC Qb3 QKz Qax3 Qek.
Local Abbreviation setter:= (Yh guestFn_htab_set).
Lemma block_set_keeps_records:forallb(fun key=>forallb(entry_ok key YeGI)(functions guestAst) &&keeps_key key YeGI setter)[strlit "bs";strlit "ts";Yag false]=true.
Proof. vm_compute;reflexivity. Qed.
Theorem YezE {F}(s t:state 64 F)bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop br tr dst src key value ret:let owns:=Yai(YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop in mapped s ->Y7 s bs tx msg fence first owns ->YAv s bs pl rows n bo arr tx log buf cell dir floor packet(w2n stop-w2n packet) ->List.In br(block_rows++[YaL]) ->List.In tr tx_rows ->record_key_size br=record_key_size tr ->Yl s bs(record_offset br)=Word dst ->Yl s tx(record_offset tr)=Word src ->YiB s src key ->Ya s(strlit "t")dst ->Ya s(strlit "key")key ->Ya s(strlit "value")value ->evaluate(setter,s)=(Some(panSem.Return ret),t) -> (exists hp top r q,Yn s hp/\Yn t top/\aligned 3 top/\w2n hp<=w2n top<=w2n Yy/\YaB s hp r/\YaB t top q/\Yo r=dst/\Yo q=dst/\(q=r \/w2n hp<=w2n(array_keys(table_arrays_at q)))) /\ forall b len x,owns b len ->YD b len x ->memory t x=memory s x.
Proof.
intros owns M(hp&old&fresh&warm&Ptr&A&Max&BL&TL&MF&Fst&Limit&Bs&Ts&Block&Tx&Warm&Gr&ND&Bounds) (h&parts&records&zones&os&fs&index&H&_&CatalogB&_&_&Strong&_)Bin Tin Width D S Row ArgD Key Val Run.
unfold Yn in H,Ptr;rewrite Ptr in H;injection H as<-.
destruct(Ybv s bs _ _ br Block Bin)as(pre&target&post&Old& ((_&Dptr) &Dw&_)).
destruct(Ybv s tx _ _ tr Tx Tin)as(before&source&after&Fresh& ((_&Sptr) &Sw&_)).
rewrite D in Dptr;injection Dptr as Di;rewrite S in Sptr;injection Sptr as Si.
set(tail:=post++fresh++warm).
assert(Eq:(old++fresh)++warm=pre++target::tail)by(unfold tail;rewrite Old;repeat rewrite<-app_assoc;reflexivity).
assert(Peer:List.In source(pre++tail))by(unfold tail;rewrite Fresh;repeat rewrite in_app_iff;cbn[List.In];tauto).
rewrite Eq in Gr,ND.
destruct(YeGA s bs _ _ br CatalogB Bin)as(q&I& (_&Slot) &_).
rewrite D in Slot;injection Slot as Match.
pose proof(Strong q(in_or_app _ _ _(or_introl I))(or_introl I))as Rq.
pose proof(proj1(proj1 Gr target ltac:(apply in_elt)))as Rt.
assert(q=target)by(apply(Yba s hp hp q target(YaQ s hp q Rq)Rt);congruence);subst q;clear I.
assert(SourceMember:List.In source(pre++target::tail))by(exact(proj2(middle_members pre tail target source)(or_intror Peer))).
destruct(YeGi s hp owns(pre++tail)target source key(proj1(proj1 Gr source SourceMember))Peer ltac:(congruence)ltac:(congruence))as(Fit&Q).
destruct(YeGp s t hp owns pre target tail key value ret M ltac:(congruence)Key Val ND Bounds Q Fit Ptr A Max Rq Gr Run)as(top&arrays&P&Al&Span&Origin&Ready&Group&Keep).
assert(W:forall b len a,owns b len ->YD b len a ->memory t a=memory s a)by(intros b len a O Cell;exact(Keep b len a(or_introl O)Cell)).
split;[|exact W].
exists hp,top,target,(Yd7 target arrays).
exact(conj Ptr(conj P(conj Al(conj Span(conj Rq(conj Ready(conj(eq_sym Di)(conj(eq_sym Di)Origin)))))))).
Qed.
End Qb8F.
Module Qb8G.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import QfO QQ Qab QT QJ Qr5 Qef.
Open Scope N_scope.
Local Abbreviation body:= (Yh guestFn_get_code).
Import Qas QaD QhA Qs2 Qau Qat Qa0 QcF Qae QZ Qa9 QaT QU Qb3 QbE QaQ.
Import lemmas.
Import Qb7j Qas.
Import alignment.
Import Qs2.
Import SourceSemantics Parameters.
Import Qag QES Qb7k Qb7l Qb7n QsF.
Import Qb7s Qb80 QzS QaQ Qas QcC QdO Qb7o QAW Qb7p Qlq QEZ.
Local Abbreviation allocation:=(YhT false).
Import Qb8F Qb4W Qbm QKz Qs2.
Theorem YezF {F}(s t:state 64 F)bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first br tr dst src key value rv(X:word 64->N->Prop)out:let owns:=Yai(YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop in let Y:=Ygb s t X in mapped s ->Yd2 s bs pl rows n bo arr tx log buf cell dir floor packet(w2n stop-w2n packet)msg fence first owns(YyT X s dir out) -> (forall h r,Yn s h ->YaB s h r ->Yo r=dst ->forall c k,YV r c k ->X c k) ->List.In br(block_rows++[YaL]) ->List.In tr tx_rows ->record_key_size br=record_key_size tr ->Yl s bs(record_offset br)=Word dst ->Yl s tx(record_offset tr)=Word src ->YiB s src key ->Ya s(strlit "t")dst ->Ya s(strlit "key")key ->Ya s(strlit "value")value ->evaluate(Yh guestFn_htab_set,s)=(Some(panSem.Return rv),t) ->Yd2 t bs pl rows n bo arr tx log buf cell dir floor packet(w2n stop-w2n packet)msg fence first owns(YyT Y t dir out) /\ (forall b len a,owns b len ->YD b len a ->memory t a=memory s a) /\exists top q,Yn t top/\YaB t top q/\Yo q=dst/\forall b len,YV q b len ->Y b len.
Proof.
intros owns Y M Init Cov Bin Tin Size D S Indexed Tab Key Val Run.
pose proof(YdV s _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Init)as Plain.
pose proof(Yeps s t bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop br tr dst src key value rv M Plain Bin Tin Size D S Indexed Tab Key Val Run)as Final.
destruct(YZg s _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Plain)as(Rt&Cat).
destruct(YezE s t bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop br tr dst src key value rv M Rt Cat Bin Tin Size D S Indexed Tab Key Val Run)as((h&top&r&q&Ph&Hit&A&Grow&Ready&New&Id&IdT&Origin) &W).
destruct Init as(Runtime&hp&parts&records&zones&old&fresh&ix&H&Dir&B&T&G&Strong&Sep&Name&Width&Start&IxReady&IXapart&Scratch&SI&Floor&Limit&Regions& (Heat&origin&registry&R&Group&Accounts&Private) &IX).
assert(E:hp=h)by(unfold Yn in H,Ph;rewrite H in Ph;now injection Ph);subst h.
destruct Accounts as(_&Addr&AC);destruct(YGp s hp dir _ _ AC)as(ks&ns&ord&half&AT).
destruct(Ybv s bs _ _ br B Bin)as(xs&item&ys&Eq&Bind&_).
assert(InR:List.In item(old++fresh))by(apply in_or_app;left;rewrite Eq;apply in_elt).
assert(Er:r=item)by(apply(Yba s hp hp r item(YaQ s hp r Ready)(proj1(proj1 G item InR)));pose proof(proj2 Bind)as Fd;change(Yl s bs(record_offset br)=Word(Yo item))in Fd;congruence).
subst item.
destruct(evaluate_invariants _ _ _ _ Run)as(Dom&_&Byte&_).
assert(Names:FLOOKUP(globals t)(strlit "bal_accounts")=FLOOKUP(globals s)(strlit "bal_accounts"))by(exact(Yao _ _(proj1 accounts_key_preserved)(Yh guestFn_htab_set,s)(proj1 M)ltac:(vm_compute;reflexivity)_ _ Run)).
split.
- refine(YeyX X Y origin s t hp registry R out dir ks ns ord half parts records zones bs pl rows n bo arr tx log buf cell floor packet _ msg fence first owns Group Private Dir Addr M AT(ex_intro _ top(conj Hit(conj A Grow)))_ Dom Byte Names Final(fun top T=>Yeya s t hp top X H T)).
intros b len a Phys Cell0;destruct(YeyU X origin s hp dir registry R ks ns ord half parts records zones out Group AT Dir b len Phys)as(L&Width0&End).
apply(Ylk s t hp r key value rv(YaQ s hp r Ready)H ltac:(lia)M ltac:(now rewrite Id)Key Val Run b len a L Width0 End);[|exact Cell0].
apply(proj1(YfV(fun c k=>c=b/\k=len)r));[|auto].
intros c k p size(-> & ->)Piece;exact(YWw X origin s hp dir registry R ks ns ord half parts records zones out p size Group AT Dir(Cov hp r H Ready Id p size Piece)(Sep r InR p size Piece)b len Phys).
- split;[exact W|]. exists top,q;refine(conj Hit(conj New(conj IdT _))).
exact(Yeyb s t hp top X r q H Hit New(eq_trans IdT(eq_sym Id))Origin(Cov hp r H Ready Id)).
Qed.
End Qb8G.
Module Qb8H.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import QfO QQ Qab QT QJ Qr5 Qef.
Open Scope N_scope.
Local Abbreviation body:= (Yh guestFn_get_code).
Import Qas QaD Qbh QhA Qs2 Qau Qat QcF Qae QZ Qa9 Qaa QaT QU Qb3 QbE QaQ.
Import lemmas.
Import Qb7j Qas Qaa.
Import alignment.
Import Qs2.
Import SourceSemantics Parameters.
Import Qb7k Qb7l.
Import Qb7s Qb80 QzS QaQ Qas Qaa QcC QdO QAW Qb5.
Local Abbreviation allocation:=(YhT false).
Import Qbm Qs2 Qb8G Qrz QcF Q0I.
Theorem YezG {F}(s t:state 64 F)bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first addr rv:let owns:=Yai(YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop in mapped s ->registered_scan_tables s bs pl rows n bo arr tx log buf cell dir floor packet(w2n stop-w2n packet)msg fence first owns ->Ya s(strlit "addr")addr ->evaluate(Yh guestFn_record_pre_state_read,s)=(Some(panSem.Return rv),t) ->forall h r,Yn t h ->YaB t h r ->FLOOKUP(globals t)(Yag false)=Some(ValWord(Yo r)) ->exists hp,Yn s hp/\YaB s hp r/\FLOOKUP(globals s)(Yag false)=Some(ValWord(Yo r)).
Proof.
intros owns M Plain Addr Run top row Pt Rt EndName.
pose proof(proj1 Plain)as(h0&os&fs&ws&Hh&Al&Max&BL&TL&MF&Fst&Limit0&Bs&_).
destruct Plain as(Runtime&hp&parts&records&zones&old&fresh&ix&H&Dir&B&T&G&Strong&Sep&Name&Width&Start&Ready&IXapart&Scratch&SI&Floor&Limit&Regions&Heat&IX).
assert(E:hp=h0)by(unfold Yn in H,Hh;rewrite H in Hh;now injection Hh);subst h0.
assert(Member:List.In YaL(block_rows++[YaL]))by(apply in_or_app;right;left;reflexivity).
destruct(Ybv s bs _ _ YaL B Member)as(xs&q&ys&Eq&Slot&W&Str).
assert(InQ:List.In q(old++fresh))by(apply in_or_app;left;rewrite Eq;apply in_elt).
assert(Old:List.In q old)by(rewrite Eq;apply in_elt).
pose proof(Strong q InQ(or_introl Old))as Rq.
destruct(Yp7 s t bs(Yo q)rv(proj1 M)Bs Slot Run)as(en&fin&ret&key&Entry&Exit&Input&Tab&K&V&Body).
assert(Me:mapped en)by(change(mapped(Yj en));rewrite Entry;exact M).
assert(Pe:Yn en hp)by(change(Yn(Yj en)hp);now rewrite Entry).
assert(Re:YaB en hp q)by(change(YaB(Yj en)hp q);rewrite Entry;exact Rq).
assert(Index:YaB en hp ix)by(change(YaB(Yj en)hp ix);rewrite Entry;exact Ready).
assert(Names:FLOOKUP(globals t)(Yag false)=FLOOKUP(globals s)(Yag false)).
{ change(FLOOKUP(globals(Yj t))(Yag false)=FLOOKUP(globals(Yj s))(Yag false)).
rewrite Exit,<-Entry;apply(YEl en fin ret Me Body);cbn;tauto. }
rewrite Names,Name in EndName;injection EndName as Id.
assert(Away:Yau(YV ix)q).
{ apply YCx;intros b len c k S I;exact(IXapart b len c k(or_intror(or_intror(ex_intro _ q(conj InQ S))))I). }
assert(Kp:forall off,List.In off[0;8;32;40;48;80] ->Yl t(Yo ix)off=Yl s(Yo ix)off).
{ intros off O;change(Yl(Yj t)(Yo ix)off=Yl(Yj s)(Yo ix)off);rewrite Exit,<-Entry.
set(tab:=Yo ix);assert(Seg:YV ix tab 88)by(left;auto).
destruct(YaQ en hp ix Index)as(L&W0&Wide&Live);destruct(YcE en hp _ _ _ _ Live L Wide tab 88 Seg)as(Low&Size&End).
unfold Yl;apply(Ylk en fin hp q key(n2w 1)ret(YaQ en hp q Re)Pe Max Me Tab K V Body tab 88 _ Low Size End(proj1(YfV _ _)Away _ _ Seg)).
assert(off+8<=88)by(cbn in O;lia);unfold YD;rewrite Yq by(pose proof(w2n_lt hp);lia);lia. }
assert(D:YEc t(Yo ix)=YEc s(Yo ix))by(unfold YEc,YQU;repeat rewrite Kp by(cbn;tauto);reflexivity).
assert(E:row=ix)by(rewrite<-(YrX t top row(YaQ t top row Rt)),<-Id,D;exact(YrX s hp ix(YaQ s hp ix Ready))).
subst row;exists hp;auto.
Qed.
End Qb8H.
Module Qb8I.
Import Qas Qai Qaa.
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
Import QQ QaX QG Qae.
Import SourceSemantics.
Import Qah QaT Qaa QG.
Local Opaque guestAst Yi.
Import lemmas.
Import QZ Qaa QhI Qan Qag QbY Qab Qat QfS QbV Qa9.
Import alignment.
Import QhW Qh9 Qc1 Qc7.
Import alignment.
Import QGw QfO QaD Qas Qb3 QdO QcF QcC QbV Qb5.
Lemma YezH {F}(s t:state 64 F)(lo:N)(hp tab:word 64):lo<=w2n tab ->w2n tab+88<=w2n hp -> (forall x,lo<=w2n x ->w2n x+8<=w2n hp ->memory t x=memory s x) ->YEc t tab=YEc s tab.
Proof.
intros Low End Keep;assert(Fields:forall i,i+8<=88 ->Yl t tab i=Yl s tab i).
{ intros i Fit;unfold Yl;apply Keep;rewrite Yq by(pose proof(w2n_lt hp);lia);lia. }
unfold YEc,YQU;repeat rewrite Fields by lia;reflexivity.
Qed.
Theorem YezI input ctxt s0 k en last lower bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop nib rv:let owns:=Yai(YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop in evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in reached QG.entry_call start after_block_read en ->FLOOKUP(globals en)YaF=Some(ValWord nib) ->let lo:=N.max(w2n nib+64)(w2n YG)in lo<=w2n bs ->lo<=floor ->lo<=w2n arr+128 ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->registered_scan_tables en bs pl rows n bo arr tx log buf cell dir floor packet(w2n stop-w2n packet)msg fence first owns ->evaluate(after_block_read,en)=(Some(panSem.Return rv),last) ->lower<=clock last ->forall h r,Yn last h ->YaB last h r ->FLOOKUP(globals last)(Yag false)=Some(ValWord(Yo r)) ->exists hp,Yn en hp/\YaB en hp r/\FLOOKUP(globals en)(Yag false)=Some(ValWord(Yo r)).
Proof.
intros owns D start At Nib lo L F I U P Init Run Time h r H R NameT.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YQ guestAst _ s0 D)).
pose proof(YN _ _(proj1 M)_ _ At)as C.
destruct Init as(Runtime&hp&parts&records&zones&old&fresh&ix&Ptr&Dir&B&T&G&Strong&Sep&Name&Width&Start&Ready&Rest).
pose proof Runtime as(heap&os&fs&ws&Hh&A&Max&_).
assert(E:heap=hp)by(unfold Yn in Ptr,Hh;rewrite Ptr in Hh;now injection Hh);subst heap.
rewrite(Yao _ _(proj1 witness_preserves_index)(after_block_read,en)C(proj2 witness_preserves_index)_ _ Run)in NameT.
change(FLOOKUP(globals en)(Yag false)=Some(ValWord(Yo r)))in NameT.
rewrite Name in NameT;injection NameT as Eq.
assert(End:w2n(Yo ix)+88<=w2n hp)by(exact(proj2(Ydw en hp ix _ _ Ready(or_introl(conj eq_refl eq_refl))))).
assert(Old:forall x,lo<=w2n x ->w2n x+8<=w2n hp ->memory last x=memory en x).
{ intros x Low End0;apply(YkW en last x rv C);[|exact Run].
apply(initialized_witness_word input ctxt s0 k en last hp nib x lower rv D At Ptr Max End0 Nib);unfold lo in*;try assumption;lia. }
assert(Er:r=ix)by(rewrite<-(YrX last h r(YaQ last h r R)),<-Eq, (YezH en last lo hp(Yo ix)ltac:(lia)End Old);exact(YrX en hp ix(YaQ en hp ix Ready))).
subst r;exists hp;auto.
Qed.
End Qb8I.
Module Qb8J.
Import Qas Qai Qaa.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ Qaf QaM Qdc ProtectedGlobal.
Open Scope N_scope.
Import Parameters.
Import QQ QaX QG Qae.
Import SourceSemantics.
Import Qah Qbm QaT Qaa QG.
Local Opaque guestAst Yi.
Import lemmas.
Import QZ Qaa QhI Qan QbY Qab Qat QfS QbV Qa9.
Import alignment.
Import Qc2 QbO QbE QhW Qh9 Qc1 Qc7.
Import alignment.
Import QfO QaD Qas Qb3 QdO QcF QcC QbV Qb8I QbE QaT Qbm.
Theorem YezJ input ctxt s0 k en last lower bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop nib rv:let owns:=Yai(YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop in evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in reached QG.entry_call start after_block_read en ->FLOOKUP(globals en)YaF=Some(ValWord nib) ->let lo:=N.max(w2n nib+64)(w2n YG)in lo<=w2n bs ->lo<=floor ->lo<=w2n arr+128 ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->registered_scan_tables en bs pl rows n bo arr tx log buf cell dir floor packet(w2n stop-w2n packet)msg fence first owns ->evaluate(after_block_read,en)=(Some(panSem.Return rv),last) ->lower<=clock last ->forall h r,Yn last h ->YaB last h r ->Yl last bs 72=Word(Yo r) ->exists hp,Yn en hp/\YaB en hp r/\Yl en bs 72=Word(Yo r).
Proof.
intros owns D start At Nib lo L F I U P Init Run Time h r H R NameT.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YQ guestAst _ s0 D)).
pose proof(YN _ _(proj1 M)_ _ At)as C.
destruct Init as(Runtime&hp&parts&records&zones&old&fresh&ix&Ptr&Dir&B&T&G&Strong&Sep&Name&Width&Start&Ready&Rest).
pose proof Runtime as(heap&os&fs&ws&Hh&A&Max&_).
assert(E:heap=hp)by(unfold Yn in Ptr,Hh;rewrite Ptr in Hh;now injection Hh);subst heap.
assert(Old:forall x,lo<=w2n x ->w2n x+8<=w2n hp ->memory last x=memory en x).
{ intros x Low End0;apply(YkW en last x rv C);[|exact Run].
apply(initialized_witness_word input ctxt s0 k en last hp nib x lower rv D At Ptr Max End0 Nib);unfold lo in*;try assumption;lia. }
assert(Member:List.In YaL(block_rows++[YaL]))by(apply in_or_app;right;left;reflexivity).
destruct(Ybv en bs _ _ YaL B Member)as(xs&q&ys&Eq&Slot&W&Str).
assert(InQ:List.In q old)by(rewrite Eq;apply in_elt);assert(InAll:List.In q(old++fresh))by(apply in_or_app;now left).
pose proof(Strong q InAll(or_introl InQ))as Rq;pose proof(proj2 Slot)as Field;change(Yl en bs 72=Word(Yo q))in Field.
destruct Runtime as(heap0&os0&fs0&ws0&Ptr0&_&_&BL&TL&MF&Fst&Limit0&_).
assert(E:heap0=hp)by(unfold Yn in Ptr0,Ptr;rewrite Ptr in Ptr0;now injection Ptr0);subst heap0.
assert(Kept:Yl last bs 72=Yl en bs 72)by(unfold Yl;apply Old;rewrite Yq by(pose proof(w2n_lt hp);lia);lia).
assert(EqR:Yo q=Yo r)by congruence.
assert(Seg:YV q(Yo q)88)by(left;auto).
assert(Own:YdP(YbE bs pl rows n log bo arr(BuilderKeyBuffer buf)tx)tx(n2w 88)(w2n bs+80-88)).
{ left;unfold YbE;right;right;right;right;right;auto. }
pose proof(proj2(proj1 G q InAll)_ _ _ _ Own Seg)as Away;change(88+(w2n bs+80-88)<=w2n(Yo q) \/w2n(Yo q)+88<=88)in Away.
assert(End:w2n(Yo q)+88<=w2n hp)by(exact(proj2(Ydw en hp q _ _ Rq Seg))).
assert(Er:r=q)by(rewrite<-(YrX last h r(YaQ last h r R)),<-EqR, (YezH en last lo hp(Yo q)ltac:(pose proof(proj1 Rq);unfold sourceBase in*;lia)End Old);exact(YrX en hp q(YaQ en hp q Rq))).
subst r;exists hp;auto.
Qed.
End Qb8J.
Module Qb8K.
Import Base Classical.
Import words.
Import panSem.
Import QdO Qbh QaT QaR Qae QaQ Qau Qa9 Qat.
Open Scope N_scope.
Import QMF Qb5w.
Theorem YezK {F}(s t:state 64 F)bs tx msg fence first owns buf(X:word 64->N->Prop):Y7 s bs tx msg fence first owns ->owns buf 64 ->w2n bs+80<=w2n buf ->w2n buf+64<=w2n tx ->memaddrs t=memaddrs s ->be t=be s -> (forall a,w2n a+8<=w2n buf \/w2n buf+64<=w2n a ->memory t a=memory s a) ->Yj7 s bs tx msg owns X ->Yj7 t bs tx msg owns X.
Proof.
intros R Buf Low High Dom Byte Keep Cov.
pose proof R as(hp&os&fs&ws&H&A&Max&BL&TL&MF&Fst&Limit&Rest).
apply(YeuO s t bs tx msg fence first hp hp owns X R H(N.le_refl _)Dom Byte Cov).
intros old fresh warm B T W Gr a[C|[C|[C|(r&b&len&I&S&Cell)]]];apply Keep;unfold YD in*;try lia.
pose proof(proj2(proj1 Gr r I)buf 64 b len Buf S);unfold YU in*;lia.
Qed.
Theorem YezL {F}(s t:state 64 F)bs tx msg fence first owns lo(X:word 64->N->Prop):Y7 s bs tx msg fence first owns ->owns(n2w 88)(w2n bs+80-88) ->lo<=w2n bs ->memaddrs t=memaddrs s ->be t=be s -> (forall hp,Yn s hp ->forall a,lo<=w2n a ->w2n a+8<=w2n hp ->memory t a=memory s a) ->Yj7 s bs tx msg owns X ->Yj7 t bs tx msg owns X.
Proof.
intros R Prefix Low Dom Byte Keep Cov.
pose proof R as(hp&os&fs&ws&H&A&Max&BL&TL&MF&Fst&Limit&Rest).
apply(YeuO s t bs tx msg fence first hp hp owns X R H(N.le_refl _)Dom Byte Cov).
intros old fresh warm B T W Gr a[C|[C|[C|(r&b&len&I&S&Cell)]]];apply(Keep hp H);unfold YD in*;try lia.
all:destruct(proj1(proj1 Gr r I))as(Base&Width&Stride&Live);destruct(YcE s hp _ _ _ _ Live Base Stride b len S)as(L&Size&End);try lia.
pose proof(proj2(proj1 Gr r I)(n2w 88)(w2n bs+80-88)b len Prefix S)as Away;unfold YU in Away;change(w2n(n2w 88:word 64))with 88 in Away;lia.
Qed.
End Qb8K.
Module Qb8L.
Import Qas Qai Qaa.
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
Import QQ QaX QG Qae.
Import SourceSemantics.
Import Qah QaT Qaa QG.
Local Opaque guestAst Yi.
Import lemmas.
Import QU Qaa QhI Qan QbY Qab Qat QfS Qa9.
Import alignment.
Import QbO QhW Qh9 Qc1 Qc7.
Import alignment.
Import QfO QaD Qas Qb3 QdO QaT Qb8K QMF Qb83 Q3o.
Theorem YezM input ctxt s0 k en last lower bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop nib rv:let owns:=Yai(YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop in evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in reached QG.entry_call start after_block_read en ->FLOOKUP(globals en)YaF=Some(ValWord nib) ->let lo:=N.max(w2n nib+64)(w2n YG)in lo<=w2n bs ->lo<=floor ->lo<=w2n arr+128 ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->registered_scan_tables en bs pl rows n bo arr tx log buf cell dir floor packet(w2n stop-w2n packet)msg fence first owns ->evaluate(after_block_read,en)=(Some(panSem.Return rv),last) ->lower<=clock last ->forall X,Yj7 en bs tx msg owns X ->Yj7 last bs tx msg owns X.
Proof.
intros owns D start At Nib lo L F I U P Init Run Time X Cover.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YQ guestAst _ s0 D)).
pose proof(YN _ _(proj1 M)_ _ At)as C.
destruct Init as(Runtime&hp&parts&records&zones&old&fresh&ix&Ptr&Dir&B&T&G&Strong&Sep&Name&Width&Start&Ready&Rest).
pose proof Runtime as(heap&os&fs&ws&Hh&A&Max&_).
assert(E:heap=hp)by(unfold Yn in Ptr,Hh;rewrite Ptr in Hh;now injection Hh);subst heap.
assert(Old:forall x,lo<=w2n x ->w2n x+8<=w2n hp ->memory last x=memory en x).
{ intros x Low End0;apply(YkW en last x rv C);[|exact Run].
apply(initialized_witness_word input ctxt s0 k en last hp nib x lower rv D At Ptr Max End0 Nib);unfold lo in*;try assumption;lia. }
destruct(evaluate_invariants _ _ _ _ Run)as(Dom&_&Byte&_).
refine(YezL en last bs tx msg fence first owns lo X Runtime _ L Dom Byte _ Cover).
- left;left;left;unfold YbE;right;right;right;right;right;auto.
- intros h H a Lo End;unfold Yn in Ptr,H;rewrite Ptr in H;injection H as<-;exact(Old a Lo End).
Qed.
Theorem YezN {F}(s t:state 64 F)p bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first X:let owns:=Yai(YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop in YvZ p ->mapped s ->Ya s(strlit "kb")buf ->w2n bs+80<=w2n buf ->w2n buf+64<=w2n tx ->registered_scan_tables s bs pl rows n bo arr tx log buf cell dir floor packet(w2n stop-w2n packet)msg fence first owns ->evaluate(p,s)=(None,t) ->Yj7 s bs tx msg owns X ->Yj7 t bs tx msg owns X.
Proof.
intros owns Piece M K Low Hi T Run Cov.
destruct(Yeyw s t p bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first Piece M K Low Hi T Run)as(_&_&Words).
destruct(evaluate_invariants _ _ _ _ Run)as(Dom&_&Byte&_).
refine(YezK s t bs tx msg fence first owns buf X(proj1 T)_ Low Hi Dom Byte Words Cov).
left;left;left;unfold YbE;cbn[builder_base YqB];right;right;right;right;left;split;[reflexivity|rewrite Yq by(pose proof(w2n_lt tx);lia);lia].
Qed.
End Qb8L.
Module QZv.
Import Qas.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import lemmas.
Import QDG Qat Qa9 Qae Qa0 Qdq QaT Qbm QZ QJ Qab QT QpZ.
Open Scope N_scope.
Import Qkv QdO Qb5 QGd.
Import alignment.
Local Abbreviation union_body:= (Yh guestFn_htab_union_into).
Import QBC QJq QlO Qe2 QKz Q0I.
Local Abbreviation setter:= (Yh guestFn_htab_set).
Import Qb4W QKz Qab QaT Qb88 Qkt Qc7.
Import SourceSemantics Parameters.
Import Qb89 Qb8B Qb88 Qkt Qb8D Qat Qae Qb5.
Definition YOA {F}(s t:state 64 F):=forall h r,Yn t h ->YaB t h r ->FLOOKUP(globals t)(Yag false)=Some(ValWord(Yo r)) ->exists hp,Yn s hp/\YaB s hp r/\FLOOKUP(globals s)(Yag false)=Some(ValWord(Yo r)).
Lemma Yyw {F}(s u t:state 64 F):YOA s u ->YOA u t ->YOA s t.
Proof. intros A B h r H R N;destruct(B h r H R N)as(p&P&Q&T);exact(A p r P Q T). Qed.
Lemma YAG {F}(s t:state 64 F):Yj t=Yj s ->YOA s t.
Proof.
intros E hp r P R Name;exists hp;split;[change(Yn(Yj t)hp)in P;now rewrite E in P|split;[change(YaB(Yj t)hp r)in R;now rewrite E in R|change(FLOOKUP(globals(Yj t))(Yag false)=Some(ValWord(Yo r)))in Name;now rewrite E in Name]].
Qed.
Definition YezO {F}(s:state 64 F)bs(X:word 64->N->Prop):=forall h r,Yn s h ->YaB s h r ->Yl s bs 72=Word(Yo r) ->forall b len,YV r b len ->X b len.
Lemma YezP {F}(s t:state 64 F)bs X:Yj t=Yj s ->YezO s bs X ->YezO t bs X.
Proof. intros E Old h r H R S;apply(Old h r);[change(Yn(Yj t)h)in H;now rewrite E in H|change(YaB(Yj t)h r)in R;now rewrite E in R|change(Yl(Yj t)bs 72=Word(Yo r))in S;now rewrite E in S]. Qed.
Import Qb86.
End QZv.
Module Qb8M.
Import Base.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem.
Import Qayo Qb7v Qat QCe QtM QsF Qaym Qa9 QcC Qb5 Qbh Qae.
Open Scope N_scope.
Definition YezQ {F}(s:state 64 F)dir buf packet:=exists hp ix,Yn s hp/\FLOOKUP(globals s)(Yag true)=Some(ValWord(Yo ix)) /\ Yaw ix=60/\YaB s hp ix/\ forall b len,YV ix b len ->w2n dir<=w2n b/\w2n b+len<=w2n buf/\YSQ s dir buf packet b len.
Theorem YezR {F}(s:state 64 F)prior dir buf packet:YeNb prior buf dir buf s ->FLOOKUP(globals s)(strlit "bal_accounts")=Some(ValWord dir) ->w2n buf<=w2n packet ->YezQ s dir buf packet.
Proof.
intros(hp&acc&ks&ns&ord&half&ix&H&A&FH&Hi&PB&GA&Base&AT&AS&GI&Width&Ready&Span&Sep)Name Low.
rewrite Name in GA;injection GA as<-.
assert(Protected:YTJ s hp dir(YV ix)(YAc Y25)).
{ apply(Y4Q _ _ _ _ _ ks ns ord half).
apply(Y9j s s hp hp dir _ _ _ _ ks ns ord half AT(N.le_refl _)eq_refl eq_refl);[intros;reflexivity| |auto].
apply YeM9;intros b n B c k C;exact(Sep c k b n(or_introl(or_intror C))B). }
exists hp,ix;refine(conj H(conj GI(conj Width(conj Ready _)))).
pose proof(YaQ s hp ix Ready)as(BaseIx&_&Str&Live).
intros b len Seg;destruct(Span b len Seg)as(L&End).
destruct(YcE s hp _ _ _ _ Live BaseIx Str b len Seg)as(B&Wide&Fit).
split;[exact L|split;[exact End|right]].
split;[exact B|split;[exact Wide|split;[left;lia|]]].
intros top Ptr;unfold Yn in Ptr,H;rewrite H in Ptr;injection Ptr as<-.
split;[exact Fit|exists(YV ix),(YAc Y25);split;[exact Protected|]].
exists b,len;exact(conj Seg(conj(N.le_refl _)(N.le_refl _))).
Qed.
End Qb8M.
Module QMP.
Import Base.
Import words.
Import finite_map.
Import panSem.
Import Qae Qb8M Qat Qb5 QcC QcF.
Open Scope N_scope.
Definition YPR {F}(s:state 64 F) (dir buf:word 64):=forall hp ix,Yn s hp ->FLOOKUP(globals s)(Yag true)=Some(ValWord(Yo ix)) ->YaB s hp ix ->forall b len,YV ix b len ->w2n dir<=w2n b/\ w2n b+len<=w2n buf.
Lemma YezS {F}(s:state 64 F)dir buf hp ix:FLOOKUP(globals s)(Yag true)=Some(ValWord(Yo ix)) ->YaB s hp ix ->(forall b len,YV ix b len ->w2n dir<=w2n b/\ w2n b+len<=w2n buf) ->YPR s dir buf.
Proof.
intros Name Ready Span h q H Named Live;assert(ix=q).
{ apply(Yba s hp h ix q(YaQ s hp ix Ready)(YaQ s h q Live));rewrite Name in Named;now injection Named. }
subst q;exact Span.
Qed.
Lemma YezT {F}(s:state 64 F)dir buf packet:YezQ s dir buf packet ->YPR s dir buf.
Proof.
intros(h&ix&H&Name&Width&Ready&Places);apply(YezS s dir buf h ix Name Ready).
intros b n Seg;destruct(Places b n Seg)as(L&End&_);auto.
Qed.
End QMP.
Module Qb8N.
Import list.
Import pan_commonProps.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Open Scope N_scope.
Import alignment.
Import Qat QeX QfS Qae QaT Qa9 QT QJ QaQ QaR QiN QdO QoW Qas.
Import Base.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import QT QiN Qab QJ Qae.
Open Scope N_scope.
Import Qa9 QaR QlO QCf QVJ Qbv QfO QeX QU1 QUE QH0 Qk3.
Definition bounded_scan_catalog {F}(s:state 64 F)bs pl rows n bo arr tx log buf cell dir floor(fence:word 64)packet bytes:=YXx s bs pl rows n bo arr tx log buf cell dir floor packet bytes(fun hp parts records zones=>Y9y s hp dir parts records zones(w2n fence) /\ forall ad k p len,records ad ->zones ad k p len ->w2n p+len<=w2n fence).
Theorem YezU {F}(s:state 64 F)bs pl rows n bo arr tx log buf cell dir floor packet bytes msg fence first owns:Y7 s bs tx msg fence first owns ->owns packet bytes ->w2n fence<=w2n packet ->bounded_scan_catalog s bs pl rows n bo arr tx log buf cell dir floor fence packet bytes ->w2n msg+176<=w2n(load_table(memory s)msg 152) ->w2n(load_table(memory s)msg 152)+88<=w2n(load_table(memory s)msg 160) ->registered_scan_tables s bs pl rows n bo arr tx log buf cell dir floor packet bytes msg fence first owns.
Proof.
intros Tables Own Gap(hp&parts&records&zones&old&fresh&index&H&Dir&B&T&Group&Strong&Sep&Name&Width&Start&Ready&Apart&Scratch&Safe&Floor&Bound&Regions& (Reads&Zones) &IX)A K.
pose proof Tables as(h&os&fs&ws&Ptr&Al&Max&Bl&Tx&Fence&After&Top&_&_&_&_&_&_&_&Fits).
unfold Yn in Ptr,H;rewrite H in Ptr;injection Ptr as<-.
set(more:=YeZ6 parts fence(w2n hp-w2n fence)).
destruct(YenW s hp dir parts records zones fence(w2n hp-w2n fence)Dir(proj1 Reads)Zones ltac:(lia)ltac:(lia)ltac:(lia))as(D&Slab).
assert(Ret:forall p len,YcP parts records zones p len ->YcP more records zones p len).
{ intros p len R;exact(YeZB _ _ _ _ _ _ _ R). }
split;[exact Tables|exists hp,more,records,zones,old,fresh,index].
do 18(split;[shelve|]). Unshelve. all:try assumption.
- intros r I p len S;apply Ret;exact(Sep r I p len S).
- intros p len S;apply Ret;exact(Safe p len S).
- destruct Regions as(Bs&Tr&Cell&Buf&Key);exact(conj(Ret _ _ Bs)(conj(Ret _ _ Tr)(conj(Ret _ _ Cell)(conj(Ret _ _ Buf)(Ret _ _ Key))))).
- split;[apply(YenX _ _ _ _ _ _ _ Slab);specialize(Fits packet bytes Own);lia|].
exact(YenY s hp more records zones msg fence first bs tx owns Tables H Slab A K).
Qed.
End Qb8N.
