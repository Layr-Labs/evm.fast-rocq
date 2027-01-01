From Candidate Require Import ProofBatch0000 ProofBatch0021 ProofBatch0044 ProofBatch0050 ProofBatch0034 ProofBatch0045 ProofBatch0049 ProofBatch0036 ProofBatch0012 ProofBatch0060 ProofBatch0007 ProofBatch0002 ProofBatch0169 ProofBatch0003 ProofBatch0004 ProofBatch0013 ProofBatch0024 ProofBatch0035 ProofBatch0001 ProofBatch0029 ProofBatch0010 ProofBatch0026 ProofBatch0028 ProofBatch0039 ProofBatch0005 ProofBatch0025 ProofBatch0032 ProofBatch0030 ProofBatch0006 ProofBatch0040 ProofBatch0023 ProofBatch0017 ProofBatch0047 ProofBatch0046 ProofBatch0048 ProofBatch0011 ProofBatch0052 ProofBatch0014 ProofBatch0070 ProofBatch0041 ProofBatch0155 ProofBatch0166 ProofBatch0061 ProofBatch0043 ProofBatch0008 ProofBatch0009 ProofBatch0027 ProofBatch0042 ProofBatch0019 ProofBatch0119 ProofBatch0154 ProofBatch0120 ProofBatch0059 ProofBatch0163 ProofBatch0161 ProofBatch0164 ProofBatch0022 ProofBatch0063 ProofBatch0087 ProofBatch0145 ProofBatch0146 ProofBatch0020 ProofBatch0068 ProofBatch0015 ProofBatch0018 ProofBatch0162 ProofBatch0159 ProofBatch0051 ProofBatch0118 ProofBatch0077 ProofBatch0058 ProofBatch0075 ProofBatch0033 ProofBatch0031 ProofBatch0037 ProofBatch0093 ProofBatch0083 ProofBatch0086 ProofBatch0071 ProofBatch0055 ProofBatch0156 ProofBatch0076.
From Galette Require Base Classical.
From Galette.HOL.src.n_bit Require words alignment.
From Galette.HOL.src.n_bit.words Require lemmas.
From Galette.HOL.src.finite_maps Require finite_map alist.
From Galette.HOL.src.list.src.list Require extra.
From Galette.HOL.src.string Require string.
From Galette.cakeml.basis.pure Require mlstring.
From Galette.cakeml.pancake Require panLang.
From Galette.cakeml.pancake.semantics Require panSem panProps.
From Galette.cakeml.compiler.encoders.asm Require asm.
From InitE.Guest Require Ast GasLimit HostMemory.
From InitE.InitE Require Parameters SourceSemantics Challenge NatE SubmissionModel Observations.
From Galette.HOL.src.list.src Require list.
From Galette.cakeml.compiler.backend Require wordLang.
From Galette.cakeml.semantics.ffi Require ffi.
From InitE.Baseline Require Submission.
From Galette.HOL.src.coretypes Require option.
From Galette.cakeml.compiler.backend.proofs Require stack_removeProof.
From Stdlib Require Lia List Bool Logic.FunctionalExtensionality FunctionalExtensionality.
Module QdlU.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map alist.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Parameters.
Import QN QaD QU Qt2 QaTk QaLo QY9 Qgh QaTZ QbH QaM QQ QaUe Qaf QuF QJ Qa1 Qzz QaTr QaTs QHO QEu QG QaTY.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi.
Import QdlP Qar QbZ Qaz Qap QdlT.
Definition setter_internal_bound `{pair_check:DescriptorPairCheck} {F}(start:state 64 F):=forall s t h arr n ptr len ret,reached QG.entry_call start setter_body s ->Ya s(strlit "m")h ->typed_root_handle s h ->Ya s(strlit "vptr")ptr ->Ya s(strlit "vlen")len ->(YmM h ptr len/\len<>n2w 0) ->Yhc s arr h n ->w2n arr+16*n<=w2n h -> (exists out key,FLOOKUP(globals s)(strlit "mpt_hash_scratch")=Some(ValWord out) /\FLOOKUP(globals s)(strlit "mpt_key_scratch")=Some(ValWord key) /\w2n out+40<=w2n key/\w2n key+16<=w2n arr) ->evaluate(setter_body,s)=(Some(panSem.Return ret),t) ->exists en old before,child_run setter_body s YP7 en/\ eval en YcFt=Some(ValWord old) /\ let row:=set_var(strlit "root")(ValWord old)en in evaluate(YwZ,row)=(None,before) /\ forall j,source_work YE YwZ row=Some j ->j<=arm_fee.
Theorem setter_internal_price `{pair_check:DescriptorPairCheck} {F}(start:state 64 F):mapped start ->base_addr start=n2w sourceBase ->(forall st,reached QG.entry_call start YwZ st ->YZ st) ->setter_internal_bound start.
Proof.
intros M B Arena s t h arr n ptr len ret At H Typed Ptr Len(Valid&Nz)V Size(out&dst&O&D&OL&DL)E.
pose proof(structural_typed_handle s h Typed)as Own.
destruct(YcIP _ _ _ _ _ _ _ _ E)as(en&last&Edge&Tail& ->).
pose proof(YcKG start s en h M B At H Own Edge)as(Hm&Data).
pose proof(YcgG start s setter_body M B eq_refl At out O)as Sponge.
assert(WS:YgK out<=w2n arr)by(unfold YgK;apply N.max_lub;lia).
destruct(tracked_setter_binding_fields start s en h arr n out M B At H Typed V O WS Size Edge)as(Fields&Ven).
assert(Args:Ya en(strlit "vptr")ptr/\Ya en(strlit "vlen")len).
{ destruct(Yl0 _ _ _ _ _ _ _ _ _ _ setter_binding_path(YJ _ _(proj1 M)_ _ At)Edge)as(pc&ls&rt&val&z&_&_& ->).
unfold Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;auto. }
pose proof(reached_child _ _ _ _ _ _ At Edge)as RootSite.
destruct(returned_decl _ _ _ _ _ _ _ Tail)as(v&end_&Read&Rest& ->).
destruct(YC9 _ _ _ _ _ _ _ _ _ RootSite Tail)as(v2&z&Read2&_&Parent&_).
rewrite Read in Read2;injection Read2 as<-.
destruct(YcFu en v Read)as(handle&old&Handle&Cell& ->).
unfold Ya in Handle;rewrite Hm in Handle;injection Handle as<-.
lazymatch type of Rest with evaluate(Seq ?p ?q,?st)=_=>destruct(YaE p q st end_ ret eq_refl Rest)as(before&Step&Store)end.
pose proof(reached_child _ _ _ _ _ _ Parent(seq_left_run _ _ _))as Site.
assert(Data':YKP(set_var(strlit "root")(ValWord old)en)h).
{ destruct Data as(hpv&o0&d0&root&sec&live&kinds&key&sz&Graph&Pair&More).
exists hpv,o0,d0,root,sec,live,kinds,key,sz;split;[exact Graph|split;[|exact More]].
cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact Pair. }
assert(HH:Ya(set_var(strlit "root")(ValWord old)en)(strlit "m")h)by(unfold Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact Hm).
assert(RR:Ya(set_var(strlit "root")(ValWord old)en)(strlit "root")old)by reflexivity.
destruct Args as(PtrE&LenE).
set(row:=set_var(strlit "root")(ValWord old)en)in*.
assert(Args':Ya row(strlit "vptr")ptr/\Ya row(strlit "vlen")len)by(unfold row,Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;auto).
exists en,old,before;split;[exact Edge|split;[exact Read|split;[exact Step|]]].
intros j J;exact(arm_return_price start row before h arr n old ptr len j M B Site HH RR Cell Data' (join_indexed_root_fields row h(YcKF row h Data')Fields) (proj1 Args') (proj2 Args')Valid Nz Ven Size(Arena row Site)Step J).
Qed.
End QdlU.
Module QdlV.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map alist.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Parameters.
Import QN QU Qt2 QaTk QY9 Qgh QbH QaM QQ Qaf QuF QJ Qzz QHO QG QaTY.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi.
Import QdlP QbZ Qaz Qap QdlT Qak QbR QT QdlU QXf Qac.
Definition nibble_body:=Yh guestFn_mpt_nibble_key.
Definition setter_fee(a:N):=YE setter_body+(a+(YE YP7+(1+(arm_fee+32)))).
Lemma root_work {F}(en before:state 64 F)old k:eval en YcFt=Some(ValWord old) ->let row:=set_var(strlit "root")(ValWord old)en in evaluate(YwZ,row)=(None,before) -> (forall j,source_work YE YwZ row=Some j ->j<=arm_fee) ->source_work YE YP7 en=Some k ->k<=YE YP7+(1+(arm_fee+32)).
Proof.
intros Read row Step Price W.
change(source_work YE(Dec(strlit "root")One YcFt(Seq YwZ YcIL))en=Some k)in W.
rewrite YaR in W;cbn[work_layer]in W;rewrite Read in W.
lazymatch type of W with context[bool_decide ?P]=>assert(D:bool_decide P=true)by(apply bool_decide_spec;reflexivity);rewrite D in W end.
change(YiK(YE YP7)(work_layer YE(source_work YE)(Seq YwZ YcIL)row)=Some k)in W.
cbn[work_layer]in W;rewrite Step in W;rewrite<-?YaR in W.
destruct(YaB YE YwZ row)as[j J].
destruct(YaB YE YcIL before)as[b B].
rewrite J,B in W.
assert(Bd:b<=32).
{ let p:=eval hnf in YcIL in change(source_work YE p before=Some b)in B.
rewrite YaR in B;cbn[work_layer]in B.
lazymatch type of B with context[evaluate(?p,?st)]=>destruct(evaluate(p,st))as[[r|]u]end;cbn[work_layer YiK YnW Yyj option_map]in B;injection B as<-;vm_compute;discriminate. }
change(Some(YE YP7+(1+(j+b)))=Some k)in W.
assert(Eq:YE YP7+(1+(j+b))=k)by congruence.
rewrite<-Eq;specialize(Price j J);lia.
Qed.
Definition setter_returns_at `{pair_check:DescriptorPairCheck} {F}(start:state 64 F)(a:N):=forall s t h arr n ptr len ret k,reached QG.entry_call start setter_body s ->Ya s(strlit "m")h ->typed_root_handle s h ->Ya s(strlit "vptr")ptr ->Ya s(strlit "vlen")len ->(YmM h ptr len/\len<>n2w 0) ->Yhc s arr h n ->w2n arr+16*n<=w2n h -> (exists out key,FLOOKUP(globals s)(strlit "mpt_hash_scratch")=Some(ValWord out) /\FLOOKUP(globals s)(strlit "mpt_key_scratch")=Some(ValWord key) /\w2n out+40<=w2n key/\w2n key+16<=w2n arr) ->evaluate(setter_body,s)=(Some(panSem.Return ret),t) ->source_work YE setter_body s=Some k ->k<=setter_fee a.
Lemma price_setter `{pair_check:DescriptorPairCheck} {F}(start:state 64 F)a:mapped start ->setter_internal_bound start ->YbY QG.entry_call start nibble_body a ->setter_returns_at start a.
Proof.
intros M Bound Nib s t h arr n ptr len ret k At H T P L V Descs Room WS E W.
destruct(Bound s t h arr n ptr len ret At H T P L V Descs Room WS E)as(en&old&before&Edge&Read&Step&Price).
destruct(Yl0 _ _ _ _ _ _ _ _ _ _ setter_binding_path(YJ _ _(proj1 M)_ _ At)Edge)as(pc&ls&rt&val&z&Entry&Run& ->).
pose proof(reached_child _ _ _ _ _ _ At(bound_run _ _ _ _ _ _ _ _ _ Entry))as Visit.
destruct Entry as(vs&Args&Look&Clock).
let p:=eval hnf in setter_body in change(source_work YE p s=Some k)in W.
rewrite YaR in W;cbn[work_layer]in W;unfold YgT in W.
rewrite Args,Look,(proj2(N.eqb_neq _ _)Clock),Run in W.
assert(D:FLOOKUP Yi(strlit "mpt_nibble_key")=Some([(strlit "m",One);(strlit "key",One);(strlit "klen",One)],(nibble_body,Comb[One;One])))by(vm_compute;reflexivity).
pose proof(Yak _ _ _ _ _ _ _ _ _(YJ _ _(proj1 M)_ _ At)D Look)as ->.
lazymatch type of Run with evaluate(_,?u)=_=>set(y:=u)in*end.
destruct(YaB YE nibble_body y)as[j J].
pose proof(Nib y _ _ j Visit(path_mapped _ _ _ _ M Visit)Run ltac:(discriminate)J)as Cost.
rewrite J in W.
set(mid:=set_var(strlit "nk")val(set_locals(locals s)z))in*.
destruct(YaB YE YP7 mid)as[b B].
pose proof(root_work mid before old b Read Step Price B)as BoundB.
destruct(_&&_)%bool in W.
- change(YiK(YE setter_body)(YnW(Some j)(source_work YE YP7 mid))=Some k)in W.
rewrite B in W;change(Some(YE setter_body+(j+b))=Some k)in W.
assert(Eq:YE setter_body+(j+b)=k)by congruence;rewrite<-Eq;unfold setter_fee;lia.
- change(Some(YE setter_body+(j+0))=Some k)in W.
assert(Eq:YE setter_body+(j+0)=k)by congruence;rewrite<-Eq;unfold setter_fee;lia.
Qed.
End QdlV.
Module QdlW.
Import QaTk.
Import Base Classical.
Import words.
Import finite_map alist.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qaf QG QN QT QU QbL QJ QaX QbH.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QaZ QQ.
Import lemmas.
Import Qnj.
Import Parameters.
Import Qnj Qt2 QaP.
Import Parameters.
Import Qnj Qgb.
Import QaX QAn Qap QbL Qt2 Qw7 QaKr QaOb Qah QG Qaw QaKi.
Import SourceSemantics.
Local Opaque guestAst Yi evaluate.
Import Qdm QaA Qa6Q Qak QaOZ QaKt QaZ.
Local Opaque guestAst Yi evaluate.
Import QaOo.
Import QaTl QaTn QaTZ QaTY Qfm QaOk QaUe.
Local Opaque guestAst.
Import QdlV QbZ Qaz.
Definition row_tail:=match Yhm with DecCall _ _ _ _ p=>p|_=>panLang.Skip end.
Definition priced_rows {F}(start:state 64 F) (a:N):=forall row t h arr n i,reached QG.entry_call start Yhm row ->Ya row(strlit "m")h ->typed_root_handle row h ->Ya row(strlit "slice_arr")arr ->Ya row(strlit "n")(n2w n) ->Ya row(strlit "i")(n2w i) ->i<n ->n<=2^32 ->w2n arr+16*n<=w2n h ->Yol row arr h n -> (exists key,FLOOKUP(globals row)(strlit "mpt_key_scratch")=Some(ValWord key) /\w2n key+16<=w2n arr) ->evaluate(Yhm,row)=(None,t) ->exists st done_,child_run Yhm row row_tail st/\evaluate(indexed_set_call,st)=(None,done_) /\ forall j,source_work YE indexed_set_call st=Some j ->j<=YE indexed_set_call+setter_fee a.
Theorem priced_rows_via_setter input ctxt s0 k a:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in @setter_returns_at YcgA _ start a ->priced_rows start a.
Proof.
intros D start Effect row t h arr n i Seen Hr Typed Ar Count Ix LT Bound Room Values(key&Key&Safe)Run.
pose proof(structural_typed_handle row h Typed)as Graph.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YQ guestAst _ s0 D)]).
pose proof(Yac _ _ _ D)as Base.
destruct(YcIE _ _ _ _ _ _ _ Run)as(st&last&Bind&Tail& ->).
destruct(Ya2 _ _ _ _ Tail)as(done_&Step&Inc).
assert(Path:follows_route[binding_tail;seq_first]Yhm row indexed_set_call st).
{ do 2 eexists;split;[reflexivity|split;[exact Bind|]];do 2 eexists;split;[reflexivity|split;[apply seq_left_run|split;reflexivity]]. }
pose proof(YcHm _ _ _ _ _ _ _ Seen Path)as At.
destruct(YcWF start row st h(n2w i)M Base Seen Hr Ix Graph Path)as(H&Owned).
destruct(YbM _ _ _ _ _ Step Logic.I)as(vs&pc&ls&rt&v&mid&Args&Look&Call&_&EndState).
pose proof(YJ _ _(proj1 M)_ _ At)as C.
pose proof(Yak _ _ _ _ _ _ _ _ _ C Yb26 Look)as ->.
assert(Enter:QJ.entry_call st(strlit "mpt_set")YcI8 setter_body ls rt)by(exists vs;split;[exact Args|split;[exact Look|eapply YkA;exact Step]]).
assert(Visit:reached QG.entry_call start setter_body(set_locals ls(dec_clock st)))by(eapply reached_child;[exact At|eapply called_run;exact Enter]).
assert(ArgLocal:forall k,k<>strlit "klen" ->FLOOKUP(locals st)k=FLOOKUP(locals row)k).
{ destruct Path as(b&en& [= <-] &Bind0&b2&en2& [= <-] &Edge&_& <-);inversion Edge;subst.
destruct(Yl0 _ _ _ _ _ _ _ _ _ _ index_encoder_path(YJ _ _(proj1 M)_ _ Seen)Bind0)as(pc0&ls0&rt0&val&z&_&_& ->).
intros name N;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide _);congruence. }
assert(Ast:Ya st(strlit "slice_arr")arr)by(unfold Ya;rewrite ArgLocal by discriminate;exact Ar).
assert(Ist:Ya st(strlit "i")(n2w i))by(unfold Ya;rewrite ArgLocal by discriminate;exact Ix).
destruct(indexed_row_descriptor_frame row st h arr key(n2w i)n(YJ _ _(proj1 M)_ _ Seen)Ix Key Safe Room Values Typed Path)as(Fst&Vst&Gl).
destruct(YcWW start row Yhm M Base eq_refl Seen)as(out&dst&Hash&Dst&Range);rewrite Key in Dst;injection Dst as<-.
assert(Ord:exists out key,FLOOKUP(globals st)(strlit "mpt_hash_scratch")=Some(ValWord out) /\FLOOKUP(globals st)(strlit "mpt_key_scratch")=Some(ValWord key) /\w2n out+40<=w2n key/\w2n key+16<=w2n arr)by(exists out,key;rewrite Gl;auto).
destruct(YcgD st arr h n i ls rt C Ast Ist Vst LT Enter)as(ptr&len&Ptr&Len&Good).
pose proof(YcWH st h(strlit "m")_ _ _ _ ls rt C H Enter)as Hin.
exists st,done_;split;[exact Bind|split;[exact Step|]].
intros j W;let p:=eval hnf in indexed_set_call in change(source_work YE p st=Some j)in W.
rewrite YaR in W;cbn[work_layer]in W;unfold YgT in W.
rewrite Args,Look,(proj2(N.eqb_neq _ _)(YkA _ _ _ _ Step)),Call in W.
destruct(YaB YE setter_body(set_locals ls(dec_clock st)))as[b B].
pose proof(Effect(set_locals ls(dec_clock st))mid h arr n ptr len v b Visit Hin(join_indexed_root_fields st h Owned Fst)Ptr Len Good Vst Room Ord Call B)as Cost.
change(YiK(YE indexed_set_call)(YnW(source_work YE setter_body(set_locals ls(dec_clock st)))(Some 0))=Some j)in W.
rewrite B in W;change(Some(YE indexed_set_call+(b+0))=Some j)in W;rewrite N.add_0_r in W.
assert(Eq:YE indexed_set_call+b=j)by congruence;rewrite<-Eq;exact(N.add_le_mono _ _ _ _(N.le_refl _)Cost).
Qed.
End QdlW.
Module QdlX.
Import Base.
Import words.
Import panLang.
Import panSem panProps.
Import Qaz QbZ QaR.
Open Scope N_scope.
  Theorem ranked_last_work {F} charge g body(inv:state 64 F ->N ->Prop)price last(step:forall s n v r u,inv s n ->eval s g=Some(ValWord v) ->v<>n2w 0 ->0<clock s ->evaluate(body,dec_clock s)=(r,u) ->r<>Some TimeOut -> (forall k,source_work charge body(dec_clock s)=Some k ->k<=match r with None|Some panSem.Continue=>price|_=>last end) /\ match r with|None|Some panSem.Continue=>exists m,m<n/\ inv u m|_=>0<n end) :forall n s r t,inv s n ->evaluate(While g body,s)=(r,t) ->r<>Some TimeOut ->forall k,source_work charge(While g body)s=Some k ->k<=last+charge(While g body) + (charge(While g body)+price)*n.
Proof.
induction n as[n IH]using(well_founded_induction N.lt_wf_0).
intros s r t I E good k W.
rewrite YaR in W;cbn[work_layer]in W;unfold Yan in W.
rewrite evaluate_eqn in E;cbn[evaluate_body]in E;rewrite fix_clock_evaluate in E.
destruct(eval s g)as[[[v]|fs|nm fs]|]eqn:G;try solve[injection W as<-;lia].
destruct(bool_decide(v=n2w 0))eqn:Z;cbn[negb andb]in E,W;[injection W as<-;lia|].
destruct(clock s=?0)eqn:C;[injection W as<-;lia|apply N.eqb_neq in C].
cbn[negb andb]in W. destruct(evaluate(body,dec_clock s))as[res u]eqn:B.
assert(nt:res<>Some TimeOut)by(intros ->;injection E as<- _;contradiction).
destruct(step _ _ _ _ _ I G ltac:(intro e;apply(proj2(bool_decide_spec _))in e;congruence)ltac:(lia)B nt)as[bound next].
destruct(YaB charge body(dec_clock s))as[j J]. specialize(bound _ J).
rewrite<- YaR,J in W.
destruct res as[res|];[destruct res|];cbn[Ykp]in W;try solve[injection W as<-;nia].
all:destruct next as(m&smaller&next);destruct(YaB charge(While g body)u)as[h H];pose proof(IH _ smaller u _ _ next E good _ H);rewrite H in W;injection W as<-;nia.
Qed.
End QdlX.
Module QdlY.
Import Base Classical.
Import string.
Import finite_map.
Import words alignment.
Import lemmas.
Import extra.
Import mlstring.
Import asm.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics.
Import QN QT QQ QaP QJ QaT QkC QbY Qar QaEx Qh5 Qaz Qap Qab QkH.
Open Scope N_scope.
Local Definition sourceBase:N:=2701131776.
Local Opaque evaluate Yi guestAst.
Import Qw7 Qddo Qddq QJ QdlJ Qahf Qar QdlX.
Definition YlWt {F} root(start:state 64 F)b:=forall s u v j,reached root start ridge s ->mapped s ->YZ s ->YdY4 start s ->eval s(fst YanO)=Some(ValWord v) ->v<>n2w 0 ->0<clock s ->evaluate(Yhm,dec_clock s)=(None,u) ->source_work YE Yhm(dec_clock s)=Some j ->j<=b.
Theorem ridge_return_budget {F} root(start:state 64 F)b last:YlWt root start b ->(forall s,reached root start ridge s->YZ s/\YdY4 start s)->YbY root start Yhm last ->let g:=fst YanO in let c:=YE(While g Yhm)in YbY root start(While g Yhm) (last+c+(c+b)*(1+10485760)).
Proof.
intros Cheap Limit Price g c s r t h Reached M E good W.
set(rank:=fun st:state 64 F=>1+balance st).
assert(Bound:h<=last+c+(c+b)*rank s).
{ eapply(ranked_last_work YE g Yhm(fun st k=>mapped st/\ reached root start(While g Yhm)st/\ k=rank st)b last); [|exact(conj M(conj Reached eq_refl))|exact E|exact good|exact W].
intros st k v res u[Map[At ->]]G nz clk B nt.
assert(Row:reached root start Yhm(dec_clock st))by(eapply reached_child;[exact At|eapply while_body_run;eassumption||lia]).
destruct res as[exit|];[destruct exit|];try solve[split;[intros j;exact(Price(dec_clock st)_ u j Row Map B nt)|unfold rank;lia]].
- exfalso;exact(YE5 Yhm eq_refl _ _ B).
- destruct(Limit st At)as[Arena Live];split;[intros j;exact(Cheap st u v j At Map Arena Live G nz clk B)|].
exists(rank u);split;[|split;[exact(YI _ _ _ _ B Map)|split;[|reflexivity]]].
2:{ eapply reached_child;[exact At|eapply while_next_run with(w:=v) (r:=None);[exact G|exact nz|lia|exact B|left;reflexivity]]. }
apply N.add_lt_mono_l;exact(YlWn start st u v Map Arena Live G nz B). }
eapply N.le_trans;[exact Bound|];apply N.add_le_mono_l,N.mul_le_mono_l.
unfold rank,balance;lia.
Qed.
End QdlY.
Module QdlZ.
Import QaTk.
Import Base Classical.
Import words.
Import finite_map alist.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qaf QG QN QT QU QbL QJ QaX QbH.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QQ.
Import lemmas.
Import Qnj.
Import Parameters.
Import Qnj QaP.
Import Parameters.
Import Qnj Qgb.
Import QaX QAn Qap QbL Qw7 QEs QaKr QG.
Import SourceSemantics.
Local Opaque guestAst Yi evaluate.
Import Qak.
Local Opaque guestAst Yi evaluate.
Import QaOo.
Import QaKn.
Local Opaque guestAst.
Import QdlV QbZ Qaz QdlW QdlY QaJA QEs Qddq QdlJ QcW.
Definition row_fee a:=YE Yhm+(YcA0+(1+((YE indexed_set_call+setter_fee a)+10))).
Lemma continuing_cost {F} (start:state 64 F)a:mapped start ->base_addr start=n2w sourceBase ->priced_rows start a ->YlWt QG.entry_call start(row_fee a).
Proof.
intros M Base Prices s u v j At Map Arena(h&arr&n&H&Tree&Arr&Nn&Small&Space&Values&Order)G Nz Tick B W.
assert(Seen:reached QG.entry_call start Yhm(dec_clock s))by(eapply reached_child;[exact At|eapply while_body_run;eassumption||lia]).
destruct(lower_true s(strlit "i") (Var Local(strlit "n"))v G Nz)as(i&upper&I&U&Lt).
change(Ya s(strlit "n")upper)in U;unfold Ya in U;rewrite Nn in U;injection U as<-.
change(2^32)with 4294967296 in Small.
rewrite w2n_n2w,N.mod_small in Lt by(change(dimword 64)with 18446744073709551616;lia).
assert(Iw:Ya s(strlit "i")(n2w(w2n i)))by(now rewrite n2w_w2n).
destruct(YcI0 start(dec_clock s)Yhm M Base eq_refl Seen)as(key&K&Kr&_).
destruct(Prices(dec_clock s)u h arr n(w2n i)Seen H Tree Arr Nn Iw Lt Small Space Values(ex_intro _ key(conj Kr(Order ltac:(lia)key K)))B)as(st&done_&Bind&Step&Pay).
destruct(Yl0 _ _ _ _ _ _ _ _ _ _ index_encoder_path(YJ _ _(proj1 M)_ _ Seen)Bind)as(pc&ls&rt&val&z& (vs&Args&Look&Clock) &Run& ->).
let p:=eval hnf in Yhm in change(source_work YE p(dec_clock s)=Some j)in W.
rewrite YaR in W;cbn[work_layer]in W;unfold YgT in W.
rewrite Args,Look,(proj2(N.eqb_neq _ _)Clock),Run in W.
assert(D:FLOOKUP Yi(strlit "rlp_encode_word")=Some([(strlit "dst",One);(strlit "w",One)],(YZe,One)))by(vm_compute;reflexivity).
pose proof(Yak _ _ _ _ _ _ _ _ _(YJ _ _(proj1 M)_ _ Seen)D Look)as ->.
lazymatch type of Run with evaluate(_,?y)=_=>destruct(YaB YE YZe y)as[x X];pose proof(YcA1 y _ _ x Map Run ltac:(discriminate)X)as Cost end.
rewrite X in W.
lazymatch type of Step with evaluate(_,?ms)=_=>set(mid:=ms)in*end.
destruct(YaB YE indexed_set_call mid)as[b P];specialize(Pay b P).
unfold row_fee;destruct(_&&_)%bool in W.
- change(YiK(YE Yhm)(YnW(Some x)(source_work YE row_tail mid))=Some j)in W.
let p:=eval hnf in row_tail in change(YiK(YE Yhm)(YnW(Some x)(source_work YE p mid))=Some j)in W.
rewrite YaR in W;cbn[work_layer]in W.
let p:=eval hnf in indexed_set_call in change(evaluate(p,mid)=(None,done_))in Step;change(source_work YE p mid=Some b)in P.
rewrite Step in W;rewrite YaR in P;cbn[work_layer]in P;rewrite P in W.
change(Some(YE Yhm+(x+(1+(b+4))))=Some j)in W.
assert(Eq:YE Yhm+(x+(1+(b+4)))=j)by congruence;rewrite<-Eq;lia.
- change(Some(YE Yhm+(x+0))=Some j)in W.
assert(Eq:YE Yhm+(x+0)=j)by congruence;rewrite<-Eq;lia.
Qed.
End QdlZ.
Module Qdla.
Import Base Classical.
Import string.
Import finite_map.
Import words alignment.
Import lemmas.
Import extra.
Import mlstring.
Import asm.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics.
Import QN QT QQ QaP QJ QG QaT QkC QbY Qar QaEx Qh5 Qap Qab QkH.
Open Scope N_scope.
Local Definition sourceBase:N:=2701131776.
Local Opaque evaluate Yi guestAst.
Import Qw7 Qddo Qddp Qddq QJ QdlJ Qahf Qar QdlX QdlY.
Theorem ridge_return_budget {F} root(start:state 64 F)b last limit(origin:state 64 F):(forall s,reached root start ridge s->blocks s<=limit) ->YlWt QG.entry_call origin b ->(forall s,reached root start ridge s->YZ s/\YdY4 origin s/\ reached QG.entry_call origin ridge s)->YbY root start Yhm last ->let g:=fst YanO in let c:=YE(While g Yhm)in YbY root start(While g Yhm) (last+c+(c+b)*(1+limit)).
Proof.
intros Cap Cheap Limit Price g c s r t h Reached M E good W.
set(rank:=fun st:state 64 F=>1+balance st).
assert(Bound:h<=last+c+(c+b)*rank s).
{ eapply(ranked_last_work YE g Yhm(fun st k=>mapped st/\ reached root start(While g Yhm)st/\ k=rank st)b last); [|exact(conj M(conj Reached eq_refl))|exact E|exact good|exact W].
intros st k v res u[Map[At ->]]G nz clk B nt.
assert(Row:reached root start Yhm(dec_clock st))by(eapply reached_child;[exact At|eapply while_body_run;eassumption||lia]).
destruct res as[exit|];[destruct exit|];try solve[split;[intros j;exact(Price(dec_clock st)_ u j Row Map B nt)|unfold rank;lia]].
- exfalso;exact(YE5 Yhm eq_refl _ _ B).
- destruct(Limit st At)as[Arena[Live Global]];split;[intros j;exact(Cheap st u v j Global Map Arena Live G nz clk B)|].
exists(rank u);split;[|split;[exact(YI _ _ _ _ B Map)|split;[|reflexivity]]].
2:{ eapply reached_child;[exact At|eapply while_next_run with(w:=v) (r:=None);[exact G|exact nz|lia|exact B|left;reflexivity]]. }
apply N.add_lt_mono_l;exact(YlWn origin st u v Map Arena Live G nz B). }
eapply N.le_trans;[exact Bound|];apply N.add_le_mono_l,N.mul_le_mono_l.
pose proof(Cap _ Reached);unfold rank,balance;lia.
Qed.
End Qdla.
Module Qdlb.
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
Import QT Qbf Qap QN QbR QbZ.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import extra.
Import SourceSemantics Parameters.
Import list.
Import QJ Qw7 QuK QxZ Qahf Qar Qddq Qddp QdlY Qdla.
Section VariableRoom.
Variable limit:N.
Definition ridge_extra row last(g:exp 64)(body:prog 64):=Some(last+(YE(While g body)+row)*(1+limit)).
Definition ridge_work(update digest cheap:N):=(127+4*(1+limit))+(1+limit)*cheap+(340+update)+digest.
Lemma ridge_reflects update digest cheap:normal_quote_using(ridge_extra cheap(340+update))(Y2P update digest)(Yh guestFn_build_mpt_indexed)=Some(ridge_work update digest cheap).
Proof.
unfold Yh;cbn[guestFn_build_mpt_indexed body normal_quote_using].
reduce_sized_trie_calls update digest;cbn[ridge_extra YiK YnW Yyj option_map].
f_equal;repeat match goal with|-context[YE ?p]=>let n:=eval vm_compute in(YE p)in change(YE p)with n end;unfold ridge_work;nia.
Qed.
Lemma ridge_loop {F} root(start:state 64 F)b last:forall origin:state 64 F,(forall s,reached root start ridge s->blocks s<=limit) ->YlWt QG.entry_call origin b -> (forall s,reached root start ridge s->YZ s/\YdY4 origin s/\ reached QG.entry_call origin ridge s)->YbY root start Yhm last ->reached_loops root start(ridge_extra b last)(Yh guestFn_build_mpt_indexed).
Proof.
intros origin Cap Cheap Lim Row;unfold Yh;cbn[guestFn_build_mpt_indexed body reached_loops];split;[|repeat split].
intros extra H;unfold ridge_extra in H;injection H as<-;rewrite N.add_assoc,(N.add_comm _ last);exact(ridge_return_budget root start b last limit origin Cap Cheap Lim Row).
Qed.
Local Opaque Yhm Y2P ridge_extra YanR guestFn_build_mpt_indexed.
Theorem ridge_trie_budget {F} root(start:state 64 F)update digest cheap:forall origin:state 64 F,(forall s,reached root start ridge s->blocks s<=limit) ->YlWt QG.entry_call origin cheap -> (forall s,reached root start ridge s->YZ s/\YdY4 origin s/\ reached QG.entry_call origin ridge s)->YbY root start(Yh guestFn_mpt_set)update ->YbY root start(Yh guestFn_mpt_root)digest ->YbY root start(Yh guestFn_build_mpt_indexed)(ridge_work update digest cheap).
Proof.
intros origin Cap Cheap Lim U R;pose proof(YcA2 _ _ _ _ U R)as Env.
apply(YVZ root start(ridge_extra cheap(340+update))(Y2P update digest)Env); [apply(ridge_loop _ _ _ _ origin Cap);[exact Cheap|exact Lim|];exact(YMX root start _ _ Env Yhm _(YSD _) (YcA5 update digest))|exact(ridge_reflects update digest cheap)].
Qed.
End VariableRoom.
End Qdlb.
Module Qdlc.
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
Import alist.
Import QJ Qgb Qnj QbZ QfO Qgf QdK4 QdK9 Qfb.
Open Scope N_scope.
Import Qx0.
Definition nibble_price:N:=Eval vm_compute in match YmB(over[])2(Yh guestFn_mpt_nibble_key)with Some k=>k|None=>0 end.
Print nibble_price.
Theorem nibble_budget:Yjy(Yh guestFn_mpt_nibble_key)nibble_price.
Proof. refine(Ykbd _ _ _ Ykbc _);vm_compute;reflexivity. Qed.
End Qdlc.
Module Qdld.
Import Base Classical.
Import string.
Import finite_map.
Import words alignment.
Import lemmas.
Import extra.
Import mlstring.
Import asm.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics.
Import QN QT QQ QaP QJ QG QaT QkC QbY Qci Qar QaEx Qh5 Qab Qai.
Open Scope N_scope.
Local Definition sourceBase:N:=2701131776.
Local Opaque evaluate Yi guestAst.
Import QY9.
Definition insert_mark(p:prog 64):=match p with If _ _(panLang.Call _ f _)=>bool_decide(f=strlit "_mpt_insert_node")|_=>false end.
Theorem YlWu {F}(start u:state 64 F)lower:mapped start ->base_addr start=n2w sourceBase ->YB QG.entry_call start lower ->YA QG.entry_call start lower ->lower<=clock u ->reached QG.entry_call start YwZ u ->YZ u.
Proof.
intros M B U P Time Site.
refine(Yli insert_mark start u YwZ lower _ _ eq_refl eq_refl _ _ _ M B U P eq_refl Site Time).
- vm_compute;reflexivity.
- vm_compute;reflexivity.
- vm_compute;reflexivity.
- destruct tag;reflexivity.
- intros tag tail;destruct tag;reflexivity.
Qed.
End Qdld.
Module Qdle.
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
Import QaR Qe7 Qaz QbZ Qap QT QN QQ QdX QhP Qs1 QdIj.
Import IRBackCapDecoderItems Qab QdIm.
Import Q78 QrO QdZe.
Open Scope N_scope.
Open Scope hol_string_scope.
Local Opaque evaluate Yi source_work.
  Section KeyPrice.
Context(F:Type).
Definition short_hash:N:=Eval vm_compute in sharp_steps 32.
Definition YlWv:spec:=fun vs w kx kr=>match vs with[_;panSem.Val(Word n);_]=>w2n n<=32/\(forall k,k<=short_hash ->kx k) /\forall v w' k,k<=short_hash ->kr v w' k|_=>False end.
Lemma YlWw:@spec_ok F(strlit "keccak256")YlWv.
Proof.
intros ps body sh D s w vs kx kr M W L Sh H.
destruct vs as[|a[|[[n]|?|? ?] [|c[|? ?]]]];try contradiction;destruct H as(Le&Hx&Hr).
assert(B:sharp_price[a;panSem.Val(Word n);c]<=short_hash).
{ change short_hash with(sharp_steps 32);unfold sharp_price,sharp_steps;apply N.add_le_mono_l,N.mul_le_mono_l,N.min_le_compat_r,N.Div0.div_le_mono,Le. }
refine(keccak_spec F ps body sh D s w _ kx kr M W L Sh(conj _ _)).
- intros k K;apply Hx;exact(N.le_trans _ _ _ K B).
- intros v w' k K _;apply Hr;exact(N.le_trans _ _ _ K B).
Qed.
Definition YlWx:specs:=[(strlit "keccak256",YlWv);(strlit "key_to_nibbles",YlCu);(strlit "alloc",Yfg 100)].
Definition key_fee:N:=Eval vm_compute in short_hash+YlCt+300.
Definition YlWy:spec:=fun vs w kx kr=>match vs with[_;_;panSem.Val(Word n)]=>w2n n<=32/\(forall k,k<=key_fee ->kx k) /\forall v w' k,k<=key_fee ->kr v w' k|_=>False end.
Lemma YlWz:FLOOKUP Yi(strlit "mpt_nibble_key")=Some([(strlit "m",One);(strlit "key",One);(strlit "klen",One)],(Yh guestFn_mpt_nibble_key,Comb[One;One])).
Proof. vm_compute;reflexivity. Qed.
Lemma key_ok:@spec_ok F(strlit "mpt_nibble_key")YlWy.
Proof.
refine(body_ok F YlWx 40 _ _ _ _ _ _ YlWz eq_refl _).
{ apply specs_cons;[exact YlWw|apply specs_cons;[exact(nib_ok F)|apply specs_cons;[exact(Qpi.YQi F)|apply specs_nil]]]. }
intros vs w kx kr Sh H.
destruct vs as[|[[a]|?|? ?] [|[[b]|?|? ?] [|[[n]|?|? ?] [|? ?]]]];try discriminate Sh;try contradiction;destruct H as(Le&Hx&Hr).
unfold guestFn_mpt_nibble_key,YlWx,YlWv,YlCu,Yfg;open_step;walk.
all:unfold after in*;try(split;[first[exact Le|vm_compute;discriminate]|]).
all:try solve[first[apply Hx|apply Hr];unfold key_fee,short_hash,YlCt in*;lia].
all:first[exact Le|vm_compute;discriminate].
Qed.
Theorem YlX0(s t:state 64 F)r k a b n:mapped s ->locals s=FEMPTY|++list.ZIP(List.map fst[(strlit "m",One);(strlit "key",One);(strlit "klen",One)],[ValWord a;ValWord b;ValWord n]) ->w2n n<=32 ->evaluate(Yh guestFn_mpt_nibble_key,s)=(r,t) ->r<>Some TimeOut ->source_work YE(Yh guestFn_mpt_nibble_key)s=Some k ->k<=key_fee.
Proof.
intros M L Le E Nt W.
pose proof(key_ok _ _ _ YlWz s _[ValWord a;ValWord b;ValWord n](fun k=>k<=key_fee)(fun _ _ k=>k<=key_fee)M(YEl _ s)L eq_refl(conj Le(conj(fun k K=>K)(fun _ _ k K=>K)))r t k E Nt W)as R.
destruct r as[[]|];try exact R;destruct R as(? &_&R);exact R.
Qed.
End KeyPrice.
End Qdle.
Module Qdlf.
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
Import QaR Qe7 Qaz QbZ QT QN QdX QhP Qs1 QBz QBT QDJ QEB QdJ8 QdJ7 Qpi QdIj QdXr QdYx QdYz.
Open Scope N_scope.
Open Scope hol_string_scope.
Local Opaque evaluate Yi guestAst source_work.
  Definition item_split:spec:=fun vs w kx kr=>(forall k,k<=item_cost ->kx k) /\ forall a b c d w' k,k<=item_cost ->(a=n2w 1 \/k<=1500) ->kr(panSem.RStruct[ValWord a;ValWord b;ValWord c;ValWord d])w' k.
Lemma item_decl:Yki(strlit "rlp_item") [(strlit "p",One);(strlit "len",One)] (Yh guestFn_rlp_item)quad.
Proof. look_up. Qed.
Ltac look:=repeat first[progress visit|progress unfold count_spec,slot_spec,Yfg,priced].
Theorem item_split_ok F:@spec_ok F(strlit "rlp_item")item_split.
Proof.
apply(body_ok F list_table 60 _ _ _ _ _(list_table_ok F)item_decl eq_refl);intros vs w kx kr Sh(Hx&Hr).
destruct vs as[|[[a]|?|? ?] [|[[b]|?|? ?] [|? ?]]];try discriminate Sh;clear Sh.
unfold guestFn_rlp_item;open_step;unfold list_table;look;unfold after,read_cost in*;try match goal with K:_<=count_steps _|- _=>apply count_all in K end;try solve[apply Hx;unfold item_cost,count_steps,count_base in*;lia].
all:try solve[apply Hr;[unfold item_cost,count_steps,count_base in*;lia|first[left;reflexivity|right;lia]]].
all:tests;numbers;lia.
Qed.
Local Transparent Yi guestAst.
Lemma fixed_item_decl:Yki(strlit "tx_fixed_bytes") [(strlit "arr",One);(strlit "i",One);(strlit "width",One)] (Yh guestFn_tx_fixed_bytes)One.
Proof. look_up. Qed.
Lemma scalar_item_decl:Yki(strlit "tx_scalar_item") [(strlit "arr",One);(strlit "i",One);(strlit "maxb",One)] (Yh guestFn_tx_scalar_item) (Comb[One;One]).
Proof. look_up. Qed.
Lemma list_item_decl:Yki(strlit "tx_list_item") [(strlit "arr",One);(strlit "i",One)] (Yh guestFn_tx_list_item) (Comb[One;One]).
Proof. look_up. Qed.
Lemma scalar_word_decl:Yki(strlit "tx_scalar_word") [(strlit "arr",One);(strlit "i",One);(strlit "maxb",One);(strlit "envcode",One)] (Yh guestFn_tx_scalar_word)One.
Proof. look_up. Qed.
Lemma scalar_wide_decl:Yki(strlit "tx_scalar_u256") [(strlit "arr",One);(strlit "i",One);(strlit "maxb",One)] (Yh guestFn_tx_scalar_u256)quad.
Proof. look_up. Qed.
Local Opaque Yi guestAst.
  Definition slot_read(vs:list(panSem.v 64)):Prop:=match vs with panSem.Val(Word arr)::panSem.Val(Word i)::_=>ordinaryDomain(arr+i*n2w 16)%w/\ordinaryDomain(arr+(i*n2w 16+n2w 8))%w|_=>False end.
Definition field(dear cheap:N) (P:panSem.v 64 ->Prop):spec:=fun vs w kx kr=>(forall k,k<=dear ->kx k) /\ forall v w' k,k<=cheap ->slot_read vs ->P v ->kr v w' k.
Definition field_cost:N:=item_cost+20000.
Definition item_specs:specs:=[(strlit "rlp_item",item_split)].
Lemma item_specs_ok F:@specs_ok F item_specs.
Proof. apply specs_cons;[apply item_split_ok|apply specs_nil]. Qed.
Ltac field_pay Hx Hr:=unfold after,field_cost in*;first[apply Hx;lia|apply Hr;[lia|first[assumption|split;assumption]|first[exact I|idtac]]].
Ltac iwalk:=repeat first[progress lwalk|progress unfold item_split,field].
Lemma kind_cheap(a:word 64)k:(a=n2w 1 \/k<=1500) ->(if word_cmp NotEqual a(n2w 0)then n2w 1 else n2w 0:word 64)=n2w 0 ->k<=1500.
Proof. intros[->|L]H;[vm_compute in H;discriminate H|exact L]. Qed.
Ltac kinds:=repeat match goal with H:?a=n2w 1 \/_,G:(if word_cmp NotEqual ?a(n2w 0)then _ else _)=n2w 0|- _=>pose proof(kind_cheap _ _ H G);clear H end.
Theorem fixed_item_ok F:@spec_ok F(strlit "tx_fixed_bytes") (field field_cost 2000(fun _=>True)).
Proof.
apply(body_ok F item_specs 60 _ _ _ _ _(item_specs_ok F)fixed_item_decl eq_refl);intros vs w kx kr Sh(Hx&Hr).
destruct vs as[|[[a]|?|? ?] [|[[i]|?|? ?] [|[[c]|?|? ?] [|? ?]]]];try discriminate Sh;clear Sh.
unfold guestFn_tx_fixed_bytes,item_specs;cbn[Yh body].
iwalk;kinds;field_pay Hx Hr.
Qed.
Theorem list_item_ok F:@spec_ok F(strlit "tx_list_item") (field field_cost field_cost(fun _=>True)).
Proof.
apply(body_ok F item_specs 60 _ _ _ _ _(item_specs_ok F)list_item_decl eq_refl);intros vs w kx kr Sh(Hx&Hr).
destruct vs as[|[[a]|?|? ?] [|[[i]|?|? ?] [|? ?]]];try discriminate Sh;clear Sh.
unfold guestFn_tx_list_item,item_specs;cbn[Yh body].
iwalk;field_pay Hx Hr.
Qed.
Definition scalar_field(dear cheap:N):spec:=fun vs w kx kr=>(forall k,k<=dear ->kx k) /\ forall p n w' k,k<=cheap ->slot_read vs ->kr(panSem.RStruct[ValWord p;ValWord n])w' k.
Theorem scalar_item_ok F:@spec_ok F(strlit "tx_scalar_item") (scalar_field(item_cost+3000)2500).
Proof.
apply(body_ok F item_specs 60 _ _ _ _ _(item_specs_ok F)scalar_item_decl eq_refl);intros vs w kx kr Sh(Hx&Hr).
destruct vs as[|[[a]|?|? ?] [|[[i]|?|? ?] [|[[c]|?|? ?] [|? ?]]]];try discriminate Sh;clear Sh.
unfold guestFn_tx_scalar_item,item_specs;cbn[Yh body].
iwalk;kinds;unfold after in*;first[apply Hx;lia|apply Hr;[lia|split;assumption]].
Qed.
Definition scalar_specs:specs:=[(strlit "tx_scalar_item",scalar_field(item_cost+3000)2500);(strlit "u256_from_be",priced YRK(fun _ _=>True))].
Lemma scalar_specs_ok F:@specs_ok F scalar_specs.
Proof. apply specs_cons;[apply scalar_item_ok|apply specs_cons;[apply Yhx2|apply specs_nil]]. Qed.
Theorem scalar_wide_ok F:@spec_ok F(strlit "tx_scalar_u256") (field field_cost 12000(fun _=>True)).
Proof.
apply(body_ok F scalar_specs 60 _ _ _ _ _(scalar_specs_ok F)scalar_wide_decl eq_refl);intros vs w kx kr Sh(Hx&Hr).
destruct vs as[|[[a]|?|? ?] [|[[i]|?|? ?] [|[[c]|?|? ?] [|? ?]]]];try discriminate Sh;clear Sh.
unfold guestFn_tx_scalar_u256,scalar_specs;cbn[Yh body].
repeat first[progress iwalk|progress unfold scalar_field,priced].
all:try match goal with H:(if word_cmp Lower(n2w 32) ?n then _ else _)=n2w 0|- _=>apply Yyi in H;cbn[word_cmp]in H;rewrite Ypa in H;apply N.ltb_ge in H;change(w2n(n2w 32:word 64))with 32 in H end.
all:cbn[YRK]in*;field_pay Hx Hr.
Qed.
Theorem scalar_word_ok F:@spec_ok F(strlit "tx_scalar_word") (field field_cost 5000(fun _=>True)).
Proof.
apply(body_ok F scalar_specs 60 _ _ _ _ _(scalar_specs_ok F)scalar_word_decl eq_refl);intros vs w kx kr Sh(Hx&Hr).
destruct vs as[|[[a]|?|? ?] [|[[i]|?|? ?] [|[[c]|?|? ?] [|[[e]|?|? ?] [|? ?]]]]];try discriminate Sh;clear Sh.
unfold guestFn_tx_scalar_word,scalar_specs;cbn[Yh body].
repeat first[progress iwalk|progress unfold scalar_field];try solve[field_pay Hx Hr].
match goal with H:(if word_cmp Lower(n2w 8) ?n then _ else _)=n2w 0|- _=>apply Yyi in H;cbn[word_cmp]in H;rewrite Ypa in H;apply N.ltb_ge in H;change(w2n(n2w 8:word 64))with 8 in H;rewrite<-(n2w_w2n n);set(m:=w2n n)in*;clearbody m;rename H into M8 end.
match goal with|- goes _ _(While _ _) ?l _ _ _ _ _ _=>apply(YeY(up_with l(strlit "j") (strlit "v")m 60 4000))end.
{ exists 0;eexists;split;[lia|split;[reflexivity|unfold after in*;lia]]. }
intros l u b(j&x&Lj& -> &Pay);apply kept_turn;[let z:=fresh in set(z:=pcost _);vm_compute in z;subst z;apply Hx;unfold after,field_cost in*;lia|reduce;split;intro G].
- apply more_up in G;[|unfold wrap;lia|unfold wrap;lia];lwalk;try solve[field_pay Hx Hr].
exists(j+1);eexists;split;[lia|split;[rewrite(plus_one j);reflexivity|unfold after in*;lia]].
- lwalk;field_pay Hx Hr.
Qed.
End Qdlf.
Module Qdlg.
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
Import QaR Qe7 Qaz QbZ Qap QT QN Qbt QdX QhP Qs1 QBz QBT QDJ QEB QdJ8 QdJ7 QdJ9 Qpi QdIj QdXr QdYx QdYz QdZ3 Qdlf.
Open Scope N_scope.
Open Scope hol_string_scope.
Local Opaque evaluate Yi guestAst source_work.
  Local Transparent Yi guestAst.
Lemma slices_decl:Yki(strlit "rlp_list_to_slices") [(strlit "p",One);(strlit "len",One)] (Yh guestFn_rlp_list_to_slices) (Comb[One;One]).
Proof. look_up. Qed.
Lemma hashes_decl:Yki(strlit "decode_blob_hashes") [(strlit "p",One);(strlit "len",One)] (Yh guestFn_decode_blob_hashes) (Comb[One;One]).
Proof. look_up. Qed.
Lemma access_decl:Yki(strlit "decode_access_list") [(strlit "p",One);(strlit "len",One)] (Yh guestFn_decode_access_list) (Comb[One;One]).
Proof. look_up. Qed.
Lemma authorizations_decl:Yki(strlit "decode_authorizations") [(strlit "p",One);(strlit "len",One)] (Yh guestFn_decode_authorizations) (Comb[One;One]).
Proof. look_up. Qed.
Local Opaque Yi guestAst.
Definition walk_state(E:env)x p c a0(l:env) (_:world) (a:N):Prop:=exists i,inside p(16*i) /\l=upd x(ValWord(n2w i))E/\a<=a0+c*i.
Definition slots_most:N:=1944059872.
Lemma few_slots p i:inside p(16*i) ->i+1<slots_most.
Proof. intro In;pose proof(Y3N _ _ In)as Top;unfold Yg9,slots_most in*;lia. Qed.
Lemma pair_words(v:panSem.v 64):shape_of v=Comb[One;One] ->exists a b,v=panSem.RStruct[ValWord a;ValWord b].
Proof.
destruct v as[?|vs|? ?];try discriminate;cbn[shape_of];intro H;injection H as H.
destruct vs as[|a[|b[|? ?]]];try discriminate H;injection H as A B.
destruct a as[[a]|?|? ?];try discriminate A;destruct b as[[b]|?|? ?];try discriminate B;do 2 eexists;reflexivity.
Qed.
Ltac pairs:=match goal with H:shape_of ?v=Comb[One;One] |- _=>let E:=fresh "E" in destruct(pair_words v H)as(? & ? &E);first[is_var v;subst v|injection E as E;subst];clear H;cbv iota beta end.
Definition copy_most:N:=Eval vm_compute in copy_price[ValWord(n2w 0);ValWord(n2w 0);ValWord(n2w 32)].
Ltac short_copy:=match goal with H:_<=copy_price ?v|- _=>closed_last v;change(copy_price v)with copy_most in H end.
Definition list_specs:specs:=[(strlit "rlp_item",item_split);(strlit "rlp_list_to_slices",Yfg slices_cost);(strlit "alloc",Yfg 84);(strlit "memcpy",guarded fits copy_price YkQk); (strlit "tx_fixed_bytes",field field_cost 2000(fun _=>True));(strlit "tx_list_item",field field_cost field_cost(fun _=>True)); (strlit "tx_scalar_word",field field_cost 5000(fun _=>True));(strlit "tx_scalar_u256",field field_cost 12000(fun _=>True))].
Lemma list_specs_ok F:@specs_ok F list_specs.
Proof.
apply specs_cons;[apply item_split_ok|].
apply specs_cons;[exact(YuX F _ _ _ _ _ slices_decl(slices_price F))|].
apply specs_cons;[apply(QBz.fixed_spec F _ _ _ _ _ alloc_decl);vm_compute;reflexivity|].
apply specs_cons;[apply YkQn|].
apply specs_cons;[apply fixed_item_ok|apply specs_cons;[apply list_item_ok|apply specs_cons;[apply scalar_word_ok|apply specs_cons;[apply scalar_wide_ok|apply specs_nil]]]].
Qed.
Ltac mwalk:=repeat first[pairs|progress iwalk|open_guard|settle|short_copy].
Ltac take Hx:=apply kept_turn;[let z:=fresh in set(z:=pcost _);vm_compute in z;subst z;apply Hx|reduce;split;intro G].
Ltac walk_array name i c:=match goal with|- goes _ _(While _ _) ?E _ ?a _ _ _ _=>match E with context[(name,panSem.RStruct[panSem.Val(Word ?x);_])]=>apply(YeY(walk_state E i x c a));[exists 0;split;[left;reflexivity|split;[reflexivity|lia]]|]end end.
Ltac next_element In i:=exists(i+1);split;[first[match goal with S:slot_read(panSem.Val(Word ?x)::panSem.Val(Word(n2w i))::_) |- inside ?x _=>exact(next_slice x i In(proj1 S) (proj2 S))end|match goal with A:ordinaryDomain(?x+n2w i*n2w 16)%w,B:ordinaryDomain(?x+(n2w i*n2w 16+n2w 8))%w|- inside ?x _=>exact(next_slice x i In A B)end] |split;[rewrite(plus_one i);reflexivity|]].
Local Opaque item_cost slices_cost.
Definition hash_step:N:=2600+copy_most.
Definition hashes_price:N:=slices_cost+field_cost+3000+hash_step*slots_most.
Theorem hashes_work F:@Yb7 F YE(Yh guestFn_decode_blob_hashes)hashes_price.
Proof.
refine(Ypu F list_specs 60 _[strlit "p";strlit "len"]_(list_specs_ok F)_).
intros vs w L;destruct vs as[|p[|len[|? ?]]];try discriminate L;clear L.
set(kx:=fun k:N=>k<=hashes_price);set(kr:=fun(_:panSem.v 64) (_:world) (k:N)=>k<=hashes_price).
assert(Hx:forall k,k<=hashes_price ->kx k)by(intros k H;exact H).
assert(Hr:forall v w' k,k<=hashes_price ->kr v w' k)by(intros ? ? k H;exact H).
change(fun(_:env) (_:world) (k:N)=>k<=hashes_price)with(fun(_:env) (_:world)=>kx).
clearbody kx kr.
unfold guestFn_decode_blob_hashes,list_specs;cbn[Yh body].
mwalk;try(apply Hx;unfold after,hashes_price in*;lia).
walk_array(strlit "lst") (strlit "i")hash_step.
intros l u b(i&In& -> &Pay);pose proof(few_slots _ _ In)as Few.
assert(Room:b+hash_step<=slices_cost+1000+hash_step*slots_most)by(unfold after in*;nia).
take Hx;[unfold after,hashes_price in*;lia| |].
all:mwalk;try(apply Hx;unfold after,hashes_price,hash_step in*;lia).
all:try(apply Hr;unfold after,hashes_price,hash_step in*;lia).
next_element In i;unfold after,hash_step in*;lia.
Qed.
Definition record_step:N:=item_cost+2*slices_cost+2*field_cost+10000+hash_step*slots_most.
Definition records_price:N:=slices_cost+3000+record_step*slots_most.
Theorem records_work F:@Yb7 F YE(Yh guestFn_decode_access_list)records_price.
Proof.
refine(Ypu F list_specs 60 _[strlit "p";strlit "len"]_(list_specs_ok F)_).
intros vs w L;destruct vs as[|p[|len[|? ?]]];try discriminate L;clear L.
set(kx:=fun k:N=>k<=records_price);set(kr:=fun(_:panSem.v 64) (_:world) (k:N)=>k<=records_price).
assert(Hx:forall k,k<=records_price ->kx k)by(intros k H;exact H).
assert(Hr:forall v w' k,k<=records_price ->kr v w' k)by(intros ? ? k H;exact H).
change(fun(_:env) (_:world) (k:N)=>k<=records_price)with(fun(_:env) (_:world)=>kx).
clearbody kx kr.
unfold guestFn_decode_access_list,list_specs;cbn[Yh body].
mwalk;try(apply Hx;unfold after,records_price in*;lia).
walk_array(strlit "lst") (strlit "i")record_step.
intros l u b(i&In& -> &Pay);pose proof(few_slots _ _ In)as Few.
assert(Room:b+record_step<=slices_cost+1000+record_step*slots_most)by(unfold after in*;nia).
take Hx;[unfold after,records_price in*;lia| |].
all:mwalk;try(apply Hx;unfold after,records_price,record_step,field_cost in*;lia).
all:try(apply Hr;unfold after,records_price,record_step in*;lia).
match goal with|- goes _ _ _ _ _ ?t _ _ _ _=>assert(Start:t<=b+item_cost+2*slices_cost+field_cost+4000)by(unfold after in*;lia);revert Start;generalize t;intros t0 Start end.
walk_array(strlit "slots") (strlit "j")hash_step.
intros l u' e(j&In' & -> &Pay');clear G;pose proof(few_slots _ _ In')as Few'.
assert(Room':e+hash_step<=b+item_cost+2*slices_cost+field_cost+4000+hash_step*slots_most)by nia.
take Hx;[unfold after,records_price,record_step in*;lia| |].
all:mwalk;try(apply Hx;unfold after,records_price,record_step,hash_step in*;lia).
1:{ next_element In' j;unfold after,hash_step in*;lia. }
next_element In i;unfold after,record_step,hash_step in*;lia.
Qed.
Definition grant_step:N:=item_cost+slices_cost+field_cost+60000.
Definition grants_price:N:=slices_cost+3000+grant_step*slots_most.
Theorem grants_work F:@Yb7 F YE(Yh guestFn_decode_authorizations)grants_price.
Proof.
refine(Ypu F list_specs 60 _[strlit "p";strlit "len"]_(list_specs_ok F)_).
intros vs w L;destruct vs as[|p[|len[|? ?]]];try discriminate L;clear L.
set(kx:=fun k:N=>k<=grants_price);set(kr:=fun(_:panSem.v 64) (_:world) (k:N)=>k<=grants_price).
assert(Hx:forall k,k<=grants_price ->kx k)by(intros k H;exact H).
assert(Hr:forall v w' k,k<=grants_price ->kr v w' k)by(intros ? ? k H;exact H).
change(fun(_:env) (_:world) (k:N)=>k<=grants_price)with(fun(_:env) (_:world)=>kx).
clearbody kx kr.
unfold guestFn_decode_authorizations,list_specs;cbn[Yh body].
mwalk;try(apply Hx;unfold after,grants_price in*;lia).
walk_array(strlit "lst") (strlit "i")grant_step.
intros l u b(i&In& -> &Pay);pose proof(few_slots _ _ In)as Few.
assert(Room:b+grant_step<=slices_cost+1000+grant_step*slots_most)by(unfold after in*;nia).
take Hx;[unfold after,grants_price in*;lia| |].
all:mwalk;try(apply Hx;unfold after,grants_price,grant_step,field_cost in*;lia).
all:try(apply Hr;unfold after,grants_price,grant_step in*;lia).
all:next_element In i;unfold after,grant_step in*;lia.
Qed.
End Qdlg.
Module MappedSelectedCopy.
Import Base Classical.
Import words.
Import finite_map alist.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ Qaf QU.
Open Scope N_scope.
Import QyL QaO QbI.
Import asm.
Import Qsy Qeb QPg Qcj QPa QG Qtw QAr QPO Qoz Qaq Qtb QlA QbL QPH QaB QZ Qet Qao QxG Qak QBG Qhh Qaj QbJ.
Import list.
Import QQ QGG QRQ QbK Qcu QsL Qc5 QFC QgG QU5 QjD QE6 QdI Qbp QY Qa4 Qug QdE QbT QRc QsQ Qkr Qgj Qaj Qab QaB.
Import QaU Qck Qag QbA Qvn Qcs Qkt.
Import Qa9B Qon FrameIterationWork Qbd QaF.
Import Qa9C QC7.
Import Qbn QFP Qa9E Qa9F Qa9G Q4B Qfo Qa9H Qa3 Qih Qf3 Qb9 Qta Qc2 Qjs Qd5 Qbm Qao QaI Qam QbN.
Import lemmas.
Import Qrl QeZ Qbb Qakc Qa3D Qdb Qmk Qyh QaY QaB Qap Qaz QbZ QA6 Qb4 Qh4 QBf.
Lemma normal_bind_grades {F} name sh f es p(s t:state 64 F)k:evaluate(DecCall name sh f es p,s)=(None,t) ->source_work YE(DecCall name sh f es p)s=Some k ->exists vs b ls rt val z u i j,extra.OPT_MMAP(eval s)es=Some vs/\ lookup_code(code s)f vs=Some(b,(ls,rt)) /\ evaluate(b,set_locals ls(dec_clock s))=(Some(panSem.Return val),z) /\ source_work YE b(set_locals ls(dec_clock s))=Some i/\ evaluate(p,set_var name val(set_locals(locals s)z))=(None,u) /\ source_work YE p(set_var name val(set_locals(locals s)z))=Some j/\ k=YE(DecCall name sh f es p)+(i+j).
Proof.
intros E W;rewrite evaluate_eqn in E;cbn[evaluate_body]in E;rewrite YaR in W;cbn[work_layer]in W;unfold YgT in W.
destruct(extra.OPT_MMAP _ _)as[vs|]eqn:A;try discriminate E.
destruct(lookup_code _ _ _)as[[b[ls rt]]|]eqn:L;try discriminate E.
destruct(clock s=?0);try discriminate E;rewrite fix_clock_evaluate in E.
destruct(evaluate(b,_))as[[r|]z]eqn:R;[destruct r as[| | | |val| |]|];try discriminate E.
destruct(_&&_)%bool;try discriminate E;destruct(evaluate(p,_))as[o u]eqn:P in E;injection E as ->End.
destruct(YaB YE b(set_locals ls(dec_clock s)))as(i&I).
destruct(YaB YE p(set_var name val(set_locals(locals s)z)))as(j&J).
rewrite I,J in W;injection W as<-;exists vs,b,ls,rt,val,z,u,i,j;repeat split;assumption.
Qed.
Import QlE QaA Qakr QaDD QUm Q9t Qdb.
Import Parameters.
Local Opaque Yi evaluate.
End MappedSelectedCopy.
Module Qdlh.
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
Import QaR Qe7 Qaz QbZ Qap QT QN Qbt QdX QhP Qs1 QBz QBT QDJ QEB QdJ8 QdJ7 Qpi QdIj QdXr QdYx QdYz QdZ3 Qdlf.
Open Scope N_scope.
Open Scope hol_string_scope.
Local Opaque evaluate Yi guestAst source_work.
Import Qdlg QJ QcM.
  Definition list_loop(p:prog 64):prog 64:=match p with DecCall _ _ _ _(DecCall _ _ _ _(Dec _ _ _(Seq w _)))=>w|_=>panLang.Skip end.
Definition loop_test(p:prog 64):exp 64:=match p with While g _=>g|_=>Const(n2w 0)end.
Definition loop_round(p:prog 64):prog 64:=match p with While _ q=>q|_=>panLang.Skip end.
Definition records_round:=loop_round(list_loop(Yh guestFn_decode_access_list)).
Definition grants_round:=loop_round(list_loop(Yh guestFn_decode_authorizations)).
Definition records_test:=loop_test(list_loop(Yh guestFn_decode_access_list)).
Definition grants_test:=loop_test(list_loop(Yh guestFn_decode_authorizations)).
Local Opaque item_cost slices_cost.
  Ltac parts:=match goal with|- context[EL ?i ?l] =>destruct(EL i l)as[[?]|?|? ?];cbv iota beta end.
Ltac rwalk:=repeat first[progress mwalk|parts].
Theorem record_work F:@Yb7 F YE records_round record_step.
Proof.
refine(Ypu F list_specs 60 _(List.map strlit["i";"recs";"lst"])_(list_specs_ok F)_).
intros vs w L;destruct vs as[|i[|recs[|lst[|? ?]]]];try discriminate L;clear L.
set(kx:=fun k:N=>k<=record_step).
assert(Hx:forall k,k<=record_step ->kx k)by(intros k H;exact H).
change(fun(_:env) (_:world) (k:N)=>k<=record_step)with(fun(_:env) (_:world)=>kx).
change(fun(_:panSem.v 64) (_:world) (k:N)=>k<=record_step)with(fun(_:panSem.v 64) (_:world)=>kx).
clearbody kx.
unfold records_round,list_loop,loop_round,guestFn_decode_access_list,list_specs;cbn[Yh body].
rwalk;try(apply Hx;unfold after,record_step,field_cost in*;lia).
match goal with|- goes _ _ _ _ _ ?t _ _ _ _=>assert(Start:t<=item_cost+2*slices_cost+field_cost+4000)by(unfold after in*;lia);revert Start;generalize t;intros t0 Start end.
walk_array(strlit "slots") (strlit "j")hash_step.
intros l9 u' e(j&In' & -> &Pay');pose proof(few_slots _ _ In')as Few'.
assert(Room':e+hash_step<=item_cost+2*slices_cost+field_cost+4000+hash_step*slots_most)by nia.
take Hx;[unfold after,record_step in*;lia| |].
all:mwalk;try(apply Hx;unfold after,record_step,hash_step in*;lia).
next_element In' j;unfold after,hash_step in*;lia.
Qed.
Theorem grant_work F:@Yb7 F YE grants_round grant_step.
Proof.
refine(Ypu F list_specs 60 _(List.map strlit["i";"recs";"lst"])_(list_specs_ok F)_).
intros vs w L;destruct vs as[|i[|recs[|lst[|? ?]]]];try discriminate L;clear L.
set(kx:=fun k:N=>k<=grant_step).
assert(Hx:forall k,k<=grant_step ->kx k)by(intros k H;exact H).
change(fun(_:env) (_:world) (k:N)=>k<=grant_step)with(fun(_:env) (_:world)=>kx).
change(fun(_:panSem.v 64) (_:world) (k:N)=>k<=grant_step)with(fun(_:panSem.v 64) (_:world)=>kx).
clearbody kx.
unfold grants_round,list_loop,loop_round,guestFn_decode_authorizations,list_specs;cbn[Yh body].
rwalk;try(apply Hx;unfold after,grant_step,field_cost in*;lia).
Qed.
  End Qdlh.
Module Qdli.
Import words alignment.
Import lemmas.
Import extra.
Import asm.
Import QaP QaT QkC QaEx Qh5 Qab Qaw QcE Qb7 Qai Qfy.
Import Base Classical.
Import finite_map.
Import mlstring.
Import panLang.
Import panSem panProps.
Import ffi.
Import Challenge SourceSemantics NatE SubmissionModel Observations.
Import Ast GasLimit HostMemory.
Import Submission.
Import QG QgV QN QT QQ QJ QbY QxZ Qqm Qi2 Qa4 QaH.
Import FrameIterationWork.
Import Qva Qa3 Qe4 QcL Qdk QdIm.
Import string.
Import QSV QdIs QdIt Qgf QdJ4.
Import QsC Qad Qci Qar Qc6 QcM Qs1 Qpi.
Import ListNotations. Open Scope N_scope. Open Scope hol_string_scope.
Local Opaque evaluate Yi guestAst panSem.evaluate evaluate_decls.
Import QdW3 Qa4y.
  Definition hashes_mark(p:prog 64):bool:=match p with Dec v _ _(Dec t _ _(Dec n _ _(Dec h _ _ _)))=>bool_decide(v=strlit "pl")&&bool_decide(t=strlit "txs")&&bool_decide(n=strlit "ntx")&&bool_decide(h=strlit "vh")|_=>false end.
Theorem hashes_heap {F}(start u:state 64 F):mapped start ->base_addr start=n2w 2701131776 ->YB QG.entry_call start 0 ->YA QG.entry_call start 0 ->reached QG.entry_call start YyW u ->has_heap u/\ room u<=251658241.
Proof.
intros M B U P Site.
assert(A:YZ u).
{ refine(Yli hashes_mark start u YyW 0 _ _ eq_refl eq_refl _ _ _ M B U P eq_refl Site(N.le_0_l _)).
- vm_compute;reflexivity.
- vm_compute;reflexivity.
- vm_compute;reflexivity.
- destruct tag;reflexivity.
- intros tag tail;destruct tag;vm_compute;reflexivity. }
destruct A as(h&fp&sp& (Ph&_) & (Low&High&_)).
split;[exists(w2n h);exists h;split;[exact Ph|split;[lia|exact High]]|].
change(2701131776<=w2n h)in Low;change(w2n h<=2952790016)in High.
unfold Qc6.room,Qev.Yo8;rewrite Ph;cbn[ValWord];change(w2n Qad.Yy)with 2952790016.
rewrite(proj2(N.leb_le _ _)High). destruct(2952790016<? 2952790016-w2n h)eqn:Q;[apply N.ltb_lt in Q|];lia.
Qed.
Definition hashes_price:N:=Eval vm_compute in hashes_flat+hashes_rate*251658241.
Print hashes_price.
Theorem hashes_covered:Yjy YyW hashes_price.
Proof.
refine(Ybk _ _ _(Yad _ _ Ygd Ycw)).
intros input ctxt s0 k(D&Facts).
unfold start_setup in D;unfold YeT in Facts;cbv zeta in Facts;destruct Facts as(M&Sites&_).
pose proof(Yac _ _ _ D)as B.
destruct(Yf6(set_clock k s0)M B(Yf7 _(proj1 M)Sites))as(U&P).
intros u r z j At Mu E Nt W.
destruct(hashes_heap _ u M B U P At)as[Heap Cap].
pose proof(YkVO _ _ _ _ _(hashes_ok _ _)u r z j At Mu Heap E Nt W)as Le.
pose proof(N.mul_le_mono_l _ _ hashes_rate Cap);unfold hashes_price,hashes_flat,hashes_rate in*;lia.
Qed.
End Qdli.
Module Qdlj.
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
Import Q7Z QWD Qa6.
Import Qa0a Qap Qaz QbZ Qe7 QaR QdX QdXr QdYx QdYz Qdlf Qdlg QdZe.
Import FrameIterationWork(YPR).
Import MappedSelectedCopy(normal_bind_grades).
Import QdW0 QdZ3 Qdlh Qi7 QdW1 Qc6 QcM Q78 QKT Qaq QJ Qgf.
Import QdWN Qc6 QcM QaKr QaX QsA QdX QdZe QaW QcC Qc9 QdlV Qdle QbH Qt2 Qav QKT.
Open Scope N_scope.
Open Scope hol_string_scope.
Local Opaque evaluate Yi guestAst source_work.
  Local Abbreviation root:=QG.entry_call.
Definition callers(marker:prog 64 ->bool)f sites:=YAU marker Ymt(fun n=>bool_decide(n=f)) /\ excludes_site(Yip marker Ymt)(fun _=>true)root=true/\ marker root=false/\YeM(invokes_name f)root=sites.
Lemma guest_callers {F} marker f sites body(start en:state 64 F):callers marker f sites ->marker body=true ->code start=Yi ->reached root start body en ->exists site caller args ls rt,List.In site sites/\reached root start site caller/\YN site f args/\QJ.entry_call caller f args body ls rt/\en=set_locals ls(dec_clock caller).
Proof.
intros((D&Parents) &Allowed&Off&Sites)Mark C At.
destruct(Ygi _ _ _ D Parents root start en body C Allowed Off At Mark)as(p&s&Seen&_& [Bad|(n&args&ls&rt&Name&Call&Enter& ->)]);[discriminate Bad|].
apply bool_decide_spec in Name;subst n.
assert(Inv:invokes_name f p=true)by(destruct p;cbn[YN]in Call;try contradiction;destruct Call as[->_];apply bool_decide_spec;reflexivity).
pose proof(Yc3 _ _ _ _ _ C Seen Inv)as Only;rewrite Sites in Only;eauto 12.
Qed.
Definition YlX1(p:prog 64):=match p with Seq(If _(Seq(panLang.Call _ f _)_)_)(DecCall k _ g _ _)=>bool_decide(f=strlit "keccak256")&&bool_decide(k=strlit "nb2")&&bool_decide(g=strlit "alloc")|_=>false end.
Definition get_mark(p:prog 64):=match p with DecCall k _ f _(DecCall m _ g _ _)=>bool_decide(k=strlit "mark")&&bool_decide(f=strlit "heap_mark")&&bool_decide(m=strlit "nk")&&bool_decide(g=strlit "mpt_nibble_key")|_=>false end.
Definition set_mark(p:prog 64):=match p with DecCall k _ f _(Dec r _ _ _)=>bool_decide(k=strlit "nk")&&bool_decide(f=strlit "mpt_nibble_key")&&bool_decide(r=strlit "root")|_=>false end.
Definition Yp9:=Yh guestFn_mpt_get.
Definition YlX2(p:prog 64):=match p with DecCall k _ f _(DecCall _ _ g _ _)=>bool_decide(k=strlit "nk")&&bool_decide(f=strlit "mpt_nibble_key")&&bool_decide(g=strlit "trie_walk")|_=>false end.
Definition get_site:=match Yp9 with DecCall _ _ _ _ q=>q|_=>panLang.Skip end.
Definition set_sites:=Eval vm_compute in YeM(invokes_name(strlit "mpt_set"))root.
Definition short_site(p:prog 64):Prop:=match p with panLang.Call _ _(_::_::Const c::_)=>w2n c<=32|_=>p=indexed_set_call end.
Example nibble_callers:callers YlX1(strlit "mpt_nibble_key")[get_site;setter_body] /\YlX1 nibble_body=true.
Proof. Local Transparent Yi guestAst. vm_compute;repeat split;reflexivity. Qed.
Example get_callers:callers get_mark(strlit "mpt_get")[] /\get_mark Yp9=true.
Proof. vm_compute;repeat split;reflexivity. Qed.
Example set_callers:callers set_mark(strlit "mpt_set")set_sites/\set_mark setter_body=true.
Proof. vm_compute;repeat split;reflexivity. Qed.
Example sites_short:List.Forall short_site set_sites.
Proof. unfold set_sites;repeat constructor;try(vm_compute;discriminate);vm_compute;reflexivity. Qed.
Local Opaque Yi guestAst.
Example get_route:unique_route[binding_tail]YlX2 Yp9 get_site.
Proof. vm_compute;repeat split;reflexivity. Qed.
Lemma YlX3 {F}(start s:state 64 F):code start=Yi ->~reached root start get_site s.
Proof.
intros C At;destruct(YeW _ _ _ _ _ _ get_route C At)as(en&R&_).
destruct(guest_callers _ _ _ _ _ _(proj1 get_callers)(proj2 get_callers)C R)as(? & ? & ? & ? & ? & [] &_).
Qed.
Lemma entry_facts f ps body sh vs b ls rt:FLOOKUP Yi f=Some(ps,(body,sh)) ->lookup_code Yi f vs=Some(b,(ls,rt)) ->b=body/\ls=FEMPTY|++list.ZIP(List.map fst ps,vs) /\List.map snd ps=List.map(shape_of(a:=64))vs.
Proof.
intros D L;unfold lookup_code in L;rewrite D in L;destruct(_&&_)%bool eqn:B in L;[|discriminate L];injection L as<- <- _.
apply andb_true_iff in B as(_&B);apply bool_decide_spec in B;split;[reflexivity|split;[reflexivity|]].
clear -B;induction B as[|x y l m H _ IH];[reflexivity|cbn[List.map];f_equal;[exact H|exact IH]].
Qed.
Lemma YlX4:FLOOKUP Yi(strlit "rlp_encode_word")=Some([(strlit "dst",One);(strlit "w",One)],(Yh guestFn_rlp_encode_word,One)).
Proof. vm_compute;reflexivity. Qed.
Lemma YlX5:exists ps rt,FLOOKUP Yi(strlit "mpt_set")=Some(ps,(setter_body,rt)) /\List.map fst ps=List.map strlit["m";"key";"klen";"vptr";"vlen"].
Proof. do 2 eexists;split;vm_compute;reflexivity. Qed.
Lemma YlX6 {F}(start s:state 64 F):mapped start ->reached root start indexed_set_call s ->exists n,Ya s(strlit "klen")n/\w2n n<=32.
Proof.
intros M At;destruct(YeW _ _ _ _ _ _ index_encoder_path(proj1 M)At)as(row&Seen&Path).
destruct Path as(b&en& [= <-] &Bind&b2&en2& [= <-] &Edge&_& <-);inversion Edge;subst.
pose proof(path_mapped _ _ _ _ M Seen)as Mr.
destruct(Yl0 _ _ _ _ _ _ _ _ _ _ index_encoder_path(proj1 Mr)Bind)as(body&ls&rt&val&z& (vs&Args&Look&Tick) &Run& ->).
rewrite(proj1 Mr)in Look;destruct(entry_facts _ _ _ _ _ _ _ _ YlX4 Look)as(-> &Els&Sh).
lazymatch type of Run with evaluate(_,?en)=_=>destruct(YaB YE(Yh guestFn_rlp_encode_word)en)as[k W]end.
assert(Ret:YEP 1 9 val).
{ refine(run_paid F _ _ _ _ _ _ z vs val k(fun v _=>YEP 1 9 v)(Yhwj F)YlX4 _ _ _ _ Run W);[exact Mr|exact Els|exact Sh|].
intros w;split;[intros;exact Logic.I|intros v w' j _ P;exact(proj2 P)]. }
destruct val as[[c]|?|? ?];try contradiction;exists c;split;[|destruct Ret;lia].
unfold Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity.
Qed.
Lemma YlX7 {F}(start s:state 64 F):mapped start ->reached root start setter_body s ->exists a b n,Ya s(strlit "m")a/\Ya s(strlit "key")b/\Ya s(strlit "klen")n/\w2n n<=32.
Proof.
intros M At;destruct(guest_callers _ _ _ _ _ _(proj1 set_callers)(proj2 set_callers)(proj1 M)At)as(site&c&args&ls&rt&In&Rc&Call& (vs&Args&Look&Tick) & ->).
pose proof(path_mapped _ _ _ _ M Rc)as Mc;pose proof(proj1(List.Forall_forall _ _)sites_short _ In)as Short.
assert(Val:exists n,List.nth_error vs 2=Some(ValWord n) /\w2n n<=32).
{ unfold short_site in Short.
assert(Fix:(exists x y e l,args=x::y::Const e::l/\w2n e<=32) \/(site=indexed_set_call/\args=YcI8)).
{ clear Short;unfold set_sites in In;cbn[List.In]in In.
repeat match type of In with _ \/_=>destruct In as[In|In]end;try contradiction;subst site;cbn[YN]in Call;destruct Call as[_<-];first[left;do 4 eexists;split;[reflexivity|vm_compute;discriminate]|right;split;vm_compute;reflexivity]. }
destruct Fix as[(x&y&e&l& -> &Le)|(-> & ->)].
- cbn[extra.OPT_MMAP]in Args;destruct(eval c x);[|discriminate Args];destruct(eval c y);[|discriminate Args];cbn[eval]in Args;destruct(extra.OPT_MMAP(eval c)l);[|discriminate Args].
injection Args as<-;exists e;split;[reflexivity|exact Le].
- destruct(YlX6 start c M Rc)as(n&Kn&Le);exists n;split;[|exact Le].
let a:=eval hnf in YcI8 in change(extra.OPT_MMAP(eval c)a=Some vs)in Args.
cbn[extra.OPT_MMAP]in Args;repeat(match type of Args with context[eval c ?e]=>lazymatch e with Var Local _=>idtac|Var Global _=>idtac|_=>idtac end;destruct(eval c e)eqn:?;[|discriminate Args]end).
injection Args as<-;cbn[List.nth_error];match goal with H:eval c(Var Local(strlit "klen"))=_|-_=>cbn[eval]in H;unfold Ya in Kn;rewrite Kn in H;symmetry;exact H end. }
destruct YlX5 as(ps&r0&D&Names).
rewrite(proj1 Mc)in Look;destruct(entry_facts _ _ _ _ _ _ _ _ D Look)as(_&Els&Sh).
rewrite Names in Els;destruct Val as(n&Vn&Le).
assert(Ps:List.map snd ps=[One;One;One;One;One]).
{ clear -D;assert(E:FLOOKUP Yi(strlit "mpt_set")=Some(List.map(fun k=>(strlit k,One))["m";"key";"klen";"vptr";"vlen"],(setter_body,One)))by(vm_compute;reflexivity).
rewrite E in D;injection D as<- _;reflexivity. }
rewrite Ps in Sh;destruct vs as[|v1[|v2[|v3[|v4[|v5[|? ?]]]]]];try discriminate Sh.
cbn[List.nth_error]in Vn;injection Vn as ->;cbn[List.map]in Sh;injection Sh as S1 S2 _ _.
destruct v1 as[[a]|?|? ?];try discriminate S1;destruct v2 as[[b]|?|? ?];try discriminate S2.
exists a,b,n;unfold Ya;cbn[set_locals locals];rewrite Els;split;[reflexivity|split;[reflexivity|split;[reflexivity|exact Le]]].
Qed.
Theorem YlX8 {F}(start:state 64 F):mapped start ->YbY root start nibble_body key_fee.
Proof.
intros M en r t k At Me E Nt W.
destruct(guest_callers _ _ _ _ _ _(proj1 nibble_callers)(proj2 nibble_callers)(proj1 M)At)as(site&c&args&ls&rt&In&Rc&Call& (vs&Args&Look&Tick) & ->).
destruct In as[<-|[<-|[]]];[exfalso;exact(YlX3 start c(proj1 M)Rc)|].
destruct(YlX7 start c M Rc)as(a&b&n&A1&A2&A3&Le).
let p:=eval hnf in setter_body in change(YN p(strlit "mpt_nibble_key")args)in Call.
destruct Call as[_<-];unfold Ya in*;cbn[extra.OPT_MMAP eval]in Args;rewrite A1,A2,A3 in Args;injection Args as<-.
pose proof(path_mapped _ _ _ _ M Rc)as Mc;rewrite(proj1 Mc)in Look;destruct(entry_facts _ _ _ _ _ _ _ _(YlWz)Look)as(_&Els&_).
exact(YlX0 F _ t r k a b n Me Els Le E Nt W).
Qed.
End Qdlj.
Module Qdlk.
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
Import QaR Qe7 Qaz QbZ QT QN QdX Qs1 QBz QBT QdJ7 QjJ Qqo QdIm QbY QJ Qi2 QcK QcL Qgf QdPe QdK9 QxZ.
Open Scope N_scope.
Open Scope hol_string_scope.
Local Opaque evaluate Yi source_work.
  Import Qaw QcE Qb7 Qdk QdlL Qdlc QdlU Qdld QdlV QaTk.
  Definition nibble_price:N:=Eval vm_compute in Qdle.key_fee.
Theorem nibble_budget:Yjy(Yh guestFn_mpt_nibble_key)nibble_price.
Proof.
refine(Ybk _ _ _ Ycw).
intros input ctxt s0 k Facts;unfold YeT in Facts;cbv zeta in Facts;destruct Facts as(M&_&_).
exact(Qdlj.YlX8 _ M).
Qed.
Definition indexed_fee:=Eval vm_compute in setter_fee nibble_price.
Print indexed_fee.
Theorem covered_setter_returns:covered_starts(fun _ _ s0 k=> @setter_returns_at YcgA _(set_clock k s0)nibble_price).
Proof.
refine(Ybk _ _ _(Yad _ _(Yad _ _ Ygd Ycw)nibble_budget)).
intros input ctxt s0 k((D&Facts)&Nib).
unfold start_setup in D;unfold YeT in Facts;cbv zeta in Facts;destruct Facts as(M&Sites&_).
pose proof(Yac _ _ _ D)as B.
destruct(Yf6(set_clock k s0)M B(Yf7 _(proj1 M)Sites))as(Un&P).
refine(price_setter _ _ M(setter_internal_price _ M B _)Nib).
intros st At;exact(YlWu _ _ 0 M B Un P(N.le_0_l _)At).
Qed.
End Qdlk.
Module Qdll.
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
Import QN QT QQ Qbb.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import Qan Qad QaIk.
Import alignment.
Import Parameters SourceSemantics.
Import Qgh Qzz QaP QqZ QaKF QaCl Qcr QaSk.
  Definition YlX9:N:=251657520.
Lemma YlXA n:n<=YlX9 ->n<=heapEnd.
Proof. intro H;eapply N.le_trans;[exact H|vm_compute;discriminate]. Qed.
Definition indexed_cache_nodes(live:word64->Prop):heap_assertion.
Proof.
refine {|cells:=fun a=>exists n,live n/\a=(n+n2w 16)%w;holds:=fun m=>forall n,live n ->aligned 3 n/\ordinaryDomain(n+n2w 16)%w/\w2n(theWord(m(n+n2w 16)%w))<=YlX9|}.
intros m m' W H n In;destruct(H n In)as(Al&D&Size);split;[exact Al|split;[exact D|rewrite W;[exact Size|exists n;auto]]].
Defined.
Theorem indexed_branch_input {F}(s:state 64 F)h hp kinds live node:mapped s ->w2n YG<=w2n h ->w2n hp<=w2n Yy ->(forall n,live n ->w2n h+16<=w2n n) ->Yjr(w2n hp)live kinds ->holds(Ylb kinds live)(memory s) ->holds(YSm h kinds live)(memory s) ->holds(indexed_cache_nodes live)(memory s) ->live node ->kinds node=branch_block ->(forall i,i<16 ->YkY(memory s)node i<>node) ->Yb6 s Yc1 Yc0 YG ->YbKh s node hp Yc1 Yc0.
Proof.
intros M Low Cap High(Fit&Apart)Graph Values Cache In K NotSelf(_&_&As&Ap&S&P).
destruct(Graph node In)as(Tag&Edges);rewrite K in Tag,Edges;cbn[YDL]in Edges.
assert(TagW:memory s node=Word(n2w 3))by(destruct(memory s node)as[w];change(w=n2w 3)in Tag;rewrite Tag;reflexivity).
specialize(Values node 160 In ltac:(rewrite K;reflexivity)).
change(ordinaryDomain(node+n2w 160)%w/\ordinaryDomain(node+n2w 168)%w/\YmM h(theWord(memory s(node+n2w 160)%w))(theWord(memory s(node+n2w 168)%w)))in Values.
destruct Values as(_&_&Length&Value).
assert(Geo:forall c,live c ->32<=YcY(kinds c) /\w2n c+YcY(kinds c)<=w2n hp/\w2n h+16<=w2n c)by(intros c H;auto using YkK).
destruct(Geo node In)as(_&Size&Above);rewrite K in Size;cbn[YcY]in Size.
pose proof(Cache node In)as(Al&_).
apply(YcDl s(fun c=>live c/\c<>node)node hp _ _ M).
split;[change sourceBase with 2701131776;change(w2n YG)with 2701132496 in Low;lia|split;[exact Al|split;[exact Size|split;[exact Cap|split;[exact As|split;[exact Ap|split;[unfold after_workspace;lia|split;[exact TagW|split;[exact Length|]]]]]]]]].
split.
- intros Pos;destruct(Value Pos)as(Dom&VL&VH);split;[rewrite(proj2 M);exact Dom|split;[lia|split;[unfold after_workspace;lia|left;lia]]].
- split;[intros i I Non;destruct(Edges i I)as[Zero|Member];[contradiction|split;[exact Member|apply NotSelf;exact I]]|].
split.
+intros c(Ic&Ne);destruct(Geo c Ic)as(Min&FitC&Hi);destruct(Cache c Ic)as(_&Dom&Len).
split;[lia|split;[unfold after_workspace;lia|split;[destruct(Apart c node Ic In Ne)as[X|X];[left;lia|right;rewrite K in X;exact X]|split;[exact Dom|split;[exact(YlXA _ Len)|]]]]].
intros Pos;destruct(Value Pos)as(_&_&VH);left;lia.
+intros c d(Ic&_) (Id&_);destruct(decide(c=d))as[Eq|Ne];[left;exact Eq|right;destruct(Geo c Ic), (Geo d Id);destruct(Apart c d Ic Id Ne);unfold Ybef;lia].
Qed.
End Qdll.
Module Qdlm.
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
Import QN QT QQ Qbb Qaa.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import Qan Qad QaIk.
Import alignment.
Import Parameters SourceSemantics.
Import QaSk Qzz QaP Qa8z QaDH Qcr QGg Qdll QaSl.
Theorem indexed_extension_input {F}(s:state 64 F)(h hp:word64)kinds live node child:mapped s ->w2n YG<=w2n h ->w2n hp<=w2n Yy ->(forall n,live n ->w2n h+16<=w2n n) ->Yjr(w2n hp)live kinds ->holds(Ylb kinds live)(memory s) ->holds(indexed_cache_nodes live)(memory s) ->live node ->kinds node=extension_block ->memory s(node+n2w 48)%w=Word child ->child<>n2w 0 ->child<>node ->Yb6 s Yc1 Yc0 YG ->YbKa s node hp Yc1 Yc0.
Proof.
intros M Low Cap High(Fit&Apart)Graph Cache In K Ptr Non Ne(_&_&As&Ap&S&P).
destruct(Graph node In)as(Tag&Edge);rewrite K in Tag,Edge;cbn[YDL]in Edge;rewrite Ptr in Edge.
assert(Ic:live child)by(destruct Edge as[Z|I];[contradiction|exact I]).
destruct(Cache node In)as(Al&_);destruct(Cache child Ic)as(_&Dom&Tight);pose proof(YlXA _ Tight)as Len;clear Tight.
assert(T:memory s node=Word(n2w 2))by(destruct(memory s node)as[w];change(w=n2w 2)in Tag;rewrite Tag;reflexivity).
pose proof(Fit node In)as Fn;rewrite K in Fn;cbn[YcY]in Fn.
pose proof(Fit child Ic)as Fc;pose proof(YkK(kinds child))as Min;pose proof(High node In)as N;pose proof(High child Ic)as Ch.
apply(Ybi1 s node child hp Yc1 Yc0).
- unfold Ybi0;split;[exact Cap|split;[exact Fn|split;[lia|split]]].
+destruct(Apart child node Ic In Ne)as[X|X];[left;lia|right;rewrite K in X;exact X].
+repeat split;try assumption;lia.
- exact T.
- exact Ptr.
- rewrite(proj2 M);apply Y5K.
+rewrite Yo by(pose proof(w2n_lt hp);lia);change sourceBase with 2701131776;change(w2n YG)with 2701132496 in Low;lia.
+rewrite Yo by(pose proof(w2n_lt hp);lia);change scratchStart with 2952790016;change(w2n Yy)with 2952790016 in Cap;lia.
+apply aligned_iff;rewrite Yo by(pose proof(w2n_lt hp);lia);apply aligned_iff in Al;change(w2n node mod 8=0)in Al;change((w2n node+48)mod 8=0);lia.
- exact Dom.
- exact Len.
Qed.
End Qdlm.
Module Qdln.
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
Import QN QT QQ Qbb.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import Qan Qad QaIk.
Import alignment.
Import Parameters.
Import QaSk QaSl QaSm Qgh Qzz QaP Qcr QQc Qr9 Qdll Qdlm QaSn.
Definition indexed_node_data {F}(s:state 64 F)h live kinds:=holds(YSm h kinds live)(memory s) /\holds(indexed_cache_nodes live)(memory s) /\Ycel s live kinds.
Theorem indexed_node_begin {F}(s:state 64 F)h hp live kinds node:mapped s ->Ydq s h hp live kinds ->indexed_node_data s h live kinds ->live node ->w2n YG<=w2n h ->w2n hp<=w2n Yy ->Yb6 s Yc1 Yc0 YG ->Y5f s node hp.
Proof.
intros M Pool(V&Cache&Edges)In Low Cap Layout;destruct Pool as(o&d&sec&Heap&_&_&Room&_&_&High&_&Blocks&Graph&_).
pose proof(Edges node In)as E;destruct(kinds node)eqn:K.
- contradiction.
- left;exact(Ycdt s h hp live kinds node M Blocks ltac:(lia)Graph V In K).
- right;exists Yc1,Yc0;split;[exact(proj1 Layout)|split;[exact(proj1(proj2 Layout))|left]].
destruct(memory s(node+n2w 48)%w)as[c]eqn:Child;change(c<>node)in E.
destruct(decide(c=n2w 0))as[->|Non].
+pose proof(proj1 Blocks node In)as Size;rewrite K in Size;cbn[YcY]in Size.
pose proof(High node In);pose proof(proj1(Cache node In))as Al;pose proof(proj1(Graph node In))as T;rewrite K in T.
apply(Ycek s node hp M ltac:(lia)Al Size Cap);[destruct(memory s node)as[w];change(w=n2w 2)in T;rewrite T;reflexivity|exact Child].
+exact(indexed_extension_input s h hp kinds live node c M Low Cap High Blocks Graph Cache In K Child Non E Layout).
- right;exists Yc1,Yc0;split;[exact(proj1 Layout)|split;[exact(proj1(proj2 Layout))|right;split]].
+pose proof(proj1 Blocks node In)as Size;rewrite K in Size;cbn[YcY]in Size;lia.
+exact(indexed_branch_input s h hp kinds live node M Low Cap High Blocks Graph V Cache In K E Layout).
Qed.
End Qdln.
Module Qdlo.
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
Import QN QT QQ Qbb.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import Qan QaIk.
Import QaSn Qr9 QaDO QQc Qzz Qar Qcr QEu Qdln QaSw.
Theorem resume_indexed_frame {F}(s:state 64 F)h hp fp sp fr node live kinds:mapped s ->YaI s hp fp sp ->YbA hp fp sp ->Ydq s h hp live kinds ->indexed_node_data s h live kinds ->live node ->Yb6 s Yc1 Yc0 YG ->YKV s fr node hp live kinds ->YJT s fr node.
Proof.
intros M Ap Ord Pool Typed In Layout Saved;pose proof Pool as(out&dst&sec&_&_&_&_&Work&_&_&_&_&Graph&_).
assert(Low:w2n YG<=w2n h)by(unfold YgK in Work;pose proof(N.le_max_l(w2n YG)(w2n out+40));lia).
pose proof(indexed_node_begin s h hp live kinds node M Pool Typed In Low(proj1(proj2 Ord))Layout)as Input.
pose proof(proj1(Graph node In))as Tag;unfold YKV in Saved.
destruct(kinds node)eqn:K;[contradiction|left;exact Saved| |].
all:apply YbiJ;exists hp,fp,sp;split;[exact Ap|split;[exact Ord|right]];destruct Input as[(v&len&f&TL&_)|(st&pad&St&Pad& [Ext|(_&Br)])].
all:try solve[rewrite TL in Tag;discriminate].
all:exists st,pad;split;[exact St|split;[exact Pad|]].
- left;exact(conj Ext(proj1 Saved)).
- pose proof(proj1 Br)as TB;rewrite TB in Tag;discriminate.
- destruct Ext as(c&tag&len&TE&_);rewrite TE in Tag;discriminate.
- right;exact(conj Br Saved).
Qed.
End Qdlo.
Module Qdlp.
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
Import QN QT Qbb Qaa.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QaZ QaIk.
Import alignment.
Import QQc QaSn Qzz QaSo Qgh QaSk QaP QaKx Q66 Q4V QqZ QAn Qae Qli Qdln Qdll QaSp.
Theorem frame_indexed_pool {F}(s t:state 64 F)h hp next live kinds:Ydq s h hp live kinds ->indexed_node_data s h live kinds ->aligned 3 hp ->w2n hp<=w2n next ->Yn t next -> (forall k,k=strlit "mpt_hash_scratch" \/k=strlit "mpt_key_scratch" ->FLOOKUP(globals t)k=FLOOKUP(globals s)k) ->memaddrs t=memaddrs s ->be t=be s -> (forall a,w2n a+8<=w2n hp ->memory t a=memory s a) ->Ydq t h next live kinds/\indexed_node_data t h live kinds.
Proof.
intros(out&dst&sec&Hp&Hash&Idx&Room&WS&DS&Above&Sec&Blocks&Graph&Paths&High) (Values&Cache&Edges)Al Grow Next Gl Dom Be Old;pose proof(w2n_lt hp)as Limit.
assert(Field:forall n off,live n ->off+8<=YcY(kinds n) ->memory t(n+n2w off)%w=memory s(n+n2w off)%w).
{ intros n off I Fit;pose proof(proj1 Blocks n I);apply Old;rewrite Yo by lia;lia. }
assert(G:forall a,Y2Y kinds live a ->memory t a=memory s a).
{ intros a(n&In&Edge);pose proof(proj1 Blocks n In);destruct(YcIS(kinds n)n a ltac:(lia)Edge);apply Old;lia. }
assert(H:forall n,live n ->Yuj(kinds n) ->forall off,off=32 \/off=40 ->memory t(n+n2w off)%w=memory s(n+n2w off)%w).
{ intros n I K off O;apply Field;[exact I|destruct K as[->| ->];cbn[YcY];lia]. }
split.
- exists out,dst,sec;split;[exact Next|rewrite !Gl by auto].
split;[exact Hash|split;[exact Idx|split;[lia|split;[exact WS|split;[exact DS|split;[exact Above|]]]]]].
split;[rewrite Old;[exact Sec|rewrite Yo by lia;lia]|split].
+split;[intros n I;pose proof(proj1 Blocks n I);lia|exact(proj2 Blocks)].
+split;[exact(holds_local(Ylb kinds live) (memory s) (memory t)G Graph)|split].
*intros n I K;destruct(Paths n I K)as(key&len&P&L&V&Away);exists key,len.
rewrite !H by(assumption||auto);split;[exact P|split;[exact L|split;[|exact Away]]].
destruct V as[Z|(Fit&Bytes)];[left;exact Z|right;split;[lia|]].
assert(Nib:forall a,YLW key(w2n len)a ->memory t a=memory s a).
{ intros a Cell;pose proof(YcFV key len(w2n hp)a Fit Limit Cell);apply Old.
assert(A:aligned 3 a)by(destruct Cell as(i&_& ->);unfold byte_align;apply aligned_align).
apply aligned_iff in Al,A;change(w2n hp mod 8=0)in Al;change(w2n a mod 8=0)in A;lia. }
pose proof(holds_local(YcFT(memaddrs s)(be s)key(w2n len))_ _ Nib Bytes)as Fm.
intros i I0;destruct(Fm i I0)as(w&W&Small);exists w;split;[unfold Yh4;rewrite Dom,Be;exact W|exact Small].
*intros n I K key len P L;rewrite H in P,L by(assumption||auto);exact(High n I K key len P L).
- split.
+apply(holds_local(YSm h kinds live)(memory s)(memory t));[|exact Values];intros a Cell;destruct(Ycen _ _ _ Cell)as(n&off&I& -> &Fit&_);exact(Field n off I Fit).
+split.
*apply(holds_local(indexed_cache_nodes live)(memory s)(memory t));[|exact Cache];intros a(n&I& ->);apply Field;[assumption|pose proof(YkK(kinds n));lia].
*intros n I;pose proof(Edges n I)as E;destruct(kinds n)eqn:K;try exact E.
-- rewrite G;[exact E|exists n;split;[exact I|right;rewrite K;reflexivity]].
-- intros i B;unfold YkY;rewrite G;[exact(E i B)|exists n;split;[exact I|right;rewrite K;exists i;auto]].
Qed.
End Qdlp.
Module Qdlq.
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
Import QN QT QU QQ Qbb.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import Qan Qad QaIk.
Import Parameters.
Import QaSp QaTD Qtt QaSn QQc Qar Qcr Qr9 QnU Qph QaDS Qa2 ProtectedGlobal QaM QEu.
Import Qdlp Qdln QaTF.
Theorem push_indexed_pool {F}(s t:state 64 F)h hp fp sp live kinds frames node:mapped s ->YaI s hp fp sp ->YbA hp fp sp ->Ykm s sp frames ->Ydq s h hp live kinds ->indexed_node_data s h live kinds ->live node ->Yb6 s Yc1 Yc0 YG ->Ya s(strlit "child")node ->evaluate(YKR,s)=(None,t) ->exists q next,Ykm t q(q::frames) /\memory t(q+n2w 8)%w=Word node/\YJT t q node/\ w2n hp<=w2n next<=w2n Yy/\Ydq t h next live kinds/\indexed_node_data t h live kinds/\ forall a,w2n a+8<=w2n hp \/w2n sp<=w2n a ->memory t a=memory s a.
Proof.
intros M Arena Ordered Stack Pool Typed In Lay Child Run.
pose proof Pool as(out&dst&sec&H&_&_&_&Work&_).
pose proof Ordered as(_&Cap&Lo&Order&Upper&Al&_);pose proof Arena as(Hp&Fp&Sp).
assert(Low:w2n YG<=w2n h)by(unfold YgK in Work;pose proof(N.le_max_l(w2n YG)(w2n out+40));lia).
destruct(YcfK s t hp fp sp frames node M Arena Ordered Stack Child(indexed_node_begin s h hp live kinds node M Pool Typed In Low Cap Lay)Run)as(Packed&Nd&Data).
pose proof Stack as(_&_&Top&Links).
destruct(YbGJ s t sp fp hp node frames(proj1 M)Sp Fp ltac:(unfold scratchStart in Lo;lia)Top Links Child Hp Cap Lo Run)as(q&_&_&_&_&_&Old).
destruct(YbiV YKR s t hp None ltac:(vm_compute;reflexivity)M Hp Cap Run Logic.I)as(next&Next&Grow).
destruct(evaluate_invariants _ _ _ _ Run)as(Dom&_&Be&_).
assert(Gl:forall k,k=strlit "mpt_hash_scratch" \/k=strlit "mpt_key_scratch" ->FLOOKUP(globals t)k=FLOOKUP(globals s)k).
{ intros k K;assert(Check:call_global_check k(preserves_key k 12)YKR=true)by(destruct K as[->| ->];vm_compute;reflexivity).
exact(YbN k _(YbK k 12)YKR Check s t None(proj1 M)Run). }
destruct(frame_indexed_pool s t h hp next live kinds Pool Typed Al(proj1 Grow)Next Gl Dom Be(fun a B=>Old a(or_introl B)))as(P&D).
eexists;exists next;split;[exact Packed|split;[exact Nd|split;[exact Data|split;[exact Grow|auto]]]].
Qed.
End Qdlq.
Module Qdlr.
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
Import QN QT QU QQ Qbb.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import Qan Qad QaIk.
Import Parameters.
Import QaTE QaTF QaTA QaT8 QaT7 QaSn QQc Qar QnU Qae Qcr Qzz QEu QaSY Qph QaTD Qkb Qdlq Qdln QaTG.
Theorem push_waiting_frames {F}(s t:state 64 F)h hp fp sp live kinds frames node:mapped s ->YaI s hp fp sp ->YbA hp fp sp ->Ykm s sp frames ->Ydq s h hp live kinds ->indexed_node_data s h live kinds ->live node ->Yb6 s Yc1 Yc0 YG ->Ya s(strlit "child")node ->(forall fr,List.In fr frames ->Y24 s fr hp live kinds) ->evaluate(YKR,s)=(None,t) ->exists q next,Ykm t q(q::frames) /\w2n hp<=w2n next<=w2n Yy/\ Ydq t h next live kinds/\indexed_node_data t h live kinds/\Y5O t(q::frames)next live kinds/\ forall a,w2n a+8<=w2n hp \/w2n sp<=w2n a ->memory t a=memory s a.
Proof.
intros M Ap Ord Stack Pool Typed In Lay Ch Wait Run.
pose proof Pool as(o&d&sec&_&_&_&Room&Work&_&_&_&Blocks&Graph&_).
assert(Low:w2n YG<=w2n h)by(unfold YgK in Work;pose proof(N.le_max_l(w2n YG)(w2n o+40));lia).
pose proof(indexed_node_begin s h hp live kinds node M Pool Typed In Low(proj1(proj2 Ord))Lay)as Input.
pose proof(proj1(Graph node In))as Tag;destruct(memory s node)as[k]eqn:Mem;change(k=YmN(kinds node))in Tag;subst k.
destruct(YcfL s t hp fp sp frames node live kinds M Ap Ord Stack Ch Input Blocks In Mem ltac:(lia)Run)as(heap&H&Data&Cur).
destruct(push_indexed_pool s t h hp fp sp live kinds frames node M Ap Ord Stack Pool Typed In Lay Ch Run)as(q&next&P&Nd&_&Grow&Pnext&TypedNext&W).
pose proof Pnext as(_&_&_&Np&_);unfold Yn in H;rewrite H in Np;injection Np as<-.
pose proof(YcfK s t hp fp sp frames node M Ap Ord Stack Ch Input Run)as(Pact&_);pose proof(proj1 P)as Ptr;rewrite(proj1 Pact)in Ptr;injection Ptr as<-.
exists(YqL(n2w 48)sp),heap;split;[exact P|split;[exact Grow|split;[exact Pnext|split;[exact TypedNext|split;[|exact W]]]]].
pose proof P as(_&Lower&_&_&_&_&Tail);pose proof(YbGA _ _ _ Tail)as End.
split.
- split;[exact Lower|split;[unfold scratchEnd in End;change(dimword 64)with 18446744073709551616;lia|exists node,0;repeat first[assumption|split|lia]]].
- intros p Member;destruct(evaluate_invariants _ _ _ _ Run)as(Dom&_&Be&_).
apply(YcfH s t p hp heap live kinds(Wait p Member)(proj1 Grow)Dom Be).
intros a[Older|Above];apply W;[left;exact Older|right;pose proof(YceV _ _ _(proj2(proj2(proj2 Stack)))p Member);lia].
Qed.
End Qdlr.
Module Qdls.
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
Import QN QT QU QQ Qbb.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import Qan QaZ Qad QaIk.
Import Parameters.
Import QaT2 QaSk Qgh QaSo Qzz QaP Qr9 QaDI Qcr Qa8L Qae Qdll QaT5.
Theorem finish_indexed_value_cache {F}(s t:state 64 F)h hp live kinds fr node:mapped s ->Yn s hp ->Yjr(w2n hp)live kinds ->holds(Ylb kinds live)(memory s) -> (forall c,live c ->w2n YG<=w2n c) ->live node ->Yb6 s Yc1 Yc0 YG ->Ya s(strlit "top")fr ->Ya s(strlit "nd")node ->YJT s fr node ->holds(YSm h kinds live)(memory s) ->holds(indexed_cache_nodes live)(memory s) ->evaluate(YyK,s)=(None,t) ->holds(YSm h kinds live)(memory t) /\holds(indexed_cache_nodes live)(memory t).
Proof.
intros M H Blocks Graph High In Layout Top Nd Data Values Cache Run.
split.
- apply(holds_local _(memory s)(memory t));[|exact Values].
intros a Cell;destruct(Ycen _ _ _ Cell)as(n&off&Nn& -> &Fit&K).
apply(Ycf8 s t hp live kinds fr node n off M H Blocks Graph High In Nn Fit);try assumption;destruct K as[[_ L]|[_ L]];intuition lia.
- intros n Nn;destruct(Cache n Nn)as(Al&Dom&Old);split;[exact Al|split;[exact Dom|]].
destruct(decide(n=node))as[->|Ne].
+destruct(Ybi4 s t fr node M Top Nd Data Run)as(buf&bytes&Ptr&Room&_&Len&_).
assert(Base:w2n YG<=w2n buf).
{ assert(E:hp=buf)by(pose proof H as Q;unfold Yn,Ya in Q;rewrite Q in Ptr;injection Ptr as E;exact E);rewrite<-E.
pose proof(High node In)as Hi;pose proof(proj1 Blocks node In)as Fit;lia. }
rewrite Len;change(w2n(n2w bytes:word64)<=YlX9);change(w2n Yy)with 2952790016 in Room;change(w2n YG)with 2701132496 in Base.
rewrite w2n_n2w,N.mod_small;[change YlX9 with 251657520;lia|change(dimword 64)with 18446744073709551616;lia].
+pose proof(YkK(kinds n))as Size.
rewrite(Ycf8 s t hp live kinds fr node n 16 M H Blocks Graph High In Nn ltac:(lia) (or_introl(not_eq_sym Ne))ltac:(lia)Layout Top Nd Data Run);exact Old.
Qed.
End Qdls.
Module Qdlt.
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
Import QN QT QU QQ Qbb Qaa.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import Qan Qad QaIk.
Import alignment.
Import QaT3 QaT4 QaT5 QaSt QQc QaSn Qr9 Qa8L Qcr Qzz QEu QaDS Qa2 ProtectedGlobal QaM.
Import Qdls Qdln QaT6.
Theorem finish_indexed_pool {F}(s t:state 64 F)h hp live kinds fr node:mapped s ->Ydq s h hp live kinds ->indexed_node_data s h live kinds ->aligned 3 hp ->w2n hp<=w2n Yy ->live node ->Yb6 s Yc1 Yc0 YG ->Ya s(strlit "top")fr ->Ya s(strlit "nd")node ->YJT s fr node ->evaluate(YyK,s)=(None,t) ->exists next,w2n hp<=w2n next<=w2n Yy/\Ydq t h next live kinds/\indexed_node_data t h live kinds.
Proof.
intros M(out&dst&sec&Hp&Out&Dst&Room&WS&DS&High&Sec&Blocks&Graph&Paths&Above) (Val&Cache&Edges)Al Cap In Layout Top Nd Data Run.
assert(Low:w2n YG<=w2n h)by(unfold YgK in WS;pose proof(N.le_max_l(w2n YG)(w2n out+40));lia).
assert(Nodes:forall n,live n ->w2n YG<=w2n n)by(intros n I;pose proof(High n I);lia).
destruct(YbiV YyK s t hp None ltac:(vm_compute;reflexivity)M Hp Cap Run Logic.I)as(next&Next&Growth).
destruct(Ycf9 s t h hp next live kinds fr node M Hp Al(proj1 Growth)Blocks Graph Low High In Layout Top Nd Data Run Paths Above)as(P&A).
destruct(YcfA s t hp live kinds fr node M Hp Blocks Graph Nodes In Layout Top Nd Data Run)as(G&E).
destruct(finish_indexed_value_cache s t h hp live kinds fr node M Hp Blocks Graph Nodes In Layout Top Nd Data Val Cache Run)as(V&C).
assert(Addr:w2n(h+n2w 8)%w=w2n h+8)by(apply Yo;pose proof(w2n_lt hp);lia).
assert(S:memory t(h+n2w 8)%w=Word sec).
{ rewrite<-Sec;apply(Ycew s t hp live kinds fr node _ M Hp Blocks Graph In);try assumption;try lia.
intros(n&I&B);pose proof(High n I);lia. }
exists next;split;[exact Growth|split;[|exact(conj V(conj C(E Edges)))]].
exists out,dst,sec;split;[exact Next|split].
- rewrite(YbN(strlit "mpt_hash_scratch")_(YbK _ 12)YyK ltac:(vm_compute;reflexivity)s t None(proj1 M)Run);exact Out.
- split.
+rewrite(YbN(strlit "mpt_key_scratch")_(YbK _ 12)YyK ltac:(vm_compute;reflexivity)s t None(proj1 M)Run);exact Dst.
+assert(B:Yjr(w2n next)live kinds)by(split;[intros n I;pose proof(proj1 Blocks n I);lia|exact(proj2 Blocks)]).
repeat first[assumption|split|lia].
Qed.
End Qdlt.
Module Qdlu.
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
Import QN QT QU QQ Qbb QbB.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import Qan QaZ Qad QaIk.
Import alignment.
Import QaT6 QaSY QaSn Qa8L QnU QQc Qr9 Qcr Qph QkC QaST Qdlt Qdln QaTH.
Theorem pop_indexed_pool {F}(s t:state 64 F)h hp(hdr:word64)live kinds node sp fr rest:mapped s ->Ykm s sp(fr::rest) ->Ya s(strlit "nd")node ->Ydq s h hp live kinds ->indexed_node_data s h live kinds ->aligned 3 hp ->w2n hp<=w2n Yy ->live node ->w2n hdr<=w2n h ->Yb6 s Yc1 Yc0 YG ->YJT s fr node ->evaluate(YVq,s)=(None,t) ->exists next,w2n hp<=w2n next<=w2n Yy/\Ydq t h next live kinds/\indexed_node_data t h live kinds/\ Ykm t sp rest/\(forall a,YceK(w2n hdr)a ->memory t a=memory s a).
Proof.
intros M Packed Nd Pool Typed Al Cap In Below Layout Data Run.
assert(W:forall mid,evaluate(YyK,s)=(None,mid) ->forall a,List.In a(fr::rest) \/YceK(w2n hdr)a ->memory mid a=memory s a).
{ intros mid E;exact(YceW s mid h hp hdr live kinds node sp fr rest M Packed Nd Pool In Below Cap Layout Data E). }
destruct(YbIS s t sp fr rest(proj1 M)Packed(fun mid E a I=>W mid E a(or_introl I))Run)as(Stack&_).
destruct(Ya2 _ _ _ _ Run)as(mid&Fin&Pop);change(evaluate(YyK,s)=(None,mid))in Fin.
destruct(finish_indexed_pool s mid h hp live kinds fr node M Pool Typed Al Cap In Layout(proj1(proj2(proj2 Packed)))Nd Data Fin)as(next&Grow&P&D).
destruct(YcZ _ _ _ _ Pop)as(v&_& ->).
exists next;split;[exact Grow|split;[exact P|split;[exact D|split;[exact Stack|]]]].
intros a I;exact(W mid Fin a(or_intror I)).
Qed.
End Qdlu.
Module Qdlv.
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
Import QN QT QU QQ Qbb QbB.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import Qan QaZ Qad QaIk.
Import alignment.
Import QaTH QaT7 QaSn QaST QnU QQc Qr9 Qcr Qph Qdlu Qdln QaTI.
Theorem pop_waiting_frames {F}(s t:state 64 F)h hp(hdr:word64)live kinds node sp fr rest:mapped s ->Ykm s sp(fr::rest) ->Ya s(strlit "nd")node ->Ydq s h hp live kinds ->indexed_node_data s h live kinds ->aligned 3 hp ->w2n hp<=w2n Yy ->live node ->w2n hdr<=w2n h ->Yb6 s Yc1 Yc0 YG ->YJT s fr node ->(forall p,List.In p rest ->Y24 s p hp live kinds) ->evaluate(YVq,s)=(None,t) ->exists next,w2n hp<=w2n next<=w2n Yy/\Ydq t h next live kinds/\indexed_node_data t h live kinds/\ Ykm t sp rest/\(forall a,YceK(w2n hdr)a ->memory t a=memory s a) /\ forall p,List.In p rest ->Y24 t p next live kinds.
Proof.
intros M Stack Nd Pool Typed Al Cap In Low Lay Data Rest Run.
destruct(pop_indexed_pool s t h hp hdr live kinds node sp fr rest M Stack Nd Pool Typed Al Cap In Low Lay Data Run)as(next&Grow&P&T&S&Keep).
exists next;split;[exact Grow|split;[exact P|split;[exact T|split;[exact S|split;[exact Keep|]]]]].
destruct(Ya2 _ _ _ _ Run)as(mid&Fin&Pop);destruct(YcZ _ _ _ _ Pop)as(v&_& ->).
exact(YcfC s mid rest h hp next live kinds node fr M(proj1(proj2(proj2 Stack)))Nd Pool In Cap(proj1 Grow)Lay Data Fin Rest).
Qed.
End Qdlv.
Module Qdlw.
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
Import QN QT QQ Qbb Qaa.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import Qad QaIk.
Import alignment.
Import Parameters.
Import QaSp Qa7s Qa8O QaSn QQc Qae QnU Qa2 ProtectedGlobal QaM.
Import Qdlp Qdln QaTM.
Theorem scan_indexed_pool {F}(s t:state 64 F)h hp sp live kinds fr rest:mapped s ->Ykm s sp(fr::rest) ->Ydq s h hp live kinds ->indexed_node_data s h live kinds ->aligned 3 hp ->w2n hp<=w2n Yy ->evaluate(Yrf,s)=(None,t) ->Ykm t sp(fr::rest) /\Ydq t h hp live kinds/\indexed_node_data t h live kinds/\ forall a,a<>(fr+n2w 16)%w ->memory t a=memory s a.
Proof.
intros M Stack Pool Typed Al Cap Run;pose proof Pool as(out&dst&sec&Hp&_).
pose proof Stack as(Sp&Low&Top&Base&NZ&Parent&Tail).
pose proof(YbGA _ _ _ Tail)as Room.
assert(A:w2n(fr+n2w 16)%w=w2n fr+16)by(apply Yo;unfold scratchEnd in Room;change(dimword 64)with 18446744073709551616;lia).
assert(W:forall a,a<>(fr+n2w 16)%w ->memory t a=memory s a)by(intros;apply(YbH7 s t fr _(proj1 M)Top);assumption).
assert(Ht:Yn t hp)by(unfold Yn;rewrite(YbN(strlit "heap_ptr")_(YbK _ 4)Yrf(scan_preserves_pointer(strlit "heap_ptr")ltac:(cbn;auto))s t None(proj1 M)Run);exact Hp).
assert(Gl:forall k,k=strlit "mpt_hash_scratch" \/k=strlit "mpt_key_scratch" ->FLOOKUP(globals t)k=FLOOKUP(globals s)k).
{ intros k K;assert(Check:call_global_check k(preserves_key k 4)Yrf=true)by(destruct K as[->| ->];vm_compute;reflexivity).
exact(YbN k _(YbK k 4)Yrf Check s t None(proj1 M)Run). }
destruct(evaluate_invariants _ _ _ _ Run)as(Dom&_&Be&_).
assert(Old:forall a,w2n a+8<=w2n hp ->memory t a=memory s a).
{ intros a B;apply W;intros ->;change(w2n hp<=2952790016)in Cap;change(2952790016<=w2n sp)in Low;lia. }
destruct(frame_indexed_pool s t h hp hp live kinds Pool Typed Al(N.le_refl _)Ht Gl Dom Be Old)as(P&D).
exact(conj(YbIY s t sp fr rest(proj1 M)Stack Run)(conj P(conj D W))).
Qed.
End Qdlw.
Module Qdlx.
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
Import QN QT QU QQ Qbb Qaa.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QaZ Qad QaIk.
Import alignment.
Import Parameters.
Import QaTM QaTQ QaTO QaSu QaDP QaTK QaSw Qa7s QrW QlK QdL QQc Qzz QaSn QnU Qdlw Qdln QaTR.
Theorem scan_indexed_frame {F}(s t:state 64 F)h hp sp live kinds fr rest node i:mapped s ->Ykm s sp(fr::rest) ->Ydq s h hp live kinds ->indexed_node_data s h live kinds ->aligned 3 hp ->w2n hp<=w2n Yy ->live node ->Ya s(strlit "nd")node ->Ya s(strlit "k")(YmN(kinds node)) ->Ya s(strlit "found")(n2w 0) ->memory s(fr+n2w 8)%w=Word node ->memory s(fr+n2w 16)%w=Word(n2w i) ->i<=16 ->YKV s fr node hp live kinds ->evaluate(Yrf,s)=(None,t) ->YKV t fr node hp live kinds/\(exists j,j<=16/\memory t(fr+n2w 16)%w=Word(n2w j)) /\ YcfV t live/\memory t(fr+n2w 8)%w=Word node.
Proof.
intros M Stack Pool Typed Al Cap In Nd Tag Zero Ncell Cur B Saved Run.
destruct(YcfZ s t h hp live kinds node fr sp rest i M Pool Stack Cap In Nd Tag Zero Cur B Run)as(J&Sel).
destruct(scan_indexed_pool s t h hp sp live kinds fr rest M Stack Pool Typed Al Cap Run)as(_&_&_&W).
pose proof Stack as(_&Low&_&Base&_&_&Tail);pose proof(YbGA _ _ _ Tail)as End.
assert(Room:w2n fr+48<=dimword 64)by(unfold scratchEnd in End;change(w2n fr+48<=18446744073709551616);lia).
assert(Field:forall off,off<=40 ->off<>16 ->memory t(fr+n2w off)%w=memory s(fr+n2w off)%w).
{ intros off R Ne;apply W;intro E;apply(f_equal w2n)in E;rewrite !Yo in E by lia;lia. }
split;[|split;[exact J|split;[exact Sel|rewrite Field by lia;exact Ncell]]].
unfold YKV in*;destruct(kinds node)eqn:K;[contradiction| | |rewrite Field by lia;exact Saved].
- cbn[YmN]in Tag;change(evaluate(If(Cmp asm.Equal(Var Local(strlit "k"))(panLang.Const(n2w 2)))YcfP YbH9,s)=(None,t))in Run.
rewrite evaluate_eqn in Run;cbn[evaluate_body eval]in Run;rewrite Tag in Run;change(evaluate(YbH9,s)=(None,t))in Run.
cbv[YbH9 Yrf YhA first_loop Yh guestFn__node_rlp_fill body]in Run.
rewrite evaluate_eqn in Run;cbn[evaluate_body eval]in Run;rewrite Tag in Run;change(evaluate(panLang.Skip,s)=(None,t))in Run.
rewrite evaluate_eqn in Run;cbn[evaluate_body]in Run;injection Run as<-;exact Saved.
- destruct(evaluate_invariants _ _ _ _ Run)as(Dom&_&Be&_).
apply(Ycey s t fr hp hp live kinds Saved(N.le_refl _)Dom Be).
intros a[Fields|[Pos ->]];[destruct Fields as[<-|[<-|[<-|[]]]];apply Field;lia|].
destruct Saved as((buf&len&f&Buf&Len&_&_&Size&_) &_).
unfold YbiM;unfold YbiN in Pos;rewrite Buf;rewrite Len in Pos;specialize(Size Pos).
apply W;intro E;apply(f_equal w2n)in E;rewrite Yo in E by lia;change(w2n hp<=2952790016)in Cap;change(2952790016<=w2n sp)in Low;cbn[theWord]in E,Size;lia.
Qed.
End Qdlx.
Module Qdly.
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
Import QN QT QU QQ Qbb.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import Qan QaIk QaO.
Import Parameters.
Import QaTB QaTG QaTI QaTL QaT8 QaTR QaTM QaT7 QaSw QQc QaSn QnU Qar Qph Qa7s Qzz Qcr QaST Qt4 QaM Qdlr Qdlv Qdlx Qdlw Qdlo Qdln QaTS.
Theorem indexed_scan_and_decision {F}(s u t:state 64 F)h hp(hdr:word64)fp sp fr rest live kinds node i:mapped s ->YaI s hp fp sp ->YbA hp fp sp ->Ykm s sp(fr::rest) ->Ydq s h hp live kinds ->indexed_node_data s h live kinds ->live node ->w2n hdr<=w2n h ->Yb6 s Yc1 Yc0 YG ->Ya s(strlit "nd")node ->Ya s(strlit "k")(YmN(kinds node)) ->Ya s(strlit "found")(n2w 0) ->memory s(fr+n2w 8)%w=Word node ->memory s(fr+n2w 16)%w=Word(n2w i) ->i<=16 ->YKV s fr node hp live kinds ->(forall p,List.In p rest ->Y24 s p hp live kinds) ->evaluate(Yrf,s)=(None,u) ->evaluate(If Yb74 YKR YVq,u)=(None,t) ->exists frames ptr next,Ykm t ptr frames/\Ydq t h next live kinds/\indexed_node_data t h live kinds/\ Y5O t frames next live kinds/\forall a,YceK(w2n hdr)a ->memory t a=memory s a.
Proof.
intros M Ap Ord Stack Pool Typed In Below Lay Nd Tag Zero Ncell Cur Bound Data Wait Scan Choice.
pose proof Ord as(_&Cap&_&_&_&Al&_).
destruct(YcfI s u hp fp sp fr rest live kinds M Ap Ord Stack Lay Wait Scan)as(Au&Lu&Wu&Old).
destruct(scan_indexed_pool s u h hp sp live kinds fr rest M Stack Pool Typed Al Cap Scan)as(Su&Pu&Tu&_).
destruct(scan_indexed_frame s u h hp sp live kinds fr rest node i M Stack Pool Typed Al Cap In Nd Tag Zero Ncell Cur Bound Data Scan)as(Du& (j&Bj&J) &Sel&Nu).
pose proof Pool as(_&_&_&_&_&_&Hroom&_).
pose proof(YI _ _ _ _ Scan M)as Mu.
assert(Ndu:Ya u(strlit "nd")node)by(unfold Ya;rewrite(Ybf(strlit "nd")Yrf eq_refl _ _ _ Scan Logic.I);exact Nd).
destruct(YbG6 s u Yrf _ _ eq_refl Zero Scan)as(found&Fd).
change(evaluate(If(Cmp asm.NotEqual(Var Local(strlit "found"))(panLang.Const(n2w 0)))YKR YVq,u)=(None,t))in Choice.
rewrite evaluate_eqn in Choice;cbn[evaluate_body eval]in Choice;rewrite Fd in Choice.
destruct(decide(found=n2w 0))as[->|NZ].
- change(evaluate(YVq,u)=(None,t))in Choice.
destruct(pop_waiting_frames u t h hp hdr live kinds node sp fr rest Mu Su Ndu Pu Tu Al Cap In Below Lu(resume_indexed_frame u h hp fp sp fr node live kinds Mu Au Ord Pu Tu In Lu Du)Wu Choice)as(next&Grow&P&T&S&W&Rest).
exists rest,sp,next;split;[exact S|split;[exact P|split;[exact T|split;[exact(YcfF t rest next live kinds Rest)|]]]].
intros a I;rewrite W by exact I;apply Old;destruct I;lia.
- assert(Test:bool_decide(found=n2w 0)=false)by(destruct(bool_decide(found=n2w 0))eqn:E;[apply bool_decide_spec in E;contradiction|reflexivity]).
assert(Compare:asm.word_cmp asm.NotEqual found(n2w 0)=true)by(change(negb(bool_decide(found=n2w 0))=true);rewrite Test;reflexivity).
cbn[ValWord]in Choice;rewrite Compare in Choice;change(evaluate(YKR,u)=(None,t))in Choice.
destruct(Sel found Fd NZ)as(c&Ch&Live).
pose proof(YcfR s u(kinds node)found Tag Zero Scan Fd NZ)as Kind.
assert(Parent:Y24 u fr hp live kinds).
{ pose proof Stack as(_&Low&_&Base&_&_&Tail);pose proof(YbGA _ _ _ Tail)as End.
split;[change(2952790016<=w2n fr);change(2952790016<=w2n sp)in Low;lia|split;[unfold scratchEnd in End;change(dimword 64)with 18446744073709551616;lia|exists node,j;repeat first[assumption|split]]]. }
destruct(push_waiting_frames u t h hp fp sp live kinds(fr::rest)c Mu Au Ord Su Pu Tu Live Lu Ch ltac:(intros p[<-|I];[exact Parent|exact(Wu p I)])Choice)as(q&next&S&Grow&P&T&Frames&W).
exists(q::fr::rest),q,next;split;[exact S|split;[exact P|split;[exact T|split;[exact Frames|]]]].
intros a I;destruct I as(_&Small);rewrite W by(left;lia);apply Old;lia.
Qed.
End Qdly.
Module Qdlz.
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
Import QN QT QU QQ Qbb.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import Qan QaZ QaIk.
Import QaTS QaT8 QaSn QlK QnU QQc Qzz Qcr Qar QaST QaB Qa8K QgE Qa8P Qdly Qdln QaTT.
Theorem indexed_encoding_row {F}(s t:state 64 F)h hp(hdr:word64)sp fr rest live kinds:mapped s ->YZ s ->Ykm s sp(fr::rest) ->Ydq s h hp live kinds ->indexed_node_data s h live kinds ->Y5O s(fr::rest)hp live kinds ->w2n hdr<=w2n h ->Yb6 s Yc1 Yc0 YG ->evaluate(YhA,s)=(None,t) ->exists frames ptr next,Ykm t ptr frames/\Ydq t h next live kinds/\indexed_node_data t h live kinds/\ Y5O t frames next live kinds/\forall a,YceK(w2n hdr)a ->memory t a=memory s a.
Proof.
intros M(heap&fp&ptr& (H&Fp&Sp) &Ord)Stack Pool Typed((LowFr&Room&node&i&In&Bound&Ncell&Cur&Data) &Wait)Below Lay Run.
pose proof Pool as(_&_&_&Hp&_&_&_&_&_&_&_&_&Graph&_);rewrite Hp in H;injection H as<-.
pose proof Stack as(G&Low&Top&Links);rewrite G in Sp;injection Sp as<-.
destruct(YdW _ _ _ _ _ _ Run)as(nd&a&Read&A& ->).
pose proof(YvM s _ fr 8 node nd Top Ncell Read)as ->.
destruct(YdW _ _ _ _ _ _ A)as(k&b&ReadK&B& ->).
pose proof(proj1(Graph node In))as Tg;destruct(memory s node)as[tag]eqn:N;change(tag=YmN(kinds node))in Tg;subst tag.
lazymatch type of ReadK with eval ?u _=_=>assert(Ndu:Ya u(strlit "nd")node)by(unfold Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity);assert(Kv:k=ValWord(YmN(kinds node)))by(apply(YvM u _ node 0 _ _ Ndu);[rewrite(proj1 WORD_ADD_0);exact N|exact ReadK])end.
subst k;destruct(YdW _ _ _ _ _ _ B)as(c&d& [= <-] &D& ->);destruct(YdW _ _ _ _ _ _ D)as(f&last& [= <-] &E& ->).
destruct(Ya2 _ _ _ _ E)as(mid&Scan&Choice);lazymatch type of Scan with evaluate(_,?st)=_=>set(en:=st)in*end.
assert(K:Ya en Ybx fr/\Ya en(strlit "nd")node/\Ya en(strlit "k")(YmN(kinds node)) /\Ya en(strlit "found")(n2w 0)).
{ unfold en,Ybx,Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;auto. }
destruct K as(T&Nd&Kind&Zero).
assert(Pack:Ykm en sp(fr::rest))by(exact(conj G(conj Low(conj T Links)))).
destruct(indexed_scan_and_decision en mid last h hp hdr fp sp fr rest live kinds node i M(conj Hp(conj Fp G))Ord Pack Pool Typed In Below Lay Nd Kind Zero Ncell Cur Bound Data Wait Scan Choice)as(frames&nextptr&next&Final&P&Ty&Walk&Older).
exists frames,nextptr,next;split;[repeat(apply YbIb;[discriminate|]);exact Final|].
exact(conj P(conj Ty(conj Walk Older))).
Qed.
End Qdlz.
Module Qdm0.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem.
Import QN QU.
Open Scope N_scope.
Import panLang.
Import QQ QT QlK QJ QiN.
Local Opaque evaluate.
Import Ast.
Import lemmas.
Import alist.
Import panProps.
Import QgE.
Import asm.
Import QaM.
Import Parameters.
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
Import QN QT QU QQ Qbb.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import Qan QaIk.
Import Qael QaTT QaT8 QaSw QaTR QaTM QaTB QQc QaSn Qcr QiN Qa7s Qr9 QnU Qar QgE Qf8 Qa8K Qzz QcV QQ Qdlz Qdlo Qdlx Qdlw Qdln.
Import Qa2 ProtectedGlobal Qo4 Qaep.
Import QaW QG QlK QJ Qaev.
  Definition loop_inv {F}(s:state 64 F)h live kinds:=mapped s/\YZ s/\ Yb6 s Yc1 Yc0 YG/\ exists sp frames hp,Ykm s sp frames/\Ydq s h hp live kinds/\indexed_node_data s h live kinds/\ Y5O s frames hp live kinds.
Local Example back_checks2:Ywp mW mS/\Ywp mS mF/\Ywp mF mCh/\Ywp mCh mK/\Ywp mK mR/\Ywp mR mL.
Proof. vm_compute;repeat split;reflexivity. Qed.
Local Example site_checks2:YeM mS QG.entry_call=[scan_seq] /\YeM mF QG.entry_call=[YdOA] /\ YeM mCh QG.entry_call=[YdO9] /\YeM mK QG.entry_call=[k_dec] /\ YeM mR QG.entry_call=[YhA] /\YeM mL QG.entry_call=[YRk].
Proof. vm_compute;repeat split;reflexivity. Qed.
Theorem chain_finish_data {F}(w u:state 64 F)h live kinds vnd vk:loop_inv w h live kinds ->eval(dec_clock w)YdOm=Some vnd ->eval(set_var(strlit "nd")vnd(dec_clock w))k_read=Some vk ->evaluate(Yrf,pre_scan(dec_clock w)vnd vk)=(None,u) ->forall sp fr rest,Ykm u sp(fr::rest) ->exists node,Ya u(strlit "nd")node/\YJT u fr node.
Proof.
intros(M&Ar&Lay&sp0&frames0&hp&Pk&Pool&Typed&Frames)En Ek Scan sp fr rest Pu.
destruct frames0 as[|fr0 rest0].
{ exfalso;pose proof Pk as(_&_&Top&_);cbn[Yz0]in Top.
pose proof Pu as(_&_&Tu&Lu);cbn[Yz0]in Tu;destruct Lu as(_&Nz&_).
assert(Keep:FLOOKUP(locals u)Ybx=FLOOKUP(locals(pre_scan(dec_clock w)vnd vk))Ybx)by exact(YeN Ybx(Yrf,_)ltac:(vm_compute;reflexivity)None u Scan(or_introl eq_refl)).
unfold Ya in Top,Tu;rewrite Tu in Keep;unfold pre_scan,Ybx in Keep;cbn[set_var set_locals locals]in Keep.
rewrite !FLOOKUP_UPDATE in Keep;cbn in Keep;change(FLOOKUP(locals w)(strlit "top")=Some(ValWord(n2w 0)))in Top;rewrite Top in Keep.
injection Keep as Eq;exact(Nz Eq). }
destruct Frames as((LowFr&Room&n&i&Inn&Bi&Ncell&Cur&Data) &Wait).
pose proof Pool as(_&_&_&Hp&_&_&_&_&_&_&_&_&Graph&_).
pose proof Pk as(G&Low&Top&Links);cbn[Yz0]in Top.
assert(Top0:Ya(dec_clock w)Ybx fr0)by exact Top.
pose proof(YvM _ _ fr0 8 n vnd Top0 Ncell En)as ->.
pose proof(proj1(Graph n Inn))as Tg;destruct(memory w n)as[tag]eqn:N;change(tag=YmN(kinds n))in Tg;subst tag.
assert(Ndw:Ya(set_var(strlit "nd")(ValWord n)(dec_clock w))(strlit "nd")n)by(unfold Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity).
assert(Kv:vk=ValWord(YmN(kinds n)))by(apply(YvM _ _ n 0 _ _ Ndw);[rewrite(proj1 WORD_ADD_0);exact N|exact Ek]).
subst vk;set(en:=pre_scan(dec_clock w)(ValWord n)(ValWord(YmN(kinds n))))in Scan.
assert(K:Ya en Ybx fr0/\Ya en(strlit "nd")n/\Ya en(strlit "k")(YmN(kinds n)) /\Ya en(strlit "found")(n2w 0)).
{ unfold en,pre_scan,Ybx,Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;auto. }
destruct K as(T&Nd&Kind&Zero).
assert(Me:mapped en)by exact M.
assert(Pack:Ykm en sp0(fr0::rest0))by(exact(conj G(conj Low(conj T Links)))).
destruct Ar as(hp' &fp&sp' & (H' &Fp&Sp') &Ord).
rewrite Hp in H';injection H' as<-;rewrite G in Sp';injection Sp' as<-.
pose proof Ord as(_&Cap&_&_&_&Al&_).
destruct(scan_indexed_frame en u h hp sp0 live kinds fr0 rest0 n i Me Pack Pool Typed Al Cap Inn Nd Kind Zero Ncell Cur Bi Data Scan)as(Du&_).
destruct(scan_indexed_pool en u h hp sp0 live kinds fr0 rest0 Me Pack Pool Typed Al Cap Scan)as(Su&Pu' &Tu&_).
destruct(YcfI en u hp fp sp0 fr0 rest0 live kinds Me(conj Hp(conj Fp G))Ord Pack Lay Wait Scan)as(Au&Lu&_&_).
pose proof Pu as(_&_&Tf&_);pose proof Su as(_&_&Tf0&_);cbn[Yz0]in Tf,Tf0.
assert(fr=fr0)as ->by(unfold Ya in Tf,Tf0;rewrite Tf in Tf0;injection Tf0 as ->;reflexivity).
assert(Mu:mapped u)by exact(YI _ _ _ _ Scan Me).
exists n;split.
- unfold Ya;rewrite(YeN(strlit "nd")(Yrf,en)ltac:(vm_compute;reflexivity)None u Scan(or_introl eq_refl));exact Nd.
- exact(resume_indexed_frame u h hp fp sp0 fr0 n live kinds Mu Au Ord Pu' Tu Inn Lu Du).
Qed.
Local Example walk_sponge:call_global_check(strlit "keccak_st")(preserves_key(strlit "keccak_st")8)YhA=true/\ call_global_check(strlit "keccak_pad")(preserves_key(strlit "keccak_pad")8)YhA=true.
Proof. vm_compute;split;reflexivity. Qed.
  Theorem loop_inv_step {F}(w u:state 64 F)h live kinds:loop_inv w h live kinds ->child_run YRk w YRk u ->loop_inv u h live kinds.
Proof.
intros(M&Ar&Lay&sp&frames&hp&Pk&Pool&Typed&Frames)Edge.
destruct(YdON w u Edge)as(_&_&Run).
assert(Md:mapped(dec_clock w))by exact M.
destruct frames as[|fr rest].
{ exfalso;destruct(YdON w u Edge)as((g&Eg&Ng) &_&_);pose proof Pk as(_&_&Top&_);cbn[Yz0]in Top.
unfold Yix,YvF in Eg;cbn[eval]in Eg;unfold Ya,Ybx in Top;rewrite Top in Eg.
vm_compute in Eg;injection Eg as<-;apply Ng;reflexivity. }
destruct(indexed_encoding_row(dec_clock w)u h hp h sp fr rest live kinds Md Ar Pk Pool Typed Frames(N.le_refl _)Lay Run)as(frames' &ptr&next&Pk' &Pool' &Typed' &Frames' &_).
destruct walk_sponge as(Cs&Cp).
split;[exact(YI _ _ _ _ Run Md)|split;[exact(YbHF(dec_clock w)u None Md Ar Run Logic.I)|]].
split;[unfold Yb6 in*;rewrite(YbN _ _(YbK(strlit "keccak_st")8)YhA Cs(dec_clock w)u _(proj1 Md)Run), (YbN _ _(YbK(strlit "keccak_pad")8)YhA Cp(dec_clock w)u _(proj1 Md)Run);exact Lay|].
exists ptr,frames',next;exact(conj Pk'(conj Pool'(conj Typed' Frames'))).
Qed.
End Qdm0.
Module Qdm1.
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
Import QN QT Qbb.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QaIk.
Import Parameters.
Import QaSn QQc ProtectedGlobal QJ.
Import Qdln QaTW.
Definition typed_encoding_root {F}(s:state 64 F)h node:=exists hp live kinds,Ydq s h hp live kinds/\indexed_node_data s h live kinds/\live node.
End Qdm1.
Module Qdm2.
Import Base.
Import words.
Import finite_map.
Import list.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QU QQ QbQ QdX Qfb Qik Qga Qoe QhP Qpi QsA QrO.
Import Lia List.
Import Base Classical.
Import words alignment.
Import lemmas.
Import extra.
Import asm.
Import SourceSemantics.
Import Qb4 QaR Qe7 QU Qaz QbZ QT QN QQ QdX QhP QrJ QaY QBz QDJ Qs1 QEB QsA Qpi QrO QBT Qvr.
Import QbQ Qs1 QdIj.
Import IRBackCapDecoderItems Qab QdIm.
Import Qad QaP Q78 Qzz QAn.
Import alist finite_map.
Import QdYP Qpi QrO Qbb.
Import Qad QbIV QaY Qbb QAn Q78 QdYP QOB QQ QdYR QdYT Qau QdYU QbL.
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
Import QN QT QU QQ QbQ Qb4 Qaz.
Import List Lia Bool.
Import Qa82 Q1e Qad Qdb QdYW QdYV QOB QdYR QdYY Qdll.
Import ListNotations.
Open Scope N_scope.
Open Scope hol_string_scope.
Local Opaque evaluate Yi source_work.
  Definition YlXB:N:=Eval vm_compute in sharp_steps YlX9.
Lemma YlXC n:n<=YlX9 ->sharp_steps n<=YlXB.
Proof.
intro H;change YlXB with(sharp_steps YlX9);unfold sharp_steps.
apply N.add_le_mono_l,N.mul_le_mono_l,N.min_le_compat_r,N.div_le_mono;[discriminate|exact H].
Qed.
Definition hash_body:=Yh guestFn_node_hash_cached.
Definition ref_body:=Yh guestFn_node_write_ref.
Print YlXB.
Section Reference.
Context {F:Type}.
Implicit Types s t u v:state 64 F.
Local Abbreviation work:=(@Qb4.Ybr F).
Fixpoint leaves(p:prog 64):bool:=match p with Seq a q=>(leaves a||leaves q)%bool|panLang.Return _=>true|Raise _ _=>true|_=>false end.
Lemma leaves_sound:forall p s u,leaves p=true ->evaluate(p,s)<>(None,u).
Proof.
fix IH 1;intros p s u L E;destruct p;try discriminate L.
- rewrite evaluate_eqn in E;cbn[evaluate_body]in E;rewrite fix_clock_evaluate in E.
destruct(evaluate(p1,s))as[[r|]v]eqn:A;[discriminate E|].
cbn[leaves]in L;apply orb_true_iff in L as[L|L];[exact(IH p1 s v L A)|exact(IH p2 v u L E)].
- rewrite evaluate_eqn in E;cbn[evaluate_body]in E;repeat match type of E with context[match ?x with _=>_ end]=>destruct x end;discriminate E.
- rewrite evaluate_eqn in E;cbn[evaluate_body]in E;repeat match type of E with context[match ?x with _=>_ end]=>destruct x end;discriminate E.
Qed.
Lemma passed s u g p:leaves p=true ->evaluate(If g p panLang.Skip,s)=(None,u) ->u=s/\eval s g=Some(ValWord(n2w 0)).
Proof.
intros L E;rewrite evaluate_eqn in E;cbn[evaluate_body]in E.
destruct(eval s g)as[[[w]|x|x y]|];try discriminate E.
destruct(bool_decide(w=n2w 0))eqn:Z;cbn[negb]in E.
- apply bool_decide_spec in Z;subst w;rewrite evaluate_eqn in E;cbn[evaluate_body]in E;injection E as ->;auto.
- exfalso;exact(leaves_sound _ _ _ L E).
Qed.
Lemma equal_guard s e x:eval s e=Some(ValWord x) ->eval s(Cmp Equal e(panLang.Const(n2w 0)))=Some(ValWord(n2w 0)) ->x<>n2w 0.
Proof.
intros A E Z;subst x;cbn[eval]in E;rewrite A in E;cbn in E;discriminate E.
Qed.
Local Ltac quiet M:=apply QdYX.YlDP; [exact M|vm_compute;reflexivity].
Local Ltac chain s M a b:=refine(QdYR.work_most s _ _ _(QOB.flat_seq s _ _ a b _ _)_); [|let u:=fresh "u" in let E:=fresh "E" in intros u E;pose proof(YI _ _ _ _ E M)as MapNext|vm_compute;discriminate].
Local Ltac choose s n:=refine(QdYR.work_most s _ _ _(QdYV.flat_if s _ _ _ n _ _)_); [intros w G Z|intros|vm_compute;discriminate].
Local Ltac copy32 s M:=refine(QdYR.work_most s _ _ _(QOB.flat_seq s _ _ 1200 30 _ _)_); [refine(QdYY.short s _ _(panLang.Const(n2w 32)) (n2w 32)M eq_refl(N.le_refl 32)_);vm_compute;discriminate|intros y Y;quiet(YI _ _ _ _ Y M)|vm_compute;discriminate].
Lemma YlXD:YaN QdYH.YNw(strlit "mpt_fail")=Some 5.
Proof. vm_compute;reflexivity. Qed.
Lemma YlXE s e:mapped s ->work s(If(Cmp Equal(panLang.Load One(Op asm.Add[Var Local e;panLang.Const(n2w 8)]))(panLang.Const(n2w 0))) (Call(Some(None,None))(strlit "mpt_fail")[panLang.Const(n2w 13)])panLang.Skip)200.
Proof.
intro M;choose s 50;[|quiet M].
refine(QdYR.work_most _ _ _ _(QOB.flat_call s _ _ _ 5(or_intror eq_refl)_)_);[|vm_compute;discriminate].
intros b l r En;exact(QdYY.body_at _(QdYH.YlCT F)s _ _ b l r 5 M YlXD En).
Qed.
Definition fee n:=YlXB+n.
Lemma YlXF s node n:mapped s ->Ya s(strlit "node")node ->eval s(YiO 16)=Some(ValWord n) ->w2n n<=YlX9 ->work s hash_body(fee 3000).
Proof.
intros M Nd Ln Fit;unfold hash_body,guestFn_node_hash_cached;cbn[Yh body].
refine(QdYR.work_most s _ _ _(QdYW.YNG s _ _ _ _(fee 2800)_)_);[|vm_compute;discriminate].
intros c Ec;set(s0:=set_var _ c s);assert(M0:mapped s0)by exact M.
assert(N0:Ya s0(strlit "node")node)by exact Nd.
assert(L0:eval s0(YiO 16)=Some(ValWord n))by(rewrite(YOA s s0 node 16 Nd N0 eq_refl eq_refl);exact Ln).
clearbody s0;clear Ec c.
chain s0 M0 100(fee 2600);[quiet M0|].
apply passed in E as(-> &_);[|reflexivity];clear MapNext.
chain s0 M0 200(fee 2300);[exact(YlXE s0 _ M0)|].
apply YID in E;[subst u|exact(proj1 M0)];clear MapNext.
refine(QdYR.work_most s0 _ _ _(QOB.flat_bind s0 _ _ _ _ _ 100(fee 2000)_ _)_);[| |vm_compute;discriminate].
{ intros b l r En;exact(YlD8(strlit "alloc")s0 _ b l r 100(YQi F)M0 En). }
intros b l r v z En Run.
destruct(entered s0(strlit "alloc") [panLang.Const(n2w 32)]b l r _ _ _[ValWord(n2w 32)] (proj1 M0)alloc_known eq_refl En)as(-> & ->).
match type of Run with evaluate(_,?x)=_=>set(e1:=x)in Run end.
assert(W1:Ya e1(strlit "n")(n2w 32))by reflexivity.
destruct(YdX e1 z(n2w 32)v(proj1 M0)W1 Run)as(p&_&_&_& -> &Mz&_).
pose proof(YI _ _ _ _ Run M0)as Mz1.
match goal with|-Qb4.Ybr ?st _ _=>set(s2:=st)end.
assert(M2:mapped s2)by exact Mz1.
assert(N2:Ya s2(strlit "node")node).
{ change(FLOOKUP(FUPDATE(locals s0)(strlit "h",ValWord p))(strlit "node")=Some(ValWord node)).
rewrite FLOOKUP_UPDATE;destruct(decide _)as[Bad|_];[discriminate Bad|exact N0]. }
assert(L2:eval s2(YiO 16)=Some(ValWord n)).
{ rewrite(YOA s0 s2 node 16 N0 N2);[exact L0|rewrite(proj2 M2),(proj2 M0);reflexivity|exact(f_equal(fun m=>m(node+n2w 16)%w)Mz)]. }
refine(QdYR.work_most s2 _ _ _(QOB.flat_seq s2 _ _(fee 200)100(QdYR.work_most s2 _ _ _(QOB.flat_call s2 _ _ _(fee 0) (or_intror eq_refl)_)_)_)_);[|vm_compute;discriminate| |vm_compute;discriminate].
{ intros b3 l3 r3 En3.
refine(YlD7(strlit "keccak256")_ s2 _ b3 l3 r3(fee 0) (keccak_spec F)M2 En3 _).
intros vs w Q;cbn[extra.OPT_MMAP]in Q.
match type of Q with context[eval s2(panLang.Load One(Op asm.Add[Var Local(strlit "node");panLang.Const(n2w 16)]))]=>change(eval s2(panLang.Load One(Op asm.Add[Var Local(strlit "node");panLang.Const(n2w 16)])))with(eval s2(YiO 16))in Q end.
rewrite L2 in Q.
destruct(eval s2 _)as[a1|]in Q;[|discriminate Q].
destruct(eval s2(Var Local(strlit "h")))as[a3|]in Q;[|discriminate Q].
injection Q as<-;unfold priced,sharp_price;pose proof(YlXC _ Fit)as Le.
assert(Fe:fee 0=YlXB)by apply N.add_0_r;rewrite Fe;split;[intros k H|intros _ _ k H _];exact(N.le_trans _ _ _ H Le). }
intros u Eu;quiet(YI _ _ _ _ Eu M2).
Qed.
Lemma guard_reads s e:eval s(Cmp Equal e(panLang.Const(n2w 0)))=Some(ValWord(n2w 0)) ->exists x,eval s e=Some(ValWord x) /\x<>n2w 0.
Proof.
intros E;cbn[eval]in E;destruct(eval s e)as[[[x]|a|a b]|];try discriminate E.
exists x;split;[reflexivity|intros ->;cbn in E;discriminate E].
Qed.
Lemma YlXG s child tag y:Ya s(strlit "child")child ->memory s child=panSem.Word tag ->eval s(panLang.Load One(Op asm.Add[Var Local(strlit "child");panLang.Const(n2w 0)]))=Some(ValWord y) ->y=tag.
Proof.
intros Ch Tag Y.
destruct(QdLC.loaded_word s(strlit "child")child 0 _ Y Ch)as(x&V&E).
change(memory s(child+n2w 0)%w=panSem.Word x)in E;rewrite(proj1 WORD_ADD_0),Tag in E;injection V as ->;injection E as E;symmetry;exact E.
Qed.
Lemma YlXH s x a o y:Ya s x a ->eval s(panLang.Load One(Op asm.Add[Var Local x;panLang.Const o]))=Some y ->memaddrs s(a+o)%w.
Proof.
intros A E;pose proof(Ybg s x a o A)as I.
unfold increment in I;set(e:=Op asm.Add[Var Local x;panLang.Const o])in*;clearbody e;cbn[eval]in E;rewrite I in E.
cbn[mem_load mem_load_f is_wf_shape ValWord]in E.
destruct(classical_dec(pred_set.IN(a+o)%w(memaddrs s)))as[D|D];[exact D|discriminate E].
Qed.
Lemma YlXI:FLOOKUP Yi(strlit "node_hash_cached")=Some([(strlit "node",One)],(hash_body,One)).
Proof. vm_compute;reflexivity. Qed.
  Definition YlXJ s:=forall child tag n,Ya s(strlit "child")child ->memory s child=panSem.Word tag ->eval s(panLang.Load One(Op asm.Add[Var Local(strlit "child");panLang.Const(n2w 16)]))=Some(ValWord n) ->child<>n2w 0 ->tag<>n2w 0 ->w2n n<=YlX9.
Lemma YlXK s child tag:mapped s ->Ya s(strlit "child")child ->memory s child=panSem.Word tag ->YlXJ s ->work s ref_body(fee 13000).
Proof.
intros M Ch Tag Short;unfold ref_body,guestFn_node_write_ref;cbn[Yh body].
chain s M 100(fee 12800);[quiet M|].
apply passed in E as(-> &G1);[|reflexivity];clear MapNext.
pose proof(equal_guard s(Var Local(strlit "child"))child Ch G1)as Nz.
chain s M 1600(fee 11000).
{ choose s 1500;[|quiet M].
chain s M 100 1300;[quiet M|].
copy32 u MapNext. }
apply passed in E as(-> &G2);[|reflexivity];clear MapNext.
chain s M 200(fee 10500);[exact(YlXE s _ M)|].
apply YID in E;[subst u|exact(proj1 M)];clear MapNext.
refine(QdYR.work_most s _ _ _(QdYW.YNG s _ _ _ _(fee 10300)_)_);[|vm_compute;discriminate].
intros rp R;refine(QdYR.work_most _ _ _ _(QdYW.YNG _ _ _ _ _(fee 10100)_)_);[|vm_compute;discriminate].
intros rl L.
destruct(Yg4 _ _ _ L)as(n& ->).
change(eval s(panLang.Load One(Op asm.Add[Var Local(strlit "child");panLang.Const(n2w 16)]))=Some(ValWord n))in L.
assert(Tz:tag<>n2w 0).
{ destruct(guard_reads s _ G2)as(y&Y&Ny);rewrite<-(YlXG s child tag y Ch Tag Y);exact Ny. }
pose proof(Short child tag n Ch Tag L Nz Tz)as Fit.
match goal with|-Qb4.Ybr ?st _ _=>set(entry:=st)end.
assert(Me:mapped entry)by exact M.
assert(Ce:Ya entry(strlit "child")child)by exact Ch.
assert(Le:eval entry(panLang.Load One(Op asm.Add[Var Local(strlit "child");panLang.Const(n2w 16)]))=Some(ValWord n))by exact L.
chain entry Me 1500(fee 8000).
{ choose entry 1400;[|quiet Me].
destruct(QdYY.small entry w G Z)as(m&N&Bound).
chain entry Me 1200 100;[refine(QdYY.short entry _ _ _ m Me N Bound _);vm_compute;discriminate|quiet MapNext]. }
apply passed in E as(-> &_);[|reflexivity];clear MapNext.
refine(QdYR.work_most _ _ _ _(QOB.flat_bind entry _ _ _ _ _(fee 3000)2000 _ _)_);[| |vm_compute;discriminate].
- intros b l r En.
destruct(entered entry(strlit "node_hash_cached") [Var Local(strlit "child")]b l r _ _ _[ValWord child] (proj1 Me)YlXI ltac:(cbn[extra.OPT_MMAP];change(eval entry(Var Local(strlit "child")))with(FLOOKUP(locals entry)(strlit "child"));rewrite Ce;reflexivity)En)as(-> & ->).
match goal with|-Qb4.Ybr ?st _ _=>set(callee:=st)end.
assert(Nc:Ya callee(strlit "node")child)by reflexivity.
refine(YlXF callee child n Me Nc _ Fit).
destruct(QdLC.loaded_word entry(strlit "child")child 16 _ Le Ce)as(x&V&Cell).
change(memory s(child+n2w 16)%w=panSem.Word x)in Cell;injection V as ->.
refine(QlD.Yej5 callee _(child+n2w 16)%w x(Ybg callee _ _ _ Nc)_ Cell).
exact(YlXH entry(strlit "child")child(n2w 16)_ Ce Le).
- intros b l r v z En Run.
match goal with|-Qb4.Ybr ?st _ _=>set(last:=st)end.
assert(Ml:mapped last)by exact(YI _ _ _ _ Run Me).
chain last Ml 100 1500;[quiet Ml|].
copy32 u MapNext.
Qed.
End Reference.
End Qdm2.
Module Qdm3.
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
Import QN QT QU QaM QJ QQ.
Import Parameters SourceSemantics.
Import Qi4 ProtectedGlobal.
Import Q7Z QWD Qa6 Qgn QfR Qar QtJ QbL QbY Qbb Qrl QaO Q6L.
Import alignment.
Import QaP Qoa Q1e Qar Qa8Z Q6L QU Qa8a QaS Qa8b.
Import SourceSemantics.
Import Qxs.
Import Base.
Import words.
Import finite_map.
Import list.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qap QN QT QU QQ QdX Qfb Qik Qga Qoe QbR Qpi QsA QrO.
Import Lia List.
Import Base Classical.
Import words alignment.
Import lemmas.
Import extra.
Import asm.
Import SourceSemantics.
Import Qb4 QaR Qe7 QU Qaz QbZ Qap QbR QT QN QQ QdX QBz QDJ Qs1 QEB QsA Qpi QrO QBT Qvr.
Import Qs1 QdIj.
Import IRBackCapDecoderItems Qab QdIm.
Import QaP Q78 Qzz QAn.
Import alist finite_map.
Import QdYP Qpi QrO Qbb.
Import QbIV Qbb QAn Q78 QdYP QOB QQ QdYR QdYT Qau QdYU QbL.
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
Import Qap QN QT QU QQ Qb4 Qaz.
Import List Lia Bool.
Import Q1e QdYV QOB QdYR QdYY Qdll.
Import Q6L QaS Qa8Z Qa8a Qa8b Qxs Qdm2.
Import ListNotations.
Open Scope N_scope.
Open Scope hol_string_scope.
Local Opaque evaluate Yi source_work.
  Definition YlXL(child tag len:N->word 64):Prop:=forall i,i<16 ->child i<>n2w 0 ->tag i<>n2w 0 ->w2n(len i)<=YlX9.
Definition slot_fee:N:=fee 14000.
Definition YlXM:N:=Eval vm_compute in 10+17*(slot_fee+10).
Section Loop.
Context {F:Type}.
Implicit Types s t u v:state 64 F.
Local Abbreviation work:=(@Qb4.Ybr F).
Lemma loop_rule s g p a b:(forall t r,evaluate(p,dec_clock s)=(r,t) ->YaBb r) -> (forall w,eval s g=Some(ValWord w) ->w<>n2w 0 ->work(dec_clock s)p a/\forall u,evaluate(p,dec_clock s)=(None,u) ->work u(While g p)b) ->work s(While g p) (YE(While g p)+(a+b)).
Proof.
intros Plain Body r t k E Nt W;rewrite YaR in W;cbn[work_layer]in W;unfold Yan in W.
rewrite evaluate_eqn in E;cbn[evaluate_body]in E;rewrite fix_clock_evaluate in E.
destruct(eval s g)as[[[v]|fs|nm fs]|]eqn:G;try solve[injection W as<-;apply N.add_le_mono_l,N.le_0_l].
destruct(bool_decide(v=n2w 0))eqn:Z;cbn[negb andb]in E,W.
{ injection W as<-;apply N.add_le_mono_l,N.le_0_l. }
destruct(clock s=?0)eqn:K;[injection E as<- <-;contradiction|].
cbn[negb andb]in W;destruct(evaluate(p,dec_clock s))as[res u]eqn:B.
assert(Nz:v<>n2w 0)by(intro e;apply(proj2(bool_decide_spec _))in e;congruence).
destruct(Body v eq_refl Nz)as(P&Q).
destruct(YaB YE p(dec_clock s))as[j J].
rewrite<-?YaR,J in W.
destruct res as[res|].
- pose proof(Plain _ _ eq_refl)as Bad.
destruct res;try contradiction;injection E as<- <-;pose proof(P _ _ _ B ltac:(first[discriminate|exact Nt])J)as Le;cbn[Ykp YiK YnW Yyj option_map]in W;assert(Kq:k=YE(While g p)+(j+0))by congruence;rewrite Kq;lia.
- pose proof(P _ _ _ B ltac:(discriminate)J)as Le.
cbn[Ykp]in W;destruct(YaB YE(While g p)u)as[h H];rewrite H in W.
pose proof(Q u eq_refl _ _ _ E Nt H)as Rest.
assert(Kq:k=YE(While g p)+(j+h))by(cbn[option_map YiK YnW Yyj]in W;congruence);rewrite Kq;lia.
Qed.
Lemma YlXN s t r:evaluate(YbHo,s)=(r,t) ->YaBb r.
Proof. exact(Ytb YbHo eq_refl s t r). Qed.
Lemma YlXO:FLOOKUP Yi(strlit "node_write_ref")=Some([(strlit "child",One);(strlit "dst",One)],(ref_body,One)).
Proof. vm_compute;reflexivity. Qed.
Lemma YlXP s frame node child tag len i:mapped s ->YbJs frame node child tag len ->YlXL child tag len ->holds frame(memory s) -> (forall k,k<16 ->ordinaryDomain(slot_address node k)) ->i<16 ->Ya s(strlit "node")node ->Ya s(strlit "j")(n2w i) ->work s YbHo slot_fee.
Proof.
intros M Reads Short Own Table Small Nd J.
destruct(Reads _ Own i Small)as(Cell&Read).
pose proof(YbJo s node i(child i)Nd J ltac:(rewrite(proj2 M);exact(Table i Small))Cell)as Ch.
refine(QdYR.work_most s _ _ _(QOB.flat_bind s _ _ _ _ _(fee 13000)100 _ _)_);[| |vm_compute;discriminate].
- intros b l r En;pose proof En as(vs&Args&_).
lazymatch type of Args with extra.OPT_MMAP _[?a;?d]=_=>change a with YbJf in En,Args;set(out:=d)in En,Args;clearbody out end.
cbn[extra.OPT_MMAP]in Args;rewrite Ch in Args;destruct(eval s out)as[dst|]eqn:Dst;[|discriminate Args].
assert(A2:extra.OPT_MMAP(eval s)[YbJf;out]=Some[ValWord(child i);dst])by(cbn[extra.OPT_MMAP];rewrite Ch,Dst;reflexivity).
destruct(entered s(strlit "node_write_ref")_ b l r _ _ _ _(proj1 M)YlXO A2 En)as(-> & ->).
match goal with|-Qb4.Ybr ?st _ _=>set(callee:=st)end.
assert(Cc:Ya callee(strlit "child")(child i))by reflexivity.
refine(YlXK callee(child i) (theWord(memory s(child i)))M Cc(YbJd _)_).
intros c g n Hc Tag Len Nz Tz;pose proof(eq_trans(eq_sym Cc)Hc)as Hd;injection Hd as<-;clear Hc.
change(memory s(child i)=panSem.Word g)in Tag.
destruct(Read Nz)as(Rt&Rl);rewrite Rt in Tag;injection Tag as<-;specialize(Rl Tz).
destruct(QdLC.loaded_word callee(strlit "child") (child i)16 _ Len Cc)as(x&V&Lc);injection V as<-.
change(memory s(child i+n2w 16)%w=panSem.Word n)in Lc;rewrite Rl in Lc;injection Lc as<-;exact(Short i Small Nz Tz).
- intros b l r v z En Run;apply QdYX.YlDP;[exact(YI _ _ _ _ Run M)|vm_compute;reflexivity].
Qed.
Theorem loop_work s frame floor st pad node buf offset child tag len i: @YbJm F frame floor st pad node buf offset ->YbJs frame node child tag len ->YlXL child tag len ->(forall k,k<16 ->ordinaryDomain(slot_address node k)) ->mapped s ->YZ s ->YbJk s floor st pad ->holds frame(memory s) ->i<=16 ->Ya s(strlit "node")node ->Ya s(strlit "buf")buf ->Ya s(strlit "j")(n2w i) ->Ya s YK5(n2w(offset i)) ->work s YbHn((16-i)*(slot_fee+10)+10).
Proof.
intros Layout Reads Short Table;remember(16-i)as fuel;revert s i Heqfuel;induction fuel as[fuel IH]using(well_founded_induction N.lt_wf_0).
intros s i Fuel M Arena Work Own Bound N B J O;change(work s(While write_guard YbHo)(fuel*(slot_fee+10)+10)).
assert(G:eval s write_guard=Some(ValWord(if i<?16 then n2w 1 else n2w 0))).
{ change write_guard with(Cmp asm.Less(Var Local(strlit "j"))(panLang.Const(n2w 16)):exp 64);cbn[eval lookup_kvar];rewrite J;cbn[ValWord asm.word_cmp].
destruct(i<?16)eqn:Below.
- apply N.ltb_lt in Below;assert(Cmp:word_lt(n2w i:word 64)(n2w 16)=true).
{ apply WORD_LT;left;rewrite !word_msb_w2n,!w2n_n2w.
change((9223372036854775808<=?i mod 18446744073709551616)=false/\i mod 18446744073709551616<16).
rewrite N.mod_small by lia;split;[apply N.leb_gt|];lia. }
rewrite Cmp;reflexivity.
- apply N.ltb_ge in Below;assert(i=16)by lia;subst;reflexivity. }
destruct(i<?16)eqn:Active.
- apply N.ltb_lt in Active;rename Active into Small.
assert(Fx:fuel=(16-(i+1))+1)by lia.
refine(QdYR.work_most s _ _ _(loop_rule s _ _ slot_fee((16-(i+1))*(slot_fee+10)+10) (YlXN _)_)_).
+intros w _ _;split;[exact(YlXP(dec_clock s)frame node child tag len i M Reads Short Own Table Small N J)|].
intros u Step.
destruct(Layout(dec_clock s)i Small M Arena Work Own N B J)as(ch&Ch&Eq&Room&Apart&Perm).
destruct(YbJh(dec_clock s)u ch buf(offset i)i M B O J Ch Room Step)as(Ou&Ju&Au&Keep).
assert(Nu:Ya u(strlit "node")node)by(unfold Ya;rewrite(Ybf(strlit "node")YbHo eq_refl _ _ _ Step Logic.I);exact N).
assert(Bu:Ya u(strlit "buf")buf)by(unfold Ya;rewrite(Ybf(strlit "buf")YbHo eq_refl _ _ _ Step Logic.I);exact B).
rewrite<-Eq in Ou.
exact(IH(16-(i+1))ltac:(lia)u(i+1)eq_refl(YI _ _ _ _ Step M) (Au Arena) (YbJl(dec_clock s)u floor st pad M Work Step) (Keep frame Apart Perm Own)ltac:(lia)Nu Bu Ju Ou).
+assert(Q:YE(While write_guard YbHo)<=10)by(vm_compute;discriminate).
rewrite Fx;lia.
- refine(QdYR.work_most s _ _ _(loop_rule s _ _ 0 0(YlXN _)_)_).
+intros w Gw Nz;rewrite G in Gw;injection Gw as<-;contradiction.
+assert(Q:YE(While write_guard YbHo)<=10)by(vm_compute;discriminate);lia.
Qed.
End Loop.
End Qdm3.
Module Qdm4.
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
Import QN QT QU QaM QJ QaZ QQ Qaj.
Import Parameters SourceSemantics.
Import Qad Qax ProtectedGlobal.
Import Q7Z QWD Qa6 Qgn QhT QfR Qar QtJ QbL QbY QEs Qbb Qrl Q7T Qa7w Q6r.
Import alignment.
Import Qa85 Qa7r QpG Qbw Q7T QfI.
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
Import QN QT QU QaM QJ QaZ QQ Qaj.
Import Parameters SourceSemantics.
Import Qad Qax ProtectedGlobal.
Import Q7Z QWD Qa6 Qgn QhT QfR Qar QtJ QbL QbY QEs Qbb Qrl Q7T Qa7w Q6r.
Import alignment.
Import Qa85 QaP Qbw Qoa Q1e Qar QU QaZ QaS.
Import SourceSemantics.
Import Q8Y.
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
Import QN QT QU QaM QJ QaZ QQ Qaj.
Import Parameters SourceSemantics.
Import Qad Qax ProtectedGlobal.
Import Q7Z QWD Qa6 Qgn QhT QfR Qar QtJ QbL QbY QEs Qbb Qrl Q7T Qa7w Q6r.
Import alignment.
Import Qa85 QaP Qbw Qoa Q1e Qar QU QaZ QaS.
Import SourceSemantics.
Import Q8Y.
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
Import QN QT QU QaM QJ QaZ QQ Qaj.
Import Parameters SourceSemantics.
Import Qad Qax ProtectedGlobal.
Import Q7Z QWD Qa6 Qgn QhT QfR Qar QtJ QbL QbY QEs Qbb Qrl Q7T Qa7w Q6r.
Import alignment.
Import Qa85 QaP Qbw Qoa Q1e Qar QU QaZ QaS.
Import SourceSemantics.
Import Q8Y.
Import Base.
Import words.
Import finite_map.
Import list.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qap QN QT QU QQ QbQ QdX Qfb Qik Qga Qoe Qpi QsA QrO.
Import Lia List.
Import Base Classical.
Import words alignment.
Import lemmas.
Import extra.
Import asm.
Import SourceSemantics.
Import Qb4 QaR Qe7 QU Qaz QbZ Qap QT QN QQ QdX QBz QDJ Qs1 QEB QsA Qpi QrO QBT Qvr.
Import QbQ Qs1 QdIj.
Import IRBackCapDecoderItems Qab QdIm.
Import Qaj Qad QaP Q78 Qzz QAn.
Import alist finite_map.
Import QdYP Qpi QrO Qbb.
Import Qad QbIV Qbb QAn Q78 QdYP QOB QQ QdYR QdYT Qau QdYU QbL.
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
Import Qap QN QT QU QQ QbQ Qb4 Qaz.
Import List Lia Bool.
Import Qax Q1e Qad QdYW QdYV QOB QdYR QdYY.
Import QaS.
Import Qa7r Qa85 Q6r Q8Y Qdm2 Qdm3.
Import ListNotations.
Open Scope N_scope.
Open Scope hol_string_scope.
Local Opaque evaluate Yi source_work.
  Definition call_price f:=match YaN QdYH.YNw f with Some n=>n|None=>0 end.
Definition length_price:N:=Eval vm_compute in call_price(strlit "rlp_list_header_len").
Definition header_price:N:=Eval vm_compute in call_price(strlit "rlp_encode_list_header").
Definition YlXQ:N:=Eval vm_compute in call_price(strlit "rlp_encode_bytes").
Print length_price.
Print header_price.
Print YlXQ.
Lemma YlXR:YaN QdYH.YNw(strlit "rlp_list_header_len")=Some length_price/\YaN QdYH.YNw(strlit "rlp_encode_list_header")=Some header_price/\ YaN QdYH.YNw(strlit "rlp_encode_bytes")=Some YlXQ.
Proof. vm_compute;repeat split;reflexivity. Qed.
Definition after_header:=match buffer_tail with Seq _(Dec _ _ _ p)=>p|_=>panLang.Skip end.
Definition choose:=match after_header with Seq p _=>p|_=>panLang.Skip end.
Definition publish:=match after_header with Seq _ p=>p|_=>panLang.Skip end.
Lemma tail_shape:buffer_tail=Seq YbI1(Dec(strlit "off")One(Var Local(strlit "hl"))(Seq choose publish)).
Proof. vm_compute;reflexivity. Qed.
Definition YlXS:N:=Eval vm_compute in length_price+header_price+3000.
Section Prefix.
Context {F:Type}.
Implicit Types s t u v e:state 64 F.
Local Abbreviation work:=(@Qb4.Ybr F).
Lemma piece s p n:mapped s ->(match QdK9.cell_body QdYH.YNw p with Some m=>m<=?n|None=>false end)=true ->work s p n.
Proof.
intros M Q;destruct(QdK9.cell_body QdYH.YNw p)as[m|]eqn:P;[|discriminate Q];apply N.leb_le in Q.
intros r t k E Nt W;exact(N.le_trans _ _ _(QdK9.Ykba F _ _ _(QdYH.YlCT F)P s r t k M E Nt W)Q).
Qed.
Definition chosen s e hp payload:Prop:=mapped e/\YZ e/\be e=be s/\ (forall x w,x<>strlit "hl" ->x<>strlit "buf" ->x<>strlit "off" ->Ya s x w ->Ya e x w) /\ Ya e(strlit "buf")hp/\Ya e(strlit "off")(n2w(YkD payload)) /\YdV s e(w2n hp)(YkD payload) /\ forall st pad,FLOOKUP(globals s)(strlit "keccak_st")=Some(ValWord st) ->FLOOKUP(globals s)(strlit "keccak_pad")=Some(ValWord pad) ->YbJk e(w2n hp+(YkD payload+w2n payload))st pad.
Theorem YlXT s hp fp sp payload T:mapped s ->YaI s hp fp sp ->YbA hp fp sp ->Ya s(strlit "payload")payload ->w2n payload+9<dimword 64 -> (forall e,chosen s e hp payload ->w2n hp+(YkD payload+w2n payload)<=w2n Yy ->work e choose T) ->work s Y6p(T+YlXS).
Proof.
intros M P Ord Pay Size Next;destruct YlXR as(P1&P2&_).
refine(QdYR.work_most s _ _ _(QOB.flat_bind s _ _ _ _ _ length_price(T+(header_price+2500))_ _)_).
{ intros b l r En;exact(QdYY.body_at _(QdYH.YlCT F)s _ _ b l r _ M P1 En). }
2:{ change YlXS with(length_price+header_price+3000).
match goal with|-?a+_<=_=>assert(Q:a<=100)by(vm_compute;discriminate)end;lia. }
intros b l r v z En Measure;pose proof En as(args&A&Lk&_).
cbn[extra.OPT_MMAP eval]in A;change(eval s(Var Local YvT))with(FLOOKUP(locals s)(strlit "payload"))in A.
try change(lookup_kvar s Local YvT)with(FLOOKUP(locals s)(strlit "payload"))in A.
try change(FLOOKUP(locals s)YvT)with(FLOOKUP(locals s)(strlit "payload"))in A.
rewrite Pay in A;injection A as<-;rewrite(proj1 M)in Lk.
assert(Fn:FLOOKUP Yi(strlit "rlp_list_header_len")=Some([(strlit "payload_len",One)],(Yh guestFn_rlp_list_header_len,One)))by(vm_compute;reflexivity).
destruct(Yeb _ _ _ _ _ _ _ _ Fn Lk)as(w& [= <-] &Arg& ->).
assert(Pure:@Y4o F(Yh guestFn_rlp_list_header_len)).
{ apply(YTL(arithmetic_function 4) (YtZ 4));vm_compute;reflexivity. }
pose proof(Pure(set_locals l(dec_clock s))z _(proj1 M)Measure)as Data.
pose proof(f_equal fst Data)as Mem;pose proof(f_equal snd Data)as Gl.
change(memory z=memory s)in Mem;change(globals z=globals s)in Gl.
pose proof(YbHU(set_locals l(dec_clock s))z payload v(proj1 M)Arg Measure)as ->.
pose proof(YI _ _ _ _ Measure M)as Mz;pose proof(evaluate_invariants _ _ _ _ Measure)as(_&_&BE&_).
match goal with|-Qb4.Ybr ?st _ _=>set(a:=st)end.
assert(Ma:mapped a)by exact Mz.
assert(Ha:Ya a(strlit "hl")(n2w(YkD payload)))by(unfold a,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity).
assert(La:forall x w,x<>strlit "hl" ->Ya s x w ->Ya a x w).
{ intros x y Ne H;unfold a,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide _)as[Bad|_];[congruence|exact H]. }
assert(Pa:Ya a(strlit "payload")payload)by(apply La;[discriminate|exact Pay]).
assert(Ga:globals a=globals s)by exact Gl.
assert(Mma:memory a=memory s)by exact Mem.
assert(Bea:be a=be s)by exact BE.
clearbody a;clear Measure Mz Mem Gl BE Data z En Lk Arg l.
unfold YbFU.
refine(QdYR.work_most a _ _ _(QOB.flat_bind a _ _ _ _ _ 100(T+(header_price+2000))_ _)_).
{ intros b l0 r0 En;exact(YlD8(strlit "alloc")a _ b l0 r0 100(YQi F)Ma En). }
2:{ match goal with|-?a+_<=_=>assert(Q:a<=100)by(vm_compute;discriminate)end;lia. }
set(bytes:=YkD payload+w2n payload).
assert(Add:eval a YbFT=Some(ValWord(n2w bytes))).
{ unfold YbFT;cbn[eval extra.OPT_MMAP];try change(lookup_kvar a Local(strlit "hl"))with(FLOOKUP(locals a)(strlit "hl"));try change(lookup_kvar a Local(strlit "payload"))with(FLOOKUP(locals a)(strlit "payload"));rewrite Ha,Pa.
change(Some(@ValWord 64(n2w(YkD payload)+(payload+n2w 0))%w)=Some(ValWord(n2w bytes)));rewrite(proj1 WORD_ADD_0);rewrite<-(n2w_w2n payload)at 2;rewrite word_add_n2w;reflexivity. }
intros b l0 r0 v z En Alloc;pose proof En as(args&A&L&_).
cbn[extra.OPT_MMAP]in A;rewrite Add in A;injection A as<-.
rewrite(proj1 Ma)in L.
assert(P1a:YaI a hp fp sp)by(unfold YaI;rewrite Ga;exact P).
destruct(YAC _ _ _ _(dec_clock a)z hp fp sp _(proj1 Ma)P1a Ord L Alloc)as(-> &Space&Pz&Oz&Mem).
pose proof(evaluate_invariants _ _ _ _ Alloc)as(_&_&BE&_).
pose proof(YI _ _ _ _ Alloc Ma)as Mz.
destruct(Yeb _ _ _ _ _ _ _ _ YeA L)as(m& [= <-] &Key& ->).
destruct(YdX(set_locals l0(dec_clock a))z(n2w bytes)_(proj1 Ma)Key Alloc)as(p&Gp&_&Limit&V&_&G).
injection V as<-.
assert(Small:bytes<dimword 64)by(unfold bytes;pose proof(YbHa payload);lia).
rewrite w2n_n2w,N.mod_small in Space by exact Small.
match goal with|-Qb4.Ybr ?st _ _=>set(c:=st)end.
assert(Mc:mapped c)by exact Mz.
assert(Gc:globals c=globals a|+ (strlit "heap_ptr",ValWord(Qad.Yab hp(n2w bytes))))by exact G.
assert(Ac:YZ c)by(exists(Qad.Yab hp(n2w bytes)),fp,sp;split;assumption).
assert(Lc:forall x w,x<>strlit "buf" ->Ya a x w ->Ya c x w).
{ intros x y Ne H;unfold c,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide _)as[Bad|_];[congruence|exact H]. }
assert(Bc:Ya c(strlit "buf")hp)by(unfold c,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity).
assert(Mmc:memory c=memory s)by(rewrite<-Mma;exact Mem).
assert(Bec:be c=be s)by(rewrite<-Bea;exact BE).
assert(Room:w2n hp+bytes<=w2n Yy)by lia.
clearbody c;clear Alloc Mz Mem G BE z En L Pz Key.
rewrite tail_shape.
assert(Hw:YkD payload<=9)by(pose proof(YbHa payload);lia).
refine(QdYR.work_most c _ _ _(QOB.flat_seq c _ _(header_price+100) (T+1000)_ _)_);[| |lia].
{ refine(QdYR.work_most c _ _ _(QOB.flat_call c _ _ _ header_price(or_intror eq_refl)_)_);[|vm_compute;discriminate].
intros b l1 r1 En;exact(QdYY.body_at _(QdYH.YlCT F)c _ _ b l1 r1 _ Mc P2 En). }
intros u Header.
destruct(YbI2 c u hp payload(proj1 Mc)Bc(Lc(strlit "payload")payload ltac:(discriminate)Pa)ltac:(change(w2n Yy)with 2952790016 in Room;change(dimword 64)with 18446744073709551616;lia)Header)as(Lu&Gu&HF).
pose proof(YI _ _ _ _ Header Mc)as Mu;pose proof(evaluate_invariants _ _ _ _ Header)as(_&_&BEu&_).
refine(QdYR.work_most u _ _ _(QdYW.YNG u _ _ _ _(T+800)_)_).
2:{ match goal with|-?a<=_=>idtac end;assert(Q:YE(Dec(strlit "off")One(Var Local(strlit "hl"))panLang.Skip:prog 64)<=100)by(vm_compute;discriminate).
match goal with|-?a+_<=_=>change a with(YE(Dec(strlit "off")One(Var Local(strlit "hl"))panLang.Skip:prog 64))end;lia. }
intros off Eo;change(FLOOKUP(locals u)(strlit "hl")=Some off)in Eo;rewrite Lu,(Lc(strlit "hl")_ ltac:(discriminate)Ha)in Eo;injection Eo as<-.
match goal with|-Qb4.Ybr ?st _ _=>set(e:=st)end.
assert(Me:mapped e)by exact Mu.
assert(Ch:chosen s e hp payload).
{ split;[exact Me|split;[apply(YbJz c e);[symmetry;exact Gu|exact Ac]|split;[rewrite<-Bec;exact BEu|]]].
split.
{ intros x y N1 N2 N3 H;unfold e,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide _)as[Bad|_];[congruence|].
rewrite Lu;apply Lc;[exact N2|apply La;[exact N1|exact H]]. }
split;[unfold e,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE,Lu;exact Bc|].
split;[unfold e,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity|].
split;[intros x Hx;change(memory e x)with(memory u x);rewrite<-Mmc;exact(HF x Hx)|].
intros st pad St Pd;unfold YbJk;change(globals e)with(globals u);rewrite Gu,Gc.
split;[exists(Qad.Yab hp(n2w bytes));rewrite FLOOKUP_UPDATE;split;[reflexivity|split;[exact Space|exact Limit]]|rewrite !FLOOKUP_UPDATE,Ga;auto]. }
refine(QdYR.work_most e _ _ _(QOB.flat_seq e _ _ T 100(Next e Ch Room)_)_);[|lia].
intros y Y;apply piece;[exact(YI _ _ _ _ Y Me)|vm_compute;reflexivity].
Qed.
End Prefix.
End Qdm4.
Module Qdm5.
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
Import QN QT QU QaM QJ QQ.
Import Parameters SourceSemantics.
Import ProtectedGlobal.
Import Q7Z QWD Qa6 Qgn QfR Qar QtJ QbL QbY Qbb Qrl QaO Qa7x Q7T Q6L Qa81.
Import alignment.
Import QeZ QaP Qoa Q1e Qa8Y Qar Qa82 Q6L QU QaS Qa8b.
Import SourceSemantics.
Import Qxs Qa8c Qa8f Qa8j Qa7r Qa8K Qa8n Qqg Qs4 QpG.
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
Import QN QT QU QaM QJ QQ.
Import Parameters SourceSemantics.
Import ProtectedGlobal.
Import Q7Z QWD Qa6 Qgn QfR Qar QtJ QbL QbY Qbb Qrl QaO Qa7x Q7T Q6L Qa81.
Import alignment.
Import QeZ QaP Qoa Q1e Qa8Y Qar Qa82 Q6L QU QaS Qa8b.
Import SourceSemantics.
Import Qxs Qa8c Qa8f Qa8j.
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
Import QN QT QU QaM QJ QQ.
Import Parameters SourceSemantics.
Import ProtectedGlobal.
Import Q7Z QWD Qa6 Qgn QfR Qar QtJ QbL QbY Qbb Qrl QaO Qa7x Q7T Q6L Qa81.
Import alignment.
Import Qa82 Qa7r QpG Q7T.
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
Import QN QT QU QaM QJ QQ.
Import Parameters SourceSemantics.
Import ProtectedGlobal.
Import Q7Z QWD Qa6 Qgn QfR Qar QtJ QbL QbY Qbb Qrl QaO Qa7x Q7T Q6L Qa81.
Import alignment.
Import QeZ QaP Qoa Q1e Qa8Y Qar Qa82 Q6L QU QaS Qa8b.
Import SourceSemantics.
Import Qxs Qa8c Qa8f.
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
Import QN QT QU QaM QJ QQ.
Import Parameters SourceSemantics.
Import ProtectedGlobal.
Import Q7Z QWD Qa6 Qgn QfR Qar QtJ QbL QbY Qbb Qrl QaO Qa7x Q7T Q6L Qa81.
Import alignment.
Import QeZ QaP Qoa Q1e Qa8Y Qar Qa82 Q6L QU QaS Qa8b.
Import SourceSemantics.
Import Qxs Qa8c Qa8f.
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
Import QN QT QU QaM QJ QQ.
Import Parameters SourceSemantics.
Import ProtectedGlobal.
Import Q7Z QWD Qa6 Qgn QfR Qar QtJ QbL QbY Qbb Qrl QaO Qa7x Q7T Q6L Qa81.
Import alignment.
Import QeZ QaP Qoa Q1e Qa8Y Qar Qa82 Q6L QU QaS Qa8b.
Import SourceSemantics.
Import Qxs Qa8c Qa8f.
Import Base.
Import words.
Import finite_map.
Import list.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QU QQ QdX Qfb Qik Qga Qoe Qpi QsA QrO.
Import Lia List.
Import Base Classical.
Import words alignment.
Import lemmas.
Import extra.
Import asm.
Import SourceSemantics.
Import Qb4 QaR Qe7 QU Qaz QbZ QT QN QQ QdX QBz QDJ Qs1 QEB QsA Qpi QrO QBT Qvr.
Import Qs1 QdIj.
Import IRBackCapDecoderItems Qab QdIm.
Import QaP Q78 Qzz QAn.
Import alist finite_map.
Import QdYP Qpi QrO Qbb QeZ.
Import QbIV Qbb QAn Q78 QdYP QOB QQ QdYR QdYT Qau QdYU QbL.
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
Import QN QT QU QQ Qb4 Qaz.
Import List Lia Bool.
Import Qa8Y Qa82 Q1e QdYW QdYV QOB QdYR QdYY.
Import Q6L QaS Qa8b Qxs Qa8Y.
Import Qa7r Qdm2 Qdm3.
Import Qa8o Qa8c Qa8n Qa8f Qdm2 Qdm3 Qdm4.
Import ListNotations.
Open Scope N_scope.
Open Scope hol_string_scope.
Local Opaque evaluate Yi source_work.
  Definition finish_code:=Yh guestFn__node_rlp_finish.
Definition finish_rest:=Seq(Yu5 2 YHU)(Seq(Yu5 3 YIo)Y6p).
Definition YlXU n:exp 64:=panLang.Load One(Op asm.Add[Var Local(strlit "fr");panLang.Const(n2w n)]).
Lemma YlXV:finish_code=Dec(strlit "k")One(YiO 0)(Dec(strlit "payload")One(YlXU 40)(Dec(strlit "cbuf")One(YlXU 24)(Dec(strlit "clen")One(YlXU 32)finish_rest))).
Proof. vm_compute;reflexivity. Qed.
Definition YlXW:N:=Eval vm_compute in match QdK9.cell_body QdYH.YNw(Seq(Yu5 2 YHU)(Yu5 3 YIo))with Some n=>n|None=>0 end.
Print YlXW.
Definition YlXX:N:=Eval vm_compute in YlXM+YlXQ+YlXS+2*YlXW.
Definition branch_fee:N:=Eval vm_compute in YlXM+YlXQ+YlXS+2*YlXW+3000.
Print branch_fee.
Section Branch.
Context {F:Type}.
Local Abbreviation work:=(@Qb4.Ybr F).
Lemma YlXY(e:state 64 F)frame floor st pad node buf offset child tag len: @YbJm F frame floor st pad node buf offset ->YbJs frame node child tag len ->YlXL child tag len ->(forall k,k<16 ->ordinaryDomain(slot_address node k)) ->mapped e ->YZ e ->YbJk e floor st pad ->holds frame(memory e) ->Ya e(strlit "k")(n2w 3) ->Ya e(strlit "node")node ->Ya e(strlit "buf")buf ->Ya e YK5(n2w(offset 0)) ->work e choose(YlXM+YlXQ+1000).
Proof.
intros Layout Reads Short Table M A W Own K Nd B Off.
change choose with(If(Cmp NotEqual(Var Local(strlit "k"))(panLang.Const(n2w 3)))YbHw YbK0).
refine(QdYR.work_most e _ _ _(QdYV.flat_if e _ _ _(YlXM+YlXQ+800)_ _)_).
{ intros w G Z;exfalso;cbn[eval lookup_kvar]in G;rewrite K in G;cbn[ValWord asm.word_cmp]in G;injection G as<-;apply Z;reflexivity. }
2:{ match goal with|-?a+_<=_=>assert(Q:a<=100)by(vm_compute;discriminate)end;lia. }
intros _ _ _;unfold YbK0.
refine(QdYR.work_most e _ _ _(QdYW.YNG e _ _ _ _(YlXM+YlXQ+600)_)_).
2:{ match goal with|-?a+_<=_=>assert(Q:a<=100)by(vm_compute;discriminate)end;lia. }
intros v V;cbn[eval]in V;injection V as<-.
match goal with|-Qb4.Ybr ?st _ _=>set(start:=st)end.
assert(Q:Ya start(strlit "node")node/\Ya start(strlit "buf")buf/\Ya start(strlit "j")(n2w 0) /\Ya start YK5(n2w(offset 0))).
{ unfold start,Ya,YK5;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;auto. }
destruct Q as(N1&B1&J1&O1).
refine(QdYR.work_most start _ _ _(QOB.flat_seq start _ _ YlXM(YlXQ+500)_ _)_);[| |lia].
- refine(QdYR.work_most start _ _ _(loop_work start frame floor st pad node buf offset child tag len 0 Layout Reads Short Table M A W Own ltac:(lia)N1 B1 J1 O1)_);vm_compute;discriminate.
- intros u U;apply piece;[exact(YI _ _ _ _ U M)|vm_compute;reflexivity].
Qed.
Theorem YlXZ(s:state 64 F)frame fr node hp fp sp st pad child tag len value vlen vf:let width:=YbJp child tag len in let sz:=Y9D width 0 16 in mapped s ->YaI s hp fp sp ->YbA hp fp sp ->FLOOKUP(globals s)(strlit "keccak_st")=Some(ValWord st) ->FLOOKUP(globals s)(strlit "keccak_pad")=Some(ValWord pad) ->Ya s(strlit "node")node ->Ya s(strlit "fr")fr ->memory s node=panSem.Word(n2w 3) ->memory s(fr+n2w 40)%w=panSem.Word(n2w 0) ->sz+Ym1 vlen vf+9<dimword 64 ->eval s(YiO 160)=Some(ValWord value) ->eval s(YiO 168)=Some(ValWord vlen) ->YoF s value vlen vf -> (forall m,holds frame m ->forall a,YbK1 node value vlen a ->m a=memory s a) ->Y2c frame hp ->holds frame(memory s) ->w2n vlen+9<dimword 64 -> ~cells frame(node+n2w 8)%w ->~cells frame(node+n2w 16)%w -> (forall i,i<16 ->ordinaryDomain(slot_address node i)) ->YbJs frame node child tag len ->aligned 3 st ->aligned 3 pad ->w2n st+200<=dimword 64 ->w2n pad+136<=dimword 64 ->YiA(cells frame)(YnO(w2n st)200) ->YiA(cells frame)(YnO(w2n pad)136) -> (forall i,i<16 ->YS8(child i)(tag i)(len i) ->ordinaryDomain(child i+n2w 16)%w/\w2n(len i)+136<dimword 64/\~cells frame(child i+n2w 24)%w) ->YlXL child tag len ->work s finish_code branch_fee.
Proof.
intros width sz M Ptrs Ord StG Pg Node Fr Tag Initial Small V L First Sources Outside Own Len C8 C16 Table Reads As Ap Rs Rp St Pad Hash Short;set(count:=sz+Ym1 vlen vf).
rewrite YlXV.
refine(QdYR.work_most _ _(YlXX+2000)_ _ _);[|vm_compute;discriminate].
refine(QdYR.work_most _ _ _ _(QdYW.YNG _ _ _ _ _(YlXX+1800)_)_);[|match goal with|-?a+_<=_=>assert(Q:a<=100)by(vm_compute;discriminate)end;lia].
intros k Ek.
assert(Ek':k=ValWord(n2w 3))by(apply(YvM s _ node 0 _ _ Node);[rewrite(proj1 WORD_ADD_0);exact Tag|exact Ek]);subst k.
refine(QdYR.work_most _ _ _ _(QdYW.YNG _ _ _ _ _(YlXX+1600)_)_);[|match goal with|-?a+_<=_=>assert(Q:a<=100)by(vm_compute;discriminate)end;lia].
intros pay Epay.
assert(Vp:pay=ValWord(n2w 0)).
{ lazymatch type of Epay with eval ?st _=_=>eapply(YvM st(strlit "fr")fr 40(n2w 0)pay);[|exact Initial|exact Epay]end.
unfold Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;exact Fr. }
subst pay.
refine(QdYR.work_most _ _ _ _(QdYW.YNG _ _ _ _ _(YlXX+1400)_)_);[|match goal with|-?a+_<=_=>assert(Q:a<=100)by(vm_compute;discriminate)end;lia].
intros cbuf Ecbuf.
refine(QdYR.work_most _ _ _ _(QdYW.YNG _ _ _ _ _(YlXX+1200)_)_);[|match goal with|-?a+_<=_=>assert(Q:a<=100)by(vm_compute;discriminate)end;lia].
intros clen Eclen.
match goal with|-Qb4.Ybr ?st _ _=>set(entry:=st)end.
assert(Me:mapped entry)by exact M.
assert(Keys:Ya entry(strlit "node")node/\Ya entry(strlit "k")(n2w 3) /\Ya entry YvT(n2w 0)).
{ unfold entry,Ya,YvT;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;auto. }
destruct Keys as(Ne&Ke&Pe).
unfold finish_rest.
refine(QdYR.work_most entry _ _ _(QOB.flat_seq entry _ _(YlXW+10) (YlXM+YlXQ+YlXS+YlXW+1100)_ _)_);[apply piece;[exact Me|vm_compute;reflexivity]| |vm_compute;discriminate].
intros m0 Ext.
rewrite evaluate_eqn in Ext;cbn[Yu5 evaluate_body eval lookup_kvar]in Ext;rewrite Ke in Ext;change(evaluate(panLang.Skip,entry)=(None,m0))in Ext;rewrite evaluate_eqn in Ext;injection Ext as<-.
refine(QdYR.work_most entry _ _ _(QOB.flat_seq entry _ _(YlXW+10) (YlXM+YlXQ+1000+YlXS)_ _)_);[apply piece;[exact Me|vm_compute;reflexivity]| |vm_compute;discriminate].
intros mid Scan.
rewrite evaluate_eqn in Scan;cbn[Yu5 evaluate_body eval lookup_kvar]in Scan;rewrite Ke in Scan;change(evaluate(YIo,entry)=(None,mid))in Scan.
assert(Fe:forall i,eval entry(YiO i)=eval s(YiO i))by(intro;apply(YOA s entry node i Node Ne);reflexivity).
pose proof(YbKH entry mid frame node child tag len value vlen vf 0 Reads Table M Own Ne Pe(eq_trans(Fe 160)V)(eq_trans(Fe 168)L)First Scan)as Measured.
pose proof(YbKI entry mid(proj1 M)Scan)as Data.
pose proof(f_equal fst Data)as Mem;pose proof(f_equal snd Data)as G;change(memory mid=memory s)in Mem;change(globals mid=globals s)in G.
pose proof(evaluate_invariants _ _ _ _ Scan)as(D&_&BE&_).
assert(Nm:Ya mid(strlit "node")node)by(unfold Ya;rewrite(Ybf(strlit "node")YIo eq_refl entry mid None Scan Logic.I);exact Ne).
assert(Km:Ya mid(strlit "k")(n2w 3))by(unfold Ya;rewrite(Ybf(strlit "k")YIo eq_refl entry mid None Scan Logic.I);exact Ke).
assert(Fm:forall i,eval mid(YiO i)=eval s(YiO i))by(intro;apply(YOA s mid node _ Node Nm D);rewrite Mem;reflexivity).
assert(Fir:YoF mid value vlen vf)by(apply(Y1z s mid _ _ _ D BE);[rewrite Mem;reflexivity|exact First]).
assert(C:w2n(n2w count:word64)=count)by(rewrite w2n_n2w,N.mod_small;[reflexivity|unfold count;lia]).
pose proof(YI _ _ _ _ Scan M)as Mm.
refine(YlXT mid hp fp sp(n2w count) (YlXM+YlXQ+1000)Mm _ Ord Measured _ _);[unfold YaI;rewrite G;exact Ptrs|rewrite C;exact Small|].
intros e(Mc&Ar&Be&Keep&Bf&Of&Un&Wk)Room;rewrite C in Room.
set(hw:=YkD(n2w count))in*.
specialize(Wk st pad ltac:(rewrite G;exact StG)ltac:(rewrite G;exact Pg));rewrite C in Wk.
assert(Owned:holds frame(memory e)).
{ apply(holds_local frame(memory mid)(memory e));[intros a Live;apply Un;specialize(Outside a Live);lia|rewrite Mem;exact Own]. }
set(offset:=Y9D width hw).
assert(Layout:@YbJm F frame(w2n hp+(hw+count))st pad node hp offset).
{ apply(YbJu frame(w2n hp+(hw+count))st pad node hp hw child tag len);try assumption.
- lia.
- apply YbKC;change(w2n hp+hw+sz<=w2n hp+(hw+count));unfold count;lia. }
apply(YlXY e frame(w2n hp+(hw+count))st pad node hp offset child tag len Layout Reads Short Table Mc Ar Wk Owned); [apply Keep;[discriminate|discriminate|discriminate|exact Km]|apply Keep;[discriminate|discriminate|discriminate|exact Nm]|exact Bf|exact Of].
Qed.
End Branch.
End Qdm5.
Module Qdm6.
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
Import QN QT QU QaM QJ QbB Qaa QQ.
Import Parameters SourceSemantics.
Import Qad ProtectedGlobal.
Import Q7Z QWD Qa6 Qgn QfR Qar QtJ QbL QbY Qbb Qrl QQj QaO Qa7y Qa7x Q7T Qa7w Qa80 Qa81 Q7E.
Import alignment.
Import Qa86 QeZ QaP Qoa Q1e Qa8Y Qar Qa8Z Q7E Qa82 QU.
Import SourceSemantics.
Import Qa8c Qa8p.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem.
Import Qad QN QU.
Import panLang.
Import QQ QT QJ.
Import Ast.
Import lemmas.
Import alist.
Import extra.
Import option.
Import panSem panProps.
Import QN QT QU QaM QJ QbB Qaa QQ.
Import Parameters SourceSemantics.
Import Qad ProtectedGlobal.
Import Q7Z QWD Qa6 Qgn QfR Qar QtJ QbL QbY Qbb Qrl QQj QaO Qa7y Qa7x Q7T Qa7w Qa80 Qa81 Q7E.
Import alignment.
Import Qa86 Q7T Qqg QeZ QaP Qoa Q1e Qa8Y Qar Qa8Z Q7E Qa82 QU.
Import SourceSemantics.
Import Qa8c Qa8f Qa8v Qqg.
Import Qa8K Qa7w QdYd.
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
Import QN QT QU QaM QJ QbB Qaa QQ.
Import Parameters SourceSemantics.
Import Qad ProtectedGlobal.
Import Q7Z QWD Qa6 Qgn QfR Qar QtJ QbL QbY Qbb Qrl QQj QaO Qa7y Qa7x Q7T Qa7w Qa80 Qa81 Q7E.
Import alignment.
Import Qa86 QeZ QaP Qoa Q1e Qa8Y Qar Qa8Z Q7E Qa82 QU.
Import SourceSemantics.
Import Qa8c Qa8f Qa8K Qqg.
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
Import QN QT QU QaM QJ QbB Qaa QQ.
Import Parameters SourceSemantics.
Import Qad ProtectedGlobal.
Import Q7Z QWD Qa6 Qgn QfR Qar QtJ QbL QbY Qbb Qrl QQj QaO Qa7y Qa7x Q7T Qa7w Qa80 Qa81 Q7E.
Import alignment.
Import Qa86 QeZ QaP Qoa Q1e Qa8Y Qar Qa8Z Q7E Qa82 QU.
Import SourceSemantics.
Import Qa8c Qa8f.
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
Import QN QT QU QaM QJ QbB Qaa QQ.
Import Parameters SourceSemantics.
Import Qad ProtectedGlobal.
Import Q7Z QWD Qa6 Qgn QfR Qar QtJ QbL QbY Qbb Qrl QQj QaO Qa7y Qa7x Q7T Qa7w Qa80 Qa81 Q7E.
Import alignment.
Import Qa82 Qa86 Q7T.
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
Import QN QT QU QaM QJ QbB Qaa QQ.
Import Parameters SourceSemantics.
Import Qad ProtectedGlobal.
Import Q7Z QWD Qa6 Qgn QfR Qar QtJ QbL QbY Qbb Qrl QQj QaO Qa7y Qa7x Q7T Qa7w Qa80 Qa81 Q7E.
Import alignment.
Import Qa86 QeZ QaP Qoa Q1e Qa8Y Qar Qa8Z Q7E Qa82 QU.
Import SourceSemantics.
Import Qa8c Qa8f.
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
Import QN QT QU QaM QJ QbB Qaa QQ.
Import Parameters SourceSemantics.
Import Qad ProtectedGlobal.
Import Q7Z QWD Qa6 Qgn QfR Qar QtJ QbL QbY Qbb Qrl QQj QaO Qa7y Qa7x Q7T Qa7w Qa80 Qa81 Q7E.
Import alignment.
Import Qa86 QeZ QaP Qoa Q1e Qa8Y Qar Qa8Z Q7E Qa82 QU.
Import SourceSemantics.
Import Qa8c Qa8f.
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
Import QN QT QU QaM QJ QbB Qaa QQ.
Import Parameters SourceSemantics.
Import Qad ProtectedGlobal.
Import Q7Z QWD Qa6 Qgn QfR Qar QtJ QbL QbY Qbb Qrl QQj QaO Qa7y Qa7x Q7T Qa7w Qa80 Qa81 Q7E.
Import alignment.
Import Qa86 QeZ QaP Qoa Q1e Qa8Y Qar Qa8Z Q7E Qa82 QU.
Import SourceSemantics.
Import Qa8c Qa8f.
Import Base.
Import words.
Import finite_map.
Import list.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QU QQ QdX Qfb Qik Qga Qoe Qpi QsA QrO.
Import Lia List.
Import Base Classical.
Import words alignment.
Import lemmas.
Import extra.
Import asm.
Import SourceSemantics.
Import Qb4 QaR Qe7 QU Qaz QbZ QT QN QQ QdX QBz QDJ Qs1 QEB QsA Qpi QrO QBT Qvr.
Import Qs1 QdIj.
Import IRBackCapDecoderItems Qab QdIm.
Import Qad QaP Q78 Qzz QAn.
Import alist finite_map.
Import QdYP Qpi QrO Qbb QeZ.
Import Qaa Qad QbIV Qbb QAn Q78 QdYP QOB QQ QdYR QdYT Qau QdYU QbL.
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
Import QN QT QU QQ Qb4 Qaz.
Import List Lia Bool.
Import Qa8Y Qa82 Q1e Qad QdYW QdYV QOB QdYR QdYY Qdll.
Import Qa8Z Qa8Y.
Import Qdm2 Qdm3.
Import Qa8c Qa8f Qdm2 Qdm3 Qdm4.
Import Qa8K Qa81 Q7E Qa8p Qa82 Qa8v Qdm2 Qdm3 Qdm4 Qdm5.
Import ListNotations.
Open Scope N_scope.
Open Scope hol_string_scope.
Local Opaque evaluate Yi source_work.
  Definition YlXa:N:=Eval vm_compute in 2*YlXQ+fee 16000.
Definition YlXb:N:=Eval vm_compute in YlXa+YlXS+2*YlXW.
Definition YlXc:N:=Eval vm_compute in YlXb+3000.
Print YlXc.
Section Edge.
Context {F:Type}.
Local Abbreviation work:=(@Qb4.Ybr F).
Lemma YlXd:FLOOKUP Yi(strlit "rlp_encode_bytes")=Some([(strlit "dst",One);(strlit "src",One);(strlit "n",One)],(YND,One)).
Proof. vm_compute;reflexivity. Qed.
Lemma encoded(s:state 64 F)dest source size dst ptr len first b ls rt v z:mapped s ->eval s dest=Some(ValWord dst) ->eval s source=Some(ValWord ptr) ->eval s size=Some(ValWord len) ->YoF s ptr len first ->w2n dst+128<dimword 64 ->w2n len+9<dimword 64 ->QJ.entry_call s(strlit "rlp_encode_bytes") [dest;source;size]b ls rt ->evaluate(b,set_locals ls(dec_clock s))=(Some(panSem.Return v),z) ->YdV s z(w2n dst) (Ym1 len first).
Proof.
intros Map D P Nn First Room Size En Exec;destruct En as(vs&A&L&_).
cbn[extra.OPT_MMAP]in A;rewrite D,P,Nn in A;injection A as<-.
unfold lookup_code in L;rewrite(proj1 Map),YlXd in L;destruct(_&&_)%bool in L;[injection L as<- <- <-|discriminate L].
lazymatch type of Exec with evaluate(_,?st)=_=>set(entry:=st)in*end.
assert(Keys:Ya entry(strlit "dst")dst/\Ya entry(strlit "src")ptr/\Ya entry(strlit "n")len).
{ unfold entry,Ya;cbn[set_locals locals list.ZIP list.MAP List.map];rewrite !FLOOKUP_FUPDATE_LIST;repeat split;reflexivity. }
destruct Keys as(Dst&Src&Len).
assert(Obs:YbHd entry(strlit "src")len first).
{ unfold YbHd,YoF in*;destruct((n2w 0<+len)%w);[cbn[eval];rewrite Src|];exact First. }
exact(proj2(YbHm entry z dst len first _ Map Dst Len Obs Room Size Exec)).
Qed.
Lemma after_shape:YbHw=DecCall(strlit "w")One(strlit "rlp_encode_bytes")[YbHq;Var Local(strlit "cbuf");Var Local(strlit "clen")](Seq(YbHr(strlit "w"))(If(Cmp Equal(Var Local(strlit "k"))(panLang.Const(n2w 1)))YbHv YbKK)).
Proof. vm_compute;reflexivity. Qed.
Lemma YlXe(s u:state 64 F) :evaluate(YbHr(strlit "w"),s)=(None,u) ->memory u=memory s/\forall x,x<>strlit "off" ->FLOOKUP(locals u)x=FLOOKUP(locals s)x.
Proof.
intro E;destruct(YcZ _ _ _ _ E)as(v&_& ->);split;[reflexivity|].
intros x Nx;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide _)as[Bad|_];[exfalso;apply Nx;symmetry;exact Bad|reflexivity].
Qed.
Lemma YlXf(e:state 64 F)tag:tag<>3 ->tag<8 ->mapped e ->Ya e(strlit "k")(n2w tag) -> (tag=1 \/forall u,mapped u ->memaddrs u=memaddrs e ->(forall x,x<>strlit "off" ->x<>strlit "w" ->FLOOKUP(locals u)x=FLOOKUP(locals e)x) -> (forall b ls rt v z,QJ.entry_call e(strlit "rlp_encode_bytes") [YbHq;Var Local(strlit "cbuf");Var Local(strlit "clen")]b ls rt ->evaluate(b,set_locals ls(dec_clock e))=(Some(panSem.Return v),z) ->memory u=memory z ->work u YbKK(fee 14000))) ->work e choose YlXa.
Proof.
intros N3 Small M K Ext;destruct YlXR as(_&_&P3).
change choose with(If(Cmp NotEqual(Var Local(strlit "k"))(panLang.Const(n2w 3)))YbHw YbK0).
refine(QdYR.work_most e _ _ _(QdYV.flat_if e _ _ _(2*YlXQ+fee 15800)_ _)_);[|intros w G Z;exfalso|vm_compute;discriminate].
2:{ cbn[eval lookup_kvar]in G;rewrite K in G;cbn[ValWord asm.word_cmp]in G;injection G as G.
destruct(bool_decide((n2w tag:word 64)=n2w 3))eqn:B;[|subst w;apply(f_equal w2n)in Z;vm_compute in Z;discriminate Z].
apply bool_decide_spec in B;apply(f_equal w2n)in B;rewrite !w2n_n2w,!N.mod_small in B by(change(dimword 64)with 18446744073709551616;lia);contradiction. }
intros _ _ _;rewrite after_shape.
refine(QdYR.work_most e _ _ _(QOB.flat_bind e _ _ _ _ _ YlXQ(YlXQ+fee 15500)_ _)_);[| |vm_compute;discriminate].
{ intros b l r En;exact(QdYY.body_at _(QdYH.YlCT F)e _ _ b l r _ M P3 En). }
intros b l r v z En Run.
match goal with|-Qb4.Ybr ?st _ _=>set(c:=st)end.
assert(Mc:mapped c)by exact(YI _ _ _ _ Run M).
refine(QdYR.work_most c _ _ _(QOB.flat_seq c _ _ 100(YlXQ+fee 15000)_ _)_);[apply QdYX.YlDP;[exact Mc|vm_compute;reflexivity]| |vm_compute;discriminate].
intros u Adv;pose proof(YI _ _ _ _ Adv Mc)as Mu;destruct(YlXe _ _ Adv)as(Mem&Loc).
assert(Lu:forall x,x<>strlit "off" ->x<>strlit "w" ->FLOOKUP(locals u)x=FLOOKUP(locals e)x).
{ intros x N1 N2;rewrite(Loc x N1);unfold c;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide _)as[Bad|_];[exfalso;apply N2;symmetry;exact Bad|reflexivity]. }
assert(Ku:Ya u(strlit "k")(n2w tag))by(unfold Ya;rewrite Lu by discriminate;exact K).
refine(QdYR.work_most u _ _ _(QdYV.flat_if u _ _ _(YlXQ+fee 14500)_ _)_);[| |vm_compute;discriminate].
{ intros _ _ _;apply piece;[exact Mu|vm_compute;reflexivity]. }
intros w G Z;subst w;destruct Ext as[->|Ext].
{ exfalso;cbn[eval lookup_kvar]in G;rewrite Ku in G;cbn in G;discriminate G. }
refine(QdYR.work_most u _ _ _(Ext u Mu _ Lu b l r v z En Run Mem)_);[rewrite(proj2 Mu),(proj2 M);reflexivity|vm_compute;discriminate].
Qed.
Lemma YlXg(u:state 64 F)child tag len:mapped u ->eval u(YiO 48)=Some(ValWord child) ->(child<>n2w 0 ->memory u child=panSem.Word tag) ->(child<>n2w 0 ->tag<>n2w 0 ->memory u(child+n2w 16)%w=panSem.Word len) -> (child<>n2w 0 ->tag<>n2w 0 ->w2n len<=YlX9) ->work u YbKK(fee 14000).
Proof.
intros M Ch Tag Len Short;rewrite actual_extension_ref.
refine(QdYR.work_most u _ _ _(QOB.flat_bind u _ _ _ _ _(fee 13000)100 _ _)_);[| |vm_compute;discriminate].
- intros b l r En;pose proof En as(vs&Args&_).
cbn[extra.OPT_MMAP]in Args;rewrite Ch in Args;destruct(eval u YbHq)as[dst|]eqn:Dst;[|discriminate Args].
assert(A2:extra.OPT_MMAP(eval u)[YiO 48;YbHq]=Some[ValWord child;dst])by(cbn[extra.OPT_MMAP];rewrite Ch,Dst;reflexivity).
destruct(entered u(strlit "node_write_ref")_ b l r _ _ _ _(proj1 M)YlXO A2 En)as(-> & ->).
match goal with|-Qb4.Ybr ?st _ _=>set(callee:=st)end.
assert(Cc:Ya callee(strlit "child")child)by reflexivity.
refine(YlXK callee child(theWord(memory u child))M Cc(YbJd _)_).
intros c g n Hc Tg Ln Nz Tz;pose proof(eq_trans(eq_sym Cc)Hc)as Hd;injection Hd as<-;clear Hc.
change(memory u child=panSem.Word g)in Tg;rewrite(Tag Nz)in Tg;injection Tg as<-.
destruct(QdLC.loaded_word callee(strlit "child")child 16 _ Ln Cc)as(x&V&Lc);injection V as<-.
change(memory u(child+n2w 16)%w=panSem.Word n)in Lc;rewrite(Len Nz Tz)in Lc;injection Lc as<-;exact(Short Nz Tz).
- intros b l r v z En Run;apply QdYX.YlDP;[exact(YI _ _ _ _ Run M)|vm_compute;reflexivity].
Qed.
Theorem YlXh(s:state 64 F)frame fr node hp fp sp st pad compact clen cf child tag len:mapped s ->YaI s hp fp sp ->YbA hp fp sp ->holds frame(memory s) ->FLOOKUP(globals s)(strlit "keccak_st")=Some(ValWord st) ->FLOOKUP(globals s)(strlit "keccak_pad")=Some(ValWord pad) ->Ya s(strlit "node")node ->Ya s(strlit "fr")fr ->memory s node=panSem.Word(n2w 2) ->memory s(fr+n2w 40)%w=panSem.Word(n2w(Ym1 clen cf)) ->memory s(fr+n2w 24)%w=panSem.Word compact ->memory s(fr+n2w 32)%w=panSem.Word clen ->YoF s compact clen cf ->((n2w 0<+clen)%w=true ->w2n(byte_align compact)+8<=w2n hp) ->eval s(YiO 48)=Some(ValWord child) -> (forall m,holds frame m ->m(node+n2w 48)%w=memory s(node+n2w 48)%w/\m child=panSem.Word tag/\m(child+n2w 16)%w=panSem.Word len) ->Y2c frame hp ->aligned 3 st ->aligned 3 pad ->w2n st+200<=dimword 64 ->w2n pad+136<=dimword 64 ->YiA(cells frame)(YnO(w2n st)200) ->YiA(cells frame)(YnO(w2n pad)136) -> (YS8 child tag len ->ordinaryDomain(child+n2w 16)%w/\w2n len+136<dimword 64/\~cells frame(child+n2w 24)%w) ->let count:=Ym1 clen cf+w2n(YYU child tag len)in count+9<dimword 64 ->w2n clen+9<dimword 64 -> ~cells frame(node+n2w 8)%w ->~cells frame(node+n2w 16)%w ->(child<>n2w 0 ->tag<>n2w 0 ->w2n len<=YlX9) ->work s finish_code YlXc.
Proof.
intros M P Ord Own StG Pg Node Fr Tag Initial Compact Length First Low Ptr Sources Out As Ap Rs Rpad St Pad Digest count Small CS C8 C16 Short.
rewrite YlXV.
refine(QdYR.work_most _ _(YlXb+2000)_ _ _);[|vm_compute;discriminate].
refine(QdYR.work_most _ _ _ _(QdYW.YNG _ _ _ _ _(YlXb+1800)_)_);[|match goal with|-?a+_<=_=>assert(Q:a<=100)by(vm_compute;discriminate)end;lia].
intros k Ek.
assert(Ek':k=ValWord(n2w 2))by(apply(YvM s _ node 0 _ _ Node);[rewrite(proj1 WORD_ADD_0);exact Tag|exact Ek]);subst k.
refine(QdYR.work_most _ _ _ _(QdYW.YNG _ _ _ _ _(YlXb+1600)_)_);[|match goal with|-?a+_<=_=>assert(Q:a<=100)by(vm_compute;discriminate)end;lia].
intros pay Epay.
assert(Vpay:pay=ValWord(n2w(Ym1 clen cf))).
{ lazymatch type of Epay with eval ?st _=_=>eapply(YvM st(strlit "fr")fr 40(n2w(Ym1 clen cf))pay);[|exact Initial|exact Epay]end.
unfold Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;exact Fr. }
subst pay.
refine(QdYR.work_most _ _ _ _(QdYW.YNG _ _ _ _ _(YlXb+1400)_)_);[|match goal with|-?a+_<=_=>assert(Q:a<=100)by(vm_compute;discriminate)end;lia].
intros cbuf Ecbuf.
assert(Vcbuf:cbuf=ValWord compact).
{ lazymatch type of Ecbuf with eval ?st _=_=>eapply(YvM st(strlit "fr")fr 24 compact cbuf);[|exact Compact|exact Ecbuf]end.
unfold Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;exact Fr. }
subst cbuf.
refine(QdYR.work_most _ _ _ _(QdYW.YNG _ _ _ _ _(YlXb+1200)_)_);[|match goal with|-?a+_<=_=>assert(Q:a<=100)by(vm_compute;discriminate)end;lia].
intros clv Eclv.
assert(Vclv:clv=ValWord clen).
{ lazymatch type of Eclv with eval ?st _=_=>eapply(YvM st(strlit "fr")fr 32 clen clv);[|exact Length|exact Eclv]end.
unfold Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;exact Fr. }
subst clv.
match goal with|-Qb4.Ybr ?st _ _=>set(entry:=st)end.
assert(Me:mapped entry)by exact M.
assert(Keys:Ya entry(strlit "node")node/\Ya entry(strlit "k")(n2w 2) /\Ya entry(strlit "payload")(n2w(Ym1 clen cf)) /\ Ya entry(strlit "cbuf")compact/\Ya entry(strlit "clen")clen).
{ unfold entry,Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;auto 8. }
destruct Keys as(Ne&K&Pa&Co&Cl).
unfold finish_rest.
refine(QdYR.work_most _ _ _ _(QOB.flat_seq _ _ _(YlXW+10) (YlXa+YlXS+YlXW+1100)_ _)_);[apply piece;[assumption|vm_compute;reflexivity]| |vm_compute;discriminate].
intros mid Ext.
rewrite evaluate_eqn in Ext;cbn[Yu5 evaluate_body eval lookup_kvar]in Ext;rewrite K in Ext;change(evaluate(YHU,entry)=(None,mid))in Ext.
assert(Fe:eval entry(YiO 48)=eval s(YiO 48))by(apply(YOA s entry node 48 Node Ne);reflexivity).
destruct(YbKS entry mid(Ym1 clen cf)child(proj1 M)Pa(eq_trans Fe Ptr)Ext)as(Measured&Data).
destruct(Sources _ Own)as(_&Tg&Le0).
assert(W:Y0s entry child=YYU child tag len)by(unfold Y0s,YbJc,child_length;change(memory entry)with(memory s);rewrite Tg,Le0;reflexivity).
rewrite W in Measured.
pose proof(f_equal fst Data)as Mem;pose proof(f_equal snd Data)as G;change(memory mid=memory s)in Mem;change(globals mid=globals s)in G.
pose proof(evaluate_invariants _ _ _ _ Ext)as(D0&_&BE&_).
assert(Keep:forall key w,Ya entry key w ->framed key YHU=true ->Ya mid key w).
{ intros key word Prev Check;unfold Ya;rewrite(Ybf key YHU Check _ _ _ Ext Logic.I);exact Prev. }
assert(Km:Ya mid(strlit "k")(n2w 2))by(exact(Keep _ _ K eq_refl)).
assert(Nm:Ya mid(strlit "node")node)by(exact(Keep _ _ Ne eq_refl)).
pose proof(YI _ _ _ _ Ext M)as Mm.
refine(QdYR.work_most _ _ _ _(QOB.flat_seq _ _ _(YlXW+10) (YlXa+YlXS)_ _)_);[apply piece;[assumption|vm_compute;reflexivity]| |vm_compute;discriminate].
intros after Skip.
rewrite evaluate_eqn in Skip;cbn[Yu5 evaluate_body eval lookup_kvar]in Skip;rewrite Km in Skip;change(evaluate(panLang.Skip,mid)=(None,after))in Skip;rewrite evaluate_eqn in Skip;injection Skip as<-.
assert(C:w2n(n2w count:word64)=count)by(rewrite w2n_n2w,N.mod_small;[reflexivity|lia]).
refine(YlXT mid hp fp sp(n2w count)YlXa Mm _ Ord Measured _ _);[unfold YaI;rewrite G;exact P|rewrite C;exact Small|].
intros e(Mc&Ar&Be&Keep' &Bf&Of&Un&_)Room;rewrite C in Room.
set(hw:=YkD(n2w count))in*.
assert(Stay:forall x w,x<>strlit "hl" ->x<>strlit "buf" ->x<>strlit "off" ->Ya entry x w ->framed x YHU=true ->Ya e x w).
{ intros x w N1 N2 N3 H Q;apply Keep';[exact N1|exact N2|exact N3|exact(Keep x w H Q)]. }
assert(Cp:Ya e(strlit "cbuf")compact)by(apply Stay;[discriminate|discriminate|discriminate|exact Co|reflexivity]).
assert(Lp:Ya e(strlit "clen")clen)by(apply Stay;[discriminate|discriminate|discriminate|exact Cl|reflexivity]).
assert(Np:Ya e(strlit "node")node)by(apply Stay;[discriminate|discriminate|discriminate|exact Ne|reflexivity]).
assert(Kp:Ya e(strlit "k")(n2w 2))by(apply Stay;[discriminate|discriminate|discriminate|exact K|reflexivity]).
assert(Owned:holds frame(memory e)).
{ apply(holds_local frame(memory mid)(memory e));[intros a Live;apply Un;specialize(Out a Live);lia|rewrite Mem;exact Own]. }
assert(De:memaddrs e=memaddrs s)by(rewrite(proj2 Mc),(proj2 M);reflexivity).
assert(Fir:YoF e compact clen cf).
{ destruct((n2w 0<+clen)%w)eqn:Pos;[|unfold YoF in*;rewrite Pos in*;exact First].
apply(Y1z s e _ _ _ De(eq_trans Be BE));[rewrite Un by(left;apply Low;reflexivity);rewrite Mem;reflexivity|exact First]. }
assert(Cur:eval e YbHq=Some(ValWord(hp+n2w hw)%w))by exact(YbHt e hp hw Bf Of).
assert(Lim:w2n hp+hw+128<dimword 64).
{ assert(Hb:hw<=9)by(unfold hw;pose proof(YbHa(n2w count));lia).
assert(w2n hp<=w2n Yy)by lia;change(w2n Yy)with 2952790016 in*;change(dimword 64)with 18446744073709551616;lia. }
assert(KAt:w2n(hp+n2w hw)%w=w2n hp+hw)by(apply Yo;lia).
apply(YlXf e 2);[discriminate|reflexivity|exact Mc|exact Kp|right].
intros u Mu Du Lu b l r v z En Run Mz.
pose proof(encoded e YbHq(Var Local(strlit "cbuf")) (Var Local(strlit "clen")) (hp+n2w hw)%w compact clen cf b l r v z Mc Cur Cp Lp Fir ltac:(rewrite KAt;lia)CS En Run)as Un2;rewrite KAt in Un2.
assert(Kept:holds frame(memory u)).
{ apply(holds_local frame(memory e)(memory u));[intros a Live;rewrite Mz;apply Un2;specialize(Out a Live);unfold count in*;lia|exact Owned]. }
destruct(Sources _ Kept)as(ChildEq&Tg2&Ln2).
assert(Nu:Ya u(strlit "node")node)by(unfold Ya;rewrite Lu by discriminate;exact Np).
apply(YlXg u child tag len Mu);[|intros _;exact Tg2|intros _ _;exact Ln2|exact Short].
rewrite(YOA s u node 48 Node Nu ltac:(rewrite Du;exact De)ChildEq);exact Ptr.
Qed.
Theorem YlXi(s:state 64 F)fr node hp payload compact clen cf value vlen vf:mapped s ->FLOOKUP(globals s)(strlit "heap_ptr")=Some(ValWord hp) ->w2n hp<=w2n Yy ->Ya s(strlit "node")node ->Ya s(strlit "fr")fr ->memory s node=panSem.Word(n2w 1) ->memory s(fr+n2w 40)%w=panSem.Word payload ->memory s(fr+n2w 24)%w=panSem.Word compact ->memory s(fr+n2w 32)%w=panSem.Word clen ->YoF s compact clen cf ->YoF s value vlen vf ->eval s(YiO 48)=Some(ValWord value) ->eval s(YiO 56)=Some(ValWord vlen) -> (forall a,YbI3 node compact value clen vlen a ->w2n a+8<=w2n hp) ->w2n node+24<=w2n hp ->w2n clen+9<dimword 64 ->w2n vlen+9<dimword 64 ->w2n payload+9<dimword 64 ->w2n payload=Ym1 clen cf+Ym1 vlen vf ->YZ s ->work s finish_code YlXc.
Proof.
intros M Hp Fit Node Fr Tag Payload Compact Length CF VF Ptr Size Sep Before CS VS PS Sum Ar.
rewrite YlXV.
refine(QdYR.work_most _ _(YlXb+2000)_ _ _);[|vm_compute;discriminate].
refine(QdYR.work_most _ _ _ _(QdYW.YNG _ _ _ _ _(YlXb+1800)_)_);[|match goal with|-?a+_<=_=>assert(Q:a<=100)by(vm_compute;discriminate)end;lia].
intros k Ek.
assert(Ek':k=ValWord(n2w 1))by(apply(YvM s _ node 0 _ _ Node);[rewrite(proj1 WORD_ADD_0);exact Tag|exact Ek]);subst k.
refine(QdYR.work_most _ _ _ _(QdYW.YNG _ _ _ _ _(YlXb+1600)_)_);[|match goal with|-?a+_<=_=>assert(Q:a<=100)by(vm_compute;discriminate)end;lia].
intros pay Epay.
assert(Vpay:pay=ValWord payload).
{ lazymatch type of Epay with eval ?st _=_=>eapply(YvM st(strlit "fr")fr 40 payload pay);[|exact Payload|exact Epay]end.
unfold Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;exact Fr. }
subst pay.
refine(QdYR.work_most _ _ _ _(QdYW.YNG _ _ _ _ _(YlXb+1400)_)_);[|match goal with|-?a+_<=_=>assert(Q:a<=100)by(vm_compute;discriminate)end;lia].
intros cbuf Ecbuf.
assert(Vcbuf:cbuf=ValWord compact).
{ lazymatch type of Ecbuf with eval ?st _=_=>eapply(YvM st(strlit "fr")fr 24 compact cbuf);[|exact Compact|exact Ecbuf]end.
unfold Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;exact Fr. }
subst cbuf.
refine(QdYR.work_most _ _ _ _(QdYW.YNG _ _ _ _ _(YlXb+1200)_)_);[|match goal with|-?a+_<=_=>assert(Q:a<=100)by(vm_compute;discriminate)end;lia].
intros clv Eclv.
assert(Vclv:clv=ValWord clen).
{ lazymatch type of Eclv with eval ?st _=_=>eapply(YvM st(strlit "fr")fr 32 clen clv);[|exact Length|exact Eclv]end.
unfold Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;exact Fr. }
subst clv.
match goal with|-Qb4.Ybr ?st _ _=>set(entry:=st)end.
assert(Me:mapped entry)by exact M.
assert(Keys:Ya entry(strlit "node")node/\Ya entry(strlit "k")(n2w 1) /\Ya entry(strlit "payload")payload/\ Ya entry(strlit "cbuf")compact/\Ya entry(strlit "clen")clen).
{ unfold entry,Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;auto 8. }
destruct Keys as(Ne&K&Pa&Co&Cl).
unfold finish_rest.
refine(QdYR.work_most _ _ _ _(QOB.flat_seq _ _ _(YlXW+10) (YlXa+YlXS+YlXW+1100)_ _)_);[apply piece;[assumption|vm_compute;reflexivity]| |vm_compute;discriminate].
intros mid Ext.
pose proof(YbIP _ _ _ _(or_introl eq_refl)K Ext)as ->.
refine(QdYR.work_most _ _ _ _(QOB.flat_seq _ _ _(YlXW+10) (YlXa+YlXS)_ _)_);[apply piece;[assumption|vm_compute;reflexivity]| |vm_compute;discriminate].
intros mid Branch.
pose proof(YbIP _ _ _ _(or_intror eq_refl)K Branch)as ->.
destruct Ar as(h0&fp&sp&P&Ord).
refine(YlXT entry h0 fp sp payload YlXa Me P Ord Pa PS _).
intros e(Mc&_&_&Keep&_)_;apply(YlXf e 1);[discriminate|reflexivity|exact Mc|apply Keep;[discriminate|discriminate|discriminate|exact K]|left;reflexivity].
Qed.
End Edge.
End Qdm6.
Module Qdm7.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem.
Import QN QU.
Open Scope N_scope.
Import panLang.
Import QQ QT QlK QJ.
Local Opaque evaluate.
Import Ast.
Import lemmas.
Import alist.
Import panProps.
Import asm.
Import Qao Qbb QlK Qa6 Qgb.
Import Parameters.
Local Opaque Yi.
Local Opaque Yi.
Import ProtectedGlobal.
Import Qaex.
Local Lemma normal_sequence {F} a b(s u t:state 64 F):evaluate(a,s)=(None,u) ->evaluate(b,u)=(None,t) ->evaluate(Seq a b,s)=(None,t).
Proof. intros H B;rewrite evaluate_eqn;cbn[evaluate_body];rewrite fix_clock_evaluate,H;exact B. Qed.
Import QJ QrC QQ QaSR Qar QG QaSi QaT0 Qzz Qan.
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
Import QN QT QU QQ Qbb QaIk QaSj Qcr Qar QJ QaSi Qan.
Import Parameters.
Import QaT1 Qzz QcC QaW QrC QaT0 QlG QJ QG QeL QaTW Qdm1 Qael Qaev Qaew Qdm0.
Local Example first_checks:Ywp gLT gTop/\Ywp gTop gR3/\Ywp gR3 gR2/\Ywp gR2 gR1/\Ywp gR1 gR0/\ Ywp gR0 gFr/\Ywp gFr gMk/\forallb(Yrn mL(fun _=>false))(functions guestAst)=true.
Proof. vm_compute;repeat split;reflexivity. Qed.
Local Example first_sites:YeM gLT QG.entry_call=[YDU] /\YeM gTop QG.entry_call=[YdK4] /\ YeM gR3 QG.entry_call=[rb3] /\YeM gR2 QG.entry_call=[rb2] /\YeM gR1 QG.entry_call=[rb1] /\ YeM gR0 QG.entry_call=[YbHJ] /\YeM gFr QG.entry_call=[fr_dec] /\YeM gMk QG.entry_call=[FB] /\ YeM sBad QG.entry_call=[].
Proof. vm_compute;repeat split;reflexivity. Qed.
Local Example back_checks2:Ywp mW mS/\Ywp mS mF/\Ywp mF mCh/\Ywp mCh mK/\Ywp mK mR/\Ywp mR mL.
Proof. vm_compute;repeat split;reflexivity. Qed.
Local Example site_checks2:YeM mS QG.entry_call=[scan_seq] /\YeM mF QG.entry_call=[YdOA] /\ YeM mCh QG.entry_call=[YdO9] /\YeM mK QG.entry_call=[k_dec] /\ YeM mR QG.entry_call=[YhA] /\YeM mL QG.entry_call=[YRk].
Proof. vm_compute;repeat split;reflexivity. Qed.
  Definition typed_fill_entry {F}(e:state 64 F):=exists h node,mapped e/\YZ e/\Ya e(strlit "node")node/\ typed_encoding_root e h node/\Yb6 e Yc1 Yc0 YG.
    Definition typed_root_entry {F}(e:state 64 F):=exists h node,Ya e(strlit "node")node/\typed_encoding_root e h node.
End Qdm7.
Module Qdm8.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem.
Import QN QU.
Import panLang.
Import Qbr QQ QT QlK Qph QJ QmP.
Import Ast.
Import lemmas.
Import alist.
Import panProps.
Import QgE.
Import asm.
Import Qaf QaM.
Import Parameters.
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
Import QN QT QU Qbb QaIk Qa8O.
Import QaSw QaTR QaTM QaTB QQc QaSn Qa7s Qr9 QnU Qar QgE Qf8 Qa8K Qzz QcV QQ Qdlo Qdlx Qdlw Qdln.
Import ProtectedGlobal Qo4.
Import Qa8L QlK QJ Qaev.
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
Import QN QT QU QaM QJ QQ Qbr.
Import Parameters SourceSemantics.
Import ProtectedGlobal Qbr.
Import Q7Z QWD Qa6 Qgn QfR Qar QtJ QbL QbY Qbb Qrl.
Import alignment.
Import QaP Qoa Q1e Qo4 Qar Qa82 QU.
Import SourceSemantics.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem.
Import QN QU.
Import panLang.
Import Qbr QQ QT QlK Qph QJ QmP.
Import Ast.
Import lemmas.
Import alist.
Import extra.
Import option.
Import panSem panProps.
Import QN QT QU QaM QJ QQ Qbr.
Import Parameters SourceSemantics.
Import ProtectedGlobal Qbr.
Import Q7Z QWD Qa6 Qgn QfR Qar QtJ QbL QbY Qbb Qrl.
Import alignment.
Import QaP Qoa Q1e Qo4 Qar Qa82 QU.
Import SourceSemantics.
Import Qa8g QnU Qf8.
Import Qa8K Qa8M Qa8x Qa90 Qa8L QdYd.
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
Import QN QT QU QaM QJ QQ Qbr.
Import Parameters SourceSemantics.
Import ProtectedGlobal Qbr.
Import Q7Z QWD Qa6 Qgn QfR Qar QtJ QbL QbY Qbb Qrl.
Import alignment.
Import QaP Qoa Q1e Qo4 Qar Qa82 QU.
Import SourceSemantics.
Import Qa8K.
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
Import QN QT QU QaM QJ QQ Qbr.
Import Parameters SourceSemantics.
Import ProtectedGlobal Qbr.
Import Q7Z QWD Qa6 Qgn QfR Qar QtJ QbL QbY Qbb Qrl.
Import alignment.
Import QaP Qoa Q1e Qo4 Qar Qa82 QU.
Import SourceSemantics.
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
Import QN QT QU QaM QJ QQ Qbr.
Import Parameters SourceSemantics.
Import ProtectedGlobal Qbr.
Import Q7Z QWD Qa6 Qgn QfR Qar QtJ QbL QbY Qbb Qrl.
Import alignment.
Import Qa82.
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
Import QN QT QU QaM QJ QQ Qbr.
Import Parameters SourceSemantics.
Import ProtectedGlobal Qbr.
Import Q7Z QWD Qa6 Qgn QfR Qar QtJ QbL QbY Qbb Qrl.
Import alignment.
Import QaP Qoa Q1e Qo4 Qar Qa82 QU.
Import SourceSemantics.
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
Import QN QT QU QaM QJ QQ Qbr.
Import Parameters SourceSemantics.
Import ProtectedGlobal Qbr.
Import Q7Z QWD Qa6 Qgn QfR Qar QtJ QbL QbY Qbb Qrl.
Import alignment.
Import QaP Qoa Q1e Qo4 Qar Qa82 QU.
Import SourceSemantics.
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
Import QN QT QU QaM QJ QQ Qbr.
Import Parameters SourceSemantics.
Import ProtectedGlobal Qbr.
Import Q7Z QWD Qa6 Qgn QfR Qar QtJ QbL QbY Qbb Qrl.
Import alignment.
Import QaP Qoa Q1e Qo4 Qar Qa82 QU.
Import SourceSemantics.
Import Base.
Import words.
Import finite_map.
Import list.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QU QQ QdX Qfb Qik Qga Qoe Qpi QsA QrO.
Import Lia List.
Import Base Classical.
Import words alignment.
Import lemmas.
Import extra.
Import asm.
Import SourceSemantics.
Import Qb4 QaR Qe7 QU Qaz QbZ QT QN QQ QdX QBz QDJ Qs1 QEB QsA Qpi QrO QBT Qvr.
Import Qs1 QdIj.
Import IRBackCapDecoderItems Qab QdIm.
Import QaP Q78 Qzz QAn.
Import alist finite_map.
Import QdYP Qpi QrO Qbb.
Import QbIV Qbb QAn Q78 QdYP QOB QQ QdYR QdYT Qau QdYU QbL.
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
Import QN QT QU QQ Qb4 Qaz.
Import List Lia Bool.
Import Qa82 Q1e QdYW QdYV QOB QdYR QdYY Qdll.
Import Qdm2 Qdm3.
Import Qdm2 Qdm3 Qdm4.
Import Qa8K Qa82 Qdm2 Qdm3 Qdm4 Qdm5.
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
Import QN QT QU QaM QJ QQ Qbr.
Import Parameters SourceSemantics.
Import ProtectedGlobal Qbr.
Import Q7Z QWD Qa6 Qgn QfR Qar QtJ QbL QbY Qbb Qrl.
Import alignment.
Import QaP Qoa Q1e Qo4 Qar Qa82 QU.
Import SourceSemantics.
Import Qa8g Qa8M Qa8L QnU Qf8.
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
Import QN QT QU QaM QJ QQ Qbr.
Import Parameters SourceSemantics.
Import ProtectedGlobal Qbr.
Import Q7Z QWD Qa6 Qgn QfR Qar QtJ QbL QbY Qbb Qrl.
Import alignment.
Import QaP Qoa Q1e Qo4 Qar Qa82 QU.
Import SourceSemantics.
Import Qa8g Qa8M Qa8L QnU Qf8.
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
Import QN QT QU QaM QJ QQ Qbr.
Import Parameters SourceSemantics.
Import ProtectedGlobal Qbr.
Import Q7Z QWD Qa6 Qgn QfR Qar QtJ QbL QbY Qbb Qrl.
Import alignment.
Import Qa82 Qa8K Qa8L QnU Qf8 Qzz QQc QqZ Qo4 Qa90 Qa8x Qa8M Qr9 Qph QlK Qa7s Qdll Qdln Qdlw Qdm0 Qdm2 Qdm3 Qdm4 Qdm5 Qdm6.
Import ListNotations.
Open Scope N_scope.
Open Scope hol_string_scope.
Local Opaque evaluate Yi source_work.
  Definition YlXj(m:Yxn) (node:word 64):Prop:= (m node=panSem.Word(n2w 2) ->theWord(m(node+n2w 48)%w)<>n2w 0 ->w2n(theWord(m(theWord(m(node+n2w 48)%w)+n2w 16)%w))<=Qdll.YlX9) /\ (m node=panSem.Word(n2w 3) ->forall i,i<16 ->YkY m node i<>n2w 0 ->w2n(theWord(m(YkY m node i+n2w 16)%w))<=Qdll.YlX9).
Lemma YlXk {F}(s:state 64 F)h hp live kinds node:Ydq s h hp live kinds ->indexed_node_data s h live kinds ->live node ->YlXj(memory s)node.
Proof.
intros(out&dst&sec&_&_&_&_&_&_&_&_&_&Graph&_)(_&Cache&_)In.
destruct(Graph node In)as(Tag&Edges).
split.
- intros Two Nz;rewrite Two in Tag;destruct(kinds node);try(apply(f_equal w2n)in Tag;vm_compute in Tag;discriminate Tag).
cbn[YDL]in Edges;destruct Edges as[Zero|Live];[contradiction|exact(proj2(proj2(Cache _ Live)))].
- intros Three i Lt Nz;rewrite Three in Tag;destruct(kinds node);try(apply(f_equal w2n)in Tag;vm_compute in Tag;discriminate Tag).
cbn[YDL]in Edges;destruct(Edges i Lt)as[Zero|Live];[contradiction|exact(proj2(proj2(Cache _ Live)))].
Qed.
Theorem YlXl {F}(w u:state 64 F)h live kinds vnd vk:loop_inv w h live kinds ->eval(dec_clock w)YdOm=Some vnd ->eval(set_var(strlit "nd")vnd(dec_clock w))k_read=Some vk ->evaluate(Yrf,pre_scan(dec_clock w)vnd vk)=(None,u) ->forall sp fr rest,Ykm u sp(fr::rest) ->exists node,Ya u(strlit "nd")node/\YJT u fr node/\YlXj(memory u)node.
Proof.
intros(M&Ar&Lay&sp0&frames0&hp&Pk&Pool&Typed&Frames)En Ek Scan sp fr rest Pu.
destruct frames0 as[|fr0 rest0].
{ exfalso;pose proof Pk as(_&_&Top&_);cbn[Yz0]in Top.
pose proof Pu as(_&_&Tu&Lu);cbn[Yz0]in Tu;destruct Lu as(_&Nz&_).
assert(Keep:FLOOKUP(locals u)Ybx=FLOOKUP(locals(pre_scan(dec_clock w)vnd vk))Ybx)by exact(YeN Ybx(Yrf,_)ltac:(vm_compute;reflexivity)None u Scan(or_introl eq_refl)).
unfold Ya in Top,Tu;rewrite Tu in Keep;unfold pre_scan,Ybx in Keep;cbn[set_var set_locals locals]in Keep.
rewrite !FLOOKUP_UPDATE in Keep;cbn in Keep;change(FLOOKUP(locals w)(strlit "top")=Some(ValWord(n2w 0)))in Top;rewrite Top in Keep.
injection Keep as Eq;exact(Nz Eq). }
destruct Frames as((LowFr&Room&n&i&Inn&Bi&Ncell&Cur&Data) &Wait).
pose proof Pool as(_&_&_&Hp&_&_&_&_&_&_&_&_&Graph&_).
pose proof Pk as(G&Low&Top&Links);cbn[Yz0]in Top.
assert(Top0:Ya(dec_clock w)Ybx fr0)by exact Top.
pose proof(YvM _ _ fr0 8 n vnd Top0 Ncell En)as ->.
pose proof(proj1(Graph n Inn))as Tg;destruct(memory w n)as[tag]eqn:N;change(tag=YmN(kinds n))in Tg;subst tag.
assert(Ndw:Ya(set_var(strlit "nd")(ValWord n)(dec_clock w))(strlit "nd")n)by(unfold Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity).
assert(Kv:vk=ValWord(YmN(kinds n)))by(apply(YvM _ _ n 0 _ _ Ndw);[rewrite(proj1 WORD_ADD_0);exact N|exact Ek]).
subst vk;set(en:=pre_scan(dec_clock w)(ValWord n)(ValWord(YmN(kinds n))))in Scan.
assert(K:Ya en Ybx fr0/\Ya en(strlit "nd")n/\Ya en(strlit "k")(YmN(kinds n)) /\Ya en(strlit "found")(n2w 0)).
{ unfold en,pre_scan,Ybx,Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;auto. }
destruct K as(T&Nd&Kind&Zero).
assert(Me:mapped en)by exact M.
assert(Pack:Ykm en sp0(fr0::rest0))by(exact(conj G(conj Low(conj T Links)))).
destruct Ar as(hp' &fp&sp' & (H' &Fp&Sp') &Ord).
rewrite Hp in H';injection H' as<-;rewrite G in Sp';injection Sp' as<-.
pose proof Ord as(_&Cap&_&_&_&Al&_).
destruct(scan_indexed_frame en u h hp sp0 live kinds fr0 rest0 n i Me Pack Pool Typed Al Cap Inn Nd Kind Zero Ncell Cur Bi Data Scan)as(Du&_).
destruct(scan_indexed_pool en u h hp sp0 live kinds fr0 rest0 Me Pack Pool Typed Al Cap Scan)as(Su&Pu' &Tu&_).
destruct(YcfI en u hp fp sp0 fr0 rest0 live kinds Me(conj Hp(conj Fp G))Ord Pack Lay Wait Scan)as(Au&Lu&_&_).
pose proof Pu as(_&_&Tf&_);pose proof Su as(_&_&Tf0&_);cbn[Yz0]in Tf,Tf0.
assert(fr=fr0)as ->by(unfold Ya in Tf,Tf0;rewrite Tf in Tf0;injection Tf0 as ->;reflexivity).
assert(Mu:mapped u)by exact(YI _ _ _ _ Scan Me).
exists n;split.
- unfold Ya;rewrite(YeN(strlit "nd")(Yrf,en)ltac:(vm_compute;reflexivity)None u Scan(or_introl eq_refl));exact Nd.
- split;[exact(resume_indexed_frame u h hp fp sp0 fr0 n live kinds Mu Au Ord Pu' Tu Inn Lu Du)|exact(YlXk u h hp live kinds n Pu' Tu Inn)].
Qed.
Definition call_fee:N:=Eval vm_compute in YlXc+100.
Lemma finish_known:FLOOKUP Yi(strlit "_node_rlp_finish")=Some([(strlit "fr",One);(strlit "node",One)],(finish_code,One)).
Proof. vm_compute;reflexivity. Qed.
Lemma YlXm:YyK=panLang.Call(Some(None,None))(strlit "_node_rlp_finish")[Var Local(strlit "top");Var Local(strlit "nd")].
Proof. vm_compute;reflexivity. Qed.
Section Row.
Context {F:Type}.
Local Abbreviation work:=(@Qb4.Ybr F).
Lemma YlXn(s:state 64 F)fr node:mapped s ->Ya s Ybx fr ->Ya s(strlit "nd")node ->YbKd s fr node ->YlXj(memory s)node ->work s YyK call_fee.
Proof.
intros Map Top Nd(hp&fp&scratch&st&pad&child&tag&len&value&vlen&vf&P&Ord&StG&Pg&Tag&Initial&Small&Ptr&Len&Pm&Lm&First&Below&Size&C8&C16&Table&Reads&As&Ap&Rs&Rp&St&Pad&Hash) (_&Short).
rewrite YlXm;refine(QdYR.work_most s _ _ _(QOB.flat_call s _ _ _ YlXc(or_intror eq_refl)_)_);[|vm_compute;discriminate].
intros b l r En.
assert(Args:extra.OPT_MMAP(eval s)[Var Local(strlit "top");Var Local(strlit "nd")]=Some[ValWord fr;ValWord node]).
{ unfold Ya,Ybx in Top;unfold Ya in Nd;cbn[extra.OPT_MMAP eval lookup_kvar];rewrite Top,Nd;reflexivity. }
destruct(entered s(strlit "_node_rlp_finish")_ b l r _ _ _ _(proj1 Map)finish_known Args En)as(-> & ->).
match goal with|-Qb4.Ybr ?st _ _=>set(entry:=st)end.
assert(Keys:Ya entry(strlit "fr")fr/\Ya entry(strlit "node")node)by(split;reflexivity).
assert(Field:forall i w,memory s(node+n2w i)%w=panSem.Word w ->memaddrs s(node+n2w i)%w ->eval entry(YiO i)=Some(ValWord w)).
{ intros i w Cell Dom;unfold YiO;cbn[eval];rewrite(Ybg entry _ _ _(proj2 Keys)).
cbn[ValWord mem_load mem_load_f];change(memaddrs entry)with(memaddrs s);change(memory entry)with(memory s);destruct(classical_dec _)as[Yes|No];[rewrite Cell;reflexivity|contradiction]. }
set(frame:=YbK5(memory s)node child tag value vlen).
refine(QdYR.work_most entry _ _ _(YlXZ entry frame fr node hp fp scratch st pad child tag len value vlen vf Map P Ord StG Pg(proj2 Keys)(proj1 Keys)Tag Initial Small(Field 160 value Ptr Pm)(Field 168 vlen Len Lm)First ltac:(intros m H a Source;apply H;right;left;exact Source) (YbK7 _ _ _ _ _ _ _ Below)ltac:(intros a _;reflexivity)Size C8 C16 Table(YbK6 _ _ _ _ _ _ _ Reads)As Ap Rs Rp St Pad Hash _)_);[|vm_compute;discriminate].
intros i Lt Nz Tz;destruct(Reads i Lt)as(Slot&Sub);destruct(Sub Nz)as(_&Sub2);pose proof(Short Tag i Lt)as X;unfold YkY in X;rewrite Slot in X;cbn[theWord]in X;specialize(X Nz);rewrite(Sub2 Tz)in X;exact X.
Qed.
Lemma YlXo(s:state 64 F)fr node:mapped s ->Ya s Ybx fr ->Ya s(strlit "nd")node ->YbKW s fr node ->YlXj(memory s)node ->work s YyK call_fee.
Proof.
intros Map Top Nd(hp&fp&scratch&st&pad&compact&clen&cf&child&tag&len&P&Ord&StG&Pg&Kind&Pay&Comp&Len&First&Before&Ptr&Pm&Tag&Length&Outside&As&Ap&Rs&Rp&St&Pad&Digest&Small&Size&C8&C16) (Short&_).
rewrite YlXm;refine(QdYR.work_most s _ _ _(QOB.flat_call s _ _ _ YlXc(or_intror eq_refl)_)_);[|vm_compute;discriminate].
intros b l r En.
assert(Args:extra.OPT_MMAP(eval s)[Var Local(strlit "top");Var Local(strlit "nd")]=Some[ValWord fr;ValWord node]).
{ unfold Ya,Ybx in Top;unfold Ya in Nd;cbn[extra.OPT_MMAP eval lookup_kvar];rewrite Top,Nd;reflexivity. }
destruct(entered s(strlit "_node_rlp_finish")_ b l r _ _ _ _(proj1 Map)finish_known Args En)as(-> & ->).
match goal with|-Qb4.Ybr ?st _ _=>set(entry:=st)end.
assert(Keys:Ya entry(strlit "fr")fr/\Ya entry(strlit "node")node)by(split;reflexivity).
assert(Field:forall i w,memory s(node+n2w i)%w=panSem.Word w ->memaddrs s(node+n2w i)%w ->eval entry(YiO i)=Some(ValWord w)).
{ intros i w Cell Dom;unfold YiO;cbn[eval];rewrite(Ybg entry _ _ _(proj2 Keys)).
cbn[ValWord mem_load mem_load_f];change(memaddrs entry)with(memaddrs s);change(memory entry)with(memory s);destruct(classical_dec _)as[Yes|No];[rewrite Cell;reflexivity|contradiction]. }
set(frame:=YbKV(memory s)node child).
assert(Obs:forall m,holds frame m ->m(node+n2w 48)%w=memory s(node+n2w 48)%w/\m child=panSem.Word tag/\m(child+n2w 16)%w=panSem.Word len).
{ intros m H;rewrite<-Tag,<-Length;repeat split;apply H;left;unfold YbKU;cbn;auto. }
apply(YlXh entry frame fr node hp fp scratch st pad compact clen cf child tag len Map P Ord ltac:(intros a _;reflexivity)StG Pg(proj2 Keys)(proj1 Keys)Kind Pay Comp Len First Before(Field 48 child Ptr Pm)Obs Outside As Ap Rs Rp St Pad Digest Small Size C8 C16).
intros Nz _;pose proof(Short Kind)as X;rewrite Ptr in X;cbn[theWord]in X;specialize(X Nz);rewrite Length in X;exact X.
Qed.
Lemma YlXp(s:state 64 F)fr node:mapped s ->Ya s Ybx fr ->Ya s(strlit "nd")node ->YbIU s fr node ->YZ s ->work s YyK call_fee.
Proof.
intros Map Top Nd(hp&payload&compact&clen&cf&value&vlen&vf&Hp&Fit&Tag&Pay&Comp&Cl&CF&VF&Ptr&Len&Pm&Lm&Sep&Before&CS&VS&PS&Sum)Ar.
rewrite YlXm;refine(QdYR.work_most s _ _ _(QOB.flat_call s _ _ _ YlXc(or_intror eq_refl)_)_);[|vm_compute;discriminate].
intros b l r En.
assert(Args:extra.OPT_MMAP(eval s)[Var Local(strlit "top");Var Local(strlit "nd")]=Some[ValWord fr;ValWord node]).
{ unfold Ya,Ybx in Top;unfold Ya in Nd;cbn[extra.OPT_MMAP eval lookup_kvar];rewrite Top,Nd;reflexivity. }
destruct(entered s(strlit "_node_rlp_finish")_ b l r _ _ _ _(proj1 Map)finish_known Args En)as(-> & ->).
match goal with|-Qb4.Ybr ?st _ _=>set(entry:=st)end.
assert(Keys:Ya entry(strlit "fr")fr/\Ya entry(strlit "node")node)by(split;reflexivity).
assert(Field:forall i w,memory s(node+n2w i)%w=panSem.Word w ->memaddrs s(node+n2w i)%w ->eval entry(YiO i)=Some(ValWord w)).
{ intros i w Cell Dom;unfold YiO;cbn[eval];rewrite(Ybg entry _ _ _(proj2 Keys)).
cbn[ValWord mem_load mem_load_f];change(memaddrs entry)with(memaddrs s);change(memory entry)with(memory s);destruct(classical_dec _)as[Yes|No];[rewrite Cell;reflexivity|contradiction]. }
exact(YlXi entry fr node hp payload compact clen cf value vlen vf Map Hp Fit(proj2 Keys) (proj1 Keys)Tag Pay Comp Cl CF VF(Field 48 value Ptr Pm) (Field 56 vlen Len Lm)Sep Before CS VS PS Sum Ar).
Qed.
Definition scan_price:N:=Eval vm_compute in match QdK9.cell_body QdYH.YNw Yrf with Some n=>n|None=>0 end.
Definition push_price:N:=Eval vm_compute in match QdK9.cell_body QdYH.YNw YKR with Some n=>n|None=>0 end.
Print scan_price.
Print push_price.
Definition arm_fee:N:=Eval vm_compute in N.max push_price(call_fee+300).
Definition short_row:N:=Eval vm_compute in scan_price+arm_fee+2000.
Print short_row.
Lemma row_shape:YhA=Dec(strlit "nd")One YdOm(Dec(strlit "k")One k_read(Dec(strlit "child")One(panLang.Const(n2w 0))(Dec(strlit "found")One(panLang.Const(n2w 0)) (Seq Yrf(If Yb74 YKR YVq))))).
Proof. vm_compute;reflexivity. Qed.
Definition YlXq:=match YVq with Seq _ p=>p|_=>panLang.Skip end.
Lemma YlXr:YVq=Seq YyK YlXq.
Proof. vm_compute;reflexivity. Qed.
Theorem row_work(w:state 64 F)h live kinds sp fr rest:loop_inv w h live kinds ->Ykm w sp(fr::rest) ->work(dec_clock w)YhA short_row.
Proof.
intros I Pk;pose proof I as(M&Ar&_).
assert(M0:mapped(dec_clock w))by exact M.
assert(A0:YZ(dec_clock w))by exact Ar.
rewrite row_shape.
refine(QdYR.work_most _ _(scan_price+arm_fee+2000)_ _ _);[|vm_compute;discriminate].
refine(QdYR.work_most _ _ _ _(QdYW.YNG _ _ _ _ _(scan_price+arm_fee+1800)_)_);[|match goal with|-?a+_<=_=>assert(Q:a<=100)by(vm_compute;discriminate)end;lia].
intros vnd En.
refine(QdYR.work_most _ _ _ _(QdYW.YNG _ _ _ _ _(scan_price+arm_fee+1600)_)_);[|match goal with|-?a+_<=_=>assert(Q:a<=100)by(vm_compute;discriminate)end;lia].
intros vk Ek.
refine(QdYR.work_most _ _ _ _(QdYW.YNG _ _ _ _ _(scan_price+arm_fee+1400)_)_);[|match goal with|-?a+_<=_=>assert(Q:a<=100)by(vm_compute;discriminate)end;lia].
intros vc Ec.
refine(QdYR.work_most _ _ _ _(QdYW.YNG _ _ _ _ _(scan_price+arm_fee+1200)_)_);[|match goal with|-?a+_<=_=>assert(Q:a<=100)by(vm_compute;discriminate)end;lia].
intros vf Ef.
cbn[eval]in Ec,Ef;injection Ec as<-;injection Ef as<-.
match goal with|-Qb4.Ybr ?st _ _=>change st with(pre_scan(dec_clock w)vnd vk)end.
assert(Mp:mapped(pre_scan(dec_clock w)vnd vk))by exact M.
refine(QdYR.work_most _ _ _ _(QOB.flat_seq _ _ _(scan_price+10) (arm_fee+1000)_ _)_);[apply piece;[exact Mp|vm_compute;reflexivity]| |lia].
intros u Scan;pose proof(YI _ _ _ _ Scan Mp)as Mu.
refine(QdYR.work_most u _ _ _(QdYV.flat_if u _ _ _ arm_fee _ _)_);[| |match goal with|-?a+_<=_=>assert(Q:a<=100)by(vm_compute;discriminate)end;lia].
{ intros _ _ _;apply piece;[exact Mu|vm_compute;reflexivity]. }
intros _ _ _.
rewrite YlXr.
refine(QdYR.work_most u _ _ _(QOB.flat_seq u _ _ call_fee 200 _ _)_);[| |vm_compute;discriminate].
2:{ intros y Y;apply piece;[exact(YI _ _ _ _ Y Mu)|vm_compute;reflexivity]. }
assert(Pp:Ykm(pre_scan(dec_clock w)vnd vk)sp(fr::rest)).
{ destruct Pk as(G&Low&Top&Links);split;[exact G|split;[exact Low|split;[|exact Links]]].
cbn[Yz0]in*;unfold pre_scan,Ybx,Ya in*;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;exact Top. }
pose proof(YbIY _ u sp fr rest(proj1 Mp)Pp Scan)as Pu.
destruct(YlXl w u h live kinds vnd vk I En Ek Scan sp fr rest Pu)as(node&Nd&D&Links).
pose proof Pu as(_&_&Top&_);cbn[Yz0]in Top.
destruct D as[D|[D|D]].
- apply(YlXp u fr node Mu Top Nd D).
assert(Q:arena_check walk_helpers Yrf=true)by(vm_compute;reflexivity).
exact(Yv0 _ YbHE _ Q(pre_scan(dec_clock w)vnd vk)u None Mp A0 Scan Logic.I).
- exact(YlXo u fr node Mu Top Nd D Links).
- exact(YlXn u fr node Mu Top Nd D Links).
Qed.
End Row.
End Qdm8.
Module Qdm9.
Import Base Classical.
Import words.
Import finite_map alist.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QbL QJ QaX.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import lemmas.
Import Qnj.
Import Parameters.
Import Qnj QaP QqW.
Import Parameters.
Import QqW Qnj Qgb.
Import QaX QAn QbL QaT.
Import SourceSemantics.
Local Opaque guestAst Yi evaluate.
Import QQc.
Import QaSn QqW Qdln QaTY.
Definition typed_root_handle {F}(s:state 64 F)h:=exists hp root live kinds,Ydq s h hp live kinds/\indexed_node_data s h live kinds/\memory s h=Word root/\YfI live root.
End Qdm9.
Module QdmA.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import Ast.
Import Qaey QJ QcC Qav QG QT QN SiteTracker QU QeL Qi7 Qab.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import Qaf1.
Local Definition fill_marker(p:prog 64):bool:=match p with DecCall _ One f[] (DecCall _ One g _ _) =>bool_decide(f=strlit "scratch_mark") &&bool_decide(g=strlit "scratch_alloc") |_=>false end.
Local Definition fill_name(f:funname):bool:=bool_decide(f=strlit "_node_rlp_fill").
Local Example origin_checks:forallb(Yrn fill_marker fill_name)(functions guestAst)=true/\ forallb(YaF(Yip fill_marker(fun _=>false))(fun _=>true))(functions guestAst)=true/\ excludes_site(Yip fill_marker(fun _=>false))(fun _=>true)QG.entry_call=true.
Proof. vm_compute;repeat split;reflexivity. Qed.
Local Lemma node_entry {F}(s:state 64 F)f body ls sh key node:code s=Yi ->FLOOKUP Yi f=Some([(strlit "node",One)],(body,sh)) ->QJ.entry_call s f[Var Local key]body ls sh ->Ya s key node ->Ya(set_locals ls(dec_clock s))(strlit "node")node.
Proof.
intros C Decl En Key;destruct(Yoy _ _ _ _ _ _ _ _ _[ValWord node]C Decl En ltac:(cbn[extra.OPT_MMAP eval];now rewrite Key))as(_& ->);reflexivity.
Qed.
Import QaTY QaTW Qdm9 Qdm1.
Corollary fill_origin_layout {F}(start en:state 64 F):code start=Yi ->reached QG.entry_call start(Yh guestFn__node_rlp_fill)en ->exists root h node,reached QG.entry_call start(Yh guestFn_mpt_root)root/\ Ya root(strlit "m")h/\memaddrs root h/\memory root h=panSem.Word node/\node<>n2w 0/\ Ya en(strlit "node")node/\Yj en=Yj root/\ (typed_root_handle root h ->typed_encoding_root en h node).
Proof.
intros C At;destruct(YdPG start en C At)as(root&h&node&Visit&Handle&Domain&Cell&Live&Local&Frame).
exists root,h,node;split;[exact Visit|split;[exact Handle|split;[exact Domain|split;[exact Cell|split;[exact Live|split;[exact Local|split;[exact Frame|]]]]]]].
intros(hp&rootnode&nodes&kinds&Pool&Data&Read&Child).
rewrite Cell in Read;injection Read as<-;destruct Child as[Z|In];[contradiction|].
change(typed_encoding_root(Yj en)h node);rewrite Frame.
exists hp,nodes,kinds;exact(conj Pool(conj Data In)).
Qed.
End QdmA.
Module QdmB.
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
Import QN QT Qbb.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QaZ QaIk.
Import QaTY QUt Qzz QaSn QqW QaP Qdm9 Qdln QaTZ.
Definition indexed_root_fields {F}(s:state 64 F)h:=exists root live kinds,memory s h=Word root/\YfI live root/\holds(Ylb kinds live)(memory s) /\ indexed_node_data s h live kinds.
Theorem join_indexed_root_fields {F}(s:state 64 F)h:Y74 s h ->indexed_root_fields s h ->typed_root_handle s h.
Proof.
intros(hp&out&dst&root&sec&live&kinds&Hp&Out&Dst&Room&Low&Dlow&High& (Root&Sec) &Blocks&Graph&Valid&Paths&Height) (r&nodes&tags&R&Vr&TypedGraph& (Value&Cache&Edges)).
rewrite Root in R;injection R as<-.
set(both:=fun n=>live n/\nodes n).
assert(K:forall n,both n ->kinds n=tags n).
{ intros n(A&B);pose proof(proj1(Graph n A))as T;pose proof(proj1(TypedGraph n B))as U;rewrite T in U.
destruct(kinds n), (tags n);try reflexivity;discriminate. }
assert(G:holds(Ylb kinds both)(memory s)).
{ intros n I;destruct I as(A&B);destruct(Graph n A)as(Tag&L);destruct(TypedGraph n B)as(_&R).
split;[exact Tag|];rewrite<-(K n(conj A B))in R;unfold YDL in*;destruct(kinds n);try exact Logic.I.
- apply Ycfm;assumption.
- intros i LT;apply Ycfm;auto. }
exists hp,root,both,kinds;split.
- exists out,dst,sec;split;[exact Hp|split;[exact Out|split;[exact Dst|split;[exact Room|split;[exact Low|split;[exact Dlow|split]]]]]].
+intros n I;apply High,I.
+split;[exact Sec|split].
*split;[intros n I;exact(proj1 Blocks n(proj1 I))|intros a b A B;exact(proj2 Blocks a b(proj1 A)(proj1 B))].
*split;[exact G|split].
-- intros n I P;destruct(Paths n(proj1 I)P)as(key&len&Ptr&Len&V&Apart).
exists key,len;split;[exact Ptr|split;[exact Len|split;[exact V|]]].
intros a Cell(c&C&Bound);apply(Apart a Cell);exists c;exact(conj(proj1 C)Bound).
-- intros n I;exact(Height n(proj1 I)).
- split;[|exact(conj Root(Ycfm live nodes root Valid Vr))].
split;[intros n off I Eq;rewrite(K n I)in Eq;exact(Value n off(proj2 I)Eq)|split].
+intros n I;exact(Cache n(proj2 I)).
+intros n I;rewrite(K n I);exact(Edges n(proj2 I)).
Qed.
End QdmB.
Module QdmC.
Import Base Classical.
Import words.
Import finite_map alist.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QU QbL QJ QaX.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import lemmas.
Import Qnj.
Import Parameters.
Import Qnj QaP.
Import Parameters.
Import Qnj Qgb.
Import QaX QAn QaKo QaKr QbL QaT.
Import SourceSemantics.
Local Opaque guestAst Yi evaluate.
Import Qzz Qoa Q1e QaKr QaOp Qae.
Import QaTZ Qgv QdmB QaTa.
Definition matched_builder_result {F}(s:state 64 F)hdr lower:=forall h head post,Yn s h ->w2n hdr<=w2n h ->YcI1 head h ->YcWa head hdr h ->reached(Yh guestFn_build_mpt_indexed)s Ytl head ->Ya head(strlit "i")(n2w 0) -> (forall key,In key[strlit "slice_arr";strlit "n"] ->FLOOKUP(locals head)key=FLOOKUP(locals s)key) -> (forall a,w2n a+8<=w2n h ->memory head a=memory s a) ->evaluate(Ytl,head)=(None,post) ->lower<=clock post ->indexed_root_fields post h.
End QdmC.
Module QdmD.
Import Base Classical.
Import words.
Import finite_map alist.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QG QN QT QbL QJ QaX.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import lemmas.
Import Qnj.
Import Parameters.
Import Qnj QaP.
Import Parameters.
Import Qnj Qgb.
Import QaX QAn QbL QaT.
Import SourceSemantics.
Local Opaque guestAst Yi evaluate.
Import Qzz Qoa Q1e Qgv QhO QaTa QhW QdmC QaTh.
Definition descriptor_builder_results {F}(start:state 64 F)hdr lower:=forall entry mark arr n,reached QG.entry_call start(Yh guestFn_build_mpt_indexed)entry ->Y5M entry mark arr n ->(0<n ->Yya start hdr arr) ->matched_builder_result entry hdr lower.
End QdmD.
Module QdmE.
Import Base Classical.
Import words.
Import finite_map alist.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QG QN QT QU QbL QJ QaX.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QaZ QaO QQ.
Import lemmas.
Import QdO Qnj.
Import Parameters.
Import Qnj QaP.
Import Parameters.
Import Qnj QaO Qgb.
Import QaX QAn QbL QY QaKo Qw7 QaKr.
Import SourceSemantics.
Local Opaque guestAst Yi evaluate.
Import QdO QaOp QaPG Qai.
Import QhO Qaw Qah Qae QaM QaTZ QhW QaTh Qfm QaRw QaKo Qzz QcW QdmB QdmD QaTj.
Definition descriptor_row_results {F}(start:state 64 F)hdr lower:=forall row t h arr n i,reached QG.entry_call start Yhm row ->YcWa row hdr h ->indexed_root_fields row h ->Ya row(strlit "slice_arr")arr ->Ya row(strlit "n")(n2w n) ->Ya row(strlit "i")(n2w i) ->i<n ->n<=2^32 ->w2n hdr<=w2n h ->w2n arr+16*n<=w2n h ->Yol row arr h n -> (exists key,FLOOKUP(globals row)(strlit "mpt_key_scratch")=Some(ValWord key) /\w2n key+16<=w2n arr) ->evaluate(Yhm,row)=(None,t) ->lower<=clock t ->indexed_root_fields t h/\Yol t arr h n.
Lemma empty_index_root_fields {F}(s:state 64 F)h:YcI1 s h ->indexed_root_fields s h.
Proof.
intros(_&_&_&_&_&_&_&_&_&Root&_);exists(n2w 0),(fun _:word64=>False),(fun _:word64=>leaf_block).
split;[exact Root|split;[left;reflexivity|split;[intros n[]|split;[intros n off[]|split;intros n[]]]]].
Qed.
Theorem descriptor_rows_build input ctxt s0 k hdr lower:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in YB QG.entry_call start lower ->YA QG.entry_call start lower ->descriptor_row_results start hdr lower ->descriptor_builder_results start hdr lower.
Proof.
intros D start Prior Saved RowResult entry mark arr n Enter Call Order h head t Hp Low Owned Inv Loc I0 Keys Old Loop End.
pose proof Call as(H&_&_&Bound&Room&_);unfold Yn in Hp,H;rewrite H in Hp;injection Hp as<-.
destruct(Ycg4 entry head mark arr n Call Keys Old)as(Arr&Count&V).
pose proof(reached_trans _ _ _ _ _ _ Enter Loc)as Site.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YQ guestAst _ s0 D)]).
pose proof(YccY start mark hdr lower M(Yac _ _ _ D)Low Prior Saved)as Writes.
assert(All:forall fuel s,clock s=fuel ->reached Ytl head Ytl s ->YcWa s hdr mark ->indexed_root_fields s mark ->Ya s(strlit "slice_arr")arr ->Ya s(strlit "n")(n2w n) ->Yol s arr mark n ->evaluate(Ytl,s)=(None,t) ->indexed_root_fields t mark).
{ induction fuel as[fuel IH]using(well_founded_induction N.lt_wf_0);intros s<- Path Tree Typed A N Values E.
change(evaluate(While(Cmp asm.Lower(Var Local(strlit "i"))(Var Local(strlit "n")))Yhm,s)=(None,t))in E.
rewrite evaluate_eqn in E;cbn[evaluate_body]in E.
destruct(eval s(Cmp asm.Lower(Var Local(strlit "i"))(Var Local(strlit "n"))))as[[[w]| |]|]eqn:G;try discriminate E.
destruct(negb _)eqn:On in E;[|injection E as<-;exact Typed].
destruct(clock s=?0)eqn:Tick in E;[discriminate|apply N.eqb_neq in Tick].
assert(Nz:w<>n2w 0)by(intro Eq;subst w;discriminate On).
pose proof(reached_child _ _ _ _ _ _ Path(while_body_run _ _ _ _ G Nz Tick))as Visit;pose proof(reached_trans _ _ _ _ _ _ Site Visit)as Row.
rewrite fix_clock_evaluate in E;destruct(evaluate(Yhm,dec_clock s))as[[r|]u]eqn:B in E.
- pose proof(YfF Yhm eq_refl _ _ _ B)as Exit;destruct r;discriminate||contradiction.
- destruct(lower_true s _ _ _ G Nz)as(ix&up&Ix&U&Lt);change(FLOOKUP(locals s)(strlit "n")=Some(ValWord up))in U;rewrite N in U;injection U as<-.
rewrite w2n_n2w,N.mod_small in Lt by(change(dimword 64)with 18446744073709551616;lia).
pose proof(evaluate_clock _ _ _ _ E)as Time;assert(Iw:Ya s(strlit "i")(n2w(w2n ix)))by(now rewrite n2w_w2n).
destruct(RowResult(dec_clock s)u mark arr n(w2n ix)Row Tree Typed A N Iw Lt Bound Low Room Values(Ycej input ctxt s0 k(dec_clock s)hdr arr D M(Yac _ _ _ D)Row(proj1(proj2 Tree)) (Order ltac:(lia)))B ltac:(lia))as(Tu&Vu).
destruct Tree as(Graph&Tab&Hm);pose proof(YcXG input ctxt s0 k(dec_clock s)u hdr mark ix lower D Prior Saved Writes Row Hm Ix Low Graph Tab B ltac:(lia))as TreeU.
pose proof(evaluate_clock _ _ _ _ B)as Drop;change(clock u<=clock s-1)in Drop.
apply(IH(clock u)ltac:(lia)u eq_refl(reached_child _ _ _ _ _ _ Path(while_next_run _ _ _ _ _ _ G Nz Tick B(or_introl eq_refl)))TreeU Tu);try assumption.
+unfold Ya;rewrite(Ybf(strlit "slice_arr")Yhm eq_refl _ _ _ B Logic.I);exact A.
+unfold Ya;rewrite(Ybf(strlit "n")Yhm eq_refl _ _ _ B Logic.I);exact N. }
exact(All _ head eq_refl(reached_root _ _)Inv(empty_index_root_fields head mark Owned)Arr Count V Loop).
Qed.
End QdmE.
Module QdmF.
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
Import QN QT Qbb Qaa.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QaZ QaIk.
Import QaTY QaTZ QaSk Qgh QaSo Qzz QaKx QaP QqZ Qdm9 QdmB Qdll QaTm.
Theorem frame_high_root_fields {F}(s t:state 64 F)h:typed_root_handle s h ->(forall a,w2n h<=w2n a ->memory t a=memory s a) ->indexed_root_fields t h.
Proof.
intros(hp&root&live&kinds& (_&_&_&H&_&_&_&_&_&High&_&Blocks&Graph&_) & (V&C&E) &R&In)W.
pose proof(w2n_lt hp)as Limit.
assert(Fit:forall n off,live n ->off+8<=YcY(kinds n) ->memory t(n+n2w off)%w=memory s(n+n2w off)%w).
{ intros n off I B;pose proof(proj1 Blocks n I);pose proof(High n I);apply W;rewrite Yo by lia;lia. }
assert(G:forall a,Y2Y kinds live a ->memory t a=memory s a).
{ intros a(n&I&Edge);pose proof(proj1 Blocks n I);pose proof(High n I);destruct(YcIS(kinds n)n a ltac:(lia)Edge);apply W;lia. }
exists root,live,kinds;split;[rewrite W by lia;exact R|split;[exact In|split;[exact(holds_local(Ylb kinds live)(memory s)(memory t)G Graph)|]]].
split.
- apply(holds_local(YSm h kinds live)(memory s)(memory t));[|exact V];intros a Cell.
destruct(Ycen _ _ _ Cell)as(n&off&I& -> &Room&_);exact(Fit n off I Room).
- split.
+apply(holds_local(indexed_cache_nodes live)(memory s)(memory t));[|exact C];intros a(n&I& ->);apply Fit;[exact I|pose proof(YkK(kinds n));lia].
+intros n I;specialize(E n I);destruct(kinds n)eqn:K;try exact E.
*rewrite G;[exact E|exists n;split;[exact I|right;rewrite K;reflexivity]].
*intros i B;unfold YkY;rewrite G;[exact(E i B)|exists n;split;[exact I|right;rewrite K;exists i;auto]].
Qed.
End QdmF.
Module QdmG.
Import Base Classical.
Import words.
Import finite_map alist.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QU QbL QJ QaX QbH.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import lemmas.
Import Qnj.
Import Parameters.
Import Qnj QaP Qaa.
Import Parameters.
Import Qnj Qgb.
Import QaX QAn Qw7 QEs QaKr QbL QfL QaT.
Import SourceSemantics.
Import QaTn.
Local Opaque guestAst Yi evaluate.
Import QaTm QaTZ Qfm QaTY Qgh QgX QdmF QdmB Qdm9.
Theorem indexed_row_descriptor_frame {F}(row st:state 64 F)h arr dst i n:code row=Yi ->Ya row(strlit "i")i ->FLOOKUP(globals row)(strlit "mpt_key_scratch")=Some(ValWord dst) ->w2n dst+16<=w2n arr ->w2n arr+16*n<=w2n h ->Yol row arr h n ->typed_root_handle row h ->follows_route[binding_tail;seq_first]Yhm row indexed_set_call st ->indexed_root_fields st h/\Yol st arr h n/\globals st=globals row.
Proof.
intros C Ix Key Low Room V Graph(b&en& [= <-] &Bind&b2&en2& [= <-] &SeqEdge&_& <-).
inversion SeqEdge;subst;destruct(Yl0 _ _ _ _ _ _ _ _ _ _ index_encoder_path C Bind)as(pc&ls&rt&val&z& (vs&Args&Look&_) &Run& ->).
cbn[OPT_MMAP eval]in Args;rewrite Key,Ix in Args;injection Args as<-.
assert(Decl:FLOOKUP Yi(strlit "rlp_encode_word")=Some([(strlit "dst",One);(strlit "w",One)],(YZe,One)))by(vm_compute;reflexivity).
change(lookup_code(code row)(strlit "rlp_encode_word")[ValWord dst;ValWord i]=Some(pc,(ls,rt)))in Look.
unfold lookup_code in Look;rewrite C,Decl in Look.
destruct(_&&_)%bool in Look;[|discriminate Look].
injection Look as Pc Ls Rt;subst pc ls rt.
lazymatch type of Run with evaluate(_,?en)=_=>set(entry:=en)in*end.
assert(D0:Ya entry(strlit "dst")dst)by(unfold entry,Ya;cbn[set_locals locals];rewrite !FLOOKUP_FUPDATE_LIST;reflexivity).
assert(W:Ya entry(strlit "w")i)by(unfold entry,Ya;cbn[set_locals locals];rewrite !FLOOKUP_FUPDATE_LIST;reflexivity).
destruct(YbEI entry z dst i val C D0 W ltac:(pose proof(w2n_lt arr);lia)Run)as(width&Limit&_&G&Mem).
assert(Older:forall a,w2n arr<=w2n a ->memory z a=memory row a)by(intros;apply Mem;right;lia).
split;[apply(frame_high_root_fields row _ h Graph);intros;apply Older;lia|].
split;[|exact G].
intros j J;destruct(V j J)as(ptr&len&P&L&R);exists ptr,len.
change(memory z(arr+n2w(16*j))%w=Word ptr/\memory z(YmO arr j)=Word len/\(YmM h ptr len/\len<>n2w 0)).
unfold YmO in*;rewrite !Older by(rewrite Yo;pose proof(w2n_lt h);lia);auto.
Qed.
End QdmG.
Module QdmH.
Import QaTk.
Import Base Classical.
Import words.
Import finite_map alist.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qaf QG QN QT QU QbL QJ QaX QbH.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QaZ QQ.
Import lemmas.
Import Qnj.
Import Parameters.
Import Qnj Qt2 QaP.
Import Parameters.
Import Qnj Qgb.
Import QaX QAn QbL Qt2 Qw7 QaKr QaOb QaOa QcH Qah QG Qaw QaKi.
Import SourceSemantics.
Local Opaque guestAst Yi evaluate.
Import Qdm QaA Qa6Q Qak QaOl QaOZ QaKt QaZ QbB.
Local Opaque guestAst Yi evaluate.
Import QaOo.
Import QaTj QaTl QaTn QaTZ Qgh QaTY QaOk QaOa QdmE QdmG QdmB Qdm9 QaTo.
Definition tracked_descriptor_setter_effect `{pair_check:DescriptorPairCheck} {F}(start:state 64 F)lower:=forall s t h hdr arr n ptr len ret,reached QG.entry_call start setter_body s ->Ya s(strlit "m")h ->typed_root_handle s h ->Ya s(strlit "vptr")ptr ->Ya s(strlit "vlen")len ->(YmM h ptr len/\len<>n2w 0) ->Yhc s arr h n ->w2n arr+16*n<=w2n h ->w2n hdr<=w2n h -> (exists out key,FLOOKUP(globals s)(strlit "mpt_hash_scratch")=Some(ValWord out) /\FLOOKUP(globals s)(strlit "mpt_key_scratch")=Some(ValWord key) /\w2n out+40<=w2n key/\w2n key+16<=w2n arr) ->YcWX s ->YcB s hdr ->evaluate(setter_body,s)=(Some(panSem.Return ret),t) ->lower<=clock t ->indexed_root_fields t h/\Yhc t arr h n.
Definition descriptor_setter_effect {F} := @tracked_descriptor_setter_effect YcgA F.
Theorem descriptor_rows_via_setter input ctxt s0 k hdr lower:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in descriptor_setter_effect start lower ->descriptor_row_results start hdr lower.
Proof.
intros D start Effect row t h arr n i Seen(Graph&Tr&Hr)Fields Ar Count Ix LT Bound Low Room Values(key&Key&Safe)Run Time.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YQ guestAst _ s0 D)]).
pose proof(Yac _ _ _ D)as Base.
destruct(YcIE _ _ _ _ _ _ _ Run)as(st&last&Bind&Tail& ->).
destruct(Ya2 _ _ _ _ Tail)as(done_&Step&Inc).
assert(Path:follows_route[binding_tail;seq_first]Yhm row indexed_set_call st).
{ do 2 eexists;split;[reflexivity|split;[exact Bind|]];do 2 eexists;split;[reflexivity|split;[apply seq_left_run|split;reflexivity]]. }
pose proof(YcHm _ _ _ _ _ _ _ Seen Path)as At.
pose proof(YcWG input ctxt s0 k row st hdr(n2w i)D Seen Ix Tr Path)as T.
pose proof(YcWY input ctxt s0 k row st(n2w i)D Seen Ix Path)as Order.
destruct(YcWF start row st h(n2w i)M Base Seen Hr Ix Graph Path)as(H&Owned).
destruct(YbM _ _ _ _ _ Step Logic.I)as(vs&pc&ls&rt&v&mid&Args&Look&Call&_&EndState).
pose proof(YJ _ _(proj1 M)_ _ At)as C.
pose proof(Yak _ _ _ _ _ _ _ _ _ C Yb26 Look)as ->.
assert(Enter:QJ.entry_call st(strlit "mpt_set")YcI8 setter_body ls rt)by(exists vs;split;[exact Args|split;[exact Look|eapply YkA;exact Step]]).
assert(Visit:reached QG.entry_call start setter_body(set_locals ls(dec_clock st)))by(eapply reached_child;[exact At|eapply called_run;exact Enter]).
assert(ArgLocal:forall k,k<>strlit "klen" ->FLOOKUP(locals st)k=FLOOKUP(locals row)k).
{ destruct Path as(b&en& [= <-] &Bind0&b2&en2& [= <-] &Edge&_& <-);inversion Edge;subst.
destruct(Yl0 _ _ _ _ _ _ _ _ _ _ index_encoder_path(YJ _ _(proj1 M)_ _ Seen)Bind0)as(pc0&ls0&rt0&val&z&_&_& ->).
intros name N;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide _);congruence. }
assert(Ast:Ya st(strlit "slice_arr")arr)by(unfold Ya;rewrite ArgLocal by discriminate;exact Ar).
assert(Ist:Ya st(strlit "i")(n2w i))by(unfold Ya;rewrite ArgLocal by discriminate;exact Ix).
destruct(indexed_row_descriptor_frame row st h arr key(n2w i)n(YJ _ _(proj1 M)_ _ Seen)Ix Key Safe Room Values(join_indexed_root_fields row h Graph Fields)Path)as(Fst&Vst&Gl).
destruct(YcWW start row Yhm M Base eq_refl Seen)as(out&dst&Hash&Dst&Range);rewrite Key in Dst;injection Dst as<-.
assert(Ord:exists out key,FLOOKUP(globals st)(strlit "mpt_hash_scratch")=Some(ValWord out) /\FLOOKUP(globals st)(strlit "mpt_key_scratch")=Some(ValWord key) /\w2n out+40<=w2n key/\w2n key+16<=w2n arr)by(exists out,key;rewrite Gl;auto).
destruct(YcgD st arr h n i ls rt C Ast Ist Vst LT Enter)as(ptr&len&Ptr&Len&Good).
pose proof(YcWH st h(strlit "m")_ _ _ _ ls rt C H Enter)as Hin.
subst done_;destruct(YcZ _ _ _ _ Inc)as(val&_& ->).
exact(Effect(set_locals ls(dec_clock st))mid h hdr arr n ptr len v Visit Hin(join_indexed_root_fields st h Owned Fst)Ptr Len Good Vst Room Low Ord Order T Call Time).
Qed.
End QdmH.
Module QdmI.
Import QaTk.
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
Import QN QT QU Qbb Qaa.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QaZ QaIk.
Import QaTZ QaSn QaSk Qgh QaSo Qzz QaKx QaP QqZ QQc QdmB Qdln Qdll QqW QXf QgX QaTp.
Definition typed_returned_node {F}(s:state 64 F)h r:=exists hp live kinds,Ydq s h hp live kinds/\indexed_node_data s h live kinds/\YfI live r.
Theorem tracked_publish_typed_indexed_root `{pair_check:DescriptorPairCheck} {F}(s t:state 64 F)h root ret arr n:Ya s(strlit "m")h ->Ya s(strlit "root")root ->typed_returned_node s h root ->Yhc s arr h n ->w2n arr+16*n<=w2n h ->evaluate(YcIL,s)=(Some(panSem.Return ret),t) ->indexed_root_fields t h/\Yhc t arr h n.
Proof.
intros Hm Root(hp&live&kinds& (_&_&_&H&_&_&Room0&_&_&High&_&Blocks&Graph&_) & (V&C&E) &In)Desc Size Run.
destruct(YcIM s t h root ret Hm Root Run)as(_&_&Mem).
assert(New:memory t h=Word root)by(rewrite Mem;destruct(decide _);congruence).
assert(Other:forall a,a<>h ->memory t a=memory s a)by(intros;rewrite Mem;destruct(decide _);congruence).
split.
2:{ intros j J;destruct(Desc j J)as(ptr&len&P&L&Range);exists ptr,len;unfold YmO in*.
rewrite !Other;try assumption;try tauto;intro Eq;apply(f_equal w2n)in Eq;rewrite Yo in Eq by(pose proof(w2n_lt h);lia);lia. }
assert(W:forall a,w2n h+16<=w2n a ->w2n a+8<=w2n hp ->memory t a=memory s a)by(intros;apply Other;intro Eq;subst;lia).
clear Desc Size n.
pose proof(w2n_lt hp)as Limit.
assert(Fit:forall n off,live n ->off+8<=YcY(kinds n) ->memory t(n+n2w off)%w=memory s(n+n2w off)%w).
{ intros n off I B;pose proof(proj1 Blocks n I);pose proof(High n I);apply W;rewrite Yo by lia;lia. }
assert(G:forall a,Y2Y kinds live a ->memory t a=memory s a).
{ intros a(n&I&Edge);pose proof(proj1 Blocks n I);pose proof(High n I);destruct(YcIS(kinds n)n a ltac:(lia)Edge);apply W;lia. }
exists root,live,kinds;split;[exact New|split;[exact In|split;[exact(holds_local(Ylb kinds live)(memory s)(memory t)G Graph)|]]].
split.
- apply(holds_local(YSm h kinds live)(memory s)(memory t));[|exact V];intros a Cell.
destruct(Ycen _ _ _ Cell)as(n&off&I& -> &Room&_);exact(Fit n off I Room).
- split.
+apply(holds_local(indexed_cache_nodes live)(memory s)(memory t));[|exact C];intros a(n&I& ->);apply Fit;[exact I|pose proof(YkK(kinds n));lia].
+intros n I;specialize(E n I);destruct(kinds n)eqn:K;try exact E.
*rewrite G;[exact E|exists n;split;[exact I|right;rewrite K;reflexivity]].
*intros i B;unfold YkY;rewrite G;[exact(E i B)|exists n;split;[exact I|right;rewrite K;exists i;auto]].
Qed.
End QdmI.
Module QdmJ.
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
Import QN QT Qbb Qaa.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QaZ QaIk.
Import QaTY QaTZ QaSk Qgh QaSo Qzz QaKx QaP QqZ Qae Qdm9 QdmB Qdll QaTq.
Theorem frame_window_root_fields {F}(s t:state 64 F)h base:typed_root_handle s h ->Yn s base ->(forall a,w2n h<=w2n a ->w2n a+8<=w2n base ->memory t a=memory s a) ->indexed_root_fields t h.
Proof.
intros(hp&root&live&kinds& (_&_&_&H&_&_&Room0&_&_&High&_&Blocks&Graph&_) & (V&C&E) &R&In)Hb W;unfold Yn in Hb;rewrite H in Hb;injection Hb as<-.
pose proof(w2n_lt hp)as Limit.
assert(Fit:forall n off,live n ->off+8<=YcY(kinds n) ->memory t(n+n2w off)%w=memory s(n+n2w off)%w).
{ intros n off I B;pose proof(proj1 Blocks n I);pose proof(High n I);apply W;rewrite Yo by lia;lia. }
assert(G:forall a,Y2Y kinds live a ->memory t a=memory s a).
{ intros a(n&I&Edge);pose proof(proj1 Blocks n I);pose proof(High n I);destruct(YcIS(kinds n)n a ltac:(lia)Edge);apply W;lia. }
exists root,live,kinds;split;[rewrite W by lia;exact R|split;[exact In|split;[exact(holds_local(Ylb kinds live)(memory s)(memory t)G Graph)|]]].
split.
- apply(holds_local(YSm h kinds live)(memory s)(memory t));[|exact V];intros a Cell.
destruct(Ycen _ _ _ Cell)as(n&off&I& -> &Room&_);exact(Fit n off I Room).
- split.
+apply(holds_local(indexed_cache_nodes live)(memory s)(memory t));[|exact C];intros a(n&I& ->);apply Fit;[exact I|pose proof(YkK(kinds n));lia].
+intros n I;specialize(E n I);destruct(kinds n)eqn:K;try exact E.
*rewrite G;[exact E|exists n;split;[exact I|right;rewrite K;reflexivity]].
*intros i B;unfold YkY;rewrite G;[exact(E i B)|exists n;split;[exact I|right;rewrite K;exists i;auto]].
Qed.
End QdmJ.
Module QdmK.
Import QaTk.
Import Base Classical.
Import words.
Import finite_map alist.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QG QN QT QU QbL QJ QaX.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QQ.
Import lemmas.
Import Qnj.
Import Parameters.
Import Qnj Qt2 QaP Qaa QHO.
Import Parameters.
Import Qnj Qgb.
Import QaX QAn QbL Qt2 QEu Qzz.
Import alignment.
Local Opaque guestAst.
Import QaTq QaTY QaTZ QgX QdmJ Qdm9 QdmB QaTr.
Theorem tracked_setter_binding_fields `{pair_check:DescriptorPairCheck} {F}(start st before:state 64 F)h arr n out:mapped start ->base_addr start=n2w sourceBase ->reached QG.entry_call start setter_body st ->Ya st(strlit "m")h ->typed_root_handle st h ->Yhc st arr h n ->FLOOKUP(globals st)(strlit "mpt_hash_scratch")=Some(ValWord out) ->YgK out<=w2n arr ->w2n arr+16*n<=w2n h ->child_run setter_body st YP7 before ->indexed_root_fields before h/\Yhc before arr h n.
Proof.
intros M Base At H Typed V Out Low Size Edge.
destruct Typed as(hp&root&live&kinds&Pool&Data&R&I).
pose proof Pool as(_&_&_&Hp&_&_&Room&_).
pose proof(YcgE start st before h hp out M Base At H Hp Out Edge)as W.
split.
- apply(frame_window_root_fields st before h hp);[exists hp,root,live,kinds;auto|exact Hp|intros;apply W;lia].
- intros j J;destruct(V j J)as(ptr&len&P&L&Range);exists ptr,len;unfold YmO in*.
rewrite !W by(rewrite Yo;pose proof(w2n_lt hp);lia);auto.
Qed.
End QdmK.
Module QdmL.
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
Import QN QT Qbb.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QaZ QaIk.
Import Qzz QaSn QqW QaP Qdln QaTZ QaTp Q6T QdmI QaTt.
Definition returned_node_fields {F}(s:state 64 F)h root:=exists nodes tags,YfI nodes root/\holds(Ylb tags nodes)(memory s) /\indexed_node_data s h nodes tags.
Lemma null_returned_node_fields {F}(s:state 64 F)h:returned_node_fields s h(n2w 0).
Proof.
exists(fun _:word64=>False),(fun _:word64=>leaf_block);split;[left;reflexivity|].
split;[intros n[]|split;[intros n off[]|split;intros n[]]].
Qed.
Theorem join_returned_node_fields {F}(s:state 64 F)h root:path_returned_root s h root ->returned_node_fields s h root ->typed_returned_node s h root.
Proof.
intros(hp&out&dst&sec&live&kinds&Hp&Out&Dst&Room&Low&Dlow&High&Sec&Blocks&Graph&Valid&Paths&Height) (nodes&tags&Vr&TypedGraph& (Value&Cache&Edges)).
set(both:=fun n=>live n/\nodes n).
assert(K:forall n,both n ->kinds n=tags n).
{ intros n(A&B);pose proof(proj1(Graph n A))as T;pose proof(proj1(TypedGraph n B))as U;rewrite T in U.
destruct(kinds n), (tags n);try reflexivity;discriminate. }
assert(G:holds(Ylb kinds both)(memory s)).
{ intros n I;destruct I as(A&B);destruct(Graph n A)as(Tag&L);destruct(TypedGraph n B)as(_&R).
split;[exact Tag|];rewrite<-(K n(conj A B))in R;unfold YDL in*;destruct(kinds n);try exact Logic.I.
- apply Ycfm;assumption.
- intros i LT;apply Ycfm;auto. }
exists hp,both,kinds;split.
- exists out,dst,sec;split;[exact Hp|split;[exact Out|split;[exact Dst|split;[exact Room|split;[exact Low|split;[exact Dlow|split]]]]]].
+intros n I;apply High,I.
+split;[exact Sec|split].
*split;[intros n I;exact(proj1 Blocks n(proj1 I))|intros a b A B;exact(proj2 Blocks a b(proj1 A)(proj1 B))].
*split;[exact G|split].
-- intros n I P;destruct(Paths n(proj1 I)P)as(key&len&Ptr&Len&V&Apart).
exists key,len;split;[exact Ptr|split;[exact Len|split;[exact V|]]].
intros a Cell(c&C&Bound);apply(Apart a Cell);exists c;exact(conj(proj1 C)Bound).
-- intros n I;exact(Height n(proj1 I)).
- split;[|exact(Ycfm live nodes root Valid Vr)].
split;[intros n off I Eq;rewrite(K n I)in Eq;exact(Value n off(proj2 I)Eq)|split].
+intros n I;exact(Cache n(proj2 I)).
+intros n I;rewrite(K n I);exact(Edges n(proj2 I)).
Qed.
End QdmL.
Module QdmM.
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
Import QN QT QQ Qbb Qaa.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QaZ Qad QaIk.
Import QaSn QaSk Qgh Qzz QaP Qxs QqZ Qae Qdln Qdll QdF QaTv QaKN.
Import Parameters SourceSemantics.
Import alignment.
Import QaTw.
Theorem fresh_indexed_node_data {F}(s t:state 64 F)h hp live kinds k:Yjr(w2n hp)live kinds ->indexed_node_data s h live kinds -> (forall a,w2n a+8<=w2n hp ->memory t a=memory s a) ->holds(YSm h(Yf9 kinds hp k)(fun x=>live x \/x=hp))(memory t) ->aligned 3 hp ->ordinaryDomain(hp+n2w 16)%w ->w2n(theWord(memory t(hp+n2w 16)%w))<=YlX9 -> (match k with hashed_block=>False|leaf_block=>True|extension_block=>theWord(memory t(hp+n2w 48)%w)<>hp|branch_block=>forall i,i<16 ->YkY(memory t)hp i<>hp end) ->indexed_node_data t h(fun x=>live x \/x=hp)(Yf9 kinds hp k).
Proof.
intros Blocks(_&Cache&Edges)W V Al D Len Fresh;split;[exact V|].
assert(Old:forall n,live n ->Yf9 kinds hp k n=kinds n).
{ intros n I;unfold Yf9;destruct(decide _)as[->|];[pose proof(proj1 Blocks hp I);pose proof(YkK(kinds hp));lia|reflexivity]. }
assert(Fit:forall n off,live n ->off+8<=YcY(kinds n) ->memory t(n+n2w off)%w=memory s(n+n2w off)%w).
{ intros n off I B;pose proof(proj1 Blocks n I);apply W;rewrite Yo;pose proof(w2n_lt hp);lia. }
split.
- intros n[I| ->];[|auto]. destruct(Cache n I)as(A&Dom&Bound).
rewrite Fit;[auto|exact I|pose proof(YkK(kinds n));lia].
- intros n[I| ->];[|unfold Yf9;destruct(decide _);congruence].
rewrite Old by exact I;specialize(Edges n I);destruct(kinds n)eqn:K;try exact Edges.
+rewrite Fit;[exact Edges|exact I|rewrite K;cbn;lia].
+intros i B;unfold YkY,Qxs.slot_address;rewrite Fit;[exact(Edges i B)|exact I|rewrite K;change(32+i*8+8<=176);lia].
Qed.
Theorem fresh_indexed_branch_data {F}(s t:state 64 F)h hp live kinds ret:mapped s ->Yn s hp ->sourceBase<=w2n hp<=w2n Yy ->aligned 3 hp ->Yjr(w2n hp)live kinds ->indexed_node_data s h live kinds ->evaluate(Yh guestFn_node_new_branch,s)=(Some(panSem.Return ret),t) ->ret=ValWord hp/\indexed_node_data t h(fun x=>live x \/x=hp)(Yf9 kinds hp branch_block).
Proof.
intros M H(Lo&Cap)Al Blocks Data Run.
destruct(YcgK s t h hp live kinds ret M H(conj Lo Cap)Al Blocks(proj1 Data)Run)as(R&V).
destruct(YaGn s t hp ret(proj1 M)H Cap Al Run)as(_&Room&Fit&_&Keep).
destruct(YcE0 s t hp ret(proj1 M)H Cap Al Run)as(_&Zero).
split;[exact R|apply(fresh_indexed_node_data s t h hp live kinds branch_block Blocks Data);try assumption].
- intros;apply Keep;left;lia.
- apply fresh_cache_domain;[exact Lo|lia|exact Al].
- change 16 with(8*2);rewrite(Zero 2 ltac:(lia));vm_compute;discriminate.
- intros i B;unfold YkY,Qxs.slot_address;replace(32+i*8)with(8*(4+i))by lia;rewrite(Zero(4+i)ltac:(lia)).
change(n2w 0<>hp);intro Eq;subst hp;change(w2n(n2w 0:word64))with 0 in Lo;change sourceBase with 2701131776 in Lo;lia.
Qed.
End QdmM.
Module QdmN.
Import QaTk.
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
Import QN QT QU QQ Qbb Qax.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import Qad QaIk.
Import QaSn Qgh Qzz QaP Qae Qdln QaTv.
Import Parameters SourceSemantics.
Import alignment.
Import QaTw QaTx QaTy Qgh QdmM QaTz.
Theorem fresh_indexed_leaf_data {F}(s t:state 64 F)h hp live kinds nib nlen ptr len ret:mapped s ->Yn s hp ->sourceBase<=w2n hp<=w2n Yy ->aligned 3 hp ->w2n h<=w2n hp ->Yjr(w2n hp)live kinds ->indexed_node_data s h live kinds ->YmM h ptr len ->Ya s(strlit "nib")nib ->Ya s(strlit "nlen")nlen ->Ya s(strlit "vptr")ptr ->Ya s(strlit "vlen")len ->evaluate(Yh guestFn_node_new_leaf,s)=(Some(panSem.Return ret),t) ->ret=ValWord hp/\indexed_node_data t h(fun x=>live x \/x=hp)(Yf9 kinds hp leaf_block).
Proof.
intros M H(Lo&Cap)Al Low Blocks Data Range Ni Nl P L Run.
destruct(YcgN s t h hp live kinds nib nlen ptr len ret M H Cap Low Blocks(proj1 Data)Range Ni Nl P L Run)as(R&V).
assert(Sc:YzK(List.map strlit["nib";"nlen";"vptr";"vlen"])s)by(intros k[<-|[<-|[<-|[<-|[]]]]];eexists;eassumption).
destruct(Y3W s t hp ret(proj1 M)H Cap Sc Run)as(_&Room&Fit&_&Keep).
pose proof(YcgO s t hp nib nlen ptr len ret(proj1 M)H Ni Nl P L Run)as Z.
split;[exact R|apply(fresh_indexed_node_data s t h hp live kinds leaf_block Blocks Data);try assumption].
- intros;apply Keep;left;lia.
- apply fresh_cache_domain;[exact Lo|lia|exact Al].
- rewrite Z;vm_compute;discriminate.
- exact Logic.I.
Qed.
Theorem fresh_indexed_extension_data {F}(s t:state 64 F)h hp live kinds nib nlen child ret:mapped s ->Yn s hp ->sourceBase<=w2n hp<=w2n Yy ->aligned 3 hp ->Yjr(w2n hp)live kinds ->indexed_node_data s h live kinds ->child<>hp ->Ya s(strlit "nib")nib ->Ya s(strlit "nlen")nlen ->Ya s(strlit "child")child ->evaluate(Yh guestFn_node_new_ext,s)=(Some(panSem.Return ret),t) ->ret=ValWord hp/\indexed_node_data t h(fun x=>live x \/x=hp)(Yf9 kinds hp extension_block).
Proof.
intros M H(Lo&Cap)Al Blocks Data Old Ni Nl Ch Run.
destruct(YcgL s t h hp live kinds nib nlen child ret M H Cap Blocks(proj1 Data)Ni Nl Ch Run)as(R&V).
assert(Sc:YzK(List.map strlit["nib";"nlen";"child"])s)by(intros k[<-|[<-|[<-|[]]]];eexists;eassumption).
destruct(YaAQ s t hp ret(proj1 M)H Cap Sc Run)as(_&Room&Fit&_&Keep).
destruct(YcgQ s t hp nib nlen child ret(proj1 M)H Ni Nl Ch Run)as(Z&Edge).
split;[exact R|apply(fresh_indexed_node_data s t h hp live kinds extension_block Blocks Data);try assumption].
- intros;apply Keep;left;lia.
- apply fresh_cache_domain;[exact Lo|lia|exact Al].
- rewrite Z;vm_compute;discriminate.
- rewrite Edge;exact Old.
Qed.
End QdmN.
Module QdmO.
Import QaTk.
Import Base Classical.
Import words.
Import finite_map alist.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QG QN QT QU QbL QJ QaX.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QaZ QQ.
Import lemmas.
Import Qnj.
Import Parameters.
Import Qnj QaP.
Import Parameters.
Import Qnj Qgb.
Import QaX QAn QbL QX0 Qax Qzz QaLt QaLv QaTt QaTz Qgh QaSn QaTp Q3k Qac QdmL QdmN Qdln QdmI.
Local Opaque guestAst evaluate Yi.
Import QaU0.
Theorem tracked_typed_path_leaf_result `{pair_check:DescriptorPairCheck} {F}(start s t:state 64 F)h nib nlen ptr len ret arr count:mapped start ->base_addr start=n2w sourceBase ->reached QG.entry_call start(Yh guestFn_node_new_leaf)s ->YcKO s h nib nlen ->Ya s(strlit "nib")nib ->Ya s(strlit "nlen")nlen ->Ya s(strlit "vptr")ptr ->Ya s(strlit "vlen")len ->YmM h ptr len ->Yhc s arr h count ->w2n arr+16*count<=w2n h ->evaluate(Yh guestFn_node_new_leaf,s)=(Some(panSem.Return ret),t) ->exists r,ret=ValWord r/\typed_returned_node t h r/\Yhc t arr h count.
Proof.
intros M B At Buf Ni Nl Ptr Len Range Descs Room Run.
destruct(YcKU start s t h nib nlen ptr len ret M B At Buf Ni Nl Ptr Len Run)as(r&R&Struct).
destruct(YMN start s(Yh guestFn_node_new_leaf)M B eq_refl At)as(hp&H&Low&Cap&Al).
destruct Buf as(hp0&out&dst&old&sec&live&kinds& (P&_&_&Head&_) &_);rewrite H in P;injection P as<-.
pose proof(path_mapped _ _ _ _ M At)as Ms.
set(empty:=fun _:word64=>False);set(tags:=fun _:word64=>leaf_block).
assert(Blocks:Yjr(w2n hp)empty tags)by(split;[intros n[]|intros a b[]]).
assert(Data:indexed_node_data s h empty tags)by(split;[intros n off[]|split;intros n[]]).
destruct(fresh_indexed_leaf_data s t h hp empty tags nib nlen ptr len ret Ms H(conj Low Cap)Al ltac:(lia)Blocks Data Range Ni Nl Ptr Len Run)as(R' &More).
rewrite R in R';injection R' as<-.
assert(Sc:YzK(List.map strlit["nib";"nlen";"vptr";"vlen"])s)by(intros k[<-|[<-|[<-|[<-|[]]]]];eexists;eassumption).
pose proof(Y3W s t r ret(proj1 Ms)H Cap Sc Run)as Fresh.
exists r;split;[exact R|split;[apply(join_returned_node_fields t h r Struct)|exact(YcgR s t h r arr count 64 ret Fresh Descs Room ltac:(lia))]].
exists(fun x=>empty x \/x=r),(Yf9 tags r leaf_block);split;[right;right;reflexivity|split;[|exact More]].
intros x[[]| ->];unfold Yf9;destruct(decide(r=r))as[_|No];[|congruence].
split;[|exact Logic.I].
rewrite(YcIN s t r nib nlen ptr len ret(proj1 Ms)H Ni Nl Ptr Len Run);reflexivity.
Qed.
End QdmO.
Module QdmP.
Import QaTk.
Import Base Classical.
Import words.
Import finite_map alist.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qaf QG QN QT QU QbL QJ QaX.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QQ.
Import lemmas.
Import Qnj.
Import Parameters.
Import Qnj QaP.
Import Parameters.
Import Qnj Qgb.
Import QaX QAn QbL QRE Qgb QaLt.
Import asm.
Import QaU0 QaLw QaTp Qgh QdmO QdmI QaU1.
Theorem tracked_assigning_typed_path_leaf `{pair_check:DescriptorPairCheck} {F}(start s t:state 64 F)h dst vp vl arr n:mapped start ->base_addr start=n2w sourceBase ->reached QG.entry_call start(panLang.Call(Some(Some(Local,dst),None))(strlit "node_new_leaf")YcKW)s ->YcKV s h ->Ya s(strlit "vptr")vp ->Ya s(strlit "vlen")vl ->YmM h vp vl ->Yhc s arr h n ->w2n arr+16*n<=w2n h ->evaluate(panLang.Call(Some(Some(Local,dst),None))(strlit "node_new_leaf")YcKW,s)=(None,t) ->exists r,Ya t dst r/\typed_returned_node t h r/\Yhc t arr h n.
Proof.
intros M B Site(key&len&level&K&L&Lv&Bound&Buffer)P0 L0 Range V Room E;destruct(Yqm _ _ _ _ _ E)as(vs&pc&ls&rt&v&z&Args&Look&Leaf& ->).
assert(At:reached QG.entry_call start pc(set_locals ls(dec_clock s))).
{ eapply reached_child;[exact Site|apply called_run with(rt:=rt);exists vs;split;[exact Args|split;[exact Look|eapply YA6;exact E]]]. }
unfold YcKW in Args;cbn[extra.OPT_MMAP eval]in Args;rewrite K,Lv,L in Args.
rewrite P0,L0 in Args.
change(Some[ValWord(key+(level+n2w 0))%w;ValWord(len-level)%w;ValWord vp;ValWord vl]=Some vs)in Args.
rewrite(proj1 WORD_ADD_0)in Args;injection Args as<-.
assert(D:FLOOKUP Yi(strlit "node_new_leaf")=Some([(strlit "nib",One);(strlit "nlen",One);(strlit "vptr",One);(strlit "vlen",One)],(Yh guestFn_node_new_leaf,One)))by(vm_compute;reflexivity).
unfold lookup_code in Look;rewrite(YJ _ _(proj1 M)_ _ Site),D in Look.
destruct(_&&_)%bool eqn:Sh in Look;[injection Look as<- <- <-|discriminate Look].
lazymatch type of Leaf with evaluate(_,?en)=_=>set(entry:=en)in*end.
assert(Sc:forall k,List.In k(List.map strlit["nib";"nlen";"vptr";"vlen"]) ->exists w,Ya entry k w).
{ intros k[<-|[<-|[<-|[<-|[]]]]];unfold entry,Ya;cbn[set_locals locals list.ZIP list.MAP List.map];rewrite FLOOKUP_FUPDATE_LIST;eexists;reflexivity. }
assert(Ni:Ya entry(strlit "nib")(key+level)%w/\Ya entry(strlit "nlen")(len-level)%w)by(unfold entry,Ya;cbn[set_locals locals list.ZIP list.MAP List.map];rewrite !FLOOKUP_FUPDATE_LIST;auto).
assert(Pt:Ya entry(strlit "vptr")vp/\Ya entry(strlit "vlen")vl)by(unfold entry,Ya;cbn[set_locals locals list.ZIP list.MAP List.map];rewrite !FLOOKUP_FUPDATE_LIST;auto).
pose proof(YcKQ s h key len(w2n level)Buffer Bound)as Suffix;rewrite n2w_w2n in Suffix.
rewrite<-(word_sub_w2n len level)in Suffix by(apply WORD_LS;exact Bound);rewrite n2w_w2n in Suffix.
destruct(tracked_typed_path_leaf_result start entry z h(key+level)%w(len-level)%w vp vl v arr n M B At Suffix(proj1 Ni) (proj2 Ni) (proj1 Pt) (proj2 Pt)Range V Room Leaf)as(r& -> &Ready).
exists r;split;[unfold Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide _);congruence|exact Ready].
Qed.
End QdmP.
Module QdmQ.
Import QaTk.
Import Base Classical.
Import words.
Import finite_map alist.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qaf QG QN QT QU QbL QJ QaX.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QaZ QaO QaB Qkd QQ.
Import lemmas.
Import Qnj.
Import Parameters.
Import Qnj QaP.
Import Parameters.
Import Qnj QgE QaB QaO Qgb.
Import QaX QAn QaN QbL Qgb QaFe Qa6G QgE QmT QmP QdL QnL QbB Qaj QcZ QaLw QaLx QaU1 QaTt QaTp QaSn QdmP QdmL QdmI QaU2.
Lemma returned_field_snapshot {F}(s:state 64 F)h r:typed_returned_node s h r ->returned_node_fields s h r.
Proof.
intros(hp&live&kinds& (_&_&_&_&_&_&_&_&_&_&_&_&G&_) &Data&Ch).
exists live,kinds;auto.
Qed.
Lemma returned_fields_memory {F}(s t:state 64 F)h r:memory t=memory s ->returned_node_fields s h r ->returned_node_fields t h r.
Proof.
intros W(nodes&tags&Child&Graph&V&Cache&E);exists nodes,tags;split;[exact Child|split;[rewrite W;exact Graph|]].
split;[rewrite W;exact V|split;[rewrite W;exact Cache|unfold Ycel in*;rewrite W;exact E]].
Qed.
Definition tracked_typed_null_row_result `{pair_check:DescriptorPairCheck} {F}(t:state 64 F)h arr count:=exists r,Ya t(strlit "result")r/\(returned_node_fields t h r/\Yhc t arr h count) /\inactive(strlit "go")t.
Lemma tracked_typed_null_relink `{pair_check:DescriptorPairCheck} {F}(s t:state 64 F)h arr count r:code s=Yi ->Ya s(strlit "slot")(n2w 0) ->Ya s(strlit "r")r -> (returned_node_fields s h r/\Yhc s arr h count) ->inactive(strlit "go")s ->evaluate(YUi,s)=(None,t) ->tracked_typed_null_row_result t h arr count.
Proof.
intros C Slot R Ready Z E;rewrite insertion_tail_shape in E;destruct(Ya2 _ _ _ _ E)as(u&Write&Rotate).
unfold Y43 in Write;pose proof(branch_guard s _(n2w 0)(n2w 0)Slot)as G.
rewrite(Yri _ _ _ _ G)in Write;rewrite(YMo _ _ _ _ _ R Write)in Rotate.
lazymatch type of Rotate with evaluate(_,?entry)=_=>set(en:=entry)in*end.
pose proof(Ygp no_reads(@YhH F)Y6E eq_refl en t None C Rotate)as Obs.
exists r;split;[unfold Ya;rewrite(Ybf(strlit "result")Y6E eq_refl _ _ _ Rotate I);unfold en;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity|].
split.
{ destruct Ready as(Fields&V);split;[exact(returned_fields_memory en t h r(f_equal fst Obs)Fields)|].
unfold Yhc in*;assert(W:memory t=memory en)by exact(f_equal fst Obs);rewrite W;exact V. }
unfold inactive,Ya;rewrite(Ybf(strlit "go")Y6E eq_refl _ _ _ Rotate I);unfold en;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact Z.
Qed.
Definition tracked_typed_null_row_step `{pair_check:DescriptorPairCheck} {F}(start:state 64 F)h arr count p:=forall s t,reached QG.entry_call start p s ->Ya s(strlit "node")(n2w 0) ->Ya s(strlit "slot")(n2w 0) ->YcKV s h ->YcgS s h arr count ->evaluate(p,s)=(None,t) ->tracked_typed_null_row_result t h arr count.
Lemma tracked_typed_null_row_decl `{pair_check:DescriptorPairCheck} {F}(start:state 64 F)h arr count k sh e p:k<>strlit "node" ->k<>strlit "slot" ->k<>strlit "go" ->k<>strlit "result" ->k<>strlit "key" ->k<>strlit "klen" ->k<>strlit "level" ->k<>strlit "vptr" ->k<>strlit "vlen" ->tracked_typed_null_row_step start h arr count p ->tracked_typed_null_row_step start h arr count(Dec k sh e p).
Proof.
intros N S G R K L V A B Next s t At Node Slot Own Source E;destruct(YvS _ _ _ _ _ _ _ _ At E)as(v&z&_&Site&Run& ->).
destruct(Next _ _ Site ltac:(unfold Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide _);congruence)ltac:(unfold Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide _);congruence) (YcKY _ _ _ v K L V Own) (YcgT _ _ _ _ _ v A B Source)Run)as(r&Res&Ready&Off).
exists r;split;[now apply Ycy|split;[exact Ready|apply Ycy;assumption]].
Qed.
Theorem tracked_typed_null_indexed_row `{pair_check:DescriptorPairCheck} {F}(start:state 64 F)h arr count:mapped start ->base_addr start=n2w sourceBase ->tracked_typed_null_row_step start h arr count Ydz.
Proof.
intros M B;unfold Ydz,outer_step;cbn[first_loop Yh guestFn__mpt_insert_node body].
do 4(apply tracked_typed_null_row_decl;[discriminate|discriminate|discriminate|discriminate|discriminate|discriminate|discriminate|discriminate|discriminate|]).
intros s t Site Node Slot Own Source E;destruct(Ya2 _ _ _ _ E)as(mid&Reset&Rest);destruct(Ya2 _ _ _ _ Rest)as(last&Choice&Tail).
pose proof(reached_child _ _ _ _ _ _ Site(seq_right_run _ _ _ _ Reset))as SeqSite.
pose proof(reached_child _ _ _ _ _ _ SeqSite(seq_left_run _ _ _))as ChoSite.
destruct(YcZ _ _ _ _ Reset)as(v& [= <-] & ->).
lazymatch type of Choice with evaluate(_,?entry)=_=>set(en:=entry)in*end.
assert(Nd:Ya en(strlit "node")(n2w 0))by(unfold en,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact Node).
pose proof(branch_guard en _(n2w 0)(n2w 0)Nd)as Test;rewrite(Yri _ _ _ _ Test)in Choice.
pose proof(reached_child _ _ _ _ _ _ ChoSite(branch_run _ _ _ en _ Test))as Leaf.
assert(Ref:YcKV en h)by(eapply YcKY;[discriminate|discriminate|discriminate|exact Own]).
assert(Src:YcgS en h arr count)by(unfold en;apply YcgT;[discriminate|discriminate|exact Source]).
destruct Src as(ptr&len&Ptr&Len&Good&V&Room).
destruct(tracked_assigning_typed_path_leaf start en last h(strlit "r")ptr len arr count M B Leaf Ref Ptr Len Good V Room Choice)as(r&R&Typed&Vlast).
pose proof(conj(returned_field_snapshot last h r Typed)Vlast)as Ready.
pose proof(evaluate_code_invariant _ _ _ _ Choice)as Code.
apply(tracked_typed_null_relink last t h arr count r);[rewrite Code;exact(YJ _ _(proj1 M)_ _ Leaf)| |exact R|exact Ready| |exact Tail].
- unfold Ya;lazymatch type of Choice with evaluate(?p,_)=_=>rewrite(Ybf(strlit "slot")p eq_refl _ _ _ Choice I)end;unfold en;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact Slot.
- unfold inactive,Ya;lazymatch type of Choice with evaluate(?p,_)=_=>rewrite(Ybf(strlit "go")p eq_refl _ _ _ Choice I)end;unfold en;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity.
Qed.
End QdmQ.
Module QdmR.
Import QaTk.
Import Base Classical.
Import words.
Import finite_map alist.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QG QN QT QU QbL QJ QaX.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QQ.
Import lemmas.
Import QdO Qnj QiN.
Import Parameters.
Import Qnj QaP.
Import Parameters.
Import Qnj Qgb.
Import QaX QAn QbL Qgb QmT QdL QnL Qa6R QdO Qa1 QfL QaLw QaLx QaU2 QaTt QdmQ QdmL QaU3.
Lemma tracked_one_typed_insertion_row `{pair_check:DescriptorPairCheck} {F}(start s t:state 64 F)h arr count:mapped start ->base_addr start=n2w sourceBase ->reached QG.entry_call start(While YeD Ydz)s ->Ya s(strlit "node")(n2w 0) ->Ya s(strlit "slot")(n2w 0) ->Ya s(strlit "go")(n2w 1) ->YcKV s h ->YcgS s h arr count ->evaluate(While YeD Ydz,s)=(None,t) ->tracked_typed_null_row_result t h arr count.
Proof.
intros M B At Nd Slot Go Own Source E;assert(G:eval s YeD=Some(ValWord(n2w 1)))by(cbn[YeD YvF eval];rewrite Go;reflexivity).
rewrite evaluate_eqn in E;cbn[evaluate_body]in E;rewrite G in E;cbn[bool_decide]in E.
destruct(clock s=?0)eqn:C;[discriminate E|apply N.eqb_neq in C];rewrite fix_clock_evaluate in E.
destruct(evaluate(Ydz,dec_clock s))as[[o|]u]eqn:Row.
- pose proof(YfF Ydz eq_refl _ _ _ Row)as Q;destruct o;try contradiction;discriminate E.
- assert(Site:reached QG.entry_call start Ydz(dec_clock s))by(eapply reached_child;[exact At|eapply while_body_run;[exact G|discriminate|exact C]]).
destruct(tracked_typed_null_indexed_row start h arr count M B(dec_clock s)u Site Nd Slot Own Source Row)as(r&R&Ready&Off).
assert(Stop:eval u YeD=Some(ValWord(n2w 0)))by(unfold inactive,Ya in Off;cbn[YeD YvF eval];rewrite Off;reflexivity).
rewrite evaluate_eqn in E;cbn[evaluate_body]in E;rewrite Stop in E;injection E as<-;exists r;auto.
Qed.
Theorem tracked_typed_empty_insertion `{pair_check:DescriptorPairCheck} {F}(start s t:state 64 F)h arr count ret:mapped start ->base_addr start=n2w sourceBase ->reached QG.entry_call start(Yh guestFn__mpt_insert_node)s ->Ya s(strlit "node")(n2w 0) ->YcKV s h ->YcgS s h arr count ->evaluate(Yh guestFn__mpt_insert_node,s)=(Some(panSem.Return ret),t) ->exists r,ret=ValWord r/\returned_node_fields t h r/\Yhc t arr h count.
Proof.
intros M B At Nd Own Source Run;rewrite insertion_prologue_checked in Run,At;unfold Yb2A,Yb29 in Run,At.
do 3(lazymatch type of Run with evaluate(Dec ?k _ ?e ?q,?en)=_=>let fin:=fresh "after" in destruct(returned_decl _ _ _ _ _ _ _ Run)as(v&fin&Read&BodyRun& ->);injection Read as<-;pose proof(reached_child _ _ _ _ _ _ At(dec_run k One e q en _ eq_refl eq_refl))as Next;clear Run At;rename BodyRun into Run;rename Next into At end).
lazymatch type of Run with evaluate(_,?st)=_=>set(entry:=st)in*end.
unfold Yb28 in Run;rewrite evaluate_eqn in Run;cbn[evaluate_body]in Run;rewrite fix_clock_evaluate in Run.
destruct(evaluate(While YeD Ydz,entry))as[[o|]u]eqn:Loop.
- injection Run as ->_;exact(False_rect _(YfF(While YeD Ydz)eq_refl _ _ _ Loop)).
- pose proof(reached_child _ _ _ _ _ _ At(seq_left_run _ _ _))as Site.
assert(N:Ya entry(strlit "node")(n2w 0))by(unfold entry,Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;exact Nd).
assert(Buf:YcKV entry h)by(unfold entry;apply YcKY;[discriminate|discriminate|discriminate|];apply YcKY;[discriminate|discriminate|discriminate|];apply YcKY;[discriminate|discriminate|discriminate|exact Own]).
assert(Src:YcgS entry h arr count)by(unfold entry;repeat(apply YcgT;[discriminate|discriminate|]);exact Source).
destruct(tracked_one_typed_insertion_row start entry u h arr count M B Site N ltac:(reflexivity)ltac:(reflexivity)Buf Src Loop)as(r&R&Ready&Off).
destruct(Yml u _(Var Local(strlit "result"))r ret R Run)as(-> & ->);exists r;auto.
Qed.
End QdmR.
Module QdmS.
Import QaTk.
Import Base Classical.
Import words.
Import finite_map alist.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qaf QG QN QT QU QbL QJ QaX.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QQ.
Import lemmas.
Import Qnj Qnz.
Import Parameters.
Import Qnj Qt2 Qnz QaP.
Import Parameters.
Import Qnz Qnj Qgb.
Import QaX QAn QbL Qt2 QRE Qgb QdL QY9 QaKw.
Import QaLo QaLt QaLw QaLr QaM0 QaU3 QaU2 QaTt QaTp QdmR QdmL QdmI QaU4.
Lemma tracked_typed_empty_insert_update `{pair_check:DescriptorPairCheck} {F}(start s t:state 64 F)h arr count:mapped start ->base_addr start=n2w sourceBase ->reached QG.entry_call start Ysw s ->Ya s(strlit "m")h ->Ya s(strlit "root")(n2w 0) ->YKP s h ->YcgS s h arr count ->evaluate(Ysw,s)=(None,t) ->exists r,Ya t(strlit "m")h/\Ya t(strlit "root")r/\returned_node_fields t h r/\Yhc t arr h count.
Proof.
intros M B At H Old Own(vp&vl&P&L&Good&V&Room)E;destruct(Yqm _ _ _ _ _ E)as(vs&pc&ls&rt&v&z&Args&Look&Run& ->).
assert(Visit:reached QG.entry_call start pc(set_locals ls(dec_clock s))).
{ eapply reached_child;[exact At|apply called_run with(rt:=rt);exists vs;split;[exact Args|split;[exact Look|eapply YA6;exact E]]]. }
assert(D:FLOOKUP Yi(strlit "_mpt_insert_node")=Some([(strlit "node",One);(strlit "key",One);(strlit "klen",One);(strlit "level",One);(strlit "vptr",One);(strlit "vlen",One)],(Yh guestFn__mpt_insert_node,One)))by(vm_compute;reflexivity).
destruct(YcKP s h Own)as(key&len&Pair&Buffer).
change(OPT_MMAP(eval s)[Var Local(strlit "root");RField 0(Var Local(strlit "nk"));RField 1(Var Local(strlit "nk"));panLang.Const(n2w 0);Var Local(strlit "vptr");Var Local(strlit "vlen")]=Some vs)in Args.
cbn[OPT_MMAP eval]in Args;rewrite Old,Pair in Args.
rewrite P,L in Args;injection Args as<-.
unfold lookup_code in Look;rewrite(YJ _ _(proj1 M)_ _ At),D in Look;destruct(_&&_)%bool in Look;[injection Look as<- <- <-|discriminate Look].
lazymatch type of Run with evaluate(_,?en)=_=>set(entry:=en)in*end.
assert(N:Ya entry(strlit "node")(n2w 0))by(unfold entry,Ya;cbn[set_locals locals list.ZIP list.MAP List.map];rewrite FLOOKUP_FUPDATE_LIST;reflexivity).
assert(Key:YcKV entry h).
{ exists key,len,(n2w 0);unfold entry,Ya;cbn[set_locals locals list.ZIP list.MAP List.map];rewrite !FLOOKUP_FUPDATE_LIST.
split;[reflexivity|split;[reflexivity|split;[reflexivity|split;[apply N.le_0_l|exact Buffer]]]]. }
assert(Src:YcgS entry h arr count).
{ exists vp,vl;split;[|split;[|exact(conj Good(conj V Room))]];unfold entry,Ya;cbn[set_locals locals list.ZIP list.MAP List.map];rewrite FLOOKUP_FUPDATE_LIST;reflexivity. }
destruct(tracked_typed_empty_insertion start entry z h arr count v M B Visit N Key Src Run)as(r& -> &Fields&Keep).
exists r;split;[|split;[|exact(conj Fields Keep)]];unfold Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;[exact H|reflexivity].
Qed.
Lemma tracked_typed_empty_delete_update `{pair_check:DescriptorPairCheck} {F}(start s t:state 64 F)h arr count:mapped start ->base_addr start=n2w sourceBase ->reached QG.entry_call start YyU s ->Ya s(strlit "m")h ->Ya s(strlit "root")(n2w 0) ->Yhc s arr h count ->evaluate(YyU,s)=(None,t) ->exists r,Ya t(strlit "m")h/\Ya t(strlit "root")r/\returned_node_fields t h r/\Yhc t arr h count.
Proof.
intros M B At H Old Own E;destruct(Yqm _ _ _ _ _ E)as(vs&pc&ls&rt&v&z&Args&Look&Run& ->).
assert(Visit:reached QG.entry_call start pc(set_locals ls(dec_clock s))).
{ eapply reached_child;[exact At|apply called_run with(rt:=rt);exists vs;split;[exact Args|split;[exact Look|eapply YA6;exact E]]]. }
change(OPT_MMAP(eval s)Y3q=Some vs)in Args;unfold Y3q in Args.
lazymatch type of Args with OPT_MMAP _[?r;?a;?b;?c]=_=>cbn[OPT_MMAP]in Args;change(eval s r)with(FLOOKUP(locals s)(strlit "root"))in Args;rewrite Old in Args;destruct(eval s a),(eval s b),(eval s c);try discriminate Args;injection Args as<- end.
unfold lookup_code in Look;rewrite(YJ _ _(proj1 M)_ _ At),delete_wrapper_decl in Look;destruct(_&&_)%bool in Look;[injection Look as<- <- <-|discriminate Look].
lazymatch type of Run with evaluate(_,?en)=_=>set(entry:=en)in*end.
assert(N:Ya entry(strlit "node")(n2w 0))by(unfold entry,Ya;cbn[YOm set_locals locals list.ZIP list.MAP List.map];rewrite FLOOKUP_FUPDATE_LIST;reflexivity).
destruct(YcKL entry z v(YJ _ _(proj1 M)_ _ Visit)N Run)as(-> &Mem&G).
exists(n2w 0);split;[|split];try solve[unfold Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;[exact H|reflexivity] ||assumption||reflexivity].
split;[apply null_returned_node_fields|change(Yhc z arr h count);unfold Yhc;rewrite Mem;exact Own].
Qed.
Lemma tracked_typed_empty_path_arm `{pair_check:DescriptorPairCheck} {F}(start s t:state 64 F)h arr count:mapped start ->base_addr start=n2w sourceBase ->reached QG.entry_call start YwZ s ->Ya s(strlit "m")h ->Ya s(strlit "root")(n2w 0) ->YKP s h ->YcgS s h arr count ->evaluate(YwZ,s)=(None,t) ->exists r,Ya t(strlit "m")h/\Ya t(strlit "root")r/\typed_returned_node t h r/\Yhc t arr h count.
Proof.
intros M B Site Handle Root Forest Src E.
pose proof(YcKi start s t h M B Site Handle Root Forest E)as(q&Hw&Q&Tree).
let g:=eval hnf in YwZ in lazymatch g with If ?guard _ _=>change(evaluate(If guard YyU Ysw,s)=(None,t))in E end.
rewrite evaluate_eqn in E;cbn[evaluate_body]in E.
lazymatch type of E with context[eval s ?g]=>set(guard:=g)in*end.
destruct(eval s guard)as[[[w]| |]|]eqn:G;try discriminate E.
assert(Parent:reached QG.entry_call start(If guard YyU Ysw)s)by(exact Site).
pose proof(reached_child _ _ _ _ _ _ Parent(branch_run guard YyU Ysw s w G))as At.
assert(Fields:exists r,Ya t(strlit "m")h/\Ya t(strlit "root")r/\returned_node_fields t h r/\Yhc t arr h count).
{ destruct(negb _)eqn:Side.
- destruct Src as(ptr&len&_&_&_&V&_);exact(tracked_typed_empty_delete_update start s t h arr count M B At Handle Root V E).
- exact(tracked_typed_empty_insert_update start s t h arr count M B At Handle Root Forest Src E). }
destruct Fields as(r&_&R&Data&V);unfold Ya in R,Q;rewrite Q in R;injection R as<-.
exists q;exact(conj Hw(conj Q(conj(join_returned_node_fields t h q Tree Data)V))).
Qed.
End QdmS.
Module QdmT.
Import QaTk.
Import Base Classical.
Import words.
Import finite_map alist.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qaf QG QN QT QU QbL QJ QaX Qad.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QQ.
Import lemmas.
Import Qnj.
Import Parameters.
Import Qnj QaP QqW.
Import Parameters.
Import QqW Qnj Qgb.
Import QaX QAn QbL QX0 Qax Qzz QQc Qgv.
Import QaLO QaQ4 QaTz QaSk QaSn Qac QdmN Qdln QaU5.
Definition tracked_retained_typed_root `{pair_check:DescriptorPairCheck} {F}(s t:state 64 F)h hp live kinds r kind arr count:=exists next more ks,Ydq t h next more ks/\indexed_node_data t h more ks/\Yhc t arr h count/\more r/\ks r=kind/\ (forall n,live n ->more n/\ks n=kinds n) /\(forall key len,Yek s h hp live kinds key len ->Yek t h next more ks key len).
Theorem tracked_tail_typed_extension `{pair_check:DescriptorPairCheck} {F}(start s t:state 64 F)h hp live kinds x y z nib len child arr count ret:let args:=[x;y;z]in let call:=panLang.Call None(strlit "node_new_ext")args in mapped start ->base_addr start=n2w sourceBase ->reached QG.entry_call start call s ->Ydq s h hp live kinds ->Yek s h hp live kinds nib len ->YfI live child ->eval s x=Some(ValWord nib) ->eval s y=Some(ValWord len) ->eval s z=Some(ValWord child) ->indexed_node_data s h live kinds ->Yhc s arr h count ->w2n arr+16*count<=w2n h ->evaluate(call,s)=(Some(panSem.Return ret),t) ->ret=ValWord hp/\tracked_retained_typed_root s t h hp live kinds hp extension_block arr count.
Proof.
intros args call M B At Pool Buf Valid X Y Z Data Descs RoomD E.
destruct(YcJV s t _ args ret E)as(vs&pc&ls&rt&u&A&L&Run&MG).
assert(Tick:clock s<>0).
{ intro Zero;unfold call in E;rewrite evaluate_eqn in E;cbn[evaluate_body]in E;rewrite A,L,Zero in E;discriminate. }
assert(Site:reached QG.entry_call start pc(set_locals ls(dec_clock s))).
{ eapply reached_child;[exact At|apply called_run with(rt:=rt);exists vs;tauto]. }
assert(End:t=set_locals(locals t)u).
{ unfold call in E;rewrite evaluate_eqn in E;cbn[evaluate_body]in E;rewrite A,L,(proj2(N.eqb_neq _ _)Tick),fix_clock_evaluate,Run in E.
destruct(negb _)in E;[discriminate|];injection E as<-;reflexivity. }
unfold args in A;cbn[extra.OPT_MMAP]in A;rewrite X,Y,Z in A;injection A as<-.
assert(D:FLOOKUP Yi(strlit "node_new_ext")=Some([(strlit "nib",One);(strlit "nlen",One);(strlit "child",One)],(Yh guestFn_node_new_ext,One)))by(vm_compute;reflexivity).
unfold lookup_code in L;rewrite(YJ _ _(proj1 M)_ _ At),D in L;destruct(_&&_)%bool in L;[injection L as<- <- <-|discriminate L].
lazymatch type of Run with evaluate(_,?st)=_=>set(entry:=st)in*end.
assert(N:Ya entry(strlit "nib")nib/\Ya entry(strlit "nlen")len/\Ya entry(strlit "child")child).
{ unfold entry,Ya;cbn[set_locals locals list.ZIP list.MAP List.map];rewrite !FLOOKUP_FUPDATE_LIST;repeat split. }
destruct N as(N&Len&Ch).
pose proof Pool as(_&_&_&Heap&_&_&Room&_&_&_&_&Blocks&_).
destruct(YMN start entry(Yh guestFn_node_new_ext)M B eq_refl Site)as(base&PH&Lo&Cap&Al).
change(FLOOKUP(globals s)(strlit "heap_ptr")=Some(ValWord base))in PH;rewrite Heap in PH;injection PH as<-.
pose proof(path_mapped _ _ _ _ M Site)as Me.
assert(Ne:child<>hp).
{ intro Eq;subst child;destruct Valid as[Zero|In];[subst hp;change(2701131776<=0)in Lo;lia|pose proof(proj1 Blocks hp In);pose proof(YkK(kinds hp));lia]. }
destruct(fresh_indexed_extension_data entry u h hp live kinds nib len child ret Me Heap(conj Lo Cap)Al Blocks Data Ne N Len Ch Run)as(_&More).
assert(Sc:YzK(List.map strlit["nib";"nlen";"child"])entry)by(intros k[<-|[<-|[<-|[]]]];eexists;eassumption).
pose proof(YaAQ entry u hp ret(proj1 Me)Heap Cap Sc Run)as Fresh.
pose proof(YcgR entry u h hp arr count 56 ret Fresh Descs RoomD ltac:(lia))as Ds.
destruct(YcYi start entry u h hp live kinds nib len child ret M B Site Pool Buf N Len Ch Valid Run)as(R&P&Buf1).
rewrite End;split;[exact R|exists(Yab hp(n2w 56)),(fun x=>live x \/x=hp),(Yf9 kinds hp extension_block)].
split;[exact P|split;[exact More|split;[exact Ds|split;[right;reflexivity|split]]]].
- unfold Yf9;destruct(decide _);congruence.
- split;[|exact Buf1];intros n In;split;[left;exact In|unfold Yf9;destruct(decide _)as[->|_];[pose proof(proj1 Blocks hp In);pose proof(YkK(kinds hp));lia|reflexivity]].
Qed.
End QdmT.
Module QdmU.
Import QaTk.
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
Import QN QT Qbb Qaa.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QaZ QaIk.
Import QaSn QaSk Qzz QaP Qxs QqZ Qdln.
Import Parameters SourceSemantics.
Import alignment.
Import QaU6 QgX QaU7.
Theorem tracked_write_indexed_child `{pair_check:DescriptorPairCheck} {F}(s t:state 64 F)h(hp:word64)live kinds owner off child arr count:Yjr(w2n hp)live kinds ->live owner ->32<=off ->off+8<=YcY(kinds owner) ->Y2Y kinds live(owner+n2w off)%w ->child<>owner -> (forall a,memory t a=if decide(a=(owner+n2w off)%w)then Word child else memory s a) ->indexed_node_data s h live kinds ->Yhc s arr h count ->w2n arr+16*count<=w2n h ->w2n h<=w2n owner ->indexed_node_data t h live kinds/\Yhc t arr h count.
Proof.
intros Blocks I Lo B Link Ne W(V&Cache&E)Descs Size Low.
pose proof(w2n_lt hp)as Dim;pose proof(proj1 Blocks owner I)as Fo.
assert(Other:forall a,a<>(owner+n2w off)%w ->memory t a=memory s a)by(intros;rewrite W;destruct(decide _);congruence).
assert(Same:forall n k,live n ->k+8<=YcY(kinds n) ->(n+n2w k)%w=(owner+n2w off)%w ->n=owner/\k=off).
{ intros n k J Bound Eq;pose proof(proj1 Blocks n J);apply(f_equal w2n)in Eq;rewrite !Yo in Eq by lia.
destruct(decide(n=owner))as[->|Away];[split;[reflexivity|lia]|destruct(proj2 Blocks n owner J I Away);lia]. }
split.
- split;[exact(YcgV s t hp h(owner+n2w off)%w live kinds Blocks Link Other V)|split].
+intros n J;destruct(Cache n J)as(A&D&Bound);split;[exact A|split;[exact D|]];rewrite Other;[exact Bound|].
intro Eq;destruct(Same n 16 J ltac:(pose proof(YkK(kinds n));lia)Eq);lia.
+intros n J;specialize(E n J);destruct(kinds n)eqn:K;try exact E.
*rewrite W;destruct(decide _)as[Eq|_];[destruct(Same n 48 J ltac:(rewrite K;cbn;lia)Eq)as[->_];exact Ne|exact E].
*intros i Small;unfold YkY,Qxs.slot_address;rewrite W;destruct(decide _)as[Eq|_];[|exact(E i Small)].
destruct(Same n(32+i*8)J ltac:(rewrite K;change(32+i*8+8<=176);lia)Eq)as[->_];exact Ne.
- assert(Older:forall a,w2n a+8<=w2n h ->memory t a=memory s a).
{ intros a Bound;apply Other;intro Eq;apply(f_equal w2n)in Eq;rewrite Yo in Eq by lia;lia. }
intros j J;destruct(Descs j J)as(p&l&P&L&R);exists p,l;unfold YmO in*.
rewrite !Older by(rewrite Yo;pose proof(w2n_lt h);lia);auto.
Qed.
End QdmU.
Module QdmV.
Import QaTk.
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
Import QN QT QU Qbb Qaa.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QaZ QaIk.
Import QaSn Qgh QaSo Qzz QaP QqZ Qdln.
Import Parameters SourceSemantics.
Import alignment.
Import QaU8 Qlv QgX QaU9.
Theorem tracked_replace_indexed_node_data `{pair_check:DescriptorPairCheck} {F}(s u t:state 64 F)h(hp:word64)live kinds node off key vk lk ptr len arr count:Yjr(w2n hp)live kinds ->live node ->YTC(kinds node)=Some off ->indexed_node_data s h live kinds ->YmM h ptr len ->Ya s key node ->Ya s vk ptr ->Ya s lk len ->Yhc s arr h count ->w2n arr+16*count<=w2n h ->w2n h<=w2n node ->evaluate(panLang.Store(increment key(n2w off))(Var Local vk),s)=(None,u) ->evaluate(panLang.Store(increment key(n2w(off+8)))(Var Local lk),u)=(None,t) ->indexed_node_data t h live kinds/\Yhc t arr h count.
Proof.
intros Blocks I Kind(V&Cache&E)Range Node P L Descs Size Low A B.
pose proof(YcgX s u t h hp live kinds node off key vk lk ptr len Blocks I Kind V Range Node P L A B)as New.
destruct(header_store s u key node off(Var Local vk)ptr Node P A)as(Lu&_&W1).
assert(Nu:Ya u key node)by(unfold Ya;rewrite Lu;exact Node).
assert(Lu':Ya u lk len)by(unfold Ya;rewrite Lu;exact L).
destruct(header_store u t key node(off+8)(Var Local lk)len Nu Lu' B)as(_&_&W2).
assert(W:forall a,~Ycds kinds live a ->memory t a=memory s a).
{ intros a No;rewrite W2;destruct(decide _)as[->|_];[exfalso;apply No;exists node,off;auto|].
rewrite W1;destruct(decide _)as[->|_];[exfalso;apply No;exists node,off;auto|reflexivity]. }
assert(G:forall a,Y2Y kinds live a ->memory t a=memory s a)by(intros a Cell;apply W;exact(Yceo hp live kinds h Blocks a Cell)).
split.
- split;[exact New|split].
+intros n In;destruct(Cache n In)as(Al&D&Sz);rewrite W;[auto|exact(YcgY hp live kinds Blocks n In)].
+intros n In;specialize(E n In);destruct(kinds n)eqn:K;try exact E.
*rewrite G;[exact E|exists n;split;[exact In|right;rewrite K;reflexivity]].
*intros i Lim;unfold YkY;rewrite G;[exact(E i Lim)|exists n;split;[exact In|right;rewrite K;exists i;auto]].
- assert(Older:forall a,w2n a+8<=w2n h ->memory t a=memory s a).
{ intros a Hi;pose proof(proj1 Blocks node I);pose proof(YcgW _ _ Kind);pose proof(w2n_lt hp).
rewrite W2;destruct(decide _)as[Eq|_];[apply(f_equal w2n)in Eq;rewrite Yo in Eq by lia;lia|].
rewrite W1;destruct(decide _)as[Eq|_];[apply(f_equal w2n)in Eq;rewrite Yo in Eq by lia;lia|reflexivity]. }
intros j J;destruct(Descs j J)as(p&l&Pj&Lj&Good);exists p,l;unfold YmO in*.
rewrite !Older by(rewrite Yo;pose proof(w2n_lt h);lia);auto.
Qed.
End QdmV.
Module QdmW.
Import QaTk.
Import Base Classical.
Import words.
Import finite_map alist.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qaf QG QN QT QU QbL QJ QaX Qad.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QaZ QaB QQ.
Import lemmas.
Import Qnj.
Import Parameters.
Import Qnj QaP Qxs.
Import Parameters.
Import Qnj QgE QaB QaI Qgb.
Import QaX QAn QaN QbL QX0 Qax Qzz Q4V QQc QaM7 QaM8 QaLR QaKK QaKL QaKJ QaKI QaM9 QER QVn QVu QaTz QaU7 QaU9 QaI Qgh QaSn Qac QdmN QdmU QdmV Qdln QaUA.
Definition tracked_typed_attachment_post `{pair_check:DescriptorPairCheck} {F}(s t:state 64 F)h hp live kinds br arr count:=exists next more ks,Ydq t h next more ks/\indexed_node_data t h more ks/\Yhc t arr h count/\more br/\ks br=branch_block/\locals t=locals s/\ (forall n,live n ->more n/\ks n=kinds n) /\ forall k l,Yek s h hp live kinds k l ->Yek t h next more ks k l.
Theorem tracked_typed_terminal_post `{pair_check:DescriptorPairCheck} {F}(s t:state 64 F)h hp live kinds br v vl ptr size arr count:Ydq s h hp live kinds ->live br ->kinds br=branch_block ->Ya s(strlit "br")br ->Ya s v ptr ->Ya s vl size ->indexed_node_data s h live kinds ->YmM h ptr size ->Yhc s arr h count ->w2n arr+16*count<=w2n h ->evaluate(YcDv(strlit "br")v vl,s)=(None,t) ->tracked_typed_attachment_post s t h hp live kinds br arr count.
Proof.
intros Pool In Kind Br V L Data Range Descs Size Run;pose proof Pool as(out&dst&sec&_&_&_&_&_&_&Above&_&Blocks&Graph&_).
destruct(Ya2 _ _ _ _ Run)as(u&A&B).
destruct(YcJZ s u t(w2n hp)kinds live br(strlit "br")v vl ptr size ltac:(pose proof(w2n_lt hp);lia)Blocks In Kind Graph Br V L A B)as(Post&G&Loc&Away).
assert(W:QaP.YvZ(QaM4.YcKr br[160;168])(memory s)(memory t)).
{ intros a No;apply Away;intro Eq;apply No;[exists 160|exists 168];split;try exact Eq;cbn;tauto. }
assert(Off:forall off,List.In off[160;168] ->off+8<=YcY(kinds br) /\(Yuj(kinds br)->off<>32/\off<>40)).
{ intros off[<-|[<-|[]]];rewrite Kind;split;[cbn;lia|intros;split;discriminate|cbn;lia|intros;split;discriminate]. }
destruct(YcKx s t h hp live kinds br[160;168]_ Pool In Off Run G Post W)as(End&Keep).
destruct(tracked_replace_indexed_node_data s u t h hp live kinds br 160(strlit "br")v vl ptr size arr count Blocks In ltac:(rewrite Kind;reflexivity)Data Range Br V L Descs Size ltac:(specialize(Above br In);lia)A B)as(New&KeepD).
exists hp,live,kinds;split;[exact End|split;[exact New|split;[exact KeepD|]]];split;[exact In|split;[exact Kind|split;[exact Loc|split;[auto|exact Keep]]]].
Qed.
Theorem tracked_typed_attached_paths `{pair_check:DescriptorPairCheck} {F}(start s t:state 64 F)h hp live kinds br lf k l v vl key len ptr size arr count:mapped start ->base_addr start=n2w sourceBase ->reached QG.entry_call start(YcDu lf k l v vl)s ->Ydq s h hp live kinds ->live br ->kinds br=branch_block ->Ya s(strlit "br")br ->Ya s k key ->Ya s l len ->Ya s v ptr ->Ya s vl size ->lf<>strlit "br" ->lf<>k ->len<>n2w 0 ->Yek s h hp live kinds key len ->indexed_node_data s h live kinds ->YmM h ptr size ->Yhc s arr h count ->w2n arr+16*count<=w2n h ->evaluate(YcDu lf k l v vl,s)=(None,t) ->tracked_typed_attachment_post s t h hp live kinds br arr count.
Proof.
intros M B At Pool In Kind Br K L V VL FB FK Nz Buf Data Range Descs Size Run.
destruct(YBz _ _ _ _ _ _ _ _ _ At Run)as(vs&pc&ls&rt&ret&z&u&Args&Look&Enter&Alloc&_&Site&Write& ->).
cbn[YcDt extra.OPT_MMAP eval]in Args;rewrite K,L,V,VL in Args;injection Args as<-.
assert(D:FLOOKUP Yi(strlit "node_new_leaf")=Some(List.map(fun k=>(strlit k,One))["nib";"nlen";"vptr";"vlen"],(Yh guestFn_node_new_leaf,One)))by(vm_compute;reflexivity).
unfold lookup_code in Look;rewrite(YJ _ _(proj1 M)_ _ At),D in Look;destruct(_&&_)%bool in Look;[injection Look as<- <- <-|discriminate Look].
lazymatch type of Alloc with evaluate(_,?st)=_=>set(en:=st)in*end.
assert(A:Ya en(strlit "nib")(key+n2w 1)%w/\Ya en(strlit "nlen")(len-n2w 1)%w/\Ya en(strlit "vptr")ptr/\Ya en(strlit "vlen")size).
{ unfold en,Ya;cbn[set_locals locals list.ZIP list.MAP List.map];rewrite !FLOOKUP_FUPDATE_LIST;repeat split;f_equal;try word_ring. }
destruct A as(Ni&Ln&Pt&Sz).
pose proof Pool as(_&_&_&H&_&_&Room&_&_&Above&_&Blocks&_).
destruct(YMN start en(Yh guestFn_node_new_leaf)M B eq_refl Enter)as(base&H0&Lo&Cap&Al).
change(FLOOKUP(globals s)(strlit "heap_ptr")=Some(ValWord base))in H0;rewrite H in H0;injection H0 as<-.
pose proof(path_mapped _ _ _ _ M Enter)as Me.
destruct(fresh_indexed_leaf_data en z h hp live kinds _ _ ptr size ret Me H(conj Lo Cap)Al ltac:(lia)Blocks Data Range Ni Ln Pt Sz Alloc)as(_&More).
assert(Sc:YzK(List.map strlit["nib";"nlen";"vptr";"vlen"])en)by(intros name[<-|[<-|[<-|[<-|[]]]]];eexists;eassumption).
pose proof(Y3W en z hp ret(proj1 Me)H Cap Sc Alloc)as Fresh.
pose proof(YcgR en z h hp arr count 64 ret Fresh Descs Size ltac:(lia))as Dz.
destruct(YcKw start en z h hp live kinds _ _ ptr size ret M B Enter Pool(YcL1 s h hp live kinds key len Nz Buf)Ni Ln Pt Sz Alloc)as(-> &New&Keep).
lazymatch type of Write with evaluate(_,?st)=_=>set(after:=st)in*end.
assert(Keys:Ya after lf hp/\Ya after(strlit "br")br/\Ya after k key).
{ unfold after,Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;repeat destruct(decide _);intuition congruence. }
destruct Keys as(Leaf&N&Key).
destruct(Keep key len Buf)as((Alt&_) &_);destruct Alt as[Bad|(Fit&Bytes)];[contradiction|].
assert(Pos:0<w2n len)by(destruct(N.eq_dec(w2n len)0)as[Z|];[exfalso;apply Nz;rewrite<-(n2w_w2n len),Z;reflexivity|lia]).
specialize(Bytes 0 Pos);rewrite(proj1 WORD_ADD_0)in Bytes.
destruct(Yboh after key Bytes)as(i&I&Byte).
pose proof(YcDr after _ _ br key i N Key Byte)as Addr.
pose proof Pool as(out&dst&sec&_&_&_&_&_&_&_&_& (FitOld&_) &_).
assert(Old:forall n,live n ->Yf9 kinds hp leaf_block n=kinds n).
{ intros n Hn;unfold Yf9;destruct(decide _)as[->|];[|reflexivity];specialize(FitOld _ Hn);destruct(kinds hp);cbn in FitOld;lia. }
destruct(YcKy after u h(Yab hp(n2w 64))(fun x=>live x \/x=hp)(Yf9 kinds hp leaf_block)br i hp _(Var Local lf)New(or_introl In) (eq_trans(Old br In)Kind)I(or_intror(or_intror eq_refl))Addr Leaf Write)as(Post&Frame).
pose proof New as(_&_&_&_&_&_&_&_&_&_&_&Blocks' &_).
pose proof(YbQ after u _(Var Local lf)_ hp Addr Leaf Write)as(_&Stored&Else).
assert(Cells:forall a,memory u a=if decide(a=Qxs.slot_address br i)then Word hp else memory after a)by(intros;destruct(decide _)as[->|Ne];[exact Stored|apply Else;exact Ne]).
pose proof(Old br In)as BrKind;rewrite Kind in BrKind.
destruct(tracked_write_indexed_child after u h(Yab hp(n2w 64))(fun x=>live x \/x=hp)(Yf9 kinds hp leaf_block)br(32+i*8)hp arr count Blocks' (or_introl In)ltac:(lia)ltac:(rewrite BrKind;change(32+i*8+8<=176);lia)ltac:(exists br;split;[left;exact In|right;rewrite BrKind;exists i;auto])ltac:(intro Eq;subst br;specialize(FitOld hp In);rewrite Kind in FitOld;change(w2n hp+176<=w2n hp)in FitOld;lia)Cells More Dz Size ltac:(specialize(Above br In);lia))as(Final&Dend).
exists(Yab hp(n2w 64)),(fun x=>live x \/x=hp),(Yf9 kinds hp leaf_block).
split;[exact Post|split;[exact Final|split;[exact Dend|]]];split;[left;exact In|split;[rewrite Old by exact In;exact Kind|split]].
- destruct(Ybm _ _ _ _ Write)as(Loc&_);unfold YcU;cbn[locals set_locals];rewrite Loc;unfold after;cbn[set_var set_locals locals];apply YbUp.
- split;[intros n Hn;split;[left|apply Old];exact Hn|intros k' l' Buffer;exact(Frame k' l'(Keep k' l' Buffer))].
Qed.
Theorem tracked_typed_split_step `{pair_check:DescriptorPairCheck} {F}(start s t:state 64 F)h hp live kinds br lf k l v vl key len ptr size arr count:mapped start ->base_addr start=n2w sourceBase ->reached QG.entry_call start(YXz lf k l v vl)s ->Ydq s h hp live kinds ->live br ->kinds br=branch_block ->Ya s(strlit "br")br ->Ya s k key ->Ya s l len ->Ya s v ptr ->Ya s vl size ->lf<>strlit "br" ->lf<>k ->Yek s h hp live kinds key len ->indexed_node_data s h live kinds ->YmM h ptr size ->Yhc s arr h count ->w2n arr+16*count<=w2n h ->evaluate(YXz lf k l v vl,s)=(None,t) ->tracked_typed_attachment_post s t h hp live kinds br arr count.
Proof.
intros M B At Pool In Kind Br K L V VL FB FK Buf Data Range Descs Size Run.
pose proof(branch_guard s l len(n2w 0)L)as G;unfold YXz in At,Run.
destruct(bool_decide(len=n2w 0))eqn:Z.
- rewrite(Yri _ _ _ _ G)in Run;exact(tracked_typed_terminal_post s t h hp live kinds br v vl ptr size arr count Pool In Kind Br V VL Data Range Descs Size Run).
- rewrite(Ym8 _ _ _ _ G)in Run;pose proof(reached_child _ _ _ _ _ _ At(branch_run _ _ _ _ _ G))as Side.
eapply(tracked_typed_attached_paths start s t h hp live kinds br lf k l v vl key len ptr size arr count);try eassumption.
intro E;assert(T:bool_decide(len=n2w 0)=true)by(apply bool_decide_spec;exact E);congruence.
Qed.
End QdmW.
Module QdmX.
Import QaTk.
Import Base Classical.
Import words.
Import finite_map alist.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qaf QG QN QT QU QbL QJ QaX Qad.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QQ.
Import lemmas.
Import Qnj.
Import Parameters.
Import Qnj QaP.
Import Parameters.
Import Qnj Qgb.
Import QaX QAn QbL QX0 Qzz QQc QdF QaM7 QaKL QJP QaD QaKO QaUA QaSn QaTz QaTw Qac QdmW Qdln QdmM QaUB.
Lemma tracked_typed_named_step `{pair_check:DescriptorPairCheck} {F}(start s t:state 64 F)h hp live kinds br lf k l v vl arr count:mapped start ->base_addr start=n2w sourceBase ->reached QG.entry_call start(YXz lf k l v vl)s ->Ydq s h hp live kinds ->live br ->kinds br=branch_block ->Ya s(strlit "br")br ->lf<>strlit "br" ->lf<>k ->YcgZ s h hp live kinds k l v vl ->indexed_node_data s h live kinds ->Yhc s arr h count ->w2n arr+16*count<=w2n h ->evaluate(YXz lf k l v vl,s)=(None,t) ->tracked_typed_attachment_post s t h hp live kinds br arr count.
Proof.
intros M B Site P In Kind Br FB FK(key&len&ptr&size&K&L&V&VL&Buf&Range)Data Desc Size Run.
exact(tracked_typed_split_step start s t h hp live kinds br lf k l v vl key len ptr size arr count M B Site P In Kind Br K L V VL FB FK Buf Data Range Desc Size Run).
Qed.
Theorem tracked_two_leaf_typed_paths `{pair_check:DescriptorPairCheck} {F}(start s t:state 64 F)h hp live kinds arr count ret:mapped start ->base_addr start=n2w sourceBase ->reached QG.entry_call start split_body s ->Ydq s h hp live kinds ->YcgZ s h hp live kinds(strlit "k1")(strlit "l1")(strlit "v1")(strlit "vl1") ->YcgZ s h hp live kinds(strlit "k2")(strlit "l2")(strlit "v2")(strlit "vl2") ->indexed_node_data s h live kinds ->Yhc s arr h count ->w2n arr+16*count<=w2n h ->evaluate(split_body,s)=(Some(panSem.Return ret),t) ->ret=ValWord hp/\exists next more ks,Ydq t h next more ks/\indexed_node_data t h more ks/\Yhc t arr h count/\more hp/\ks hp=branch_block/\ (forall n,live n ->more n/\ks n=kinds n) /\forall key len,Yek s h hp live kinds key len ->Yek t h next more ks key len.
Proof.
intros M B At Pool First Second Data Descs Size Run.
destruct(YrJ _ _ _ _ _ _ _ _ _ _ At Run)as(vs&pc&ls&rt&val&z&u&Args&Look&Enter&Alloc&_&Site&Tail& ->).
assert(D:FLOOKUP Yi(strlit "node_new_branch")=Some([],(Yh guestFn_node_new_branch,One)))by(vm_compute;reflexivity).
change(lookup_code(code s)(strlit "node_new_branch")vs=Some(pc,(ls,rt)))in Look.
unfold lookup_code in Look;rewrite(YJ _ _(proj1 M)_ _ At),D in Look;destruct(_&&_)%bool in Look;[injection Look as<- <- <-|discriminate Look].
lazymatch type of Alloc with evaluate(_,?st)=_=>set(en:=st)in*end.
pose proof Pool as(_&_&_&Heap&_&_&Room&_&_&_&_&Blocks&_).
destruct(YMN start en(Yh guestFn_node_new_branch)M B eq_refl Enter)as(base&PH&Lo&Cap&Al).
change(FLOOKUP(globals s)(strlit "heap_ptr")=Some(ValWord base))in PH;rewrite Heap in PH;injection PH as<-.
pose proof(path_mapped _ _ _ _ M Enter)as Me.
destruct(fresh_indexed_branch_data en z h hp live kinds val Me Heap(conj Lo Cap)Al Blocks Data Alloc)as(_&NewData).
pose proof(YaGn en z hp val(proj1 Me)Heap Cap Al Alloc)as Fresh.
pose proof(YcgR en z h hp arr count 176 val Fresh Descs Size ltac:(lia))as Dz.
destruct(YcKv start en z h hp live kinds val M B Enter Pool Alloc)as(-> &New&Keep).
lazymatch type of Tail with evaluate(_,?st)=_=>set(entry:=st)in*end.
assert(Loc:forall name w,name<>strlit "br" ->Ya s name w ->Ya entry name w).
{ intros name w Ne W;unfold entry,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide _);congruence. }
assert(Br:Ya entry(strlit "br")hp)by(unfold entry,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity).
set(one:=YXz(strlit "lf1")(strlit "k1")(strlit "l1")(strlit "v1")(strlit "vl1")).
set(two:=YXz(strlit "lf2")(strlit "k2")(strlit "l2")(strlit "v2")(strlit "vl2")).
change(evaluate(Seq one(Seq two(panLang.Return(Var Local(strlit "br")))),entry)=(Some(panSem.Return ret),u))in Tail.
change(reached QG.entry_call start(Seq one(Seq two(panLang.Return(Var Local(strlit "br")))))entry)in Site.
destruct(YaE one _ entry u ret eq_refl Tail)as(x&A&T1).
destruct(YaE two _ x u ret eq_refl T1)as(y&B2&End).
pose proof(reached_child _ _ _ _ _ _ Site(seq_left_run _ _ _))as At1.
pose proof(reached_child _ _ _ _ _ _ Site(seq_right_run _ _ _ _ A))as Rest.
pose proof(reached_child _ _ _ _ _ _ Rest(seq_left_run _ _ _))as At2.
set(h0:=Yab hp(n2w 176));set(live0:=fun n=>live n \/n=hp);set(ks0:=Yf9 kinds hp branch_block).
assert(R:live0 hp)by(right;reflexivity).
assert(T:ks0 hp=branch_block)by(unfold ks0,Yf9;destruct(decide _);congruence).
assert(F1:YcgZ entry h h0 live0 ks0(strlit "k1")(strlit "l1")(strlit "v1")(strlit "vl1")).
{ eapply Ycga;[exact First| |exact Keep];intros name w[<-|[<-|[<-|[<-|[]]]]];apply Loc;discriminate. }
assert(F2:YcgZ entry h h0 live0 ks0(strlit "k2")(strlit "l2")(strlit "v2")(strlit "vl2")).
{ eapply Ycga;[exact Second| |exact Keep];intros name w[<-|[<-|[<-|[<-|[]]]]];apply Loc;discriminate. }
destruct(tracked_typed_named_step start entry x h h0 live0 ks0 hp _ _ _ _ _ arr count M B At1 New R T Br ltac:(discriminate)ltac:(discriminate)F1 NewData Dz Size A)as(h1&live1&ks1&P1&Data1&Desc1&R1&T1' &L1&Old1&Keep1).
assert(Bx:Ya x(strlit "br")hp)by(unfold Ya;rewrite L1;exact Br).
assert(X2:YcgZ x h h1 live1 ks1(strlit "k2")(strlit "l2")(strlit "v2")(strlit "vl2")).
{ eapply Ycga;[exact F2| |exact Keep1];intros name w _ W;unfold Ya;rewrite L1;exact W. }
destruct(tracked_typed_named_step start x y h h1 live1 ks1 hp _ _ _ _ _ arr count M B At2 P1 R1 T1' Bx ltac:(discriminate)ltac:(discriminate)X2 Data1 Desc1 Size B2)as(h2&live2&ks2&P2&Data2&Desc2&R2&T2&L2&Old2&Keep2).
assert(By:Ya y(strlit "br")hp)by(unfold Ya;rewrite L2;exact Bx).
rewrite evaluate_eqn in End;cbn[evaluate_body eval]in End;rewrite By in End;destruct(_<=?_)in End;[injection End as<- <-|discriminate].
split;[reflexivity|exists h2,live2,ks2;split;[exact P2|split;[exact Data2|split;[exact Desc2|]]];split;[exact R2|split;[exact T2|split]]].
- intros n H;destruct(Old1 n(or_introl H))as(I&K);destruct(Old2 n I)as(J&L);split;[exact J|rewrite L,K].
unfold ks0,Yf9;destruct(decide _)as[->|];[|reflexivity].
destruct Pool as(out&dst&sec&_&_&_&_&_&_&_&_& (Fit&_) &_);specialize(Fit _ H);destruct(kinds hp);cbn in Fit;lia.
- intros key len Buf;exact(Keep2 key len(Keep1 key len(Keep key len Buf))).
Qed.
End QdmX.
Module QdmY.
Import QaTk.
Import Base Classical.
Import words.
Import finite_map alist.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qaf QG QN QT QU QbL QJ QaX.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QaZ QQ.
Import lemmas.
Import Qtj Qnj.
Import Parameters.
Import Qnj QaP.
Import Parameters.
Import Qnj Qgb.
Import QaX QAn QbL Qzz QQc QJP QaKO QaLQ QaLP Qdb QaMD Qa7S QfL QaU5 QaUB Qgh QaSn QdmT QdmX Qdln QaUC.
Theorem tracked_typed_leaf_split_end `{pair_check:DescriptorPairCheck} {F}(start s t:state 64 F)h hp live kinds nib pl child arr count ret:mapped start ->base_addr start=n2w sourceBase ->reached QG.entry_call start YYA s ->Ydq s h hp live kinds ->Yek s h hp live kinds nib pl ->live child ->Ya s(strlit "ek")nib ->Ya s(strlit "pl")pl ->Ya s(strlit "br")child ->indexed_node_data s h live kinds ->Yhc s arr h count ->w2n arr+16*count<=w2n h ->evaluate(YYA,s)=(Some(panSem.Return ret),t) ->exists r k,ret=ValWord r/\(r=child \/r=hp) /\tracked_retained_typed_root s t h hp live kinds r k arr count.
Proof.
intros M B At Pool Buf Valid X Y Z Data Descs Room E.
let p:=eval hnf in YYA in lazymatch p with Seq(If ?g ?c panLang.Skip)?k=>set(guard:=g);set(call:=c);set(last:=k)end.
change(evaluate(Seq(If guard call panLang.Skip)last,s)=(Some(panSem.Return ret),t))in E.
assert(Direct:evaluate(last,s)=(Some(panSem.Return ret),t) ->exists r k,ret=ValWord r/\(r=child \/r=hp) /\tracked_retained_typed_root s t h hp live kinds r k arr count).
{ intro R;destruct(Yml s t(Var Local(strlit "br"))child ret Z R)as(-> & ->);exists child,(kinds child);split;[reflexivity|split;[left;reflexivity|]];exists hp,live,kinds;split;[exact Pool|split;[exact Data|split;[exact Descs|split;[exact Valid|auto 6]]]]. }
pose proof E as Choice;rewrite evaluate_eqn in Choice;cbn[evaluate_body]in Choice;rewrite fix_clock_evaluate,(evaluate_eqn(If _ _ _))in Choice;cbn[evaluate_body]in Choice.
destruct(eval s guard)as[[[w]| |]|]eqn:G;try discriminate Choice.
pose proof(reached_child _ _ _ _ _ _ At(seq_left_run(If guard call panLang.Skip)last s))as AtIf.
pose proof(reached_child _ _ _ _ _ _ AtIf(branch_run guard call panLang.Skip s w G))as Side.
destruct(negb _)eqn:Sel in Choice,Side.
- destruct(Yb9K s t guard(strlit "node_new_ext")_ last ret E)as[Tail|R];[|now apply Direct].
destruct(tracked_tail_typed_extension start s t h hp live kinds _ _ _ nib pl child arr count ret M B Side Pool Buf(or_intror Valid)X Y Z Data Descs Room Tail)as(R&P);exists hp,extension_block;exact(conj R(conj(or_intror eq_refl)P)).
- rewrite(evaluate_eqn panLang.Skip)in Choice;exact(Direct Choice).
Qed.
Theorem tracked_typed_leaf_split_binding `{pair_check:DescriptorPairCheck} {F}(start s t:state 64 F)h hp live kinds ek el rk rl pl ptr size node arr count ret:mapped start ->base_addr start=n2w sourceBase ->reached QG.entry_call start YcJX s ->Ydq s h hp live kinds ->Yek s h hp live kinds ek el ->Yek s h hp live kinds rk rl ->Ya s(strlit "ek")ek ->Ya s(strlit "el")el ->Ya s(strlit "rk")rk ->Ya s(strlit "rl")rl ->Ya s(strlit "pl")pl ->Ya s(strlit "vptr")ptr ->Ya s(strlit "vlen")size ->w2n pl<=w2n el ->w2n pl<=w2n rl ->live node ->kinds node=leaf_block ->Ya s(strlit "node")node ->indexed_node_data s h live kinds ->YmM h ptr size ->Yhc s arr h count ->w2n arr+16*count<=w2n h ->evaluate(YcJX,s)=(Some(panSem.Return ret),t) ->exists r k,ret=ValWord r/\w2n hp<=w2n r/\tracked_retained_typed_root s t h hp live kinds r k arr count.
Proof.
intros M B At Pool Old Incoming Ek El Rk Rl Pl V VL B1 B2 In Kind Node Data Range Desc Room E.
let p:=eval hnf in YcJX in lazymatch p with DecCall _ _ _ ?args _=>set(es:=args)end.
change(evaluate(DecCall(strlit "br")One(strlit "_create_branch_from_two_leaves")es YYA,s)=(Some(panSem.Return ret),t))in E.
destruct(YrJ _ _ _ _ _ _ _ _ _ _ At E)as(vs&pc&ls&rt&val&z&u&Args&Look&Enter&Run&_&Site&End& ->).
let a:=eval hnf in es in lazymatch a with[?k;?l;?v;?vl;?k2;?l2;?v2;?vl2]=>change(extra.OPT_MMAP(eval s)[k;l;v;vl;k2;l2;v2;vl2]=Some vs)in Args;cbn[extra.OPT_MMAP]in Args;destruct(eval s v)as[vp|]eqn:P;[|repeat destruct(eval s _)in Args;discriminate Args];destruct(eval s vl)as[vn|]eqn:Sz;[|repeat destruct(eval s _)in Args;discriminate Args]end.
destruct(Yg4 _ _ _ P)as(oldp& ->);destruct(Yg4 _ _ _ Sz)as(oldsz& ->).
assert(LoadedValue:forall off val,eval s(panLang.Load One(increment(strlit "node")(n2w off)))=Some(ValWord val) ->val=theWord(memory s(node+n2w off)%w)).
{ intros off word Read;destruct(memory s(node+n2w off)%w)as[w]eqn:Cell;pose proof(Yxc s node off w(ValWord word)Node Cell Read)as Eq;injection Eq as<-;reflexivity. }
pose proof(LoadedValue 48 oldp P)as OldP;pose proof(LoadedValue 56 oldsz Sz)as OldL.
assert(OldRange:YmM h oldp oldsz).
{ rewrite OldP,OldL;exact(proj2(proj2(proj1 Data node 48 In ltac:(rewrite Kind;reflexivity)))). }
cbn[eval extra.OPT_MMAP]in Args;rewrite Ek,El,Rk,Rl,Pl,V,VL in Args.
change(Some[ValWord(ek+(pl+n2w 0))%w;ValWord(el-pl)%w;ValWord oldp;ValWord oldsz;ValWord(rk+(pl+n2w 0))%w;ValWord(rl-pl)%w;ValWord ptr;ValWord size]=Some vs)in Args;rewrite(proj1 WORD_ADD_0)in Args;injection Args as<-.
assert(D:FLOOKUP Yi(strlit "_create_branch_from_two_leaves")=Some(List.map(fun k=>(strlit k,One))["k1";"l1";"v1";"vl1";"k2";"l2";"v2";"vl2"],(split_body,One)))by(vm_compute;reflexivity).
unfold lookup_code in Look;rewrite(YJ _ _(proj1 M)_ _ At),D in Look;destruct(_&&_)%bool in Look;[injection Look as<- <- <-|discriminate Look].
lazymatch type of Run with evaluate(_,?st)=_=>set(en:=st)in*end.
assert(F1:YcgZ en h hp live kinds(strlit "k1")(strlit "l1")(strlit "v1")(strlit "vl1")).
{ exists(ek+pl)%w,(el-pl)%w,oldp,oldsz;unfold en,Ya;cbn[set_locals locals list.ZIP list.MAP List.map];rewrite !FLOOKUP_FUPDATE_LIST;split;[reflexivity|split;[reflexivity|split;[reflexivity|split;[reflexivity|exact(conj(Y87 s h hp live kinds ek el pl Old B1)OldRange)]]]]. }
assert(F2:YcgZ en h hp live kinds(strlit "k2")(strlit "l2")(strlit "v2")(strlit "vl2")).
{ exists(rk+pl)%w,(rl-pl)%w,ptr,size;unfold en,Ya;cbn[set_locals locals list.ZIP list.MAP List.map];rewrite !FLOOKUP_FUPDATE_LIST;split;[reflexivity|split;[reflexivity|split;[reflexivity|split;[reflexivity|exact(conj(Y87 s h hp live kinds rk rl pl Incoming B2)Range)]]]]. }
destruct(tracked_two_leaf_typed_paths start en z h hp live kinds arr count val M B Enter Pool F1 F2 Data Desc Room Run)as(-> &next&more&ks&Post&MoreData&MoreDesc&Live&ChildKind&Grow&Keep).
lazymatch type of End with evaluate(_,?st)=_=>set(after:=st)in*end.
assert(Loc:Ya after(strlit "ek")ek/\Ya after(strlit "pl")pl/\Ya after(strlit "br")hp).
{ unfold after,Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;auto. }
destruct Loc as(X&Y&Z).
destruct(tracked_typed_leaf_split_end start after u h next more ks ek pl hp arr count ret M B Site Post(Keep ek pl(YcLB s h hp live kinds ek el pl Old B1))Live X Y Z MoreData MoreDesc Room End)as(r&k&R&Age&nh&final&tags&Pf&Df&Vf&Member&Kr&Grow2&Keep2).
assert(Bound:w2n hp<=w2n r)by(destruct Age as[->| ->];[lia|destruct Post as(_&_&_&_&_&_&_&_&_&_&_&Blocks&_);pose proof(proj1 Blocks hp Live);lia]).
exists r,k;split;[exact R|split;[exact Bound|]];exists nh,final,tags;split;[exact Pf|split;[exact Df|split;[exact Vf|]]];split;[exact Member|split;[exact Kr|split]].
- intros n Member0;destruct(Grow n Member0)as(V1&K1);destruct(Grow2 n V1)as(V2&K2);split;[exact V2|congruence].
- intros a l Buf;exact(Keep2 _ _(Keep _ _ Buf)).
Qed.
End QdmY.
Module QdmZ.
Import QaTk.
Import Base Classical.
Import words.
Import finite_map alist.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QU QbL QJ QaX.
Open Scope N_scope.
Local Opaque guestAst evaluate Yi.
Import QaZ.
Import lemmas.
Import Qsd Qnj.
Import Parameters.
Import Qnj Quu QaP.
Import Parameters.
Import Qnj Qgb.
Import QaX QAn QbL Qzz QaD QaKx Qsd Qax QaL0 QvG QaM4 QaR7 QQc QaU9 QaU5 QaSn Qgh QdmV QdmT Qdln QaUD.
Lemma tracked_indexed_memory_frame `{pair_check:DescriptorPairCheck} {F}(s t:state 64 F)h live kinds arr count:memory t=memory s ->indexed_node_data s h live kinds ->Yhc s arr h count ->indexed_node_data t h live kinds/\Yhc t arr h count.
Proof.
intros W(V&Cache&E)D;split;[split;[rewrite W;exact V|split;[rewrite W;exact Cache|unfold Ycel in*;rewrite W;exact E]]|unfold Yhc;rewrite W;exact D].
Qed.
Theorem tracked_returning_leaf_types `{pair_check:DescriptorPairCheck} {F}(s t:state 64 F)h(hp:word64)live kinds n ptr len arr count ret:code s=Yi ->Ya s(strlit "node")n ->Ya s(strlit "vptr")ptr ->Ya s(strlit "vlen")len ->Yjr(w2n hp)live kinds ->live n ->kinds n=leaf_block ->indexed_node_data s h live kinds ->YmM h ptr len ->Yhc s arr h count ->w2n arr+16*count<=w2n h ->w2n h<=w2n n ->evaluate(YPO,s)=(Some(panSem.Return ret),t) ->indexed_node_data t h live kinds/\Yhc t arr h count.
Proof.
intros C Nd P L Blocks In Kind Data Range Descs Room Low Run;apply YcIa in Run.
destruct(Ybc _ _ _ _ _ _ _ _ Run)as(vs&pc&ls&rt&v&z&u&Args&Look&Compare&Tail& ->).
apply YcIa in Tail;rewrite C in Look.
pose proof(YPI(strlit "memeq")eq_refl vs pc ls rt Look(set_locals ls(dec_clock s))z _ C Compare)as Obs.
lazymatch type of Tail with evaluate(_,?en)=_=>set(entry:=en)in*end.
assert(Gz:memory entry=memory s)by(exact(f_equal fst Obs)).
assert(V:forall k w,k<>strlit "eq" ->Ya s k w ->Ya entry k w).
{ intros k w Ne W;unfold entry,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide _);congruence. }
destruct(tracked_indexed_memory_frame s entry h live kinds arr count Gz Data Descs)as(De&Ve).
unfold YcIU in Tail.
lazymatch type of Tail with evaluate(Seq ?p ?q,_)=_=>destruct(YaE p q entry u ret eq_refl Tail)as(m&A&Rest)end.
lazymatch type of Rest with evaluate(Seq ?p ?q,_)=_=>destruct(YaE p q m u ret eq_refl Rest)as(fin&B&End)end.
apply return_state in End;subst u.
exact(tracked_replace_indexed_node_data entry m fin h hp live kinds n 48(strlit "node")(strlit "vptr")(strlit "vlen")ptr len arr count Blocks In ltac:(rewrite Kind;reflexivity)De Range(V(strlit "node")n ltac:(discriminate)Nd)(V(strlit "vptr")ptr ltac:(discriminate)P)(V(strlit "vlen")len ltac:(discriminate)L)Ve Room Low A B).
Qed.
Theorem tracked_typed_matched_leaf `{pair_check:DescriptorPairCheck} {F}(s t:state 64 F)h hp live kinds n ptr len arr count ret:code s=Yi ->Ydq s h hp live kinds ->live n ->kinds n=leaf_block ->Ya s(strlit "node")n ->Ya s(strlit "vptr")ptr ->Ya s(strlit "vlen")len ->indexed_node_data s h live kinds ->YmM h ptr len ->Yhc s arr h count ->w2n arr+16*count<=w2n h ->evaluate(YPO,s)=(Some(panSem.Return ret),t) ->ret=ValWord n/\tracked_retained_typed_root s t h hp live kinds n leaf_block arr count.
Proof.
intros C Pool In K Nd P L Data Range Descs Room E;pose proof Pool as(_&_&_&_&_&_&_&_&_&Above&_&Blocks&Graph&_).
pose proof(w2n_lt hp)as Limit;pose proof(proj1 Blocks n In)as Fit;rewrite K in Fit;cbn[YcY]in Fit.
destruct(YcIb s t(w2n hp)kinds live n ptr len ret C ltac:(lia)Blocks In K Graph Nd P L E)as(R&G&Post).
destruct(YcIc s t n ptr len ret C Nd P L E)as(_&_&Frame).
assert(Offs:forall off,List.In off[48;56] ->off+8<=YcY(kinds n) /\(Q4V.Yuj(kinds n) ->off<>32/\off<>40)).
{ intros off[<-|[<-|[]]];rewrite K;split;[cbn;lia|intros;split;discriminate|cbn;lia|intros;split;discriminate]. }
assert(W:QaP.YvZ(YcKr n[48;56])(memory s)(memory t)).
{ intros a No;apply Frame;intro Eq;apply No;[exists 48|exists 56];split;[cbn;tauto|exact Eq|cbn;tauto|exact Eq]. }
destruct(YcaX s t h hp live kinds n[48;56]YPO _ Pool In Offs E G Post W)as(Pt&Keep).
destruct(tracked_returning_leaf_types s t h hp live kinds n ptr len arr count ret C Nd P L Blocks In K Data Range Descs Room ltac:(specialize(Above n In);lia)E)as(New&Ds).
split;[exact R|exists hp,live,kinds;split;[exact Pt|split;[exact New|split;[exact Ds|]]];split;[exact In|split;[exact K|auto]]].
Qed.
End QdmZ.
Module Qdma.
Import QaTk.
Import Base Classical.
Import words.
Import finite_map alist.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qaf QG QN QT QU QbL QJ QaX.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QQ.
Import lemmas.
Import Qtj Qsd Qnj.
Import Parameters.
Import Qnj QaP.
Import Parameters.
Import Qnj Qgb.
Import QaX QAn QbL Qzz Q4V QaLl QQc QJP QaME Qa6I Qa6H QaMF QBA QaML QvG QaUC QaU5 QaUD QaSn Qgh QdmY QdmT QdmZ Qdln QaUE.
Theorem tracked_typed_leaf_prefix `{pair_check:DescriptorPairCheck} {F}(start s t:state 64 F)h hp live kinds ek el rk rl ptr size node arr count ret:mapped start ->base_addr start=n2w sourceBase ->reached QG.entry_call start Y1T s ->Ydq s h hp live kinds ->Yek s h hp live kinds ek el ->Yek s h hp live kinds rk rl ->Ya s(strlit "ek")ek ->Ya s(strlit "el")el ->Ya s(strlit "rk")rk ->Ya s(strlit "rl")rl ->Ya s(strlit "vptr")ptr ->Ya s(strlit "vlen")size ->live node ->kinds node=leaf_block ->Ya s(strlit "node")node ->indexed_node_data s h live kinds ->YmM h ptr size ->Yhc s arr h count ->w2n arr+16*count<=w2n h ->evaluate(Y1T,s)=(Some(panSem.Return ret),t) ->exists r k,ret=ValWord r/\w2n hp<=w2n r/\tracked_retained_typed_root s t h hp live kinds r k arr count.
Proof.
intros M B At Pool Old Incoming Ek El Rk Rl V VL Live Knd Node Data Range Descs Room E.
destruct(YrJ _ _ _ _ _ _ _ _ _ _ At E)as(vs&pc&ls&rt&val&z&u&Args&Look&Enter&Run&_&Site&End& ->).
pose proof(YJ _ _(proj1 M)_ _ At)as C;rewrite C in Look.
pose proof(YPI(strlit "common_prefix_length")eq_refl vs pc ls rt Look(set_locals ls(dec_clock s))z _ C Run)as Obs.
change(extra.OPT_MMAP(eval s)[Var Local(strlit "ek");Var Local(strlit "el");Var Local(strlit "rk");Var Local(strlit "rl")]=Some vs)in Args.
cbn[extra.OPT_MMAP eval]in Args;rewrite Ek,El,Rk,Rl in Args;injection Args as<-.
unfold lookup_code in Look;rewrite Qa6I.prefix_decl in Look;destruct(_&&_)%bool in Look;[injection Look as<- <- <-|discriminate Look].
lazymatch type of Run with evaluate(_,?st)=_=>set(en:=st)in*end.
assert(Al:Ya en(strlit "al")el/\Ya en(strlit "bl")rl)by(unfold en,Ya;cbn[set_locals locals list.ZIP list.MAP List.map];rewrite !FLOOKUP_FUPDATE_LIST;auto).
destruct(Yb1N en z el rl val C(proj1 Al)(proj2 Al)Run)as(pl& -> &B1&B2).
lazymatch type of End with evaluate(_,?st)=_=>set(after:=st)in*end.
pose proof(evaluate_invariants _ _ _ _ Run)as(D&_&BE&_).
destruct(YRe s after h hp live kinds(f_equal fst Obs)(f_equal snd Obs)D BE)as(P&K).
assert(Params:Ya after(strlit "ek")ek/\Ya after(strlit "el")el/\Ya after(strlit "rk")rk/\Ya after(strlit "rl")rl/\Ya after(strlit "pl")pl/\Ya after(strlit "vptr")ptr/\Ya after(strlit "vlen")size)by(unfold after,Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;auto 8).
destruct Params as(X&Y&U&V0&Z&P0&L0).
assert(Nd:Ya after(strlit "node")node)by(unfold after,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact Node).
destruct(tracked_indexed_memory_frame s after h live kinds arr count(f_equal fst Obs)Data Descs)as(Da&Va).
destruct(tracked_typed_leaf_split_binding start after u h hp live kinds ek el rk rl pl ptr size node arr count ret M B Site(P Pool)(K _ _ Old)(K _ _ Incoming)X Y U V0 Z P0 L0 B1 B2 Live Knd Nd Da Range Va Room End)as(r&kind&R&Age&nh&more&ks&Pf&Df&Vf&In&Kind&Grow&Keep).
exists r,kind;split;[exact R|split;[exact Age|]];exists nh,more,ks;split;[exact Pf|split;[exact Df|split;[exact Vf|]]];split;[exact In|split;[exact Kind|split;[exact Grow|intros a l Buf;exact(Keep _ _(K _ _ Buf))]]].
Qed.
Theorem tracked_insert_typed_leaf `{pair_check:DescriptorPairCheck} {F}(start s t:state 64 F)h hp live kinds node rk rl ptr size arr count ret:mapped start ->base_addr start=n2w sourceBase ->reached QG.entry_call start(Yh guestFn__insert_into_leaf)s ->Ydq s h hp live kinds ->live node ->kinds node=leaf_block ->node<>n2w 0 ->Yek s h hp live kinds rk rl ->Ya s(strlit "node")node ->Ya s(strlit "rk")rk ->Ya s(strlit "rl")rl ->Ya s(strlit "vptr")ptr ->Ya s(strlit "vlen")size ->indexed_node_data s h live kinds ->YmM h ptr size ->Yhc s arr h count ->w2n arr+16*count<=w2n h ->evaluate(Yh guestFn__insert_into_leaf,s)=(Some(panSem.Return ret),t) ->exists r k,ret=ValWord r/\(r=node \/w2n hp<=w2n r) /\tracked_retained_typed_root s t h hp live kinds r k arr count.
Proof.
intros M B At Pool In Kind Nz Incoming N Rk Rl V VL Data Range Descs Room E.
pose proof Pool as(out&dst&sec&_&_&_&_&_&_&_&_&_&Graph&Paths&High).
pose proof(proj1(Graph node In))as Tag;rewrite Kind in Tag.
destruct(memory s(node+n2w 32)%w)as[ek]eqn:K;destruct(memory s(node+n2w 40)%w)as[el]eqn:L.
assert(Path:Yuj(kinds node))by(left;exact Kind).
assert(Old:Yek s h hp live kinds ek el)by(split;[eapply YcK8;eassumption|exact(High node In Path ek el K L)]).
destruct(declaration_return_frame _ _ _ _ _ _ _ _ _ At E)as(v&u&A&_&At1&E1& ->).
pose proof(Yxc s node 32 ek v N K A)as ->.
set(a:=set_var(strlit "ek")(ValWord ek)s)in*.
assert(Na:Ya a(strlit "node")node)by(unfold a,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact N).
destruct(declaration_return_frame _ _ _ _ _ _ _ _ _ At1 E1)as(v&z&A2&_&Site&Run& ->).
pose proof(Yxc a node 40 el v Na L A2)as ->.
lazymatch type of Run with evaluate(_,?x)=_=>set(en:=x)in*end.
assert(Ls:Ya en(strlit "node")node/\Ya en(strlit "ek")ek/\Ya en(strlit "el")el/\Ya en(strlit "rk")rk/\Ya en(strlit "rl")rl/\Ya en(strlit "vptr")ptr/\Ya en(strlit "vlen")size).
{ unfold en,a,Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;auto 9. }
destruct Ls as(Nd&Ek&El&X&Y&P&Ln).
change(evaluate(Seq YPO Y1T,en)=(Some(panSem.Return ret),z))in Run.
change(reached QG.entry_call start(Seq YPO Y1T)en)in Site.
pose proof(YJ _ _(proj1 M)_ _ Site)as C.
rewrite evaluate_eqn in Run;cbn[evaluate_body]in Run;rewrite fix_clock_evaluate in Run.
destruct(evaluate(YPO,en))as[[r|]mid]eqn:Probe.
- injection Run as -> <-;exists node,leaf_block;destruct(tracked_typed_matched_leaf en mid h hp live kinds node ptr size arr count ret C Pool In Kind Nd P Ln Data Range Descs Room Probe)as(R&New);exact(conj R(conj(or_introl eq_refl)New)).
- destruct(YcLU en mid C Probe)as(Mem&G&Loc).
pose proof(evaluate_invariants _ _ _ _ Probe)as(D&_&BE&_).
destruct(YRe en mid h hp live kinds Mem G D BE)as(PoolAfter&KeyAfter).
pose proof(reached_child _ _ _ _ _ _ Site(seq_right_run _ _ _ _ Probe))as Next.
assert(Args:Ya mid(strlit "ek")ek/\Ya mid(strlit "el")el/\Ya mid(strlit "rk")rk/\Ya mid(strlit "rl")rl/\Ya mid(strlit "vptr")ptr/\Ya mid(strlit "vlen")size)by(unfold Ya;rewrite Loc;auto 7).
destruct Args as(X1&Y1&X2&Y2&V1&V2).
assert(Nm:Ya mid(strlit "node")node)by(unfold Ya;rewrite Loc;exact Nd).
destruct(tracked_indexed_memory_frame en mid h live kinds arr count Mem Data Descs)as(Dm&Vm).
destruct(tracked_typed_leaf_prefix start mid z h hp live kinds ek el rk rl ptr size node arr count ret M B Next(PoolAfter Pool)(KeyAfter _ _ Old)(KeyAfter _ _ Incoming)X1 Y1 X2 Y2 V1 V2 In Kind Nm Dm Range Vm Room Run)as(r&tag&R&Age&nh&more&ks&Pf&Df&Vf&Member&Kr&Grow&Keep).
exists r,tag;split;[exact R|split;[right;exact Age|]];exists nh,more,ks;split;[exact Pf|split;[exact Df|split;[exact Vf|]]];split;[exact Member|split;[exact Kr|split;[exact Grow|intros a0 l Buf;exact(Keep _ _(KeyAfter _ _ Buf))]]].
Qed.
End Qdma.
Module Qdmb.
Import QaTk.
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
Import QN QT QU Qbb.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QaZ QaIk.
Import QaSn QaSk Qzz QaP Qxs QqZ Qdln.
Import Parameters SourceSemantics.
Import alignment.
Import QaU6 QaKE QLr QGo QaCl QaUF.
Theorem invalidate_indexed_node {F}(s t:state 64 F)h(hp:word64)live kinds node:code s=Yi ->Yjr(w2n hp)live kinds ->live node ->Ya s(strlit "node")node ->indexed_node_data s h live kinds ->evaluate(YYu,s)=(None,t) ->indexed_node_data t h live kinds.
Proof.
intros C Blocks In N(Val&Cache&Edges)Run;split;[exact(YcgU s t hp h node live kinds C Blocks In N Val Run)|].
split.
- intros n I;destruct(Cache n I)as(A&D&Len);split;[exact A|split;[exact D|]].
rewrite(proj2(Ybia s t node C N Run));destruct(decide _);[vm_compute;discriminate|exact Len].
- assert(W:forall n off,live n ->32<=off ->off+8<=YcY(kinds n) ->memory t(n+n2w off)%w=memory s(n+n2w off)%w).
{ intros n off I Lo Hi;pose proof(proj1 Blocks node In);pose proof(proj1 Blocks n I);pose proof(YkK(kinds node));pose proof(w2n_lt hp).
apply(YcDj s t node n(YcY(kinds n))off C N Run);try lia.
destruct(decide(node=n))as[Eq|Ne];[left;exact Eq|right;unfold Ybef;destruct(proj2 Blocks node n In I Ne);lia]. }
intros n I;specialize(Edges n I);destruct(kinds n)eqn:K;try exact Edges.
+rewrite W;[exact Edges|exact I|lia|rewrite K;cbn;lia].
+intros i B;unfold YkY,Qxs.slot_address;rewrite W;[exact(Edges i B)|exact I|lia|rewrite K;change(32+i*8+8<=176);lia].
Qed.
End Qdmb.
Module Qdmc.
Import QaTk.
Import Base Classical.
Import words.
Import finite_map alist.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qaf QG QN QT QU QbL QJ QaX.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QaZ QaB Qkd QQ.
Import lemmas.
Import Qtj Qnj.
Import Parameters.
Import Qnj QaP.
Import Parameters.
Import Qnj QgE QaB Qgb.
Import QaX QAn QbL Qzz QQc QRE Qgb Qa6F QQr Qtj QaMN QaUE QaUF QaU5 QaSn Qgh QaSk Qdma Qdmb QdmT Qdln QaUG.
Lemma tracked_assign_typed_leaf `{pair_check:DescriptorPairCheck} {F}(start s t:state 64 F)h hp live kinds node dst x y vp vl rk rl ptr size arr count:let args:=[Var Local(strlit "node");x;y;vp;vl]in let call:=panLang.Call(Some(Some(Local,dst),None))(strlit "_insert_into_leaf")args in mapped start ->base_addr start=n2w sourceBase ->reached QG.entry_call start call s ->Ydq s h hp live kinds ->live node ->kinds node=leaf_block ->node<>n2w 0 ->Ya s(strlit "node")node ->Yek s h hp live kinds rk rl ->eval s x=Some(ValWord rk) ->eval s y=Some(ValWord rl) ->eval s vp=Some(ValWord ptr) ->eval s vl=Some(ValWord size) ->indexed_node_data s h live kinds ->YmM h ptr size ->Yhc s arr h count ->w2n arr+16*count<=w2n h ->evaluate(call,s)=(None,t) ->exists r tag,Ya t dst r/\(r=node \/w2n hp<=w2n r) /\tracked_retained_typed_root s t h hp live kinds r tag arr count.
Proof.
intros args call M B At Pool In Kind Nz N Buf X Y V VL Data Range Descs Room E.
destruct(Yqm _ _ _ _ _ E)as(vs&pc&ls&rt&v&z&Args&L&Run& ->).
assert(Site:reached QG.entry_call start pc(set_locals ls(dec_clock s))).
{ eapply reached_child;[exact At|apply called_run with(rt:=rt);exists vs;split;[exact Args|split;[exact L|eapply YA6;exact E]]]. }
unfold args in Args;cbn[extra.OPT_MMAP]in Args;change(eval s(Var Local(strlit "node")))with(FLOOKUP(locals s)(strlit "node"))in Args;rewrite N in Args.
rewrite X,Y,V,VL in Args;injection Args as<-.
assert(D:FLOOKUP Yi(strlit "_insert_into_leaf")=Some(List.map(fun k=>(strlit k,One))["node";"rk";"rl";"vptr";"vlen"],(Yh guestFn__insert_into_leaf,One)))by(vm_compute;reflexivity).
unfold lookup_code in L;rewrite(YJ _ _(proj1 M)_ _ At),D in L;destruct(_&&_)%bool eqn:Sh in L;[injection L as<- <- <-|discriminate L].
lazymatch type of Run with evaluate(_,?st)=_=>set(en:=st)in*end.
assert(Params:Ya en(strlit "node")node/\Ya en(strlit "rk")rk/\Ya en(strlit "rl")rl/\Ya en(strlit "vptr")ptr/\Ya en(strlit "vlen")size).
{ unfold en,Ya;cbn[set_locals locals list.ZIP list.MAP List.map];rewrite !FLOOKUP_FUPDATE_LIST;auto. }
destruct Params as(Nd&K&Ln&P&Sz).
destruct(tracked_insert_typed_leaf start en z h hp live kinds node rk rl ptr size arr count v M B Site Pool In Kind Nz Buf Nd K Ln P Sz Data Range Descs Room Run)as(r&tag& -> &Age&Post).
exists r,tag;split;[unfold Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide _);congruence|exact(conj Age Post)].
Qed.
Theorem tracked_typed_leaf_dispatch `{pair_check:DescriptorPairCheck} {F}(start s t:state 64 F)h hp live kinds node key len level ptr size arr count:mapped start ->base_addr start=n2w sourceBase ->reached QG.entry_call start Yrb s ->Ydq s h hp live kinds ->live node ->kinds node=leaf_block ->node<>n2w 0 ->Ya s(strlit "node")node ->Yek s h hp live kinds(key+level)%w(len-level)%w ->YkE s key len level ptr size ->indexed_node_data s h live kinds ->YmM h ptr size ->Yhc s arr h count ->w2n arr+16*count<=w2n h ->evaluate(Yrb,s)=(None,t) ->exists r tag,Ya t(strlit "r")r/\(r=node \/w2n hp<=w2n r) /\tracked_retained_typed_root s t h hp live kinds r tag arr count/\ (forall k w,k<>strlit "r" ->k<>strlit "k" ->Ya s k w ->Ya t k w).
Proof.
intros M B At Pool In Kind Nz N Buf(Ky&Ln&Le&V&VL)Data Range Descs Room E;pose proof Pool as(out&dst&sec&_&_&_&_&_&_&_&_&_&Graph&_);pose proof(proj1(Graph node In))as Tag;rewrite Kind in Tag;change(theWord(memory s node)=n2w 1)in Tag;pose proof(YJ _ _(proj1 M)_ _ At)as C.
pose proof(branch_guard s _ node(n2w 0)N)as G;destruct(bool_decide(node=n2w 0))eqn:Eq;[apply bool_decide_spec in Eq;contradiction|].
let p:=eval hnf in Yrb in lazymatch p with If ?g ?yes ?no=>change(evaluate(If g yes no,s)=(None,t))in E;pose proof(reached_child _ _ _ _ _ _ At(branch_run g yes no s _ G))as AtK end.
rewrite(Ym8 _ _ _ _ G)in E;destruct(YvS _ _ _ _ _ _ _ _ AtK E)as(val&z&Read&Inner&Run& ->).
assert(Cell:memory s(node+n2w 0)%w=Word(n2w 1)).
{ rewrite(proj1 WORD_ADD_0),<-Tag;destruct(memory s node);reflexivity. }
pose proof(Yxc s node 0(n2w 1)val N Cell Read)as ->.
lazymatch type of Run with evaluate(_,?st)=_=>set(en:=st)in*end.
destruct(Ya2 _ _ _ _ Run)as(x&Reject&Rest).
assert(K:Ya en(strlit "k")(n2w 1))by reflexivity.
destruct(YcGm en x(n2w 1)C K Reject)as(_& ->).
pose proof(reached_child _ _ _ _ _ _ Inner(seq_right_run _ _ _ _ Reject))as AtSeq.
destruct(Ya2 _ _ _ _ Rest)as(u&W&Choice).
pose proof(reached_child _ _ _ _ _ _ AtSeq(seq_right_run _ _ _ _ W))as AtIf.
assert(Ne:Ya en(strlit "node")node)by(unfold en,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact N).
destruct(YcLW en u h hp live kinds node C Pool In Ne W)as(Post&Loc&KeepBuf).
assert(Nu:Ya u(strlit "node")node)by(unfold Ya;rewrite Loc;exact Ne).
assert(Ku:Ya u(strlit "k")(n2w 1))by(unfold Ya;rewrite Loc;exact K).
pose proof(branch_guard u _(n2w 1)(n2w 1)Ku)as Test;rewrite(Yri _ _ _ _ Test)in Choice.
pose proof(reached_child _ _ _ _ _ _ AtIf(branch_run _ _ _ u _ Test))as Call.
assert(Args:YkE u key len level ptr size).
{ unfold YkE,Ya;rewrite Loc;unfold en;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;auto. }
destruct Args as(Uk&Ul&Ue&Uv&Uvl).
assert(X:eval u(Op asm.Add[Var Local(strlit "key");Var Local(strlit "level")])=Some(ValWord(key+level)%w))by(cbn[eval extra.OPT_MMAP];rewrite Uk,Ue;cbn;rewrite(proj1 WORD_ADD_0);reflexivity).
assert(Y:eval u(Op asm.Sub[Var Local(strlit "klen");Var Local(strlit "level")])=Some(ValWord(len-level)%w))by(cbn[eval extra.OPT_MMAP];rewrite Ul,Ue;reflexivity).
pose proof Pool as(_&_&_&_&_&_&_&_&_&Above&_&Blocks&_).
pose proof(invalidate_indexed_node en u h hp live kinds node C Blocks In Ne Data W)as Du.
pose proof(proj1 Blocks node In)as Fit;pose proof(YkK(kinds node))as Minimum;pose proof(w2n_lt hp)as Limit.
pose proof(Ycgb en u h arr count node C Ne Descs Room ltac:(specialize(Above node In);lia)ltac:(lia)W)as Vu.
destruct(tracked_assign_typed_leaf start u z h hp live kinds node(strlit "r")_ _ _ _ _ _ ptr size arr count M B Call Post In Kind Nz Nu(KeepBuf _ _ Buf)X Y Uv Uvl Du Range Vu Room Choice)as(r&tag&R&Age&nh&more&ks&Pf&Df&Vf&Member&KindR&Grow&Bf).
exists r,tag;split;[apply Ycy;[discriminate|exact R]|split;[exact Age|split]].
{ exists nh,more,ks;split;[exact Pf|split;[exact Df|split;[exact Vf|]]];split;[exact Member|split;[exact KindR|split;[exact Grow|intros a l H;exact(Bf _ _(KeepBuf _ _ H))]]]. }
intros k w Kr Kk H;apply Ycy;[congruence|].
destruct(Yqm _ _ _ _ _ Choice)as(vs&pc&ls&rt&v&fin&_&_&_& ->).
unfold Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE,Loc;unfold en;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;repeat destruct(decide _);congruence.
Qed.
End Qdmc.
Module Qdmd.
Import QaTk.
Import Base Classical.
Import words.
Import finite_map alist.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qaf QG QN QT QU QbL QJ QaX.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QaZ QaB Qkd QQ.
Import lemmas.
Import QdO Qnj QiN.
Import Parameters.
Import Qnj QaP.
Import Parameters.
Import Qnj QaB Qgb.
Import QaX QAn QbL Qzz QQc Qgb QaMN QmT QmP QdL QnL QbB Qa6R QdO Qa1 QfL QaUG QaU2 QaTt QaSn Qgh Qdmc QdmQ QdmL Qdln QaUH.
Theorem tracked_typed_leaf_root_row `{pair_check:DescriptorPairCheck} {F}(start s t:state 64 F)h hp live kinds node key len level ptr size arr count:mapped start ->base_addr start=n2w sourceBase ->reached QG.entry_call start Ydz s ->Ya s(strlit "node")node ->Ya s(strlit "slot")(n2w 0) ->Ydq s h hp live kinds ->live node ->kinds node=leaf_block ->node<>n2w 0 ->Yek s h hp live kinds(key+level)%w(len-level)%w ->YkE s key len level ptr size ->indexed_node_data s h live kinds ->YmM h ptr size ->Yhc s arr h count ->w2n arr+16*count<=w2n h ->evaluate(Ydz,s)=(None,t) ->tracked_typed_null_row_result t h arr count.
Proof.
intros M B At N Sl Pool In Kind Nz Buf(K&L&Lv&V&VL)Data Range Descs Room E.
unfold Ydz,outer_step in At,E;cbn[first_loop Yh guestFn__mpt_insert_node body]in At,E.
do 4(let v:=fresh "v" in let u:=fresh "u" in let Next:=fresh "Next" in let Body:=fresh "Body" in destruct(YvS _ _ _ _ _ _ _ _ At E)as(v&u&_&Next&Body& ->);clear At E;rename Next into At;rename Body into E).
destruct(Ya2 _ _ _ _ E)as(mid&Reset&Rest);destruct(Ya2 _ _ _ _ Rest)as(last&Choice&Tail).
pose proof(reached_child _ _ _ _ _ _ At(seq_right_run _ _ _ _ Reset))as SeqSite.
pose proof(reached_child _ _ _ _ _ _ SeqSite(seq_left_run _ _ _))as ChoSite.
destruct(YcZ _ _ _ _ Reset)as(vr& [= <-] & ->).
lazymatch type of Choice with evaluate(_,?entry)=_=>set(en:=entry)in*end.
assert(Params:Ya en(strlit "node")node/\Ya en(strlit "slot")(n2w 0) /\YkE en key len level ptr size).
{ unfold en,YkE,Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;auto 8. }
destruct Params as(Nd&Slot&Keys).
destruct(tracked_typed_leaf_dispatch start en last h hp live kinds node key len level ptr size arr count M B ChoSite Pool In Kind Nz Nd Buf Keys Data Range Descs Room Choice)as(r&tag&R&_& (next&more&ks&Pnew&Dnew&Vnew&Member&_) &Keep).
pose proof(evaluate_code_invariant _ _ _ _ Choice)as Code.
assert(Ready:returned_node_fields last h r/\Yhc last arr h count)by(split;[apply returned_field_snapshot;exists next,more,ks;exact(conj Pnew(conj Dnew(or_intror Member)))|exact Vnew]).
destruct(tracked_typed_null_relink last _ h arr count r ltac:(rewrite Code;exact(YJ _ _(proj1 M)_ _ ChoSite)) (Keep(strlit "slot") (n2w 0)ltac:(discriminate)ltac:(discriminate)Slot)R Ready(Keep(strlit "go") (n2w 0)ltac:(discriminate)ltac:(discriminate)eq_refl)Tail)as(root&Res&Post&Off).
exists root;split;[repeat apply Ycy;try discriminate;exact Res|split;[exact Post|unfold inactive in*;repeat apply Ycy;try discriminate;exact Off]].
Qed.
Lemma tracked_one_typed_leaf_row `{pair_check:DescriptorPairCheck} {F}(start s t:state 64 F)h hp live kinds node key len level ptr size arr count:mapped start ->base_addr start=n2w sourceBase ->reached QG.entry_call start(While YeD Ydz)s ->Ya s(strlit "node")node ->Ya s(strlit "slot")(n2w 0) ->Ya s(strlit "go")(n2w 1) ->Ydq s h hp live kinds ->live node ->kinds node=leaf_block ->node<>n2w 0 ->Yek s h hp live kinds(key+level)%w(len-level)%w ->YkE s key len level ptr size ->indexed_node_data s h live kinds ->YmM h ptr size ->Yhc s arr h count ->w2n arr+16*count<=w2n h ->evaluate(While YeD Ydz,s)=(None,t) ->tracked_typed_null_row_result t h arr count.
Proof.
intros M B At Nd Slot Go Pool In Kind Nz Buf Keys Data Range Descs Room E;assert(G:eval s YeD=Some(ValWord(n2w 1)))by(cbn[YeD YvF eval];rewrite Go;reflexivity).
rewrite evaluate_eqn in E;cbn[evaluate_body]in E;rewrite G in E;cbn[bool_decide]in E.
destruct(clock s=?0)eqn:C;[discriminate E|apply N.eqb_neq in C];rewrite fix_clock_evaluate in E.
destruct(evaluate(Ydz,dec_clock s))as[[o|]u]eqn:Row.
- pose proof(YfF Ydz eq_refl _ _ _ Row)as Q;destruct o;try contradiction;discriminate E.
- assert(Site:reached QG.entry_call start Ydz(dec_clock s))by(eapply reached_child;[exact At|eapply while_body_run;[exact G|discriminate|exact C]]).
destruct(tracked_typed_leaf_root_row start(dec_clock s)u h hp live kinds node key len level ptr size arr count M B Site Nd Slot Pool In Kind Nz Buf Keys Data Range Descs Room Row)as(r&R&Ready&Off).
assert(Stop:eval u YeD=Some(ValWord(n2w 0)))by(unfold inactive,Ya in Off;cbn[YeD YvF eval];rewrite Off;reflexivity).
rewrite evaluate_eqn in E;cbn[evaluate_body]in E;rewrite Stop in E;injection E as<-;exists r;auto.
Qed.
Theorem tracked_typed_leaf_root_insertion `{pair_check:DescriptorPairCheck} {F}(start s t:state 64 F)h hp live kinds node key len level ptr size arr count ret:mapped start ->base_addr start=n2w sourceBase ->reached QG.entry_call start(Yh guestFn__mpt_insert_node)s ->Ya s(strlit "node")node ->Ydq s h hp live kinds ->live node ->kinds node=leaf_block ->node<>n2w 0 ->Yek s h hp live kinds(key+level)%w(len-level)%w ->YkE s key len level ptr size ->indexed_node_data s h live kinds ->YmM h ptr size ->Yhc s arr h count ->w2n arr+16*count<=w2n h ->evaluate(Yh guestFn__mpt_insert_node,s)=(Some(panSem.Return ret),t) ->exists r,ret=ValWord r/\returned_node_fields t h r/\Yhc t arr h count.
Proof.
intros M B At Nd Pool In Kind Nz Buf Keys Data Range Descs Room Run;rewrite insertion_prologue_checked in Run,At;unfold Yb2A,Yb29 in Run,At.
do 3(lazymatch type of Run with evaluate(Dec ?k _ ?e ?q,?en)=_=>let fin:=fresh "after" in destruct(returned_decl _ _ _ _ _ _ _ Run)as(v&fin&Read&BodyRun& ->);injection Read as<-;pose proof(reached_child _ _ _ _ _ _ At(dec_run k One e q en _ eq_refl eq_refl))as Next;clear Run At;rename BodyRun into Run;rename Next into At end).
lazymatch type of Run with evaluate(_,?st)=_=>set(entry:=st)in*end.
unfold Yb28 in Run;rewrite evaluate_eqn in Run;cbn[evaluate_body]in Run;rewrite fix_clock_evaluate in Run.
destruct(evaluate(While YeD Ydz,entry))as[[o|]u]eqn:Loop.
- injection Run as ->_;exact(False_rect _(YfF(While YeD Ydz)eq_refl _ _ _ Loop)).
- pose proof(reached_child _ _ _ _ _ _ At(seq_left_run _ _ _))as Site.
assert(N:Ya entry(strlit "node")node)by(unfold entry,Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;exact Nd).
assert(Args:YkE entry key len level ptr size)by(unfold entry,YkE,Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;exact Keys).
destruct(tracked_one_typed_leaf_row start entry u h hp live kinds node key len level ptr size arr count M B Site N ltac:(reflexivity)ltac:(reflexivity)Pool In Kind Nz Buf Args Data Range Descs Room Loop)as(r&R&Ready&Off).
destruct(Yml u _(Var Local(strlit "result"))r ret R Run)as(-> & ->);exists r;auto.
Qed.
End Qdmd.
Module Qdme.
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
Import QN QT Qbb.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QaZ QaIk.
Import QaTY Qzz QqW QaP Qdm9 QaLt QaLo QQc QaSn QaTZ Qdln QaUI.
Theorem buffered_typed_root {F}(s:state 64 F)h root:YKP s h ->typed_root_handle s h ->memory s h=Word root ->exists key len hp live kinds,FLOOKUP(locals s)(strlit "nk")=Some(RStruct[ValWord key;ValWord len]) /\ Ydq s h hp live kinds/\(indexed_node_data s h live kinds/\YfI live root) /\Yek s h hp live kinds key len.
Proof.
intros Enc(hp1&r1&nodes&tags& (_&_&_&_&_&_&_&_&_&_&_&_&TypedGraph&_) & (Value&Cache&Edges) &Cell1&Vr)Cell.
destruct(YcKP s h Enc)as(key&len&Pair&hp&out&dst&r&sec&live&kinds& (Hp&Out&Dst&Room&Low&Dlow&High& (Cr&Sec) &Blocks&Graph&Valid&Paths&Height) & (Slice&Away) &Upper).
rewrite Cell in Cr,Cell1;injection Cr as<-;injection Cell1 as<-;clear Cell.
set(both:=fun n=>live n/\nodes n).
assert(K:forall n,both n ->kinds n=tags n).
{ intros n(A&B);pose proof(proj1(Graph n A))as T;pose proof(proj1(TypedGraph n B))as U;rewrite T in U.
destruct(kinds n), (tags n);try reflexivity;discriminate. }
assert(G:holds(Ylb kinds both)(memory s)).
{ intros n I;destruct I as(A&B);destruct(Graph n A)as(Tag&L);destruct(TypedGraph n B)as(_&R).
split;[exact Tag|];rewrite<-(K n(conj A B))in R;unfold YDL in*;destruct(kinds n);try exact Logic.I.
- apply Ycfm;assumption.
- intros i LT;apply Ycfm;auto. }
exists key,len,hp,both,kinds;split;[exact Pair|split;[|split]].
- exists out,dst,sec;split;[exact Hp|split;[exact Out|split;[exact Dst|split;[exact Room|split;[exact Low|split;[exact Dlow|split]]]]]].
+intros n I;apply High,I.
+split;[exact Sec|split].
*split;[intros n I;exact(proj1 Blocks n(proj1 I))|intros a b A B;exact(proj2 Blocks a b(proj1 A)(proj1 B))].
*split;[exact G|split].
-- intros n I P;destruct(Paths n(proj1 I)P)as(pk&pl&Ptr&Len&V&Apart).
exists pk,pl;split;[exact Ptr|split;[exact Len|split;[exact V|]]].
intros a Cell(c&C&Bound);apply(Apart a Cell);exists c;exact(conj(proj1 C)Bound).
-- intros n I;exact(Height n(proj1 I)).
- split.
+split;[intros n off I Eq;rewrite(K n I)in Eq;exact(Value n off(proj2 I)Eq)|split].
*intros n I;exact(Cache n(proj2 I)).
*intros n I;rewrite(K n I);exact(Edges n(proj2 I)).
+exact(Ycfm live nodes root Valid Vr).
- split;[split;[exact Slice|]|exact Upper].
intros a Cell(n&I&Bound);apply(Away a Cell);exists n;exact(conj(proj1 I)Bound).
Qed.
End Qdme.
Module Qdmf.
Import QaOC QaTk.
Import Base Classical.
Import words.
Import finite_map alist.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qaf QG QN QT QU QbL QJ QaX.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QaZ Qkd QQ.
Import lemmas.
Import Qtj Qnj.
Import Parameters.
Import Qnj QaP.
Import Parameters.
Import Qnj QgE Qgb.
Import QaX QAn QbL Qzz Q6T QQc Qaj Qgb Qa6F QQr Qtj QaOr QaMN Qa6J QaLT QcZ QbB QaUD QaU9 QaUF QaSn QaSk Qgh QdmZ QdmV Qdmb Qdln QaUK.
Lemma tracked_typed_branch_choice `{pair_check:DescriptorPairCheck} {F}(s t:state 64 F)h hp live kinds node key len level ptr size arr count:code s=Yi ->Ydq s h hp live kinds ->live node ->kinds node=branch_block ->Ya s(strlit "node")node ->YkE s key len level ptr size ->indexed_node_data s h live kinds ->YmM h ptr size ->Yhc s arr h count ->w2n arr+16*count<=w2n h ->evaluate(Yb1S,s)=(None,t) ->indexed_node_data t h live kinds/\Yhc t arr h count.
Proof.
intros C Pool In Kind N(K&Len&Lv&P&V)Data Range Desc Room E.
let p:=eval hnf in Yb1S in change(evaluate(p,s)=(None,t))in E.
pose proof(Yb1X s _ _ level len Lv Len)as G;destruct(bool_decide(level=len))eqn:Side.
- rewrite(Yri _ _ _ _ G)in E;destruct(Ya2 _ _ _ _ E)as(u&A&Tail);destruct(Ya2 _ _ _ _ Tail)as(z&B&Save).
destruct Pool as(_&_&_&_&_&_&_&_&_&Above&_&Blocks&_).
destruct(YcZ _ _ _ _ Save)as(x&_& ->).
exact(tracked_replace_indexed_node_data s u z h hp live kinds node 160(strlit "node")(strlit "vptr")(strlit "vlen")ptr size arr count Blocks In ltac:(rewrite Kind;reflexivity)Data Range N P V Desc Room ltac:(specialize(Above node In);lia)A B).
- rewrite(Ym8 _ _ _ _ G)in E;change(evaluate(YcJc,s)=(None,t))in E.
pose proof(Ygp no_reads(@YhH F)YcJc eq_refl s t None C E)as Obs.
exact(tracked_indexed_memory_frame s t h live kinds arr count(f_equal fst Obs)Data Desc).
Qed.
Theorem framed_tracked_typed_branch_dispatch(track:bool) `{pair_check:DescriptorPairCheck} {F}(start s t:state 64 F)h hp live kinds node key len level ptr size hdr arr count:mapped start ->reached QG.entry_call start Yrb s ->Ydq s h hp live kinds ->live node ->kinds node=branch_block ->node<>n2w 0 ->Ya s(strlit "node")node ->Yek s h hp live kinds key len ->YkE s key len level ptr size ->w2n level<=w2n len ->Ya s(strlit "go")(n2w 0) ->w2n hdr<=w2n h ->(Yj9 track)s hdr ->indexed_node_data s h live kinds ->YmM h ptr size ->Yhc s arr h count ->w2n arr+16*count<=w2n h ->evaluate(Yrb,s)=(None,t) ->indexed_node_data t h live kinds/\Yhc t arr h count.
Proof.
intros M At Pool In Kind Nz N Buf(Ky&Ln&Le&V&VL)Bound Go Low Table Data Range Descs Room E;pose proof Pool as(out&dst&sec&_&_&_&_&_&_&_&_&_&Graph&_);pose proof(proj1(Graph node In))as Tag;rewrite Kind in Tag;change(theWord(memory s node)=n2w 3)in Tag;pose proof(YJ _ _(proj1 M)_ _ At)as C.
pose proof(branch_guard s _ node(n2w 0)N)as G;destruct(bool_decide(node=n2w 0))eqn:Eq;[apply bool_decide_spec in Eq;contradiction|].
let p:=eval hnf in Yrb in lazymatch p with If ?g ?yes ?no=>change(evaluate(If g yes no,s)=(None,t))in E;pose proof(reached_child _ _ _ _ _ _ At(branch_run g yes no s _ G))as AtK end.
rewrite(Ym8 _ _ _ _ G)in E;destruct(YvS _ _ _ _ _ _ _ _ AtK E)as(val&z&Read&Inner&Run& ->).
assert(Cell:memory s(node+n2w 0)%w=Word(n2w 3)).
{ rewrite(proj1 WORD_ADD_0),<-Tag;destruct(memory s node);reflexivity. }
pose proof(Yxc s node 0(n2w 3)val N Cell Read)as ->.
lazymatch type of Run with evaluate(_,?st)=_=>set(en:=st)in*end.
destruct(Ya2 _ _ _ _ Run)as(x&Reject&Rest).
assert(K:Ya en(strlit "k")(n2w 3))by reflexivity.
destruct(YcGm en x(n2w 3)C K Reject)as(_& ->).
pose proof(reached_child _ _ _ _ _ _ Inner(seq_right_run _ _ _ _ Reject))as AtSeq.
destruct(Ya2 _ _ _ _ Rest)as(u&W&Choice).
pose proof(reached_child _ _ _ _ _ _ AtSeq(seq_right_run _ _ _ _ W))as AtIf.
assert(Ne:Ya en(strlit "node")node)by(unfold en,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact N).
assert(Own:path_returned_root en h node)by(apply Y2i;exists hp,live,kinds;exact(conj Pool(or_intror In))).
pose proof((YcWb track)en u hdr h node C Own Nz Ne Low Table W)as Tu.
destruct(YcLW en u h hp live kinds node C Pool In Ne W)as(Post&Loc&KeepBuf).
assert(Nu:Ya u(strlit "node")node)by(unfold Ya;rewrite Loc;exact Ne).
assert(Ku:Ya u(strlit "k")(n2w 3))by(unfold Ya;rewrite Loc;exact K).
pose proof(branch_guard u _(n2w 3)(n2w 1)Ku)as T1;pose proof(branch_guard u _(n2w 3)(n2w 2)Ku)as T2.
rewrite(Ym8 _ _ _ _ T1),(Ym8 _ _ _ _ T2)in Choice.
assert(Args:YkE u key len level ptr size)by(unfold YkE,Ya;rewrite Loc;unfold en;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;auto).
assert(Off:Ya u(strlit "go")(n2w 0))by(unfold Ya;rewrite Loc;exact Go).
assert(Cu:code u=Yi)by(rewrite(evaluate_code_invariant _ _ _ _ W);exact C).
pose proof Pool as(_&_&_&_&_&_&_&_&_&Above&_&Blocks&_).
pose proof(invalidate_indexed_node en u h hp live kinds node C Blocks In Ne Data W)as Du.
pose proof(proj1 Blocks node In)as Fit;pose proof(YkK(kinds node))as Min;pose proof(w2n_lt hp)as Lim.
pose proof(Ycgb en u h arr count node C Ne Descs Room ltac:(specialize(Above node In);lia)ltac:(lia)W)as Vu.
exact(tracked_typed_branch_choice u z h hp live kinds node key len level ptr size arr count Cu Post In Kind Nu Args Du Range Vu Room Choice).
Qed.
End Qdmf.
Module Qdmg.
Import QaOC QaTk.
Import Base Classical.
Import words.
Import finite_map alist.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qaf QG QN QT QU QbL QJ QaX.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QaZ QaO Qkd QQ.
Import lemmas.
Import Qnj.
Import Parameters.
Import Qnj QaP.
Import Parameters.
Import Qnj QaO Qgb.
Import QaX QAn QbL Qgb Qa6F QmT QdL QbB QaQl QaQm QaMN QQc Qzz QaUK QaUD Qgh QaSn Qdmf QdmZ Qdln QaUL.
Theorem framed_tracked_typed_root_branch_row(track:bool) `{pair_check:DescriptorPairCheck} {F}(start s t:state 64 F)h hp live kinds hdr node key len level ptr size arr count:mapped start ->reached QG.entry_call start Ydz s ->Ydq s h hp live kinds ->live node ->kinds node=branch_block ->node<>n2w 0 ->Ya s(strlit "node")node ->Ya s(strlit "slot")(n2w 0) ->Yek s h hp live kinds key len ->YkE s key len level ptr size ->w2n level<=w2n len ->w2n hdr<=w2n h ->(Yj9 track)s hdr ->indexed_node_data s h live kinds ->YmM h ptr size ->Yhc s arr h count ->w2n arr+16*count<=w2n h ->evaluate(Ydz,s)=(None,t) ->indexed_node_data t h live kinds/\Yhc t arr h count.
Proof.
intros M At Pool In Kind Nz Node Slot Buf Keys Bound Low Table Data Range Descs Room E.
do 4(let val:=fresh "value" in let fin:=fresh "after" in destruct(YvS _ _ _ _ _ _ _ _ At E)as(val&fin&_&Next&Inner& ->);clear E At;rename Inner into E;rename Next into At).
destruct(Ya2 _ _ _ _ E)as(mid&Reset&Rest);destruct(Ya2 _ _ _ _ Rest)as(z&Choice&Tail).
pose proof(reached_child _ _ _ _ _ _ At(seq_right_run _ _ _ _ Reset))as SeqSite.
pose proof(reached_child _ _ _ _ _ _ SeqSite(seq_left_run _ _ _))as Site.
destruct(YcZ _ _ _ _ Reset)as(v& [= <-] & ->).
lazymatch type of Choice with evaluate(_,?entry)=_=>set(en:=entry)in*end.
assert(Nd:Ya en(strlit "node")node)by(unfold en,Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;exact Node).
assert(Args:YkE en key len level ptr size)by(unfold en,YkE,Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;exact Keys).
destruct((YcZZ track)start en z h hp live kinds node key len level ptr size hdr M Site Pool In Kind Nz Nd Buf Args Bound eq_refl Low Table Choice)as(Pz&Tz&Bz&R&Action).
assert(Zero:Ya z(strlit "slot")(n2w 0)).
{ unfold Ya;rewrite(Ybf(strlit "slot")Yrb eq_refl _ _ _ Choice I);unfold en;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;exact Slot. }
assert(C:code z=Yi)by(rewrite(evaluate_code_invariant _ _ _ _ Choice);exact(YJ _ _(proj1 M)_ _ Site)).
lazymatch type of Tail with evaluate(_,_)=(None,?last)=>set(fin:=last)in*end.
destruct(YcZa z fin node C Zero R Tail)as(Res&Mem&Gl&Select).
destruct((framed_tracked_typed_branch_dispatch track)start en z h hp live kinds node key len level ptr size hdr arr count M Site Pool In Kind Nz Nd Buf Args Bound eq_refl Low Table Data Range Descs Room Choice)as(Dz&Vz).
exact(tracked_indexed_memory_frame z fin h live kinds arr count Mem Dz Vz).
Qed.
End Qdmg.
Module Qdmh.
Import QaOC QaTk.
Import Base Classical.
Import words.
Import finite_map alist.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QU QbL QJ QaX.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QaZ.
Import lemmas.
Import Qnj.
Import Parameters.
Import Qnj QaP QqW.
Import Parameters.
Import QqW Qnj Qgb.
Import QaX QAn QbL Qzz QQc Qgv.
Import QaPa QaPb QaQo Qa6G QaU7 QaSn QaQy QdmU Qdln QaUM.
Theorem framed_tracked_typed_interior_tail(track:bool) `{pair_check:DescriptorPairCheck} {F}(s t:state 64 F)h hp live kinds hdr parent slot r arr count:code s=Yi ->Ydq s h hp live kinds ->(Yj9 track)s hdr ->w2n hdr<=w2n h ->live parent ->Ycgc(kinds parent)parent slot ->YfI live r ->r<>parent ->Ya s(strlit "slot")slot ->Ya s(strlit "r")r ->indexed_node_data s h live kinds ->Yhc s arr h count ->w2n arr+16*count<=w2n h ->evaluate(YUi,s)=(None,t) ->Ydq t h hp live kinds/\indexed_node_data t h live kinds/\Yhc t arr h count/\(Yj9 track)t hdr/\ (forall k l,Yek s h hp live kinds k l ->Yek t h hp live kinds k l) /\ (forall root,Ya s(strlit "result")root ->Ya t(strlit "result")root) /\memory t slot=Word r/\ forall next child,Ya s(strlit "next_slot")next ->Ya s(strlit "next_node")child ->Ya t(strlit "slot")next/\Ya t(strlit "node")child.
Proof.
intros C P T Low In Link Child Ne Sl R Data Descs Size E.
assert(Slot:YYp live kinds slot)by(exists parent;exact(conj In Link)).
destruct((YcaJ track)s t h hp live kinds hdr slot r C P T Low Slot Child Sl R E)as(Pt&Tt&Buf&Res&Cell&Away&Next).
assert(W:forall a,memory t a=if decide(a=slot)then Word r else memory s a)by(intros;destruct(decide _)as[->|D];[exact Cell|exact(Away _ D)]).
destruct P as(_&_&_&_&_&_&_&_&_&Above&_&Blocks&_).
assert(Off:exists off,slot=(parent+n2w off)%w/\32<=off/\off+8<=YcY(kinds parent)).
{ destruct Link as[(K& ->)|(K&i&L& ->)];[exists 48;split;[reflexivity|rewrite K;change(32<=48/\48+8<=56);lia]|exists(32+i*8);split;[reflexivity|rewrite K;change(32<=32+i*8/\32+i*8+8<=176);lia]]. }
destruct Off as(off&Eq&Lo&Hi);assert(S:Y2Y kinds live slot).
{ exists parent;split;[exact In|right];destruct Link as[(K&L)|(K&i&Lim&L)];rewrite K;[exact L|exists i;auto]. }
rewrite Eq in S,W.
destruct(tracked_write_indexed_child s t h hp live kinds parent off r arr count Blocks In Lo Hi S Ne W Data Descs Size ltac:(specialize(Above parent In);lia))as(Dt&Vt).
exact(conj Pt(conj Dt(conj Vt(conj Tt(conj Buf(conj Res(conj Cell Next))))))).
Qed.
End Qdmh.
Module Qdmi.
Import QaOC QaTk.
Import Base Classical.
Import words.
Import finite_map alist.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qaf QG QN QT QU QbL QJ QaX.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QaZ QaO Qkd QQ.
Import lemmas.
Import Qnj.
Import Parameters.
Import Qnj QaP.
Import Parameters.
Import Qnj QaO Qgb.
Import QaX QAn QbL Qgb Qa6F QmT QdL QbB QaQl QaMN QQc Qzz QaQo QqZ QaUM QaUK QaSn Qgh Qdmh Qdmf Qdln QaUN.
Lemma loaded_child_apart {F}(s:state 64 F)h live kinds parent slot child:indexed_node_data s h live kinds ->live parent ->Ycgc(kinds parent)parent slot ->memory s slot=Word child ->child<>parent.
Proof.
intros(_&_&E)In[(K& ->)|(K&i&B& ->)]Cell;specialize(E parent In);rewrite K in E.
- rewrite Cell in E;exact E.
- specialize(E i B);unfold YkY in E;rewrite Cell in E;exact E.
Qed.
Theorem framed_tracked_typed_interior_branch_row(track:bool) `{pair_check:DescriptorPairCheck} {F}(start s t:state 64 F)h hp live kinds hdr root oldslot node key len level ptr size arr count:mapped start ->reached QG.entry_call start Ydz s ->Ydq s h hp live kinds ->live node ->kinds node=branch_block ->node<>n2w 0 ->Ya s(strlit "node")node ->Ya s(strlit "slot")oldslot ->Ya s(strlit "result")root ->YYp live kinds oldslot ->memory s oldslot=Word node ->Yek s h hp live kinds key len ->YkE s key len level ptr size ->w2n level<=w2n len ->w2n hdr<=w2n h ->(Yj9 track)s hdr ->indexed_node_data s h live kinds ->YmM h ptr size ->Yhc s arr h count ->w2n arr+16*count<=w2n h ->evaluate(Ydz,s)=(None,t) ->indexed_node_data t h live kinds/\Yhc t arr h count.
Proof.
intros M At Pool In Kind Nz Node Slot Root Parent Old Buf Keys Bound Low Table Data Range Desc Room E.
do 4(let val:=fresh "value" in let fin:=fresh "after" in destruct(YvS _ _ _ _ _ _ _ _ At E)as(val&fin&_&Next&Inner& ->);clear E At;rename Inner into E;rename Next into At).
destruct(Ya2 _ _ _ _ E)as(mid&Reset&Rest);destruct(Ya2 _ _ _ _ Rest)as(z&Choice&Tail).
pose proof(reached_child _ _ _ _ _ _ At(seq_right_run _ _ _ _ Reset))as SeqSite.
pose proof(reached_child _ _ _ _ _ _ SeqSite(seq_left_run _ _ _))as Site.
destruct(YcZ _ _ _ _ Reset)as(v& [= <-] & ->).
lazymatch type of Choice with evaluate(_,?entry)=_=>set(en:=entry)in*end.
assert(Nd:Ya en(strlit "node")node)by(unfold en,Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;exact Node).
assert(Args:YkE en key len level ptr size)by(unfold en,YkE,Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;exact Keys).
destruct((YcZZ track)start en z h hp live kinds node key len level ptr size hdr M Site Pool In Kind Nz Nd Buf Args Bound eq_refl Low Table Choice)as(Pz&Tz&Bz&R&Action).
destruct((framed_tracked_typed_branch_dispatch track)start en z h hp live kinds node key len level ptr size hdr arr count M Site Pool In Kind Nz Nd Buf Args Bound eq_refl Low Table Data Range Desc Room Choice)as(Dz&Vz).
assert(Sz:Ya z(strlit "slot")oldslot/\Ya z(strlit "result")root).
{ split;unfold Ya;[rewrite(Ybf(strlit "slot")Yrb eq_refl _ _ _ Choice I)|rewrite(Ybf(strlit "result")Yrb eq_refl _ _ _ Choice I)];unfold en;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;assumption. }
assert(C:code z=Yi)by(rewrite(evaluate_code_invariant _ _ _ _ Choice);exact(YJ _ _(proj1 M)_ _ Site)).
lazymatch type of Tail with evaluate(_,_)=(None,?last)=>set(fin:=last)in*end.
destruct Parent as(parent&Ip&Link).
pose proof(loaded_child_apart s h live kinds parent oldslot node Data Ip Link Old)as Ne.
destruct((framed_tracked_typed_interior_tail track)z fin h hp live kinds hdr parent oldslot node arr count C Pz Tz Low Ip Link(or_intror In)Ne(proj1 Sz)R Dz Vz Room Tail)as(_&Df&Vf&_).
exact(conj Df Vf).
Qed.
End Qdmi.
Module Qdmj.
Import QaOC QaTk.
Import Base Classical.
Import words.
Import finite_map alist.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qaf QG QN QT QU QbL QJ QaX Qad.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QQ.
Import lemmas.
Import Qnj.
Import Parameters.
Import Qnj QaP.
Import Parameters.
Import Qnj Qgb.
Import QaX QAn QbL QX0 Qax QRE Qgb.
Import asm.
Import QaLw Qzz QaPR QaMD QaM7 QQc QaTz QaSn Qgh QaU5 Qac QdmN Qdln QdmT QaUO.
Theorem framed_tracked_assigning_typed_index_leaf(track:bool) `{pair_check:DescriptorPairCheck} {F}(start s t:state 64 F)h hp live kinds hdr key len level dst p l arr count:mapped start ->base_addr start=n2w sourceBase ->reached QG.entry_call start(panLang.Call(Some(Some(Local,dst),None))(strlit "node_new_leaf")YcKW)s ->Ydq s h hp live kinds ->Yek s h hp live kinds key len ->w2n hdr<=w2n h ->(Yj9 track)s hdr ->Ya s(strlit "key")key ->Ya s(strlit "klen")len ->Ya s(strlit "level")level ->w2n level<=w2n len ->Ya s(strlit "vptr")p ->Ya s(strlit "vlen")l ->YmM h p l ->indexed_node_data s h live kinds ->Yhc s arr h count ->w2n arr+16*count<=w2n h ->evaluate(panLang.Call(Some(Some(Local,dst),None))(strlit "node_new_leaf")YcKW,s)=(None,t) ->Ya t dst hp/\tracked_retained_typed_root s t h hp live kinds hp leaf_block arr count/\(Yj9 track)t hdr.
Proof.
intros M B Site Pool Buffer Low Table K L Lv Bound Pt0 Vl0 Range Data Descs Room E;destruct(Yqm _ _ _ _ _ E)as(vs&pc&ls&rt&v&z&Args&Look&Leaf& ->).
assert(At:reached QG.entry_call start pc(set_locals ls(dec_clock s))).
{ eapply reached_child;[exact Site|apply called_run with(rt:=rt);exists vs;split;[exact Args|split;[exact Look|eapply YA6;exact E]]]. }
unfold YcKW in Args;cbn[extra.OPT_MMAP eval]in Args;rewrite K,Lv,L in Args.
rewrite Pt0,Vl0 in Args.
change(Some[ValWord(key+(level+n2w 0))%w;ValWord(len-level)%w;ValWord p;ValWord l]=Some vs)in Args.
rewrite(proj1 WORD_ADD_0)in Args;injection Args as<-.
assert(D:FLOOKUP Yi(strlit "node_new_leaf")=Some([(strlit "nib",One);(strlit "nlen",One);(strlit "vptr",One);(strlit "vlen",One)],(Yh guestFn_node_new_leaf,One)))by(vm_compute;reflexivity).
unfold lookup_code in Look;rewrite(YJ _ _(proj1 M)_ _ Site),D in Look.
destruct(_&&_)%bool eqn:Sh in Look;[injection Look as<- <- <-|discriminate Look].
lazymatch type of Leaf with evaluate(_,?en)=_=>set(entry:=en)in*end.
assert(Sc:forall k,List.In k(List.map strlit["nib";"nlen";"vptr";"vlen"]) ->exists w,Ya entry k w).
{ intros k[<-|[<-|[<-|[<-|[]]]]];unfold entry,Ya;cbn[set_locals locals list.ZIP list.MAP List.map];rewrite FLOOKUP_FUPDATE_LIST;eexists;reflexivity. }
assert(Ni:Ya entry(strlit "nib")(key+level)%w/\Ya entry(strlit "nlen")(len-level)%w)by(unfold entry,Ya;cbn[set_locals locals list.ZIP list.MAP List.map];rewrite !FLOOKUP_FUPDATE_LIST;auto).
assert(P2:Ya entry(strlit "vptr")p/\Ya entry(strlit "vlen")l)by(unfold entry,Ya;cbn[set_locals locals list.ZIP list.MAP List.map];rewrite !FLOOKUP_FUPDATE_LIST;auto).
destruct P2 as(Pt&Vl).
pose proof(Y87 s h hp live kinds key len level Buffer Bound)as Suffix.
destruct((YcXZ track)start entry z h hp live kinds hdr(key+level)%w(len-level)%w p l v M B At Pool Suffix Low Table(proj1 Ni)(proj2 Ni)Pt Vl Leaf)as(R&_&Tab&_).
destruct(YcKw start entry z h hp live kinds(key+level)%w(len-level)%w p l v M B At Pool Suffix(proj1 Ni)(proj2 Ni)Pt Vl Leaf)as(_&Pz&Bz).
pose proof Pool as(_&_&_&Heap&_&_&Fit&_&_&_&_&Blocks&_).
destruct(YMN start entry(Yh guestFn_node_new_leaf)M B eq_refl At)as(base&PH&Lo&Cap&Al).
change(FLOOKUP(globals s)(strlit "heap_ptr")=Some(ValWord base))in PH;rewrite Heap in PH;injection PH as<-.
pose proof(path_mapped _ _ _ _ M At)as Me.
destruct(fresh_indexed_leaf_data entry z h hp live kinds _ _ p l v Me Heap(conj Lo Cap)Al ltac:(lia)Blocks Data Range(proj1 Ni)(proj2 Ni)Pt Vl Leaf)as(_&New).
assert(SC:YzK(List.map strlit["nib";"nlen";"vptr";"vlen"])entry)by(intros name Hit;destruct(Sc name Hit)as(w&Val);eexists;exact Val).
pose proof(Y3W entry z hp v(proj1 Me)Heap Cap SC Leaf)as Fresh.
pose proof(YcgR entry z h hp arr count 64 v Fresh Descs Room ltac:(lia))as Dz.
subst v;split;[unfold Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide _);congruence|split;[|exact Tab]].
exists(Yab hp(n2w 64)),(fun x=>live x \/x=hp),(Yf9 kinds hp leaf_block).
split;[exact Pz|split;[exact New|split;[exact Dz|split;[right;reflexivity|split]]]].
- unfold Yf9;destruct(decide _);congruence.
- split;[|exact Bz];intros n In;split;[left;exact In|unfold Yf9;destruct(decide _)as[->|_];[pose proof(proj1 Blocks hp In);destruct(kinds hp);cbn[YcY]in*;lia|reflexivity]].
Qed.
End Qdmj.
Module Qdmk.
Import QaOC QaTk.
Import Base Classical.
Import words.
Import finite_map alist.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qaf QG QN QT QU QbL QJ QaX.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QaZ QaO QaB Qkd QQ.
Import lemmas.
Import Qnj.
Import Parameters.
Import Qnj QaP.
Import Parameters.
Import Qnj QgE QaB QaO Qgb.
Import QaX QAn QbL Qgb Qa6G QgE QmT QdL QbB QaMN QQc Qzz QaQo QaLw QaTp QaUM QaUO QaSn Qgh QaSk QdmI Qdmh Qdmj Qdln QaUP.
Theorem framed_tracked_typed_interior_null_row(track:bool) `{pair_check:DescriptorPairCheck} {F}(start s t:state 64 F)h hp live kinds hdr root slot key len level ptr size arr count:mapped start ->base_addr start=n2w sourceBase ->reached QG.entry_call start Ydz s ->Ydq s h hp live kinds ->live root ->Ya s(strlit "node")(n2w 0) ->Ya s(strlit "slot")slot ->Ya s(strlit "result")root ->YYp live kinds slot ->Yek s h hp live kinds key len ->YkE s key len level ptr size ->w2n level<=w2n len ->w2n hdr<=w2n h ->(Yj9 track)s hdr ->indexed_node_data s h live kinds ->YmM h ptr size ->Yhc s arr h count ->w2n arr+16*count<=w2n h ->evaluate(Ydz,s)=(None,t) ->Ya t(strlit "go")(n2w 0) /\Ya t(strlit "result")root/\typed_returned_node t h root/\Yhc t arr h count/\(Yj9 track)t hdr.
Proof.
intros M Base At Pool In Node Slot Root Parent Buf Keys Bound Low Table Data Range Descs Room E.
do 4(let val:=fresh "value" in let fin:=fresh "after" in destruct(YvS _ _ _ _ _ _ _ _ At E)as(val&fin&_&Next&Inner& ->);clear E At;rename Inner into E;rename Next into At).
destruct(Ya2 _ _ _ _ E)as(mid&Reset&Rest);destruct(Ya2 _ _ _ _ Rest)as(z&Choice&Tail).
pose proof(reached_child _ _ _ _ _ _ At(seq_right_run _ _ _ _ Reset))as SeqSite.
pose proof(reached_child _ _ _ _ _ _ SeqSite(seq_left_run _ _ _))as Site.
destruct(YcZ _ _ _ _ Reset)as(v& [= <-] & ->).
lazymatch type of Choice with evaluate(_,?entry)=_=>set(en:=entry)in*end.
assert(Nd:Ya en(strlit "node")(n2w 0))by(unfold en,Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;exact Node).
assert(Args:YkE en key len level ptr size)by(unfold en,YkE,Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;exact Keys).
pose proof(branch_guard en _(n2w 0)(n2w 0)Nd)as Test;rewrite(Yri _ _ _ _ Test)in Choice.
pose proof(reached_child _ _ _ _ _ _ Site(branch_run _ _ _ en _ Test))as Leaf.
destruct Args as(K&Len&Lv&V&VL).
destruct((framed_tracked_assigning_typed_index_leaf track)start en z h hp live kinds hdr key len level(strlit "r")ptr size arr count M Base Leaf Pool Buf Low Table K Len Lv Bound V VL Range Data Descs Room Choice)as(R& (nh&more&ks&Pz&Dz&Vz&Fresh&_&Grow&_) &Tz).
assert(Kept:forall k w,framed k(panLang.Call(Some(Some(Local,strlit "r"),None))(strlit "node_new_leaf")YcKW)=true ->Ya en k w ->Ya z k w).
{ intros k w Fr H;unfold Ya;rewrite(Ybf k _ Fr _ _ _ Choice I);exact H. }
assert(Sz:Ya z(strlit "slot")slot/\Ya z(strlit "result")root/\Ya z(strlit "go")(n2w 0)).
{ split;[apply Kept;[reflexivity|]|split;apply Kept;[reflexivity| |reflexivity|]];unfold en,Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;auto. }
destruct Sz as(Sl&Rs&Off).
assert(C:code z=Yi)by(rewrite(evaluate_code_invariant _ _ _ _ Choice);exact(YJ _ _(proj1 M)_ _ Leaf)).
lazymatch type of Tail with evaluate(_,_)=(None,?last)=>set(fin:=last)in*end.
destruct Parent as(parent&ParentIn&Cases).
assert(Link:Ycgc(ks parent)parent slot)by(unfold Ycgc;rewrite(proj2(Grow parent ParentIn));exact Cases).
pose proof Pool as(_&_&_&_&_&_&_&_&_&_&_&Blocks&_).
assert(Ne:hp<>parent)by(intro Eq;subst parent;pose proof(proj1 Blocks hp ParentIn);pose proof(YkK(kinds hp));lia).
destruct((framed_tracked_typed_interior_tail track)z fin h nh more ks hdr parent slot hp arr count C Pz Tz Low(proj1(Grow parent ParentIn))Link(or_intror Fresh)Ne Sl R Dz Vz Room Tail)as(Pf&Df&Vf&Tf&_&Result&_).
assert(Done:Ya fin(strlit "go")(n2w 0))by(unfold Ya;rewrite(Ybf(strlit "go")YUi eq_refl _ _ _ Tail I);exact Off).
split;[repeat(apply Ycy;[discriminate|]);exact Done|split;[repeat(apply Ycy;[discriminate|]);exact(Result _ Rs)|split;[exists nh,more,ks;exact(conj Pf(conj Df(or_intror(proj1(Grow root In)))))|exact(conj Vf Tf)]]].
Qed.
End Qdmk.
Module Qdml.
Import QaOC QaTk.
Import Base Classical.
Import words.
Import finite_map alist.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qaf QG QN QT QU QbL QJ QaX.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QaZ QaO QaB Qkd QQ.
Import lemmas.
Import Qnj.
Import Parameters.
Import Qnj QaP.
Import Parameters.
Import Qnj QaB QaO Qgb.
Import QaX QAn QbL Qgb Qa6G QmT QdL QbB QaMN QQc Qzz QaQo QaPA QaMD QaUM QaUG QaSn Qgh QaSk QaTp Qdmh Qdmc Qdln QdmI QaUQ.
Theorem framed_tracked_typed_interior_leaf_row(track:bool) `{pair_check:DescriptorPairCheck} {F}(start s t:state 64 F)h hp live kinds hdr root slot node key len level ptr size arr count:mapped start ->base_addr start=n2w sourceBase ->reached QG.entry_call start Ydz s ->Ydq s h hp live kinds ->live root ->live node ->kinds node=leaf_block ->node<>n2w 0 ->Ya s(strlit "node")node ->Ya s(strlit "slot")slot ->Ya s(strlit "result")root ->YYp live kinds slot ->Yek s h hp live kinds key len ->YkE s key len level ptr size ->w2n level<=w2n len ->w2n hdr<=w2n h ->(Yj9 track)s hdr ->indexed_node_data s h live kinds ->YmM h ptr size ->Yhc s arr h count ->w2n arr+16*count<=w2n h ->evaluate(Ydz,s)=(None,t) ->Ya t(strlit "go")(n2w 0) /\Ya t(strlit "result")root/\typed_returned_node t h root/\Yhc t arr h count/\(Yj9 track)t hdr.
Proof.
intros M Base At Pool In Member Kind Nz Node Slot Root Parent Buf Keys Bound Low Table Data Range Desc Room E.
do 4(let val:=fresh "value" in let fin:=fresh "after" in destruct(YvS _ _ _ _ _ _ _ _ At E)as(val&fin&_&Next&Inner& ->);clear E At;rename Inner into E;rename Next into At).
destruct(Ya2 _ _ _ _ E)as(mid&Reset&Rest);destruct(Ya2 _ _ _ _ Rest)as(z&Choice&Tail).
pose proof(reached_child _ _ _ _ _ _ At(seq_right_run _ _ _ _ Reset))as SeqSite.
pose proof(reached_child _ _ _ _ _ _ SeqSite(seq_left_run _ _ _))as Site.
destruct(YcZ _ _ _ _ Reset)as(v& [= <-] & ->).
lazymatch type of Choice with evaluate(_,?entry)=_=>set(en:=entry)in*end.
assert(Nd:Ya en(strlit "node")node)by(unfold en,Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;exact Node).
assert(Args:YkE en key len level ptr size)by(unfold en,YkE,Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;exact Keys).
pose proof(Y87 s h hp live kinds key len level Buf Bound)as Suffix.
destruct(tracked_typed_leaf_dispatch start en z h hp live kinds node key len level ptr size arr count M Base Site Pool Member Kind Nz Nd Suffix Args Data Range Desc Room Choice)as(r&tag&R&Age& (nh&more&ks&Pz&Dz&Vz&Fresh&_&Grow&_) &Loc).
pose proof((YcX7 track)start en z h hp live kinds node key len level ptr size hdr M Base Site Pool Member Kind Nz Nd Suffix Args Low Table Choice)as Tz.
assert(Sz:Ya z(strlit "slot")slot/\Ya z(strlit "result")root/\Ya z(strlit "go")(n2w 0)).
{ split;[apply Loc;[discriminate|discriminate|]|split;apply Loc;[discriminate|discriminate| |discriminate|discriminate|]];unfold en,Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;auto. }
destruct Sz as(Sl&Rs&Off).
assert(C:code z=Yi)by(rewrite(evaluate_code_invariant _ _ _ _ Choice);exact(YJ _ _(proj1 M)_ _ Site)).
lazymatch type of Tail with evaluate(_,_)=(None,?last)=>set(fin:=last)in*end.
destruct Parent as(parent&ParentIn&Cases).
assert(Link:Ycgc(ks parent)parent slot)by(unfold Ycgc;rewrite(proj2(Grow parent ParentIn));exact Cases).
pose proof Pool as(_&_&_&_&_&_&_&_&_&_&_&Blocks&_).
assert(Ne:r<>parent).
{ intro Eq;subst parent;destruct Age as[->|Age].
- destruct Cases as[(Bad&_)|(Bad&_)];congruence.
- pose proof(proj1 Blocks r ParentIn);pose proof(YkK(kinds r));lia. }
destruct((framed_tracked_typed_interior_tail track)z fin h nh more ks hdr parent slot r arr count C Pz Tz Low(proj1(Grow parent ParentIn))Link(or_intror Fresh)Ne Sl R Dz Vz Room Tail)as(Pf&Df&Vf&Tf&_&Result&_).
assert(Done:Ya fin(strlit "go")(n2w 0))by(unfold Ya;rewrite(Ybf(strlit "go")YUi eq_refl _ _ _ Tail I);exact Off).
split;[repeat(apply Ycy;[discriminate|]);exact Done|split;[repeat(apply Ycy;[discriminate|]);exact(Result _ Rs)|split;[exists nh,more,ks;exact(conj Pf(conj Df(or_intror(proj1(Grow root In)))))|exact(conj Vf Tf)]]].
Qed.
End Qdml.
Module Qdmm.
Import QaOC QaTk.
Import Base Classical.
Import words.
Import finite_map alist.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QG QN QT QU QbL QJ QaX.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QQ.
Import lemmas.
Import Qnj.
Import Parameters.
Import Qnj QaP QqW Qxs.
Import Parameters.
Import QqW Qnj Qgb.
Import QaX QAn QbL Qgb QmT QdL QaMN QQc Qzz Qxs QaQo QaR0 QaUL QaUN QaRq QaQn QaRC QaTp QaSn Qgh Qdmg Qdmi QdmI Qdln QaUR.
Definition framed_tracked_typed_insert_exit(track:bool) `{pair_check:DescriptorPairCheck} {F}(s:state 64 F)h hdr arr count:=exists r,Ya s(strlit "go")(n2w 0) /\Ya s(strlit "result")r/\typed_returned_node s h r/\Yhc s arr h count/\(Yj9 track)s hdr.
Definition framed_tracked_typed_row_outcome(track:bool) `{pair_check:DescriptorPairCheck} {F}(s:state 64 F)h hp live kinds hdr key len arr count:= (framed_tracked_typed_insert_exit track)s h hdr arr count \/((YccQ track)s h hp live kinds hdr key len/\indexed_node_data s h live kinds/\Yhc s arr h count).
Definition framed_tracked_typed_extension_row(track:bool) `{pair_check:DescriptorPairCheck} {F}(start:state 64 F)h hdr arr count:=forall s t hp live kinds root slot node key len level ptr size,reached QG.entry_call start Ydz s ->Ydq s h hp live kinds ->live node ->kinds node=extension_block ->node<>n2w 0 ->Ya s(strlit "node")node ->Ya s(strlit "slot")slot ->Ya s(strlit "result")root ->insertion_parent live kinds root slot ->(slot=n2w 0 \/memory s slot=Word node) ->Yek s h hp live kinds key len ->YkE s key len level ptr size ->w2n level<=w2n len ->w2n hdr<=w2n h ->(Yj9 track)s hdr ->indexed_node_data s h live kinds ->YmM h ptr size ->Yhc s arr h count ->w2n arr+16*count<=w2n h ->evaluate(Ydz,s)=(None,t) ->(framed_tracked_typed_row_outcome track)t h hp live kinds hdr key len arr count.
Theorem framed_tracked_typed_branch_outcome(track:bool) `{pair_check:DescriptorPairCheck} {F}(start s t:state 64 F)h hp live kinds hdr root slot node key len level ptr size arr count:mapped start ->reached QG.entry_call start Ydz s ->Ydq s h hp live kinds ->live node ->kinds node=branch_block ->node<>n2w 0 ->Ya s(strlit "node")node ->Ya s(strlit "slot")slot ->Ya s(strlit "result")root -> (slot=n2w 0 \/(live root/\YYp live kinds slot/\memory s slot=Word node)) ->Yek s h hp live kinds key len ->YkE s key len level ptr size ->w2n level<=w2n len ->w2n hdr<=w2n h ->(Yj9 track)s hdr ->indexed_node_data s h live kinds ->YmM h ptr size ->Yhc s arr h count ->w2n arr+16*count<=w2n h ->evaluate(Ydz,s)=(None,t) ->(framed_tracked_typed_row_outcome track)t h hp live kinds hdr key len arr count.
Proof.
intros M At Pool In Kind Nz N Sl R Parent Buf Keys Bound Low T Data Range V Room E.
assert(Result:exists pub,live pub/\Ydq t h hp live kinds/\(Yj9 track)t hdr/\Yek t h hp live kinds key len/\Ya t(strlit "result")pub/\ (Ya t(strlit "go")(n2w 0) \/exists i,i<16/\let slot:=slot_address node i in let child:=theWord(memory t slot)in Ya t(strlit "go")(n2w 1) /\Ya t(strlit "slot")slot/\Ya t(strlit "node")child/\YfI live child) /\indexed_node_data t h live kinds/\Yhc t arr h count).
{ destruct Parent as[->|(Live&Par&Cell)].
- destruct((YcZb track)start s t h hp live kinds hdr node key len level ptr size M At Pool In Kind Nz N Sl Buf Keys Bound Low T E)as(Pf&Tf&Bf&Rf&Act).
pose proof((framed_tracked_typed_root_branch_row track)start s t h hp live kinds hdr node key len level ptr size arr count M At Pool In Kind Nz N Sl Buf Keys Bound Low T Data Range V Room E)as(Df&Vf).
exists node;auto 9.
- destruct((YcaN track)start s t h hp live kinds hdr root slot node key len level ptr size M At Pool In Kind Nz N Sl R Par Cell Buf Keys Bound Low T E)as(Pf&Tf&Bf&Rf&Act).
pose proof((framed_tracked_typed_interior_branch_row track)start s t h hp live kinds hdr root slot node key len level ptr size arr count M At Pool In Kind Nz N Sl R Par Cell Buf Keys Bound Low T Data Range V Room E)as(Df&Vf).
exists root;auto 9. }
destruct Result as(pub&Live&Pf&Tf&Bf&Rf& [Off|(i&I&On&Slot&Nd&Ch)] &Dt&Vt).
- left;exists pub;split;[exact Off|split;[exact Rf|split;[exists hp,live,kinds;exact(conj Pf(conj Dt(or_intror Live)))|auto]]].
- right;split;[|auto];set(next:=slot_address node i)in*;set(child:=theWord(memory t next))in*;exists pub,next,child.
split;[exact Live|split;[exact Rf|split;[exists node;split;[exact In|right;split;[exact Kind|exists i;auto]]|split;[exact Slot|split;[exact Ch|split;[exact Nd|split;[unfold child;destruct(memory t next);reflexivity|exact(conj On(conj Pf(conj Tf Bf)))]]]]]]].
Qed.
End Qdmm.
Module Qdmn.
Import QaOC QaTk.
Import Base Classical.
Import words.
Import finite_map alist.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QG QN QT QU QbL QJ QaX Qad.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QQ.
Import lemmas.
Import Qnj.
Import Parameters.
Import Qnj QaP QqW Qxs.
Import Parameters.
Import QqW Qnj QaI Qgb.
Import QaX QAn QbL QX0 Qax Qzz QQc Qgv.
Import QaM7 QaQ4 QaTz QaSk QaSn Qac QdmN Qdln QaLd QaU5 QaU7 Qgh QdmT QdmU QaUS.
Theorem tracked_allocating_typed_leaf `{pair_check:DescriptorPairCheck} {F}(start s t:state 64 F)h hp live kinds nib len vp vl arr count ret:mapped start ->base_addr start=n2w sourceBase ->reached QG.entry_call start(Yh guestFn_node_new_leaf)s ->Ydq s h hp live kinds ->Yek s h hp live kinds nib len ->YmM h vp vl ->indexed_node_data s h live kinds ->Yhc s arr h count ->w2n arr+16*count<=w2n h ->Ya s(strlit "nib")nib ->Ya s(strlit "nlen")len ->Ya s(strlit "vptr")vp ->Ya s(strlit "vlen")vl ->evaluate(Yh guestFn_node_new_leaf,s)=(Some(panSem.Return ret),t) ->ret=ValWord hp/\tracked_retained_typed_root s t h hp live kinds hp leaf_block arr count.
Proof.
intros M B Site Pool Buf Range Data Descs RoomD N Len Ptr Size Run.
pose proof Pool as(_&_&_&Heap&_&_&Room&_&_&_&_&Blocks&_).
destruct(YMN start s(Yh guestFn_node_new_leaf)M B eq_refl Site)as(base&PH&Lo&Cap&Al).
rewrite Heap in PH;injection PH as<-.
pose proof(path_mapped _ _ _ _ M Site)as Me.
destruct(fresh_indexed_leaf_data s t h hp live kinds nib len vp vl ret Me Heap(conj Lo Cap)Al ltac:(lia)Blocks Data Range N Len Ptr Size Run)as(_&More).
assert(Sc:YzK(List.map strlit["nib";"nlen";"vptr";"vlen"])s)by(intros k[<-|[<-|[<-|[<-|[]]]]];eexists;eassumption).
pose proof(Y3W s t hp ret(proj1 Me)Heap Cap Sc Run)as Fresh.
pose proof(YcgR s t h hp arr count 64 ret Fresh Descs RoomD ltac:(lia))as Ds.
destruct(YcKw start s t h hp live kinds nib len vp vl ret M B Site Pool Buf N Len Ptr Size Run)as(R&P&Buf1).
split;[exact R|exists(Yab hp(n2w 64)),(fun x=>live x \/x=hp),(Yf9 kinds hp leaf_block)].
split;[exact P|split;[exact More|split;[exact Ds|split;[right;reflexivity|split]]]].
- unfold Yf9;destruct(decide _);congruence.
- split;[|exact Buf1];intros n In;split;[left;exact In|unfold Yf9;destruct(decide _)as[->|_];[pose proof(proj1 Blocks hp In);pose proof(YkK(kinds hp));lia|reflexivity]].
Qed.
Theorem tracked_allocating_typed_extension `{pair_check:DescriptorPairCheck} {F}(start s t:state 64 F)h hp live kinds nib len child arr count ret:mapped start ->base_addr start=n2w sourceBase ->reached QG.entry_call start(Yh guestFn_node_new_ext)s ->Ydq s h hp live kinds ->Yek s h hp live kinds nib len ->YfI live child ->indexed_node_data s h live kinds ->Yhc s arr h count ->w2n arr+16*count<=w2n h ->Ya s(strlit "nib")nib ->Ya s(strlit "nlen")len ->Ya s(strlit "child")child ->evaluate(Yh guestFn_node_new_ext,s)=(Some(panSem.Return ret),t) ->ret=ValWord hp/\tracked_retained_typed_root s t h hp live kinds hp extension_block arr count.
Proof.
intros M B Site Pool Buf Valid Data Descs RoomD N Len Ch Run.
pose proof Pool as(_&_&_&Heap&_&_&Room&_&_&_&_&Blocks&_).
destruct(YMN start s(Yh guestFn_node_new_ext)M B eq_refl Site)as(base&PH&Lo&Cap&Al).
rewrite Heap in PH;injection PH as<-.
pose proof(path_mapped _ _ _ _ M Site)as Me.
assert(Ne:child<>hp).
{ intro Eq;subst child;destruct Valid as[Zero|In];[subst hp;change(2701131776<=0)in Lo;lia|pose proof(proj1 Blocks hp In);pose proof(YkK(kinds hp));lia]. }
destruct(fresh_indexed_extension_data s t h hp live kinds nib len child ret Me Heap(conj Lo Cap)Al Blocks Data Ne N Len Ch Run)as(_&More).
assert(Sc:YzK(List.map strlit["nib";"nlen";"child"])s)by(intros k[<-|[<-|[<-|[]]]];eexists;eassumption).
pose proof(YaAQ s t hp ret(proj1 Me)Heap Cap Sc Run)as Fresh.
pose proof(YcgR s t h hp arr count 56 ret Fresh Descs RoomD ltac:(lia))as Ds.
destruct(YcYi start s t h hp live kinds nib len child ret M B Site Pool Buf N Len Ch Valid Run)as(R&P&Buf1).
split;[exact R|exists(Yab hp(n2w 56)),(fun x=>live x \/x=hp),(Yf9 kinds hp extension_block)].
split;[exact P|split;[exact More|split;[exact Ds|split;[right;reflexivity|split]]]].
- unfold Yf9;destruct(decide _);congruence.
- split;[|exact Buf1];intros n In;split;[left;exact In|unfold Yf9;destruct(decide _)as[->|_];[pose proof(proj1 Blocks hp In);pose proof(YkK(kinds hp));lia|reflexivity]].
Qed.
Theorem framed_tracked_typed_split_edge(track:bool) `{pair_check:DescriptorPairCheck} {F}(s t:state 64 F)h hp live kinds hdr br child i idx name arr count:Ydq s h hp live kinds ->live br ->kinds br=branch_block ->YfI live child ->(Yj9 track)s hdr ->w2n hdr<=w2n h ->i<16 ->eval s idx=Some(ValWord(n2w i)) ->Ya s(strlit "br")br ->Ya s name child ->child<>br ->indexed_node_data s h live kinds ->Yhc s arr h count ->w2n arr+16*count<=w2n h ->evaluate(YbcI idx name,s)=(None,t) ->indexed_node_data t h live kinds/\Yhc t arr h count.
Proof.
intros P In Kind V T Low Small I Br Ch Ne Data Desc Room E.
set(addr:=Op asm.Add[Var Local(strlit "br");panLang.Const(n2w 32);Panop Mul[idx;panLang.Const(n2w 8)]]).
assert(A:eval s addr=Some(ValWord(slot_address br i))).
{ unfold addr;cbn[eval extra.OPT_MMAP];rewrite Br,I;change(Some(ValWord(br+(n2w 32+((n2w i*n2w 8)+n2w 0)))%w)=Some(ValWord(slot_address br i)));rewrite(proj1 WORD_ADD_0),word_mul_n2w,word_add_n2w;reflexivity. }
destruct(YbQ s t addr(Var Local name)(slot_address br i)child A Ch E)as(_&Cell&Away).
destruct P as(_&_&_&_&_&_&_&_&_&Above&_&Blocks&_).
assert(W:forall a,memory t a=if decide(a=slot_address br i)then Word child else memory s a)by(intros;destruct(decide _)as[->|N];[exact Cell|exact(Away _ N)]).
exact(tracked_write_indexed_child s t h hp live kinds br(32+i*8)child arr count Blocks In ltac:(lia)ltac:(rewrite Kind;change(32+i*8+8<=176);lia)ltac:(exists br;split;[exact In|right;rewrite Kind;exists i;auto])Ne W Data Desc Room ltac:(specialize(Above br In);lia)).
Qed.
End Qdmn.
Module Qdmo.
Import QaOC QaTk QfL QgE QaRj Q1e QaD.
Import Base Classical.
Import words.
Import finite_map alist.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qaf QG QN QT QU QbL QJ QaX.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QaZ QaO Qkd QQ.
Import lemmas.
Import Qnj.
Import Parameters.
Import Qnj QaP QqW Qaa.
Import Parameters.
Import QqW Qnj QgE QaO Qgb.
Import QaX QAn QbL Qgb.
Import asm.
Import QBA QAn QaLd QER QaRj QaOH QaMD Qzz QQc QaPR QaUS QaUA QaU5 Qgh QaSn QaSk QaOE Qdmn QdmW QdmT Qdln QaUT.
Theorem framed_tracked_typed_old_suffix_wrap(track:bool) `{pair_check:DescriptorPairCheck} {F}(start s t:state 64 F)h hp live kinds hdr br child seg sl pl arr count:mapped start ->base_addr start=n2w sourceBase ->reached QG.entry_call start YcJt s ->Ydq s h hp live kinds ->live br ->kinds br=branch_block ->YfI live child ->Yek s h hp live kinds seg sl ->w2n pl<w2n sl ->w2n hdr<=w2n h ->(Yj9 track)s hdr ->Ya s(strlit "br")br ->Ya s(strlit "child")child ->Ya s(strlit "seg")seg ->Ya s(strlit "sal")(sl-pl)%w ->Ya s(strlit "pl")pl ->indexed_node_data s h live kinds ->Yhc s arr h count ->w2n arr+16*count<=w2n h ->evaluate(YcJt,s)=(None,t) ->tracked_retained_typed_root s t h hp live kinds br branch_block arr count/\(Yj9 track)t hdr.
Proof.
intros M B At Pool Live Kind Valid Buf Fit Low Tab Br Ch Seg Sal Pl Data Desc Room Run.
let q:=eval hnf in YcJt in lazymatch q with DecCall _ _ _ ?es _=>set(args:=es)end.
change(evaluate(DecCall(strlit "ex")One(strlit "node_new_ext")args(YbcI(YcJr(strlit "seg"))(strlit "ex")),s)=(None,t))in Run.
destruct(YBz _ _ _ _ _ _ _ _ _ At Run)as(vs&pc&ls&rt&val&u&fin&Args&Look&Enter&Alloc&_&Site&Store& ->).
unfold args in Args;cbn[extra.OPT_MMAP eval]in Args;rewrite Seg,Pl,Sal,Ch in Args;injection Args as<-.
assert(D:FLOOKUP Yi(strlit "node_new_ext")=Some(List.map(fun k=>(strlit k,One))["nib";"nlen";"child"],(Yh guestFn_node_new_ext,One)))by(vm_compute;reflexivity).
unfold lookup_code in Look;rewrite(YJ _ _(proj1 M)_ _ At),D in Look;destruct(_&&_)%bool eqn:Sh in Look;[injection Look as<- <- <-|discriminate Look].
lazymatch type of Alloc with evaluate(_,?st)=_=>set(en:=st)in*end.
set(off:=(pl+n2w 1)%w).
assert(Suf:Yek s h hp live kinds(seg+off)%w(sl-off)%w).
{ apply(Y87 _ _ _ _ _ _ _ _ Buf);unfold off;rewrite Yo by(pose proof(w2n_lt sl);lia);lia. }
assert(Args':Ya en(strlit "nib")(seg+off)%w/\Ya en(strlit "nlen")(sl-off)%w/\Ya en(strlit "child")child).
{ unfold en,off,Ya;cbn[set_locals locals list.ZIP list.MAP List.map];rewrite !FLOOKUP_FUPDATE_LIST;rewrite ?(proj1 WORD_ADD_0);replace(sl-(pl+n2w 1))%w with((sl-pl)-n2w 1)%w by word_ring;repeat split. }
destruct Args' as(N&L&C).
pose proof((YcVk track)start en u h hp live kinds(seg+off)%w(sl-off)%w child val hdr M B Enter Pool Suf N L C Valid Low Tab Alloc)as Tu.
destruct(tracked_allocating_typed_extension start en u h hp live kinds(seg+off)%w(sl-off)%w child arr count val M B Enter Pool Suf Valid Data Desc Room N L C Alloc)as(-> &nh&more&ks&P2&Du&Vu&Fresh&_&Grow&Keep).
lazymatch type of Store with evaluate(_,?st)=_=>set(after:=st)in*end.
assert(Loc:Ya after(strlit "br")br/\Ya after(strlit "ex")hp/\Ya after(strlit "seg")seg/\Ya after(strlit "pl")pl)by(unfold after,Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;auto).
destruct Loc as(Br2&Ex&Seg2&Pl2);destruct(Grow br Live)as(B2&K2);rewrite Kind in K2.
destruct(YccG after h nh more ks seg sl pl(strlit "seg")(Keep _ _ Buf)Fit Seg2 Pl2)as(i&Small&Idx).
destruct((YccH track)after fin h nh more ks hdr br hp i(YcJr(strlit "seg"))(strlit "ex")P2 B2 K2(or_intror Fresh)Tu Low Small Idx Br2 Ex Store)as(Pf&Tf&Last&_).
pose proof Pool as(_&_&_&_&_&_&_&_&_&_&_&Blocks&_).
assert(Ne:hp<>br)by(intro Eq;subst br;pose proof(proj1 Blocks hp Live);pose proof(YkK(kinds hp));lia).
destruct((framed_tracked_typed_split_edge track)after fin h nh more ks hdr br hp i(YcJr(strlit "seg"))(strlit "ex")arr count P2 B2 K2(or_intror Fresh)Tu Low Small Idx Br2 Ex Ne Du Vu Room Store)as(Df&Vf).
split;[exists nh,more,ks;split;[exact Pf|split;[exact Df|split;[exact Vf|]]];split;[exact B2|split;[exact K2|split;[exact Grow|intros a l W;exact(Last _ _(Keep _ _ W))]]]|exact Tf].
Qed.
Theorem framed_tracked_typed_new_suffix_leaf(track:bool) `{pair_check:DescriptorPairCheck} {F}(start s t:state 64 F)h hp live kinds hdr br rk rl pl i ptr size arr count:mapped start ->base_addr start=n2w sourceBase ->reached QG.entry_call start YcJu s ->Ydq s h hp live kinds ->live br ->kinds br=branch_block ->Yek s h hp live kinds rk rl ->w2n pl<w2n rl ->i<16 ->w2n hdr<=w2n h ->(Yj9 track)s hdr ->Ya s(strlit "br")br ->Ya s(strlit "idx")(n2w i) ->Ya s(strlit "rk")rk ->Ya s(strlit "kal")(rl-pl)%w ->Ya s(strlit "pl")pl ->Ya s(strlit "vptr")ptr ->Ya s(strlit "vlen")size ->indexed_node_data s h live kinds ->YmM h ptr size ->Yhc s arr h count ->w2n arr+16*count<=w2n h ->evaluate(YcJu,s)=(None,t) ->tracked_retained_typed_root s t h hp live kinds br branch_block arr count/\(Yj9 track)t hdr.
Proof.
intros M B At Pool Live Kind Buf Fit Small Low Tab Br Idx RK Kal Pl V Sz Data Range Desc Room Run.
let q:=eval hnf in YcJu in lazymatch q with DecCall _ _ _ ?es _=>set(args:=es)end.
change(evaluate(DecCall(strlit "lf")One(strlit "node_new_leaf")args(YbcI(Var Local(strlit "idx"))(strlit "lf")),s)=(None,t))in Run.
destruct(YBz _ _ _ _ _ _ _ _ _ At Run)as(vs&pc&ls&rt&val&u&fin&Args&Look&Enter&Alloc&_&Site&Store& ->).
unfold args in Args;cbn[extra.OPT_MMAP eval]in Args;rewrite RK,Pl,Kal,V,Sz in Args;injection Args as<-.
assert(D:FLOOKUP Yi(strlit "node_new_leaf")=Some(List.map(fun k=>(strlit k,One))["nib";"nlen";"vptr";"vlen"],(Yh guestFn_node_new_leaf,One)))by(vm_compute;reflexivity).
unfold lookup_code in Look;rewrite(YJ _ _(proj1 M)_ _ At),D in Look;destruct(_&&_)%bool in Look;[injection Look as<- <- <-|discriminate Look].
lazymatch type of Alloc with evaluate(_,?st)=_=>set(en:=st)in*end.
set(off:=(pl+n2w 1)%w).
assert(Suf:Yek s h hp live kinds(rk+off)%w(rl-off)%w)by(apply(Y87 _ _ _ _ _ _ _ _ Buf);unfold off;rewrite Yo by(pose proof(w2n_lt rl);lia);lia).
assert(Args':Ya en(strlit "nib")(rk+off)%w/\Ya en(strlit "nlen")(rl-off)%w/\Ya en(strlit "vptr")ptr/\Ya en(strlit "vlen")size).
{ unfold en,off,Ya;cbn[set_locals locals list.ZIP list.MAP List.map];rewrite !FLOOKUP_FUPDATE_LIST;rewrite ?(proj1 WORD_ADD_0);replace(rl-(pl+n2w 1))%w with((rl-pl)-n2w 1)%w by word_ring;repeat split. }
destruct Args' as(N&L&P&Len).
destruct((YcXZ track)start en u h hp live kinds hdr(rk+off)%w(rl-off)%w ptr size val M B Enter Pool Suf Low Tab N L P Len Alloc)as(_&_&Tu&_).
destruct(tracked_allocating_typed_leaf start en u h hp live kinds(rk+off)%w(rl-off)%w ptr size arr count val M B Enter Pool Suf Range Data Desc Room N L P Len Alloc)as(-> &nh&more&ks&P2&Du&Vu&Fresh&_&Grow&Keep).
lazymatch type of Store with evaluate(_,?st)=_=>set(after:=st)in*end.
assert(Loc:Ya after(strlit "br")br/\Ya after(strlit "lf")hp/\Ya after(strlit "idx")(n2w i))by(unfold after,Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;auto).
destruct Loc as(Br2&Lf&Id);destruct(Grow br Live)as(B2&K2);rewrite Kind in K2.
destruct((YccH track)after fin h nh more ks hdr br hp i(Var Local(strlit "idx"))(strlit "lf")P2 B2 K2(or_intror Fresh)Tu Low Small Id Br2 Lf Store)as(Pf&Tf&Last&_).
pose proof Pool as(_&_&_&_&_&_&_&_&_&_&_&Blocks&_).
assert(Ne:hp<>br)by(intro Eq;subst br;pose proof(proj1 Blocks hp Live);pose proof(YkK(kinds hp));lia).
destruct((framed_tracked_typed_split_edge track)after fin h nh more ks hdr br hp i(Var Local(strlit "idx"))(strlit "lf")arr count P2 B2 K2(or_intror Fresh)Tu Low Small Id Br2 Lf Ne Du Vu Room Store)as(Df&Vf).
split;[exists nh,more,ks;split;[exact Pf|split;[exact Df|split;[exact Vf|]]];split;[exact B2|split;[exact K2|split;[exact Grow|intros a l W;exact(Last _ _(Keep _ _ W))]]]|exact Tf].
Qed.
Theorem framed_tracked_typed_new_split_side(track:bool) `{pair_check:DescriptorPairCheck} {F}(start s t:state 64 F)h hp live kinds hdr br rk rl pl ptr size arr count ret:mapped start ->base_addr start=n2w sourceBase ->reached QG.entry_call start YcJs s ->Ydq s h hp live kinds ->live br ->kinds br=branch_block ->Yek s h hp live kinds rk rl ->w2n pl<=w2n rl ->w2n hdr<=w2n h ->(Yj9 track)s hdr ->Ya s(strlit "br")br ->Ya s(strlit "rk")rk ->Ya s(strlit "rl")rl ->Ya s(strlit "pl")pl ->Ya s(strlit "vptr")ptr ->Ya s(strlit "vlen")size ->indexed_node_data s h live kinds ->YmM h ptr size ->Yhc s arr h count ->w2n arr+16*count<=w2n h ->evaluate(YcJs,s)=(Some(panSem.Return ret),t) ->ret=ValWord br/\tracked_retained_typed_root s t h hp live kinds br branch_block arr count/\(Yj9 track)t hdr.
Proof.
intros M B At Pool In Kind Buf Fit Low Tab Br RK RL Pl P V Data Range Descs Room E.
destruct(declaration_return_frame _ _ _ _ _ _ _ _ _ At E)as(kal&fin&Read&Sh&SeqAt&Body& ->).
change(eval s(Op asm.Sub[Var Local(strlit "rl");Var Local(strlit "pl")])=Some kal)in Read;cbn[eval extra.OPT_MMAP]in Read;rewrite RL,Pl in Read;injection Read as<-.
lazymatch type of Body with evaluate(_,?st)=_=>set(en:=st)in*end.
lazymatch type of Body with evaluate(Seq ?p ?q,_)=_=>destruct(YaE p q _ _ _ eq_refl Body)as(u&Choice&Return)end.
pose proof(reached_child _ _ _ _ _ _ SeqAt(seq_left_run _ _ _))as Site.
assert(L:Ya en(strlit "br")br/\Ya en(strlit "vptr")ptr/\Ya en(strlit "vlen")size).
{ unfold en,Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;auto. }
destruct L as(BrE&Pe&Ve).
assert(BrU:Ya u(strlit "br")br).
{ unfold Ya;lazymatch type of Choice with evaluate(?p,_)=_=>rewrite(Ybf(strlit "br")p eq_refl _ _ _ Choice I)end;exact BrE. }
destruct(Yml u _(Var Local(strlit "br"))br ret BrU Return)as(-> & ->);split;[reflexivity|].
assert(Args:Ya en(strlit "rk")rk/\Ya en(strlit "pl")pl/\Ya en(strlit "kal")(rl-pl)%w)by(unfold en,Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;auto).
destruct Args as(K&PlE&Kal);pose proof(branch_guard en _(rl-pl)%w(n2w 0)Kal)as G;destruct(bool_decide((rl-pl)%w=n2w 0))eqn:Side.
- rewrite(Yri _ _ _ _ G)in Choice.
destruct(tracked_typed_terminal_post en u h hp live kinds br(strlit "vptr")(strlit "vlen")ptr size arr count Pool In Kind BrE Pe Ve Data Range Descs Room Choice)as(nh&more&ks&Pf&Du&Vu&Member&Kbr&_&Grow&Keep).
split;[exists nh,more,ks;auto 9|exact((YcVf track)en u h hp live kinds br _ _ ptr size hdr Pool In Kind BrE Pe Ve Low Tab Choice)].
- lazymatch type of Choice with evaluate(If ?g ?p ?q,_)=_=>pose proof(reached_child _ _ _ _ _ _ Site(branch_run g p q en _ G))as AtDec end.
rewrite(Ym8 _ _ _ _ G)in Choice.
assert(Less:w2n pl<w2n rl).
{ assert(Ne:(rl-pl)%w<>n2w 0)by(intro Eq;rewrite Eq in Side;discriminate).
assert(w2n(rl-pl)%w<>0)by(intro Eq;apply Ne;rewrite<-(n2w_w2n(rl-pl)%w),Eq;reflexivity).
rewrite word_sub_w2n in H by(apply WORD_LS;exact Fit);lia. }
destruct(YvS _ _ _ _ _ _ _ _ AtDec Choice)as(iw&last&ReadI&AtSeq&Run& ->).
destruct(YccG en h hp live kinds rk rl pl(strlit "rk")Buf Less K PlE)as(i&Small&I);change(eval en(YcJr(strlit "rk"))=Some iw)in ReadI;rewrite I in ReadI;injection ReadI as<-.
destruct(Ya2 _ _ _ _ Run)as(z&Check&Alloc);pose proof(reached_child _ _ _ _ _ _ AtSeq(seq_right_run _ _ _ _ Check))as AllocAt.
lazymatch type of Check with evaluate(_,?st)=_=>set(inner:=st)in*end.
pose proof(YID _ _ inner z(YJ _ _(proj1 M)_ _ AtSeq)Check)as ->.
assert(Ops:Ya inner(strlit "br")br/\Ya inner(strlit "idx")(n2w i) /\Ya inner(strlit "rk")rk/\Ya inner(strlit "kal")(rl-pl)%w/\Ya inner(strlit "pl")pl/\Ya inner(strlit "vptr")ptr/\Ya inner(strlit "vlen")size)by(unfold inner,en,Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;auto 8).
destruct Ops as(BrI&Id&Ki&Ka&PlI&Pi&Vi);exact((framed_tracked_typed_new_suffix_leaf track)start inner last h hp live kinds hdr br rk rl pl i ptr size arr count M B AllocAt Pool In Kind Buf Less Small Low Tab BrI Id Ki Ka PlI Pi Vi Data Range Descs Room Alloc).
Qed.
End Qdmo.
Module Qdmp.
Import QaOC QaTk QaPU QaM7.
Import Base Classical.
Import words.
Import finite_map alist.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qaf QG QN QT QU QbL QJ QaX Qad.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QaO QQ.
Import lemmas.
Import Qtj Qnj.
Import Parameters.
Import Qnj QaP QqW.
Import Parameters.
Import QqW Qnj QaO Qgb.
Import QaX QAn QbL QX0 Qgb.
Import asm.
Import QaLb QJP QBA QX0 QdF QAn QaLc QaLd Q1e QaD QaLf QaRj Qzz QQc QaUS QaUT QaU5 QaSn Qgh QaSk QaTz QaTw Qac Qdmn Qdmo QdmT Qdln QdmM QaUU.
Definition framed_tracked_typed_suffix_update(track:bool) `{pair_check:DescriptorPairCheck} {F}(start:state 64 F)h hdr arr count:=forall s t hp live kinds br child rk rl seg sl pl ptr size ret,reached QG.entry_call start YcJq s ->Ydq s h hp live kinds ->live br ->kinds br=branch_block ->YfI live child ->Yek s h hp live kinds seg sl ->Yek s h hp live kinds rk rl ->(Yj9 track)s hdr ->Ya s(strlit "br")br ->Ya s(strlit "child")child ->Ya s(strlit "seg")seg ->Ya s(strlit "sl")sl ->Ya s(strlit "rk")rk ->Ya s(strlit "rl")rl ->Ya s(strlit "pl")pl ->Ya s(strlit "vptr")ptr ->Ya s(strlit "vlen")size ->w2n pl<w2n sl ->w2n pl<=w2n rl ->child<>br ->indexed_node_data s h live kinds ->YmM h ptr size ->Yhc s arr h count ->w2n arr+16*count<=w2n h ->evaluate(YcJq,s)=(Some(panSem.Return ret),t) ->ret=ValWord br/\tracked_retained_typed_root s t h hp live kinds br branch_block arr count/\(Yj9 track)t hdr.
Theorem framed_tracked_typed_suffix_update_closed(track:bool) `{pair_check:DescriptorPairCheck} {F}(start:state 64 F)h hdr arr count:mapped start ->base_addr start=n2w sourceBase ->w2n hdr<=w2n h ->(framed_tracked_typed_suffix_update track)start h hdr arr count.
Proof.
intros M B Low s t hp live kinds br child rk rl seg sl pl ptr size ret At Pool Live Kind Valid Old Buf Tab Br Ch Se Sl Rk Rl Pl P V Short Rem Ne Data Range Desc Room E.
destruct(declaration_return_frame _ _ _ _ _ _ _ _ _ At E)as(sal&fin&Read&Sh&SeqAt&Body& ->).
change(eval s(Op asm.Sub[Var Local(strlit "sl");Var Local(strlit "pl")])=Some sal)in Read;cbn[eval extra.OPT_MMAP]in Read;rewrite Sl,Pl in Read;injection Read as<-.
lazymatch type of Body with evaluate(_,?st)=_=>set(en:=st)in*end.
lazymatch type of Body with evaluate(Seq ?p ?q,_)=_=>destruct(YaE p q _ _ _ eq_refl Body)as(u&Direct&Rest)end.
lazymatch type of Rest with evaluate(Seq ?p ?q,_)=_=>destruct(YaE p q _ _ _ eq_refl Rest)as(z&Wrap&Last)end.
pose proof(reached_child _ _ _ _ _ _ SeqAt(seq_left_run _ _ _))as DirAt.
pose proof(reached_child _ _ _ _ _ _ SeqAt(seq_right_run _ _ _ _ Direct))as RestAt.
pose proof(reached_child _ _ _ _ _ _ RestAt(seq_left_run _ _ _))as WrapAt.
pose proof(reached_child _ _ _ _ _ _ RestAt(seq_right_run _ _ _ _ Wrap))as LastAt.
assert(L:Ya en(strlit "br")br/\Ya en(strlit "child")child/\Ya en(strlit "seg")seg/\Ya en(strlit "pl")pl/\Ya en(strlit "sal")(sl-pl)%w)by(unfold en,Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;auto 6).
destruct L as(Be&Ce&Seg&PlE&Sal).
assert(First:Ydq u h hp live kinds/\indexed_node_data u h live kinds/\Yhc u arr h count/\(Yj9 track)u hdr/\forall k l,Yek s h hp live kinds k l ->Yek u h hp live kinds k l).
{ destruct(YcJx start en u _ _ _ DirAt Direct)as[(_&Put)|(_&Skip)].
- destruct(YccG en h hp live kinds seg sl pl(strlit "seg")Old Short Seg PlE)as(i&Small&Id).
destruct((YccH track)en u h hp live kinds hdr br child i(YcJr(strlit "seg"))(strlit "child")Pool Live Kind Valid Tab Low Small Id Be Ce Put)as(Pu&Tu&Keep&_).
destruct((framed_tracked_typed_split_edge track)en u h hp live kinds hdr br child i(YcJr(strlit "seg"))(strlit "child")arr count Pool Live Kind Valid Tab Low Small Id Be Ce Ne Data Desc Room Put)as(Du&Vu);auto 6.
- rewrite evaluate_eqn in Skip;injection Skip as<-;auto 6. }
destruct First as(Pu&Du&Vu&Tu&KeepU).
lazymatch type of Direct with evaluate(?p,_)=_=>set(direct:=p)in*end.
lazymatch type of Wrap with evaluate(?p,_)=_=>set(wrap:=p)in*end.
assert(Ku:forall k w,framed k direct=true ->Ya en k w ->Ya u k w)by(intros k w Fd H;unfold Ya;rewrite(Ybf k direct Fd _ _ _ Direct I);exact H).
assert(Second:tracked_retained_typed_root u z h hp live kinds br branch_block arr count/\(Yj9 track)z hdr).
{ destruct(YcJx start u z _ _ _ WrapAt Wrap)as[(Act&Alloc)|(_&Skip)].
- exact((framed_tracked_typed_old_suffix_wrap track)start u z h hp live kinds hdr br child seg sl pl arr count M B Act Pu Live Kind Valid(KeepU _ _ Old)Short Low Tu(Ku(strlit "br")_ eq_refl Be)(Ku(strlit "child")_ eq_refl Ce)(Ku(strlit "seg")_ eq_refl Seg)(Ku(strlit "sal")_ eq_refl Sal)(Ku(strlit "pl")_ eq_refl PlE)Du Vu Room Alloc).
- rewrite evaluate_eqn in Skip;injection Skip as<-;split;[exists hp,live,kinds;auto 9|exact Tu]. }
destruct Second as((nh&more&ks&Pz&Dz&Vz&Bz&Kz&Grow&KeepZ) &Tz).
assert(K:forall k w,framed k direct=true ->framed k wrap=true ->k<>strlit "sal" ->Ya s k w ->Ya z k w).
{ intros k w Fd Fw Different H;unfold Ya;rewrite(Ybf k wrap Fw _ _ _ Wrap I),(Ybf k direct Fd _ _ _ Direct I);unfold en;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide _);congruence. }
destruct((framed_tracked_typed_new_split_side track)start z fin h nh more ks hdr br rk rl pl ptr size arr count ret M B LastAt Pz Bz Kz(KeepZ _ _(KeepU _ _ Buf))Rem Low Tz(K(strlit "br")_ eq_refl eq_refl ltac:(discriminate)Br)(K(strlit "rk")_ eq_refl eq_refl ltac:(discriminate)Rk)(K(strlit "rl")_ eq_refl eq_refl ltac:(discriminate)Rl)(K(strlit "pl")_ eq_refl eq_refl ltac:(discriminate)Pl)(K(strlit "vptr")_ eq_refl eq_refl ltac:(discriminate)P)(K(strlit "vlen")_ eq_refl eq_refl ltac:(discriminate)V)Dz Range Vz Room Last)as(R& (nh2&final&tags&Pf&Df&Vf&Bf&Kf&Grow2&KeepF) &Tf).
split;[exact R|split;[exists nh2,final,tags;split;[exact Pf|split;[exact Df|split;[exact Vf|]]];split;[exact Bf|split;[exact Kf|split]]|exact Tf]].
- intros n H;destruct(Grow n H)as(H1&X);destruct(Grow2 n H1)as(H2&Y);split;[exact H2|congruence].
- intros a l H;exact(KeepF _ _(KeepZ _ _(KeepU _ _ H))).
Qed.
Theorem framed_tracked_typed_extension_split_body(track:bool) `{pair_check:DescriptorPairCheck} {F}(start s t:state 64 F)h hp live kinds hdr node rk rl seg sl pl ptr size arr count ret:mapped start ->base_addr start=n2w sourceBase ->reached QG.entry_call start YcJp s ->Ydq s h hp live kinds ->live node ->kinds node=extension_block ->Yek s h hp live kinds rk rl ->(Yj9 track)s hdr ->w2n hdr<=w2n h ->Ya s(strlit "node")node ->Ya s(strlit "rk")rk ->Ya s(strlit "rl")rl ->Ya s(strlit "vptr")ptr ->Ya s(strlit "vlen")size ->Ya s(strlit "pl")pl ->memory s(node+n2w 32)%w=Word seg ->memory s(node+n2w 40)%w=Word sl ->w2n pl<w2n sl ->w2n pl<=w2n rl ->indexed_node_data s h live kinds ->YmM h ptr size ->Yhc s arr h count ->w2n arr+16*count<=w2n h ->evaluate(YcJp,s)=(Some(panSem.Return ret),t) ->ret=ValWord hp/\tracked_retained_typed_root s t h hp live kinds hp branch_block arr count/\(Yj9 track)t hdr.
Proof.
intros M B At Pool In Kind Buf Table Low N Rk Rl P V Pl Seg Size Short Rem Data Range Desc RoomD E.
destruct(declaration_return_frame _ _ _ _ _ _ _ _ _ At E)as(x&last&Read&_&At1&Run1& ->).
pose proof(Yxc s node 32 seg x N Seg Read)as ->.
set(a:=set_var(strlit "seg")(ValWord seg)s)in*.
assert(Na:Ya a(strlit "node")node)by(unfold a,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact N).
destruct(declaration_return_frame _ _ _ _ _ _ _ _ _ At1 Run1)as(y&end2&Read2&_&At2&Run2& ->).
pose proof(Yxc a node 40 sl y Na Size Read2)as ->.
set(b:=set_var(strlit "sl")(ValWord sl)a)in*.
assert(Nb:Ya b(strlit "node")node)by(unfold b,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact Na).
destruct(declaration_return_frame _ _ _ _ _ _ _ _ _ At2 Run2)as(z&end3&Read3&_&At3&Run3& ->).
destruct(memory s(node+n2w 48)%w)as[child]eqn:Cell;pose proof(Yxc b node 48 child z Nb Cell Read3)as ->.
set(c:=set_var(strlit "child")(ValWord child)b)in*.
destruct(YrJ _ _ _ _ _ _ _ _ _ _ At3 Run3)as(vs&pc&ls&rt&val&u&fin&Args&Look&Enter&Alloc&Shape&Site&Tail& ->).
assert(D:FLOOKUP Yi(strlit "node_new_branch")=Some([],(Yh guestFn_node_new_branch,One)))by(vm_compute;reflexivity).
change(lookup_code(code c)(strlit "node_new_branch")vs=Some(pc,(ls,rt)))in Look.
pose proof(YJ _ _(proj1 M)_ _ At3)as Code;unfold lookup_code in Look;rewrite Code,D in Look;destruct(_&&_)%bool in Look;[injection Look as<- <- <-|discriminate Look].
lazymatch type of Alloc with evaluate(_,?st)=_=>set(en:=st)in*end.
pose proof Pool as(_&_&_&H0&_&_&Room&_&_&_&_&Blocks&Graph&_).
destruct(YMN start en(Yh guestFn_node_new_branch)M B eq_refl Enter)as(base&Ptr&Lo&Cap&Al);change(FLOOKUP(globals s)(strlit "heap_ptr")=Some(ValWord base))in Ptr;rewrite H0 in Ptr;injection Ptr as<-.
destruct(fresh_indexed_branch_data en u h hp live kinds val(path_mapped _ _ _ _ M Enter)H0(conj Lo Cap)Al Blocks Data Alloc)as(_&Du).
pose proof(YaGn en u hp val Code H0 Cap Al Alloc)as Fresh0.
pose proof(YcgR en u h hp arr count 176 val Fresh0 Desc RoomD ltac:(lia))as Vu.
destruct(YaGn en u hp val Code H0 Cap Al Alloc)as(_&_&_&Gl&Away).
assert(Tu:(Yj9 track)u hdr)by(apply((Y6X track)en u hdr hdr Table(N.le_refl _));[rewrite Gl,FLOOKUP_UPDATE;reflexivity|exact(proj1(evaluate_invariants _ _ _ _ Alloc))|intros addr _ H;apply Away;left;lia]).
destruct(YcKv start en u h hp live kinds val M B Enter Pool Alloc)as(-> &New&Keep).
lazymatch type of Tail with evaluate(_,?st)=_=>set(after:=st)in*end.
assert(Loc:Ya after(strlit "br")hp/\Ya after(strlit "child")child/\Ya after(strlit "seg")seg/\Ya after(strlit "sl")sl/\Ya after(strlit "rk")rk/\Ya after(strlit "rl")rl/\Ya after(strlit "pl")pl/\Ya after(strlit "vptr")ptr/\Ya after(strlit "vlen")size).
{ unfold after,c,b,a,Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;auto 10. }
destruct Loc as(Br&Ch&Se&Sl&K&L&Pf&Pt&Sz).
pose proof(YcXf s h hp live kinds node seg sl Pool In(or_intror Kind)Seg Size)as SegB.
pose proof(proj2(Graph node In))as Edge;rewrite Kind in Edge;change(YfI live(theWord(memory s(node+n2w 48)%w)))in Edge;rewrite Cell in Edge;change(YfI live child)in Edge.
set(nh:=Yab hp(n2w 176));set(more:=fun x=>live x \/x=hp);set(ks:=Yf9 kinds hp branch_block).
assert(Pu:Ydq after h nh more ks)by exact New.
assert(BrLive:more hp)by(right;reflexivity).
assert(BrKind:ks hp=branch_block)by(unfold ks,Yf9;destruct(decide _);congruence).
assert(Grow:forall x,live x ->more x/\ks x=kinds x).
{ intros x X;split;[left;exact X|unfold ks,Yf9;destruct(decide _)as[->|_];[pose proof(proj1 Blocks hp X);pose proof(YkK(kinds hp));lia|reflexivity]]. }
pose proof Keep as Preserve.
assert(Ne:child<>hp)by(intro Eq;subst child;destruct Edge as[Z0|I0];[subst hp;change(2701131776<=0)in Lo;lia|pose proof(proj1 Blocks hp I0);pose proof(YkK(kinds hp));lia]).
assert(NewChild:YfI more child)by(destruct Edge as[Z|V1];[left;exact Z|right;exact(proj1(Grow child V1))]).
destruct((framed_tracked_typed_suffix_update_closed track)start h hdr arr count M B Low after fin nh more ks hp child rk rl seg sl pl ptr size ret Site Pu BrLive BrKind NewChild(Preserve _ _ SegB)(Preserve _ _ Buf)Tu Br Ch Se Sl K L Pf Pt Sz Short Rem Ne Du Range Vu RoomD Tail)as(R& (endhp&finlive&finks&Pfin&Dfin&Vfin&Mem&Rkind&Grow2&Last) &Tab).
split;[exact R|split;[exists endhp,finlive,finks;split;[exact Pfin|split;[exact Dfin|split;[exact Vfin|]]];split;[exact Mem|split;[exact Rkind|split]]|exact Tab]].
- intros n V1;destruct(Grow n V1)as(V2&K2);destruct(Grow2 n V2)as(V3&K3);split;[exact V3|congruence].
- intros k l Buffer;exact(Last _ _(Preserve _ _ Buffer)).
Qed.
End Qdmp.
Module Qdmq.
Import QaOC QaTk.
Import Base Classical.
Import words.
Import finite_map alist.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qaf QG QN QT QU QbL QJ QaX.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QQ.
Import lemmas.
Import Qnj.
Import Parameters.
Import Qnj QaP.
Import Parameters.
Import Qnj Qgb.
Import QaX QAn QaN QbL QRE Qgb.
Import QaLZ QaOH Qzz QQc QaUS QaU5 QaSn Qdmn QdmT Qdln QaUV.
Theorem framed_tracked_typed_split_wrap(track:bool) `{pair_check:DescriptorPairCheck} {F}(start s t:state 64 F)h hp live kinds hdr seg pl br arr count:mapped start ->base_addr start=n2w sourceBase ->reached QG.entry_call start YcJn s ->Ydq s h hp live kinds ->Yek s h hp live kinds seg pl ->live br ->(Yj9 track)s hdr ->w2n hdr<=w2n h ->Ya s(strlit "seg")seg ->Ya s(strlit "pl")pl ->Ya s(strlit "br")br ->indexed_node_data s h live kinds ->Yhc s arr h count ->w2n arr+16*count<=w2n h ->evaluate(YcJn,s)=(None,t) ->exists r k,Ya t(strlit "r")r/\(r=br \/r=hp) /\tracked_retained_typed_root s t h hp live kinds r k arr count/\(Yj9 track)t hdr.
Proof.
intros M B At Pool Buf In Tab Low Se Pl Br Data Desc Room E.
let p:=eval hnf in YcJn in lazymatch p with If ?g ?yes ?no=>set(test:=g);set(alloc:=yes);set(direct:=no)end.
change(evaluate(If test alloc direct,s)=(None,t))in E.
pose proof E as Choice;rewrite evaluate_eqn in Choice;cbn[evaluate_body]in Choice.
destruct(eval s test)as[[[w]| |]|]eqn:G;try discriminate Choice.
pose proof(reached_child _ _ _ _ _ _ At(branch_run test alloc direct s w G))as Side.
destruct(negb _)eqn:T in Choice,Side.
- destruct(Yqm _ _ _ _ _ Choice)as(vs&pc&ls&rt&v&z&Args&Look&Run& ->).
assert(Enter:reached QG.entry_call start pc(set_locals ls(dec_clock s))).
{ eapply reached_child;[exact Side|eapply called_run with(rt:=rt);exists vs;split;[exact Args|split;[exact Look|eapply YA6;exact Choice]]]. }
change(extra.OPT_MMAP(eval s)[Var Local(strlit "seg");Var Local(strlit "pl");Var Local(strlit "br")]=Some vs)in Args.
cbn[extra.OPT_MMAP eval]in Args;rewrite Se,Pl,Br in Args;injection Args as<-.
assert(D:FLOOKUP Yi(strlit "node_new_ext")=Some([(strlit "nib",One);(strlit "nlen",One);(strlit "child",One)],(Yh guestFn_node_new_ext,One)))by(vm_compute;reflexivity).
unfold lookup_code in Look;rewrite(YJ _ _(proj1 M)_ _ At),D in Look;destruct(_&&_)%bool in Look;[injection Look as<- <- <-|discriminate Look].
lazymatch type of Run with evaluate(_,?st)=_=>set(en:=st)in*end.
assert(A:Ya en(strlit "nib")seg/\Ya en(strlit "nlen")pl/\Ya en(strlit "child")br).
{ unfold en,Ya;cbn[set_locals locals list.ZIP list.MAP List.map];rewrite !FLOOKUP_FUPDATE_LIST;repeat split. }
destruct A as(N&L&C).
pose proof((YcVk track)start en z h hp live kinds seg pl br v hdr M B Enter Pool Buf N L C(or_intror In)Low Tab Run)as Tz.
destruct(tracked_allocating_typed_extension start en z h hp live kinds seg pl br arr count v M B Enter Pool Buf(or_intror In)Data Desc Room N L C Run)as(-> &Post).
exists hp,extension_block;split;[reflexivity|split;[right;reflexivity|exact(conj Post Tz)]].
- change(evaluate(Assign Local(strlit "r")(Var Local(strlit "br")),s)=(None,t))in Choice.
rewrite(YMo _ _ _ _ _ Br Choice);exists br,(kinds br);split;[reflexivity|split;[left;reflexivity|split;[exists hp,live,kinds;auto 9|exact Tab]]].
Qed.
End Qdmq.
Module Qdmr.
Import QaOC QaTk.
Import Base Classical.
Import words.
Import finite_map alist.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qaf QG QN QT QU QbL QJ QaX.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QaB QQ.
Import lemmas.
Import Qtj Qnj.
Import Parameters.
Import Qnj QaP.
Import Parameters.
Import Qnj QaB Qgb.
Import QaX QAn QbL Qgb.
Import QaLY QaLZ.
Import asm.
Import QaLb QaMD QaPU QQc Qzz QaUU QaUV QaU5 QaSn Qgh Qdmp Qdmq QdmT Qdln QaUW.
Theorem framed_tracked_typed_extension_mismatch(track:bool) `{pair_check:DescriptorPairCheck} {F}(start s t:state 64 F)h hp live kinds hdr node key len level seg sl pl ptr size arr count:mapped start ->base_addr start=n2w sourceBase ->reached QG.entry_call start YcJj s ->Ydq s h hp live kinds ->live node ->kinds node=extension_block ->Yek s h hp live kinds key len ->(Yj9 track)s hdr ->w2n hdr<=w2n h ->Ya s(strlit "node")node ->Ya s(strlit "key")key ->Ya s(strlit "level")level ->Ya s(strlit "klen")len ->Ya s(strlit "vptr")ptr ->Ya s(strlit "vlen")size ->Ya s(strlit "seg")seg ->Ya s(strlit "sl")sl ->Ya s(strlit "pl")pl ->memory s(node+n2w 32)%w=Word seg ->memory s(node+n2w 40)%w=Word sl ->w2n level<=w2n len ->w2n pl<w2n sl ->w2n pl<=w2n len-w2n level ->indexed_node_data s h live kinds ->YmM h ptr size ->Yhc s arr h count ->w2n arr+16*count<=w2n h ->evaluate(YcJj,s)=(None,t) ->exists r tag,Ya t(strlit "r")r/\w2n hp<=w2n r/\tracked_retained_typed_root s t h hp live kinds r tag arr count/\(Yj9 track)t hdr.
Proof.
intros M B At Pool In Kind Buf Tab Low N K L Kl P V Se Sl Pl Seg Size Bound Prefix Remaining Data Range Desc Room E.
let p:=eval hnf in YcJj in lazymatch p with DecCall _ _ _ ?args _=>set(es:=args)end.
change(evaluate(DecCall(strlit "br")One(strlit "_split_extension")es YcJn,s)=(None,t))in E.
pose proof(YH1 _ _ _ _ _ s t E)as Tick.
destruct(Yhp _ _ _ _ _ _ _ E)as(vs&pc&ls&rt&v&z&fin&Args&Look&Run&Wrap& ->).
assert(Call:QJ.entry_call s(strlit "_split_extension")es pc ls rt)by(exists vs;auto).
assert(Site:reached QG.entry_call start pc(set_locals ls(dec_clock s)))by(eapply reached_child;[exact At|apply bound_run with(rt:=rt);exact Call]).
unfold es in Args;cbn[extra.OPT_MMAP eval]in Args;rewrite N,K,L,Kl,P,V,Pl in Args.
change(Some[ValWord node;ValWord(key+(level+n2w 0))%w;ValWord(len-level)%w;ValWord ptr;ValWord size;ValWord pl]=Some vs)in Args.
rewrite(proj1 WORD_ADD_0)in Args;injection Args as<-.
assert(D:FLOOKUP Yi(strlit "_split_extension")=Some(List.map(fun k=>(strlit k,One))["node";"rk";"rl";"vptr";"vlen";"pl"],(YcJp,One)))by(vm_compute;reflexivity).
unfold lookup_code in Look;rewrite(YJ _ _(proj1 M)_ _ At),D in Look;destruct(_&&_)%bool in Look;[injection Look as<- <- <-|discriminate Look].
lazymatch type of Run with evaluate(_,?st)=_=>set(en:=st)in*end.
assert(A:Ya en(strlit "node")node/\Ya en(strlit "rk")(key+level)%w/\Ya en(strlit "rl")(len-level)%w/\Ya en(strlit "vptr")ptr/\Ya en(strlit "vlen")size/\Ya en(strlit "pl")pl).
{ unfold en,Ya;cbn[set_locals locals list.ZIP list.MAP List.map];rewrite !FLOOKUP_FUPDATE_LIST;repeat split. }
destruct A as(Nd&Rk&Rl&Pt&Sz&Pf).
assert(Fit:w2n pl<=w2n(len-level)%w)by(rewrite word_sub_w2n by(apply WORD_LS;exact Bound);exact Remaining).
destruct((framed_tracked_typed_extension_split_body track)start en z h hp live kinds hdr node(key+level)%w(len-level)%w seg sl pl ptr size arr count v M B Site Pool In Kind(Y87 s h hp live kinds key len level Buf Bound)Tab Low Nd Rk Rl Pt Sz Pf Seg Size Prefix Fit Data Range Desc Room Run)as(-> & (nh&more&ks&Pz&Dz&Vz&BrIn&BrK&Grow&Keep) &Tz).
lazymatch type of Wrap with evaluate(_,?st)=_=>set(after:=st)in*end.
assert(End:reached QG.entry_call start YcJn after)by(eapply reached_child;[exact At|eapply continuation_run;[exact Call|exact Run|reflexivity|reflexivity]]).
assert(Loc:Ya after(strlit "seg")seg/\Ya after(strlit "pl")pl/\Ya after(strlit "br")hp).
{ unfold after,Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;auto. }
destruct Loc as(SegW&PlW&BrW);pose proof(YcXf s h hp live kinds node seg sl Pool In(or_intror Kind)Seg Size)as Old.
destruct((framed_tracked_typed_split_wrap track)start after fin h nh more ks hdr seg pl hp arr count M B End Pz(Keep _ _(YcLB s h hp live kinds seg sl pl Old ltac:(lia)))BrIn Tz Low SegW PlW BrW Dz Vz Room Wrap)as(r&tag&R&Age& (endhp&final&tags&Pfin&Dfin&Vfin&Mem&Kr&G2&K2) &Tfin).
exists r,tag;split;[apply Ycy;[discriminate|exact R]|split;[destruct Age as[->| ->];[lia|pose proof Pz as(_&_&_&_&_&_&_&_&_&_&_&Blocks&_);pose proof(proj1 Blocks hp BrIn);lia]|split;[exists endhp,final,tags;split;[exact Pfin|split;[exact Dfin|split;[exact Vfin|split;[exact Mem|split;[exact Kr|split]]]]]|exact Tfin]]].
- intros n Hit;destruct(Grow n Hit)as(A1&Eq);destruct(G2 n A1)as(A2&Eq2);split;[exact A2|congruence].
- intros a l Buf0;exact(K2 _ _(Keep _ _ Buf0)).
Qed.
End Qdmr.
Module Qdms.
Import QaOC QaTk.
Import Base Classical.
Import words.
Import finite_map alist.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qaf QG QN QT QU QbL QJ QaX.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QaO QQ.
Import lemmas.
Import Qnj.
Import Parameters.
Import Qnj QaP QqW.
Import Parameters.
Import QqW Qnj QaO Qgb.
Import QaX QAn QbL Qzz QQc Qgv.
Import QaMF QaPa QaPb QaRD QaMN QaLY Qyo Qba Qa6J QaUW QaU5 QaUD Qgh QaSn Qdmr QdmT QdmZ Qdln QaUX.
Theorem framed_tracked_typed_insert_extension(track:bool) `{pair_check:DescriptorPairCheck} {F}(start s t:state 64 F)h hp live kinds hdr node key len level ptr size arr count:mapped start ->base_addr start=n2w sourceBase ->reached QG.entry_call start Yb1R s ->Ydq s h hp live kinds ->live node ->kinds node=extension_block ->Yek s h hp live kinds key len ->Ya s(strlit "node")node ->YkE s key len level ptr size ->Ya s(strlit "go")(n2w 0) ->w2n level<=w2n len ->w2n hdr<=w2n h ->(Yj9 track)s hdr ->indexed_node_data s h live kinds ->YmM h ptr size ->Yhc s arr h count ->w2n arr+16*count<=w2n h ->evaluate(Yb1R,s)=(None,t) -> (exists r tag,Ya t(strlit "r")r/\Ya t(strlit "go")(n2w 0) /\w2n hp<=w2n r/\tracked_retained_typed_root s t h hp live kinds r tag arr count/\(Yj9 track)t hdr) \/ (let slot:=(node+n2w 48)%w in let child:=theWord(memory s slot)in Ya t(strlit "r")node/\Ya t(strlit "go")(n2w 1) /\Ya t(strlit "next_slot")slot/\Ya t(strlit "next_node")child/\YfI live child/\memory t=memory s/\globals t=globals s).
Proof.
intros M B At Pool In Kind Buf N(K&Len&Lv&P&V)Off Bound Low T Data Range Desc Room E.
destruct(YcJm start s t node key level len M At N K Lv Len Bound E)as(en&fin&seg&sl&pl&Site&Run&_&Mem&Gl&RetMem&RetGl&Keep&Exit&Se&Sl&Pl&Seg&Size&A&Blen).
assert(D:memaddrs en=memaddrs s)by(rewrite(YbJ _ _ _ _ Site),(YbJ _ _ _ _ At);reflexivity).
assert(BE:be en=be s)by(rewrite(Qyo.reached_byte_order _ _ _ _ Site),(Qyo.reached_byte_order _ _ _ _ At);reflexivity).
destruct(YRe s en h hp live kinds Mem Gl D BE)as(Pen&Ben).
assert(Te:(Yj9 track)en hdr)by(apply((Y6X track)s en hdr hdr T(N.le_refl _));[rewrite Gl;reflexivity|exact D|intros;rewrite Mem;reflexivity]).
assert(Ne:Ya en(strlit "node")node)by(apply Keep;[repeat split;discriminate|exact N]).
pose proof(evaluate_invariants _ _ _ _ E)as(Dt&_&Bt&_);pose proof(evaluate_invariants _ _ _ _ Run)as(Df&_&Bf&_).
assert(D2:memaddrs t=memaddrs fin)by(congruence);assert(B2:be t=be fin)by(congruence).
destruct(bool_decide(pl=sl))eqn:Choice in Site,Run.
- destruct((Ycag track)en fin h hp live kinds hdr node(YJ _ _(proj1 M)_ _ Site)(Pen Pool)Te In Kind Ne Run)as(_&_&_&R&On&Ns&Nc&Valid&_&M1&G1).
rewrite Mem in Nc,Valid;right;cbv zeta;split;[apply Exit;[repeat split;discriminate|exact R]|split;[apply Exit;[repeat split;discriminate|exact On]|split;[apply Exit;[repeat split;discriminate|exact Ns]|split;[apply Exit;[repeat split;discriminate|exact Nc]|split;[exact Valid|split;congruence]]]]].
- assert(Short:w2n pl<w2n sl)by(destruct(N.eq_dec(w2n pl)(w2n sl))as[Eq|Diff];[assert(pl=sl)by(rewrite<-(n2w_w2n pl),<-(n2w_w2n sl),Eq;reflexivity);subst pl;assert(bool_decide(sl=sl)=true)by(apply bool_decide_spec;reflexivity);congruence|lia]).
destruct(tracked_indexed_memory_frame s en h live kinds arr count Mem Data Desc)as(De&Ve).
destruct((framed_tracked_typed_extension_mismatch track)start en fin h hp live kinds hdr node key len level seg sl pl ptr size arr count M B Site(Pen Pool)In Kind(Ben _ _ Buf)Te Low Ne(Keep(strlit "key")_ ltac:(repeat split;discriminate)K)(Keep(strlit "level")_ ltac:(repeat split;discriminate)Lv)(Keep(strlit "klen")_ ltac:(repeat split;discriminate)Len) (Keep(strlit "vptr")_ ltac:(repeat split;discriminate)P)(Keep(strlit "vlen")_ ltac:(repeat split;discriminate)V)Se Sl Pl ltac:(rewrite Mem;exact Seg)ltac:(rewrite Mem;exact Size)Bound Short Blen De Range Ve Room Run)as(r&tag&R&Age& (nh&more&ks&Pf&Dfin&Vfin&Hit&Kr&Grow&Buff) &Tf).
destruct(YRe fin t h nh more ks RetMem RetGl D2 B2)as(Pt&Bt2).
left;exists r,tag;split;[apply Exit;[repeat split;discriminate|exact R]|split;[apply Exit;[repeat split;discriminate|unfold Ya;rewrite(Ybf(strlit "go")YcJj eq_refl _ _ _ Run I);apply Keep;[repeat split;discriminate|exact Off]]|split;[exact Age|split]]].
+destruct(tracked_indexed_memory_frame fin t h more ks arr count RetMem Dfin Vfin)as(Dend&Vend).
exists nh,more,ks;split;[exact(Pt Pf)|split;[exact Dend|split;[exact Vend|split;[exact Hit|split;[exact Kr|split;[exact Grow|intros a l H;exact(Bt2 _ _(Buff _ _(Ben _ _ H)))]]]]]].
+apply((Y6X track)fin t hdr hdr Tf(N.le_refl _));[rewrite RetGl;reflexivity|exact D2|intros;rewrite RetMem;reflexivity].
Qed.
End Qdms.
Module Qdmt.
Import QaOC QaTk.
Import Base Classical.
Import words.
Import finite_map alist.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qaf QG QN QT QU QbL QJ QaX.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QaZ QaB Qkd QQ.
Import lemmas.
Import Qtj Qnj.
Import Parameters.
Import Qnj QaP QqW.
Import Parameters.
Import QqW Qnj QgE QaB QGo Qgb.
Import QaX QAn QbL Q6T QQc QaMF Qgb Qa6F QQr Qtj QaOr QaMN QGo QaQz QaQo QaLX QaFi QaUX QaU5 QaUD Qgh QaSn QaUF Qzz Qdms QdmT QdmZ Qdln Qdmb QaUY.
Theorem framed_tracked_typed_extension_dispatch(track:bool) `{pair_check:DescriptorPairCheck} {F}(start s t:state 64 F)h hp live kinds node key len level ptr size hdr arr count:mapped start ->base_addr start=n2w sourceBase ->reached QG.entry_call start Yrb s ->Ydq s h hp live kinds ->live node ->kinds node=extension_block ->node<>n2w 0 ->Ya s(strlit "node")node ->Yek s h hp live kinds key len ->YkE s key len level ptr size ->w2n level<=w2n len ->Ya s(strlit "go")(n2w 0) ->w2n hdr<=w2n h ->(Yj9 track)s hdr ->indexed_node_data s h live kinds ->YmM h ptr size ->Yhc s arr h count ->w2n arr+16*count<=w2n h ->evaluate(Yrb,s)=(None,t) -> (exists r tag,Ya t(strlit "r")r/\Ya t(strlit "go")(n2w 0) /\w2n hp<=w2n r/\tracked_retained_typed_root s t h hp live kinds r tag arr count/\(Yj9 track)t hdr) \/ (let slot:=(node+n2w 48)%w in let child:=theWord(memory t slot)in Ydq t h hp live kinds/\(Yj9 track)t hdr/\Yek t h hp live kinds key len/\Ya t(strlit "r")node/\Ya t(strlit "go")(n2w 1) /\Ya t(strlit "next_slot")slot/\Ya t(strlit "next_node")child/\YfI live child/\ indexed_node_data t h live kinds/\Yhc t arr h count/\forall a,YYp live kinds a ->memory t a=memory s a).
Proof.
intros M B At Pool In Kind Nz N Buf(Ky&Ln&Le&V&VL)Bound Go Low Table Data Range Desc Room E;pose proof Pool as(out&dst&sec&_&_&_&_&_&_&_&_&_&Graph&_);pose proof(proj1(Graph node In))as Tag;rewrite Kind in Tag;change(theWord(memory s node)=n2w 2)in Tag;pose proof(YJ _ _(proj1 M)_ _ At)as C.
pose proof(branch_guard s _ node(n2w 0)N)as G;destruct(bool_decide(node=n2w 0))eqn:Eq;[apply bool_decide_spec in Eq;contradiction|].
let p:=eval hnf in Yrb in lazymatch p with If ?g ?yes ?no=>change(evaluate(If g yes no,s)=(None,t))in E;pose proof(reached_child _ _ _ _ _ _ At(branch_run g yes no s _ G))as AtK end.
rewrite(Ym8 _ _ _ _ G)in E;destruct(YvS _ _ _ _ _ _ _ _ AtK E)as(val&z&Read&Inner&Run& ->).
assert(Cell:memory s(node+n2w 0)%w=Word(n2w 2)).
{ rewrite(proj1 WORD_ADD_0),<-Tag;destruct(memory s node);reflexivity. }
pose proof(Yxc s node 0(n2w 2)val N Cell Read)as ->.
lazymatch type of Run with evaluate(_,?st)=_=>set(en:=st)in*end.
destruct(Ya2 _ _ _ _ Run)as(x&Reject&Rest).
assert(K:Ya en(strlit "k")(n2w 2))by reflexivity.
destruct(YcGm en x(n2w 2)C K Reject)as(_& ->).
pose proof(reached_child _ _ _ _ _ _ Inner(seq_right_run _ _ _ _ Reject))as AtSeq.
destruct(Ya2 _ _ _ _ Rest)as(u&W&Choice).
pose proof(reached_child _ _ _ _ _ _ AtSeq(seq_right_run _ _ _ _ W))as AtIf.
assert(Ne:Ya en(strlit "node")node)by(unfold en,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact N).
assert(Own:path_returned_root en h node)by(apply Y2i;exists hp,live,kinds;exact(conj Pool(or_intror In))).
pose proof((YcWb track)en u hdr h node C Own Nz Ne Low Table W)as Tu.
destruct(YcLW en u h hp live kinds node C Pool In Ne W)as(Post&Loc&KeepBuf).
assert(Nu:Ya u(strlit "node")node)by(unfold Ya;rewrite Loc;exact Ne).
assert(Ku:Ya u(strlit "k")(n2w 2))by(unfold Ya;rewrite Loc;exact K).
pose proof(branch_guard u _(n2w 2)(n2w 1)Ku)as T1;pose proof(branch_guard u _(n2w 2)(n2w 2)Ku)as T2.
rewrite(Ym8 _ _ _ _ T1),(Yri _ _ _ _ T2)in Choice.
assert(Args:YkE u key len level ptr size)by(unfold YkE,Ya;rewrite Loc;unfold en;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;auto).
assert(Off:Ya u(strlit "go")(n2w 0))by(unfold Ya;rewrite Loc;exact Go).
assert(Cu:code u=Yi)by(rewrite(evaluate_code_invariant _ _ _ _ W);exact C).
lazymatch type of AtIf with reached _ _(If ?g ?yes(If ?f ?m ?n))_=>pose proof(reached_child _ _ _ _ _ _ AtIf(branch_run g yes(If f m n)u _ T1))as Second;pose proof(reached_child _ _ _ _ _ _ Second(branch_run f m n u _ T2))as Ext end.
pose proof Pool as(_&_&_&_&_&_&_&_&_&Above&_&Blocks&_).
pose proof(invalidate_indexed_node en u h hp live kinds node C Blocks In Ne Data W)as Du.
pose proof(proj1 Blocks node In)as Hi;pose proof(w2n_lt hp)as Cap.
pose proof(Ycgb en u h arr count node C Ne Desc Room ltac:(specialize(Above node In);lia)ltac:(rewrite Kind in Hi;change(w2n node+56<=w2n hp)in Hi;lia)W)as Vu.
destruct((framed_tracked_typed_insert_extension track)start u z h hp live kinds hdr node key len level ptr size arr count M B Ext Post In Kind(KeepBuf _ _ Buf)Nu Args Off Bound Low Tu Du Range Vu Room Choice)as[(r&tag&R&Done&Age& (nh&more&ks&Pf&Dz&Vz&Hit&Kr&Grow&Bf) &Tf)|(R&On&Ns&Nc&Valid&Mem&Gl)].
- left;exists r,tag;split;[apply Ycy;[discriminate|exact R]|split;[apply Ycy;[discriminate|exact Done]|split;[exact Age|split;[exists nh,more,ks;split;[exact Pf|split;[exact Dz|split;[exact Vz|split;[exact Hit|split;[exact Kr|split;[exact Grow|intros a l H;exact(Bf _ _(KeepBuf _ _ H))]]]]]]|exact Tf]]]].
- pose proof(evaluate_invariants _ _ _ _ Choice)as(D&_&BE&_);destruct(YRe u z h hp live kinds Mem Gl D BE)as(Pz&Bz).
assert(Tz:(Yj9 track)z hdr)by(apply((Y6X track)u z hdr hdr Tu(N.le_refl _));[rewrite Gl;reflexivity|exact D|intros;rewrite Mem;reflexivity]).
destruct(tracked_indexed_memory_frame u z h live kinds arr count Mem Du Vu)as(Dz&Vz).
right;cbv zeta;change(memory(YcU s z(strlit "k")))with(memory z);rewrite Mem.
split;[exact(Pz Post)|split;[exact Tz|split;[exact(Bz _ _(KeepBuf _ _ Buf))|split;[apply Ycy;[discriminate|exact R]|split;[apply Ycy;[discriminate|exact On]|split;[apply Ycy;[discriminate|exact Ns]|split;[apply Ycy;[discriminate|exact Nc]|split;[exact Valid|split;[exact Dz|split;[exact Vz|]]]]]]]]]].
intros a Hit;destruct(YbiY en u node C Ne W)as(_&Away).
pose proof(YcJi(w2n hp)kinds live node a ltac:(pose proof(w2n_lt hp);lia)Blocks In(YcaL _ _ _ Hit))as Out;apply Away;unfold YbuX in Out;tauto.
Qed.
End Qdmt.
Module Qdmu.
Import QaOC QaTk QaSk Qzz.
Import Base Classical.
Import words.
Import finite_map alist.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qaf QN QT QU QbL QJ QaX.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QaZ QaO QaB Qkd QQ.
Import lemmas.
Import Qnj.
Import Parameters.
Import Qnj QaP.
Import Parameters.
Import Qnj QaB QaO Qgb.
Import QaX QAn QbL Qgb Qa6F Qa6G QdL QbB QaQm QaMN Qzz QaRC.
Import Logic.FunctionalExtensionality.
Import QaUR QaUY QaUM QaUD QaQm QaSn Qdmm Qdmt Qdmh QdmZ Qdln QaUZ.
Theorem framed_tracked_typed_extension_rows_closed(track:bool) `{pair_check:DescriptorPairCheck} {F}(start:state 64 F)h hdr arr count:mapped start ->base_addr start=n2w sourceBase ->(framed_tracked_typed_extension_row track)start h hdr arr count.
Proof.
intros M Base s t hp live kinds root oldslot node key len level ptr size At Pool In Kind Nz Node Slot Root Parent Old Buf Keys Bound Low Table Data Range Desc Room E.
do 4(let val:=fresh "value" in let fin:=fresh "after" in destruct(YvS _ _ _ _ _ _ _ _ At E)as(val&fin&_&Next&Inner& ->);clear E At;rename Inner into E;rename Next into At).
destruct(Ya2 _ _ _ _ E)as(mid&Reset&Rest);destruct(Ya2 _ _ _ _ Rest)as(z&Choice&Tail).
pose proof(reached_child _ _ _ _ _ _ At(seq_right_run _ _ _ _ Reset))as SeqSite.
pose proof(reached_child _ _ _ _ _ _ SeqSite(seq_left_run _ _ _))as Site.
destruct(YcZ _ _ _ _ Reset)as(v& [= <-] & ->).
lazymatch type of Choice with evaluate(_,?entry)=_=>set(en:=entry)in*end.
assert(Nd:Ya en(strlit "node")node)by(unfold en,Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;exact Node).
assert(Args:YkE en key len level ptr size)by(unfold en,YkE,Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;exact Keys).
pose proof((framed_tracked_typed_extension_dispatch track)start en z h hp live kinds node key len level ptr size hdr arr count M Base Site Pool In Kind Nz Nd Buf Args Bound eq_refl Low Table Data Range Desc Room Choice)as Act.
assert(Sz:Ya z(strlit "slot")oldslot/\Ya z(strlit "result")root).
{ split;unfold Ya;[rewrite(Ybf(strlit "slot")Yrb eq_refl _ _ _ Choice I)|rewrite(Ybf(strlit "result")Yrb eq_refl _ _ _ Choice I)];unfold en;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;assumption. }
assert(C:code z=Yi)by(rewrite(evaluate_code_invariant _ _ _ _ Choice);exact(YJ _ _(proj1 M)_ _ Site)).
lazymatch type of Tail with evaluate(_,_)=(None,?last)=>set(fin:=last)in*end.
assert(Go:forall w,Ya z(strlit "go")w ->Ya fin(strlit "go")w)by(intros w H;unfold Ya;rewrite(Ybf(strlit "go")YUi eq_refl _ _ _ Tail I);exact H).
destruct Act as[(r&tag&R&Off&Age& (nh&more&ks&Pz&Dz&Vz&Hit&Kr&Grow&Bz) &Tz)|(Pz&Tz&Bz&R&On&Ns&Nc&Valid&Dz&Vz&OldCells)].
- destruct((Ycae track)z fin h nh more ks hdr root oldslot r C Pz Tz Low(Ycad _ _ _ _ _ _ Grow Parent)Hit(proj1 Sz)(proj2 Sz)R Tail)as(pub&Live&Res&Pf&Tf&_).
assert(EndData:indexed_node_data fin h more ks/\ Yhc fin arr h count).
{ destruct Parent as[Zero|(_&parent&Pin&Link)].
- subst oldslot;destruct(YcZa z fin r C(proj1 Sz)R Tail)as(_&Mem&_);exact(tracked_indexed_memory_frame z fin h more ks arr count Mem Dz Vz).
- destruct(Grow parent Pin)as(LiveP&Kp);assert(Apart:r<>parent).
{ intro Eq;subst r;pose proof Pool as(_&_&_&_&_&_&_&_&_&_&_&Blocks&_);pose proof(proj1 Blocks parent Pin);pose proof(YkK(kinds parent));lia. }
assert(Link2:Ycgc(ks parent)parent oldslot)by(rewrite Kp;exact Link).
destruct((framed_tracked_typed_interior_tail track)z fin h nh more ks hdr parent oldslot r arr count C Pz Tz Low LiveP Link2(or_intror Hit)Apart(proj1 Sz)R Dz Vz Room Tail)as(_&Df&Vf&_);exact(conj Df Vf). }
destruct EndData as(Df&Vf).
left;exists pub;split;[repeat(apply Ycy;[discriminate|]);exact(Go _ Off)|split;[repeat(apply Ycy;[discriminate|]);exact Res|split;[exists nh,more,ks;exact(conj Pf(conj Df(or_intror Live)))|exact(conj Vf Tf)]]].
- destruct((Ycae track)z fin h hp live kinds hdr root oldslot node C Pz Tz Low Parent In(proj1 Sz)(proj2 Sz)R Tail)as(pub&Live&Res&Pf&Tf&Bf&Mem&Select).
assert(Same:forall a,memory fin a=memory z a).
{ apply Mem;destruct Parent as[Zero|(_&Par)];[right;exact Zero|destruct Old as[Zero|Cell];[right;exact Zero|left;rewrite(OldCells oldslot Par);exact Cell]]. }
destruct(Select _ _ Ns Nc)as(Sf&Cf).
assert(EqMem:memory fin=memory z)by(apply functional_extensionality;exact Same).
destruct(tracked_indexed_memory_frame z fin h live kinds arr count EqMem Dz Vz)as(Df&Vf).
right;split;[|exact(conj Df Vf)];set(next:=(node+n2w 48)%w)in*;set(child:=theWord(memory z next))in*.
exists pub,next,child;split;[exact Live|split;[repeat(apply Ycy;[discriminate|]);exact Res|split;[exists node;split;[exact In|left;auto]|split;[repeat(apply Ycy;[discriminate|]);exact Sf|split;[exact Valid|split;[repeat(apply Ycy;[discriminate|]);exact Cf|split]]]]]].
+change(memory fin next=Word child);rewrite Same;unfold child;destruct(memory z next);reflexivity.
+split;[repeat(apply Ycy;[discriminate|]);exact(Go _ On)|exact(conj Pf(conj Tf(Bf _ _ Bz)))].
Qed.
Definition tracked_typed_extension_rows_closed `{pair_check:DescriptorPairCheck} {F} := @framed_tracked_typed_extension_rows_closed true pair_check F.
End Qdmu.
Module Qdmv.
Import QaTk.
Import Base Classical.
Import words.
Import finite_map alist.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qaf QG QN QT QU QbL QJ QaX.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QQ.
Import lemmas.
Import Qnj.
Import Parameters.
Import Qnj QaP.
Import Parameters.
Import Qnj Qgb.
Import QaX QAn QbL Qzz QQc QaMN QRE Qgb QdL QaKw QaLo QaUH QaUI QaMQ Qgh QaTY QaTt QaTp Qdmd Qdme Qdm9 QdmL QdmI.
Local Opaque guestAst Yi evaluate.
Import QaUa.
Theorem tracked_typed_leaf_insert_update `{pair_check:DescriptorPairCheck} {F}(start s t:state 64 F)h node vp vl arr count:mapped start ->base_addr start=n2w sourceBase ->reached QG.entry_call start Ysw s ->Ya s(strlit "m")h ->Ya s(strlit "root")node ->YKP s h ->memory s h=Word node ->node<>n2w 0 ->theWord(memory s node)=n2w 1 ->typed_root_handle s h ->Ya s(strlit "vptr")vp ->Ya s(strlit "vlen")vl ->YmM h vp vl ->Yhc s arr h count ->w2n arr+16*count<=w2n h ->evaluate(Ysw,s)=(None,t) ->exists r,Ya t(strlit "m")h/\Ya t(strlit "root")r/\typed_returned_node t h r/\Yhc t arr h count.
Proof.
intros M B At H Old Own Cell Nz Tag Typed P0 L0 Range Descs Room E.
pose proof(YcLc start s t h node M B At H Old Own Cell Nz Tag E)as(q&Hq&Q&Tree).
destruct(Yqm _ _ _ _ _ E)as(vs&pc&ls&rt&v&z&Args&Look&Run& ->).
assert(Visit:reached QG.entry_call start pc(set_locals ls(dec_clock s))).
{ eapply reached_child;[exact At|apply called_run with(rt:=rt);exists vs;split;[exact Args|split;[exact Look|eapply YA6;exact E]]]. }
assert(D:FLOOKUP Yi(strlit "_mpt_insert_node")=Some([(strlit "node",One);(strlit "key",One);(strlit "klen",One);(strlit "level",One);(strlit "vptr",One);(strlit "vlen",One)],(Yh guestFn__mpt_insert_node,One)))by(vm_compute;reflexivity).
destruct(buffered_typed_root s h node Own Typed Cell)as(key&len&hp&live&kinds&Pair&Pool& (Data& [Z|In]) &Buf);[contradiction|].
pose proof Pool as(_&_&_&_&_&_&_&_&_&_&_&_&Graph&_).
assert(Kind:kinds node=leaf_block)by(pose proof(proj1(Graph node In))as T;rewrite Tag in T;destruct(kinds node);first[reflexivity|discriminate T]).
change(OPT_MMAP(eval s)[Var Local(strlit "root");RField 0(Var Local(strlit "nk"));RField 1(Var Local(strlit "nk"));panLang.Const(n2w 0);Var Local(strlit "vptr");Var Local(strlit "vlen")]=Some vs)in Args.
cbn[OPT_MMAP eval]in Args;rewrite Old,Pair in Args.
rewrite P0,L0 in Args;injection Args as<-.
unfold lookup_code in Look;rewrite(YJ _ _(proj1 M)_ _ At),D in Look;destruct(_&&_)%bool eqn:Sh in Look;[injection Look as<- <- <-|discriminate Look].
lazymatch type of Run with evaluate(_,?en)=_=>set(entry:=en)in*end.
assert(N:Ya entry(strlit "node")node)by(unfold entry,Ya;cbn[set_locals locals list.ZIP list.MAP List.map];rewrite FLOOKUP_FUPDATE_LIST;reflexivity).
assert(Keys:YkE entry key len(n2w 0)vp vl)by(unfold entry,YkE,Ya;cbn[set_locals locals list.ZIP list.MAP List.map];rewrite !FLOOKUP_FUPDATE_LIST;auto).
assert(Buf0:Yek entry h hp live kinds(key+n2w 0)%w(len-n2w 0)%w)by(rewrite(proj1 WORD_ADD_0);replace(len-n2w 0)%w with len by word_ring;exact Buf).
destruct(tracked_typed_leaf_root_insertion start entry z h hp live kinds node key len(n2w 0)vp vl arr count v M B Visit N Pool In Kind Nz Buf0 Keys Data Range Descs Room Run)as(r& -> &Flds&Vz).
assert(R:Ya(set_var(strlit "root")(ValWord r)(set_locals(locals s)z))(strlit "root")r)by reflexivity.
unfold Ya in Q,R;rewrite R in Q;injection Q as<-.
exists r;exact(conj Hq(conj R(conj(join_returned_node_fields _ h r Tree Flds)Vz))).
Qed.
End Qdmv.
Module Qdmw.
Import QaOC QaTk.
Import Base Classical.
Import words.
Import finite_map alist.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QG QN QT QU QbL QJ QaX.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QaO QQ.
Import lemmas.
Import QdO Qnj QiN.
Import Parameters.
Import Qnj QaP.
Import Parameters.
Import Qnj QaO Qgb.
Import QaX QAn QbL Qgb QmT QdL QdO.
Import QaQo QaMN QQc QaQw Qzz QaUR QaUP QaUQ QaTp QaSn Qgh QaRC Qdmm Qdmk Qdml QdmI Qdln QaUb.
Theorem framed_tracked_typed_cursor_row(track:bool) `{pair_check:DescriptorPairCheck} {F}(start s t:state 64 F)h hp live kinds hdr root slot node key len level ptr size arr count:mapped start ->base_addr start=n2w sourceBase ->(framed_tracked_typed_extension_row track)start h hdr arr count ->reached QG.entry_call start Ydz s ->Ydq s h hp live kinds ->Ycgd s live kinds root slot node ->Ya s(strlit "node")node ->Ya s(strlit "slot")slot ->Ya s(strlit "result")root ->Yek s h hp live kinds key len ->YkE s key len level ptr size ->w2n level<=w2n len ->w2n hdr<=w2n h ->(Yj9 track)s hdr ->indexed_node_data s h live kinds ->YmM h ptr size ->Yhc s arr h count ->w2n arr+16*count<=w2n h ->evaluate(Ydz,s)=(None,t) ->(framed_tracked_typed_row_outcome track)t h hp live kinds hdr key len arr count.
Proof.
intros M B Ext At Pool Cursor N Sl R Buf Keys Bound Low T Data Range V Room E.
assert(Par:slot=n2w 0 \/(live root/\YYp live kinds slot/\memory s slot=Word node))by(destruct Cursor as[(Z&_)|(Live&P&Cell&_)];auto).
assert(ExtPar:insertion_parent live kinds root slot/\(slot=n2w 0 \/memory s slot=Word node))by(unfold insertion_parent;tauto).
assert(Non:live node ->node<>n2w 0 ->(kinds node=extension_block \/kinds node=branch_block) ->(framed_tracked_typed_row_outcome track)t h hp live kinds hdr key len arr count).
{ intros I Nz[K|K].
- exact(Ext s t hp live kinds root slot node key len level ptr size At Pool I K Nz N Sl R(proj1 ExtPar)(proj2 ExtPar)Buf Keys Bound Low T Data Range V Room E).
- exact((framed_tracked_typed_branch_outcome track)start s t h hp live kinds hdr root slot node key len level ptr size arr count M At Pool I K Nz N Sl R Par Buf Keys Bound Low T Data Range V Room E). }
destruct Cursor as[(_&I&Nz&K)|(Live&Parent&Cell&Ch)];[exact(Non I Nz K)|].
destruct(decide(node=n2w 0))as[->|Nz].
- left;exists root;exact((framed_tracked_typed_interior_null_row track)start s t h hp live kinds hdr root slot key len level ptr size arr count M B At Pool Live N Sl R Parent Buf Keys Bound Low T Data Range V Room E).
- destruct Ch as[Z|I];[contradiction|];destruct(kinds node)eqn:Kind.
+destruct Data as(_&_&Edges);specialize(Edges node I);rewrite Kind in Edges;contradiction.
+left;exists root;exact((framed_tracked_typed_interior_leaf_row track)start s t h hp live kinds hdr root slot node key len level ptr size arr count M B At Pool Live I Kind Nz N Sl R Parent Buf Keys Bound Low T Data Range V Room E).
+apply Non;auto.
+apply Non;auto.
Qed.
Theorem framed_tracked_typed_insert_loop(track:bool) `{pair_check:DescriptorPairCheck} {F}(start:state 64 F)h hdr arr count:mapped start ->base_addr start=n2w sourceBase ->w2n hdr<=w2n h ->(framed_tracked_typed_extension_row track)start h hdr arr count ->forall s t hp live kinds root slot node key len level ptr size,reached QG.entry_call start(While YeD Ydz)s ->Ya s(strlit "go")(n2w 1) ->Ya s(strlit "result")root ->Ya s(strlit "slot")slot ->Ya s(strlit "node")node ->Ydq s h hp live kinds ->(Yj9 track)s hdr ->Ycgd s live kinds root slot node ->Yek s h hp live kinds key len ->YkE s key len level ptr size ->w2n level<=w2n len ->indexed_node_data s h live kinds ->YmM h ptr size ->Yhc s arr h count ->w2n arr+16*count<=w2n h ->evaluate(While YeD Ydz,s)=(None,t) ->exists r,Ya t(strlit "result")r/\typed_returned_node t h r/\Yhc t arr h count/\(Yj9 track)t hdr.
Proof.
intros M B Low Ext s;remember(clock s)as fuel eqn:Clock;revert s Clock;induction fuel as[fuel IH]using(well_founded_induction N.lt_wf_0).
intros s ->t hp live kinds root slot node key len level ptr size At Go Res Sl N Pool Table Cursor Buf Keys Bound Data Range Desc Room E.
assert(G:eval s YeD=Some(ValWord(n2w 1)))by(cbn[YeD YvF eval];rewrite Go;reflexivity).
rewrite evaluate_eqn in E;cbn[evaluate_body]in E;rewrite G in E;cbn[bool_decide]in E.
destruct(clock s=?0)eqn:C;[discriminate E|apply N.eqb_neq in C];rewrite fix_clock_evaluate in E.
destruct(evaluate(Ydz,dec_clock s))as[[o|]u]eqn:Row.
- pose proof(YfF Ydz eq_refl _ _ _ Row)as Q;destruct o;try contradiction;discriminate E.
- assert(Site:reached QG.entry_call start Ydz(dec_clock s))by(eapply reached_child;[exact At|eapply while_body_run;[exact G|discriminate|exact C]]).
destruct((framed_tracked_typed_cursor_row track)start(dec_clock s)u h hp live kinds hdr root slot node key len level ptr size arr count M B Ext Site Pool Cursor N Sl Res Buf Keys Bound Low Table Data Range Desc Room Row)as[(r&Off&R&Pr&Du&Tt)|((pub&next&child&Vpub&Result&Slot&Sl0&Ch&Nd&Link&On&P&T&KeyB) &Du&Vu)].
+assert(Stop:eval u YeD=Some(ValWord(n2w 0)))by(cbn[YeD YvF eval];rewrite Off;reflexivity).
rewrite evaluate_eqn in E;cbn[evaluate_body]in E;rewrite Stop in E;injection E as<-;exists r;auto.
+assert(Next:reached QG.entry_call start(While YeD Ydz)u)by(eapply reached_child;[exact At|eapply while_next_run;[exact G|discriminate|exact C|exact Row|auto]]).
destruct(YcaG start u M B Next On)as(k&l&lev&floor&v&n&K&Lv&L&V&Size&Slice&Fit).
assert(Keep:forall name w,framed name Ydz=true ->Ya s name w ->Ya u name w)by(intros name w Fr H;unfold Ya;rewrite(Ybf name Ydz Fr _ _ _ Row I);exact H).
destruct Keys as(K0&L0&_&V0&S0).
assert(KU:=Keep(strlit "key")key eq_refl K0);assert(LU:=Keep(strlit "klen")len eq_refl L0).
unfold Ya in KU,K,LU,L;rewrite K in KU;injection KU as<-;rewrite L in LU;injection LU as<-.
pose proof(evaluate_clock _ _ _ _ Row)as Drop;change(clock u<=clock s-1)in Drop.
assert(PU:=Keep(strlit "vptr")ptr eq_refl V0);assert(SU:=Keep(strlit "vlen")size eq_refl S0).
unfold Ya in PU,V,SU,Size;rewrite V in PU;injection PU as<-;rewrite Size in SU;injection SU as<-.
exact(IH(clock u)ltac:(lia)u eq_refl t hp live kinds pub next child k l lev v n Next On Result Sl0 Nd P T(or_intror(conj Vpub(conj Slot(conj Link Ch))))KeyB(conj K(conj L(conj Lv(conj V Size))))Fit Du Range Vu Room E).
Qed.
End Qdmw.
Module Qdmx.
Import QaOC QaTk.
Import Base Classical.
Import words.
Import finite_map alist.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qaf QG QN QT QU QbL QJ QaX.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QQ.
Import lemmas.
Import QdO Qnj QiN.
Import Parameters.
Import Qnj QaP.
Import Parameters.
Import Qnj Qgb.
Import QaX QAn QbL Qzz QaLo QQc QRE Qgb QaMN QmT QdL Qa6R QdO Qa1 QfL QaUb QaUR QaTp QaSn Qgh QaUI QaTY Qdmw Qdmm QdmI Qdln Qdme Qdm9 QaUc.
Theorem framed_tracked_typed_internal_insert_body(track:bool) `{pair_check:DescriptorPairCheck} {F}(start s t:state 64 F)h hp live kinds node key len ptr size arr count ret hdr:mapped start ->base_addr start=n2w sourceBase ->w2n hdr<=w2n h ->(framed_tracked_typed_extension_row track)start h hdr arr count ->reached QG.entry_call start(Yh guestFn__mpt_insert_node)s ->Ya s(strlit "node")node ->Ydq s h hp live kinds ->live node ->node<>n2w 0 ->(kinds node=extension_block \/kinds node=branch_block) ->Yek s h hp live kinds key len ->YkE s key len(n2w 0)ptr size ->(Yj9 track)s hdr ->indexed_node_data s h live kinds ->YmM h ptr size ->Yhc s arr h count ->w2n arr+16*count<=w2n h ->evaluate(Yh guestFn__mpt_insert_node,s)=(Some(panSem.Return ret),t) ->exists r,ret=ValWord r/\typed_returned_node t h r/\Yhc t arr h count/\(Yj9 track)t hdr.
Proof.
intros M B Low Ext At Nd Pool In Nz Kind Buf Keys Table Data Range Desc Room Run;rewrite insertion_prologue_checked in Run,At;unfold Yb2A,Yb29 in Run,At.
do 3(lazymatch type of Run with evaluate(Dec ?k _ ?e ?q,?en)=_=>let fin:=fresh "after" in destruct(returned_decl _ _ _ _ _ _ _ Run)as(v&fin&Read&BodyRun& ->);injection Read as<-;pose proof(reached_child _ _ _ _ _ _ At(dec_run k One e q en _ eq_refl eq_refl))as Next;clear Run At;rename BodyRun into Run;rename Next into At end).
lazymatch type of Run with evaluate(_,?st)=_=>set(entry:=st)in*end.
unfold Yb28 in Run;rewrite evaluate_eqn in Run;cbn[evaluate_body]in Run;rewrite fix_clock_evaluate in Run.
destruct(evaluate(While YeD Ydz,entry))as[[o|]u]eqn:Loop.
- injection Run as ->_;exact(False_rect _(YfF(While YeD Ydz)eq_refl _ _ _ Loop)).
- pose proof(reached_child _ _ _ _ _ _ At(seq_left_run _ _ _))as Site.
assert(N:Ya entry(strlit "node")node)by(unfold entry,Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;exact Nd).
assert(Args:YkE entry key len(n2w 0)ptr size)by(unfold entry,YkE,Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;exact Keys).
destruct((framed_tracked_typed_insert_loop track)start h hdr arr count M B Low Ext entry u hp live kinds(n2w 0)(n2w 0)node key len(n2w 0)ptr size Site eq_refl eq_refl eq_refl N Pool Table(or_introl(conj eq_refl(conj In(conj Nz Kind))))Buf Args(N.le_0_l _)Data Range Desc Room Loop)as(r&R&Ready&Vz&Tab).
destruct(Yml u _(Var Local(strlit "result"))r ret R Run)as(-> & ->);exists r;auto.
Qed.
Import QaKw QaLo.
Local Opaque guestAst Yi evaluate.
Theorem framed_tracked_typed_internal_insert_update(track:bool) `{pair_check:DescriptorPairCheck} {F}(start s t:state 64 F)h node vp vl arr count hdr:mapped start ->base_addr start=n2w sourceBase ->reached QG.entry_call start Ysw s ->Ya s(strlit "m")h ->Ya s(strlit "root")node ->YKP s h ->memory s h=Word node ->node<>n2w 0 ->(theWord(memory s node)=n2w 2 \/theWord(memory s node)=n2w 3) ->typed_root_handle s h ->Ya s(strlit "vptr")vp ->Ya s(strlit "vlen")vl ->YmM h vp vl ->Yhc s arr h count ->w2n arr+16*count<=w2n h ->w2n hdr<=w2n h ->(Yj9 track)s hdr ->(framed_tracked_typed_extension_row track)start h hdr arr count ->evaluate(Ysw,s)=(None,t) ->exists r,Ya t(strlit "m")h/\Ya t(strlit "root")r/\typed_returned_node t h r/\Yhc t arr h count.
Proof.
intros M B At H Old Own Cell Nz Tag Typed P0 L0 Range Descs Room Low Table Ext E.
destruct(Yqm _ _ _ _ _ E)as(vs&pc&ls&rt&v&z&Args&Look&Run& ->).
assert(Visit:reached QG.entry_call start pc(set_locals ls(dec_clock s))).
{ eapply reached_child;[exact At|apply called_run with(rt:=rt);exists vs;split;[exact Args|split;[exact Look|eapply YA6;exact E]]]. }
assert(D:FLOOKUP Yi(strlit "_mpt_insert_node")=Some([(strlit "node",One);(strlit "key",One);(strlit "klen",One);(strlit "level",One);(strlit "vptr",One);(strlit "vlen",One)],(Yh guestFn__mpt_insert_node,One)))by(vm_compute;reflexivity).
destruct(buffered_typed_root s h node Own Typed Cell)as(key&len&hp&live&kinds&Pair&Pool& (Data& [Z|In]) &Buf);[contradiction|].
pose proof Pool as(_&_&_&_&_&_&_&_&_&_&_&_&Graph&_).
assert(Kind:kinds node=extension_block \/kinds node=branch_block)by(pose proof(proj1(Graph node In))as T;destruct Tag as[Z|Z];rewrite Z in T;destruct(kinds node);try discriminate T;auto).
change(OPT_MMAP(eval s)[Var Local(strlit "root");RField 0(Var Local(strlit "nk"));RField 1(Var Local(strlit "nk"));panLang.Const(n2w 0);Var Local(strlit "vptr");Var Local(strlit "vlen")]=Some vs)in Args.
cbn[OPT_MMAP eval]in Args;rewrite Old,Pair in Args.
rewrite P0,L0 in Args;injection Args as<-.
unfold lookup_code in Look;rewrite(YJ _ _(proj1 M)_ _ At),D in Look;destruct(_&&_)%bool eqn:Sh in Look;[injection Look as<- <- <-|discriminate Look].
lazymatch type of Run with evaluate(_,?en)=_=>set(entry:=en)in*end.
assert(N:Ya entry(strlit "node")node)by(unfold entry,Ya;cbn[set_locals locals list.ZIP list.MAP List.map];rewrite FLOOKUP_FUPDATE_LIST;reflexivity).
assert(Keys:YkE entry key len(n2w 0)vp vl)by(unfold entry,YkE,Ya;cbn[set_locals locals list.ZIP list.MAP List.map];rewrite !FLOOKUP_FUPDATE_LIST;auto).
assert(Buf0:Yek entry h hp live kinds(key+n2w 0)%w(len-n2w 0)%w)by(rewrite(proj1 WORD_ADD_0);replace(len-n2w 0)%w with len by word_ring;exact Buf).
destruct((framed_tracked_typed_internal_insert_body track)start entry z h hp live kinds node key len vp vl arr count v hdr M B Low Ext Visit N Pool In Nz Kind Buf Keys Table Data Range Descs Room Run)as(r& -> &TypedR&Vz&_).
exists r;split;[|split;[|exact(conj TypedR Vz)]];unfold Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;[exact H|reflexivity].
Qed.
Definition tracked_typed_internal_insert_update `{pair_check:DescriptorPairCheck} {F} := @framed_tracked_typed_internal_insert_update true pair_check F.
End Qdmx.
Module Qdmy.
Import QaTk QaU4 QdmS.
Import Base Classical.
Import words.
Import finite_map alist.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QG QN QT QU QbL QJ QaX.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QQ.
Import lemmas.
Import Qnj.
Import Parameters.
Import Qnj Qt2 Qan QaP.
Import Parameters.
Import Qnj QgE Qgb.
Import QaX QAn QbL Qt2 Qzz Qgb QgE QdL QY9 QaKw QaLo QcH Qgh QaTY QaTp Qdm9 QdmI.
Local Opaque guestAst Yi evaluate.
Import QaUZ QaUc QaUa Qdmu Qdmx Qdmv QaUd.
Theorem tracked_positive_typed_setter_arm `{pair_check:DescriptorPairCheck} {F}(start s t:state 64 F)h hdr arr n old ptr len:mapped start ->base_addr start=n2w sourceBase ->reached QG.entry_call start YwZ s ->Ya s(strlit "m")h ->Ya s(strlit "root")old ->memory s h=Word old ->YKP s h ->typed_root_handle s h ->Ya s(strlit "vptr")ptr ->Ya s(strlit "vlen")len ->YmM h ptr len ->len<>n2w 0 ->Yhc s arr h n ->w2n arr+16*n<=w2n h ->w2n hdr<=w2n h ->YcB s hdr ->evaluate(YwZ,s)=(None,t) ->exists r,Ya t(strlit "m")h/\Ya t(strlit "root")r/\typed_returned_node t h r/\Yhc t arr h n.
Proof.
intros M B At H R Cell Paths Typed P L Range Nonzero V Room Low Table Run.
destruct(decide(old=n2w 0))as[->|Nz].
{ apply(tracked_typed_empty_path_arm start s t h arr n M B At H R Paths);[exists ptr,len;auto|exact Run]. }
assert(Pos:(n2w 0<+len)%w=true).
{ apply WORD_LO;change(0<w2n len);destruct(N.eq_dec(w2n len)0)as[Eq|Ne];[exfalso;apply Nonzero;rewrite<-(n2w_w2n len),Eq;reflexivity|lia]. }
assert(Ptr:ptr<>n2w 0).
{ intro Eq;subst ptr;destruct(proj2 Range Pos)as(_&Lo&_);change(w2n YG<=0)in Lo;vm_compute in Lo;lia. }
let g:=eval hnf in YwZ in lazymatch g with If ?guard _ _=>change(evaluate(If guard YyU Ysw,s)=(None,t))in Run;assert(G:eval s guard=Some(ValWord(n2w 0)))end.
{ cbn[eval extra.OPT_MMAP asm.word_cmp];rewrite P,L;cbn[ValWord];assert(X:bool_decide(ptr=n2w 0)=false)by(destruct(bool_decide(ptr=n2w 0))eqn:Q;[apply bool_decide_spec in Q;contradiction|reflexivity]);assert(Y:bool_decide(len=n2w 0)=false)by(destruct(bool_decide(len=n2w 0))eqn:Q;[apply bool_decide_spec in Q;contradiction|reflexivity]);rewrite X,Y;reflexivity. }
pose proof(reached_child _ _ _ _ _ _ At(branch_run _ _ _ s _ G))as Visit;rewrite(Ym8 _ _ _ _ G)in Run.
destruct(decide(theWord(memory s old)=n2w 1))as[Tag|Other].
- exact(tracked_typed_leaf_insert_update start s t h old ptr len arr n M B Visit H R Paths Cell Nz Tag Typed P L Range V Room Run).
- assert(Tags:theWord(memory s old)=n2w 2 \/theWord(memory s old)=n2w 3).
{ destruct Typed as(hp&r&live&kinds& (_&_&_&_&_&_&_&_&_&_&_&_&Graph&_) & (_&_&Edges) &Stored&Member).
rewrite Cell in Stored;injection Stored as<-;destruct Member as[Z|In];[contradiction|].
pose proof(proj1(Graph old In))as Tag;specialize(Edges old In);destruct(kinds old);cbn[YmN]in Tag;intuition congruence. }
exact(tracked_typed_internal_insert_update start s t h old ptr len arr n hdr M B Visit H R Paths Cell Nz Tags Typed P L Range V Room Low Table(tracked_typed_extension_rows_closed start h hdr arr n M B)Run).
Qed.
End Qdmy.
Module Qdmz.
Import QaTk.
Import Base Classical.
Import words.
Import finite_map alist.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qaf QN QT QU QbL QJ QaX QbH.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QQ.
Import lemmas.
Import Qnj.
Import Parameters.
Import Qnj Qt2 QJv QaP QaS QHO.
Import Parameters.
Import QuF Qnj Qgb.
Import QaX QAn QbL QuF Qt2.
Import Qa1 QaD QaM QY9 Qzz QUt QaLo.
Import QaOm QaOh QaS QaTo QaTY QaTZ QaTp QaTr QaTs QEu QdmH Qdm9 QdmB QdmI QdmK.
Local Opaque guestAst Yi evaluate.
Import QaUe.
Lemma structural_typed_handle {F}(s:state 64 F)h:typed_root_handle s h ->Y74 s h.
Proof.
intros(hp&root&live&kinds& (out&dst&sec&Hp&O&D&Room&Low&Key&Above&Sec&Blocks&Graph&Paths&High) &_&Cell&In).
exists hp,out,dst,root,sec,live,kinds;repeat first[assumption|split].
Qed.
Import QaUd Qdmy.
Theorem tracked_positive_descriptor_setter `{pair_check:DescriptorPairCheck} {F}(start:state 64 F)lower:mapped start ->base_addr start=n2w sourceBase ->tracked_descriptor_setter_effect start lower.
Proof.
intros M B s t h hdr arr n ptr len ret At H Typed Ptr Len(Valid&Nz)V Size Below(out&dst&O&D&OL&DL)Order Table E Time.
pose proof(structural_typed_handle s h Typed)as Own.
destruct(YcIP _ _ _ _ _ _ _ _ E)as(en&last&Edge&Tail& ->).
pose proof(YcKG start s en h M B At H Own Edge)as(Hm&Data).
pose proof(YcgG start s setter_body M B eq_refl At out O)as Sponge.
assert(WS:YgK out<=w2n arr)by(unfold YgK;apply N.max_lub;lia).
destruct(tracked_setter_binding_fields start s en h arr n out M B At H Typed V O WS Size Edge)as(Fields&Ven).
assert(Args:Ya en(strlit "vptr")ptr/\Ya en(strlit "vlen")len).
{ destruct(Yl0 _ _ _ _ _ _ _ _ _ _ setter_binding_path(YJ _ _(proj1 M)_ _ At)Edge)as(pc&ls&rt&val&z&_&_& ->).
unfold Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;auto. }
destruct(YcF4 start s M B At)as(hp&argn&P&Cap&_).
assert(Credit:YaK(w2n hdr)(globals s)).
{ destruct Own as(p&o0&d0&root&sec&live&kinds&Ptr0&_&_&Room&_);rewrite P in Ptr0;injection Ptr0 as<-;exists hp;split;[exact P|lia]. }
pose proof(YcWZ start s en h hdr M B At H Order Credit Table Edge)as T.
pose proof(YcWT start s en h hdr M B At H Credit Edge)as Floor.
pose proof(reached_child _ _ _ _ _ _ At Edge)as RootSite.
destruct(returned_decl _ _ _ _ _ _ _ Tail)as(v&end_&Read&Rest& ->).
destruct(YC9 _ _ _ _ _ _ _ _ _ RootSite Tail)as(v2&z&Read2&_&Parent&_).
rewrite Read in Read2;injection Read2 as<-.
destruct(YcFu en v Read)as(handle&old&Handle&Cell& ->).
unfold Ya in Handle;rewrite Hm in Handle;injection Handle as<-.
lazymatch type of Rest with evaluate(Seq ?p ?q,?st)=_=>destruct(YaE p q st end_ ret eq_refl Rest)as(before&Step&Store)end.
pose proof(reached_child _ _ _ _ _ _ Parent(seq_left_run _ _ _))as Site.
assert(Data':YKP(set_var(strlit "root")(ValWord old)en)h).
{ destruct Data as(hpv&o0&d0&root&sec&live&kinds&key&sz&Graph&Pair&More).
exists hpv,o0,d0,root,sec,live,kinds,key,sz;split;[exact Graph|split;[|exact More]].
cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact Pair. }
assert(HH:Ya(set_var(strlit "root")(ValWord old)en)(strlit "m")h)by(unfold Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact Hm).
assert(RR:Ya(set_var(strlit "root")(ValWord old)en)(strlit "root")old)by reflexivity.
assert(Bound:lower<=clock before).
{ pose proof(evaluate_clock _ _ _ _ Store)as After;change(lower<=clock end_)in Time;lia. }
destruct Args as(PtrE&LenE).
set(row:=set_var(strlit "root")(ValWord old)en)in*.
assert(Args':Ya row(strlit "vptr")ptr/\Ya row(strlit "vlen")len)by(unfold row,Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;auto).
destruct(tracked_positive_typed_setter_arm start row before h hdr arr n old ptr len M B Site HH RR Cell Data' (join_indexed_root_fields row h(YcKF row h Data')Fields) (proj1 Args') (proj2 Args')Valid Nz Ven Size Below T Step)as(r&Hafter&Rafter&Node&Vafter).
exact(tracked_publish_typed_indexed_root before end_ h r ret arr n Hafter Rafter Node Vafter Size Store).
Qed.
Definition positive_descriptor_setter {F} := @tracked_positive_descriptor_setter YcgA F.
End Qdmz.
Module Qdn0.
Import Base Classical.
Import words.
Import finite_map alist.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QG QN QT QbL QJ QaX.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import lemmas.
Import Qnj.
Import Parameters.
Import Qnj QaP.
Import Parameters.
Import Qnj Qgb.
Import QaX QAn QbL.
Import SourceSemantics.
Local Opaque guestAst Yi evaluate.
Import Qai.
Import Qaw Qah QaM QaTh Qzz QdmD QaTj QaTo QaUe QdmE QdmH Qdmz QaUf.
Theorem validated_descriptor_builder input ctxt s0 k hdr lower:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in YB QG.entry_call start lower ->YA QG.entry_call start lower ->descriptor_builder_results start hdr lower.
Proof.
intros D start Prior Saved;apply(descriptor_rows_build input ctxt s0 k hdr lower D Prior Saved).
apply(descriptor_rows_via_setter input ctxt s0 k hdr lower D);apply positive_descriptor_setter.
- split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YQ guestAst _ s0 D)].
- exact(Yac _ _ _ D).
Qed.
End Qdn0.
Module Qdn1.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics.
Import Qaf3 QaRw QaUf QhW QhO QaTZ QaTY QaOp QUt QcH QaKp Qeb QuI QfL Qak QG QJ QeL Qaf QY Qaq SiteTracker QU QT QN Qah Qaw Qai QQ Qad.
Import Qdn0 QdmB Qdm9.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import Qaf4.
Local Lemma binding_values {F} k sh name xs tail(s t:state 64 F):lchild(DecCall k sh name xs tail)s tail t ->exists b ls rt val z,QJ.entry_call s name xs b ls rt/\ evaluate(b,set_locals ls(dec_clock s))=(Some(panSem.Return val),z) /\t=set_var k val(set_locals(locals s)z).
Proof. intro E;inversion E;subst;do 5 eexists;split;[eassumption|split;[eassumption|reflexivity]]. Qed.
Theorem indexed_root_caller_handle input ctxt s0 k entry site caller args hdr mark arr n lower:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in reached QG.entry_call start(Yh guestFn_build_mpt_indexed)entry ->lreach(Yh guestFn_build_mpt_indexed)entry site caller ->YN site(strlit "mpt_root")args ->YB QG.entry_call start lower ->YA QG.entry_call start lower ->Y5M entry mark arr n ->(0<n ->Yya start hdr arr) ->w2n hdr<=w2n mark ->w2n mark<=w2n Yy ->YcB entry hdr ->lower<=clock caller ->Ya caller(strlit "m")mark/\typed_root_handle caller mark.
Proof.
intros D start At Lex Here Prior Saved Call Order Low Fit Tab Cut.
pose proof Call as(Hp&_).
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YQ guestAst _ s0 D)).
pose proof(YJ _ _(proj1 M)_ _ At)as C.
destruct(YdPK entry caller site args Lex Here)as(en&init&Mark&New&Head&Loop&Tail).
assert(Init:reached QG.entry_call start YcI4 init).
{ exact(reached_child _ _ _ _ _ _(reached_child _ _ _ _ _ _ At(Ytz _ _ _ _ Mark)) (Ytz _ _ _ _ New)). }
destruct(binding_values _ _ _ _ _ _ _ Mark)as(pc&ls&rt&val&z& (vs&A&Look&Tick) &Run& ->).
pose proof(Yak _ _ _ _ _ _ _ _ _ C YOx Look)as ->.
destruct(Yml(set_locals ls(dec_clock entry))z(Var Global(strlit "heap_ptr"))mark val Hp Run)as(-> & ->).
destruct(binding_values _ _ _ _ _ _ _ New)as(b&ps&sh&v&fin&Enter&Build& ->).
assert(Fn:FLOOKUP Yi(strlit "mpt_new")=Some([(strlit "root_node",One);(strlit "secured",One)],(Yh guestFn_mpt_new,One)))by(vm_compute;reflexivity).
lazymatch type of Enter with QJ.entry_call ?st ?name ?xs ?body ?ls ?rt=>destruct(Yoy st name xs body ls rt _ _ _[ValWord(n2w 0);ValWord(n2w 0)]C Fn Enter eq_refl)as(-> & ->)end.
lazymatch type of Build with evaluate(_,?st)=_=>set(inside:=st)in*end.
assert(R:Ya inside(strlit "root_node")(n2w 0))by reflexivity.
assert(S:Ya inside(strlit "secured")(n2w 0))by reflexivity.
destruct(YcFq inside fin mark _ _ v C Hp Fit R S Build)as((-> &Room&Cap&G&Mem) &_).
lazymatch type of Init with reached _ _ _ ?st=>set(u:=st)in*end.
set(head:=set_var(strlit "i")(ValWord(n2w 0))u)in*.
destruct(YcI6 start u M(Yac _ _ _ D)Init)as(h&Key&Owned).
assert(H:Ya u(strlit "m")mark)by reflexivity;unfold Ya in Key;rewrite H in Key;injection Key as<-.
assert(Tu:YcB u hdr).
{ apply(Yqi entry u hdr hdr Tab(N.le_refl _)).
- change(FLOOKUP(globals fin)(strlit "bs")=FLOOKUP(globals entry)(strlit "bs"));rewrite G,FLOOKUP_UPDATE;reflexivity.
- exact(proj1(evaluate_invariants _ _ _ _ Build)).
- intros a _ Small;apply Mem;left;lia. }
assert(Inv:YcWa head hdr mark).
{ split;[exact(YcKA u mark Owned)|split;[exact Tu|unfold head,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact H]]. }
pose proof(reached_trans _ _ _ _ _ _ At Head)as Actual.
destruct(YccZ input ctxt s0 k head caller hdr mark lower D Prior Saved Low Actual Inv Loop Cut)as(Graph&_&Handle).
split;[exact Handle|apply(join_indexed_root_fields caller mark Graph)].
apply(validated_descriptor_builder input ctxt s0 k hdr lower D Prior Saved entry mark arr n At Call Order mark head caller Hp Low Owned Inv Head);try assumption.
- intros key[<-|[<-|[]]];unfold head,u,Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;reflexivity.
- intros a Small;change(memory fin a=memory entry a);apply Mem;left;lia.
Qed.
End Qdn1.
Module Qdn2.
Import Base Classical.
Import words.
Import finite_map alist.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QG QN QT QU QbL QJ QaX.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QaO QQ.
Import lemmas.
Import QdO Qnj.
Import Parameters.
Import Qnj QaP Qd1.
Import Parameters.
Import Qnj QaO Qgb.
Import QaX QAn QbL QY Qd1 Qw7 QaKr QaKn.
Import SourceSemantics.
Local Opaque guestAst Yi evaluate.
Import QdO.
Import QaM Qfm Qzz QcW QaTY QaKn QQ Qdm9 QafF.
Definition separated_index_rows {F}(start:state 64 F):=forall row t h arr n i,reached QG.entry_call start Yhm row ->Ya row(strlit "m")h ->typed_root_handle row h ->Ya row(strlit "slice_arr")arr ->Ya row(strlit "n")(n2w n) ->Ya row(strlit "i")(n2w i) ->i<n ->n<=2^32 ->w2n arr+16*n<=w2n h ->Yol row arr h n -> (exists key,FLOOKUP(globals row)(strlit "mpt_key_scratch")=Some(ValWord key) /\w2n key+16<=w2n arr) ->evaluate(Yhm,row)=(None,t) ->typed_root_handle t h/\Yol t arr h n.
Theorem separated_index_loop {F}(start head t:state 64 F)mark arr n:mapped start ->base_addr start=n2w sourceBase ->separated_index_rows start ->reached QG.entry_call start Ytl head ->Ya head(strlit "m")mark ->typed_root_handle head mark ->Ya head(strlit "slice_arr")arr ->Ya head(strlit "n")(n2w n) ->n<=2^32 ->w2n arr+16*n<=w2n mark ->Yol head arr mark n -> (0<n ->forall key,FLOOKUP(globals(YcJ start))(strlit "mpt_key_scratch")=Some(ValWord key) ->w2n key+16<=w2n arr) ->evaluate(Ytl,head)=(None,t) ->typed_root_handle t mark.
Proof.
intros M Base RowResult Site Hm Initial Arr Count Bound Room V Order Loop.
assert(All:forall fuel s,clock s=fuel ->reached Ytl head Ytl s ->Ya s(strlit "m")mark ->typed_root_handle s mark ->Ya s(strlit "slice_arr")arr ->Ya s(strlit "n")(n2w n) ->Yol s arr mark n ->evaluate(Ytl,s)=(None,t) ->typed_root_handle t mark).
{ induction fuel as[fuel IH]using(well_founded_induction N.lt_wf_0);intros s<- Path Tree Typed A N Values E.
change(evaluate(While(Cmp asm.Lower(Var Local(strlit "i"))(Var Local(strlit "n")))Yhm,s)=(None,t))in E.
rewrite evaluate_eqn in E;cbn[evaluate_body]in E.
destruct(eval s(Cmp asm.Lower(Var Local(strlit "i"))(Var Local(strlit "n"))))as[[[w]| |]|]eqn:G;try discriminate E.
destruct(negb _)eqn:On in E;[|injection E as<-;exact Typed].
destruct(clock s=?0)eqn:Tick in E;[discriminate|apply N.eqb_neq in Tick].
assert(Nz:w<>n2w 0)by(intro Eq;subst w;discriminate On).
pose proof(reached_child _ _ _ _ _ _ Path(while_body_run _ _ _ _ G Nz Tick))as Visit;pose proof(reached_trans _ _ _ _ _ _ Site Visit)as Row.
rewrite fix_clock_evaluate in E;destruct(evaluate(Yhm,dec_clock s))as[[r|]u]eqn:B in E.
- pose proof(YfF Yhm eq_refl _ _ _ B)as Exit;destruct r;discriminate||contradiction.
- destruct(lower_true s _ _ _ G Nz)as(ix&up&Ix&U&Lt);change(FLOOKUP(locals s)(strlit "n")=Some(ValWord up))in U;rewrite N in U;injection U as<-.
rewrite w2n_n2w,N.mod_small in Lt by(change(dimword 64)with 18446744073709551616;lia).
assert(Iw:Ya s(strlit "i")(n2w(w2n ix)))by(now rewrite n2w_w2n).
destruct(YcI0 start(dec_clock s)Yhm M Base eq_refl Row)as(key&K&Kr&_).
destruct(RowResult(dec_clock s)u mark arr n(w2n ix)Row Tree Typed A N Iw Lt Bound Room Values(ex_intro _ key(conj Kr(Order ltac:(lia)key K)))B)as(Tu&Vu).
assert(TreeU:Ya u(strlit "m")mark)by(unfold Ya;rewrite(Ybf(strlit "m")Yhm eq_refl _ _ _ B Logic.I);exact Tree).
pose proof(evaluate_clock _ _ _ _ B)as Drop;change(clock u<=clock s-1)in Drop.
apply(IH(clock u)ltac:(lia)u eq_refl(reached_child _ _ _ _ _ _ Path(while_next_run _ _ _ _ _ _ G Nz Tick B(or_introl eq_refl)))TreeU Tu);try assumption.
+unfold Ya;rewrite(Ybf(strlit "slice_arr")Yhm eq_refl _ _ _ B Logic.I);exact A.
+unfold Ya;rewrite(Ybf(strlit "n")Yhm eq_refl _ _ _ B Logic.I);exact N. }
exact(All _ head eq_refl(reached_root _ _)Hm Initial Arr Count V Loop).
Qed.
End Qdn2.
Module Qdn3.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics.
Import Qaf3 QhW QaTZ QaTY QUt QaKp Qeb QuI QfL Qak QG QJ QeL Qaf QY Qaq SiteTracker QU QT QN Qah Qaw QQ QaO QaKr Qad.
Import QdmB Qdm9.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import QSs.
Local Lemma binding_values {F} k sh name xs tail(s t:state 64 F):lchild(DecCall k sh name xs tail)s tail t ->exists b ls rt val z,QJ.entry_call s name xs b ls rt/\ evaluate(b,set_locals ls(dec_clock s))=(Some(panSem.Return val),z) /\t=set_var k val(set_locals(locals s)z).
Proof. intro E;inversion E;subst;do 5 eexists;split;[eassumption|split;[eassumption|reflexivity]]. Qed.
Import QafF QaTj QfL Qdn2 QdmE.
Theorem execution_root_caller_handle input ctxt s0 k entry site caller args mark arr n:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in reached QG.entry_call start(Yh guestFn_build_mpt_indexed)entry ->lreach(Yh guestFn_build_mpt_indexed)entry site caller ->YN site(strlit "mpt_root")args ->separated_index_rows start ->Y5M entry mark arr n ->(0<n ->Y0N start arr) ->w2n mark<=w2n Yy ->Ya caller(strlit "m")mark/\typed_root_handle caller mark.
Proof.
intros D start At Lex Here Rows Call Order Fit.
pose proof Call as(Hp&_).
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YQ guestAst _ s0 D)).
pose proof(YJ _ _(proj1 M)_ _ At)as C.
destruct(YdPK entry caller site args Lex Here)as(en&init&Mark&New&Head&Loop&Tail).
assert(Init:reached QG.entry_call start YcI4 init).
{ exact(reached_child _ _ _ _ _ _(reached_child _ _ _ _ _ _ At(Ytz _ _ _ _ Mark)) (Ytz _ _ _ _ New)). }
destruct(binding_values _ _ _ _ _ _ _ Mark)as(pc&ls&rt&val&z& (vs&A&Look&Tick) &Run& ->).
pose proof(Yak _ _ _ _ _ _ _ _ _ C YOx Look)as ->.
destruct(Yml(set_locals ls(dec_clock entry))z(Var Global(strlit "heap_ptr"))mark val Hp Run)as(-> & ->).
destruct(binding_values _ _ _ _ _ _ _ New)as(b&ps&sh&v&fin&Enter&Build& ->).
assert(Fn:FLOOKUP Yi(strlit "mpt_new")=Some([(strlit "root_node",One);(strlit "secured",One)],(Yh guestFn_mpt_new,One)))by(vm_compute;reflexivity).
lazymatch type of Enter with QJ.entry_call ?st ?name ?xs ?body ?ls ?rt=>destruct(Yoy st name xs body ls rt _ _ _[ValWord(n2w 0);ValWord(n2w 0)]C Fn Enter eq_refl)as(-> & ->)end.
lazymatch type of Build with evaluate(_,?st)=_=>set(inside:=st)in*end.
assert(R:Ya inside(strlit "root_node")(n2w 0))by reflexivity.
assert(S:Ya inside(strlit "secured")(n2w 0))by reflexivity.
destruct(YcFq inside fin mark _ _ v C Hp Fit R S Build)as((-> &Room&Cap&G&Mem) &_).
lazymatch type of Init with reached _ _ _ ?st=>set(u:=st)in*end.
set(head:=set_var(strlit "i")(ValWord(n2w 0))u)in*.
destruct(YcI6 start u M(Yac _ _ _ D)Init)as(h&Key&Owned).
assert(H:Ya u(strlit "m")mark)by reflexivity;unfold Ya in Key;rewrite H in Key;injection Key as<-.
assert(Handle:Ya head(strlit "m")mark)by(unfold head,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact H).
assert(Typed:typed_root_handle head mark).
{ apply(join_indexed_root_fields head mark(YcKA u mark Owned));exact(empty_index_root_fields head mark Owned). }
assert(Keys:forall key,In key[strlit "slice_arr";strlit "n"] ->FLOOKUP(locals head)key=FLOOKUP(locals entry)key).
{ intros key[<-|[<-|[]]];unfold head,u,Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;reflexivity. }
assert(Old:forall a,w2n a+8<=w2n mark ->memory head a=memory entry a).
{ intros a Small;change(memory fin a=memory entry a);apply Mem;left;lia. }
destruct(Ycg4 entry head mark arr n Call Keys Old)as(Ar&Count&V).
pose proof Call as(_&_&_&Bound&Space&_).
assert(Inv:=separated_index_loop start head caller mark arr n M(Yac _ _ _ D)Rows(reached_trans _ _ _ _ _ _ At Head)Handle Typed Ar Count Bound Space V Order Loop).
split;[unfold Ya;rewrite(Ybf(strlit "m")Ytl eq_refl _ _ _ Loop Logic.I);exact Handle|exact Inv].
Qed.
End Qdn3.
Module Qdn4.
Import Base Classical.
Import words.
Import finite_map alist.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics.
Import Qaf1 Qaf2 Qaf4 QaTY QaTW QG SiteTracker QJ Qaq Qaf QT QN QU Qaw Qah Qab Qaey QeL.
Import QdmA Qdn1 Qdm9 Qdm1.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import QafW.
Local Lemma root_handle_argument {F}(s:state 64 F)key dst ls h:code s=Yi ->QJ.entry_call s(strlit "mpt_root")[Var Local key;Var Local dst](Yh guestFn_mpt_root)ls One ->Ya(set_locals ls(dec_clock s))(strlit "m")h ->Ya s key h.
Proof.
intros C Enter H;pose proof Enter as(vs&A&_).
cbn[extra.OPT_MMAP eval]in A.
destruct(FLOOKUP(locals s)key)as[v|]eqn:V;[|discriminate A].
destruct(FLOOKUP(locals s)dst)as[out|]eqn:O;[|discriminate A];injection A as<-.
destruct(Yoy s _ _ _ _ _ _ _ _[v;out]C(proj2(proj2 wrapper_decls))Enter ltac:(cbn[extra.OPT_MMAP eval];rewrite V,O;reflexivity))as(_& ->).
unfold Ya in H;cbn[set_locals locals list.ZIP list.MAP List.map]in H;rewrite FLOOKUP_FUPDATE_LIST in H.
injection H as ->;exact V.
Qed.
Import QSs QafF QSc QafV QafQ Qaf5 QcE Qb7 QQ Qdn3 Qdn2.
Theorem reached_builder_root_handle input ctxt s0 k entry site caller args:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in Yg7 start ->separated_index_rows start ->Y7Q start ->reached QG.entry_call start(Yh guestFn_build_mpt_indexed)entry ->lreach(Yh guestFn_build_mpt_indexed)entry site caller ->YN site(strlit "mpt_root")args ->exists mark,Ya caller(strlit "m")mark/\typed_root_handle caller mark.
Proof.
intros D start Sites Rows Exec At Path Call.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YQ guestAst _ s0 D)).
destruct(YdQB start entry(proj1 M)At)as(body0&u&q&c&xs&ls&To&Lex&Here&Enter&Eq&Cases).
destruct Cases as[(-> &Args)|(-> &A)].
- assert(Facts:YdQC start c xs).
{ destruct Args as[<-|[<-|[]]].
- exact(YdQg input ctxt s0 k u c q ls D To Lex Here Enter).
- exact(YdQr input ctxt s0 k u c q ls D Sites To Lex Here Enter). }
pose proof(YdQD start c xs ls(Ydb _ _ _ _(YJ _ _(proj1 M)_ _ To)Lex)Enter Facts)as F.
rewrite<-Eq in F;destruct F as(hdr&mark&arr&n&Fields&Order&Low&Cap&Table).
destruct(Yf6 start M(Yac _ _ _ D)(Yf7 _(proj1 M)Sites))as[Prior Saved].
exists mark;exact(indexed_root_caller_handle input ctxt s0 k entry site caller args hdr mark arr n 0 D At Path Call Prior Saved Fields Order Low Cap Table(N.le_0_l _)).
- pose proof(Exec u q c xs ls To Lex Here Enter A)as F;rewrite<-Eq in F.
destruct F as(mark&arr&n&Fields&Order&Cap);exists mark.
exact(execution_root_caller_handle input ctxt s0 k entry site caller args mark arr n D At Path Call Rows Fields Order Cap).
Qed.
Theorem mixed_fill_layout_cases input ctxt s0 k fill:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in Yg7 start ->separated_index_rows start ->Y7Q start ->reached QG.entry_call start(Yh guestFn__node_rlp_fill)fill ->exists h node,Ya fill(strlit "node")node/\node<>n2w 0/\ (typed_encoding_root fill h node \/exists en site caller args,reached QG.entry_call start(Yh guestFn_compute_state_root)en/\ lreach(Yh guestFn_compute_state_root)en site caller/\YN site(strlit "mpt_root")args/\ ((args=[Var Local(strlit "mpt");Var Local(strlit "root")] /\Ya caller(strlit "mpt")h) \/(args=[Var Local(strlit "state_mpt");Var Local(strlit "out")] /\Ya caller(strlit "state_mpt")h)) /\ Yj caller=Yj fill/\memory caller h=panSem.Word node).
Proof.
intros D start Sites Rows Inputs Visit;assert(C:code start=Yi)by exact(evaluate_decls_functions _ guestAst s0 D).
destruct(fill_origin_layout start fill C Visit)as(root&h&node&Root&H&Dom&LoadNode&N&Nd&Frame&Typed).
exists h,node;split;[exact Nd|split;[exact N|]].
destruct(YdPI start root C Root)as(body&en&site&caller&args&ls&At&Path&Call&Enter& -> &Cases).
destruct Cases as[(-> & ->)|(-> &Cases)].
- left;apply Typed;destruct(reached_builder_root_handle input ctxt s0 k en site caller _ D Sites Rows Inputs At Path Call)as(mark&Mark&Handle).
pose proof(Ydb _ _ _ _(YJ _ _ C _ _ At)Path)as Code.
pose proof(root_handle_argument caller _ _ ls h Code Enter H)as Bound.
unfold Ya in Bound;rewrite Mark in Bound;injection Bound as<-;exact Handle.
- right;exists en,site,caller,args;refine(conj At(conj Path(conj Call(conj _(conj(eq_sym Frame)LoadNode))))).
pose proof(Ydb _ _ _ _(YJ _ _ C _ _ At)Path)as Code.
destruct Cases as[->| ->];[left|right];split;[reflexivity| |reflexivity|];exact(root_handle_argument caller _ _ ls h Code Enter H).
Qed.
End Qdn4.
Module Qdn5.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem.
Import Qad QN QU.
Import panLang.
Import Qkb QQ QT QlK QJ QiN Qp3 QnQ Qap Qbt QaA.
Import Ast.
Import lemmas.
Import alist.
Import panProps.
Import QgE.
Import asm.
Import Qao Qbb QlK Qa6 Qgb.
Import Parameters.
Import ProtectedGlobal QnU Qf8.
Import Qq9 Qaex QJ QaSQ QrC Qo4 QQ QY QaSR Qar QG Qr9 Qvb QaSi QaT0 QaSw Qzz Qan.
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
Import QY QN QT QU QQ Qbb Qad QaIk QaSj QaSp QaSq QaSn Qar QnU Qq9 Qr9 QJ Qba QTX QEu QaSi Qan Qdlp Qdln.
Import Parameters.
Import QaT1 QaT8 QaSw Qzz QrC Qq9 QaT0 QaSr QaSQ Qo4 QaTU QaSq QaSp QaSn QlG QJ QG QeL QaSz Qba Qdlp Qdln Qaev Qaew Qdm0.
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
Import QT QU QN Qbb QaA Qar QQ Qf8 QgE Qad.
Import alist.
Import QJ QU Qgb Qaf QiN Qbt Qp3 QQ Qap QnQ Qaz Qnj Qb4 QbZ QbQ QlK QG Qgf QdK4 QdK9 QnU Qfb.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem.
Import Qad QN QU.
Import panLang.
Import Qkb QQ QT QlK QJ QiN Qp3 QnQ Qap Qbt QaA.
Import Ast.
Import lemmas.
Import alist.
Import panProps.
Import QgE.
Import asm.
Import Qaf QaM.
Import Parameters.
Import QY.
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
Import QY QN QT QU Qbb Qan Qad QaIk.
Import QaT8 QaSw QaSn QiN Qr9 QnU Qar QgE Qf8 Qzz QQ Qdln.
Import ProtectedGlobal Qo4 QnQ.
Import QG QlK QJ Qaev.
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
Import QN QT QY QU QaM QJ QQ Qba.
Import Parameters SourceSemantics.
Import Qad ProtectedGlobal.
Import Q7Z QWD Qa6 Qgn QfR Qar QaA QtJ QbL QbY Qbb Qrl.
Import alignment.
Import QaP Qoa Q1e Qo4 Qar QU.
Import SourceSemantics.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem.
Import Qad QN QU.
Import panLang.
Import Qkb QQ QT QlK QJ QiN Qp3 QnQ Qap Qbt QaA.
Import Ast.
Import lemmas.
Import alist.
Import extra.
Import option.
Import panSem panProps.
Import QN QT QY QU QaM QJ QQ Qba.
Import Parameters SourceSemantics.
Import Qad ProtectedGlobal.
Import Q7Z QWD Qa6 Qgn QfR Qar QaA QtJ QbL QbY Qbb Qrl.
Import alignment.
Import QaP Qoa Q1e Qo4 Qar QU.
Import SourceSemantics.
Import QnU QiN Qf8.
Import QdYd.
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
Import QN QT QY QU QaM QJ QQ Qba.
Import Parameters SourceSemantics.
Import Qad ProtectedGlobal.
Import Q7Z QWD Qa6 Qgn QfR Qar QaA QtJ QbL QbY Qbb Qrl.
Import alignment.
Import QaP Qoa Q1e Qo4 Qar QU.
Import SourceSemantics.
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
Import QN QT QY QU QaM QJ QQ Qba.
Import Parameters SourceSemantics.
Import Qad ProtectedGlobal.
Import Q7Z QWD Qa6 Qgn QfR Qar QaA QtJ QbL QbY Qbb Qrl.
Import alignment.
Import QaP Qoa Q1e Qo4 Qar QU.
Import SourceSemantics.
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
Import QN QT QY QU QaM QJ QQ Qba.
Import Parameters SourceSemantics.
Import Qad ProtectedGlobal.
Import Q7Z QWD Qa6 Qgn QfR Qar QaA QtJ QbL QbY Qbb Qrl.
Import alignment.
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
Import QN QT QY QU QaM QJ QQ Qba.
Import Parameters SourceSemantics.
Import Qad ProtectedGlobal.
Import Q7Z QWD Qa6 Qgn QfR Qar QaA QtJ QbL QbY Qbb Qrl.
Import alignment.
Import QaP Qoa Q1e Qo4 Qar QU.
Import SourceSemantics.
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
Import QN QT QY QU QaM QJ QQ Qba.
Import Parameters SourceSemantics.
Import Qad ProtectedGlobal.
Import Q7Z QWD Qa6 Qgn QfR Qar QaA QtJ QbL QbY Qbb Qrl.
Import alignment.
Import QaP Qoa Q1e Qo4 Qar QU.
Import SourceSemantics.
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
Import QN QT QY QU QaM QJ QQ Qba.
Import Parameters SourceSemantics.
Import Qad ProtectedGlobal.
Import Q7Z QWD Qa6 Qgn QfR Qar QaA QtJ QbL QbY Qbb Qrl.
Import alignment.
Import QaP Qoa Q1e Qo4 Qar QU.
Import SourceSemantics.
Import Base.
Import words.
Import finite_map.
Import list.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qbt Qap QN QT QU QQ QbQ QdX Qfb Qik Qga Qoe Qpi QsA QrO.
Import Lia List.
Import Base Classical.
Import words alignment.
Import lemmas.
Import extra.
Import asm.
Import SourceSemantics.
Import Qb4 QaR Qe7 QU Qaz QbZ Qap QT QN QQ QdX Qbt QBz QDJ Qs1 QEB QsA Qpi QrO QBT Qvr.
Import QbQ Qs1 QdIj QdIk.
Import IRBackCapDecoderItems Qab QdIm.
Import Qad QaP Q78 Qzz QAn.
Import alist finite_map.
Import QdYP Qpi QrO Qbb.
Import Qad QbIV Qbb QAn Q78 QdYP QOB QQ QdYR QdYT Qau Qan QdYU QbL.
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
Import Qbt Qap QN QT QU QQ QbQ Qb4 Qaz.
Import List Lia Bool.
Import Q1e Qad QdYW QdYV QOB QdYR QdYY.
Import Qdm2 Qdm3.
Import Qdm2 Qdm3 Qdm4.
Import Qdm2 Qdm3 Qdm4 Qdm5.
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
Import QN QT QY QU QaM QJ QQ Qba.
Import Parameters SourceSemantics.
Import Qad ProtectedGlobal.
Import Q7Z QWD Qa6 Qgn QfR Qar QaA QtJ QbL QbY Qbb Qrl.
Import alignment.
Import QaP Qoa Q1e Qo4 Qar QU.
Import SourceSemantics.
Import QnU QiN Qf8.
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
Import QN QT QY QU QaM QJ QQ Qba.
Import Parameters SourceSemantics.
Import Qad ProtectedGlobal.
Import Q7Z QWD Qa6 Qgn QfR Qar QaA QtJ QbL QbY Qbb Qrl.
Import alignment.
Import QaP Qoa Q1e Qo4 Qar QU.
Import SourceSemantics.
Import QnU QiN Qf8.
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
Import QN QT QY QU QaM QJ QQ Qba.
Import Parameters SourceSemantics.
Import Qad ProtectedGlobal.
Import Q7Z QWD Qa6 Qgn QfR Qar QaA QtJ QbL QbY Qbb Qrl.
Import alignment.
Import QnU QiN Qf8 Qzz Qo4 Qr9 QlK Qdln Qdm0 Qdm2 Qdm3 Qdm4 Qdm5 Qdm6.
Import Qbt Qaew QrC QnU Qq9 Qdm7 Qdm8.
Import ListNotations.
Open Scope N_scope.
Open Scope hol_string_scope.
Local Opaque evaluate Yi source_work.
  Local Lemma normal_sequence {F} a b(s u t:state 64 F):evaluate(a,s)=(None,u) ->evaluate(b,u)=(None,t) ->evaluate(Seq a b,s)=(None,t).
Proof. intros H B;rewrite evaluate_eqn;cbn[evaluate_body];rewrite fix_clock_evaluate,H;exact B. Qed.
Theorem YlXs {F}(x8 zm x7 za x6 x5 x4 x3 x2:state 64 F)bm lm rm vm ba la ra va vt:QJ.entry_call x8(strlit "scratch_mark")[]bm lm rm ->evaluate(bm,set_locals lm(dec_clock x8))=(Some(panSem.Return vm),zm) ->shape_of vm=One ->shape_of vm=rm ->x7=set_var(strlit "mark")vm(set_locals(locals x8)zm) ->QJ.entry_call x7(strlit "scratch_alloc")[panLang.Const(n2w 48)]ba la ra ->evaluate(ba,set_locals la(dec_clock x7))=(Some(panSem.Return va),za) ->shape_of va=One ->shape_of va=ra ->x6=set_var(strlit "fr")va(set_locals(locals x7)za) ->evaluate(st0,x6)=(None,x5) ->evaluate(st8,x5)=(None,x4) ->evaluate(st16,x4)=(None,x3) ->evaluate(beg,x3)=(None,x2) ->eval x2(Var Local(strlit "fr"))=Some vt ->typed_fill_entry x8 ->reached FB x8 YRk(set_var(strlit "top")vt x2) /\exists h live kinds,loop_inv(set_var(strlit "top")vt x2)h live kinds.
Proof.
intros EnM EvM ShM RtM E7e EnA EvA ShA RtA E6e E0 E8 E16 Ebeg Et Entry.
assert(E8c:child_run FB x8 fr_dec x7)by(rewrite fb_eq,E7e;exact(continuation_run _ _ _ _ _ _ _ _ _ _ _ EnM EvM ShM RtM)).
assert(E7c:child_run fr_dec x7 YbHJ x6)by(rewrite YdOp,E6e;exact(continuation_run _ _ _ _ _ _ _ _ _ _ _ EnA EvA ShA RtA)).
assert(E6c:child_run YbHJ x6 rb1 x5)by(rewrite rb_eq;apply seq_right_run;exact E0).
assert(E5c:child_run rb1 x5 rb2 x4)by(rewrite rb1_eq;apply seq_right_run;exact E8).
assert(E4c:child_run rb2 x4 rb3 x3)by(rewrite rb2_eq;apply seq_right_run;exact E16).
assert(E3c:child_run rb3 x3 YdK4 x2)by(rewrite rb3_eq;apply seq_right_run;exact Ebeg).
subst x6 x7.
destruct Entry as(h&node&M&Arena&Node& (hp&live&kinds&Pool&Typed&In) &Lay).
pose proof(proj1 M)as Cx;pose proof Arena as(orig&fp&sp& (Hp&Fp&Sp) &_&Fit&Low&Order&High&Alh&_).
pose proof Pool as(out&dst&sec&HpP&_&_&_&Work&_&_&_&Blocks&Graph&_).
rewrite HpP in Hp;injection Hp as<-.
assert(Floor:w2n YG<=w2n h)by(unfold YgK in Work;pose proof(N.le_max_l(w2n YG)(w2n out+40));lia).
assert(Floor':w2n YG<=w2n hp)by(pose proof Pool as(_&_&_&_&_&_&Rm&_);lia).
pose proof(indexed_node_begin _ h hp live kinds node M Pool Typed In Floor Fit Lay)as Input.
pose proof(proj1(Graph node In))as Tag;destruct(memory x8 node)as[tg]eqn:Mem0;change(tg=YmN(kinds node))in Tag;subst tg.
  pose proof EnM as(vsm&Avm&Lm&_);cbn[extra.OPT_MMAP]in Avm;injection Avm;intros;subst.
rewrite Cx in Lm;destruct(mark_result _ _ _ x8 zm sp vm Lm Sp EvM)as[-> ->].
  pose proof EnA as(vsa&Ava&La&_);cbn[extra.OPT_MMAP eval]in Ava;injection Ava;intros;subst.
lazymatch type of La with lookup_code(code ?st)_ _=_=>assert(Cst:code st=Yi)by exact Cx end.
unfold lookup_code in La;rewrite Cst,Yz5 in La;destruct(_&&_)%bool in La;[injection La as<- <- RtE|discriminate La].
pose proof(evaluate_code_invariant _ _ _ _ EvA)as Cz;pose proof(proj1(evaluate_invariants _ _ _ _ EvA))as Dom.
lazymatch type of EvA with evaluate(_,?st)=_=>assert(Az:YZ za)by(exact(YaBj st za(n2w 48)va Arena Cx eq_refl EvA))end.
pose proof(evaluate_invariants _ _ _ _ EvA)as(_&_&Be&_).
apply(Yzm(n2w 48)_ _ _)in EvA;[|exact Cx|reflexivity].
destruct EvA as(p0&low&Gp&Gf&Above&Room& -> &MemA&Gl).
change(FLOOKUP(globals x8)(strlit "scratch_ptr")=Some(ValWord p0))in Gp;rewrite Sp in Gp;injection Gp as<-.
change(FLOOKUP(globals x8)(strlit "frame_mem_ptr")=Some(ValWord low))in Gf;rewrite Fp in Gf;injection Gf as<-.
set(q:=YqL(n2w 48)sp)in*;specialize(Room Order);change(w2n q+48<=w2n sp)in Room.
lazymatch type of E0 with evaluate(_,?st)=_=>set(entry:=st)in*end.
assert(Q:Ya entry(strlit "fr")q/\Ya entry(strlit "node")node).
{ unfold entry,Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;auto. }
assert(Sq:FLOOKUP(globals entry)(strlit "scratch_ptr")=Some(ValWord q)).
{ change(FLOOKUP(globals za)(strlit "scratch_ptr")=Some(ValWord q));rewrite Gl,FLOOKUP_UPDATE;reflexivity. }
assert(H0:FLOOKUP(globals entry)(strlit "heap_ptr")=Some(ValWord hp)).
{ change(FLOOKUP(globals za)(strlit "heap_ptr")=Some(ValWord hp));rewrite Gl,FLOOKUP_UPDATE;exact HpP. }
assert(Me:mapped entry)by(split;[exact(eq_trans Cz Cx)|exact(eq_trans Dom(proj2 M))]).
assert(Ie:Y5f entry node hp).
{ apply(YbKu x8 entry node hp Input Dom Be).
- intros key[<-|[<-|[]]];change(globals entry)with(globals za);rewrite Gl,FLOOKUP_UPDATE;reflexivity.
- intros a _;exact(f_equal(fun m=>m a)MemA). }
assert(Ae:YZ entry)by exact Az;pose proof Ae as(hp' &fp' &sp' & (Ap&Af&As) &Ordered).
rewrite H0 in Ap;injection Ap as<-;rewrite Sq in As;injection As as<-.
assert(TagE:memory entry node=Word(YmN(kinds node)))by(change(memory za node=Word(YmN(kinds node)));rewrite MemA;exact Mem0).
  assert(Setup:evaluate(YbHA,entry)=(None,x2)).
{ rewrite YdOq;exact(QlG.normal_sequence _ _ _ _ _ E0(QlG.normal_sequence _ _ _ _ _ E8(QlG.normal_sequence _ _ _ _ _ E16 Ebeg))). }
pose proof Ordered as(_&Fit' &Low' &_).
destruct(YbHB entry x2 q node hp(proj1 Me)(proj1 Q)(proj2 Q)Sq H0 ltac:(change(w2n Yy)with scratchStart;exact Fit')ltac:(lia)ltac:(change scratchEnd with 2965299200 in High;change scratchEnd with 2965299200;lia)Setup)as(Stack&Child&LocalFr).
cbn[eval]in Et;rewrite LocalFr in Et;injection Et as<-.
destruct(Ycf4 entry x2 q node hp fp' live kinds Me(conj H0(conj Af Sq))Ordered(proj1 Q)(proj2 Q)ltac:(change scratchEnd with 2965299200 in High;change scratchEnd with 2965299200;lia)Ie Blocks In TagE Floor' Setup)as(next&Next&Grow&Data).
set(head:=set_var(strlit "top")(ValWord q)x2).
assert(Cur:memory head(q+n2w 16)%w=Word(n2w 0)).
{ exact(Ycet entry x2 q node hp(proj1 Me)(proj1 Q)(proj2 Q)H0 ltac:(change(w2n Yy)with scratchStart;exact Fit')ltac:(change(w2n Yy)with scratchStart;lia)ltac:(change scratchEnd with 2965299200 in High;change(dimword 64)with 18446744073709551616;lia)Setup). }
assert(Old:forall a,w2n a+8<=w2n hp ->memory head a=memory x8 a).
{ intros a A;change(memory x2 a=memory x8 a).
rewrite(YceH entry x2 q node hp(proj1 Me)(proj1 Q)(proj2 Q)H0 ltac:(change(w2n Yy)with scratchStart;exact Fit')ltac:(change scratchStart with 2952790016 in*;lia)ltac:(change scratchEnd with 2965299200 in High;change(dimword 64)with 18446744073709551616;lia)Setup a A).
change(memory za a=memory x8 a);rewrite MemA;reflexivity. }
assert(Ah:YZ head)by exact(YbHG entry x2 None Me Ae Setup Logic.I).
  assert(E2c:child_run YdK4 x2 YDU head)by(rewrite top_eq;refine(dec_run(strlit "top")One(Var Local(strlit "fr"))YDU x2(ValWord q)LocalFr _);reflexivity).
assert(At:reached FB x8 fill_encoding_loop head).
{ rewrite YdOr.
eapply reached_child;[|apply seq_left_run].
change YDU with YDU.
eapply reached_child;[|exact E2c].
eapply reached_child;[|exact E3c].
eapply reached_child;[|exact E4c].
eapply reached_child;[|exact E5c].
eapply reached_child;[|exact E6c].
eapply reached_child;[|exact E7c].
eapply reached_child;[apply reached_root|exact E8c]. }
destruct(frame_indexed_pool x8 head h hp next live kinds Pool Typed Alh(proj1 Grow)Next(fun k K=>Ycer x8 head _ k Cx At K) (YbJ _ _ _ _ At)(QTX.reached_byte_order _ _ _ _ At)Old)as(PH&DH).
assert(Frames:Y5O head[q]next live kinds).
{ pose proof Stack as(_&Lo&_&_&_&_&End);change(w2n q+48<=scratchEnd)in End.
split;[|intros pp I;contradiction];split;[exact Lo|split;[unfold scratchEnd in End;change(dimword 64)with 18446744073709551616;lia|]].
exists node,0;split;[exact In|split;[lia|split;[exact Child|split;[exact Cur|unfold YKV in*;destruct(kinds node);exact Data]]]]. }
split;[exact At|].
exists h,live,kinds;split;[exact(YI _ _ _ _ Setup Me)|split;[exact Ah|split;[exact(Ycfb x8 head _ Cx At Lay)|]]].
exists q,[q],next;exact(conj Stack(conj PH(conj DH Frames))).
Qed.
Definition YlXt:N:=Eval vm_compute in 4+(4+short_row)*YbGC.
Print YlXt.
Definition YlXu:N:=Eval vm_compute in match QdK9.cell_body QdYH.YNw YbHA with Some n=>n|None=>0 end.
Print YlXu.
Definition YlXv:N:=Eval vm_compute in YlXt+4*YlXu+10000.
Print YlXv.
Definition YlXw:N:=Eval vm_compute in call_price(strlit "scratch_mark").
Definition slot_price:N:=Eval vm_compute in call_price(strlit "scratch_alloc").
Lemma YlXx:YaN QdYH.YNw(strlit "scratch_mark")=Some YlXw/\YaN QdYH.YNw(strlit "scratch_alloc")=Some slot_price/\YlXw<=100/\slot_price<=1000.
Proof. vm_compute;repeat split;first[reflexivity|discriminate]. Qed.
Section Fill.
Context {F:Type}.
Local Abbreviation work:=(@Qb4.Ybr F).
Theorem YlXy root(start s:state 64 F)h live kinds:YbGG root start ->reached root start YRk s ->loop_inv s h live kinds ->work s YRk YlXt.
Proof.
intros(Entry&Step)Site I r t k Run Good Work;pose proof I as(M&_);destruct(Entry s Site M)as(sp&frames&Layout).
set(inv:=fun st:state 64 F=>fun j:N=>reached root start YRk st/\(exists h live kinds,loop_inv st h live kinds) /\ ((~Yb0r Yix st/\j=0) \/exists ptr chain,Ykm st ptr chain/\j=walk_rank ptr chain)).
eapply N.le_trans with(m:=4+(4+short_row)*walk_rank sp frames).
2:{ change YlXt with(4+(4+short_row)*YbGC);pose proof(YbGD _ _ _ Layout)as B.
apply N.add_le_mono_l,N.mul_le_mono_l;lia. }
eapply(Yn7 YE Yix YhA inv short_row); [|split;[exact Site|split;[exists h,live,kinds;exact I|right;exists sp,frames;auto]]|exact Run|exact Good|exact Work].
intros st j w res u(Here& (h1&live1&kinds1&I1) &View)Guard NZ Clock Body NT.
assert(Map:mapped st)by exact(proj1 I1).
assert(On:Yb0r Yix st)by(exists w;auto).
destruct View as[(Off&_)|(ptr&chain&Stack& ->)];[contradiction|].
split.
{ intros q Q;destruct chain as[|fr rest].
- exfalso;pose proof Stack as(_&_&Top&_);cbn[Yz0]in Top;unfold Yix,YvF in Guard;cbn[eval]in Guard;unfold Ya,Ybx in Top;rewrite Top in Guard.
vm_compute in Guard;injection Guard as<-;apply NZ;reflexivity.
- exact(row_work st h1 live1 kinds1 ptr fr rest I1 Stack res u q Body NT Q). }
pose proof(YbGD _ _ _ Stack)as B;destruct res as[exit|];[destruct exit|];try lia.
- exfalso;exact(Yb1k YhA eq_refl F _ _ Body).
- assert(Edge:child_run YRk st YRk u)by(eapply while_next_run;[exact Guard|exact NZ|lia|exact Body|auto]).
assert(Next:reached root start YRk u)by(eapply reached_child;[exact Here|exact Edge]).
pose proof(loop_inv_step st u h1 live1 kinds1 I1 Edge)as Iu.
destruct(classical_dec(Yb0r Yix u))as[Active|Off].
+destruct(Step st u ptr chain Here Map Stack On ltac:(lia)Body Active)as(next&after&Packed&Move).
exists(walk_rank next after);split;[apply YbGF;[exact(proj1(proj2 Packed))|exact Move]|].
split;[exact Next|split;[exists h1,live1,kinds1;exact Iu|right;exists next,after;auto]].
+exists 0;split;[lia|split;[exact Next|split;[exists h1,live1,kinds1;exact Iu|left;auto]]].
Qed.
Lemma reached_trans root(start x:state 64 F)p:reached root start p x ->forall q u,reached p x q u ->reached root start q u.
Proof. intros A q u B;induction B as[|a s b u _ IH Step];[exact A|exact(reached_child _ _ _ _ _ _ IH Step)]. Qed.
Theorem YlXz root(start x:state 64 F):YbGG root start ->reached root start FB x ->typed_fill_entry x ->work x FB YlXv.
Proof.
destruct YlXx as(Pm&Pl&Bm&Bl);intros Sites At Entry;pose proof Entry as(h0&n0&M&Ar&_).
pose proof Ar as(hp&fp&sp& (Hp&Fp&Sp) &Ord).
refine(QdYR.work_most x _(YlXt+4*YlXu+9000)_ _ _);[|vm_compute;discriminate].
rewrite fb_eq.
refine(QdYR.work_most x _ _ _(QOB.flat_bind x _ _ _ _ _ 100(YlXt+4*YlXu+8000)_ _)_);[| |match goal with|-?a+_<=_=>assert(Q:a<=100)by(vm_compute;discriminate)end;lia].
{ intros b l r En;exact(QdYR.work_most _ _ _ _(QdYY.body_at _(QdYH.YlCT F)x _ _ b l r _ M Pm En)Bm). }
intros bm lm rm vm zm EnM EvM.
assert(Tm:shape_of vm=One/\shape_of vm=rm).
{ pose proof EnM as(vs&A&Lk&_);cbn[extra.OPT_MMAP]in A;injection A as<-;rewrite(proj1 M)in Lk.
destruct(mark_result _ _ _ x zm sp vm Lk Sp EvM)as[->_].
assert(K:exists b,FLOOKUP Yi(strlit "scratch_mark")=Some([],(b,One)))by(eexists;vm_compute;reflexivity).
destruct K as(b&K);unfold lookup_code in Lk;rewrite K in Lk;destruct(_&&_)%bool in Lk;[injection Lk as _ _<-;split;reflexivity|discriminate Lk]. }
destruct Tm as(ShM&RtM).
match goal with|-Qb4.Ybr ?st _ _=>remember st as x7 eqn:E7e end.
assert(M7:mapped x7)by(rewrite E7e;exact(YI _ _ _ _ EvM M)).
rewrite YdOp.
refine(QdYR.work_most x7 _ _ _(QOB.flat_bind x7 _ _ _ _ _ 1000(YlXt+4*YlXu+6000)_ _)_);[| |match goal with|-?a+_<=_=>assert(Q:a<=100)by(vm_compute;discriminate)end;lia].
{ intros b l r En;exact(QdYR.work_most _ _ _ _(QdYY.body_at _(QdYH.YlCT F)x7 _ _ b l r _ M7 Pl En)Bl). }
intros ba la ra va za EnA EvA.
assert(Ta:shape_of va=One/\shape_of va=ra).
{ pose proof EnA as(vs&A&Lk&_);cbn[extra.OPT_MMAP eval]in A;injection A as<-;rewrite(proj1 M7)in Lk.
unfold lookup_code in Lk;rewrite Yz5 in Lk;destruct(_&&_)%bool in Lk;[injection Lk as<- <- <-|discriminate Lk].
apply(Yzm(n2w 48)_ _ _)in EvA;[|exact(proj1 M7)|reflexivity].
destruct EvA as(p0&low&_&_&_&_& -> &_);split;reflexivity. }
destruct Ta as(ShA&RtA).
match goal with|-Qb4.Ybr ?st _ _=>remember st as x6 eqn:E6e end.
assert(M6:mapped x6)by(rewrite E6e;exact(YI _ _ _ _ EvA M7)).
rewrite rb_eq.
refine(QdYR.work_most x6 _ _ _(QOB.flat_seq x6 _ _ YlXu(YlXt+3*YlXu+5000)_ _)_);[apply piece;[exact M6|vm_compute;reflexivity]| |lia].
intros x5 E0;pose proof(YI _ _ _ _ E0 M6)as M5;rewrite rb1_eq.
refine(QdYR.work_most x5 _ _ _(QOB.flat_seq x5 _ _ YlXu(YlXt+2*YlXu+4000)_ _)_);[apply piece;[exact M5|vm_compute;reflexivity]| |lia].
intros x4 E8;pose proof(YI _ _ _ _ E8 M5)as M4;rewrite rb2_eq.
refine(QdYR.work_most x4 _ _ _(QOB.flat_seq x4 _ _ YlXu(YlXt+YlXu+3000)_ _)_);[apply piece;[exact M4|vm_compute;reflexivity]| |lia].
intros x3 E16;pose proof(YI _ _ _ _ E16 M4)as M3;rewrite rb3_eq.
refine(QdYR.work_most x3 _ _ _(QOB.flat_seq x3 _ _ YlXu(YlXt+2000)_ _)_);[apply piece;[exact M3|vm_compute;reflexivity]| |lia].
intros x2 Ebeg;pose proof(YI _ _ _ _ Ebeg M3)as M2;rewrite top_eq.
refine(QdYR.work_most x2 _ _ _(QdYW.YNG x2 _ _ _ _(YlXt+1000)_)_);[|match goal with|-?a+_<=_=>assert(Q:a<=100)by(vm_compute;discriminate)end;lia].
intros vt Et.
destruct(YlXs x zm x7 za x6 x5 x4 x3 x2 _ _ _ _ _ _ _ _ vt EnM EvM ShM RtM E7e EnA EvA ShA RtA E6e E0 E8 E16 Ebeg Et Entry)as(Here&h&live&kinds&I).
rewrite lt_eq.
refine(QdYR.work_most _ _ _ _(QOB.flat_seq _ _ _ YlXt 800(YlXy root start _ h live kinds Sites(reached_trans root start x FB At _ _ Here)I)_)_);[|lia].
intros u U;apply piece;[exact(YI _ _ _ _ U(proj1 I))|vm_compute;reflexivity].
Qed.
End Fill.
End Qdn5.
Module Qdn6.
Import Base Classical.
Import words alignment.
Import lemmas.
Import finite_map.
Import extra.
Import list.
Import string.
Import finite_map alist.
Import mlstring.
Import asm.
Import panLang.
Import panSem panProps.
Import SourceSemantics.
Import Ast.
Import QaR Qe7 QU Qaz QbZ QT QN QdX QhP QbQ Qs1 QdIj.
Import IRBackCapDecoderItems Qab QdIm.
Import Q78 QrO QdZe QaX QBz QYI QJ QdIq QdIp.
Open Scope N_scope.
Open Scope hol_string_scope.
Local Opaque evaluate Yi source_work.
  Definition YlY0 f:N:=match YaN YavT f with Some n=>n|None=>0 end.
Definition clear_fee:N:=Eval vm_compute in YZu[ValWord(n2w 0);ValWord(n2w 176)].
Print clear_fee.
Definition YlY1:N:=Eval vm_compute in YlY0(strlit "node_new_leaf").
Print YlY1.
Definition branch_fee:N:=Eval vm_compute in clear_fee+2*YlY1+1000.
Definition YlY2:N:=Eval vm_compute in YlY0(strlit "node_new_ext").
Definition YlY3:N:=Eval vm_compute in Y33 64.
Print branch_fee.
Print YlY2.
Print YlY3.
Definition leaf_fee:N:=Eval vm_compute in YlY3+YkPH+branch_fee+YlY2+1000.
Print leaf_fee.
Lemma YlY4 F f n:YaN YavT f=Some n ->@spec_ok F f(Yfg n).
Proof.
intros L ps body sh D;refine(YuX F _ _ _ _ _ D _ _ _ _ D);exact(@YavU F _ _ _ _ _ D L).
Qed.
Section LeafPrice.
Context(F:Type).
Definition YlY5(n:N) (size:list(panSem.v 64) ->option(word 64)):spec:=fun vs w kx kr=>match size vs with|Some c=>w2n c<=64/\(forall k,k<=n ->kx k) /\forall v w' k,k<=n ->kr v w' k|None=>False end.
Definition third(vs:list(panSem.v 64)):option(word 64):=match vs with[_;_;panSem.Val(Word c)]=>Some c|_=>None end.
Definition fourth(vs:list(panSem.v 64)):option(word 64):=match vs with[_;_;_;panSem.Val(Word c)]=>Some c|_=>None end.
Lemma YlY6:@spec_ok F(strlit "memeq") (YlY5 YlY3 third).
Proof.
intros ps body sh D s w vs kx kr M W L Sh H.
destruct vs as[|a[|b[|[[n]|?|? ?] [|? ?]]]];try contradiction;destruct H as(Le&Hx&Hr).
assert(B:Y33(w2n n)<=YlY3)by(change YlY3 with(Y33 64);unfold Y33,Yhw3 in*;lia).
refine(Yhw9 F ps body sh D s w _ kx kr M W L Sh(conj _ _)).
- intros k K;apply Hx;exact(N.le_trans _ _ _ K B).
- intros v w' k K _;apply Hr;exact(N.le_trans _ _ _ K B).
Qed.
Definition YlY7:specs:=[(strlit "alloc",Yfg 100);(strlit "memzero",guarded fits YZu(fun _ _=>True))].
Definition YlY8:N:=Eval vm_compute in clear_fee+300.
Lemma YlY9 v:YZu[v;panSem.Val(Word(n2w 176))]=clear_fee.
Proof. vm_compute;reflexivity. Qed.
Lemma YlYA v:fits[v;panSem.Val(Word(n2w 176))].
Proof. vm_compute;reflexivity. Qed.
Lemma YlYB:@spec_ok F(strlit "node_new_branch") (Yfg YlY8).
Proof.
assert(D:FLOOKUP Yi(strlit "node_new_branch")=Some([],(Yh guestFn_node_new_branch,One)))by(vm_compute;reflexivity).
refine(body_ok F YlY7 40 _ _ _ _ _ _ D eq_refl _).
{ apply specs_cons;[exact(Qpi.YQi F)|apply specs_cons;[exact(YkQo F)|apply specs_nil]]. }
intros vs w kx kr Sh[Hx Hr];destruct vs as[|? ?];[|discriminate Sh].
unfold guestFn_node_new_branch,YlY7,Yfg,guarded,priced;open_step;walk.
all:rewrite ?YlY9 in*;unfold after in*;unfold YlY8,clear_fee in*.
all:first[apply YlYA|apply Hx;lia|apply Hr;[lia|exact I]].
Qed.
Definition YlYC:specs:=[(strlit "node_new_branch",Yfg YlY8);(strlit "node_new_leaf",Yfg YlY1)].
Lemma YlYD:@spec_ok F(strlit "_create_branch_from_two_leaves") (Yfg branch_fee).
Proof.
assert(D:exists ps,FLOOKUP Yi(strlit "_create_branch_from_two_leaves")=Some(ps,(Yh guestFn__create_branch_from_two_leaves,One)) /\ps=List.map(fun k=>(strlit k,One))["k1";"l1";"v1";"vl1";"k2";"l2";"v2";"vl2"])by(eexists;split;vm_compute;reflexivity).
destruct D as(ps&D&Eq);subst ps.
refine(body_ok F YlYC 40 _ _ _ _ _ _ D eq_refl _).
{ apply specs_cons;[exact YlYB|apply specs_cons;[|apply specs_nil]].
apply YlY4;vm_compute;reflexivity. }
intros vs w kx kr Sh[Hx Hr].
destruct vs as[|[[a1]|?|? ?] [|[[a2]|?|? ?] [|[[a3]|?|? ?] [|[[a4]|?|? ?] [|[[a5]|?|? ?] [|[[a6]|?|? ?] [|[[a7]|?|? ?] [|[[a8]|?|? ?] [|? ?]]]]]]]]];try discriminate Sh.
unfold guestFn__create_branch_from_two_leaves,YlYC,Yfg,priced;open_step;walk.
all:unfold after in*;unfold branch_fee,YlY8,YlY1 in*.
all:first[apply Hx;lia|apply Hr;[lia|exact I]].
Qed.
Lemma YlYE:FLOOKUP Yi(strlit "common_prefix_length")=Some([(strlit "a",One);(strlit "al",One);(strlit "b",One);(strlit "bl",One)],(Yh guestFn_common_prefix_length,One)).
Proof. vm_compute;reflexivity. Qed.
Lemma YlYF:@spec_ok F(strlit "common_prefix_length") (YlY5 YkPH fourth).
Proof.
intros ps body sh D s w vs kx kr M W L Sh H r t k E Nt K;rewrite YlYE in D;injection D as<- <- <-.
destruct vs as[|a[|[[al]|?|? ?] [|b[|[[bl]|?|? ?] [|? ?]]]]];try contradiction;try discriminate Sh;destruct H as(Le&Hx&Hr).
assert(Al:Ya s(strlit "al")al/\Ya s(strlit "bl")bl)by(split;unfold Ya;rewrite L;cbn[list.ZIP List.map];rewrite FLOOKUP_FUPDATE_LIST;reflexivity).
pose proof(YkPG 64 s al bl M(proj1 Al) (proj2 Al)Le r t k E Nt K)as B;change(YkPF 64)with YkPH in B.
destruct r as[[]|];try exact(Hx k B);eexists;split;[apply YEl|exact(Hr _ _ k B)].
Qed.
Definition leaf_table:specs:=[(strlit "memeq",YlY5 YlY3 third);(strlit "common_prefix_length",YlY5 YkPH fourth); (strlit "_create_branch_from_two_leaves",Yfg branch_fee);(strlit "node_new_ext",Yfg YlY2)].
Lemma YlYG:@specs_ok F leaf_table.
Proof.
apply specs_cons;[exact YlY6|apply specs_cons;[exact YlYF|apply specs_cons;[|apply specs_cons;[|apply specs_nil]]]].
- exact YlYD.
- apply YlY4;vm_compute;reflexivity.
Qed.
Definition YlYH:spec:=fun vs w kx kr=>match vs with[_;_;panSem.Val(Word n);_;_]=>w2n n<=64/\(forall k,k<=leaf_fee ->kx k) /\forall v w' k,k<=leaf_fee ->kr v w' k|_=>False end.
Lemma YlYI:@spec_ok F(strlit "_insert_into_leaf")YlYH.
Proof.
refine(body_ok F leaf_table 40 _ _ _ _ _ YlYG leaf_decl eq_refl _).
intros vs w kx kr Sh H.
destruct vs as[|[[a]|?|? ?] [|[[b]|?|? ?] [|[[n]|?|? ?] [|[[d]|?|? ?] [|[[e]|?|? ?] [|? ?]]]]]];try discriminate Sh;try contradiction;destruct H as(Le&Hx&Hr).
let e:=eval vm_compute in YkP7 in change YkP7 with e.
unfold leaf_body,guestFn__insert_into_leaf,leaf_table,YlY5,Yfg,priced,third,fourth;open_step.
walk.
all:cbn[third fourth];unfold after in*.
all:unfold leaf_fee,YlY3,YkPH,branch_fee,YlY2 in*.
all:try solve[apply Hx;lia].
all:try solve[apply Hr;lia].
all:try exact Le.
all:match goal with G:(if word_cmp asm.Equal ?x ?y then _ else _)<>_|- w2n ?x<=64=>apply YsW in G;cbn[word_cmp]in G;apply bool_decide_spec in G;rewrite G;exact Le end.
Qed.
End LeafPrice.
End Qdn6.
Module Qdn7.
Import Base Classical.
Import words alignment.
Import lemmas.
Import finite_map.
Import extra.
Import list.
Import string.
Import finite_map alist.
Import mlstring.
Import asm.
Import panLang.
Import panSem panProps.
Import SourceSemantics.
Import Ast.
Import QaR Qe7 Qaz QbZ QT QN QQ QdX QhP Qs1 QdIj.
Import IRBackCapDecoderItems Qab QdIm.
Import Q78 QrO QdZe QKT QaX Qaf QBz QJ QG QdIp Qdn6.
Open Scope N_scope.
Open Scope hol_string_scope.
Local Opaque evaluate Yi source_work.
  Section LeafReach.
Context(F:Type).
Theorem YlYJ(start:state 64 F):mapped start ->base_addr start=n2w 2701131776 ->YbY QG.entry_call start leaf_body leaf_fee.
Proof.
intros M B s r t k At Ms E Nt W.
destruct(YcEo _ _ _ leaf_body start s leaf_single_call eq_refl(proj1 M)At)as(u&args&ls&rt&Site& (_&A) & (vs&Args&Look&Tick) & ->).
destruct(YeW _ _ _ _ _ _ leaf_call_route(proj1 M)Site)as(row&Row&Path).
rest_by Path(YkOv start row M B Row)along_rest.
change(leaf_args=args)in A;subst args.
change(OPT_MMAP(eval u)[Var Local(strlit "node");Op asm.Add[Var Local(strlit "key");Var Local(strlit "level")];YkP8;Var Local(strlit "vptr");Var Local(strlit "vlen")]=Some vs)in Args.
cbn[OPT_MMAP]in Args.
destruct(eval u(Var Local(strlit "node")))as[a|];[|discriminate Args].
destruct(eval u(Op asm.Add _))as[b|];[|discriminate Args].
destruct(eval u YkP8)as[c|]eqn:Rest;[|discriminate Args].
destruct(eval u(Var Local(strlit "vptr")))as[d|];[|discriminate Args].
destruct(eval u(Var Local(strlit "vlen")))as[e|];[|discriminate Args].
injection Args as<-;destruct(YkP9 u c along_rest Rest)as(w& -> &Len).
unfold lookup_code in Look;rewrite(YJ _ _(proj1 M)_ _ Site),leaf_decl in Look;destruct(_&&_)%bool eqn:Sh in Look;[injection Look as<- <-|discriminate Look].
apply andb_true_iff in Sh as(_&Sh);apply bool_decide_spec in Sh.
lazymatch type of E with evaluate(_,?en)=_=>set(y:=en)in*end.
assert(Shapes:List.map snd YkP7=List.map shape_of[a;b;ValWord w;d;e]).
{ let e:=eval vm_compute in YkP7 in change YkP7 with e in Sh|- *.
repeat match goal with H:LIST_REL _(_::_) (_::_) |- _=>inversion H;subst;clear H end.
cbn[List.map snd];cbn in*;congruence. }
assert(In:YlYH[a;b;ValWord w;d;e] {|wm:=memory y;wg:=FLOOKUP(globals y)|} (fun j=>j<=leaf_fee) (fun _ _ j=>j<=leaf_fee)).
{ cbn[map List.map]in Shapes;unfold YlYH;split;[exact Len|split;[intros j J;exact J|intros v z j J;exact J]]. }
pose proof(YlYI F _ _ _ leaf_decl y _[a;b;ValWord w;d;e]_ _ Ms(YEl _ y)eq_refl Shapes In r t k E Nt W)as Run.
destruct r as[[]|];try exact Run;destruct Run as(z&_&Run);exact Run.
Qed.
End LeafReach.
End Qdn7.
Module Qdn8.
Import Base Classical.
Import words alignment.
Import lemmas.
Import finite_map.
Import extra.
Import list.
Import string.
Import finite_map alist.
Import mlstring.
Import asm.
Import panLang.
Import panSem panProps.
Import SourceSemantics.
Import Ast.
Import QaR Qe7 Qaz QbZ Qap QT QN QQ Qbt QdX QhP QbQ Qbf Qs1 QdIj.
Import IRBackCapDecoderItems Qab QdIm.
Import Q78 QrO QdZe QBz QJ QG QmT QdIp QdIr Qdn6 Qdn7 QrG QQ.
Open Scope N_scope.
Open Scope hol_string_scope.
Local Opaque evaluate Yi source_work.
  Theorem YlYK {F}:@Yb7 F YE(Yh guestFn_node_new_branch)YlY8.
Proof.
refine(Ypu F YlY7 40 _[]_ _ _).
{ apply specs_cons;[exact(Qpi.YQi F)|apply specs_cons;[exact(YkQo F)|apply specs_nil]]. }
intros vs w L;destruct vs as[|? ?];[|discriminate L].
unfold guestFn_node_new_branch,YlY7,Yfg,guarded,priced;open_step;walk.
all:rewrite ?YlY9 in*;unfold after in*;unfold YlY8,clear_fee in*.
all:first[apply YlYA|lia].
Qed.
Definition YlYL:=YkPP|+ (strlit "node_new_branch",YlY8).
Definition YlYM:=YaN YlYL.
Definition split_body:prog 64:=Yh guestFn__split_extension.
Definition YlYN:N:=Eval vm_compute in match normal_quote_using(fun _ _=>None)YlYM split_body with Some n=>n|None=>0 end.
Print YlYN.
Lemma split_checked:normal_quote_using(fun _ _=>None)YlYM split_body=Some YlYN.
Proof. vm_compute;reflexivity. Qed.
Lemma YlYO:exists ps,FLOOKUP Yi(strlit "node_new_branch")=Some(ps,(Yh guestFn_node_new_branch,One)).
Proof. eexists;vm_compute;reflexivity. Qed.
Lemma YlYP:exists ps,FLOOKUP Yi(strlit "_split_extension")=Some(ps,(split_body,One)).
Proof. eexists;vm_compute;reflexivity. Qed.
Definition short_rows:=YlYL|+ (strlit "_split_extension",YlYN) |+ (strlit "_insert_into_leaf",leaf_fee).
Definition YlYQ:=YaN short_rows.
Definition YlYR:=normal_quote_using(fun _ _=>None)YlYQ.
Definition last_row:=Eval vm_compute in match YlYR Ydz with Some n=>n|None=>0 end.
Print last_row.
Lemma last_row_checked:YlYR Ydz=Some last_row.
Proof. vm_compute;reflexivity. Qed.
Local Opaque YkPP YaN.
Section Row.
Context {F:Type} (start:state 64 F).
Let root:=QG.entry_call.
Hypothesis M0:mapped start.
Hypothesis B0:base_addr start=n2w 2701131776.
Theorem YlYS:YhX root start YlYM.
Proof.
unfold YlYM,YlYL;destruct YlYO as(ps&D).
exact(Y4w root start _ _ _ _ _ _(YkPT start M0 B0)D(Ydy root start _ _ YlYK)).
Qed.
Lemma YlYT p:reached_loops root start(fun _ _=>None)p.
Proof.
revert p;fix IH 1;intro p;destruct p;cbn[reached_loops];try exact I;try solve[apply IH|split;apply IH|intros ? Bad;discriminate Bad].
destruct o as[[dst[[tag[var h]]|]]|];try exact I;apply IH.
Qed.
Theorem YkVG:YbY root start split_body YlYN.
Proof. exact(YVZ root start(fun _ _=>None)YlYM YlYS split_body YlYN(YlYT _)split_checked). Qed.
Theorem YlYU:YhX root start YlYQ.
Proof.
unfold YlYQ,short_rows;destruct YlYP as(ps&D).
refine(Y4w root start _ _ _ _ _ _(Y4w root start _ _ _ _ _ _ YlYS D YkVG)leaf_decl _).
exact(YlYJ F start M0 B0).
Qed.
Theorem last_row_price:YbY root start Ydz last_row.
Proof. exact(YVZ root start(fun _ _=>None)YlYQ YlYU Ydz last_row(YlYT _)last_row_checked). Qed.
End Row.
End Qdn8.
Module Qdn9.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map alist.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import asm.
Import QmT QnQ QaM QJ QcW QU QnL QiN QN.
Import Ast.
Import QT Qa3D.
Import list.
Import QgE QaR QQ Qap Qaz.
Import finite_map.
Import QN QT QmT QiN QnQ Qa6P QcW QU Qb4 QO8 QQ QJ Qap QgE QnL Q1e QaFk QaFn QaFo Qab Qaz QaR.
Import FunctionalExtensionality.
Import QaK4 QaFv QaK1 QaK5 Qa7m QG Qbt QdK3 QdIr QdIp QaQv Qh0 QbZ Qaz.
Open Scope N_scope.
Local Opaque evaluate Yi source_work Ydz.
  Import QdlO QdlM Qdn8.
Definition capped_loop:=4+(4+last_row)+(64+1)*(triple_limit+four_limit+3)*(4+268)+64*next_row.
Section Insertion.
Context {F:Type} (start:state 64 F).
Let root:=QG.entry_call.
Hypothesis M0:mapped start.
Hypothesis B0:base_addr start=n2w 2701131776.
Lemma running_guard(s u:state 64 F):Y2E s u ->exists w,eval u YeD=Some(ValWord w) /\w<>n2w 0.
Proof.
intros(_&G);exists(n2w 1);unfold Ya in G;cbn[YeD YvF eval];rewrite G;split;[reflexivity|].
intro E;apply(f_equal w2n)in E;vm_compute in E;discriminate E.
Qed.
Definition heap_walk(s:state 64 F) :=exists I:state 64 F ->Prop,I s/\ (forall u,I u ->YlWp(YcCj u "node")) /\ forall u v,I u ->reached root start(While YeD Ydz)u ->Ya u(strlit "go") (n2w 1) ->0<clock u ->evaluate(Ydz,dec_clock u)=(None,v) ->Ya v(strlit "go") (n2w 1) ->I v.
Definition init(s:state 64 F):=set_var(strlit "go")(ValWord(n2w 1)) (set_var(strlit "slot")(ValWord(n2w 0))(set_var(strlit "result")(ValWord(n2w 0))s)).
Theorem capped_loop_work s:heap_walk s ->reached root start(While YeD Ydz)s ->mapped s ->Y2E s s ->Qb4.Ybr s(While YeD Ydz)capped_loop.
Proof.
intros(I&Seed&Under&Next)At M Run r t k E NT W.
set(extra:=fun u=>I u/\reached root start(While YeD Ydz)u/\mapped u).
assert(Row:forall u,walking s extra u ->0<clock u ->reached root start Ydz(dec_clock u) /\mapped(dec_clock u)).
{ intros u(R&_&A&Mu)Pos;destruct(running_guard s u R)as(w&G&Nz);split;[|exact Mu].
exact(reached_child _ _ _ _ _ _ A(while_body_run YeD Ydz u w G Nz ltac:(lia))). }
refine(QdlO.priced_descent s extra 64 last_row next_row _ _ _ _ s r t k _ _ E NT W).
- intros u(_&Inv&_);exact(Under u Inv).
- intros a u(R&Inv&A&Ma)Pos Rn U;split;[exact(Next a u Inv A(proj2 R)Pos Rn(proj2 U))|].
destruct(running_guard s a R)as(w&G&Nz);split.
+exact(reached_child _ _ _ _ _ _ A(while_next_run YeD Ydz a w None u G Nz ltac:(lia)Rn(or_introl eq_refl))).
+exact(YI _ _ _ _ Rn(Ma:mapped(dec_clock a))).
- intros a res u j A Pos Rn Ok J;destruct(Row a A Pos)as(Ra&Ma);exact(last_row_price start M0 B0 _ _ _ _ Ra Ma Rn Ok J).
- intros a u j A Pos Rn(U&_)J;destruct(Row a A Pos)as(Ra&Ma);refine(next_row_price start M0 B0 _ Ra Ma u j Rn _ J).
intro Off;destruct U as(_&G);unfold inactive,Ya,go_key in*;rewrite G in Off;injection Off as Off;vm_compute in Off;discriminate Off.
- split;[exact Run|split;[exact Seed|split;[exact At|exact M]]].
- destruct(YcaC start s M0 B0 At)as[Off|Rest].
+exfalso;destruct Run as(_&G);unfold inactive,Ya in*;rewrite G in Off;injection Off as Off;vm_compute in Off;discriminate Off.
+destruct(YkOs start s(proj1 M0)At)as(len&L&Small).
unfold YNM at 1 in Rest;unfold Yva in Rest;unfold Ya in L;rewrite L in Rest;cbn[ValWord]in Rest;lia.
Qed.
Lemma declared_step key sh e q s n:reached root start(Dec key sh e q)s -> (forall v,eval s e=Some v ->reached root start q(set_var key v s) ->Qb4.Ybr(set_var key v s)q n) ->Qb4.Ybr s(Dec key sh e q)((1+operand_steps e)+n).
Proof.
intros R Step;apply YaPe;intros v V Sh;apply(Step v V);refine(reached_child _ _ _ _ _ _ R(dec_run _ _ _ _ _ _ V _));symmetry;exact Sh.
Qed.
Theorem broken_loop_work s:reached root start(While YeD Ydz)s ->mapped s ->(~exists n,Ya s(strlit "node")n) ->Qb4.Ybr s(While YeD Ydz) (8+last_row).
Proof.
intros At M Bad r t k E NT W.
assert(B:k<=YE(While YeD Ydz)+(YE(While YeD Ydz)+last_row)*1).
{ eapply(Yn7 YE YeD Ydz(fun st j=>st=s/\j=1)last_row);[|split;reflexivity|exact E|exact NT|exact W].
intros st j x res u[-> ->]G NZ Pos Rn Ok;split.
- intros h H;refine(last_row_price start M0 B0(dec_clock s)_ _ _ _(M:mapped(dec_clock s))Rn Ok H).
exact(reached_child _ _ _ _ _ _ At(while_body_run YeD Ydz s x G NZ ltac:(lia))).
- destruct res as[o|];[destruct o|];try reflexivity;exfalso;first[exact(Ybvj _ _ Rn)|exact(Bad(YcCY(dec_clock s)u Rn))]. }
change(YE(While YeD Ydz))with 4 in B;lia.
Qed.
Definition capped_insertion:=3*2+(1+capped_loop+(1+1)).
Lemma insertion_shape:Yh guestFn__mpt_insert_node=Dec(strlit "result")One(panLang.Const(n2w 0)) (Dec(strlit "slot")One(panLang.Const(n2w 0)) (Dec(strlit "go")One(panLang.Const(n2w 1)) (Seq(While YeD Ydz) (panLang.Return(Var Local(strlit "result")))))).
Proof. reflexivity. Qed.
Theorem capped_insert_budget s:heap_walk(init s) ->reached root start(Yh guestFn__mpt_insert_node)s ->mapped s ->Qb4.Ybr s(Yh guestFn__mpt_insert_node)capped_insertion.
Proof.
intros Seed At M.
destruct(YbH0 start s(proj1 M0)At)as(len&K&Level&Bound).
rewrite insertion_shape in At|-*.
change capped_insertion with((1+1)+((1+1)+((1+1)+(1+capped_loop+(1+1))))).
apply(declared_step _ _ _ _ s _ At);intros x X R1;injection X as<-.
apply(declared_step _ _ _ _ _ _ R1);intros y Y R2;injection Y as<-.
apply(declared_step _ _ _ _ _ _ R2);intros z Z R3;injection Z as<-.
lazymatch type of R3 with reached _ _ _ ?st=>set(entry:=st)in*end.
assert(Loop:reached root start(While YeD Ydz)entry)by exact(reached_child _ _ _ _ _ _ R3(seq_left_run _ _ _)).
intros r t k E NT W;refine(YaIW(While YeD Ydz) (Var Local(strlit "result"))entry t r k capped_loop _ E NT W).
destruct(classical_dec(exists node,Ya s(strlit "node")node))as[[node Node]|Bad].
- refine(capped_loop_work entry Seed Loop M _).
assert(Scalars:Ybuz Ybuy entry).
{ intros key In;cbn[Ybuy List.map List.In]in In;destruct In as[<-|[<-|[<-|[<-|[<-|[]]]]]];unfold Ya,entry;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;first[exists node;exact Node|exists(n2w 0);exact Level|eexists;reflexivity]. }
assert(Link:Ybuc entry).
{ left;exists(n2w 0),node;unfold Ya,entry;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;split;[reflexivity|split;[exact Node|congruence]]. }
split;[exact(conj M(conj Link(conj Scalars(fun k _=>eq_refl))))|unfold Ya,entry;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity].
- intros o u h Eo No Ho;refine(N.le_trans _ _ _(broken_loop_work entry Loop M _ o u h Eo No Ho)_);[|unfold capped_loop;lia].
intros(n&N);apply Bad;exists n;unfold Ya in*;unfold entry in N;cbn[set_var set_locals locals]in N;rewrite !FLOOKUP_UPDATE in N;exact N.
Qed.
End Insertion.
Definition insertion_literal:=Eval vm_compute in capped_insertion.
Eval vm_compute in(insertion_literal,N.log2 insertion_literal).
Print insertion_literal.
End Qdn9.
Module QdnA.
Import QaOC QaTk.
Import Base Classical.
Import words.
Import finite_map alist.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qaf QG QN QT QU QbL QJ QaX.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QQ.
Import lemmas.
Import Qnj.
Import Parameters.
Import Qnj QaP.
Import Parameters.
Import Qnj Qar Qgb.
Import QaX QAn Qap QbL Qzz QRE Qgb QaMN QdL Qgh QaUI QaTY QbZ QaKw QaLo.
Local Opaque guestAst Yi evaluate.
Import Qac QdlR Qdn9 Qar Qaz Qap.
Theorem insert_return_price `{pair_check:DescriptorPairCheck} {F}(start s t:state 64 F)h node vp vl arr count k:mapped start ->base_addr start=n2w sourceBase ->reached QG.entry_call start Ysw s ->Ya s(strlit "m")h ->Ya s(strlit "root")node ->YKP s h ->memory s h=Word node ->YZ s ->typed_root_handle s h ->Ya s(strlit "vptr")vp ->Ya s(strlit "vlen")vl ->YmM h vp vl ->Yhc s arr h count ->w2n arr+16*count<=w2n h ->evaluate(Ysw,s)=(None,t) ->source_work YE Ysw s=Some k ->k<=YE Ysw+capped_insertion.
Proof.
intros M B At H Old Own Cell Arena Typed P0 L0 Range Descs Room E W.
destruct(Yqm _ _ _ _ _ E)as(vs&pc&ls&rt&v&z&Args&Look&Run& ->).
let p:=eval hnf in Ysw in change(source_work YE p s=Some k)in W.
rewrite YaR in W;cbn[work_layer]in W;unfold YgT in W.
rewrite Args,Look,(proj2(N.eqb_neq _ _)(YA6 _ _ _ _ _ E)),Run in W.
destruct(YaB YE pc(set_locals ls(dec_clock s)))as[j J];rewrite J in W.
assert(Visit:reached QG.entry_call start pc(set_locals ls(dec_clock s))).
{ eapply reached_child;[exact At|apply called_run with(rt:=rt);exists vs;split;[exact Args|split;[exact Look|eapply YA6;exact E]]]. }
assert(D:FLOOKUP Yi(strlit "_mpt_insert_node")=Some([(strlit "node",One);(strlit "key",One);(strlit "klen",One);(strlit "level",One);(strlit "vptr",One);(strlit "vlen",One)],(Yh guestFn__mpt_insert_node,One)))by(vm_compute;reflexivity).
destruct(buffered_typed_root s h node Own Typed Cell)as(key&len&hp&live&kinds&Pair&Pool& (Data&Live) &Buf).
change(OPT_MMAP(eval s)[Var Local(strlit "root");RField 0(Var Local(strlit "nk"));RField 1(Var Local(strlit "nk"));panLang.Const(n2w 0);Var Local(strlit "vptr");Var Local(strlit "vlen")]=Some vs)in Args.
cbn[OPT_MMAP eval]in Args;rewrite Old,Pair in Args.
rewrite P0,L0 in Args;injection Args as<-.
unfold lookup_code in Look;rewrite(YJ _ _(proj1 M)_ _ At),D in Look;destruct(_&&_)%bool eqn:Sh in Look;[injection Look as<- <- <-|discriminate Look].
lazymatch type of Run with evaluate(_,?en)=_=>set(entry:=en)in*end.
assert(N:Ya entry(strlit "node")node)by(unfold entry,Ya;cbn[set_locals locals list.ZIP list.MAP List.map];rewrite FLOOKUP_FUPDATE_LIST;reflexivity).
assert(Keys:YkE entry key len(n2w 0)vp vl)by(unfold entry,YkE,Ya;cbn[set_locals locals list.ZIP list.MAP List.map];rewrite !FLOOKUP_FUPDATE_LIST;auto).
assert(Hi:w2n hp<=2952790016).
{ destruct Arena as(hp' &fp&sp& (Hp&_) &_&Hi&_);pose proof Pool as(_&_&_&H0&_);rewrite H0 in Hp;injection Hp as<-;exact Hi. }
pose proof(YlWs start entry h hp live kinds node key len vp vl arr count M B N Pool Live Buf Keys Data Range Descs Room Hi)as Walk.
pose proof(capped_insert_budget start M B entry Walk Visit(path_mapped _ _ _ _ M Visit)_ _ _ Run ltac:(discriminate)J)as Cost.
change(Some(YE Ysw+(j+0))=Some k)in W;rewrite N.add_0_r in W;assert(Eq:YE Ysw+j=k)by congruence;rewrite<-Eq;exact(N.add_le_mono _ _ _ _(N.le_refl _)Cost).
Qed.
End QdnA.
Module QdnB.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map alist.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Parameters.
Import QN QU Qt2 QaTk Qan QaKw QaLo QY9 Qgh QaM QQ QJ Qzz QG QaTY QgE.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi.
Import QdnA Qdn9 Qar QbZ Qaz Qap.
Definition arm_fee:=YE YwZ+(YE Ysw+capped_insertion).
Theorem arm_return_price `{pair_check:DescriptorPairCheck} {F}(start s t:state 64 F)h arr n old ptr len k:mapped start ->base_addr start=n2w sourceBase ->reached QG.entry_call start YwZ s ->Ya s(strlit "m")h ->Ya s(strlit "root")old ->memory s h=Word old ->YKP s h ->typed_root_handle s h ->Ya s(strlit "vptr")ptr ->Ya s(strlit "vlen")len ->YmM h ptr len ->len<>n2w 0 ->Yhc s arr h n ->w2n arr+16*n<=w2n h ->YZ s ->evaluate(YwZ,s)=(None,t) ->source_work YE YwZ s=Some k ->k<=arm_fee.
Proof.
intros M B At H R Cell Paths Typed P L Range Nonzero V Room Arena Run W.
assert(Pos:(n2w 0<+len)%w=true).
{ apply WORD_LO;change(0<w2n len);destruct(N.eq_dec(w2n len)0)as[Eq|Ne];[exfalso;apply Nonzero;rewrite<-(n2w_w2n len),Eq;reflexivity|lia]. }
assert(Ptr:ptr<>n2w 0).
{ intro Eq;subst ptr;destruct(proj2 Range Pos)as(_&Lo&_);change(w2n YG<=0)in Lo;vm_compute in Lo;lia. }
let g:=eval hnf in YwZ in lazymatch g with If ?guard _ _=>change(evaluate(If guard YyU Ysw,s)=(None,t))in Run;assert(G:eval s guard=Some(ValWord(n2w 0)))end.
{ cbn[eval extra.OPT_MMAP asm.word_cmp];rewrite P,L;cbn[ValWord];assert(X:bool_decide(ptr=n2w 0)=false)by(destruct(bool_decide(ptr=n2w 0))eqn:Q;[apply bool_decide_spec in Q;contradiction|reflexivity]);assert(Y:bool_decide(len=n2w 0)=false)by(destruct(bool_decide(len=n2w 0))eqn:Q;[apply bool_decide_spec in Q;contradiction|reflexivity]);rewrite X,Y;reflexivity. }
pose proof(reached_child _ _ _ _ _ _ At(branch_run _ _ _ s _ G))as Visit;rewrite(Ym8 _ _ _ _ G)in Run.
rewrite YaR in W.
let g:=eval hnf in YwZ in lazymatch g with If ?guard _ _=>change(work_layer YE(source_work YE) (If guard YyU Ysw)s=Some k)in W end.
cbn[work_layer]in W;rewrite G in W;rewrite<-?YaR in W.
destruct(YaB YE Ysw s)as[j J].
pose proof(insert_return_price start s t h old ptr len arr n j M B Visit H R Paths Cell Arena Typed P L Range V Room Run J)as Cost.
change(YiK(YE YwZ) (source_work YE Ysw s)=Some k)in W;rewrite J in W;change(Some(YE YwZ+j)=Some k)in W.
assert(Eq:YE YwZ+j=k)by congruence;rewrite<-Eq;exact(N.add_le_mono _ _ _ _(N.le_refl _)Cost).
Qed.
End QdnB.
Module QdnC.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map alist.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Parameters.
Import QN QaD QU Qt2 QaTk QaLo QY9 Qgh QaTZ QbH QaM QQ QaUe Qaf QuF QJ Qa1 Qzz QaTr QaTs QHO QEu QG QaTY.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi.
Import Qdn9 Qar QbZ Qaz Qap QdnB.
Definition setter_internal_bound `{pair_check:DescriptorPairCheck} {F}(start:state 64 F):=forall s t h arr n ptr len ret,reached QG.entry_call start setter_body s ->Ya s(strlit "m")h ->typed_root_handle s h ->Ya s(strlit "vptr")ptr ->Ya s(strlit "vlen")len ->(YmM h ptr len/\len<>n2w 0) ->Yhc s arr h n ->w2n arr+16*n<=w2n h -> (exists out key,FLOOKUP(globals s)(strlit "mpt_hash_scratch")=Some(ValWord out) /\FLOOKUP(globals s)(strlit "mpt_key_scratch")=Some(ValWord key) /\w2n out+40<=w2n key/\w2n key+16<=w2n arr) ->evaluate(setter_body,s)=(Some(panSem.Return ret),t) ->exists en old before,child_run setter_body s YP7 en/\ eval en YcFt=Some(ValWord old) /\ let row:=set_var(strlit "root")(ValWord old)en in evaluate(YwZ,row)=(None,before) /\ forall j,source_work YE YwZ row=Some j ->j<=arm_fee.
Theorem setter_internal_price `{pair_check:DescriptorPairCheck} {F}(start:state 64 F):mapped start ->base_addr start=n2w sourceBase ->(forall st,reached QG.entry_call start YwZ st ->YZ st) ->setter_internal_bound start.
Proof.
intros M B Arena s t h arr n ptr len ret At H Typed Ptr Len(Valid&Nz)V Size(out&dst&O&D&OL&DL)E.
pose proof(structural_typed_handle s h Typed)as Own.
destruct(YcIP _ _ _ _ _ _ _ _ E)as(en&last&Edge&Tail& ->).
pose proof(YcKG start s en h M B At H Own Edge)as(Hm&Data).
pose proof(YcgG start s setter_body M B eq_refl At out O)as Sponge.
assert(WS:YgK out<=w2n arr)by(unfold YgK;apply N.max_lub;lia).
destruct(tracked_setter_binding_fields start s en h arr n out M B At H Typed V O WS Size Edge)as(Fields&Ven).
assert(Args:Ya en(strlit "vptr")ptr/\Ya en(strlit "vlen")len).
{ destruct(Yl0 _ _ _ _ _ _ _ _ _ _ setter_binding_path(YJ _ _(proj1 M)_ _ At)Edge)as(pc&ls&rt&val&z&_&_& ->).
unfold Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;auto. }
pose proof(reached_child _ _ _ _ _ _ At Edge)as RootSite.
destruct(returned_decl _ _ _ _ _ _ _ Tail)as(v&end_&Read&Rest& ->).
destruct(YC9 _ _ _ _ _ _ _ _ _ RootSite Tail)as(v2&z&Read2&_&Parent&_).
rewrite Read in Read2;injection Read2 as<-.
destruct(YcFu en v Read)as(handle&old&Handle&Cell& ->).
unfold Ya in Handle;rewrite Hm in Handle;injection Handle as<-.
lazymatch type of Rest with evaluate(Seq ?p ?q,?st)=_=>destruct(YaE p q st end_ ret eq_refl Rest)as(before&Step&Store)end.
pose proof(reached_child _ _ _ _ _ _ Parent(seq_left_run _ _ _))as Site.
assert(Data':YKP(set_var(strlit "root")(ValWord old)en)h).
{ destruct Data as(hpv&o0&d0&root&sec&live&kinds&key&sz&Graph&Pair&More).
exists hpv,o0,d0,root,sec,live,kinds,key,sz;split;[exact Graph|split;[|exact More]].
cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact Pair. }
assert(HH:Ya(set_var(strlit "root")(ValWord old)en)(strlit "m")h)by(unfold Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact Hm).
assert(RR:Ya(set_var(strlit "root")(ValWord old)en)(strlit "root")old)by reflexivity.
destruct Args as(PtrE&LenE).
set(row:=set_var(strlit "root")(ValWord old)en)in*.
assert(Args':Ya row(strlit "vptr")ptr/\Ya row(strlit "vlen")len)by(unfold row,Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;auto).
exists en,old,before;split;[exact Edge|split;[exact Read|split;[exact Step|]]].
intros j J;exact(arm_return_price start row before h arr n old ptr len j M B Site HH RR Cell Data' (join_indexed_root_fields row h(YcKF row h Data')Fields) (proj1 Args') (proj2 Args')Valid Nz Ven Size(Arena row Site)Step J).
Qed.
End QdnC.
Module QdnD.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map alist.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Parameters.
Import QN QU Qt2 QaTk QY9 Qgh QbH QaM QQ Qaf QuF QJ Qzz QHO QG QaTY.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi.
Import Qdn9 QbZ Qaz Qap QdnB Qak QbR QT QdnC QXf Qac.
Definition nibble_body:=Yh guestFn_mpt_nibble_key.
Definition setter_fee(a:N):=YE setter_body+(a+(YE YP7+(1+(arm_fee+32)))).
Lemma root_work {F}(en before:state 64 F)old k:eval en YcFt=Some(ValWord old) ->let row:=set_var(strlit "root")(ValWord old)en in evaluate(YwZ,row)=(None,before) -> (forall j,source_work YE YwZ row=Some j ->j<=arm_fee) ->source_work YE YP7 en=Some k ->k<=YE YP7+(1+(arm_fee+32)).
Proof.
intros Read row Step Price W.
change(source_work YE(Dec(strlit "root")One YcFt(Seq YwZ YcIL))en=Some k)in W.
rewrite YaR in W;cbn[work_layer]in W;rewrite Read in W.
lazymatch type of W with context[bool_decide ?P]=>assert(D:bool_decide P=true)by(apply bool_decide_spec;reflexivity);rewrite D in W end.
change(YiK(YE YP7)(work_layer YE(source_work YE)(Seq YwZ YcIL)row)=Some k)in W.
cbn[work_layer]in W;rewrite Step in W;rewrite<-?YaR in W.
destruct(YaB YE YwZ row)as[j J].
destruct(YaB YE YcIL before)as[b B].
rewrite J,B in W.
assert(Bd:b<=32).
{ let p:=eval hnf in YcIL in change(source_work YE p before=Some b)in B.
rewrite YaR in B;cbn[work_layer]in B.
lazymatch type of B with context[evaluate(?p,?st)]=>destruct(evaluate(p,st))as[[r|]u]end;cbn[work_layer YiK YnW Yyj option_map]in B;injection B as<-;vm_compute;discriminate. }
change(Some(YE YP7+(1+(j+b)))=Some k)in W.
assert(Eq:YE YP7+(1+(j+b))=k)by congruence.
rewrite<-Eq;specialize(Price j J);lia.
Qed.
Definition setter_returns_at `{pair_check:DescriptorPairCheck} {F}(start:state 64 F)(a:N):=forall s t h arr n ptr len ret k,reached QG.entry_call start setter_body s ->Ya s(strlit "m")h ->typed_root_handle s h ->Ya s(strlit "vptr")ptr ->Ya s(strlit "vlen")len ->(YmM h ptr len/\len<>n2w 0) ->Yhc s arr h n ->w2n arr+16*n<=w2n h -> (exists out key,FLOOKUP(globals s)(strlit "mpt_hash_scratch")=Some(ValWord out) /\FLOOKUP(globals s)(strlit "mpt_key_scratch")=Some(ValWord key) /\w2n out+40<=w2n key/\w2n key+16<=w2n arr) ->evaluate(setter_body,s)=(Some(panSem.Return ret),t) ->source_work YE setter_body s=Some k ->k<=setter_fee a.
Lemma price_setter `{pair_check:DescriptorPairCheck} {F}(start:state 64 F)a:mapped start ->setter_internal_bound start ->YbY QG.entry_call start nibble_body a ->setter_returns_at start a.
Proof.
intros M Bound Nib s t h arr n ptr len ret k At H T P L V Descs Room WS E W.
destruct(Bound s t h arr n ptr len ret At H T P L V Descs Room WS E)as(en&old&before&Edge&Read&Step&Price).
destruct(Yl0 _ _ _ _ _ _ _ _ _ _ setter_binding_path(YJ _ _(proj1 M)_ _ At)Edge)as(pc&ls&rt&val&z&Entry&Run& ->).
pose proof(reached_child _ _ _ _ _ _ At(bound_run _ _ _ _ _ _ _ _ _ Entry))as Visit.
destruct Entry as(vs&Args&Look&Clock).
let p:=eval hnf in setter_body in change(source_work YE p s=Some k)in W.
rewrite YaR in W;cbn[work_layer]in W;unfold YgT in W.
rewrite Args,Look,(proj2(N.eqb_neq _ _)Clock),Run in W.
assert(D:FLOOKUP Yi(strlit "mpt_nibble_key")=Some([(strlit "m",One);(strlit "key",One);(strlit "klen",One)],(nibble_body,Comb[One;One])))by(vm_compute;reflexivity).
pose proof(Yak _ _ _ _ _ _ _ _ _(YJ _ _(proj1 M)_ _ At)D Look)as ->.
lazymatch type of Run with evaluate(_,?u)=_=>set(y:=u)in*end.
destruct(YaB YE nibble_body y)as[j J].
pose proof(Nib y _ _ j Visit(path_mapped _ _ _ _ M Visit)Run ltac:(discriminate)J)as Cost.
rewrite J in W.
set(mid:=set_var(strlit "nk")val(set_locals(locals s)z))in*.
destruct(YaB YE YP7 mid)as[b B].
pose proof(root_work mid before old b Read Step Price B)as BoundB.
destruct(_&&_)%bool in W.
- change(YiK(YE setter_body)(YnW(Some j)(source_work YE YP7 mid))=Some k)in W.
rewrite B in W;change(Some(YE setter_body+(j+b))=Some k)in W.
assert(Eq:YE setter_body+(j+b)=k)by congruence;rewrite<-Eq;unfold setter_fee;lia.
- change(Some(YE setter_body+(j+0))=Some k)in W.
assert(Eq:YE setter_body+(j+0)=k)by congruence;rewrite<-Eq;unfold setter_fee;lia.
Qed.
End QdnD.
Module QdnE.
Import QaTk.
Import Base Classical.
Import words.
Import finite_map alist.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qaf QG QN QT QU QbL QJ QaX QbH.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QaZ QQ.
Import lemmas.
Import Qnj.
Import Parameters.
Import Qnj Qt2 QaP.
Import Parameters.
Import Qnj Qgb.
Import QaX QAn Qap QbL Qt2 Qw7 QaKr QaOb Qah QG Qaw QaKi.
Import SourceSemantics.
Local Opaque guestAst Yi evaluate.
Import Qdm QaA Qa6Q Qak QaOZ QaKt QaZ.
Local Opaque guestAst Yi evaluate.
Import QaOo.
Import QaTl QaTn QaTZ QaTY Qfm QaOk QaUe.
Local Opaque guestAst.
Import QdnD QbZ Qaz.
Definition row_tail:=match Yhm with DecCall _ _ _ _ p=>p|_=>panLang.Skip end.
Definition priced_rows {F}(start:state 64 F) (a:N):=forall row t h arr n i,reached QG.entry_call start Yhm row ->Ya row(strlit "m")h ->typed_root_handle row h ->Ya row(strlit "slice_arr")arr ->Ya row(strlit "n")(n2w n) ->Ya row(strlit "i")(n2w i) ->i<n ->n<=2^32 ->w2n arr+16*n<=w2n h ->Yol row arr h n -> (exists key,FLOOKUP(globals row)(strlit "mpt_key_scratch")=Some(ValWord key) /\w2n key+16<=w2n arr) ->evaluate(Yhm,row)=(None,t) ->exists st done_,child_run Yhm row row_tail st/\evaluate(indexed_set_call,st)=(None,done_) /\ forall j,source_work YE indexed_set_call st=Some j ->j<=YE indexed_set_call+setter_fee a.
Theorem priced_rows_via_setter input ctxt s0 k a:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in @setter_returns_at YcgA _ start a ->priced_rows start a.
Proof.
intros D start Effect row t h arr n i Seen Hr Typed Ar Count Ix LT Bound Room Values(key&Key&Safe)Run.
pose proof(structural_typed_handle row h Typed)as Graph.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YQ guestAst _ s0 D)]).
pose proof(Yac _ _ _ D)as Base.
destruct(YcIE _ _ _ _ _ _ _ Run)as(st&last&Bind&Tail& ->).
destruct(Ya2 _ _ _ _ Tail)as(done_&Step&Inc).
assert(Path:follows_route[binding_tail;seq_first]Yhm row indexed_set_call st).
{ do 2 eexists;split;[reflexivity|split;[exact Bind|]];do 2 eexists;split;[reflexivity|split;[apply seq_left_run|split;reflexivity]]. }
pose proof(YcHm _ _ _ _ _ _ _ Seen Path)as At.
destruct(YcWF start row st h(n2w i)M Base Seen Hr Ix Graph Path)as(H&Owned).
destruct(YbM _ _ _ _ _ Step Logic.I)as(vs&pc&ls&rt&v&mid&Args&Look&Call&_&EndState).
pose proof(YJ _ _(proj1 M)_ _ At)as C.
pose proof(Yak _ _ _ _ _ _ _ _ _ C Yb26 Look)as ->.
assert(Enter:QJ.entry_call st(strlit "mpt_set")YcI8 setter_body ls rt)by(exists vs;split;[exact Args|split;[exact Look|eapply YkA;exact Step]]).
assert(Visit:reached QG.entry_call start setter_body(set_locals ls(dec_clock st)))by(eapply reached_child;[exact At|eapply called_run;exact Enter]).
assert(ArgLocal:forall k,k<>strlit "klen" ->FLOOKUP(locals st)k=FLOOKUP(locals row)k).
{ destruct Path as(b&en& [= <-] &Bind0&b2&en2& [= <-] &Edge&_& <-);inversion Edge;subst.
destruct(Yl0 _ _ _ _ _ _ _ _ _ _ index_encoder_path(YJ _ _(proj1 M)_ _ Seen)Bind0)as(pc0&ls0&rt0&val&z&_&_& ->).
intros name N;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide _);congruence. }
assert(Ast:Ya st(strlit "slice_arr")arr)by(unfold Ya;rewrite ArgLocal by discriminate;exact Ar).
assert(Ist:Ya st(strlit "i")(n2w i))by(unfold Ya;rewrite ArgLocal by discriminate;exact Ix).
destruct(indexed_row_descriptor_frame row st h arr key(n2w i)n(YJ _ _(proj1 M)_ _ Seen)Ix Key Safe Room Values Typed Path)as(Fst&Vst&Gl).
destruct(YcWW start row Yhm M Base eq_refl Seen)as(out&dst&Hash&Dst&Range);rewrite Key in Dst;injection Dst as<-.
assert(Ord:exists out key,FLOOKUP(globals st)(strlit "mpt_hash_scratch")=Some(ValWord out) /\FLOOKUP(globals st)(strlit "mpt_key_scratch")=Some(ValWord key) /\w2n out+40<=w2n key/\w2n key+16<=w2n arr)by(exists out,key;rewrite Gl;auto).
destruct(YcgD st arr h n i ls rt C Ast Ist Vst LT Enter)as(ptr&len&Ptr&Len&Good).
pose proof(YcWH st h(strlit "m")_ _ _ _ ls rt C H Enter)as Hin.
exists st,done_;split;[exact Bind|split;[exact Step|]].
intros j W;let p:=eval hnf in indexed_set_call in change(source_work YE p st=Some j)in W.
rewrite YaR in W;cbn[work_layer]in W;unfold YgT in W.
rewrite Args,Look,(proj2(N.eqb_neq _ _)(YkA _ _ _ _ Step)),Call in W.
destruct(YaB YE setter_body(set_locals ls(dec_clock st)))as[b B].
pose proof(Effect(set_locals ls(dec_clock st))mid h arr n ptr len v b Visit Hin(join_indexed_root_fields st h Owned Fst)Ptr Len Good Vst Room Ord Call B)as Cost.
change(YiK(YE indexed_set_call)(YnW(source_work YE setter_body(set_locals ls(dec_clock st)))(Some 0))=Some j)in W.
rewrite B in W;change(Some(YE indexed_set_call+(b+0))=Some j)in W;rewrite N.add_0_r in W.
assert(Eq:YE indexed_set_call+b=j)by congruence;rewrite<-Eq;exact(N.add_le_mono _ _ _ _(N.le_refl _)Cost).
Qed.
End QdnE.
Module QdnF.
Import QaTk.
Import Base Classical.
Import words.
Import finite_map alist.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qaf QG QN QT QU QbL QJ QaX QbH.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QQ.
Import lemmas.
Import Qnj.
Import Parameters.
Import Qnj QaP.
Import Parameters.
Import Qnj Qgb.
Import QaX QAn Qap QbL Qw7 QEs QaKr QG.
Import SourceSemantics.
Local Opaque guestAst Yi evaluate.
Import Qak.
Local Opaque guestAst Yi evaluate.
Import QaOo.
Import QaKn.
Local Opaque guestAst.
Import QdnD QbZ Qaz QdnE QdlY QaJA QEs Qddq QdlJ QcW.
Definition row_fee a:=YE Yhm+(YcA0+(1+((YE indexed_set_call+setter_fee a)+10))).
Lemma continuing_cost {F} (start:state 64 F)a:mapped start ->base_addr start=n2w sourceBase ->priced_rows start a ->YlWt QG.entry_call start(row_fee a).
Proof.
intros M Base Prices s u v j At Map Arena(h&arr&n&H&Tree&Arr&Nn&Small&Space&Values&Order)G Nz Tick B W.
assert(Seen:reached QG.entry_call start Yhm(dec_clock s))by(eapply reached_child;[exact At|eapply while_body_run;eassumption||lia]).
destruct(lower_true s(strlit "i") (Var Local(strlit "n"))v G Nz)as(i&upper&I&U&Lt).
change(Ya s(strlit "n")upper)in U;unfold Ya in U;rewrite Nn in U;injection U as<-.
change(2^32)with 4294967296 in Small.
rewrite w2n_n2w,N.mod_small in Lt by(change(dimword 64)with 18446744073709551616;lia).
assert(Iw:Ya s(strlit "i")(n2w(w2n i)))by(now rewrite n2w_w2n).
destruct(YcI0 start(dec_clock s)Yhm M Base eq_refl Seen)as(key&K&Kr&_).
destruct(Prices(dec_clock s)u h arr n(w2n i)Seen H Tree Arr Nn Iw Lt Small Space Values(ex_intro _ key(conj Kr(Order ltac:(lia)key K)))B)as(st&done_&Bind&Step&Pay).
destruct(Yl0 _ _ _ _ _ _ _ _ _ _ index_encoder_path(YJ _ _(proj1 M)_ _ Seen)Bind)as(pc&ls&rt&val&z& (vs&Args&Look&Clock) &Run& ->).
let p:=eval hnf in Yhm in change(source_work YE p(dec_clock s)=Some j)in W.
rewrite YaR in W;cbn[work_layer]in W;unfold YgT in W.
rewrite Args,Look,(proj2(N.eqb_neq _ _)Clock),Run in W.
assert(D:FLOOKUP Yi(strlit "rlp_encode_word")=Some([(strlit "dst",One);(strlit "w",One)],(YZe,One)))by(vm_compute;reflexivity).
pose proof(Yak _ _ _ _ _ _ _ _ _(YJ _ _(proj1 M)_ _ Seen)D Look)as ->.
lazymatch type of Run with evaluate(_,?y)=_=>destruct(YaB YE YZe y)as[x X];pose proof(YcA1 y _ _ x Map Run ltac:(discriminate)X)as Cost end.
rewrite X in W.
lazymatch type of Step with evaluate(_,?ms)=_=>set(mid:=ms)in*end.
destruct(YaB YE indexed_set_call mid)as[b P];specialize(Pay b P).
unfold row_fee;destruct(_&&_)%bool in W.
- change(YiK(YE Yhm)(YnW(Some x)(source_work YE row_tail mid))=Some j)in W.
let p:=eval hnf in row_tail in change(YiK(YE Yhm)(YnW(Some x)(source_work YE p mid))=Some j)in W.
rewrite YaR in W;cbn[work_layer]in W.
let p:=eval hnf in indexed_set_call in change(evaluate(p,mid)=(None,done_))in Step;change(source_work YE p mid=Some b)in P.
rewrite Step in W;rewrite YaR in P;cbn[work_layer]in P;rewrite P in W.
change(Some(YE Yhm+(x+(1+(b+4))))=Some j)in W.
assert(Eq:YE Yhm+(x+(1+(b+4)))=j)by congruence;rewrite<-Eq;lia.
- change(Some(YE Yhm+(x+0))=Some j)in W.
assert(Eq:YE Yhm+(x+0)=j)by congruence;rewrite<-Eq;lia.
Qed.
End QdnF.
Module QdnG.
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
Import QT Qbf Qap QN QbR QbZ.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import extra.
Import SourceSemantics Parameters.
Import list.
Import QJ Qw7 QuK QxZ Qahf Qar Qddq QdlY.
Section VariableRoom.
Let limit:N:=10485760.
Definition ridge_extra row last(g:exp 64)(body:prog 64):=Some(last+(YE(While g body)+row)*(1+limit)).
Definition ridge_work(update digest cheap:N):=(127+4*(1+limit))+(1+limit)*cheap+(340+update)+digest.
Lemma ridge_reflects update digest cheap:normal_quote_using(ridge_extra cheap(340+update))(Y2P update digest)(Yh guestFn_build_mpt_indexed)=Some(ridge_work update digest cheap).
Proof.
unfold Yh;cbn[guestFn_build_mpt_indexed body normal_quote_using].
reduce_sized_trie_calls update digest;cbn[ridge_extra YiK YnW Yyj option_map].
f_equal;repeat match goal with|-context[YE ?p]=>let n:=eval vm_compute in(YE p)in change(YE p)with n end;unfold ridge_work;nia.
Qed.
Lemma ridge_loop {F} root(start:state 64 F)b last:YlWt root start b -> (forall s,reached root start ridge s->YZ s/\YdY4 start s)->YbY root start Yhm last ->reached_loops root start(ridge_extra b last)(Yh guestFn_build_mpt_indexed).
Proof.
intros Cheap Lim Row;unfold Yh;cbn[guestFn_build_mpt_indexed body reached_loops];split;[|repeat split].
intros extra H;unfold ridge_extra in H;injection H as<-;rewrite N.add_assoc,(N.add_comm _ last);exact(ridge_return_budget root start b last Cheap Lim Row).
Qed.
Local Opaque Yhm Y2P ridge_extra YanR guestFn_build_mpt_indexed.
Theorem ridge_trie_budget {F} root(start:state 64 F)update digest cheap:YlWt root start cheap -> (forall s,reached root start ridge s->YZ s/\YdY4 start s)->YbY root start(Yh guestFn_mpt_set)update ->YbY root start(Yh guestFn_mpt_root)digest ->YbY root start(Yh guestFn_build_mpt_indexed)(ridge_work update digest cheap).
Proof.
intros Cheap Lim U R;pose proof(YcA2 _ _ _ _ U R)as Env.
apply(YVZ root start(ridge_extra cheap(340+update))(Y2P update digest)Env); [apply ridge_loop;[exact Cheap|exact Lim|];exact(YMX root start _ _ Env Yhm _(YSD _) (YcA5 update digest))|exact(ridge_reflects update digest cheap)].
Qed.
End VariableRoom.
End QdnG.
Module QdnH.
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
Import QaR Qe7 Qaz QbZ QT QN QdX Qs1 QBz QBT QdJ7 QjJ Qqo QdIm QbY QJ Qi2 QcK QcL Qgf QdPe QdK9 QxZ.
Open Scope N_scope.
Open Scope hol_string_scope.
Local Opaque evaluate Yi source_work.
  Import Qaw QcE Qb7 Qdk QdlL Qdlc QdnC Qdld QdnD QaTk.
  Definition nibble_price:N:=Eval vm_compute in Qdle.key_fee.
Theorem nibble_budget:Yjy(Yh guestFn_mpt_nibble_key)nibble_price.
Proof.
refine(Ybk _ _ _ Ycw).
intros input ctxt s0 k Facts;unfold YeT in Facts;cbv zeta in Facts;destruct Facts as(M&_&_).
exact(Qdlj.YlX8 _ M).
Qed.
Definition indexed_fee:=Eval vm_compute in setter_fee nibble_price.
Print indexed_fee.
Theorem covered_setter_returns:covered_starts(fun _ _ s0 k=> @setter_returns_at YcgA _(set_clock k s0)nibble_price).
Proof.
refine(Ybk _ _ _(Yad _ _(Yad _ _ Ygd Ycw)nibble_budget)).
intros input ctxt s0 k((D&Facts)&Nib).
unfold start_setup in D;unfold YeT in Facts;cbv zeta in Facts;destruct Facts as(M&Sites&_).
pose proof(Yac _ _ _ D)as B.
destruct(Yf6(set_clock k s0)M B(Yf7 _(proj1 M)Sites))as(Un&P).
refine(price_setter _ _ M(setter_internal_price _ M B _)Nib).
intros st At;exact(YlWu _ _ 0 M B Un P(N.le_0_l _)At).
Qed.
End QdnH.
Module QdnI.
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
Import QaR Qe7 Qaz QbZ Qap QT QN Qbt QdX QhP Qs1 QBz QBT QDJ QEB QdJ8 QdJ7.
Import Qpi QdIj IRBackCapDecoderItems QdIl QdJM.
Open Scope N_scope.
Open Scope hol_string_scope.
Local Opaque evaluate Yi guestAst source_work.
Import QdJN.
  Local Opaque item_cost.
Lemma scalar_item_decl:Yki(strlit "hdr_uint_field") [(strlit "arr",One);(strlit "i",One);(strlit "maxb",One)] (Yh guestFn_hdr_uint_field) (Comb[One;One]).
Proof. look_up. Qed.
Theorem scalar_item_ok F:@spec_ok F(strlit "hdr_uint_field") (scalar_field(item_cost+3000)2500).
Proof.
apply(body_ok F item_specs 60 _ _ _ _ _(item_specs_ok F)scalar_item_decl eq_refl);intros vs w kx kr Sh(Hx&Hr).
destruct vs as[|[[a]|?|? ?] [|[[i]|?|? ?] [|[[c]|?|? ?] [|? ?]]]];try discriminate Sh;clear Sh.
unfold guestFn_hdr_uint_field,item_specs;cbn[Yh body].
iwalk;kinds;unfold after in*;first[apply Hx;lia|apply Hr;[lia|split;assumption]].
Qed.
Definition scalar_specs:specs:=[(strlit "hdr_uint_field",scalar_field(item_cost+3000)2500);(strlit "u256_from_be",priced YRK(fun _ _=>True))].
Lemma scalar_specs_ok F:@specs_ok F scalar_specs.
Proof. apply specs_cons;[apply scalar_item_ok|apply specs_cons;[apply Yhx2|apply specs_nil]]. Qed.
Theorem wide_work F:@Yb7 F YE(Yh guestFn_hdr_u256_field)field_cost.
Proof.
refine(Ypu F scalar_specs 60 _(List.map strlit["arr";"i";"maxb"])_(scalar_specs_ok F)_).
intros vs w L;destruct vs as[|a0[|i0[|c0[|? ?]]]];try discriminate L;clear L.
set(kx:=fun k:N=>k<=field_cost).
assert(Hx:forall k,k<=field_cost ->kx k)by(intros z H;exact H).
change(fun(_:env) (_:world) (k:N)=>k<=field_cost)with(fun(_:env) (_:world)=>kx).
change(fun(_:panSem.v 64) (_:world) (k:N)=>k<=field_cost)with(fun(_:panSem.v 64) (_:world)=>kx).
clearbody kx.
destruct a0 as[[a]|?|? ?];destruct i0 as[[i]|?|? ?];destruct c0 as[[c]|?|? ?].
all:unfold guestFn_hdr_u256_field,scalar_specs;cbn[Yh body].
all:repeat first[progress iwalk|progress unfold scalar_field,priced].
all:try match goal with H:(if word_cmp Lower(n2w 32) ?n then _ else _)=n2w 0|- _=>apply Yyi in H;cbn[word_cmp]in H;rewrite Ypa in H;apply N.ltb_ge in H;change(w2n(n2w 32:word 64))with 32 in H end.
all:cbn[YRK]in*;unfold after,field_cost in*;apply Hx;lia.
Qed.
Theorem word_work F:@Yb7 F YE(Yh guestFn_hdr_word_field)field_cost.
Proof.
refine(Ypu F scalar_specs 60 _(List.map strlit["arr";"i"])_(scalar_specs_ok F)_).
intros vs w L;destruct vs as[|a0[|i0[|? ?]]];try discriminate L;clear L.
set(kx:=fun k:N=>k<=field_cost).
assert(Hx:forall k,k<=field_cost ->kx k)by(intros z H;exact H).
change(fun(_:env) (_:world) (k:N)=>k<=field_cost)with(fun(_:env) (_:world)=>kx).
change(fun(_:panSem.v 64) (_:world) (k:N)=>k<=field_cost)with(fun(_:panSem.v 64) (_:world)=>kx).
clearbody kx.
destruct a0 as[[a]|?|? ?];destruct i0 as[[i]|?|? ?].
all:unfold guestFn_hdr_word_field,scalar_specs;cbn[Yh body].
all:repeat first[progress iwalk|progress unfold scalar_field];try solve[unfold after,field_cost in*;apply Hx;lia].
all:match goal with H:(if word_cmp Lower(n2w 8) ?n then _ else _)=n2w 0|- _=>apply Yyi in H;cbn[word_cmp]in H;rewrite Ypa in H;apply N.ltb_ge in H;change(w2n(n2w 8:word 64))with 8 in H;rewrite<-(n2w_w2n n);set(len8:=w2n n)in*;clearbody len8;rename H into M8 end.
all:match goal with|- goes _ _(While _ _) ?l _ _ _ _ _ _=>apply(YeY(up_with l(strlit "j") (strlit "v")len8 60 4000))end; [exists 0;eexists;split;[lia|split;[reflexivity|unfold after in*;lia]]|].
all:intros l' u b(j&x&Lj& -> &Pay);apply kept_turn;[let z:=fresh in set(z:=pcost _);vm_compute in z;subst z;unfold after,field_cost in*;apply Hx;lia|reduce;split;intro G]; [apply more_up in G;[|unfold wrap;lia|unfold wrap;lia]|];lwalk;try solve[unfold after,field_cost in*;apply Hx;lia].
all:exists(j+1);eexists;split;[lia|split;[rewrite(plus_one j);reflexivity|unfold after in*;lia]].
Qed.
End QdnI.
Module QdnJ.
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
Import QaR Qe7 QU Qaz QbZ Qap QT QN QQ Qbt QdX Qs1 QBz QBT QDJ QEB QdJ8 QdIm QbQ QJ Qi2 QrO QaHR QaHQ Qbe QaHN QaO QaHT QaHS QaHU QaHO QxN Qmv QaHG Qb4 Qbf Qpn.
Open Scope N_scope.
Open Scope hol_string_scope.
Local Opaque evaluate Yi guestAst source_work.
  Import QdJe QdJM QdnI.
Lemma YlYV:Yki(strlit "hdr_word_field") [(strlit "arr",One);(strlit "i",One)] (Yh guestFn_hdr_word_field)One.
Proof. look_up. Qed.
Lemma YlYW:Yki(strlit "hdr_u256_field") [(strlit "arr",One);(strlit "i",One);(strlit "maxb",One)] (Yh guestFn_hdr_u256_field)quad.
Proof. look_up. Qed.
Definition YlYX:=YkOH(header_table|+ (strlit "hdr_word_field",field_cost) |+ (strlit "hdr_u256_field",field_cost)) (strlit "decode_header").
Lemma YlYY F:@Yds F(YaN YlYX).
Proof.
unfold YlYX;apply YkOJ.
exact(Ylu _ _ _ _ _ _(Ylu _ _ _ _ _ _(YkYj F)YlYV(word_work F))YlYW(wide_work F)).
Qed.
Definition step_price:N:=Eval vm_compute in match Ydp(YaN YlYX)Yc2F with Some n=>n|None=>0 end.
Print step_price.
Lemma YlYZ F:@Yb7 F YE Yc2F step_price.
Proof. refine(Yeg _(YlYY F)_ _ _);vm_compute;reflexivity. Qed.
Definition parse_grade:N:=(1+operand_steps(panLang.Const(n2w 0):exp 64))+(1+(Yc2h Yc2F step_price 256+YkYl)).
Lemma parse_work {F}(s:state 64 F)n:mapped s ->Ya s(strlit "n")(n2w n) ->n<=256 ->Qb4.Ybr s Yc2C parse_grade.
Proof.
intros M N Cap;rewrite(proj1 header_passes);intros r t k E Nt W.
eapply Ypt;[|exact E|exact Nt|exact W];intros v V;injection V as<-.
set(en:=set_var(strlit "i")(ValWord(n2w 0))s).
assert(Nen:Ya en(strlit "n")(n2w n))by(apply Yat;[discriminate|exact N]).
intros z0 out0 j0 Run0 Good0 Work0;refine(YxV Yc2E Yc2Y en _ _ _ _ out0 z0 j0 Run0 Good0 Work0).
- intros out z j Run Good Work;rewrite Yc2V in Run,Work;destruct header_step_counters as(Inc&Stay&_).
eapply N.le_trans;[exact(Yc2i _ _ Inc Stay(YlYZ F)en z 0 n out j M(YaT _ _ _)Nen ltac:(lia)Cap Run Good Work)|].
unfold Yc2h;apply N.add_le_mono_l,N.mul_le_mono_l;lia.
- intros z Pass;apply(YkYm z n(YI _ en _ _ Pass M));[|exact Cap].
unfold Ya;rewrite(QaO.Ybf(strlit "n")Yc2E eq_refl _ _ _ Pass Logic.I);exact Nen.
Qed.
Definition headers_grade:N:=1+(Yc2o Yc2t+Yc2x(strlit "hs")8 Yc2u(Yc2x(strlit "hashes")32 Yc2C parse_grade)).
Theorem headers_work F:@Yb7 F YE headers_body headers_grade.
Proof.
intros s r t k M E Nt W;change headers_body with(Seq Yc2t Yc2v)in E,W.
refine(YxV Yc2t Yc2v s _ _ _ _ r t k E Nt W).
- exact(fun r t k=>@Yc2n F Yc2t(Yc2o Yc2t)eq_refl s r t k M).
- intros u G;destruct(Yc2z _ _ G)as(n& -> &N&Cap).
apply(Yc2y _ _ _ _ _ n);[discriminate|exact M|exact N|].
intros a Ma Na;apply(Yc2y _ _ _ _ _ n);[discriminate|exact Ma|exact Na|].
intros b Mb Nb;exact(parse_work b n Mb Nb Cap).
Qed.
Definition headers_price:=Eval vm_compute in headers_grade.
Example headers_checked:headers_grade=headers_price.
Proof. vm_compute;reflexivity. Qed.
Print headers_price.
End QdnJ.
Module QdnK.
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
Import QaR Qe7 Qaz QbZ Qap QT QN Qbt QfA QdX Qs1 QBz QBT QDJ QEB QdJ8 QdJA QdIm Qa0B QJ Qi2 QdJd QrO QaEZ QaEa QaHV Qbf.
Open Scope N_scope.
Open Scope hol_string_scope.
Local Opaque evaluate Yi guestAst source_work.
Import QdJe QdVI.
Definition YlYa f:=if bool_decide(f=strlit "htab_set")then Some YLk else if bool_decide(f=strlit "keccak256")then Some sharp_most else None.
Lemma YlYb F:@Yds F YlYa.
Proof.
intros f ps p sh n D;unfold YlYa.
destruct(bool_decide _)eqn:B.
{ apply bool_decide_spec in B;subst f;intros[= <-].
assert(S:Yki(strlit "htab_set") [(strlit "t",One);(strlit "key",One);(strlit "value",One)] (Yh guestFn_htab_set)One)by look_up.
rewrite S in D;injection D as _<- _;exact(YUT F). }
destruct(bool_decide(f=strlit "keccak256"))eqn:A;[|intros Bad;discriminate Bad].
apply bool_decide_spec in A;subst f;intros[= <-];rewrite YkYi in D;injection D as _<- _;exact(YkWe F).
Qed.
Definition row_price:=Eval vm_compute in match Ydp YlYa(snd Yzu)with Some n=>n|None=>0 end.
Lemma row_work F:@Yb7 F YE(snd Yzu)row_price.
Proof. refine(Yeg _(YlYb F)_ _ _);vm_compute;reflexivity. Qed.
Definition rows_extra(g:exp 64)(b:prog 64):=match g with Cmp _(Var Local k)_=>Some(if bool_decide(k=strlit "cap")then Yc33 else(YE(While g b)+row_price)*Yj3 16)|_=>None end.
Definition database_quote:=normal_quote_using rows_extra YkYn(Yh guestFn_nodedb_build).
Definition database_price:N:=Eval vm_compute in match database_quote with Some v=>v|None=>0 end.
Example database_checked:database_quote=Some database_price.
Proof. vm_compute;reflexivity. Qed.
Lemma rows_work F:let g:=fst Yzu in let b:=snd Yzu in @Yb7 F YE(While g b) (YE(While g b)+(YE(While g b)+row_price)*Yj3 16).
Proof.
apply(YbnN _ _(strlit "slice_arr")(strlit "i")16 1 false row_price); [apply YbnO|reflexivity|reflexivity|split;reflexivity||discriminate|exact(row_work F)].
Qed.
Lemma database_from F n:database_quote=Some n ->@Yb7 F YE(Yh guestFn_nodedb_build)n.
Proof.
intro Q;refine(@YBK F rows_extra YkYn(YkYo F)_ n _ Q).
unfold Yh;cbn[guestFn_nodedb_build body loop_obligations];split.
- intros extra E;apply some_value' in E;subst extra;intros s r t k M E Nt W;pose proof(@Yc34 F s r t k M E Nt W)as Cost.
eapply N.le_trans;[exact Cost|apply N.le_add_l].
- split;[|exact Logic.I];intros extra E;apply some_value' in E;subst extra;exact(rows_work F).
Qed.
Theorem database_work F:@Yb7 F YE(Yh guestFn_nodedb_build)database_price.
Proof. exact(database_from F _ database_checked). Qed.
Print database_price.
End QdnK.
Module QdnL.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import asm.
Import Ast.
Import lemmas.
Import QT QU QN.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import Qap QaEZ.
Import Parameters SourceSemantics.
Import QcW QQ Qdx QfA Qbt Qaz Qaa.
Definition row_loop:=While(fst Yzu)(snd Yzu).
Definition counted_database_work n:=YE row_loop+(YE row_loop+QdnK.row_price)*N.min n(Yj3 16).
Theorem counted_database_rows {F}(s t:state 64 F)total r k:mapped s ->Ya s(strlit "n")total ->evaluate(row_loop,s)=(r,t) ->r<>Some panSem.TimeOut ->source_work YE row_loop s=Some k ->k<=counted_database_work(w2n total).
Proof.
intros M Len E Nt W.
set(rank:=fun st:state 64 F=>w2n total-Yva w2n st(strlit "i")).
assert(P:k<=YE row_loop+(YE row_loop+QdnK.row_price)*rank s).
{ refine(Yn7 YE _ _(fun st j=>mapped st/\Ya st(strlit "n")total/\j=rank st)QdnK.row_price _ _ s r t(conj M(conj Len eq_refl))E Nt k W).
intros st j v res u(Map&Size& ->)Test NZ Fuel Run Ok;split;[intros h;apply(QdnK.row_work F(dec_clock st)res u h Map Run Ok)|].
destruct(lower_true st(strlit "i")(Var Local(strlit "n"))v Test NZ)as(i&top&Ix&Top&Lt).
change(FLOOKUP(locals st)(strlit "n")=Some(ValWord top))in Top;rewrite Size in Top;injection Top as<-.
pose proof(Yhx(strlit "n")(snd Yzu)0 eq_refl(dec_clock st)total Size)as Same.
pose proof(Yhx(strlit "i")(snd Yzu)1 eq_refl(dec_clock st)i Ix)as Step.
rewrite Run,(proj1 WORD_ADD_0)in Same;rewrite Run in Step.
unfold rank;rewrite(Yxd _ _ _ _ Ix).
destruct res as[res|];[destruct res|];try solve[lia|contradiction].
exists(w2n total-w2n(i+n2w 1)%w);split.
- rewrite Yo by(pose proof(w2n_lt total);lia);lia.
- split;[exact(YI _ _ _ _ Run Map)|];split;[exact Same|rewrite(Yxd _ _ _ _ Step);reflexivity]. }
pose proof(QdnK.rows_work F s r t k M E Nt W)as Window.
unfold counted_database_work;destruct(N.min_spec(w2n total)(Yj3 16))as[(_& ->)|(_& ->)];[|exact Window].
eapply N.le_trans;[exact P|];apply N.add_le_mono_l,N.mul_le_mono_l;unfold rank;lia.
Qed.
End QdnL.
Module QdnM.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import asm.
Import Ast.
Import lemmas.
Import QT QU QN Qbe.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import Qap Qbf Qa09.
Import Parameters SourceSemantics.
Import QQ Qaz QdnL QaHV QaHW Qmv Qb4 QxN.
Definition db_result:=panLang.Return(Var Local(strlit "t")):prog 64.
Definition db_iter:=Dec(strlit "i")One(panLang.Const(n2w 0))(Seq row_loop db_result).
Definition db_iter_price n:=2+(1+(counted_database_work n+2)).
Definition db_count_price n:=2+(1+(Yc33+(YE Ya6E+(163065+db_iter_price n)))).
Lemma counted_database_iter {F}(s:state 64 F)total:mapped s ->Ya s(strlit "n")total ->Ybr s db_iter(db_iter_price(w2n total)).
Proof.
intros M N r t k E Nt W;unfold db_iter_price;apply(Ypt(strlit "i")One(panLang.Const(n2w 0)) (Seq row_loop db_result)s t r k _);[|exact E|exact Nt|exact W].
intros v Eq;injection Eq as<-.
set(en:=set_var(strlit "i")(ValWord(n2w 0))s).
intros fin0 out0 k0;refine(YxV row_loop db_result en _ _ _ _ out0 fin0 k0).
- intros o u h;apply(counted_database_rows en u total o h M);apply Yat;[discriminate|exact N].
- intros u Pass;intros o t0 h;apply(@Yeg F Yc36 Yc39 db_result 2 eq_refl u o t0 h(YI _ en _ _ Pass M)).
Qed.
Definition returning_price:=Eval vm_compute in db_count_price 1048575.
Print returning_price.
End QdnM.
Module QdnN.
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
Import QaR Qe7 Qaz QbZ QT QN QdX Qs1 QBz QBT QDJ QEB QdJ8 QdIm QbQ Qa4y Qmd Qa0B QtV QJ Qi2 QrO QaHG Qbf QdJ7 QdJe QdJN.
Open Scope N_scope.
Open Scope hol_string_scope.
Local Opaque evaluate Yi guestAst source_work.
Import QcL Qgf QdQe.
Definition fast_static f:=if bool_decide(f=strlit "validate_headers")then Some QdnJ.headers_price else if bool_decide(f=strlit "header_hash")then YaN header_table f else if bool_decide(f=strlit "nodedb_build")then Some QdnK.database_price else Ykz5 f.
Definition fast_phase_prices vh si ph eb f:=if bool_decide(f=strlit "is_valid_versioned_hashes")then Some vh else if bool_decide(f=strlit "execute_block")then Some eb else if bool_decide(f=strlit "payload_header")then Some ph else if bool_decide(f=strlit "state_init")then Some si else fast_static f.
Definition fast_phase_open f:=if bool_decide(f=strlit "is_valid_versioned_hashes") || (bool_decide(f=strlit "execute_block") ||bool_decide(f=strlit "payload_header") ||bool_decide(f=strlit "state_init"))then Some(0,[f])else option_map Y2V(fast_static f).
Definition fast_pending vh si ph eb(f:funname):N:=if bool_decide(f=strlit "is_valid_versioned_hashes")then vh else Yan1 si ph eb f.
  Definition fast_attempt_rest:N:=1510889110705567744965936-1275040161062873765617921+QdnJ.headers_price-2*QdJe.database_price+2*QdnK.database_price.
Example fast_attempt_structure:fine_open_quote fast_phase_open(Yh guestFn_run_attempt)=Some(fast_attempt_rest,List.map strlit["state_init";"payload_header";"is_valid_versioned_hashes";"execute_block"]).
Proof. vm_compute;reflexivity. Qed.
Local Opaque fast_static.
Lemma fast_phase_agree vh si ph eb f:YUB(fast_pending vh si ph eb) (fast_phase_open f) (fast_phase_prices vh si ph eb f).
Proof.
unfold fast_phase_open,fast_phase_prices;destruct(bool_decide(f=strlit "is_valid_versioned_hashes"))eqn:V,(bool_decide(f=strlit "execute_block"))eqn:E, (bool_decide(f=strlit "payload_header"))eqn:P,(bool_decide(f=strlit "state_init"))eqn:S;try apply Yamm;intros t[= <-];unfold open_value,fast_pending,Yan1;cbn[fst snd map fold_right];rewrite ?V,?E,?P,!N.add_0_r;reflexivity.
Qed.
Theorem fast_phase_affine vh si ph eb:Ydp(fast_phase_prices vh si ph eb) (Yh guestFn_run_attempt)=Some(fast_attempt_rest+vh+si+ph+eb).
Proof.
pose proof(Yamr _ _ _(fast_phase_agree vh si ph eb)_ _ fast_attempt_structure)as Eq.
rewrite Eq;change(Some(fast_attempt_rest+(si+(ph+(vh+(eb+0)))))=Some(fast_attempt_rest+vh+si+ph+eb));f_equal;lia.
Qed.
Local Transparent fast_static.
Lemma fast_static_sound F:@Yds F fast_static.
Proof.
intros f args p sh n D;unfold fast_static;destruct(bool_decide(f=strlit "validate_headers"))eqn:C.
{ apply bool_decide_spec in C;subst f;intros[= <-].
assert(L:FLOOKUP Yi(strlit "validate_headers")=Some([(strlit "arr",One);(strlit "n",One)],(headers_body,Comb[One;One])))by(vm_compute;reflexivity).
rewrite L in D;injection D as _<- _;pose proof(QdnJ.headers_work F)as H;rewrite QdnJ.headers_checked in H;exact H. }
destruct(bool_decide(f=strlit "header_hash")).
- exact(YkYj F _ _ _ _ _ D).
- destruct(bool_decide(f=strlit "nodedb_build"))eqn:G.
{ apply bool_decide_spec in G;subst f;intros[= <-];rewrite(proj2(proj2 database_declarations))in D;injection D as _<- _;exact(QdnK.database_work F). }
exact(YkzC F _ _ _ _ _ D).
Qed.
Local Opaque fast_static fast_attempt_rest.
Theorem fast_reached_attempt {F} root(start:state 64 F)vh si ph eb:YbY root start YyW vh ->YbY root start(Yh guestFn_state_init)si ->YbY root start(Yh guestFn_payload_header)ph ->YbY root start(Yh guestFn_execute_block)eb ->YbY root start(Yh guestFn_run_attempt) (fast_attempt_rest+vh+si+ph+eb).
Proof.
intros Vh Si Ph Eb;refine(YMX root start _(fast_phase_prices vh si ph eb)_ _ _(YSD _) (fast_phase_affine vh si ph eb)).
intros f ps p sh n D;unfold fast_phase_prices;destruct attempt_decls as(S&P&E&V).
destruct(bool_decide(f=strlit "is_valid_versioned_hashes"))eqn:B9.
{ apply bool_decide_spec in B9;subst f;intros[= <-];rewrite V in D;injection D as _<- _;exact Vh. }
destruct(bool_decide(f=strlit "execute_block"))eqn:B0.
{ apply bool_decide_spec in B0;subst f;intros[= <-];rewrite E in D;injection D as _<- _;exact Eb. }
destruct(bool_decide(f=strlit "payload_header"))eqn:B1.
{ apply bool_decide_spec in B1;subst f;intros[= <-];rewrite P in D;injection D as _<- _;exact Ph. }
destruct(bool_decide(f=strlit "state_init"))eqn:B2.
{ apply bool_decide_spec in B2;subst f;intros[= <-];rewrite S in D;injection D as _<- _;exact Si. }
intros Price;apply Ydy;exact(fast_static_sound _ _ _ _ _ _ D Price).
Qed.
Theorem YlYc vh:Yjy YyW vh ->phase_ok Attempt(fast_attempt_rest+vh).
Proof. intro V;refine(Ybk _ _ _(Yad _ _ Ygd V));intros input ctxt s0 k(_&Vh);cbv zeta;intros a b c A B C;exact(fast_reached_attempt _ _ vh a b c Vh A B C). Qed.
End QdnN.
Module QdnO.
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
Import QaR Qe7 Qaz QbZ QT QN QdX Qs1 QBz QBT QDJ QEB QdJ8 QdIm QbQ QJ Qi2 QrO Qbf Qpn QdJ7 QdJN.
Open Scope N_scope.
Open Scope hol_string_scope.
Local Opaque evaluate Yi guestAst source_work.
Import Qgf QdQd QdQe.
Definition YlYd:=QxM.sharp_table|+ (strlit "rlp_put_u256",QcJT.Yhxb) |+ (strlit "calculate_blob_gas_price",QdQe.blob_price).
Definition recalc:=List.map strlit["encode_header";"header_hash";"calculate_excess_blob_gas";"validate_header"].
Definition enc_table:=List.fold_left YkOH recalc YlYd.
Eval vm_compute in List.map(YaN enc_table)recalc.
Lemma YlYe F:@Yds F(YaN enc_table).
Proof.
unfold enc_table;apply YkOK;unfold YlYd.
eapply Ylu;[|exact QdQe.Ykz2|exact(QdQd.sharp_blob_price F)].
refine(Ylu _ _ _ _ _ _(QxM.YkaV F)_(QcJT.Yhxh F)).
unfold Yki;vm_compute;reflexivity.
Qed.
End QdnO.
Module QdnP.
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
Import QaR Qe7 Qaz QbZ Qap QT QN QQ Qbt.
Import Parameters.
Open Scope N_scope.
Open Scope hol_string_scope.
Local Opaque evaluate Yi source_work.
Import ListNotations.
Fixpoint loops(p:prog 64):list(exp 64*prog 64):=match p with|Dec _ _ _ q|DecCall _ _ _ _ q=>loops q|Seq a b|If _ a b=>loops a++loops b|While e q=>(e,q)::loops q|_=>[]end.
Definition tx_row:=Eval cbv[loops Yh guestFn_block_rlp_length body Datatypes.app List.nth snd]in snd(List.nth 0(loops(Yh guestFn_block_rlp_length)) (Const(n2w 0),Skip)).
Definition wd_row:=Eval cbv[loops Yh guestFn_block_rlp_length body Datatypes.app List.nth snd Datatypes.app]in snd(List.nth 1(loops(Yh guestFn_block_rlp_length)) (Const(n2w 0),Skip)).
Definition YlYf {F}(s:state 64 F) (e:exp 64):N:=match eval s e with Some(Val(Word w))=>heapEnd-w2n w|_=>0 end.
Lemma YlYg {F}(s t:state 64 F)e w d:eval s e=Some(ValWord w)->eval t e=Some(ValWord(w+n2w d)%w)->w2n w<heapEnd->0<d<=64->YlYf t e<YlYf s e.
Proof.
intros A B H D;unfold YlYf;rewrite A,B;cbn[ValWord].
unfold word_add;rewrite !w2n_n2w.
change(dimword 64)with 18446744073709551616.
assert(heapEnd<1099511627776)by(vm_compute;reflexivity).
rewrite(N.mod_small d)by lia;rewrite N.mod_small by lia;lia.
Qed.
Theorem YlYh {F} g b e n: @Yb7 F YE b n-> (forall(s t:state 64 F)r,mapped s->evaluate(b,s)=(r,t)->(r=None \/r=Some panSem.Continue)->YlYf t e<YlYf s e)-> @Yb7 F YE(While g b) (YE(While g b)+(YE(While g b)+n)*(1+heapEnd)).
Proof.
intros Fee Step s r t k M E Nt W.
set(inv:=fun(u:state 64 F)j=>mapped u/\ j=1+YlYf u e).
eapply N.le_trans.
- refine(Yn7 YE g b inv n _ _ s r t(conj M eq_refl)E Nt k W).
intros u l v o z(Map& ->)G Nz Cl B Good;split.
+exact(fun j=>Fee(dec_clock u)o z j Map B Good).
+assert(Q:o=None \/o=Some panSem.Continue ->exists m,m<1+YlYf u e/\ inv z m).
{ intro Active;exists(1+YlYf z e);split;[|exact(conj(YI _ _ _ _ B Map)eq_refl)].
pose proof(Step(dec_clock u)z o Map B Active)as D;unfold YlYf,dec_clock in D;rewrite eval_set_clock in D;apply N.add_lt_mono_l;exact D. }
destruct o as[o|];[destruct o;try lia|];apply Q;auto.
- apply N.add_le_mono_l,N.mul_le_mono_l,N.add_le_mono_l;unfold YlYf;destruct(eval s e)as[[[w]|fs|nm fs]|];lia.
Qed.
Print tx_row. Print wd_row.
End QdnP.
Module QdnQ.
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
Import QaR Qe7 QU Qaz QbZ QT QN QQ.
Import Parameters.
Import QhC QOd Qdx.
Open Scope N_scope.
Open Scope hol_string_scope.
Local Opaque evaluate Yi source_work.
Import ListNotations.
Import QdnP.
Definition YlYi:exp 64:=Op Add[Var Local(strlit "txs");Panop Mul[Var Local(strlit "i");Const(n2w 16)];Const(n2w 8)].
Lemma YlYj {F}(s t:state 64 F)r:mapped s->evaluate(tx_row,s)=(r,t)->(r=None \/r=Some panSem.Continue)->YlYf t YlYi<YlYf s YlYi.
Proof.
intros M E Active.
destruct(Ya9g tx_row YlYi false s t r eq_refl E Active)as(v&V).
destruct(Ya7K _ _ s _(proj2 M)V)as(w&A&_&H).
refine(YlYg s t YlYi w 16 A _ H ltac:(lia)).
unfold YlYi in*;cbn[eval extra.OPT_MMAP]in A|-*.
destruct(FLOOKUP(locals s)(strlit "txs"))as[[[p]|fs|nm fs]|]eqn:P;destruct(FLOOKUP(locals s)(strlit "i"))as[[[i]|fs1|nm1 fs1]|]eqn:I;try discriminate A.
pose proof(Yhx(strlit "txs")tx_row 0 eq_refl s p P)as P'.
pose proof(Yhx(strlit "i")tx_row 1 eq_refl s i I)as I'.
rewrite E in P',I';destruct Active as[->| ->];[|contradiction].
unfold Ya in P',I';rewrite P',I'.
injection A as<-.
change(Some(ValWord((p+n2w 0)+(((i+n2w 1)*n2w 16)+(n2w 8+n2w 0)))%w)=Some(ValWord((p+((i*n2w 16)+(n2w 8+n2w 0)))+n2w 16)%w)).
f_equal;unfold ValWord;f_equal;f_equal;stack_removeProof.wring.
all:try discriminate A. Show. Qed.
End QdnQ.
Module QdnR.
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
Import QaR Qe7 QU Qaz QbZ QT QN QQ.
Import Parameters.
Import QhC.
Open Scope N_scope.
Open Scope hol_string_scope.
Local Opaque evaluate Yi source_work.
Import ListNotations.
Lemma YkUo {F} name sh f op es tail(s t:state 64 F)ret w:memaddrs s=ordinaryDomain->Ya s(strlit "wd")w->evaluate(DecCall name sh f[Op op(LoadByte(Var Local(strlit "wd"))::es)]tail,s)=(Some(panSem.Return ret),t)->w2n w<heapEnd.
Proof.
intros M H;rewrite evaluate_eqn;cbn[evaluate_body extra.OPT_MMAP].
destruct(eval s(Op _ _))as[v|]eqn:V;[|discriminate].
intro E;cbn[eval extra.OPT_MMAP]in V.
destruct(eval s(LoadByte(Var Local(strlit "wd"))))as[x|]eqn:X.
- destruct(Ya7K true(Var Local(strlit "wd"))s x M X)as(y&A&_&Y).
change(FLOOKUP(locals s)(strlit "wd")=Some(ValWord y))in A;unfold Ya in H;rewrite H in A;injection A as ->;exact Y.
- cbn[eval]in X;rewrite X in V;discriminate.
Qed.
Lemma YlYk:FLOOKUP Yi(strlit "withdrawal_rlp_len")=Some([(strlit "wd",One)],(Yh guestFn_withdrawal_rlp_len,One)).
Proof. vm_compute;reflexivity. Qed.
Lemma Ykzo {F}(s t:state 64 F)pc ls rt w ret:mapped s->lookup_code(code s)(strlit "withdrawal_rlp_len")[ValWord w]=Some(pc,(ls,rt))->evaluate(pc,set_locals ls(dec_clock s))=(Some(panSem.Return ret),t)->w2n w<heapEnd.
Proof.
intros(C&M)L E;unfold lookup_code in L;rewrite C,YlYk in L.
destruct(_&&_)%bool;[injection L as<- <- <-|discriminate].
unfold Yh in E;cbn[guestFn_withdrawal_rlp_len body]in E.
eapply YkUo;[ | |exact E].
- exact M.
- reflexivity.
Qed.
End QdnR.
Module QdnS.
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
Import QaR Qe7 QU Qaz QbZ QT QN QQ.
Import Parameters.
Import Qdx.
Open Scope N_scope.
Open Scope hol_string_scope.
Local Opaque evaluate Yi source_work.
Import ListNotations.
Import QdnP.
Import Qbc.
Definition fld:=panLang.Load One(Op Add[Var Local(strlit "pl");Const(n2w 48)]) :exp 64.
Definition YlYl:=Op Add[fld;Panop Mul[Var Local(strlit "i");Const(n2w 44)]].
Lemma YlYm {F}(s t:state 64 F)r p:Ya s(strlit "pl")p->mapped s->evaluate(wd_row,s)=(r,t)->(r=None \/r=Some panSem.Continue)->eval t fld=eval s fld.
Proof.
intros P M E Active.
pose proof(YdD _(Yb3 8)wd_row ltac:(vm_compute;reflexivity)s t _(proj1 M)E)as Data.
pose proof(f_equal fst Data)as Mem;change(memory t=memory s)in Mem.
pose proof(YI _ _ _ _ E M)as Mt.
unfold fld;cbn[eval extra.OPT_MMAP];unfold mem_load;cbn[mem_load_f];rewrite Mem,(proj2 Mt),(proj2 M).
unfold Ya in P;rewrite P.
pose proof(Yhx(strlit "pl")wd_row 0 eq_refl s p P)as P'.
rewrite E in P';destruct Active as[->| ->];[|contradiction].
unfold Ya in P';rewrite P',(proj1 WORD_ADD_0);reflexivity.
Qed.
End QdnS.
Module QdnT.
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
Import QaR Qe7 QU Qaz QbZ QT QN QQ.
Import Parameters.
Import QhC QOd Qdx.
Open Scope N_scope.
Open Scope hol_string_scope.
Local Opaque evaluate Yi source_work.
Import ListNotations.
Import QdnP.
Import QdnR QdnS QaB QdO.
Lemma YlYn {F}(s:state 64 F)e v:eval s(Op Add[e;Panop Mul[Var Local(strlit "i");Const(n2w 44)]])=Some v ->exists p i,eval s e=Some(ValWord p) /\ Ya s(strlit "i")i/\ v=ValWord(YgU p i 44).
Proof.
cbn[eval extra.OPT_MMAP];destruct(eval s e)as[[[p]|fs|nm fs]|];destruct(FLOOKUP(locals s)(strlit "i"))as[[[i]|xs|nx xs]|]eqn:I;try discriminate.
intro H;change(Some(ValWord(p+((i*n2w 44)+n2w 0))%w)=Some v)in H;injection H as<-.
exists p,i;split;[reflexivity|split;[exact I|unfold YgU;rewrite(proj1 WORD_ADD_0);reflexivity]].
Qed.
Lemma YlYo {F}(s:state 64 F)e p i:eval s e=Some(ValWord p)->Ya s(strlit "i")i->eval s(Op Add[e;Panop Mul[Var Local(strlit "i");Const(n2w 44)]])=Some(ValWord(YgU p i 44)).
Proof.
intros P I;unfold Ya in I;cbn[eval extra.OPT_MMAP];rewrite P,I.
change(Some(ValWord(p+((i*n2w 44)+n2w 0))%w)=Some(ValWord(YgU p i 44))).
rewrite(proj1 WORD_ADD_0);reflexivity.
Qed.
Lemma YlYp {F}(s t:state 64 F)r:mapped s->evaluate(wd_row,s)=(r,t)->(r=None \/r=Some panSem.Continue)->YlYf t YlYl<YlYf s YlYl.
Proof.
intros M E Active;pose proof(YfF wd_row eq_refl _ _ _ E)as Exit.
destruct Active as[->| ->];[|contradiction].
destruct(Yhp _ _ _ _ _ s t E)as(vs&b&ls&rt&val&z&u&Args&L&Run&_).
change(extra.OPT_MMAP(eval s)[YlYl]=Some vs)in Args.
cbn[extra.OPT_MMAP]in Args;destruct(eval s YlYl)as[v|]eqn:A;[injection Args as<-|discriminate].
destruct(YlYn s fld v A)as(p&i&P&I&->).
pose proof(Ykzo s z _ _ _ _ _ M L Run)as H.
refine(YlYg s t _ _ 44 A _ H ltac:(lia)).
pose proof(Yhx(strlit "i")wd_row 1 eq_refl s i I)as I';rewrite E in I'.
assert(Pt:eval t fld=Some(ValWord p)).
{ assert(Pl:exists a,Ya s(strlit "pl")a).
{ unfold fld in P;cbn[eval extra.OPT_MMAP]in P;destruct(FLOOKUP(locals s)(strlit "pl"))as[[[a]|fs|nm fs]|]eqn:X;try discriminate;exists a;exact X. }
destruct Pl as(a&Pa);rewrite(YlYm s t _ a Pa M E(or_introl eq_refl));exact P. }
pose proof(YlYo t fld _ _ Pt I')as X;rewrite Ya9h in X;exact X.
Qed.
End QdnT.
Module QdnU.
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
Import QaR Qe7 Qaz QbZ Qap QT QN Qbt.
Import Parameters.
Open Scope N_scope.
Open Scope hol_string_scope.
Local Opaque evaluate Yi source_work.
Import ListNotations.
Import QdnP.
Import QdnQ QdnT QbQ Qbf.
Definition prices:=YaN QdnO.enc_table.
Definition YlYq(_:exp 64)(_:prog 64):=Some 100000000000000.
Definition length_price:=Eval vm_compute in match normal_quote_using YlYq prices(Yh guestFn_block_rlp_length)with Some k=>k|None=>0 end.
Print length_price.
Definition YlYr:=Eval vm_compute in match Ydp prices tx_row with Some k=>k|None=>0 end.
Definition YlYs:=Eval vm_compute in match Ydp prices wd_row with Some k=>k|None=>0 end.
Print YlYr. Print YlYs.
Lemma YlYt F:@Yb7 F YE(Yh guestFn_block_rlp_length)length_price.
Proof.
refine(YBK YlYq prices(QdnO.YlYe F)_ _ _ _).
- unfold Yh;cbn[guestFn_block_rlp_length body loop_obligations].
repeat split;intros extra Q;injection Q as<-;intros s r t k M E Nt W.
+eapply N.le_trans.
*refine(YlYh _ tx_row _ YlYr _ YlYj s r t k M E Nt W).
refine(Yeg prices(QdnO.YlYe F)_ _ _);vm_compute;reflexivity.
*vm_compute;discriminate.
+eapply N.le_trans.
*refine(YlYh _ wd_row _ YlYs _ YlYp s r t k M E Nt W).
refine(Yeg prices(QdnO.YlYe F)_ _ _);vm_compute;reflexivity.
*vm_compute;discriminate.
- vm_compute;reflexivity.
Qed.
End QdnU.
Module QdnV.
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
Import QaR Qe7 Qaz QbZ QT QN QdX Qs1 QBz QBT QdJ7 QjJ Qqo QdIm Qbf QbQ QdJ9 QbY QJ Qi2 QcL Qgf Qx0 QdZY QdPe QdK9 QxZ.
Open Scope N_scope.
Open Scope hol_string_scope.
Local Opaque evaluate Yi source_work.
  Import Qaw QcE Qb7 Qdk Qdl6 Qddq Qdl7 Qdl9 QdlB QdlC QdlI QdnE QdnF QdnG QdnH.
  Definition trie_price:N:=Eval vm_compute in ridge_work set_price root_price(row_fee nibble_price).
Lemma trie_price_checked:ridge_work set_price root_price(row_fee nibble_price)=trie_price.
Proof. vm_compute;reflexivity. Qed.
Definition trie_params:=match FLOOKUP Yi(strlit "build_mpt_indexed")with Some(ps,_)=>ps|None=>[]end.
Definition with_trie:list(mlstring*N):=(strlit "build_mpt_indexed",trie_price)::trie_tops++trie_layers.
Theorem sharp_trie_phase:phase_ok PayloadTrie trie_price.
Proof. rewrite<-trie_price_checked;refine(Ybk _ _ _(Yad _ _(Yad _ _ Ygd(Yad _ _ Ycw live_inputs)) (Yad _ _ covered_setter_returns(Yad _ _ sharp_set sharp_root)))).
intros input ctxt s0 k((D&Facts&Live)&Setter&U&R).
refine(ridge_trie_budget _ _ _ _ _ _ _ U R). all:unfold start_setup in D;unfold YeT in Facts;cbv zeta in Facts;destruct Facts as(M&Sites&_).
all:pose proof(Yac _ _ _ D)as B.
- exact(continuing_cost _ _ M B(priced_rows_via_setter _ _ _ _ _ D Setter)).
- destruct(Yf6(set_clock k s0)M B(Yf7 _(proj1 M)Sites))as(Un&P).
intros st At;split;[exact(YlNR _ _ 0 M B Un P(N.le_0_l _)At)|exact(Live st At)]. Qed.
Definition header_layers:=(strlit "compute_requests_hash",ProofBatch0167.Qdft.requests_hash_price)::(strlit "encode_execution_requests",requests_cost)::(strlit "encode_withdrawal_rlp",withdrawal_cost)::with_trie.
Definition YlYu:=QdnO.enc_table|+ (strlit "block_rlp_length",QdnU.length_price).
Definition YlYv f:=if bool_decide(f=strlit "block_rlp_length")then YaN YlYu f else if bool_decide(f=strlit "compute_requests_hash")then Some req_limit else over header_layers f.
Definition payload_price:=Eval vm_compute in match normal_quote_using YlWc YlYv(Yh guestFn_payload_header)with Some k=>k|None=>0 end.
Print payload_price.
Lemma payload_checked:normal_quote_using YlWc YlYv(Yh guestFn_payload_header)=Some payload_price.
Proof. vm_compute;reflexivity. Qed.
Print payload_price.
End QdnV.
Module QdnW.
Import Base.
Import words.
Import mlstring.
Import string.
Import panSem.
Import QaTk QaTp QaTZ QaTY Q6T QQc QXf QU QdmI QdmB Qdm9.
Open Scope N_scope.
Local Opaque evaluate.
Import QafY.
Theorem tracked_publish_full_index_handle `{pair_check:DescriptorPairCheck} {F}
(s t:state 64 F)h root ret arr n:Ya s(strlit "m")h ->Ya s(strlit "root")root ->typed_returned_node s h root ->Yhc s arr h n ->w2n arr+16*n<=w2n h ->evaluate(YcIL,s)=(Some(panSem.Return ret),t) ->typed_root_handle t h/\Yhc t arr h n.
Proof.
intros M R Node Values Fit Run.
destruct(tracked_publish_typed_indexed_root s t h root ret arr n M R Node Values Fit Run)as[Fields Final].
split;[apply join_indexed_root_fields;[|exact Fields]|exact Final].
apply(path_store_result s t h ret);[|exact Run].
exists root;split;[exact M|split;[exact R|]].
apply(proj2(Y2i s h root)).
destruct Node as(hp&live&kinds&Pool&_&In).
exists hp,live,kinds;exact(conj Pool In).
Qed.
End QdnW.
